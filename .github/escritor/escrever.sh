#!/usr/bin/env bash
# O escritor de Lean. Roda no servidor, chamado pelo gatilho (gatilho.py) ou pela conferência diária.
#
#   escrever.sh <número>      escreve o projeto de um aviso do radar e abre o pull request
#   escrever.sh pr <número>   o projeto virou lei diferente do enviado, ou tem conflito com a versão
#                             principal: ajusta o Lean do pull request
#   escrever.sh --todos       conferência de reserva: avisos com "escrever" e PRs com "ajustar"
#
# Só trabalha em aviso ou PR aberto cuja etiqueta foi posta pelo dono ou pelo robô do próprio
# repositório. Um trabalho por vez; os outros esperam na fila.
set -uo pipefail

AQUI="$HOME/work/lean-agente"
REPO=orcamento-brasileiro/legislacao-tributaria-em-lean
DONO=guilhermeprokisch
export PATH="$HOME/.elan/bin:$HOME/.local/bin:$PATH"
LOG="$AQUI/logs/$(date +%F).log"
mkdir -p "$AQUI/logs" "$AQUI/trabalho"
exec >>"$LOG" 2>&1
echo "=== $(date -Is) escrever.sh $*"

if [ -e "$AQUI/PAUSADO" ]; then echo "pausado"; exit 0; fi

# Fala com o GitHub como o robô orcamento-brasileiro-bot, não como a conta do servidor.
chave() {
  GH_TOKEN=$("$AQUI/token-robo.sh") || { echo "não consegui a chave do robô"; exit 1; }
  export GH_TOKEN
}
chave
ROBO=orcamento-brasileiro-bot
ROBO_ID=$(gh api "users/$ROBO%5Bbot%5D" -q .id)
git_robo() {
  git -c credential.helper= -c 'credential.helper=!f() { echo username=x-access-token; echo "password=$GH_TOKEN"; }; f' \
      -c user.name="$ROBO[bot]" -c user.email="$ROBO_ID+$ROBO[bot]@users.noreply.github.com" "$@"
}

exec 9>"$AQUI/.trava"
flock -w 14400 9 || { echo "fila parada há mais de 4 h; a conferência diária tenta de novo"; exit 0; }

# Quem pôs a etiqueta $2 no aviso ou PR $1 (o último a pôr).
etiqueta_valida() {
  local quem
  quem=$(gh api "repos/$REPO/issues/$1/events" --paginate \
    -q ".[] | select(.event==\"labeled\" and .label.name==\"$2\") | .actor.login" 2>/dev/null | tail -1)
  [ "$quem" = "$DONO" ] || [ "$quem" = "github-actions[bot]" ]
}

# Chama o Claude com a tarefa $2 na pasta $1, sem chave nenhuma. Devolve o código de saída.
claude_em() {
  ( cd "$1" && timeout 90m env -u GH_TOKEN -u GITHUB_TOKEN claude -p \
      --allowedTools "Read,Write,Edit,Glob,Grep,Bash(curl:*),Bash(pdftotext:*),Bash(python3:*),Bash(lake:*),Bash(ls:*),Bash(mkdir:*),Bash(cp:*),Bash(head:*),Bash(grep:*),Bash(wc:*)" \
      --disallowedTools "Bash(gh:*),Bash(git:*),Bash(ssh:*),Bash(scp:*),Bash(rm:*),Bash(sudo:*)" \
      < "$AQUI/$2" > "$AQUI/logs/claude-$3.txt" 2>&1 )
}

# Arquivos mudados pelo Claude no ramo $1 fora do permitido para o projeto $2 (vazio: tudo certo). O que
# veio da versão principal já está no índice do git e não aparece aqui.
fora_do_permitido() {
  (cd "$1" && git diff --name-only && git ls-files --others --exclude-standard) \
    | grep -vE '^\.(aviso|resumo-pr|resumo-ajuste|nao-da|corpo-pr|ajuste)\.md$|^\.diff-projeto\.patch$|^\.baixa/|^\.lei-atual/|^\.lake/|^\.dados/|^\.impacto\.(md|lean)$' \
    | grep -vE "^(Legislacao\.lean|Legislacao/[A-Za-z0-9_/]+\.lean|propostas/$2/(autografo|publicado)\.txt|propostas/$2/proposta\.json)$"
}

# Frases que ficam falsas depois de o pull request ser juntado (a lei sai e o comentário fica).
FRASES_VELHAS='ainda não vale|valeria|diria|de hoje|lei atual|regra atual|projeto valer|quando o projeto|enquanto o projeto'

# Confere o Lean e o manifesto do projeto $2 na pasta $1. Imprime o motivo se algo falhar.
conferir() {
  local w=$1 slug=$2 fora erros
  fora=$(fora_do_permitido "$w" "$slug")
  if [ -n "$fora" ]; then echo "O Claude mexeu em arquivos que não devia: $fora"; return; fi
  if grep -rqE '^(<<<<<<<|\|\|\|\|\|\|\||>>>>>>>) ' "$w/Legislacao" "$w/Legislacao.lean" "$w/propostas/$slug"; then
    echo "Sobraram marcas de conflito nos arquivos."; return
  fi
  if grep -rqE '\bsorry\b|\badmit\b|^axiom ' "$w/Legislacao"; then echo "Ficou um sorry, admit ou axiom no Lean."; return; fi
  local velhas
  git -C "$w" add -N Legislacao   # arquivos novos também entram na comparação
  velhas=$(git -C "$w" diff origin/main -- Legislacao | grep '^+' | grep -v '@situacao' \
    | grep -iE "$FRASES_VELHAS" | head -5)
  if [ -n "$velhas" ]; then
    printf 'Ficaram comentários que deixam de ser verdade depois do merge:\n\n```\n%s\n```\n' "$velhas"; return
  fi
  if ! erros=$(python3 -I "$AQUI/conferir_manifesto.py" "$w" "$slug"); then
    printf 'O proposta.json ou as marcas vieram erradas:\n\n%s\n' "$erros"; return
  fi
  if ! (cd "$w" && lake build > "$AQUI/logs/lake-$slug.txt" 2>&1); then
    printf 'O Lean não passou:\n\n```\n%s\n```\n' "$(grep -A5 error "$AQUI/logs/lake-$slug.txt" | head -30)"; return
  fi
  if ! (cd "$w" && python3 -m unittest discover -s .github/robo -p 'teste_*.py' > "$AQUI/logs/testes-$slug.txt" 2>&1); then
    echo "Os testes do robô não passaram."; return
  fi
}

novo_ramo() {  # $1 pasta, $2 ref
  git_robo -C "$AQUI/repo" fetch -q origin
  git -C "$AQUI/repo" worktree remove --force "$1" 2>/dev/null; rm -rf "$1"
  git -C "$AQUI/repo" worktree add -q --detach "$1" "$2"
  cp -r "$AQUI/repo/.lake" "$1/" 2>/dev/null   # aproveita o que já foi compilado
}

# ---------------------------------------------------------------- um aviso do radar

um() {
  chave   # a chave dura 1 hora; pega outra a cada trabalho
  local n=$1
  local info estado etiquetas w="$AQUI/trabalho/$n" saida=0
  info=$(gh issue view "$n" -R "$REPO" --json state,labels,title,body) || { echo "#$n: não achei"; return; }
  estado=$(jq -r .state <<<"$info")
  etiquetas=$(jq -r '[.labels[].name] | join(",")' <<<"$info")
  if [ "$estado" != OPEN ] || [[ ",$etiquetas," != *",escrever,"* ]]; then
    echo "#$n: fechado ou sem a etiqueta escrever ($etiquetas)"; return
  fi
  if ! etiqueta_valida "$n" escrever; then echo "#$n: a etiqueta não foi posta por $DONO nem pelo radar; ignoro"; return; fi

  gh issue edit "$n" -R "$REPO" --remove-label escrever --add-label escrevendo >/dev/null
  gh issue comment "$n" -R "$REPO" --body "Comecei a escrever o Lean deste projeto. Leva até uma hora e meia." >/dev/null

  if [ "${PULAR_CLAUDE:-}" = 1 ] && [ -d "$w" ]; then
    echo "#$n: PULAR_CLAUDE=1, só confiro o que já está em $w"
  else
    novo_ramo "$w" origin/main
    { echo "# Aviso #$n do radar: $(jq -r .title <<<"$info")"; echo; jq -r .body <<<"$info"; } > "$w/.aviso.md"
    cp -r "$AQUI/dados" "$w/.dados"   # dados oficiais para a análise de impacto
    echo "#$n: chamando o Claude em $w"
    claude_em "$w" tarefa.md "$n"; saida=$?
    echo "#$n: Claude terminou com $saida"
  fi
  chave   # o Claude pode levar quase 1 hora

  local motivo="" slug=""
  slug=$(cd "$w" && git status --porcelain -uall propostas | awk '{print $2}' | sed -nE 's#^propostas/([a-z0-9-]+)/.*#\1#p' | sort -u | head -1)
  if [ -f "$w/.nao-da.md" ]; then
    motivo="O Claude achou que não dá para escrever este projeto em Lean:

$(cat "$w/.nao-da.md")"
  elif [ $saida -ne 0 ]; then
    motivo="O Claude parou com erro ($saida; 124 é tempo esgotado). Fim do registro:

\`\`\`
$(tail -c 1500 "$AQUI/logs/claude-$n.txt")
\`\`\`"
  elif [ -z "$slug" ]; then
    motivo="O Claude não criou a pasta do projeto em propostas/."
  else
    motivo=$(conferir "$w" "$slug")
    if [ -z "$motivo" ] && [ ! -s "$w/.resumo-pr.md" ]; then motivo="Faltou o texto do pull request (.resumo-pr.md)."; fi
  fi
  if [ -n "$motivo" ]; then
    gh issue edit "$n" -R "$REPO" --remove-label escrevendo --add-label "não deu" >/dev/null
    gh issue comment "$n" -R "$REPO" --body "$motivo" >/dev/null
    # Sem conta de imposto para escrever, o aviso acabou: fecha (o radar reabre se o projeto andar).
    # Se o que falhou foi o trabalho, fica aberto para alguém olhar.
    [ -f "$w/.nao-da.md" ] && gh api -X PATCH "repos/$REPO/issues/$n" -f state=closed -f state_reason=not_planned >/dev/null
    echo "#$n: não deu"
    return
  fi

  local titulo ramo nome
  titulo=$(head -1 "$w/.resumo-pr.md" | sed 's/^# *//')
  nome=$(jq -r .nome "$w/propostas/$slug/proposta.json")
  ramo="proposta/$slug"
  (
    cd "$w" && git switch -q -C "$ramo" || exit 1
    if [ -d .lei-atual ]; then
      # Primeiro passo: a lei como está hoje. Segundo: a mudança do projeto.
      mkdir -p .final && (cd .lei-atual && find . -type f) | while read -r f; do
        mkdir -p ".final/$(dirname "$f")"; cp "$f" ".final/$f" 2>/dev/null; cp ".lei-atual/$f" "$f"; done
      (cd .lei-atual && find . -type f | sed 's#^\./##') | xargs git add \
      && git_robo commit -q -m "A lei de hoje que o $nome muda" -m "Escrito pelo Claude no servidor (aviso #$n do radar)."
      (cd .final && find . -type f) | while read -r f; do cp ".final/$f" "$f"; done
    fi
    git add Legislacao.lean Legislacao propostas/"$slug" \
    && git_robo commit -q -m "$titulo" -m "Escrito pelo Claude no servidor a partir do aviso #$n do radar." \
    && git_robo push -q --force origin "$ramo"
  ) || { gh issue comment "$n" -R "$REPO" --body "Escrevi, mas não consegui enviar o ramo." >/dev/null; return; }
  { tail -n +2 "$w/.resumo-pr.md"; echo
    if [ -s "$w/.impacto.md" ]; then cat "$w/.impacto.md"; echo; else echo "*Sem análise de impacto: o escritor não conseguiu fazê-la.*"; echo; fi
    [ -d "$w/.lei-atual" ] && echo "O primeiro commit põe no repositório a lei como está hoje; o segundo, a mudança do projeto." && echo
    echo "Escrito pelo Claude no servidor, a partir do aviso #$n do radar. **Confira o texto oficial antes de aprovar.**"; } > "$w/.corpo-pr.md"
  local url existente
  existente=$(gh pr list -R "$REPO" --head "$ramo" --state open --json number -q '.[0].number // empty')
  if [ -n "$existente" ]; then
    # Refeito: o mesmo pull request, com o texto novo; a marca de estado do robô (votações já
    # comentadas, situação) continua, para ele não repetir os comentários.
    gh pr view "$existente" -R "$REPO" --json body -q .body | grep -o '<!-- estado do robô: .* -->' >> "$w/.corpo-pr.md"
    # pela API: o "gh pr edit" desta versão falha (aviso dos Projects clássicos) e não muda nada
    jq -n --arg t "$titulo" --rawfile b "$w/.corpo-pr.md" '{title: $t, body: $b}' \
      | gh api -X PATCH "repos/$REPO/pulls/$existente" --input - >/dev/null \
      || { gh issue comment "$n" -R "$REPO" --body "Refiz, mas não consegui trocar o texto do pull request #$existente." >/dev/null; return; }
    gh pr comment "$existente" -R "$REPO" --body "Refiz este pull request a partir do aviso #$n." >/dev/null
    url=$(gh pr view "$existente" -R "$REPO" --json url -q .url)
  else
    url=$(gh pr create -R "$REPO" --draft --base main --head "$ramo" --label proposta \
            --title "$titulo" --body-file "$w/.corpo-pr.md")
  fi
  gh issue edit "$n" -R "$REPO" --remove-label escrevendo --add-label escrito >/dev/null
  gh issue comment "$n" -R "$REPO" --body "Pull request em rascunho: $url" >/dev/null
  echo "#$n: $url"
  git -C "$AQUI/repo" worktree remove --force "$w"
}

# ---------------------------------------------------------------- ajustar um PR à lei que saiu

ajustar() {
  chave
  local n=$1
  local info ramo etiquetas w="$AQUI/trabalho/pr-$n" saida=0 slug motivo conflitos=""
  info=$(gh pr view "$n" -R "$REPO" --json state,labels,headRefName,title) || { echo "PR #$n: não achei"; return; }
  etiquetas=$(jq -r '[.labels[].name] | join(",")' <<<"$info")
  ramo=$(jq -r .headRefName <<<"$info")
  if [ "$(jq -r .state <<<"$info")" != OPEN ] || [[ ",$etiquetas," != *",ajustar,"* ]]; then
    echo "PR #$n: fechado ou sem a etiqueta ajustar"; return
  fi
  if ! etiqueta_valida "$n" ajustar; then echo "PR #$n: a etiqueta não foi posta por $DONO nem pelo robô; ignoro"; return; fi
  gh pr comment "$n" -R "$REPO" --body "Comecei a ajustar o Lean à lei publicada. Leva até uma hora e meia." >/dev/null

  novo_ramo "$w" "origin/$ramo"
  slug=$(git -C "$w" diff --name-only origin/main...HEAD | sed -nE 's#^propostas/([a-z0-9-]+)/proposta\.json$#\1#p' | head -1)
  [ -n "$slug" ] || { echo "PR #$n: sem proposta.json"; return; }
  git -C "$w" diff origin/main...HEAD -- Legislacao Legislacao.lean > "$w/.diff-projeto.patch"
  jq -r '"# \(.nome) virou a \(.lei.nome)\n\nVetados: \(.lei.vetados | join(", "))\n"' "$w/propostas/$slug/proposta.json" > "$w/.ajuste.md"
  gh pr view "$n" -R "$REPO" --json comments -q '.comments[-1].body' >> "$w/.ajuste.md"
  # Traz a versão principal. O commit do fim fecha a junção. Se houver conflito, os arquivos ficam com
  # as marcas do git para o Claude resolver; vão para o índice assim mesmo, para o git diff mostrar só
  # o que o Claude mudou.
  if ! git_robo -C "$w" -c merge.conflictStyle=diff3 merge -q --no-ff --no-commit origin/main; then
    conflitos=$(git -C "$w" diff --name-only --diff-filter=U)
    if [ -z "$conflitos" ] || grep -qvE '^Legislacao(\.lean$|/)' <<<"$conflitos"; then
      gh pr comment "$n" -R "$REPO" --body "Não consegui ajustar: a versão principal não junta com este ramo fora dos arquivos do Lean (${conflitos:-erro do git})." >/dev/null
      gh api -X DELETE "repos/$REPO/issues/$n/labels/ajustar" >/dev/null
      echo "PR #$n: não deu"; return
    fi
    xargs git -C "$w" add -- <<<"$conflitos"
    { echo; echo "## Arquivos em conflito com a versão principal"; echo; sed 's/^/- /' <<<"$conflitos"; } >> "$w/.ajuste.md"
  fi
  echo "PR #$n: chamando o Claude em $w"
  claude_em "$w" tarefa-ajustar.md "pr-$n"; saida=$?
  chave
  if [ $saida -ne 0 ]; then
    motivo="O Claude parou com erro ($saida) ao ajustar."
  else
    motivo=$(conferir "$w" "$slug")
    [ -z "$motivo" ] && [ ! -s "$w/.resumo-ajuste.md" ] && motivo="Faltou o resumo do ajuste (.resumo-ajuste.md)."
  fi
  if [ -n "$motivo" ]; then
    gh pr comment "$n" -R "$REPO" --body "Não consegui ajustar: $motivo" >/dev/null
    gh api -X DELETE "repos/$REPO/issues/$n/labels/ajustar" >/dev/null
    echo "PR #$n: não deu"; return
  fi
  python3 -I - "$w/propostas/$slug/proposta.json" <<'PY'
import json, sys
p = sys.argv[1]; m = json.load(open(p)); m["ajustado"] = True
open(p, "w").write(json.dumps(m, ensure_ascii=False, indent=2) + "\n")
PY
  ( cd "$w" && git add Legislacao.lean Legislacao "propostas/$slug" \
    && git_robo commit -q -m "Ajusta o Lean à lei publicada" -m "Escrito pelo Claude no servidor." \
    && git_robo push -q origin "HEAD:$ramo" ) || { gh pr comment "$n" -R "$REPO" --body "Ajustei, mas não consegui enviar." >/dev/null; return; }
  gh pr comment "$n" -R "$REPO" --body-file "$w/.resumo-ajuste.md" >/dev/null
  gh api -X DELETE "repos/$REPO/issues/$n/labels/ajustar" >/dev/null
  echo "PR #$n: ajustado"
  git -C "$AQUI/repo" worktree remove --force "$w"
}

if [ "${1:-}" = "--todos" ]; then
  for n in $(gh issue list -R "$REPO" --label escrever --state open --json number -q '.[].number'); do um "$n"; done
  for n in $(gh pr list -R "$REPO" --label ajustar --state open --json number -q '.[].number'); do ajustar "$n"; done
elif [ "${1:-}" = pr ] && [[ "${2:-}" =~ ^[0-9]+$ ]]; then
  ajustar "$2"
elif [[ "${1:-}" =~ ^[0-9]+$ ]]; then
  um "$1"
else
  echo "uso: escrever.sh <número> | pr <número> | --todos"; exit 2
fi
