#!/usr/bin/env bash
# Escreve em Lean o projeto de um aviso do radar e abre o pull request de proposta.
#
#   escrever.sh <número do aviso>   (chamado pelo gatilho, quando o GitHub avisa)
#   escrever.sh --todos             (conferência de reserva: todos os avisos com a etiqueta "escrever")
#
# Só trabalha em aviso aberto cuja etiqueta "escrever" foi posta pelo dono ou pelo radar (o robô do
# próprio repositório). Um aviso por vez; os outros esperam na fila.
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

etiquetado_pelo_dono() {
  local quem
  quem=$(gh api "repos/$REPO/issues/$1/events" --paginate \
    -q '.[] | select(.event=="labeled" and .label.name=="escrever") | .actor.login' 2>/dev/null | tail -1)
  [ "$quem" = "$DONO" ] || [ "$quem" = "github-actions[bot]" ]
}

um() {
  chave   # a chave dura 1 hora; pega outra a cada aviso
  local n=$1 info estado etiquetas
  info=$(gh issue view "$n" -R "$REPO" --json state,labels,title,body) || { echo "#$n: não achei"; return; }
  estado=$(jq -r .state <<<"$info")
  etiquetas=$(jq -r '[.labels[].name] | join(",")' <<<"$info")
  if [ "$estado" != OPEN ] || [[ ",$etiquetas," != *",escrever,"* ]]; then
    echo "#$n: fechado ou sem a etiqueta escrever ($etiquetas)"; return
  fi
  if ! etiquetado_pelo_dono "$n"; then
    echo "#$n: a etiqueta não foi posta por $DONO nem pelo radar; ignoro"; return
  fi

  gh issue edit "$n" -R "$REPO" --remove-label escrever --add-label escrevendo >/dev/null
  gh issue comment "$n" -R "$REPO" --body "Comecei a escrever o Lean deste projeto. Leva até uma hora." >/dev/null

  local w="$AQUI/trabalho/$n" saida=0
  if [ "${PULAR_CLAUDE:-}" = 1 ] && [ -d "$w" ]; then
    echo "#$n: PULAR_CLAUDE=1, só confiro o que já está em $w"
  else
  git_robo -C "$AQUI/repo" fetch -q origin
  git -C "$AQUI/repo" worktree remove --force "$w" 2>/dev/null; rm -rf "$w"
  git -C "$AQUI/repo" worktree add -q --detach "$w" origin/main
  cp -r "$AQUI/repo/.lake" "$w/" 2>/dev/null   # aproveita o que já foi compilado
  { echo "# Aviso #$n do radar: $(jq -r .title <<<"$info")"; echo; jq -r .body <<<"$info"; } > "$w/.aviso.md"

  echo "#$n: chamando o Claude em $w"
  ( cd "$w" && timeout 60m env -u GH_TOKEN -u GITHUB_TOKEN claude -p \
      --allowedTools "Read,Write,Edit,Glob,Grep,Bash(curl:*),Bash(pdftotext:*),Bash(python3:*),Bash(lake:*),Bash(ls:*),Bash(mkdir:*),Bash(head:*),Bash(grep:*),Bash(wc:*)" \
      --disallowedTools "Bash(gh:*),Bash(git:*),Bash(ssh:*),Bash(scp:*),Bash(rm:*),Bash(sudo:*)" \
      < "$AQUI/tarefa.md" > "$AQUI/logs/claude-$n.txt" 2>&1 )
  saida=$?
  echo "#$n: Claude terminou com $saida"
  fi
  chave   # o Claude pode levar quase 1 hora

  local motivo=""
  if [ -f "$w/.nao-da.md" ]; then
    motivo="O Claude achou que não dá para escrever este projeto em Lean:

$(cat "$w/.nao-da.md")"
  elif [ $saida -ne 0 ]; then
    motivo="O Claude parou com erro ($saida; 124 é tempo esgotado). Fim do registro:

\`\`\`
$(tail -c 1500 "$AQUI/logs/claude-$n.txt")
\`\`\`"
  else
    # Só estes arquivos podem mudar.
    local fora
    fora=$(cd "$w" && git status --porcelain -uall | awk '{print $2}' \
      | grep -vE '^\.(aviso|resumo-pr|nao-da|corpo-pr)\.md$|^\.baixa/' \
      | grep -vE '^(Legislacao\.lean|Legislacao/[A-Za-z0-9_]+\.lean|propostas/[a-z0-9-]+/(autografo\.txt|proposta\.json)|propostas/[a-z0-9-]+/)$')
    if [ -n "$fora" ]; then motivo="O Claude mexeu em arquivos que não devia: $fora"; fi
    if [ -z "$motivo" ] && grep -rqE '\bsorry\b|\badmit\b|^axiom ' "$w/Legislacao"; then motivo="Ficou um sorry, admit ou axiom no Lean."; fi
    local m_erros
    if [ -z "$motivo" ] && ! m_erros=$(python3 -I "$AQUI/conferir_manifesto.py" "$w"); then
      motivo="O proposta.json veio errado:

$m_erros"
    fi
    if [ -z "$motivo" ] && [ ! -s "$w/.resumo-pr.md" ]; then motivo="Faltou o texto do pull request (.resumo-pr.md)."; fi
    if [ -z "$motivo" ]; then
      if ! (cd "$w" && lake build > "$AQUI/logs/lake-$n.txt" 2>&1); then
        motivo="O Lean não passou:

\`\`\`
$(grep -A5 error "$AQUI/logs/lake-$n.txt" | head -30)
\`\`\`"
      elif ! (cd "$w" && python3 -m unittest discover -s .github/robo -p 'teste_*.py' > "$AQUI/logs/testes-$n.txt" 2>&1); then
        motivo="Os testes do robô não passaram."
      fi
    fi
  fi

  if [ -n "$motivo" ]; then
    gh issue edit "$n" -R "$REPO" --remove-label escrevendo --add-label "não deu" >/dev/null
    gh issue comment "$n" -R "$REPO" --body "$motivo" >/dev/null
    echo "#$n: não deu"
    return
  fi

  local slug titulo ramo
  slug=$(cd "$w" && git status --porcelain -uall propostas | awk '{print $2}' | sed -E 's#propostas/([^/]+)/.*#\1#' | head -1)
  titulo=$(head -1 "$w/.resumo-pr.md" | sed 's/^# *//')
  ramo="proposta/$slug"
  (
    cd "$w" && git switch -q -c "$ramo" && git add Legislacao.lean Legislacao propostas \
    && git_robo commit -q -m "$titulo" -m "Escrito pelo Claude no servidor a partir do aviso #$n do radar." \
    && git_robo push -q origin "$ramo"
  ) || { gh issue comment "$n" -R "$REPO" --body "Escrevi, mas não consegui enviar o ramo." >/dev/null; return; }
  { tail -n +2 "$w/.resumo-pr.md"; echo; echo "Escrito pelo Claude no servidor, a partir do aviso #$n do radar. **Confira o texto oficial antes de aprovar.**"; } > "$w/.corpo-pr.md"
  local url
  url=$(gh pr create -R "$REPO" --draft --base main --head "$ramo" --label proposta \
          --title "$titulo" --body-file "$w/.corpo-pr.md")
  gh issue edit "$n" -R "$REPO" --remove-label escrevendo --add-label escrito >/dev/null
  gh issue comment "$n" -R "$REPO" --body "Pull request em rascunho: $url" >/dev/null
  echo "#$n: $url"
  git -C "$AQUI/repo" worktree remove --force "$w"
}

if [ "${1:-}" = "--todos" ]; then
  for n in $(gh issue list -R "$REPO" --label escrever --state open --json number -q '.[].number'); do um "$n"; done
elif [[ "${1:-}" =~ ^[0-9]+$ ]]; then
  um "$1"
else
  echo "uso: escrever.sh <número> | --todos"; exit 2
fi
