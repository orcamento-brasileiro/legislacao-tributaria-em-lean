"""Robô dos projetos de lei.

Para cada pull request aberto com a etiqueta "proposta":

1. pergunta à Câmara e ao Senado em que pé está o projeto e troca a etiqueta de situação;
2. escreve no PR cada votação nova, com o placar;
3. quando o projeto vira lei, traz a versão principal para o ramo, baixa o texto publicado no Diário
   Oficial e compara com o texto que foi à sanção, dispositivo por dispositivo. Se os dispositivos de
   que o Lean depende saíram iguais, põe a data de publicação, roda o Lean e, se passar, junta o PR.
   Se algum foi vetado ou mudou, ou se a versão principal mudou os mesmos trechos de uma regra, não
   junta: põe a etiqueta "ajustar" e o escritor de Lean resolve;
4. se juntou algum PR, roda o Lean na versão principal, com tudo junto. Se não passar, abre um aviso;
5. fecha o aviso do radar de cada projeto juntado.

Depois de juntar, continua olhando a lei: se o Congresso derrubar um veto, abre um aviso com o
texto que voltou.

Uso:  python robo.py            (no GitHub Actions, com GH_TOKEN)
      python robo.py --seco     (só mostra o que faria, sem escrever nada no GitHub)
      python robo.py --seco --ramo proposta/pl-6155-2026   (testa um ramo local, sem PR)
"""

from __future__ import annotations

import argparse
import difflib
import http.client
import json
import os
import re
import subprocess
import sys
import tempfile
import time
import urllib.error
import urllib.parse
import urllib.request
from datetime import date, timedelta
from pathlib import Path

import lean
import radar
import texto

CAMARA = "https://dadosabertos.camara.leg.br/api/v2"
SENADO = "https://legis.senado.leg.br/dadosabertos"
AGENTE = "robo-legislacao-tributaria-em-lean (+https://github.com/orcamento-brasileiro/legislacao-tributaria-em-lean)"

SITUACOES = {
    "na Câmara": "1d76db",
    "no Senado": "5319e7",
    "esperando o presidente": "fbca04",
    "virou lei": "0e8a16",
    "vetado inteiro": "b60205",
    "arquivado": "6a737d",
}
REVISAO = "precisa de revisão"
AJUSTAR = "ajustar"  # a lei saiu diferente, ou há conflito com a versão principal: o escritor ajusta o Lean
PROPOSTA = "proposta"
MARCA = "<!-- estado do robô: {} -->"
QUEM = ("-c", "user.name=robo-propostas", "-c", "user.email=robo-propostas@users.noreply.github.com")

SECO = False
RAIZ = Path(__file__).resolve().parents[2]


# ---------------------------------------------------------------- rede


class Indisponivel(Exception):
    """O site não respondeu. É diferente de responder que não há nada (404)."""


_FORA_DO_AR: set[str] = set()  # sites que já falharam nesta rodada: não adianta insistir


def baixar(url: str, json_: bool = True, tentativas: int = 3, espera: int = 45):
    """Devolve o conteúdo, `None` se a página não existe, ou levanta `Indisponivel`.

    Quem chama não pode tratar "não respondeu" como "não tem nada": foi assim que projetos à espera
    do presidente voltaram para "na Câmara". Um site que não responde sai do resto da rodada, para
    ela não passar horas esperando.
    """
    site = urllib.parse.urlsplit(url).netloc
    if site in _FORA_DO_AR:
        raise Indisponivel(f"{site} não respondeu nesta rodada")
    caiu = False
    for i in range(tentativas):
        if i:
            time.sleep(5 * i)
        try:
            req = urllib.request.Request(url, headers={"User-Agent": AGENTE, "Accept": "application/json"})
            with urllib.request.urlopen(req, timeout=espera) as r:
                dados = r.read()
            if json_:
                return json.loads(dados)
            try:
                return dados.decode("utf-8")
            except UnicodeDecodeError:
                # O Planalto. Em latin-1, as aspas curvas se perdem e o que muda em outra lei se
                # mistura com a lei.
                return dados.decode("cp1252", errors="replace")
        except urllib.error.HTTPError as e:
            if e.code == 404:
                return None
            erro, caiu = e, False
        except json.JSONDecodeError as e:
            erro, caiu = e, False
        except (OSError, http.client.HTTPException) as e:  # inclui conexão derrubada e tempo esgotado
            erro, caiu = e, True
    if caiu:
        _FORA_DO_AR.add(site)
    raise Indisponivel(f"{url}: {erro}")


def baixar_ou_nada(url: str, json_: bool = True):
    """Para o que pode ficar para a próxima rodada sem estragar nada (radar e vetos)."""
    try:
        return baixar(url, json_)
    except Indisponivel as e:
        avisar(str(e))
        return None


def avisar(msg: str) -> None:
    """Aparece no resumo da rodada no GitHub, sem marcar a rodada como falha."""
    print(f"::warning::{msg}")


# ---------------------------------------------------------------- GitHub


def gh(*args: str, entrada: str | None = None, escreve: bool = False) -> str:
    if escreve and SECO:
        print("  [seco] gh " + " ".join(args)[:300])
        return ""
    r = subprocess.run(["gh", *args], input=entrada, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"gh {' '.join(args)}: {r.stderr.strip()}")
    return r.stdout


def git(*args: str, cwd: Path, escreve: bool = False) -> str:
    if escreve and SECO:
        print("  [seco] git " + " ".join(args))
        return ""
    r = subprocess.run(["git", *args], cwd=cwd, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError(f"git {' '.join(args)}: {r.stderr.strip()}")
    return r.stdout


_CHAMAR: dict[str, list[int]] = {"avisos": [], "prs": []}


def chamar_escritor(tipo: str, numero: int) -> None:
    """Anota o aviso ("avisos") ou pull request ("prs") que acabou de ganhar etiqueta para o escritor.
    A busca por etiqueta do GitHub demora alguns segundos para mostrar o que mudou, então a rotina
    não pode depender só dela. Grava na hora: se o robô falhar depois, o chamado não se perde."""
    if SECO:
        return
    _CHAMAR[tipo].append(numero)
    if saida := os.environ.get("GITHUB_OUTPUT"):
        with open(saida, "a") as f:  # o GitHub fica com a última linha de cada nome
            f.write(f"{tipo}={' '.join(map(str, _CHAMAR[tipo]))}\n")


def garantir_etiquetas() -> None:
    existentes = {e["name"] for e in json.loads(gh("label", "list", "--limit", "200", "--json", "name"))}
    cores = {**SITUACOES, REVISAO: "d93f0b", AJUSTAR: "e99695", PROPOSTA: "c5def5", radar.RADAR: "0052cc"}
    for nome, cor in cores.items():
        if nome not in existentes:
            gh("label", "create", nome, "--color", cor, escreve=True)


def comentar(pr: int, corpo: str) -> None:
    print(f"  comentário no PR #{pr}:\n" + "\n".join("    " + l for l in corpo.splitlines()))
    gh("pr", "comment", str(pr), "--body-file", "-", entrada=corpo, escreve=True)


def ler_estado(corpo_pr: str) -> dict:
    m = re.search(r"<!-- estado do robô: (\{.*?\}) -->", corpo_pr or "", re.S)
    return json.loads(m.group(1)) if m else {}


def gravar_estado(pr: int, corpo_pr: str, estado: dict) -> None:
    marca = MARCA.format(json.dumps(estado, ensure_ascii=False, sort_keys=True))
    if re.search(r"<!-- estado do robô: .*? -->", corpo_pr or "", re.S):
        novo = re.sub(r"<!-- estado do robô: .*? -->", lambda _: marca, corpo_pr, flags=re.S)
    else:
        novo = (corpo_pr or "").rstrip() + "\n\n" + marca + "\n"
    if novo != corpo_pr:
        gh("pr", "edit", str(pr), "--body-file", "-", entrada=novo, escreve=True)


def trocar_situacao(pr: int, atuais: list[str], nova: str) -> None:
    tirar = [e for e in atuais if e in SITUACOES and e != nova]
    args = ["pr", "edit", str(pr), "--add-label", nova]
    for e in tirar:
        args += ["--remove-label", e]
    gh(*args, escreve=True)


# ---------------------------------------------------------------- Câmara e Senado


def parecidas(a: str, b: str) -> float:
    return difflib.SequenceMatcher(None, texto.normalizar(a), texto.normalizar(b), autojunk=False).ratio()


def achar_na_camara(m: dict) -> int | None:
    """O número interno da Câmara de um projeto que começou no Senado e chegou lá depois."""
    s = m.get("senado")
    if not s:
        return None
    r = baixar(f"{CAMARA}/proposicoes?siglaTipo={s['sigla']}&numero={s['numero']}&ano={s['ano']}") or {}
    return next((p["id"] for p in r.get("dados") or [] if parecidas(p.get("ementa") or "", m["ementa"]) >= 0.6), None)


def consultar(m: dict, camara: int | None) -> dict:
    info: dict = {"votacoes": [], "camara": None, "senado": None}
    if camara:
        c = camara
        prop = baixar(f"{CAMARA}/proposicoes/{c}")
        tram = baixar(f"{CAMARA}/proposicoes/{c}/tramitacoes") or {"dados": []}
        vot = baixar(f"{CAMARA}/proposicoes/{c}/votacoes") or {"dados": []}
        info["camara"] = {
            "situacao": ((prop or {}).get("dados", {}).get("statusProposicao") or {}).get("descricaoSituacao") or "",
            "tramitacoes": sorted(tram["dados"], key=lambda t: t["dataHora"]),
        }
        for v in vot["dados"]:
            d = v["descricao"]
            if re.match(r"(Aprovad|Rejeitad)[oa]s? (o|a)s? [Rr]equerimento|Alteração do Regime", d):
                continue
            placar = re.search(r"Sim: (\d+); Não: (\d+)(?:; Abstenç(?:ão|ões): (\d+))?", d)
            info["votacoes"].append({
                "id": f"camara:{v['id']}", "casa": "Câmara", "data": v["data"],
                "resultado": "aprovou" if v.get("aprovacao") == 1 else "rejeitou" if v.get("aprovacao") == 0 else "",
                "descricao": d,
                "placar": placar.groups() if placar else None,
            })
    s = m.get("senado")
    if s:
        lista = baixar(f"{SENADO}/processo?sigla={s['sigla']}&numero={s['numero']}&ano={s['ano']}") or []
        if lista:
            p = lista[0]
            info["senado"] = {"situacao": p.get("situacaoAtual") or "", "tramitando": p.get("tramitando"),
                              "codigoMateria": p.get("codigoMateria"), "norma": p.get("normaGerada")}
            for v in baixar(f"{SENADO}/votacao?codigoMateria={p['codigoMateria']}") or []:
                votos = [x.get("siglaVotoParlamentar") for x in v.get("votos") or []]
                placar = (str(votos.count("Sim")), str(votos.count("Não")), str(votos.count("Abstenção"))) if votos else None
                info["votacoes"].append({
                    "id": f"senado:{v['codigoSessaoVotacao']}", "casa": "Senado", "data": v["dataSessao"],
                    "resultado": {"A": "aprovou", "R": "rejeitou"}.get(v.get("resultadoVotacao"), ""),
                    "descricao": v.get("descricaoVotacao") or "",
                    "placar": placar,
                })
    info["votacoes"].sort(key=lambda v: (v["data"], v["id"]))
    return info


NORMAS = {"Lei Complementar": "LCP", "Emenda Constitucional": "EMC", "Lei": "LEI"}


def ler_norma(nome: str | None) -> tuple[str, int, int] | None:
    """"Lei Complementar nº 242 de 18/12/2026" -> ("LCP", 242, 2026)."""
    m = re.match(r"(Lei Complementar|Emenda Constitucional|Lei) nº ([\d.]+) de \d{2}/\d{2}/(\d{4})", nome or "")
    return (NORMAS[m.group(1)], int(m.group(2).replace(".", "")), int(m.group(3))) if m else None


def listar_leis(tipo: str, ano: int, desde: str) -> list[dict]:
    r = baixar(f"{SENADO}/legislacao/lista?tipo={tipo}&ano={ano}&dataInicio={desde}") or {}
    return (((r.get("ListaDocumento") or {}).get("documentos") or {}).get("documento")) or []


def achar_lei(m: dict, norma: str | None) -> dict | None:
    """A lei em que o projeto virou.

    O Senado diz o número da norma na ficha do projeto. Se ainda não disse, procura uma com a mesma
    ementa. A ementa sozinha não basta: ela pode mudar até a sanção (a do PLP 321/2026 mudou).
    """
    achada = None
    lida = ler_norma(norma)
    if lida:
        tipo, numero, ano = lida
        achada = next((d for d in listar_leis(tipo, ano, f"{ano}0101") if int(d["numero"]) == numero), None)
    else:
        desde = m.get("desde", "2000-01-01")
        tipo = {"lcp": "LCP", "emc": "EMC"}.get(m.get("tipo"), "LEI")
        candidatas = []
        for ano in range(int(desde[:4]), date.today().year + 1):
            ini = desde.replace("-", "") if ano == int(desde[:4]) else f"{ano}0101"
            candidatas += listar_leis(tipo, ano, ini)
        notas = [(parecidas(m["ementa"], d.get("ementa", "")), i) for i, d in enumerate(candidatas)]
        if notas and max(notas)[0] >= 0.9:
            achada = candidatas[max(notas)[1]]
    if not achada:
        return None
    pubs = publicacoes(baixar(f"{SENADO}/legislacao/{achada['id']}"))
    original = publicacao_original(pubs)
    dia, mes, ano = (original or {"data": achada["dataassinatura"]})["data"].split("/")
    return {"numero": int(achada["numero"]), "assinatura": achada["dataassinatura"], "nome": achada["normaNome"],
            "publicacao": [int(ano), int(mes), int(dia)], "senado": achada["id"],
            "binario": (original or {}).get("idBinario"),
            "retificacoes": sorted({p["data"] for p in pubs if p.get("tipo") == "RET"})}


def publicacoes(ficha: dict | None) -> list[dict]:
    """O que saiu no Diário Oficial sobre a lei, pela ficha dela no Senado."""
    documentos = (((ficha or {}).get("DetalheDocumento") or {}).get("documentos") or {}).get("documento")
    return ((documentos or [{}])[0].get("publicacoes") or {}).get("publicacao") or []


def publicacao_original(pubs: list[dict]) -> dict | None:
    """O texto da lei (tipo PUB). Os anexos (ANX) e as retificações (RET) vêm na mesma lista, às vezes
    antes, e o anexo também se chama "Publicação Original de Anexo"."""
    return next((p for p in pubs if p.get("tipo") == "PUB"), None)


def texto_publicado(m: dict, lei: dict) -> tuple[str, str] | None:
    """O texto do Diário Oficial: primeiro pela cópia do Senado, depois pelo Planalto."""
    fontes = []
    if lei.get("binario"):
        fontes.append(f"https://legis.senado.leg.br/norma/{lei['senado']}/publicacao/{lei['binario']}")
    fontes.append(url_planalto(m, lei))
    for url in fontes:
        pagina = baixar_ou_nada(url, json_=False)
        if pagina and len(texto.artigos(texto.html_para_texto(pagina))) > 0:
            return texto.html_para_texto(pagina), url
    # Nos primeiros dias é normal o texto ainda não estar lá. Depois disso, algo quebrou.
    if (date.today() - date(*lei["publicacao"])).days > 2:
        raise RuntimeError(f"não consegui ler o texto da {lei['nome']} em nenhuma fonte: {', '.join(fontes)}")
    return None


def url_planalto(m: dict, lei: dict) -> str:
    ano = int(lei["assinatura"].split("/")[2])
    if m.get("tipo") == "lcp":
        return f"https://www.planalto.gov.br/ccivil_03/leis/lcp/lcp{lei['numero']}.htm"
    if m.get("tipo") == "emc":   # emenda à Constituição: promulgada pelo Congresso, sem sanção
        return f"https://www.planalto.gov.br/ccivil_03/constituicao/emendas/emc/emc{lei['numero']}.htm"
    q = 2023 + 4 * ((ano - 2023) // 4)
    return f"https://www.planalto.gov.br/ccivil_03/_ato{q}-{q + 3}/{ano}/lei/l{lei['numero']}.htm"


def situacao(info: dict, lei: dict | None, comecou_na_camara: bool = True) -> str:
    cam = (info.get("camara") or {}).get("situacao", "")
    sen = (info.get("senado") or {}).get("situacao", "")
    despachos = " ".join(t["despacho"] for t in (info.get("camara") or {}).get("tramitacoes", [])[-15:])
    if lei or (info.get("senado") or {}).get("norma"):
        return "virou lei"
    if "VETAD" in sen.upper() and "TOTAL" in sen.upper():
        return "vetado inteiro"
    if "ARQUIVAD" in (sen + " " + cam).upper():
        return "arquivado"
    if "SANÇÃO" in sen.upper() or "Aguardando Sanção" in cam or re.search(r"à sanção", despachos):
        return "esperando o presidente"
    if (info.get("senado") or {}).get("tramitando") == "Sim":
        return "no Senado"
    if comecou_na_camara and "APROVAD" in sen.upper():  # aprovado, mas o Senado ainda não mandou adiante
        return "no Senado"
    return "na Câmara"


# ---------------------------------------------------------------- textos


def texto_votacao(v: dict) -> str:
    placar = ""
    if v["placar"]:
        sim, nao, abst = v["placar"]
        placar = f" — {sim} a favor, {nao} contra" + (f", {abst} abstenções" if abst and abst != "0" else "")
    else:
        placar = ""
    dia = "/".join(reversed(v["data"].split("-")))
    return f"- **{dia}, {v['casa']}** ({v['resultado'] or 'resultado não informado'}){placar}: {v['descricao']}"


def comentario_votacoes(votacoes: list[dict], primeira: bool) -> str:
    """As votações com placar em cima; as simbólicas (emendas, destaques) recolhidas."""
    com = [v for v in votacoes if v["placar"]]
    sem = [v for v in votacoes if not v["placar"]]
    linhas = ["## Votações" if primeira else "## Votação nova", ""]
    linhas += [texto_votacao(v) for v in com]
    if sem:
        if com:
            linhas += ["", f"<details><summary>Votações simbólicas, sem placar ({len(sem)})</summary>", ""]
        linhas += [texto_votacao(v) for v in sem]
        if com:
            linhas += ["", "</details>"]
    return "\n".join(linhas)


def ler_manifesto(raiz: Path) -> tuple[Path, dict] | None:
    """O proposta.json do projeto deste ramo: o que o ramo mudou em relação à versão principal."""
    mudados = git("diff", "--name-only", "origin/main...HEAD", cwd=raiz).split()
    achados = sorted({raiz / p for p in mudados if re.fullmatch(r"propostas/[^/]+/proposta\.json", p)})
    achados = [a for a in achados if a.exists()]
    return (achados[0], json.loads(achados[0].read_text())) if achados else None


# ---------------------------------------------------------------- a versão principal andou

# Um conflito como o git escreve com merge.conflictStyle=diff3: o ramo, como era antes, a principal.
_CONFLITO = re.compile(
    r"^<{7} .*\n(?P<ramo>(?:.*\n)*?)\|{7} .*\n(?P<antes>(?:.*\n)*?)={7}\n(?P<principal>(?:.*\n)*?)>{7} .*\n", re.M)


def juntar_imports(fonte: str) -> str | None:
    """Resolve os conflitos que são só linhas de `import`: fica o que cada lado acrescentou e sai o que
    cada lado tirou. A ordem dos `import` não muda nada no Lean. Se houver conflito em qualquer outra
    coisa, devolve `None`: escolher entre duas regras não é trabalho do robô."""
    so_imports = True

    def resolver(c: re.Match) -> str:
        nonlocal so_imports
        ramo, antes, principal = (c[lado].splitlines() for lado in ("ramo", "antes", "principal"))
        if any(l.strip() and not re.fullmatch(r"import [\w.]+\s*", l) for l in ramo + antes + principal):
            so_imports = False
            return c[0]
        fica = [l for l in principal if l in ramo or l not in antes]
        fica += [l for l in ramo if l not in antes and l not in principal]
        return "".join(l + "\n" for l in fica)

    novo, n = _CONFLITO.subn(resolver, fonte)
    return novo if n and so_imports else None


def trazer_principal(pasta: Path) -> list[str]:
    """Junta a versão principal ao ramo, para o Lean rodar com as duas coisas e o GitHub conseguir
    juntar depois. Devolve os arquivos em conflito que o robô não sabe resolver; nesse caso, o ramo
    fica como estava."""
    git("fetch", "origin", "main", cwd=pasta)
    try:
        git(*QUEM, "-c", "merge.conflictStyle=diff3", "merge", "--no-ff", "-m", "Traz a versão principal",
            "origin/main", cwd=pasta)
        return []
    except RuntimeError:
        abertos = git("diff", "--name-only", "--diff-filter=U", cwd=pasta).split()
        if not abertos:  # falhou por outro motivo
            raise
    resolvidos = {a: juntar_imports((pasta / a).read_text()) if (pasta / a).is_file() else None for a in abertos}
    na_regra = sorted(a for a, novo in resolvidos.items() if novo is None)
    if na_regra:
        git("merge", "--abort", cwd=pasta)
        return na_regra
    for a, novo in resolvidos.items():
        (pasta / a).write_text(novo)
    git("add", *abertos, cwd=pasta)
    git(*QUEM, "commit", "--no-edit", cwd=pasta)
    print("  conflito só nos imports, resolvido: " + ", ".join(abertos))
    return []


# ---------------------------------------------------------------- quando vira lei


def aplicar_lei(pasta: Path, manifesto_path: Path, m: dict, lei: dict, publicado: str,
                conflitos: list[str]) -> dict:
    """Compara o texto publicado com o enviado. Se nada de que o Lean depende foi vetado ou mudou,
    põe a data e a situação nas marcas do projeto e roda o Lean. Se foi, ou se o ramo tem conflito
    com a versão principal, guarda o texto publicado em `publicado.txt` e devolve `ajustar`: o
    escritor ajusta o Lean à lei que saiu."""
    projeto = manifesto_path.parent.name
    enviado = (pasta / m["textoEnviado"]).read_text()
    cmp = texto.comparar(enviado, publicado)
    arquivos = [pasta / p for p in m["modulos"]]
    fontes = {a: a.read_text() for a in arquivos}
    deps = set().union(*(lean.dependencias(f, projeto) for f in fontes.values()))
    res = {"comparacao": cmp, "problemas": sorted(d for d in deps if d in cmp["diferentes"]),
           "vetados_no_lean": sorted({d for f in fontes.values() for d in lean.atingidos(f, projeto, cmp["vetados"])}),
           "conflitos": conflitos, "ajustar": False, "lean": None}
    if cmp["artigos_publicados"] == 0:
        res["problemas"] = ["não consegui ler os artigos do texto publicado"]
        return res
    m["lei"] = {**lei, "vetados": cmp["vetados"]}
    if m.get("ajustado"):  # o escritor já ajustou o Lean ao texto publicado (e o servidor conferiu)
        res["problemas"], res["vetados_no_lean"] = [], []
    if res["problemas"] or res["vetados_no_lean"] or res["conflitos"]:
        res["ajustar"] = True
        (manifesto_path.parent / "publicado.txt").write_text(publicado)
        manifesto_path.write_text(json.dumps(m, ensure_ascii=False, indent=2) + "\n")
        return res
    a, me, d = lei["publicacao"]
    marcas = {"publicacao": 0, "situacao": 0}
    for arq, fonte in fontes.items():
        novo = fonte
        if lean.tem(novo, "publicacao", projeto):
            novo = lean.por_publicacao(novo, projeto, a, me, d)
            marcas["publicacao"] += 1
        if lean.tem(novo, "situacao", projeto):
            novo = lean.por_situacao(novo, projeto, f"{lei['nome']}, publicada em {d:02d}/{me:02d}/{a}")
            marcas["situacao"] += 1
        if novo != fonte:
            arq.write_text(novo)
    if marcas != {"publicacao": 1, "situacao": 1}:
        res["problemas"] = [f"as marcas @publicacao e @situacao de {projeto} devem aparecer uma vez cada ({marcas})"]
        return res
    manifesto_path.write_text(json.dumps(m, ensure_ascii=False, indent=2) + "\n")
    r = subprocess.run(["lake", "build"], cwd=pasta, capture_output=True, text=True)
    res["lean"] = {"ok": r.returncode == 0, "saida": (r.stdout + r.stderr)[-3000:]}
    return res


def relatorio(m: dict, lei: dict, res: dict) -> str:
    cmp = res["comparacao"]
    linhas = [f"## {'A' if m['nome'].startswith('PEC') else 'O'} {m['nome']} virou a {lei['nome']}", "",
              f"Texto publicado: {lei.get('fonte') or url_planalto(m, lei)}", ""]
    if cmp["vetados"]:
        linhas += [f"**Vetados ({len(cmp['vetados'])}):** " + ", ".join(cmp["vetados"]), ""]
    else:
        linhas += ["**Sem vetos.**", ""]
    if lei.get("retificacoes"):
        linhas += [f"O Diário Oficial publicou retificação em {', '.join(lei['retificacoes'])}. A comparação usa o "
                   "texto original; vale ler a retificação.", ""]
    if res["ajustar"]:
        if res["problemas"] or res["vetados_no_lean"]:
            linhas += ["**Não juntei: a lei saiu diferente em pontos de que o Lean depende.** Pedi ao escritor "
                       "para ajustar o Lean ao texto publicado (guardado em `publicado.txt`).", ""]
        if res["conflitos"]:
            linhas += ["**Não juntei: a versão principal e este pull request mudaram os mesmos trechos** de "
                       + ", ".join(f"`{a}`" for a in res["conflitos"]) + ". Pedi ao escritor para pôr as duas "
                       "mudanças juntas.", ""]
        if res["vetados_no_lean"]:
            linhas += ["Vetados e usados pelo Lean: " + ", ".join(res["vetados_no_lean"]), ""]
        if res["problemas"]:
            linhas += ["Diferentes do texto que foi à sanção e usados pelo Lean: " + ", ".join(res["problemas"]), ""]
    elif res["problemas"]:
        linhas += ["**Parei.** " + "; ".join(res["problemas"]), ""]
    outros = [d for d in cmp["diferentes"] if d not in res["problemas"]]
    if outros:
        linhas += [f"Outros dispositivos com texto diferente, que o Lean não usa ({len(outros)}): "
                   + ", ".join(outros[:40]), ""]
    if res["lean"] is not None:
        if res["lean"]["ok"]:
            linhas += ["O Lean passou com o texto da lei e a versão principal."]
        else:
            linhas += ["**O Lean não passou com a data da lei e a versão principal.** Não juntei.", "",
                       "```", res["lean"]["saida"][-1500:], "```"]
    return "\n".join(linhas)


# ---------------------------------------------------------------- um PR


def cuidar(pr: dict) -> None:
    numero, ramo = pr["number"], pr["headRefName"]
    etiquetas = [e["name"] for e in pr["labels"]]
    print(f"PR #{numero} ({ramo})")
    estado = ler_estado(pr["body"])
    with tempfile.TemporaryDirectory() as tmp:
        pasta = Path(tmp) / "ramo"
        git("fetch", "origin", ramo, cwd=RAIZ)
        git("worktree", "add", "--detach", str(pasta), f"origin/{ramo}", cwd=RAIZ)
        try:
            achado = ler_manifesto(pasta)
            if not achado:
                print("  sem propostas/*/proposta.json; nada a fazer")
                return
            mpath, m = achado
            if "modulos" not in m:
                print("  proposta no formato antigo (arquivo próprio); pulo")
                return
            camara = m.get("camara") or estado.get("camara") or achar_na_camara(m)
            info = consultar(m, camara)
            norma = (info["senado"] or {}).get("norma")
            comecou_na_camara = bool(m.get("camara"))
            lei = None
            if norma or estado.get("situacao") in ("esperando o presidente", "virou lei") or \
                    situacao(info, None, comecou_na_camara) == "esperando o presidente":
                lei = achar_lei(m, norma)
            nova = situacao(info, lei, comecou_na_camara)
            print(f"  situação: {nova}" + (f" ({lei['nome']})" if lei else ""))

            if nova not in etiquetas:
                trocar_situacao(numero, etiquetas, nova)
            vistos = set(estado.get("votacoes", []))
            novas = [v for v in info["votacoes"] if v["id"] not in vistos]
            if novas:
                comentar(numero, comentario_votacoes(novas, primeira=not vistos))
            if nova != estado.get("situacao") and estado.get("situacao"):
                comentar(numero, f"Situação mudou: **{estado['situacao']}** → **{nova}**.")
            estado["votacoes"] = sorted(vistos | {v["id"] for v in novas})
            estado["situacao"] = nova
            if camara and not m.get("camara"):
                estado["camara"] = camara
            # Guarda já: se o resto falhar, a próxima rodada não repete os comentários.
            gravar_estado(numero, pr["body"], estado)

            if lei and estado.get("lei") != lei["numero"] and AJUSTAR not in etiquetas:
                virar_lei(pr, pasta, mpath, m, lei, estado)
        finally:
            git("worktree", "remove", "--force", str(pasta), cwd=RAIZ)


def virar_lei(pr: dict, pasta: Path, mpath: Path, m: dict, lei: dict, estado: dict) -> None:
    """Compara com o texto publicado e junta, pede ajuste ou para. Pode ser repetido sem estrago: se
    cair no meio, a próxima rodada continua de onde parou, sem comentar de novo."""
    numero, ramo = pr["number"], pr["headRefName"]
    achado_texto = texto_publicado(m, lei)
    if not achado_texto:
        avisar(f"PR #{numero}: o texto da {lei['nome']} ainda não está disponível; tento na próxima rodada")
        return
    publicado, lei["fonte"] = achado_texto
    conflitos = trazer_principal(pasta)
    res = aplicar_lei(pasta, mpath, m, lei, publicado, conflitos)
    ok = not res["problemas"] and bool((res["lean"] or {}).get("ok"))
    if res["ajustar"] or ok:
        git("add", "-A", cwd=pasta, escreve=True)
        if git("status", "--porcelain", cwd=pasta).strip():
            git(*QUEM, "commit", "-m",
                f"{m['nome']} virou a {lei['nome']}" + (" (texto publicado, falta ajustar)" if res["ajustar"] else ""),
                cwd=pasta, escreve=True)
        git("push", "origin", f"HEAD:{ramo}", cwd=pasta, escreve=True)
    fim = "ajustar" if res["ajustar"] else "pronto" if ok else "parei"
    contado = f"{lei['numero']}:{fim}"
    if res.get("conflitos"):  # se a versão principal andar de novo, o conflito é outro: pode pedir de novo
        contado += ":" + git("rev-parse", "--short", "origin/main", cwd=pasta).strip()
    ja_contou = estado.get("relatorio") == contado
    if fim == "ajustar":
        if ja_contou:  # o escritor já tentou e tirou a etiqueta: pedir de novo daria no mesmo
            print("  o escritor não conseguiu ajustar; espera alguém olhar")
            return
        gh("pr", "edit", str(numero), "--add-label", AJUSTAR, "--add-label", REVISAO, escreve=True)
        chamar_escritor("prs", numero)
    if not ja_contou:
        comentar(numero, relatorio(m, lei, res))
        estado["relatorio"] = contado
        gravar_estado(numero, pr["body"], estado)
    if fim == "ajustar":
        return
    if fim == "parei":
        gh("pr", "edit", str(numero), "--add-label", REVISAO, escreve=True)
    elif m.get("juntarSozinho"):
        juntar(numero)
    estado["lei"] = lei["numero"]
    gravar_estado(numero, pr["body"], estado)


_JUNTADOS: list[int] = []  # os PRs juntados nesta rodada


def juntar(numero: int, tentativas: int = 4) -> None:
    gh("pr", "ready", str(numero), escreve=True)
    for i in range(tentativas):
        try:
            gh("pr", "merge", str(numero), "--squash", "--delete-branch", escreve=True)
            _JUNTADOS.append(numero)
            return
        except RuntimeError:  # logo depois do envio, o GitHub ainda está calculando se dá para juntar
            if i == tentativas - 1:
                raise
            time.sleep(10)


# ---------------------------------------------------------------- depois de juntar: a versão principal


def conferir_principal(juntados: list[int]) -> bool:
    """Roda o Lean na versão principal com tudo o que foi juntado nesta rodada.

    Cada PR passou no Lean sozinho, no ramo dele, e isso não garante que passem juntos. O GitHub não
    confere: o que o robô junta não dispara os outros testes. Se não passar, abre um aviso.
    """
    prs = ", ".join(f"#{n}" for n in juntados)
    git("fetch", "origin", "main", cwd=RAIZ)
    commit = git("rev-parse", "--short", "origin/main", cwd=RAIZ).strip()
    with tempfile.TemporaryDirectory() as tmp:
        pasta = Path(tmp) / "principal"
        git("worktree", "add", "--detach", str(pasta), "origin/main", cwd=RAIZ)
        try:
            r = subprocess.run(["lake", "build"], cwd=pasta, capture_output=True, text=True)
        finally:
            git("worktree", "remove", "--force", str(pasta), cwd=RAIZ)
    if r.returncode == 0:
        print(f"versão principal ({commit}): o Lean passou depois de juntar {prs}")
        return True
    corpo = [f"O robô juntou {prs}, e agora a versão principal ({commit}) não passa no Lean. Cada pull "
             "request tinha passado sozinho; o problema aparece com tudo junto.", "",
             "Enquanto isto não for consertado, os próximos projetos também podem falhar.", "",
             "```", (r.stdout + r.stderr)[-3000:], "```"]
    print(f"::error::a versão principal ({commit}) não passa no Lean depois de juntar {prs}")
    gh("issue", "create", "--title", f"A versão principal não passa no Lean depois de juntar {prs}",
       "--body-file", "-", entrada="\n".join(corpo), escreve=True)
    return False


# ---------------------------------------------------------------- depois de juntar: o aviso do radar


def fechar_avisos(dias: int = 7) -> None:
    """Fecha o aviso de onde veio cada PR juntado há pouco, pelo robô ou à mão. Só os últimos `dias`
    dias: se alguém reabrir um aviso antigo de propósito, o robô não fecha de novo."""
    abertos = {a["number"] for a in json.loads(gh("issue", "list", "--state", "open", "--limit", "200", "--json", "number"))}
    desde = str(date.today() - timedelta(days=dias))
    for pr in json.loads(gh("pr", "list", "--state", "merged", "--label", PROPOSTA, "--limit", "50",
                            "--json", "number,body,mergedAt")):
        m = re.search(r"aviso #(\d+) do radar", pr["body"] or "")
        if m and int(m.group(1)) in abertos and pr["mergedAt"][:10] >= desde:
            print(f"aviso #{m.group(1)}: fecho, o PR #{pr['number']} foi juntado")
            gh("issue", "close", m.group(1), "--reason", "completed", "--comment",
               f"O projeto virou lei e foi juntado no #{pr['number']}.", escreve=True)


# ---------------------------------------------------------------- depois de juntar: vetos derrubados


VETO_DERRUBADO = ("VEP", "VET")  # os tipos de publicação: veto rejeitado em parte ou inteiro


def vigiar_vetos() -> None:
    """Quando um veto cai, o que volta é publicado de novo, e o Senado põe essa publicação na ficha da
    lei. Olha todas as leis, mesmo as que o robô anotou sem veto: a anotação pode ter falhado."""
    for mpath in sorted(RAIZ.glob("propostas/*/proposta.json")):
        m = json.loads(mpath.read_text())
        lei = m.get("lei")
        if not lei or not lei.get("senado") or m.get("tipo") == "emc":  # emenda não passa por veto
            continue
        for p in publicacoes(baixar_ou_nada(f"{SENADO}/legislacao/{lei['senado']}")):
            if p.get("tipo") not in VETO_DERRUBADO:
                continue
            dia = p.get("data") or "data não informada"
            titulo = f"{lei['nome']}: veto derrubado (publicado em {dia})"
            abertos = gh("issue", "list", "--state", "all", "--search", titulo, "--json", "title")
            if titulo in abertos:
                continue
            url = f"https://legis.senado.leg.br/norma/{lei['senado']}"
            if p.get("idBinario"):  # a ficha pode vir sem o texto
                url += f"/publicacao/{p['idBinario']}"
            enviado = (RAIZ / m["textoEnviado"]).read_text()
            voltaram = que_voltaram(lei.get("vetados") or [], enviado, baixar_ou_nada(url, json_=False))
            corpo = [f"O Congresso derrubou veto da {lei['nome']}. O que voltou saiu no Diário Oficial ({dia}):", url, ""]
            if voltaram:
                corpo += ["Vetos que o robô reconheceu nesse texto: " + ", ".join(voltaram), ""]
            corpo += ["O Lean foi escrito com os vetos. Vale ler o texto e ver se o que volta muda alguma conta ou "
                      "algum comentário em " + ", ".join(f"`{a}`" for a in m.get("modulos", [])) + "."]
            print(f"  aviso: {titulo}")
            gh("issue", "create", "--title", titulo, "--body-file", "-", entrada="\n".join(corpo), escreve=True)


def que_voltaram(vetados: list[str], enviado: str, pagina: str | None) -> list[str]:
    """Os dispositivos vetados cujo texto aparece na publicação do que voltou. É só uma ajuda para quem
    lê o aviso: ele sai mesmo se nenhum for reconhecido."""
    voltou = texto.normalizar(texto.html_para_texto(pagina or ""))
    textos = {**texto.todos(enviado), **texto.citados(enviado)}
    return [d for d in vetados if textos.get(d) and textos[d] in voltou]


# ---------------------------------------------------------------- manter ligado


def manter_ligado(dias: int = 50) -> None:
    """O GitHub desliga os robôs agendados de repositório público parado há 60 dias.

    Se a versão principal está sem mudança há `dias` dias, o robô faz um commit vazio nela.
    """
    ultimo = git("log", "-1", "--format=%cs", "origin/main", cwd=RAIZ).strip()
    parado = (date.today() - date.fromisoformat(ultimo)).days
    print(f"última mudança na versão principal: {ultimo} ({parado} dias)")
    if parado < dias:
        return
    git("-c", "user.name=robo-propostas", "-c", "user.email=robo-propostas@users.noreply.github.com",
        "commit", "--allow-empty", "-m", f"Robô: mantém o agendamento ligado ({parado} dias sem mudança)",
        cwd=RAIZ, escreve=True)
    git("push", "origin", "HEAD:main", cwd=RAIZ, escreve=True)


# ---------------------------------------------------------------- começo


def main() -> None:
    global SECO
    ap = argparse.ArgumentParser()
    ap.add_argument("--seco", action="store_true")
    ap.add_argument("--ramo", help="testa um ramo local, sem PR (só com --seco)")
    ap.add_argument("--dias", type=int, default=3, help="quantos dias para trás o radar olha")
    a = ap.parse_args()
    SECO = a.seco
    if a.ramo:
        pr = {"number": 0, "headRefName": a.ramo, "labels": [], "body": ""}
        global git
        original = git

        def git_local(*args, cwd, escreve=False):  # usa o ramo local, sem buscar no GitHub
            if args[:1] == ("fetch",):
                return ""
            if args[:2] == ("worktree", "add"):
                args = args[:-1] + (a.ramo,)
            return original(*args, cwd=cwd, escreve=escreve)

        git = git_local
        cuidar(pr)
        return
    if not SECO:
        garantir_etiquetas()
    prs = json.loads(gh("pr", "list", "--state", "open", "--label", PROPOSTA, "--json",
                        "number,headRefName,labels,body", "--limit", "100"))
    falhas = []
    for pr in prs:
        try:
            cuidar(pr)
        except Indisponivel as e:  # sem resposta não dá para saber a situação: fica como estava
            avisar(f"PR #{pr['number']} fica para a próxima rodada: {e}")
        except Exception as e:  # um PR com problema não para os outros
            falhas.append(f"PR #{pr['number']}")
            print(f"::error::PR #{pr['number']}: {e}")
    if _JUNTADOS:
        try:
            if not conferir_principal(_JUNTADOS):
                falhas.append("versão principal")
        except Exception as e:
            falhas.append("versão principal")
            print(f"::error::não consegui conferir a versão principal: {e}")
    fechar_avisos()
    vigiar_vetos()
    radar.rodar(baixar_ou_nada, gh, RAIZ, a.dias, SECO, chamar_escritor)
    manter_ligado()
    if falhas:  # a rodada tem de aparecer como falha, senão ninguém fica sabendo
        sys.exit("Falhou em: " + ", ".join(falhas))


if __name__ == "__main__":
    main()
