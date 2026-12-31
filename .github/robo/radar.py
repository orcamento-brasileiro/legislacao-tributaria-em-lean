"""Radar: avisa quando um projeto sobre imposto anda no Congresso.

São centenas de projetos sobre imposto, e a maioria nunca é votada. O radar não escreve Lean: ele
olha as votações do plenário da Câmara e o que o Senado aprovou (no plenário ou numa comissão que
decide sozinha) e, quando um desses projetos é sobre imposto, abre um aviso (issue) com a etiqueta
"radar" e a etiqueta "escrever". Olha também as leis publicadas nos últimos dias, para pegar o que
escapou nas votações (como a lei que nasce de um veto derrubado). Se o projeto já tem pull request de
proposta, o robô das propostas cuida dele e o radar fica quieto.

A etiqueta "escrever" faz o escritor de Lean (no servidor, veja .github/escritor) ler o texto oficial,
escrever o Lean e abrir o pull request em rascunho, sozinho.
"""

from __future__ import annotations

import json
import re
from datetime import date, timedelta

CAMARA = "https://dadosabertos.camara.leg.br/api/v2"
SENADO = "https://legis.senado.leg.br/dadosabertos"
RADAR = "radar"
ESCREVER = "escrever"

TIPOS = {"PL", "PLP", "PEC", "MPV", "PLV", "PDL", "PRS"}

SOBRE_IMPOSTO = re.compile(
    r"impost|tribut|alíquota|isenç|\bIBS\b|\bCBS\b|\bIPI\b|\bICMS\b|\bISS\b|\bIPTU\b|\bIPVA\b|"
    r"\bITCMD\b|\bITBI\b|\bIOF\b|Simples Nacional|Cofins|PIS/Pasep|contribuição social|"
    r"Contribuição de Intervenção|benefício fiscal|incentivos? fisca|renúncia de receita|"
    r"não incidência|desoneraç|crédito presumido|\bAFRMM\b|Marinha Mercante|\bCIDE\b|\bCondecine\b|"
    r"Contribuição para o (?:Desenvolvimento|Financiamento|Custeio)|"
    # as leis dos impostos; o Planalto às vezes troca o espaço depois do "nº" por outro caractere
    r"Lei Complementar n[^0-9]{0,4}(?:214|224|123|87|116|227)\b|Código Tributário|Lei n[^0-9]{0,4}(?:7\.689|9\.249|9\.430|10\.637|10\.833|11\.033)\b",
    re.I,
)

DELIBERACOES_SENADO = {
    "APROVADA_NO_PLENARIO": "Senado aprovou no plenário",
    "APROVADA_EM_COMISSAO_TERMINATIVA": "Senado aprovou numa comissão que decide sozinha",
    "REJEITADA_NO_PLENARIO": "Senado rejeitou no plenário",
    "REJEITADA_EM_COMISSAO_TERMINATIVA": "Senado rejeitou numa comissão que decide sozinha",
}

DIAS_LEIS = 15  # quantos dias para trás o radar olha as leis publicadas; o Senado pode demorar a pôr na lista
NAO_DEU = "não deu"  # o escritor leu e não achou conta de imposto

MARCA = "<!-- radar: {} -->"


def sobre_imposto(texto: str) -> bool:
    return bool(SOBRE_IMPOSTO.search(texto or ""))


def eventos_camara(baixar, inicio: date, fim: date) -> list[dict]:
    """Votações do plenário da Câmara, ligadas ao projeto de cada uma."""
    votacoes, pagina = [], 1
    while True:
        r = baixar(f"{CAMARA}/votacoes?dataInicio={inicio}&dataFim={fim}&idOrgao=180"
                   f"&itens=100&pagina={pagina}") or {}
        dados = r.get("dados") or []
        votacoes += dados
        if len(dados) < 100 or pagina >= 40:
            break
        pagina += 1
    cache: dict[str, dict | None] = {}
    saida = []
    for v in votacoes:
        pid = v["id"].split("-")[0]
        if pid not in cache:
            p = (baixar(f"{CAMARA}/proposicoes/{pid}") or {}).get("dados")
            cache[pid] = p
        p = cache[pid]
        if not p or p.get("siglaTipo") not in TIPOS:
            continue
        if not sobre_imposto(p.get("ementa", "") + " " + (p.get("keywords") or "")):
            continue
        saida.append({
            "projeto": f"{p['siglaTipo']} {p['numero']}/{p['ano']}",
            "ementa": p.get("ementa", ""),
            "id": f"camara:{v['id']}",
            "data": v["data"],
            "o_que": f"Câmara ({'aprovou' if v.get('aprovacao') == 1 else 'rejeitou' if v.get('aprovacao') == 0 else 'votou'}): {v['descricao']}",
            "link": f"https://www.camara.leg.br/propostas-legislativas/{pid}",
            "camara": int(pid),
        })
    return saida


def eventos_senado(baixar, inicio: date, fim: date) -> list[dict]:
    lista = baixar(f"{SENADO}/processo?dataInicioDeliberacao={inicio}&dataFimDeliberacao={fim}") or []
    saida = []
    for p in lista:
        sigla = (p.get("identificacao") or "").split(" ")[0]
        o_que = DELIBERACOES_SENADO.get(p.get("siglaTipoDeliberacao"))
        if sigla not in TIPOS or not o_que or not sobre_imposto(p.get("ementa", "")):
            continue
        saida.append({
            "projeto": _sem_ficha(p["identificacao"]),
            "ementa": p.get("ementa", ""),
            "id": f"senado:{p['id']}:{p.get('siglaTipoDeliberacao')}:{p.get('dataDeliberacao')}",
            "data": p.get("dataDeliberacao") or "",
            "o_que": o_que + (f" (situação agora: {p['situacaoAtual'].lower()})" if p.get("situacaoAtual") else ""),
            "link": f"https://www25.senado.leg.br/web/atividade/materias/-/materia/{p['codigoMateria']}",
            "senado": p.get("codigoMateria"),
        })
    return saida


def eventos_leis(baixar, fim: date, dias: int = DIAS_LEIS) -> list[dict]:
    """As leis sobre imposto publicadas há pouco, ligadas ao projeto de onde cada uma veio."""
    inicio, saida = fim - timedelta(days=dias), []
    for tipo in ("LEI", "LCP", "EMC"):
        for ano in range(inicio.year, fim.year + 1):
            r = baixar(f"{SENADO}/legislacao/lista?tipo={tipo}&ano={ano}") or {}
            for lei in ((r.get("ListaDocumento") or {}).get("documentos") or {}).get("documento") or []:
                assinada = "-".join(reversed(lei["dataassinatura"].split("/")))
                if not str(inicio) <= assinada <= str(fim) or not sobre_imposto(lei.get("ementa", "")):
                    continue
                fichas = baixar(f"{SENADO}/processo?tipoNorma={tipo}&numeroNorma={lei['numero']}&anoNorma={ano}") or []
                p = next((p for p in fichas if re.match(r"(?:PL|PLP|PEC|PLC|PLS|MPV|PLV) \d", p["identificacao"])), None)
                if p is None:  # sem o projeto, o escritor e o robô não têm o que acompanhar
                    print(f"::warning::radar: não achei o projeto da {lei['normaNome']}: {lei['ementa'][:120]}")
                    continue
                saida.append({
                    "projeto": _sem_ficha(p["identificacao"]),
                    "ementa": lei["ementa"],
                    "id": f"lei:{lei['normaNome']}",
                    "data": assinada,
                    "o_que": f"virou a {lei['normaNome']}",
                    "link": f"https://legis.senado.leg.br/norma/{lei['id']}",
                    "senado": p.get("codigoMateria"),
                })
    return saida


def acompanhados(raiz, gh) -> set[str]:
    """Projetos que já têm pull request de proposta (aberto ou juntado)."""
    nomes = set()
    for mpath in raiz.glob("propostas/*/proposta.json"):
        nomes.add(_chave(json.loads(mpath.read_text()).get("nome", "")))
    for pr in json.loads(gh("pr", "list", "--state", "open", "--label", "proposta", "--json", "title")):
        m = re.match(r"([A-Z]+ [\d.]+/\d{4})", pr["title"])
        if m:
            nomes.add(_chave(m.group(1)))
    return nomes


def ignorados(raiz) -> set[str]:
    """Projetos que o radar não precisa avisar (já estão no Lean de outro jeito).

    Uma linha por projeto em propostas/radar-ignorar.txt; o que vem depois de "#" é comentário.
    """
    arq = raiz / "propostas/radar-ignorar.txt"
    if not arq.exists():
        return set()
    return {_chave(l.split("#")[0]) for l in arq.read_text().splitlines() if l.split("#")[0].strip()}


def _sem_ficha(nome: str) -> str:
    """Quando a Câmara muda um projeto do Senado, o Senado abre outra ficha, "PL 2331/2022
    (Substitutivo-CD)". É o mesmo projeto."""
    return nome.split(" (")[0]


def _chave(nome: str) -> str:
    """"PL 6.155/2026" e "PL 6155/2026" são o mesmo projeto."""
    return nome.replace(".", "").strip()


def texto_aviso(projeto: str, ementa: str, eventos: list[dict], links: list[str]) -> str:
    ementa = re.sub(r"nº\?", "nº ", ementa)
    linhas = [f"**{projeto}** andou no Congresso.", "", f"> {ementa}", "", "## O que aconteceu", ""]
    linhas += [f"- **{'/'.join(reversed(e['data'][:10].split('-')))}**: {e['o_que']}" for e in eventos]
    linhas += ["", "## Onde ver", ""] + [f"- {l}" for l in sorted(set(links))]
    linhas += ["", "Se valer a pena, o próximo passo é escrever o Lean do projeto e abrir um pull request "
               "de proposta (veja `propostas/README.md`). Se não, é só fechar este aviso: ele volta a "
               "receber comentários se o projeto andar de novo."]
    return "\n".join(linhas)


def rodar(baixar, gh, raiz, dias: int, seco: bool, chamar_escritor) -> None:
    fim = date.today()
    inicio = fim - timedelta(days=dias)
    eventos = eventos_camara(baixar, inicio, fim) + eventos_senado(baixar, inicio, fim) + eventos_leis(baixar, fim)
    ja = acompanhados(raiz, gh) | ignorados(raiz)
    por_projeto: dict[str, list[dict]] = {}
    for e in eventos:
        if _chave(e["projeto"]) in ja:
            continue
        por_projeto.setdefault(_chave(e["projeto"]), []).append(e)
    print(f"radar: {len(eventos)} eventos sobre imposto (votações de {dias} dias, leis de {DIAS_LEIS}), "
          f"{len(por_projeto)} projetos sem proposta")
    if not por_projeto:
        return
    avisos = json.loads(gh("issue", "list", "--label", RADAR, "--state", "all", "--limit", "500",
                           "--json", "number,title,body,state,labels"))
    for chave, evs in sorted(por_projeto.items()):
        evs.sort(key=lambda e: (e["data"], e["id"]))
        projeto = evs[0]["projeto"]
        aviso = next((a for a in avisos if _chave(a["title"].split(":")[0]) == chave), None)
        if aviso is None:
            ementa = re.sub(r"nº\?", "nº ", evs[0]["ementa"])
            titulo = f"{projeto}: {ementa[:90]}" + ("…" if len(ementa) > 90 else "")
            corpo = texto_aviso(projeto, evs[0]["ementa"], evs, [e["link"] for e in evs])
            corpo += "\n\n" + MARCA.format(json.dumps(sorted(e["id"] for e in evs)))
            print(f"  aviso novo: {titulo}")
            if seco:
                print("\n".join("    " + l for l in corpo.splitlines()[:12]))
            else:
                link = gh("issue", "create", "--title", titulo, "--label", RADAR, "--label", ESCREVER, "--body-file", "-", entrada=corpo)
                chamar_escritor("avisos", int(link.strip().rsplit("/", 1)[1]))
            continue
        m = re.search(r"<!-- radar: (\[.*?\]) -->", aviso["body"] or "", re.S)
        vistos = set(json.loads(m.group(1))) if m else set()
        novos = [e for e in evs if e["id"] not in vistos]
        if not novos:
            continue
        print(f"  aviso #{aviso['number']}: {len(novos)} evento(s) novo(s)")
        if seco:
            continue
        comentario = "Andou de novo:\n\n" + "\n".join(
            f"- **{'/'.join(reversed(e['data'][:10].split('-')))}**: {e['o_que']}" for e in novos)
        gh("issue", "comment", str(aviso["number"]), "--body-file", "-", entrada=comentario)
        if aviso["state"] == "CLOSED":
            gh("issue", "reopen", str(aviso["number"]))
            if NAO_DEU in [e["name"] for e in aviso["labels"]]:  # o texto pode ter mudado: o escritor lê de novo
                gh("issue", "edit", str(aviso["number"]), "--remove-label", NAO_DEU, "--add-label", ESCREVER)
                chamar_escritor("avisos", aviso["number"])
        marca = MARCA.format(json.dumps(sorted(vistos | {e["id"] for e in novos})))
        corpo = re.sub(r"<!-- radar: .*? -->", lambda _: marca, aviso["body"], flags=re.S) if m \
            else (aviso["body"] or "") + "\n\n" + marca
        gh("issue", "edit", str(aviso["number"]), "--body-file", "-", entrada=corpo)
