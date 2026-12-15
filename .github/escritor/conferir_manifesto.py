"""Confere o proposta.json e as marcas que o Claude do servidor escreveu, antes de abrir o pull request.

    python3 conferir_manifesto.py <raiz> <projeto>      (projeto: o nome da pasta, como pl-1361-2025)
"""

import json
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
sys.path.insert(0, str(Path(sys.argv[1]).resolve() / ".github/robo"))
import lean  # noqa: E402
import texto  # noqa: E402

raiz, projeto = Path(sys.argv[1]), sys.argv[2]
erros = []
for arq in [raiz / "propostas" / projeto / "proposta.json"]:
    if not arq.is_file():
        erros.append(f"falta {arq}")
        continue
    try:
        m = json.loads(arq.read_text())
    except ValueError as e:
        erros.append(f"{arq}: não é JSON ({e})")
        continue
    for campo in ("nome", "tipo", "ementa", "desde", "textoEnviado", "fonteTexto"):
        if not isinstance(m.get(campo), str) or not m[campo]:
            erros.append(f"{arq}: falta o campo {campo}")
    if m.get("tipo") not in ("lei", "lcp", "emc"):
        erros.append(f"{arq}: tipo deve ser lei, lcp ou emc")
    if isinstance(m.get("textoEnviado"), str) and not (raiz / m["textoEnviado"]).is_file():
        erros.append(f"{arq}: textoEnviado deve ser o caminho de um arquivo a partir da raiz ({m['textoEnviado']!r})")
    mods = m.get("modulos")
    if not (isinstance(mods, list) and mods and all(isinstance(x, str) for x in mods)):
        erros.append(f"{arq}: modulos deve ser a lista dos arquivos Lean que o projeto muda")
        mods = []
    fontes = {}
    for x in mods:
        if not (raiz / x).is_file():
            erros.append(f"{arq}: o módulo {x!r} não existe")
        else:
            fontes[x] = (raiz / x).read_text()
    rotulos = set()
    if isinstance(m.get("textoEnviado"), str) and (raiz / m["textoEnviado"]).is_file():
        rotulos = set(texto.todos((raiz / m["textoEnviado"]).read_text()))
    n_blocos = 0
    for x, f in fontes.items():
        try:
            bs = lean.blocos(f, projeto)
        except ValueError as e:
            erros.append(f"{x}: {e}")
            continue
        n_blocos += len(bs)
        for b in bs:
            for d in b.dispositivos:
                if rotulos and d not in rotulos:
                    erros.append(f"{x}, linha {b.inicio + 1}: o dispositivo {d} não existe no texto enviado")
    if fontes and n_blocos == 0:
        erros.append(f"nenhum bloco -- @dispositivos {projeto}: ... nos módulos")
    vetados = (m.get("lei") or {}).get("vetados") or []
    for x, f in fontes.items():
        try:
            atingidos = lean.atingidos(f, projeto, vetados)
        except ValueError:
            continue
        if atingidos:
            erros.append(f"{x}: ainda há bloco que depende de dispositivo vetado ({', '.join(atingidos)})")
    for marca in ("publicacao", "situacao"):
        n = sum(lean.tem(f, marca, projeto) for f in fontes.values())
        if fontes and n != 1:
            erros.append(f"a marca -- @{marca} {projeto} deve aparecer uma vez nos módulos (achei {n})")
    if "camara" in m and not isinstance(m["camara"], int):
        erros.append(f"{arq}: camara deve ser número")
    sen = m.get("senado")
    if sen is not None and not (isinstance(sen, dict) and isinstance(sen.get("sigla"), str)
                                and isinstance(sen.get("numero"), int) and isinstance(sen.get("ano"), int)):
        erros.append(f"{arq}: senado deve ser {{\"sigla\": texto, \"numero\": número, \"ano\": número}}")
print("\n".join(erros))
sys.exit(1 if erros else 0)
