"""Confere o proposta.json que o Claude do servidor escreveu, antes de abrir o pull request."""

import json
import sys
from pathlib import Path

raiz = Path(sys.argv[1])
erros = []
for arq in raiz.glob("propostas/*/proposta.json"):
    try:
        m = json.loads(arq.read_text())
    except ValueError as e:
        erros.append(f"{arq}: não é JSON ({e})")
        continue
    for campo in ("nome", "tipo", "ementa", "desde", "textoEnviado", "fonteTexto", "modulo"):
        if not isinstance(m.get(campo), str) or not m[campo]:
            erros.append(f"{arq}: falta o campo {campo}")
    if m.get("tipo") not in ("lei", "lcp", "emc"):
        erros.append(f"{arq}: tipo deve ser lei, lcp ou emc")
    for campo in ("textoEnviado", "modulo"):
        if isinstance(m.get(campo), str) and not (raiz / m[campo]).is_file():
            erros.append(f"{arq}: {campo} deve ser o caminho de um arquivo a partir da raiz ({m[campo]!r})")
    if "camara" in m and not isinstance(m["camara"], int):
        erros.append(f"{arq}: camara deve ser número")
    sen = m.get("senado")
    if sen is not None and not (isinstance(sen, dict) and isinstance(sen.get("sigla"), str)
                                and isinstance(sen.get("numero"), int) and isinstance(sen.get("ano"), int)):
        erros.append(f"{arq}: senado deve ser {{\"sigla\": texto, \"numero\": número, \"ano\": número}}")
print("\n".join(erros))
sys.exit(1 if erros else 0)
