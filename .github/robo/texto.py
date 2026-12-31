"""Compara o texto que foi à sanção com o texto publicado da lei.

Os dois textos são quebrados em dispositivos (artigo, parágrafo, inciso, alínea), cada um com um
rótulo como ``art9``, ``art9.§3``, ``art2.VI`` ou ``art7.§1.IV``. O rótulo do artigo (``art9``)
é só o texto do caput, sem os parágrafos.

A comparação ignora maiúsculas, acentos, espaços e pontuação: só as letras e os números contam.
O que estiver entre aspas (a nova redação de outra lei) fica dentro do dispositivo que a cita. Só os
vetos são procurados também ali dentro: ``art12/art33-C.II`` é o inciso II do art. 33-C da lei que o
art. 12 muda.
"""

from __future__ import annotations

import html
import re
import unicodedata

ROMANOS = r"(?:X{0,3})(?:IX|IV|V?I{0,3})"

# Linhas que o PDF do autógrafo repete em cada página.
_LIXO_PDF = [
    re.compile(r"^\d{6,}$"),
    re.compile(r"^https?://\S+$"),
    re.compile(r"^Assinado por chancela.*$"),
    re.compile(r"^Data do Documento:.*$"),
    re.compile(r"^\d{1,3}$"),
]

# Notas que o Planalto põe no meio do texto.
_NOTAS = re.compile(
    r"\((?:Vide|Produção de efeitos?|Redação dada|Incluíd[oa]|Vigência|Promulgação|Regulamento)"
    r"[^)]*\)",
    re.I,
)


def limpar_pdf(texto: str) -> str:
    linhas = [l for l in texto.splitlines() if not any(p.match(l.strip()) for p in _LIXO_PDF)]
    return "\n".join(linhas)


def html_para_texto(pagina: str) -> str:
    pagina = re.sub(r"(?is)<(style|script|head)\b.*?</\1>", " ", pagina)
    pagina = re.sub(r"(?is)<strike\b.*?</strike>", " ", pagina)  # texto antigo riscado
    pagina = re.sub(r"(?i)<br\s*/?>|</p>|</div>|</tr>", "\n", pagina)
    texto = html.unescape(re.sub(r"<[^>]+>", " ", pagina))
    return _NOTAS.sub(" ", texto)


def normalizar(s: str) -> str:
    s = unicodedata.normalize("NFKD", s.replace("º", "o").replace("°", "o").replace("ª", "a"))
    s = "".join(c for c in s if not unicodedata.combining(c))
    return re.sub(r"[^a-z0-9]", "", s.lower())


def _sem_aspas(texto: str) -> str:
    """Troca o que está entre aspas por espaços, mantendo as posições."""
    saida = list(texto)
    nivel = 0  # aspas dentro de aspas: "na alínea “d” do inciso"
    for i, c in enumerate(texto):
        if c == "“":
            # “Art. começa um artigo citado novo. Se o anterior ficou sem fechar (acontece no Diário
            # Oficial, como na EC 143/2026), recomeça a conta, senão o resto da lei some.
            nivel = 1 if re.match(r"“\s*Art\.", texto[i:i + 12]) else nivel + 1
        if nivel:
            saida[i] = " "
        if c == "”":
            nivel = max(0, nivel - 1)
    return "".join(saida)


def corpo(texto: str) -> str:
    """Do "Art. 1º" até a última frase antes da assinatura ou dos anexos."""
    inicio = re.search(r"\bArt\.?\s*1\s*[ºo°]", texto)
    if not inicio:
        return ""
    texto = texto[inicio.start():]
    fim = re.search(
        r"\n\s*(?:CÂMARA DOS DEPUTADOS|SENADO FEDERAL|Sala das Sessões|Brasília,|ANEXO\b)", texto
    )
    return texto[: fim.start()] if fim else texto


def artigos(texto: str) -> dict[int, str]:
    """Quebra em artigos, sem confundir com o "Art." citado entre aspas."""
    texto = re.sub(r"\s+", " ", corpo(texto))
    mascara = _sem_aspas(texto)
    achados = []
    esperado = 1
    for m in re.finditer(r"\bArt\.?\s*(\d+)\s*(?:[ºo°]|\.)?", mascara):
        n = int(m.group(1))
        if n == esperado:
            achados.append((n, m.start()))
            esperado += 1
    saida = {}
    for i, (n, ini) in enumerate(achados):
        fim = achados[i + 1][1] if i + 1 < len(achados) else len(texto)
        saida[n] = texto[ini:fim].strip()
    return saida


_PADROES = [
    ("par", re.compile(r"(?:(?<=[.:;] )|^)(§\s*(\d+)\s*[ºo°]?(-[A-Z]\b)?|Parágrafo único)\.?\s")),
    ("inc", re.compile(r"(?:(?<=[.:;] )|(?<=; e )|(?<=; ou )|^)((?=[IVX])" + ROMANOS + r"(?:-[A-Z]\b)?)\s*[–—-]\s")),
    ("ali", re.compile(r"(?:(?<=[:;] )|(?<=; e )|(?<=; ou )|^)([a-z])\)\s")),
]


def dispositivos(n: int | str, texto_artigo: str) -> dict[str, str]:
    """Rótulo -> texto do próprio dispositivo (sem os filhos)."""
    mascara = _sem_aspas(texto_artigo)
    marcas = []
    for tipo, padrao in _PADROES:
        for m in padrao.finditer(mascara):
            if tipo == "par":
                rot = "§u" if m.group(1).startswith("Par") else f"§{m.group(2)}{m.group(3) or ''}"
            else:
                rot = m.group(1)
            marcas.append((m.start(), tipo, rot))
    marcas.sort()
    saida: dict[str, str] = {}
    pai_par = pai_inc = None
    inicio_anterior, rotulo_anterior = 0, f"art{n}"
    for pos, tipo, rot in marcas:
        saida[rotulo_anterior] = texto_artigo[inicio_anterior:pos].strip()
        if tipo == "par":
            pai_par, pai_inc = f"art{n}.{rot}", None
            rotulo = pai_par
        elif tipo == "inc":
            pai_inc = f"{pai_par or f'art{n}'}.{rot}"
            rotulo = pai_inc
        else:
            rotulo = f"{pai_inc or pai_par or f'art{n}'}.{rot}"
        inicio_anterior, rotulo_anterior = pos, rotulo
    saida[rotulo_anterior] = texto_artigo[inicio_anterior:].strip()
    return saida


# O título do capítulo seguinte, que vem colado no último dispositivo do capítulo anterior.
_TITULO_SEGUINTE = re.compile(
    r"(?<=[.;:”)])\s+(?:CAP[IÍ]TULO|Capítulo|SE[CÇ][AÃ]O|Seção|T[IÍ]TULO|Título|LIVRO|Livro)\s+[IVXLC]+\b[^.;:“”]*$")


def _sem_rotulo(s: str) -> str:
    s = _TITULO_SEGUINTE.sub("", s.strip())
    s = re.sub(r"^(Art\.?\s*\d+\s*[ºo°]?(?:-[A-Z]{1,2}\b)?\.?|§\s*\d+\s*[ºo°]?(?:-[A-Z]\b)?\.?|"
               r"Parágrafo único\.?|" + ROMANOS + r"(?:-[A-Z]\b)?\s*[–—-]|[a-z]\))\s*", "", s.strip())
    # "(NR)" só avisa que é nova redação; o Diário Oficial às vezes esquece (como na EC 143/2026).
    return normalizar(re.sub(r"\(NR\)", " ", s))


def todos(texto: str) -> dict[str, str]:
    saida = {}
    for n, t in artigos(texto).items():
        for rot, s in dispositivos(n, t).items():
            saida[rot] = _sem_rotulo(s)
    return saida


def citados(texto: str) -> dict[str, str]:
    """Os dispositivos das outras leis que esta muda, tirados do que está entre aspas."""
    saida = {}
    for n, t in artigos(texto).items():
        mascara = _sem_aspas(t)
        # Com maiúscula, "Art." começa um artigo; quem cita outro artigo escreve "art.".
        inicios = [m for m in re.finditer(r"\bArt\.\s*(\d+)\s*[ºo°]?(-[A-Z]{1,2}\b)?", t)
                   if not mascara[m.start():m.end()].strip()]
        for i, m in enumerate(inicios):
            fim = inicios[i + 1].start() if i + 1 < len(inicios) else len(t)
            fora = re.search(r"\S", mascara[m.start():fim])  # onde as aspas fecham
            trecho = t[m.start(): m.start() + fora.start() if fora else fim]
            for rot, s in dispositivos(m.group(1) + (m.group(2) or ""), trecho).items():
                saida[f"art{n}/{rot}"] = _sem_rotulo(s)
    return saida


def ancestrais(rotulo: str) -> list[str]:
    partes = rotulo.split(".")
    return [".".join(partes[:i]) for i in range(1, len(partes))]


def _vetado(rotulo: str, enviado: str, publicados: dict[str, str]) -> bool:
    if rotulo in publicados:
        return publicados[rotulo] == "vetado" != enviado
    # Se um ancestral foi vetado inteiro, o dispositivo some junto.
    return any(publicados.get(x) == "vetado" for x in ancestrais(rotulo))


def comparar(enviado: str, publicado: str) -> dict:
    """O que foi vetado, o que mudou e o que é igual, dispositivo por dispositivo."""
    a, b = todos(enviado), todos(publicado)
    vetados, diferentes, iguais = [], [], []
    for rot, s in a.items():
        if _vetado(rot, s, b):
            vetados.append(rot)
        elif b.get(rot) == s:
            iguais.append(rot)
        else:
            diferentes.append(rot)
    sobrando = [r for r in b if r not in a]
    # Um veto dentro das aspas muda o artigo que cita, que já está em `diferentes`.
    b_citados = citados(publicado)
    vetados += [rot for rot, s in citados(enviado).items() if _vetado(rot, s, b_citados)]
    return {"vetados": vetados, "diferentes": diferentes + sobrando, "iguais": iguais,
            "artigos_enviados": len(artigos(enviado)), "artigos_publicados": len(artigos(publicado))}


def atingido(rotulo: str, vetados: list[str]) -> bool:
    """Um bloco que depende de `rotulo` cai se ele ou um ancestral dele foi vetado."""
    return rotulo in vetados or any(x in vetados for x in ancestrais(rotulo))
