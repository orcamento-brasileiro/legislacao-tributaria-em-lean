"""Lê e mexe nas marcas que um projeto de lei deixa nos arquivos Lean da lei.

Um projeto de lei não ganha arquivo próprio: ele muda os arquivos das leis que altera. Cada mudança
leva o nome curto do projeto (o nome da pasta em `propostas/`, como `pl-1361-2025`), para o robô
saber de quem é cada marca, mesmo depois que o projeto vira lei e fica na versão principal:

    -- @dispositivos pl-1361-2025: art2 art2.§1   (começo de um bloco e de que dispositivos depende)
    -- @fim                                       (fim do bloco)
    def inicioPl1361 : Option Data := none -- @publicacao pl-1361-2025
    def situacaoPl1361 : String := "..." -- @situacao pl-1361-2025

O bloco diz de que artigos do projeto aquele trecho do Lean depende. Se um deles for vetado ou mudar
no texto publicado, o robô não junta sozinho: pede ao escritor para ajustar o Lean à lei que saiu.
"""

from __future__ import annotations

import re
from dataclasses import dataclass

import texto


@dataclass
class Bloco:
    inicio: int  # linha da marca @dispositivos
    fim: int  # linha da marca @fim
    dispositivos: list[str]


def blocos(fonte: str, projeto: str) -> list[Bloco]:
    """Os blocos do projeto `projeto` (os de outros projetos ficam de fora)."""
    linhas = fonte.splitlines()
    saida, aberto = [], None
    for i, l in enumerate(linhas):
        m = re.match(r"^-- @dispositivos\s+([a-z0-9-]+):\s*(.+)$", l.strip())
        if m:
            if aberto:
                raise ValueError(f"linha {i + 1}: bloco aberto dentro de outro")
            aberto = (i, m.group(1), m.group(2).split())
        elif l.strip() == "-- @fim":
            if not aberto:
                raise ValueError(f"linha {i + 1}: @fim sem @dispositivos")
            if aberto[1] == projeto:
                saida.append(Bloco(aberto[0], i, aberto[2]))
            aberto = None
    if aberto:
        raise ValueError("bloco sem @fim")
    return saida


def dependencias(fonte: str, projeto: str) -> set[str]:
    """Os dispositivos de que algum bloco do projeto depende, com os ancestrais (o caput conta)."""
    saida = set()
    for b in blocos(fonte, projeto):
        for d in b.dispositivos:
            saida.add(d)
            saida.update(texto.ancestrais(d))
    return saida


def atingidos(fonte: str, projeto: str, vetados: list[str]) -> list[str]:
    """Os dispositivos dos blocos do projeto que foram vetados (ou cujo artigo foi vetado)."""
    return sorted({d for b in blocos(fonte, projeto) for d in b.dispositivos if texto.atingido(d, vetados)})


def trecho(fonte: str, b: Bloco) -> str:
    return "\n".join(fonte.splitlines()[b.inicio : b.fim + 1])


def _marca(nome: str, projeto: str) -> str:
    return rf"-- @{nome} {re.escape(projeto)}\s*$"


def tem(fonte: str, nome: str, projeto: str) -> int:
    """Quantas linhas têm a marca `@nome projeto`."""
    return len(re.findall(rf"^.*{_marca(nome, projeto)}", fonte, flags=re.M))


def por_publicacao(fonte: str, projeto: str, ano: int, mes: int, dia: int) -> str:
    novo, n = re.subn(
        rf"^(def \w+ : Option (?:Vigencia\.)?Data := ).*?\s*({_marca('publicacao', projeto)})",
        rf"\g<1>some ⟨{ano}, {mes}, {dia}⟩ \2",
        fonte,
        flags=re.M,
    )
    if n != 1:
        raise ValueError(f"não achei uma linha @publicacao {projeto}")
    return novo


def por_situacao(fonte: str, projeto: str, frase: str) -> str:
    frase = frase.replace('"', "'")
    novo, n = re.subn(
        rf'^(def \w+ : String := )".*"\s*({_marca("situacao", projeto)})',
        rf'\g<1>"{frase}" \2',
        fonte,
        flags=re.M,
    )
    if n != 1:
        raise ValueError(f"não achei uma linha @situacao {projeto}")
    return novo
