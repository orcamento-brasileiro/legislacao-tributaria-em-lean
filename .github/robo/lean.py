"""Mexe no arquivo Lean de um projeto de lei quando ele vira lei.

Marcas que o arquivo usa:

    -- @dispositivos art9 art9.§3      (começo de um bloco e de que dispositivos ele depende)
    -- @fim                            (fim do bloco)
    def publicacao : Option Data := none -- @publicacao
    def situacao : String := "..." -- @situacao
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


def blocos(fonte: str) -> list[Bloco]:
    linhas = fonte.splitlines()
    saida, aberto = [], None
    for i, l in enumerate(linhas):
        m = re.match(r"^-- @dispositivos\s+(.+)$", l.strip())
        if m:
            if aberto:
                raise ValueError(f"linha {i + 1}: bloco aberto dentro de outro")
            aberto = (i, m.group(1).split())
        elif l.strip() == "-- @fim":
            if not aberto:
                raise ValueError(f"linha {i + 1}: @fim sem @dispositivos")
            saida.append(Bloco(aberto[0], i, aberto[1]))
            aberto = None
    if aberto:
        raise ValueError("bloco sem @fim")
    return saida


def dependencias(fonte: str) -> set[str]:
    """Todos os dispositivos de que algum bloco depende, com os ancestrais (o caput conta)."""
    saida = set()
    for b in blocos(fonte):
        for d in b.dispositivos:
            saida.add(d)
            saida.update(texto.ancestrais(d))
    return saida


def tirar_vetados(fonte: str, vetados: list[str]) -> tuple[str, list[Bloco]]:
    linhas = fonte.splitlines(keepends=True)
    removidos = [b for b in blocos(fonte) if any(texto.atingido(d, vetados) for d in b.dispositivos)]
    apagar = set()
    for b in removidos:
        apagar.update(range(b.inicio, b.fim + 1))
    return "".join(l for i, l in enumerate(linhas) if i not in apagar), removidos


def trecho(fonte: str, b: Bloco) -> str:
    return "\n".join(fonte.splitlines()[b.inicio : b.fim + 1])


def por_publicacao(fonte: str, ano: int, mes: int, dia: int) -> str:
    novo, n = re.subn(
        r"^(def publicacao : Option Data := ).*(-- @publicacao)$",
        rf"\g<1>some ⟨{ano}, {mes}, {dia}⟩ \2",
        fonte,
        flags=re.M,
    )
    if n != 1:
        raise ValueError("não achei a linha @publicacao")
    return novo


def por_situacao(fonte: str, frase: str) -> str:
    frase = frase.replace('"', "'")
    novo, n = re.subn(
        r'^(def situacao : String := )".*"(\s*-- @situacao)$', rf'\g<1>"{frase}"\2', fonte, flags=re.M
    )
    if n != 1:
        raise ValueError("não achei a linha @situacao")
    return novo
