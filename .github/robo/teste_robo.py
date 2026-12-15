"""Testes do robô com uma lei de mentira.

    python -m unittest discover -s .github/robo -p 'teste_*.py'
"""

import unittest

import lean
import texto

ENVIADO = """
O CONGRESSO NACIONAL decreta:
Art. 1º Esta Lei muda o incentivo à reciclagem.
Art. 2º A Lei nº 14.260, de 8 de dezembro de 2021, passa a vigorar com as seguintes alterações:
“Art. 4º ...................
II – relativamente à pessoa jurídica, limitada a 4% (quatro por cento) do imposto devido.” (NR)
Art. 3º A dedução vale também para cooperativas.
§ 1º O limite das cooperativas é de 2% (dois por cento).
§ 2º O regulamento dirá como comprovar.
Art. 4º Esta Lei entra em vigor na data de sua publicação.
"""

LEAN = """
import Legislacao.Vigencia
namespace Reciclagem
open Vigencia

def limitePj : Rat := 1/100

def situacaoPl1 : String := "projeto: no Senado" -- @situacao pl-1-2026
def inicioPl1 : Option Data := none -- @publicacao pl-1-2026

-- @dispositivos pl-1-2026: art2
def limitePjPl1 : Rat := 4/100
-- @fim

-- @dispositivos pl-1-2026: art3.§1
def limiteCooperativa : Rat := 2/100
-- @fim

-- @dispositivos pl-9-2020: art7
def deOutroProjeto : Rat := 0
-- @fim

def limitePjNoDia (d : Data) : Rat := desde inicioPl1 d limitePjPl1 limitePj
end Reciclagem
"""


def publicado(trocas: dict[str, str]) -> str:
    t = ENVIADO.replace("O CONGRESSO NACIONAL decreta:", "O PRESIDENTE DA REPÚBLICA Faço saber que o "
                        "Congresso Nacional decreta e eu sanciono a seguinte Lei:")
    for velho, novo in trocas.items():
        t = t.replace(velho, novo)
    return t


class Comparacao(unittest.TestCase):
    def test_texto_igual(self):
        r = texto.comparar(ENVIADO, publicado({}))
        self.assertEqual(r["artigos_enviados"], 4)
        self.assertEqual(r["vetados"], [])
        self.assertEqual(r["diferentes"], [])

    def test_veto_atinge_o_lean(self):
        r = texto.comparar(ENVIADO, publicado({"§ 1º O limite das cooperativas é de 2% (dois por cento).": "§ 1º (VETADO)."}))
        self.assertEqual(r["vetados"], ["art3.§1"])
        self.assertEqual(lean.atingidos(LEAN, "pl-1-2026", r["vetados"]), ["art3.§1"])

    def test_veto_que_o_lean_nao_usa(self):
        r = texto.comparar(ENVIADO, publicado({"§ 2º O regulamento dirá como comprovar.": "§ 2º (VETADO)."}))
        self.assertEqual(r["vetados"], ["art3.§2"])
        self.assertEqual(lean.atingidos(LEAN, "pl-1-2026", r["vetados"]), [])

    def test_texto_mudou(self):
        r = texto.comparar(ENVIADO, publicado({"Art. 3º A dedução vale também": "Art. 3º A dedução vale só"}))
        self.assertEqual(r["diferentes"], ["art3"])
        # o bloco de art3.§1 depende do caput do art. 3º
        self.assertIn("art3", lean.dependencias(LEAN, "pl-1-2026"))


class Marcas(unittest.TestCase):
    def test_so_os_blocos_do_projeto(self):
        self.assertEqual([b.dispositivos for b in lean.blocos(LEAN, "pl-1-2026")], [["art2"], ["art3.§1"]])
        self.assertEqual([b.dispositivos for b in lean.blocos(LEAN, "pl-9-2020")], [["art7"]])

    def test_data_e_situacao(self):
        self.assertEqual(lean.tem(LEAN, "publicacao", "pl-1-2026"), 1)
        self.assertEqual(lean.tem(LEAN, "publicacao", "pl-9-2020"), 0)
        f = lean.por_publicacao(LEAN, "pl-1-2026", 2026, 12, 31)
        self.assertIn("def inicioPl1 : Option Data := some ⟨2026, 12, 31⟩ -- @publicacao pl-1-2026", f)
        f = lean.por_situacao(f, "pl-1-2026", "Lei nº 15.600, publicada em 31/12/2026")
        self.assertIn('def situacaoPl1 : String := "Lei nº 15.600, publicada em 31/12/2026" -- @situacao pl-1-2026', f)


if __name__ == "__main__":
    unittest.main()
