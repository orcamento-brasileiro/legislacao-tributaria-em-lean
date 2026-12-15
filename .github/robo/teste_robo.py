"""Testes do robô com uma lei de mentira feita a partir do PL 6.155.

    python -m unittest discover -s .github/robo -p 'teste_*.py'
"""

import re
import unittest
from pathlib import Path

import lean
import texto

RAIZ = Path(__file__).resolve().parents[2]
ENVIADO = RAIZ / "propostas/pl-6155-2026/autografo.txt"
MODULO = RAIZ / "Legislacao/Pl6155.lean"


def planalto_de_mentira(trocas: dict[str, str]) -> str:
    """Monta uma página parecida com a do Planalto, trocando trechos do texto enviado."""
    arts = texto.artigos(ENVIADO.read_text())
    corpo = []
    for n, t in arts.items():
        for velho, novo in trocas.items():
            t = t.replace(velho, novo)
        partes = re.split(r"(?=§ \d+º )", t)
        corpo += [f"<p>{p} (Vide Lei nº 1, de 2000)</p>" for p in partes]
    return (
        "<html><head><style>p {font: 12pt}</style></head><body>"
        "<p>LEI Nº 15.600, DE 30 DE DEZEMBRO DE 2026</p><p>Mensagem de veto</p>"
        "<p>O PRESIDENTE DA REPÚBLICA Faço saber que o Congresso Nacional decreta e eu sanciono a "
        "seguinte Lei:</p>" + "".join(corpo) +
        "<p>Brasília, 30 de dezembro de 2026; 205º da Independência.</p></body></html>"
    )


@unittest.skipUnless(ENVIADO.exists() and MODULO.exists(), "o PL 6.155 não está neste ramo")
class Comparacao(unittest.TestCase):
    def setUp(self):
        self.enviado = ENVIADO.read_text()

    def test_texto_igual(self):
        r = texto.comparar(self.enviado, texto.html_para_texto(planalto_de_mentira({})))
        self.assertEqual(r["artigos_enviados"], 40)
        self.assertEqual(r["artigos_publicados"], 40)
        self.assertEqual(r["vetados"], [])
        self.assertEqual(r["diferentes"], [])

    def test_vetos(self):
        art9_p3 = re.search(r"§ 3º A alíquota prevista no caput.*?regulamento\.", texto.artigos(self.enviado)[9]).group(0)
        art16 = texto.artigos(self.enviado)[16]
        pagina = planalto_de_mentira({art9_p3: "§ 3º (VETADO).", art16: "Art. 16. (VETADO)."})
        r = texto.comparar(self.enviado, texto.html_para_texto(pagina))
        self.assertIn("art9.§3", r["vetados"])
        self.assertIn("art16", r["vetados"])
        self.assertEqual(r["diferentes"], [])

        novo, removidos = lean.tirar_vetados(MODULO.read_text(), r["vetados"])
        self.assertEqual(sorted(tuple(b.dispositivos) for b in removidos),
                         [("art16",), ("art9", "art9.§3")])
        self.assertNotIn("csllBancoPL", novo)
        self.assertNotIn("aliquotaMinimaCide", novo)
        self.assertIn("aliquotaCide", novo)

    def test_texto_mudou(self):
        pagina = planalto_de_mentira({"é de 5% (cinco por cento)": "é de 4% (quatro por cento)"})
        r = texto.comparar(self.enviado, texto.html_para_texto(pagina))
        self.assertEqual(r["diferentes"], ["art9"])
        self.assertIn("art9", lean.dependencias(MODULO.read_text()))

    def test_data_e_situacao(self):
        f = lean.por_publicacao(MODULO.read_text(), 2026, 12, 31)
        self.assertIn("def publicacao : Option Data := some ⟨2026, 12, 31⟩ -- @publicacao", f)
        f = lean.por_situacao(f, "Lei nº 15.600 de 30/12/2026")
        self.assertIn('def situacao : String := "Lei nº 15.600 de 30/12/2026" -- @situacao', f)


if __name__ == "__main__":
    unittest.main()
