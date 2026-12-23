"""Testes do robô com uma lei de mentira.

    python -m unittest discover -s .github/robo -p 'teste_*.py'
"""

import unittest
from datetime import date, timedelta
from pathlib import Path
from unittest import mock

import lean
import robo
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


class TextoDoDiario(unittest.TestCase):
    def test_aspas_sem_fechar_nao_engolem_o_resto(self):  # como na EC 143/2026
        t = ("Art. 1º A Constituição passa a vigorar assim: “Art. 100. Um texto. “Art. 109. Outro texto.” (NR) "
             "Art. 2º A regra nova. Art. 3º Entra em vigor na data de sua publicação.")
        self.assertEqual(sorted(texto.artigos(t)), [1, 2, 3])

    def test_nr_esquecido_nao_e_mudanca(self):
        self.assertEqual(texto.comparar(ENVIADO, publicado({"” (NR)": "”"}))["diferentes"], [])

    def test_assinatura_do_relator_nao_entra_no_ultimo_artigo(self):
        com = ENVIADO + "\nSala das Sessões, em 15 de dezembro de 2026.\nRelator\n"
        self.assertEqual(texto.comparar(com, publicado({}))["diferentes"], [])


PUBS = [  # a ordem em que o Senado devolve: retificação, anexo, lei
    {"tipo": "RET", "data": "17/12/2026", "idBinario": "3", "dispositivo": "Retificação"},
    {"tipo": "ANX", "data": "16/12/2026", "idBinario": "2", "dispositivo": "Publicação Original de Anexo"},
    {"tipo": "PUB", "data": "16/12/2026", "idBinario": "1", "dispositivo": "Publicação Original"},
]


def senado(url, json_=True):
    if "/legislacao/lista" in url:
        return {"ListaDocumento": {"documentos": {"documento": [
            {"id": "9", "numero": "242", "ementa": "Ementa que mudou toda.", "dataassinatura": "18/12/2026",
             "normaNome": "Lei Complementar nº 242 de 18/12/2026"}]}}}
    return {"DetalheDocumento": {"documentos": {"documento": [{"publicacoes": {"publicacao": PUBS}}]}}}


class AcharLei(unittest.TestCase):
    M = {"ementa": "Altera a lei do imposto.", "tipo": "lcp", "desde": "2026-12-16"}

    def test_pelo_numero_mesmo_com_outra_ementa(self):
        with mock.patch.object(robo, "baixar", senado):
            lei = robo.achar_lei(self.M, "Lei Complementar nº 242 de 18/12/2026")
            self.assertIsNone(robo.achar_lei(self.M, None))
        self.assertEqual((lei["numero"], lei["binario"], lei["publicacao"]), (242, "1", [2026, 12, 16]))
        self.assertEqual(lei["retificacoes"], ["17/12/2026"])

    def test_nome_da_norma(self):
        self.assertEqual(robo.ler_norma("Lei nº 15.588 de 15/12/2026"), ("LEI", 15588, 2026))
        self.assertEqual(robo.ler_norma("Emenda Constitucional nº 143 de 11/12/2026"), ("EMC", 143, 2026))
        self.assertIsNone(robo.ler_norma(None))

    def test_pec_promulgada_nao_passa_pela_sancao(self):
        info = {"camara": None, "senado": {"situacao": "TRANSFORMADA EM NORMA JURÍDICA", "tramitando": "Não",
                                           "norma": "Emenda Constitucional nº 143 de 11/12/2026"}}
        self.assertEqual(robo.situacao(info, None), "virou lei")

    def test_texto_ilegivel_vira_erro_depois_de_dois_dias(self):
        lei = {"nome": "Lei nº 1", "numero": 1, "assinatura": "01/12/2026", "senado": "9", "binario": "1"}
        with mock.patch.object(robo, "baixar", lambda *a, **k: "<p>ANEXO VI</p>"):
            hoje, velho = date.today(), date.today() - timedelta(days=5)
            self.assertIsNone(robo.texto_publicado({}, {**lei, "publicacao": [hoje.year, hoje.month, hoje.day]}))
            with self.assertRaises(RuntimeError):
                robo.texto_publicado({}, {**lei, "publicacao": [velho.year, velho.month, velho.day]})


class Rede(unittest.TestCase):
    def setUp(self):
        robo._FORA_DO_AR.clear()
        self.addCleanup(robo._FORA_DO_AR.clear)

    def test_conexao_derrubada_tenta_de_novo_e_depois_desiste_do_site(self):
        with mock.patch("urllib.request.urlopen", side_effect=ConnectionResetError(104, "reset")) as abrir, \
                mock.patch("time.sleep"):
            for _ in range(2):
                with self.assertRaises(robo.Indisponivel):
                    robo.baixar("https://exemplo.leg.br/x")
            self.assertEqual(abrir.call_count, 3)  # na segunda chamada nem tenta


class Rodada(unittest.TestCase):
    """O `cuidar` inteiro, com GitHub, git e Congresso de mentira."""

    LEI = {"numero": 15588, "nome": "Lei nº 15.588", "publicacao": [2026, 12, 16], "assinatura": "15/12/2026",
           "senado": "9", "binario": "1", "fonte": "x"}

    def rodar(self, estado, etiquetas=(), consulta=None, resultado=None, publicado_=("texto", "fonte"), erro_ao_juntar=False):
        chamadas = []

        def gh(*args, entrada=None, escreve=False):
            chamadas.append((args, entrada))
            if erro_ao_juntar and args[:2] == ("pr", "merge"):
                raise RuntimeError("não deu")
            return ""

        m = {"nome": "PL 1/2026", "camara": 1, "ementa": "e", "modulos": [], "juntarSozinho": True}
        pr = {"number": 1, "headRefName": "r", "labels": [{"name": e} for e in etiquetas],
              "body": "texto\n\n" + robo.MARCA.format(robo.json.dumps(estado, ensure_ascii=False))}
        info = {"votacoes": [], "camara": None, "senado": {"situacao": "", "tramitando": "Não", "norma": "Lei nº 15.588 de 15/12/2026"}}
        with mock.patch.multiple(
                robo, gh=gh, git=lambda *a, **k: "", ler_manifesto=lambda _: (Path("p/proposta.json"), m),
                consultar=mock.Mock(side_effect=consulta, return_value=info), achar_lei=lambda *a: dict(self.LEI),
                texto_publicado=mock.Mock(side_effect=publicado_ if isinstance(publicado_, Exception) else None, return_value=publicado_),
                aplicar_lei=lambda *a: resultado, relatorio=lambda *a: "RELATÓRIO"), mock.patch("time.sleep"):
            erro = None
            try:
                robo.cuidar(pr)
            except Exception as e:
                erro = e
        corpos = [c for a, c in chamadas if a[:2] == ("pr", "edit") and "--body-file" in a]
        return {"erro": erro, "estado": robo.ler_estado(corpos[-1]) if corpos else None,
                "comentarios": [c for a, c in chamadas if a[:2] == ("pr", "comment")],
                "acoes": [a for a, _ in chamadas]}

    def setUp(self):
        self.addCleanup(robo._JUNTADOS.clear)

    OK = {"problemas": [], "ajustar": False, "lean": {"ok": True}}
    AJUSTAR = {"problemas": ["art3"], "ajustar": True, "lean": None}

    def test_sem_resposta_nao_mexe_em_nada(self):
        r = self.rodar({"situacao": "esperando o presidente"}, consulta=robo.Indisponivel("fora do ar"))
        self.assertIsInstance(r["erro"], robo.Indisponivel)
        self.assertEqual(r["acoes"], [])

    def test_falha_ao_ler_a_lei_nao_repete_o_comentario(self):
        r = self.rodar({"situacao": "esperando o presidente"}, publicado_=RuntimeError("ilegível"))
        self.assertEqual(len(r["comentarios"]), 1)
        self.assertEqual(r["estado"]["situacao"], "virou lei")
        r = self.rodar(r["estado"], ["virou lei"], publicado_=RuntimeError("ilegível"))
        self.assertEqual(r["comentarios"], [])
        self.assertIsNotNone(r["erro"])

    def test_junta_e_se_falhar_continua_na_proxima(self):
        r = self.rodar({"situacao": "virou lei"}, ["virou lei"], resultado=self.OK, erro_ao_juntar=True)
        self.assertEqual(r["comentarios"], ["RELATÓRIO"])
        self.assertNotIn("lei", r["estado"])
        r = self.rodar(r["estado"], ["virou lei"], resultado=self.OK)
        self.assertEqual(r["comentarios"], [])
        self.assertIn(("pr", "merge", "1", "--squash", "--delete-branch"), r["acoes"])
        self.assertEqual(robo._JUNTADOS, [1])  # só o que juntou de verdade, não a tentativa que falhou
        self.assertEqual(r["estado"]["lei"], 15588)

    def test_pede_ajuste_uma_vez_so(self):
        r = self.rodar({"situacao": "virou lei"}, ["virou lei"], resultado=self.AJUSTAR)
        self.assertTrue(any(robo.AJUSTAR in a for a in r["acoes"]))
        r = self.rodar(r["estado"], ["virou lei"], resultado=self.AJUSTAR)
        self.assertFalse(any(robo.AJUSTAR in a for a in r["acoes"]))
        self.assertFalse(any(a[:2] == ("pr", "merge") for a in r["acoes"]))


class VersaoPrincipal(unittest.TestCase):
    def conferir(self, codigo):
        avisos = []
        gh = lambda *a, entrada=None, escreve=False: avisos.append((a, entrada)) or ""
        lake = mock.Mock(return_value=mock.Mock(returncode=codigo, stdout="", stderr="error: Cide.lean:9"))
        with mock.patch.multiple(robo, gh=gh, git=lambda *a, **k: "abc123\n"), mock.patch("subprocess.run", lake):
            passou = robo.conferir_principal([1, 9])
        self.assertEqual(lake.call_args.args[0], ["lake", "build"])
        return passou, avisos

    def test_passou_nao_avisa(self):
        self.assertEqual(self.conferir(0), (True, []))

    def test_quebrou_abre_aviso_com_o_erro(self):
        passou, [(comando, corpo)] = self.conferir(1)
        self.assertFalse(passou)
        self.assertEqual(comando[:2], ("issue", "create"))
        self.assertIn("#1, #9", comando[3])
        self.assertIn("error: Cide.lean:9", corpo)

    def rodada(self, juntou, passou=True):
        def cuidar(pr):
            if juntou:
                robo._JUNTADOS.append(pr["number"])
        self.addCleanup(robo._JUNTADOS.clear)
        conferir = mock.Mock(return_value=passou)
        with mock.patch.multiple(robo, garantir_etiquetas=mock.DEFAULT, vigiar_vetos=mock.DEFAULT, manter_ligado=mock.DEFAULT,
                                 cuidar=cuidar, conferir_principal=conferir, gh=lambda *a, **k: '[{"number": 7}]'), \
                mock.patch.object(robo.radar, "rodar"), mock.patch("sys.argv", ["robo.py"]):
            robo.main()
        return conferir

    def test_so_confere_se_juntou_algo(self):
        self.rodada(juntou=False).assert_not_called()
        self.rodada(juntou=True).assert_called_once_with([7])

    def test_versao_principal_quebrada_falha_a_rodada(self):
        with self.assertRaises(SystemExit) as e:
            self.rodada(juntou=True, passou=False)
        self.assertIn("versão principal", str(e.exception))


if __name__ == "__main__":
    unittest.main()
