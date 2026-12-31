"""Testes do robô com uma lei de mentira.

    python -m unittest discover -s .github/robo -p 'teste_*.py'
"""

import os
import subprocess
import tempfile
import unittest
from datetime import date, timedelta
from pathlib import Path
from unittest import mock

import lean
import radar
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


    def test_veto_dentro_das_aspas(self):  # como na Lei 15.616/2026, art. 12
        enviado = ENVIADO.replace("do imposto devido.” (NR)", "do imposto devido;\nIII – na formação de "
                                  "catadores.\n§ 1º-A O regulamento dirá como.” (NR)\n“Art. 4º-B. Outra regra:\nI – "
                                  "primeira; e\nII – segunda.”")
        lei = enviado.replace("III – na formação de catadores.", "III – (VETADO).").replace(
            "Outra regra:\nI – primeira; e\nII – segunda.", "(VETADO).")
        r = texto.comparar(enviado, lei)
        self.assertEqual(r["vetados"], ["art2/art4.III", "art2/art4-B", "art2/art4-B.I", "art2/art4-B.II"])
        self.assertEqual(r["diferentes"], ["art2"])  # o Lean que depende do art. 2º continua pedindo ajuste
        self.assertEqual(texto.comparar(enviado, enviado)["vetados"], [])

    def test_varios_artigos_na_mesma_citacao(self):  # como o art. 3º-B do CPP na Lei 13.964/2019
        t = ("Art. 1º O Código passa a vigorar assim: “Do Juiz Art. 3º-A. Uma regra. Art. 3º-B. Outra, como no art. 3º "
             "desta Lei: § 1º (VETADO). § 2º Mais uma.” (NR) Art. 2º Entra em vigor na data de sua publicação.")
        self.assertEqual([r for r, s in texto.citados(t).items() if s == "vetado"], ["art1/art3-B.§1"])

    def test_titulo_do_capitulo_seguinte_nao_esconde_o_veto(self):  # como na Lei 15.616/2026, art. 16, § 7º
        enviado = ENVIADO.replace("como comprovar.", "como comprovar.\nCAPITULO II\nDISPOSIÇÕES FINAIS")
        lei = enviado.replace("O regulamento dirá como comprovar.", "(VETADO).").replace("CAPITULO", "CAPÍTULO")
        self.assertEqual(texto.comparar(enviado, lei)["vetados"], ["art3.§2"])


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


    def test_planalto_mantem_as_aspas(self):
        pagina = mock.MagicMock()
        pagina.__enter__.return_value.read.return_value = "“Art. 4º” – à".encode("cp1252")
        with mock.patch("urllib.request.urlopen", return_value=pagina):
            self.assertEqual(robo.baixar("https://planalto.exemplo/lei", json_=False), "“Art. 4º” – à")


class VetoDerrubado(unittest.TestCase):
    ENVIADO = ENVIADO.replace("do imposto devido.” (NR)", "do imposto devido;\nIII – na formação de catadores.” (NR)")
    # O texto do que volta usa outras aspas, como na Lei 13.853/2019.
    VOLTOU = "<p>as seguintes partes vetadas da Lei:</p><p>\"Art. 2º ... 'Art. 4º ....</p><p>III - na formação de catadores.'\" (NR)</p>"
    PUB = {"tipo": "PUB", "data": "29/12/2026", "idBinario": "1"}
    VEP = {"tipo": "VEP", "data": "20/03/2027", "idBinario": "7"}

    def vigiar(self, pubs, lei=None, tipo="lei", ja_abertos="[]", texto_do_veto=VOLTOU):
        avisos = []

        def gh(*args, entrada=None, escreve=False):
            if args[1] == "create":
                avisos.append((args[args.index("--title") + 1], entrada))
            return ja_abertos

        def baixar(url, json_=True):
            if not json_:
                return texto_do_veto
            return {"DetalheDocumento": {"documentos": {"documento": [{"publicacoes": {"publicacao": pubs}}]}}} if pubs else None

        with tempfile.TemporaryDirectory() as pasta:
            p = Path(pasta) / "propostas/pl-1-2026"
            p.mkdir(parents=True)
            (p / "autografo.txt").write_text(self.ENVIADO)
            lei = {"nome": "Lei nº 1 de 29/12/2026", "senado": "9", "vetados": ["art2/art4.III", "art3.§1"], **(lei or {})}
            (p / "proposta.json").write_text(robo.json.dumps({
                "tipo": tipo, "textoEnviado": "propostas/pl-1-2026/autografo.txt", "modulos": ["Legislacao/A.lean"], "lei": lei}))
            with mock.patch.multiple(robo, RAIZ=Path(pasta), gh=gh, baixar_ou_nada=baixar), mock.patch("builtins.print"):
                robo.vigiar_vetos()
        return avisos

    def test_avisa_com_o_texto_e_o_que_voltou(self):
        [(titulo, corpo)] = self.vigiar([self.VEP, self.PUB])
        self.assertEqual(titulo, "Lei nº 1 de 29/12/2026: veto derrubado (publicado em 20/03/2027)")
        self.assertIn("https://legis.senado.leg.br/norma/9/publicacao/7", corpo)
        self.assertIn("reconheceu nesse texto: art2/art4.III\n", corpo)  # o art3.§1 continua vetado
        self.assertIn("`Legislacao/A.lean`", corpo)

    def test_avisa_mesmo_sem_veto_anotado_ou_sem_o_texto(self):
        self.assertEqual(len(self.vigiar([self.VEP], lei={"vetados": []})), 1)
        self.assertEqual(len(self.vigiar([self.VEP], texto_do_veto=None)), 1)
        [(_, corpo)] = self.vigiar([{"tipo": "VEP", "data": "20/03/2027"}])
        self.assertIn("https://legis.senado.leg.br/norma/9\n", corpo)

    def test_um_aviso_por_publicacao_e_nenhum_repetido(self):
        outro = {**self.VEP, "data": "02/07/2027", "tipo": "VET"}
        self.assertEqual(len(self.vigiar([outro, self.VEP])), 2)
        self.assertEqual(self.vigiar([self.VEP], ja_abertos='[{"title":"Lei nº 1 de 29/12/2026: veto derrubado (publicado em 20/03/2027)"}]'), [])

    def test_sem_veto_derrubado_fica_quieto(self):
        self.assertEqual(self.vigiar([self.PUB, {"tipo": "RET", "data": "30/12/2026", "idBinario": "2"}]), [])
        self.assertEqual(self.vigiar(None), [])  # o Senado não respondeu
        self.assertEqual(self.vigiar([self.VEP], tipo="emc"), [])


class Rodada(unittest.TestCase):
    """O `cuidar` inteiro, com GitHub, git e Congresso de mentira."""

    LEI = {"numero": 15588, "nome": "Lei nº 15.588", "publicacao": [2026, 12, 16], "assinatura": "15/12/2026",
           "senado": "9", "binario": "1", "fonte": "x"}

    def rodar(self, estado, etiquetas=(), consulta=None, resultado=None, publicado_=("texto", "fonte"), erro_ao_juntar=False,
              principal="aaa"):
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
                robo, gh=gh, git=lambda *a, **k: principal if a[0] == "rev-parse" else "", ler_manifesto=lambda _: (Path("p/proposta.json"), m),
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
        self.addCleanup(robo._CHAMAR["prs"].clear)
        pasta = tempfile.TemporaryDirectory()
        self.addCleanup(pasta.cleanup)
        self.saida = Path(pasta.name) / "saida"
        self.saida.touch()
        ambiente = mock.patch.dict(os.environ, GITHUB_OUTPUT=str(self.saida))
        ambiente.start()
        self.addCleanup(ambiente.stop)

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
        self.assertEqual(self.saida.read_text(), "prs=1\n")  # o escritor é chamado nesta mesma rodada
        r = self.rodar(r["estado"], ["virou lei"], resultado=self.AJUSTAR)
        self.assertEqual(self.saida.read_text(), "prs=1\n")
        self.assertFalse(any(robo.AJUSTAR in a for a in r["acoes"]))
        self.assertFalse(any(a[:2] == ("pr", "merge") for a in r["acoes"]))

    def test_chama_todos_os_marcados_e_nada_na_rodada_seca(self):
        robo.chamar_escritor("prs", 8)
        robo.chamar_escritor("prs", 28)
        self.assertEqual(self.saida.read_text().splitlines()[-1], "prs=8 28")  # o GitHub fica com a última
        with mock.patch.object(robo, "SECO", True):
            robo.chamar_escritor("prs", 35)
        self.assertNotIn("35", self.saida.read_text())

    def test_conflito_pede_de_novo_so_se_a_principal_andar(self):
        conflito = {"problemas": [], "conflitos": ["Legislacao/Ipi.lean"], "ajustar": True, "lean": None}
        pediu = lambda r: any(robo.AJUSTAR in a for a in r["acoes"])
        r = self.rodar({"situacao": "virou lei"}, ["virou lei"], resultado=conflito)
        self.assertTrue(pediu(r))
        self.assertFalse(any(a[:2] == ("pr", "merge") for a in r["acoes"]))
        estado = r["estado"]
        self.assertFalse(pediu(self.rodar(estado, ["virou lei"], resultado=conflito)))
        self.assertTrue(pediu(self.rodar(estado, ["virou lei"], resultado=conflito, principal="bbb")))


class TrazerPrincipal(unittest.TestCase):
    """Com git de verdade: um repositório, um ramo de projeto e a versão principal que andou."""

    ANTES = {"Legislacao.lean": "import A\nimport B\nimport Z\n", "Regra.lean": "def limite := 1\n\ndef outro := 5\n"}

    def trazer(self, ramo, principal):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        origem, self.pasta = Path(tmp.name) / "origem", Path(tmp.name) / "ramo"
        git = lambda *a, cwd=origem: subprocess.run(
            ["git", *robo.QUEM, *a], cwd=cwd, check=True, capture_output=True, text=True).stdout

        def commit(arquivos):
            for nome, corpo in arquivos.items():
                (origem / nome).write_text(corpo)
            git("add", "-A")
            git("commit", "-m", "x")

        origem.mkdir()
        git("init", "-b", "main")
        commit(self.ANTES)
        git("switch", "-c", "projeto")
        commit(ramo)
        git("switch", "main")
        if principal:
            commit(principal)
        git("clone", "-b", "projeto", str(origem), str(self.pasta), cwd=origem.parent)
        antes = git("rev-parse", "HEAD", cwd=self.pasta)
        with mock.patch("builtins.print"):
            conflitos = robo.trazer_principal(self.pasta)
        self.assertEqual(git("status", "--porcelain", cwd=self.pasta), "")  # nunca deixa uma junção pela metade
        self.andou = git("rev-parse", "HEAD", cwd=self.pasta) != antes
        self.tem_a_principal = not git("rev-list", "HEAD..origin/main", cwd=self.pasta)
        return conflitos

    def ler(self, nome):
        return (self.pasta / nome).read_text()

    def test_nada_novo_na_principal(self):
        self.assertEqual(self.trazer({"Regra.lean": "def limite := 4\n"}, None), [])
        self.assertFalse(self.andou)

    def test_sem_conflito(self):
        self.assertEqual(self.trazer({"Regra.lean": "def limite := 4\n\ndef outro := 5\n"},
                                     {"Legislacao.lean": "import A\nimport B\nimport C\nimport Z\n"}), [])
        self.assertTrue(self.tem_a_principal)
        self.assertIn("limite := 4", self.ler("Regra.lean"))
        self.assertIn("import C", self.ler("Legislacao.lean"))

    def test_conflito_nos_imports_fica_com_todos(self):  # como o PR #8 com o #12
        self.assertEqual(self.trazer({"Legislacao.lean": "import A\nimport B\nimport Projeto\nimport Z\n"},
                                     {"Legislacao.lean": "import A\nimport B\nimport Principal\nimport Z\n"}), [])
        self.assertTrue(self.tem_a_principal)
        self.assertEqual(self.ler("Legislacao.lean"), "import A\nimport B\nimport Principal\nimport Projeto\nimport Z\n")

    def test_import_tirado_por_um_lado_nao_volta(self):
        self.assertEqual(self.trazer({"Legislacao.lean": "import A\nimport Projeto\nimport Z\n"},
                                     {"Legislacao.lean": "import A\nimport B\nimport Principal\nimport Z\n"}), [])
        self.assertEqual(self.ler("Legislacao.lean"), "import A\nimport Principal\nimport Projeto\nimport Z\n")

    def test_conflito_na_regra_nao_mexe_no_ramo(self):  # como o PR #28 com o #1
        r = self.trazer({"Regra.lean": "import P\ndef limite := 4\n", "Legislacao.lean": "import A\nimport P\n"},
                        {"Regra.lean": "import Q\ndef limite := 9\n", "Legislacao.lean": "import A\nimport Q\n"})
        self.assertEqual(r, ["Regra.lean"])  # o conflito dos imports o robô resolveria
        self.assertFalse(self.andou)
        self.assertIn("limite := 4", self.ler("Regra.lean"))

    def test_conflito_pede_ajuste_mesmo_com_a_lei_igual(self):
        with tempfile.TemporaryDirectory() as tmp:
            pasta = Path(tmp)
            (pasta / "p").mkdir()
            (pasta / "p" / "a.txt").write_text(ENVIADO)
            (pasta / "R.lean").write_text(LEAN)
            m = {"nome": "PL 1/2026", "textoEnviado": "p/a.txt", "modulos": ["R.lean"]}
            lei = {"nome": "Lei nº 1", "numero": 1, "publicacao": [2026, 12, 31], "assinatura": "31/12/2026"}
            res = robo.aplicar_lei(pasta, pasta / "p" / "proposta.json", m, lei, publicado({}), ["R.lean"])
            self.assertTrue(res["ajustar"])
            self.assertTrue((pasta / "p" / "publicado.txt").is_file())  # o escritor precisa dele
            rel = robo.relatorio(m, lei, res)
        self.assertIn("mudaram os mesmos trechos", rel)
        self.assertNotIn("a lei saiu diferente", rel)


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
                                 fechar_avisos=mock.DEFAULT,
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


class FecharAvisos(unittest.TestCase):
    def test_fecha_so_o_aviso_do_que_foi_juntado_ha_pouco(self):
        hoje, velho = f"{date.today()}T10:00:00Z", f"{date.today() - timedelta(days=30)}T10:00:00Z"
        texto_pr = "Escrito pelo Claude no servidor, a partir do aviso #{} do radar."
        prs = [{"number": 6, "body": texto_pr.format(5), "mergedAt": hoje},
               {"number": 12, "body": texto_pr.format(10), "mergedAt": hoje},  # o aviso #10 já está fechado
               {"number": 9, "body": texto_pr.format(2), "mergedAt": velho},  # reaberto à mão: não mexe
               {"number": 1, "body": "feito à mão", "mergedAt": hoje}]
        feito = []

        def gh(*a, entrada=None, escreve=False):
            if a[:2] == ("issue", "list"):
                return robo.json.dumps([{"number": 2}, {"number": 5}, {"number": 7}])
            if a[:2] == ("pr", "list"):
                return robo.json.dumps(prs)
            feito.append(a)
            return ""

        with mock.patch.object(robo, "gh", gh), mock.patch("builtins.print"):
            robo.fechar_avisos()
        self.assertEqual([a[:3] for a in feito], [("issue", "close", "5")])
        self.assertIn("#6", feito[0][-1])


class RadarDasLeis(unittest.TestCase):
    HOJE = date(2026, 12, 31)
    LEIS = [
        {"id": "1", "numero": "15616", "normaNome": "Lei nº 15.616 de 29/12/2026", "dataassinatura": "29/12/2026",
         "ementa": "Dispõe sobre vídeo sob demanda e cria nova modalidade de Condecine."},
        {"id": "2", "numero": "15610", "normaNome": "Lei nº 15.610 de 28/12/2026", "dataassinatura": "28/12/2026",
         "ementa": "Dá nome a uma ponte."},
        {"id": "3", "numero": "15000", "normaNome": "Lei nº 15.000 de 02/02/2026", "dataassinatura": "02/02/2026",
         "ementa": "Altera o imposto de renda."},
    ]
    FICHAS = [{"identificacao": "VET 66/2026"}, {"identificacao": "PL 2331/2022 (Substitutivo-CD)", "codigoMateria": 9}]

    def baixar(self, url):
        if "/legislacao/lista?tipo=LEI&ano=2026" in url:
            return {"ListaDocumento": {"documentos": {"documento": self.LEIS}}}
        if "numeroNorma=15616" in url:
            return self.FICHAS
        return None

    def test_so_as_de_imposto_e_recentes_com_o_projeto_de_origem(self):
        [e] = radar.eventos_leis(self.baixar, self.HOJE)
        self.assertEqual((e["projeto"], e["data"]), ("PL 2331/2022", "2026-12-29"))
        self.assertIn("virou a Lei nº 15.616", e["o_que"])

    def test_lei_sem_projeto_avisa_e_nao_para(self):
        with mock.patch.object(self, "FICHAS", [{"identificacao": "VET 66/2026"}]), mock.patch("builtins.print") as p:
            self.assertEqual(radar.eventos_leis(self.baixar, self.HOJE), [])
        self.assertIn("15.616", p.call_args.args[0])

    def rodar(self, avisos, prs=()):
        feito, self.chamados = [], []

        def gh(*a, entrada=None, escreve=False):
            if a[1] == "list":
                return robo.json.dumps(list(prs) if a[0] == "pr" else avisos)
            feito.append(a)
            return "https://github.com/dono/repo/issues/34\n" if a[1] == "create" else ""

        evento = radar.eventos_leis(self.baixar, self.HOJE)
        with tempfile.TemporaryDirectory() as raiz, mock.patch("builtins.print"), mock.patch.multiple(
                radar, eventos_camara=lambda *a: [], eventos_senado=lambda *a: [], eventos_leis=lambda *a: evento):
            radar.rodar(None, gh, Path(raiz), 3, False, lambda *a: self.chamados.append(a))
        return feito

    def test_aviso_novo_vai_para_o_escritor(self):
        [a] = self.rodar([])
        self.assertEqual(a[:2], ("issue", "create"))
        self.assertIn(radar.ESCREVER, a)
        self.assertEqual(self.chamados, [("avisos", 34)])

    def test_projeto_com_pull_request_fica_quieto(self):
        self.assertEqual(self.rodar([], prs=[{"title": "PL 2.331/2022: Condecine do streaming"}]), [])
        self.assertEqual(self.chamados, [])

    def test_reabre_o_que_nao_deu_e_pede_para_ler_de_novo(self):
        aviso = {"number": 40, "title": "PL 2331/2022: Dispõe…", "body": "x", "state": "CLOSED", "labels": [{"name": radar.NAO_DEU}]}
        feito = self.rodar([aviso])
        self.assertIn(("issue", "reopen", "40"), feito)
        self.assertIn(("issue", "edit", "40", "--remove-label", radar.NAO_DEU, "--add-label", radar.ESCREVER), feito)
        self.assertEqual(self.chamados, [("avisos", 40)])

    def test_a_outra_ficha_do_senado_e_o_mesmo_projeto(self):
        ficha = {"identificacao": "PL 3040/2025 (Substitutivo-CD)", "siglaTipoDeliberacao": "APROVADA_NO_PLENARIO",
                 "ementa": "Incentivo fiscal.", "id": 1, "codigoMateria": 2, "dataDeliberacao": "2026-12-30"}
        [e] = radar.eventos_senado(lambda url: [ficha], self.HOJE, self.HOJE)
        self.assertEqual(e["projeto"], "PL 3040/2025")


if __name__ == "__main__":
    unittest.main()
