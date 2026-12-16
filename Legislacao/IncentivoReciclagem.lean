import Legislacao.Vigencia

/-!
# Incentivo à reciclagem: dedução do imposto de renda (Lei 14.260/2021)

Textos lidos no Planalto em 16/12/2026:

- Lei 14.260/2021, art. 3º (vetado e depois promulgado em 4/8/2022, DOU de 5/8/2022): "nos 5
  (cinco) anos seguintes ao início da produção de efeitos desta Lei, a União facultará às pessoas
  físicas e jurídicas tributadas com base no lucro real a opção pela dedução de parte do imposto de
  renda em virtude do apoio direto a projetos previamente aprovados pelo Ministério do Meio
  Ambiente", nas áreas dos incisos I a VIII (capacitação, cooperativas de catadores,
  equipamentos, pesquisa...);
- Lei 14.260/2021, art. 4º, caput: deduz-se do imposto devido "a quantia efetivamente despendida
  no apoio direto aos projetos";
- art. 4º, I, na redação da LC 222/2025: pessoa física, "limitada a 6% (seis por cento) do imposto
  de renda devido apurado na Declaração de Ajuste Anual", "em conjunto com as deduções de que
  trata o art. 22 da Lei nº 9.532" (os outros incentivos da declaração: cultura, audiovisual,
  fundos da criança e do idoso);
- art. 4º, II, na redação da LC 222/2025: pessoa jurídica, "limitada a 1% (um por cento) do
  imposto devido em cada período de apuração trimestral ou anual, observado o disposto no § 4º do
  art. 3º da Lei nº 9.249" (o adicional de 10% é pago inteiro, sem deduções);
- art. 4º, parágrafo único: a empresa não pode lançar o apoio como despesa no lucro real nem na
  base da CSLL;
- art. 15: a lei "produzirá efeitos a partir de 1º de janeiro do ano seguinte" (2022);
- Decreto 12.106/2024, art. 3º: repete os limites de 6% e 1%.

Valores anuais, em reais. A pessoa jurídica é do lucro real (as outras não podem usar o incentivo).
-/

namespace IncentivoReciclagem

/-- **Nossa leitura** (não é fato) do art. 3º com o art. 15 da Lei 14.260/2021: os efeitos
começam em 1º/1/2022 e os "5 (cinco) anos seguintes" são os anos de 2022 a 2026. A lei não diz se
as partes promulgadas em agosto de 2022 contam do mesmo dia; seguimos o art. 15. -/
def dentroDoPrazo (d : Vigencia.Data) : Bool := decide (2022 ≤ d.ano ∧ d.ano ≤ 2026)

/-- Art. 4º, I: 6% do imposto devido na declaração, junto com os incentivos do art. 22 da Lei
9.532. -/
def limitePf : Rat := 6/100
/-- Art. 4º, II, na redação da LC 222/2025: 1% do imposto devido da empresa. -/
def limitePj : Rat := 1/100

/-- IRPJ de 15% do lucro real (Lei 9.249, art. 3º). -/
def irpjNormal (lucro : Rat) : Rat := 15/100 * lucro
/-- O adicional de 10% sobre o lucro acima de R$ 240 mil no ano (Lei 9.249, art. 3º, § 1º). -/
def adicional (lucro : Rat) : Rat := 10/100 * max 0 (lucro - 240000)

/-- **Nossa leitura** (não é fato) do art. 4º, II, com a Lei 9.249, art. 3º, § 4º: como o adicional
não aceita dedução, o limite é a porcentagem do IRPJ de 15%. A empresa deduz o que gastou no
projeto até esse limite. -/
def deducaoPjCom (limite lucro apoio : Rat) : Rat :=
  min (max 0 apoio) (limite * irpjNormal (max 0 lucro))

/-- **A dedução da empresa no dia `d`** pela Lei 14.260/2021 (art. 3º e art. 4º, II, na redação da
LC 222/2025): até 1% do IRPJ de 15%, só nos anos de 2022 a 2026. -/
def deducaoPj (d : Vigencia.Data) (lucro apoio : Rat) : Rat :=
  if dentroDoPrazo d then deducaoPjCom limitePj lucro apoio else 0

/-- O IRPJ do ano, depois da dedução. O adicional não diminui. -/
def irpj (deducao : Rat) (lucro : Rat) : Rat :=
  irpjNormal lucro - deducao + adicional lucro

/-- **Nossa leitura** (não é fato) do art. 4º, I: a pessoa deduz o que gastou no projeto até 6% do
imposto da declaração, menos o que já usou nos outros incentivos do art. 22 da Lei 9.532. -/
def deducaoPfCom (impostoDevido outrosIncentivos apoio : Rat) : Rat :=
  min (max 0 apoio) (max 0 (limitePf * impostoDevido - outrosIncentivos))

/-- **A dedução da pessoa física no dia `d`** pela Lei 14.260/2021 (art. 3º e art. 4º, I, na
redação da LC 222/2025): só nos anos de 2022 a 2026. -/
def deducaoPf (d : Vigencia.Data) (impostoDevido outrosIncentivos apoio : Rat) : Rat :=
  if dentroDoPrazo d then deducaoPfCom impostoDevido outrosIncentivos apoio else 0

/-! ### Exemplos em reais -/

/-- **Empresa com lucro de R$ 10 milhões em 2025.** IRPJ de 15% = R$ 1,5 milhão; 1% disso = R$ 15
mil. Se ela põe R$ 50 mil num projeto, deduz só R$ 15 mil. -/
theorem empresa_10_milhoes_2025 : deducaoPj ⟨2025, 6, 30⟩ 10000000 50000 = 15000 := by native_decide

/-- A mesma empresa paga de IRPJ R$ 1,5 milhão + R$ 976 mil de adicional − R$ 15 mil = R$ 2.461.000. -/
theorem empresa_10_milhoes_irpj :
    irpj (deducaoPj ⟨2025, 6, 30⟩ 10000000 50000) 10000000 = 2461000 := by native_decide

/-- Se ela põe menos que o limite (R$ 10 mil), deduz tudo: R$ 10 mil. -/
theorem empresa_apoio_abaixo_do_limite : deducaoPj ⟨2025, 6, 30⟩ 10000000 10000 = 10000 := by
  native_decide

/-- O apoio não reduz o adicional: com lucro de R$ 1 milhão, o limite é 1% de R$ 150 mil = R$ 1.500,
mesmo que o imposto todo (com os R$ 76 mil de adicional) seja maior. -/
theorem empresa_1_milhao_limite : deducaoPj ⟨2024, 1, 1⟩ 1000000 100000 = 1500 := by native_decide

/-- **Pessoa com R$ 10 mil de imposto devido na declaração de 2024**, sem outros incentivos: deduz
até R$ 600 (6%). Se já deu R$ 400 a um fundo da criança, sobram R$ 200. -/
theorem pessoa_10_mil_2024 :
    deducaoPf ⟨2024, 12, 31⟩ 10000 0 1000 = 600 ∧ deducaoPf ⟨2024, 12, 31⟩ 10000 400 1000 = 200 := by
  native_decide

/-- **Depois de 2026, o prazo de 5 anos acaba** (nossa leitura do art. 3º): em 2027 a dedução é
zero, para a empresa e para a pessoa. -/
theorem fim_do_prazo :
    deducaoPj ⟨2027, 1, 1⟩ 10000000 50000 = 0 ∧ deducaoPf ⟨2027, 1, 1⟩ 10000 0 1000 = 0 := by
  native_decide

/-- A dedução da empresa nunca passa de 1% do IRPJ de 15%. -/
theorem pj_nunca_passa_do_limite (d : Vigencia.Data) (lucro apoio : Rat) (h : 0 ≤ lucro) :
    deducaoPj d lucro apoio ≤ 1/100 * (15/100 * lucro) := by
  unfold deducaoPj deducaoPjCom limitePj irpjNormal
  split <;> grind

/-! ## PL 1361/2025: o incentivo fica sem prazo e o limite da empresa sobe de 1% para 4%

Mudança feita pelo PL 1361/2025 na Lei 14.260/2021, arts. 3º e 4º. Texto lido em 16/12/2026: o
autógrafo da Câmara de 8/7/2026
(https://www.camara.leg.br/proposicoesWeb/prop_mostrarintegra?codteor=3162768), com a Emenda nº
1-CMA, de redação, aprovada pelo Senado em 15/12/2026. O que muda:

- art. 3º, na redação do art. 2º do PL 1361/2025: sai "nos 5 (cinco) anos seguintes ao início da
  produção de efeitos desta Lei"; a União "facultará às pessoas físicas e às pessoas jurídicas
  tributadas com base no lucro real a dedução de parcela do imposto sobre a renda devido", sem
  prazo. A Emenda 1-CMA acrescenta "nos termos do art. 14-A da Lei Complementar nº 101" (a Lei de
  Responsabilidade Fiscal). O art. 14-A da LC 101 (incluído pela LC 224/2025) pede, para benefício
  de pessoa jurídica, "prazo de vigência, que não poderá ser superior a 5 (cinco) anos" (inciso
  II), salvo investimento de longo prazo (§ 1º). **Nossa leitura** (não é fato): o texto do art. 3º
  não traz data de fim, e as contas abaixo seguem o texto; como a remissão ao art. 14-A pesa no
  prazo da empresa é questão que o texto não resolve;
- art. 4º, II, na redação do art. 2º do PL 1361/2025: pessoa jurídica, "limitada a 4% (quatro por
  cento) do imposto devido em cada período de apuração trimestral ou anual, observado o disposto no
  § 4º do art. 3º da Lei nº 9.249 [...] e na lei orçamentária anual";
- o limite da pessoa física (6%, art. 4º, I) e o parágrafo único do art. 4º não mudam;
- art. 14: muda a composição da Comissão Nacional de Incentivo à Reciclagem (sem conta de imposto).

Começa na data da publicação (art. 4º do PL 1361/2025): `inicioPl1361`. -/

def situacaoPl1361 : String := "projeto: aprovado no Senado em 15/12/2026, vai à sanção" -- @situacao pl-1361-2025
/-- Art. 4º do PL 1361/2025: vale na data da publicação. -/
def inicioPl1361 : Option Vigencia.Data := none -- @publicacao pl-1361-2025

-- @dispositivos pl-1361-2025: art2
/-- Art. 4º, II, na redação do PL 1361/2025: 4% do imposto devido da empresa. -/
def limitePjPl1361 : Rat := 4/100

/-- **Nossa leitura** (não é fato) do art. 4º, II, na redação do PL 1361/2025: a empresa deduz o
que gastou no projeto até 4% do IRPJ de 15% (o adicional continua sem dedução), em qualquer ano.
O texto também manda observar a lei orçamentária anual; o teto que ela fixar para o total do
incentivo não está nesta conta. -/
def deducaoPjPl1361 (lucro apoio : Rat) : Rat := deducaoPjCom limitePjPl1361 lucro apoio

/-- **Nossa leitura** (não é fato) do art. 3º, na redação do PL 1361/2025: a dedução da pessoa
física fica sem prazo, com o mesmo limite de 6% do art. 4º, I. -/
def deducaoPfPl1361 (impostoDevido outrosIncentivos apoio : Rat) : Rat :=
  deducaoPfCom impostoDevido outrosIncentivos apoio
-- @fim

/-- **A dedução da empresa no dia `d`:** a regra anterior (`deducaoPj`, Lei 14.260/2021 na redação
da LC 222/2025) até o início da mudança feita pelo PL 1361/2025; dali em diante, a do PL. -/
def deducaoPjNoDia (d : Vigencia.Data) (lucro apoio : Rat) : Rat :=
  Vigencia.desde inicioPl1361 d (deducaoPjPl1361 lucro apoio) (deducaoPj d lucro apoio)

/-- **A dedução da pessoa física no dia `d`:** a regra anterior (`deducaoPf`) até o início da
mudança feita pelo PL 1361/2025; dali em diante, a do PL. -/
def deducaoPfNoDia (d : Vigencia.Data) (impostoDevido outrosIncentivos apoio : Rat) : Rat :=
  Vigencia.desde inicioPl1361 d (deducaoPfPl1361 impostoDevido outrosIncentivos apoio)
    (deducaoPf d impostoDevido outrosIncentivos apoio)

-- @dispositivos pl-1361-2025: art2
/-- **Empresa com lucro de R$ 10 milhões.** IRPJ de 15% = R$ 1,5 milhão. Com a mudança feita pelo
PL 1361/2025, o limite é 4% disso, R$ 60 mil (eram R$ 15 mil com 1%). Se ela põe R$ 50 mil num
projeto, deduz os R$ 50 mil. -/
theorem pl1361_empresa_10_milhoes :
    deducaoPjPl1361 10000000 50000 = 50000 ∧ deducaoPjPl1361 10000000 100000 = 60000 := by
  native_decide

/-- A mesma empresa, com R$ 50 mil no projeto, paga de IRPJ R$ 1,5 milhão + R$ 976 mil de
adicional − R$ 50 mil = R$ 2.426.000 (eram R$ 2.461.000 com o limite de 1%). -/
theorem pl1361_empresa_10_milhoes_irpj :
    irpj (deducaoPjPl1361 10000000 50000) 10000000 = 2426000 := by native_decide

/-- **De cada R$ 100 de IRPJ de 15%**, a empresa pode passar até R$ 4 a projetos de reciclagem e
descontar do imposto (eram R$ 1). -/
theorem pl1361_de_cada_100 : deducaoPjPl1361 (100 / (15/100)) 1000 = 4 := by native_decide

/-- O limite da empresa fica 4 vezes o da regra anterior, para qualquer lucro, quando ela põe no
projeto o bastante para usar o limite todo. -/
theorem pl1361_quatro_vezes (lucro : Rat) (h : 0 ≤ lucro) :
    deducaoPjPl1361 lucro (lucro) = 4 * deducaoPjCom limitePj lucro lucro := by
  unfold deducaoPjPl1361 deducaoPjCom limitePjPl1361 limitePj irpjNormal
  grind

/-- **Sem prazo:** com a mudança feita pelo PL 1361/2025, a dedução vale em 2027, 2030 ou 2040 do
mesmo jeito. -/
theorem pl1361_sem_prazo :
    deducaoPfPl1361 10000 0 1000 = 600 ∧ deducaoPjPl1361 10000000 50000 = 50000 := by
  native_decide
-- @fim

/-- **Antes do início da mudança feita pelo PL 1361/2025, vale a regra anterior**, com o limite de
1% e o prazo de 2022 a 2026. -/
theorem pl1361_antes_vale_a_regra_anterior (d : Vigencia.Data) (lucro apoio imposto outros : Rat)
    (h : Vigencia.antesDe inicioPl1361 d = true) :
    deducaoPjNoDia d lucro apoio = deducaoPj d lucro apoio ∧
    deducaoPfNoDia d imposto outros apoio = deducaoPf d imposto outros apoio :=
  ⟨Vigencia.desde_antesDe _ _ _ _ h, Vigencia.desde_antesDe _ _ _ _ h⟩

end IncentivoReciclagem
