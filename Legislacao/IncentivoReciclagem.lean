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

end IncentivoReciclagem
