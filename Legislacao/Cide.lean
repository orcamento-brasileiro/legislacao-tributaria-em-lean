import Legislacao.Vigencia

/-!
# Cide-combustíveis

Textos lidos no Planalto em 15/12/2026:

- CF art. 177, § 4º (a contribuição sobre combustíveis; o Executivo pode reduzir e restabelecer a
  alíquota sem esperar o ano seguinte) e art. 159, III e § 4º (29% para os estados; deles, 25% para
  as cidades).
- Lei 10.336/2001, art. 5º (alíquotas máximas por m³ ou tonelada, na redação da Lei 10.636/2002) e
  art. 9º (o Executivo pode reduzir e restabelecer até o valor do art. 5º).
- Decreto 5.060/2004, com as mudanças dos Decretos 8.395/2015, 9.391/2018, 13.134, 13.159 e
  13.200 de 2026: gasolina R$ 100/m³; diesel, querosene, GLP e álcool a zero; e a gasolina a zero
  de 10/10/2026 a 31/12/2026 (art. 1º-A, prorrogado duas vezes).
-/

namespace Cide

inductive Produto | gasolina | diesel | querosene | gas | alcool
  deriving DecidableEq

/-- Teto da lei (art. 5º), em R$ por m³ (GLP por tonelada). -/
def tetoLei : Produto → Rat
  | .gasolina => 860
  | .diesel => 390
  | .querosene => 921/10
  | .gas => 250
  | .alcool => 372/10

/-- Alíquota do decreto numa data `aaaammdd`. -/
def aliquota (data : Nat) : Produto → Rat
  | .gasolina => if 20261010 ≤ data ∧ data ≤ 20261231 then 0 else 100
  | _ => 0

/-- O decreto nunca passa do teto da lei (art. 9º), em nenhuma data. -/
theorem decreto_cabe_na_lei (data : Nat) (p : Produto) : aliquota data p ≤ tetoLei p := by
  cases p <;> simp only [aliquota, tetoLei] <;> (try split) <;> native_decide

/-- Na gasolina, R$ 0,10 por litro (12% do teto da lei); um tanque de 50 litros, R$ 5. De 10/10
a 31/12/2026, nada. -/
theorem gasolina_por_litro :
    aliquota 20260901 .gasolina / 1000 = 1/10 ∧
    aliquota 20260901 .gasolina / tetoLei .gasolina = 5/43 ∧
    50 * aliquota 20260901 .gasolina / 1000 = 5 ∧
    aliquota 20261215 .gasolina = 0 ∧ aliquota 20270101 .gasolina = 100 := by
  native_decide

/-- Repartição (CF art. 159, III e § 4º): de cada R$ 100, R$ 29 vão aos estados, e deles R$ 7,25
seguem para as cidades; a União fica com R$ 71. -/
def estados (arrecadado : Rat) : Rat := 29/100 * arrecadado
def cidades (arrecadado : Rat) : Rat := 25/100 * estados arrecadado

theorem reparticao : estados 100 - cidades 100 = 87/4 ∧ cidades 100 = 29/4 ∧
    100 - estados 100 = 71 := by native_decide

/-! ## PL 6.155/2026: a CIDE-Digital, sobre as grandes empresas de serviços digitais

Contribuição criada pelo PL 6.155/2026, Capítulo I (arts. 1º a 13). Antes dela não havia
contribuição sobre essas receitas: a regra anterior é zero. Texto lido em 16/12/2026: o autógrafo
enviado à sanção pela Câmara em 11/12/2026
(https://www.camara.leg.br/proposicoesWeb/prop_mostrarintegra?codteor=3214855).

O que o texto diz:

- art. 2º, I a III: os serviços digitais são a exploração da atenção (publicidade, impulsionamento),
  a intermediação (marketplaces, lojas de aplicativos, redes sociais) e a exploração de dados;
- art. 2º, VI: "agente econômico de grande porte" é o grupo que, no ano anterior, teve "receita
  bruta global igual ou superior a € 750.000.000,00" **e** "receita bruta igual ou superior a
  R$ 100.000.000,00" de serviços digitais com usuários no Brasil; art. 5º, § 2º: no ano em que
  começa a atividade, os limites são proporcionais aos meses;
- art. 7º: a base é a receita bruta mensal desses serviços; o § 1º tira os tributos cobrados do
  cliente, os descontos incondicionais e cancelamentos, o que é repassado a outro contribuinte da
  CIDE-Digital pelo mesmo anúncio e o que é de terceiros (no marketplace, só a comissão entra);
- art. 9º: "A alíquota da CIDE-Digital é de 5%"; § 3º: pode ser reduzida "em até 75%" para quem
  emprega muita gente com carteira no Brasil; § 4º: não pagam as receitas que já pagam a CIDE da
  Lei 10.168/2000 (a dos royalties e da tecnologia);
- art. 12: multas de R$ 100.000 por mês de atraso da declaração e de 3% do valor omitido (no mínimo
  R$ 100.000); § 1º: somadas no mês, no máximo 5% da receita bruta mensal sujeita à contribuição;
  § 2º: os R$ 100 milhões e as multas são corrigidos pelo IPCA todo ano;
- art. 40: a lei vale na data da publicação; o Capítulo I (CIDE-Digital) e o Capítulo III (CSLL)
  produzem efeitos "a partir do primeiro dia do quarto mês subsequente ao de sua publicação" (I);
  as Seções I e II do Capítulo V (Sistema S e títulos isentos), "a partir do dia 1° de janeiro de
  2027" (IV).

O PL 6.155/2026 muda também `LucroEmpresas.lean` (CSLL dos bancos), `SistemaS.lean` (retribuição
da Receita) e `Investimentos.lean` (LCI, LCA, CRI, CRA e LIG). -/

def situacaoPl6155 : String := "Lei nº 15.588 de 15/12/2026, publicada em 16/12/2026" -- @situacao pl-6155-2026
/-- Art. 40, caput: a lei vale na data da publicação. -/
def inicioPl6155 : Option Vigencia.Data := some ⟨2026, 12, 16⟩ -- @publicacao pl-6155-2026

-- @dispositivos pl-6155-2026: art40 art40.I art40.IV
/-- Art. 40, I: Capítulos I (CIDE-Digital) e III (CSLL) a partir do primeiro dia do quarto mês
depois do mês da publicação. -/
def inicioCapitulosIeIIIPl6155 : Option Vigencia.Data := inicioPl6155.map Vigencia.quartoMesApos

/-- Art. 40, IV: Seções I e II do Capítulo V a partir de 1º/1/2027. **Nossa leitura** (não é fato):
se a lei for publicada depois de 1º/1/2027, essas seções valem da data da publicação, porque uma lei
não alcança os dias antes de existir. -/
def inicioCapituloVPl6155 : Option Vigencia.Data :=
  inicioPl6155.map fun p => if Vigencia.ateh ⟨2027, 1, 1⟩ p then p else ⟨2027, 1, 1⟩

/-- Publicada em dezembro de 2026, a CIDE-Digital e a CSLL nova começam em 1º/4/2027; publicada em
janeiro de 2027, em 1º/5/2027. -/
theorem pl6155_quarto_mes :
    Vigencia.quartoMesApos ⟨2026, 12, 20⟩ = ⟨2027, 4, 1⟩ ∧
    Vigencia.quartoMesApos ⟨2027, 1, 8⟩ = ⟨2027, 5, 1⟩ := by decide
-- @fim

-- @dispositivos pl-6155-2026: art2.VI art2.VI.a art2.VI.b art5.§2 art7 art7.§1 art7.§1.I art7.§1.II art7.§1.III art7.§1.IV art9 art9.§3 art9.§4 art12 art12.I art12.II art12.§1
/-- Art. 2º, VI, com o § 2º do art. 5º: é de grande porte quem teve, no ano anterior, receita
global de € 750 milhões ou mais **e** R$ 100 milhões ou mais de serviços digitais com usuários no
Brasil. `meses` é o número de meses de atividade no ano (12 num ano inteiro). Os valores em euros
são convertidos para reais pela regra do regulamento (art. 2º, VI, a). -/
def grandePorte (meses : Nat) (globalEuros digitalBrasil : Rat) : Bool :=
  decide (750000000 * meses / 12 ≤ globalEuros ∧ 100000000 * meses / 12 ≤ digitalBrasil)

/-- As receitas de um mês, para a base do art. 7º. -/
structure ReceitaDigital where
  /-- receita bruta dos serviços digitais de exploração da atenção, intermediação e dados -/
  bruta : Rat
  /-- tributos cobrados do cliente sobre a própria receita (§ 1º, I) -/
  tributosCobrados : Rat := 0
  /-- descontos incondicionais e serviços cancelados (§ 1º, II) -/
  descontos : Rat := 0
  /-- repasses a outro contribuinte da CIDE-Digital pelo mesmo anúncio (§ 1º, III) -/
  repassesContribuinte : Rat := 0
  /-- valores de terceiros, como o preço do produto vendido no marketplace (§ 1º, IV) -/
  deTerceiros : Rat := 0
  /-- parte que já paga a CIDE da Lei 10.168/2000 (art. 9º, § 4º) -/
  cideRoyalties : Rat := 0

/-- Base de cálculo do mês (art. 7º e art. 9º, § 4º), nunca negativa. -/
def ReceitaDigital.base (r : ReceitaDigital) : Rat :=
  max 0 (r.bruta - r.tributosCobrados - r.descontos - r.repassesContribuinte - r.deTerceiros
    - r.cideRoyalties)

/-- Art. 9º: 5%. `reducao` é a redução do § 3º, em % da alíquota, de 0 a 75. -/
def aliquotaDigital (reducao : Rat) : Rat := 5 * (1 - min 75 (max 0 reducao) / 100)

/-- **Nossa leitura** (não é fato) do Capítulo I: a CIDE-Digital do mês de quem é de grande porte. -/
def cideDigital (grande : Bool) (reducao : Rat) (r : ReceitaDigital) : Rat :=
  if grande then aliquotaDigital reducao / 100 * r.base else 0

/-- Art. 12, I e II, com o § 1º: multas de um mês por `mesesAtraso` da declaração e pelo valor
omitido, limitadas a 5% da receita bruta mensal sujeita à contribuição. -/
def multaDigital (mesesAtraso : Nat) (omitido receitaMes : Rat) : Rat :=
  let atraso := 100000 * mesesAtraso
  let omissao := if omitido > 0 then max 100000 (3/100 * omitido) else 0
  min (atraso + omissao) (5/100 * receitaMes)

/-- De cada R$ 100 de base, R$ 5. Com a redução máxima do § 3º (75%), R$ 1,25; a redução nunca
passa de 75%, mesmo que se peça mais. -/
theorem pl6155_cinco_por_cento :
    cideDigital true 0 { bruta := 100 } = 5 ∧ cideDigital true 75 { bruta := 100 } = 5/4 ∧
    aliquotaDigital 90 = aliquotaDigital 75 := by native_decide

/-- Um marketplace vende R$ 1 bilhão em produtos de lojistas no mês e fica com R$ 150 milhões de
comissão: a base é só a comissão (art. 7º, § 1º, IV), e a CIDE-Digital do mês, R$ 7,5 milhões. -/
theorem pl6155_marketplace :
    cideDigital true 0 { bruta := 1000000000, deTerceiros := 850000000 } = 7500000 := by
  native_decide

/-- Os dois limites valem juntos: um grupo com receita global de € 700 milhões não é de grande
porte, mesmo com R$ 1 bilhão no Brasil; um com € 10 bilhões no mundo e R$ 99 milhões no Brasil,
também não. No ano em que começa, com 6 meses de atividade, bastam € 375 milhões e R$ 50 milhões. -/
theorem pl6155_grande_porte :
    grandePorte 12 700000000 1000000000 = false ∧
    grandePorte 12 10000000000 99000000 = false ∧
    grandePorte 12 750000000 100000000 = true ∧
    grandePorte 6 375000000 50000000 = true := by native_decide

/-- Quem não é de grande porte não paga, qualquer que seja a receita. -/
theorem pl6155_pequeno_nao_paga (reducao : Rat) (r : ReceitaDigital) :
    cideDigital false reducao r = 0 := rfl

/-- Multas: 3 meses de atraso dão R$ 300 mil; omitir R$ 1 milhão dá o mínimo de R$ 100 mil. Para
uma receita mensal de R$ 4 milhões, o teto do § 1º é R$ 200 mil. -/
theorem pl6155_multas :
    multaDigital 3 0 100000000 = 300000 ∧ multaDigital 0 1000000 100000000 = 100000 ∧
    multaDigital 3 1000000 4000000 = 200000 := by native_decide
-- @fim

/-- **A CIDE-Digital no dia `d`:** zero antes do início do Capítulo I do PL 6.155/2026; dali em
diante, a contribuição do art. 9º. -/
def cideDigitalNoDia (d : Vigencia.Data) (grande : Bool) (reducao : Rat) (r : ReceitaDigital) : Rat :=
  Vigencia.desde inicioCapitulosIeIIIPl6155 d (cideDigital grande reducao r) 0

/-- Antes do início, não há CIDE-Digital, qualquer que seja a receita. -/
theorem pl6155_antes_zero (d : Vigencia.Data) (grande : Bool) (reducao : Rat) (r : ReceitaDigital)
    (h : Vigencia.antesDe inicioCapitulosIeIIIPl6155 d = true) :
    cideDigitalNoDia d grande reducao r = 0 :=
  Vigencia.desde_antesDe _ _ _ _ h

end Cide
