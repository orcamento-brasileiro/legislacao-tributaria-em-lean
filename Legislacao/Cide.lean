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

end Cide
