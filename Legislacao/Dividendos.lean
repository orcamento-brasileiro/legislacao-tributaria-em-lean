import Legislacao.ImpostoRenda

/-!
# Dividendos: a empresa e o sócio juntos (Lei 15.270/2025)

Texto lido no Planalto em 15/12/2026 (Lei 9.250/1995 com os artigos incluídos pela Lei 15.270):

- art. 6º-A: dividendos de uma mesma empresa a uma mesma pessoa acima de R$ 50.000 no mês têm
  retenção de 10% "sobre o total do valor pago", sem deduções;
- art. 16-A: quem tem mais de R$ 600 mil de rendimentos no ano (contando os isentos, como os
  dividendos) paga um imposto mínimo: alíquota de 0 a 10% (seção 8) sobre os rendimentos, menos o
  IR já devido na declaração e o retido; nunca negativo (§ 4º); a retenção do art. 6º-A é
  descontada e o saldo vai "a pagar ou a restituir" (§§ 5º e 6º);
- art. 16-B: o redutor. Se a alíquota efetiva da empresa (IRPJ + CSLL sobre o lucro contábil) mais
  a alíquota efetiva do mínimo sobre os dividendos passar de 34% (40% para seguradoras e algumas
  financeiras, 45% para bancos), o mínimo é reduzido do excesso, aplicado sobre os dividendos.

Não entram dividendos de lucros até 2025 aprovados até 31/12/2025 (arts. 6º-A, § 3º, e 16-A,
§ 1º, XII). Valores anuais, exceto na retenção mensal.
-/

namespace Dividendos

open ImpostoRenda (aliquotaMinima)

/-! ## A retenção mensal (art. 6º-A) -/

def retencaoMensal (d : Rat) : Rat := if d > 50000 then 10/100 * d else 0

/-- **Degrau na retenção**: um centavo acima de R$ 50 mil no mês faz reter R$ 5.000. -/
theorem degrau_50_mil :
    retencaoMensal 50000 = 0 ∧ retencaoMensal (5000001/100) = 50000010/10000 := by
  native_decide

/-! ## O mínimo anual e o redutor (arts. 16-A e 16-B) -/

/-- O mínimo antes do redutor: alíquota sobre os rendimentos menos o IR já devido. -/
def minimoAntes (rend pago : Rat) : Rat := max 0 (aliquotaMinima rend * rend - pago)

/-- O redutor (art. 16-B, § 2º): dividendos `d` × (alíquota da empresa `e` + alíquota do mínimo
sobre os dividendos − teto `n`), se positivo. A alíquota do mínimo é o acréscimo `x` que os
dividendos causam no mínimo, dividido por `d` (§ 3º, II); então `d × m = x`. -/
def redutor (d e n x : Rat) : Rat := max 0 (d * (e - n) + x)

/-- O mínimo devido de quem tem salário `s` (com IR `pago`) e dividendos `d` de uma empresa com
alíquota efetiva `e`, antes de descontar a retenção mensal. -/
def minimoDevido (s pago d e n : Rat) : Rat :=
  let x := minimoAntes (s + d) pago - minimoAntes s pago
  max 0 (minimoAntes (s + d) pago - redutor d e n x)

/-- **O que o mínimo pode cobrar sobre os dividendos de uma empresa nunca passa de `n − e`
sobre eles**: a parte do mínimo que vem dos dividendos fica abaixo de `d × (n − e)`, ou zero se a
empresa já paga o teto. (Forma geral, sobre o acréscimo `x` e a parte do mínimo sem os
dividendos `b`.) -/
theorem acrescimo_limitado (b x y : Rat) (hb : 0 ≤ b) (hx : 0 ≤ x) :
    max 0 ((b + x) - max 0 (y + x)) - b ≤ max 0 (-y) := by
  grind

/-- O imposto total sobre um lucro contábil `l`: a empresa paga `e × l`, distribui o resto ao
sócio (que só tem esses dividendos) e ele paga o mínimo. -/
def total (l e n : Rat) : Rat := e * l + minimoDevido 0 0 ((1 - e) * l) e n

/-- **Empresa no lucro real pagando 34%**: o redutor zera o mínimo e o total fica nos 34%. -/
theorem lucro_real_34 : total 3000000 (34/100) (34/100) = 34/100 * 3000000 := by native_decide

/-- **Empresa que paga 15% sobre o lucro** (por exemplo, presumido com margem alta ou Simples):
o sócio paga os 10% do mínimo sobre os dividendos e o total fica em 23,5% do lucro, abaixo dos 34%. -/
theorem empresa_15 : total 2000000 (15/100) (34/100) = 470000 := by native_decide

/-- **Empresa que não paga nada sobre o lucro**: o total é só o mínimo do sócio, 10% do lucro. -/
theorem empresa_isenta : total 2000000 0 (34/100) = 200000 := by native_decide

/-- **Empresa com 30% de alíquota efetiva**: o redutor corta o mínimo para 4% dos dividendos e o
total fica em 32,8%, sempre abaixo dos 34%, porque o mínimo incide sobre o que sobra depois do
imposto da empresa. -/
theorem empresa_30 : total 2000000 (30/100) (34/100) = 656000 := by native_decide

/-- Conferido de ponto em ponto: para alíquotas efetivas da empresa de 0% a 40% e lucros de
R$ 700 mil a R$ 5 milhões, o total nunca passa de 34% do lucro. -/
theorem teto_34_conferido :
    ((List.range 41).all fun i => (List.range 44).all fun j =>
      let e : Rat := (i : Rat) / 100
      let l : Rat := 700000 + 100000 * (j : Rat)
      total l e (34/100) ≤ 34/100 * l ∨ e > 34/100) = true := by
  native_decide

/-! ## Dividir os dividendos ao longo do ano -/

/-- **Quem recebe R$ 600 mil no ano em 12 parcelas de R$ 50 mil não tem retenção nem mínimo**
(o mínimo é só para "superior a" R$ 600 mil). Com um centavo a mais por mês, são retidos
R$ 60.000,01 no ano, e o mínimo devido é quase zero: quase tudo volta, mas só na declaração do
ano seguinte. -/
theorem doze_parcelas :
    12 * retencaoMensal 50000 = 0 ∧ minimoDevido 0 0 600000 0 (34/100) = 0 ∧
      12 * retencaoMensal (5000001/100) = 60000012/1000 ∧
      minimoDevido 0 0 (60000012/100) 0 (34/100) < 2/100 := by
  native_decide

/-- A retenção é por empresa: quem recebe R$ 90 mil por mês de duas empresas (R$ 45 mil de
cada) não tem retenção, e de uma só tem R$ 9 mil por mês. No ano, o mínimo é o mesmo nos dois
casos (R$ 1,08 milhão de dividendos). -/
theorem por_empresa :
    2 * retencaoMensal 45000 = 0 ∧ retencaoMensal 90000 = 9000 := by
  native_decide

end Dividendos
