/-!
# IOF: empréstimo, câmbio e seguro

Textos lidos em 15/12/2026, no Planalto:

- Lei 5.143/1966 (cria o IOF sobre crédito e seguro; alíquotas originais de 0,3%, 1% e 2%).
- Lei 8.894/1994: art. 1º (crédito: "alíquota máxima de 1,5% ao dia"; § 2º, o Executivo pode
  mudar dentro do teto); art. 2º, I (a base é o principal); art. 5º (câmbio: até 25%, e o
  Executivo "poderá reduzir e restabelecer").
- Lei 9.718/1998, art. 15: o IOF de seguros "será de vinte e cinco por cento" (o teto).
- Decreto 6.306/2007 (Regulamento do IOF), texto compilado, com os Decretos 12.466, 12.467 e
  12.499 de 2025 (a redação que vale é a do 12.499): art. 7º (crédito), art. 15-B e art. 16
  (câmbio), arts. 21 e 22 (seguros). Nenhum decreto de 2026 mudou o regulamento até 15/12/2026.
- Constituição, art. 150, § 1º, e art. 153, § 1º.

**O governo muda a alíquota do IOF por decreto.** O art. 153, § 1º, da Constituição deixa o
Executivo alterar as alíquotas do IOF (inciso V) "atendidas as condições e os limites
estabelecidos em lei"; o art. 150, § 1º, tira o IOF das duas esperas (ano seguinte e 90 dias).
Em 2025, três decretos em três semanas mudaram as alíquotas; o Congresso suspendeu os três
(Decreto Legislativo 176/2025), e o STF devolveu o 12.499 (ADC 96), menos a parte do "risco
sacado" (veja as notas).

Taxas em fração: 0,0082% ao dia é `82/1000000`; 0,38% é `38/10000`.
-/

namespace Iof

/-! ## 1. Crédito -/

/-- Decreto 6.306, art. 7º, I, "b", 2: pessoa física, 0,0082% ao dia. -/
def diariaPF : Rat := 82/1000000
/-- Art. 7º, I, "b", 1 (redação do Decreto 12.499/2025): pessoa jurídica, também 0,0082% ao dia. -/
def diariaPJ : Rat := 82/1000000
/-- Art. 7º, VI: empresa do Simples (e MEI) em operação de até R$ 30.000: 0,00274% ao dia. -/
def diariaSimplesAte30mil : Rat := 274/10000000
/-- Art. 7º, § 15: a alíquota adicional de 0,38%, cobrada uma vez, "independentemente do prazo",
de pessoa física ou jurídica. -/
def adicional : Rat := 38/10000
/-- Lei 8.894, art. 1º: o máximo que a lei deixa cobrar, 1,5% ao dia. -/
def maximoDaLei : Rat := 15/1000

/-- Art. 7º, § 1º: a parte diária conta no máximo 365 dias. -/
def diasCobrados (d : Nat) : Nat := min d 365

/-- Um empréstimo é uma lista de parcelas de principal, cada uma com o número de dias até o
pagamento (art. 7º, I, "b": "quando previsto mais de um pagamento, o valor do principal de cada uma
das parcelas"). -/
abbrev Emprestimo := List (Rat × Nat)

def principal (e : Emprestimo) : Rat := (e.map Prod.fst).sum

/-- A parte diária: taxa × principal de cada parcela × dias cobrados. -/
def parteDiaria (diaria : Rat) : Emprestimo → Rat
  | [] => 0
  | (p, d) :: resto => diaria * p * (diasCobrados d : Rat) + parteDiaria diaria resto

/-- O IOF do empréstimo: a parte diária mais 0,38% do principal. -/
def iof (diaria : Rat) (e : Emprestimo) : Rat := parteDiaria diaria e + adicional * principal e

/-- O teto do art. 7º, § 1º: a taxa diária vezes 365, mais o adicional. -/
def teto (diaria : Rat) : Rat := diaria * 365 + adicional

/-- O teto de cada caso: 3,373% para pessoa física e para empresa; 1,3801% para empresa do
Simples em operação de até R$ 30 mil. -/
theorem tetos :
    teto diariaPF = 3373/100000 ∧ teto diariaPJ = 3373/100000 ∧
      teto diariaSimplesAte30mil = 13801/1000000 := by
  native_decide

theorem parteDiaria_le (diaria : Rat) (hd : 0 ≤ diaria) (e : Emprestimo)
    (hp : ∀ x ∈ e, 0 ≤ x.1) : parteDiaria diaria e ≤ diaria * 365 * principal e := by
  induction e with
  | nil => simp [parteDiaria, principal]
  | cons x resto ih =>
    obtain ⟨p, d⟩ := x
    have hp0 : 0 ≤ p := hp (p, d) (by simp)
    have ih' := ih (fun y hy => hp y (by simp [hy]))
    have hdias : ((diasCobrados d : Nat) : Rat) ≤ 365 := by
      have : diasCobrados d ≤ 365 := by simp only [diasCobrados]; omega
      exact_mod_cast this
    have hdp : 0 ≤ diaria * p := Rat.mul_nonneg hd hp0
    have h1 : diaria * p * ((diasCobrados d : Nat) : Rat) ≤ diaria * p * 365 :=
      Rat.mul_le_mul_of_nonneg_left hdias hdp
    simp only [parteDiaria, principal, List.map_cons, List.sum_cons] at ih' ⊢
    grind

/-- **O IOF de um empréstimo nunca passa do teto**, qualquer que seja o número de parcelas ou o
prazo: no máximo (taxa diária × 365 + 0,38%) do principal. -/
theorem nunca_passa_do_teto (diaria : Rat) (hd : 0 ≤ diaria) (e : Emprestimo)
    (hp : ∀ x ∈ e, 0 ≤ x.1) : iof diaria e ≤ teto diaria * principal e := by
  have := parteDiaria_le diaria hd e hp
  simp only [iof, teto]; grind

/-- Depois de um ano o IOF para de crescer: um empréstimo de uma parcela só, com 365 dias ou
mais, paga exatamente o teto. -/
theorem depois_de_um_ano_para (diaria p : Rat) (d : Nat) (h : 365 ≤ d) :
    iof diaria [(p, d)] = teto diaria * p := by
  have : diasCobrados d = 365 := by simp [diasCobrados]; omega
  simp only [iof, parteDiaria, principal, teto, this, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil]
  push_cast; grind

/-- **Quanto custa um empréstimo pessoal de R$ 10.000 pago de uma vez**: 30 dias, R$ 62,60;
90 dias, R$ 111,80; 180 dias, R$ 185,60; um ano, R$ 337,30; dois anos, os mesmos R$ 337,30. -/
theorem emprestimo_10mil :
    iof diariaPF [(10000, 30)] = 313/5 ∧ iof diariaPF [(10000, 90)] = 559/5 ∧
      iof diariaPF [(10000, 180)] = 928/5 ∧ iof diariaPF [(10000, 365)] = 3373/10 ∧
      iof diariaPF [(10000, 730)] = 3373/10 := by
  native_decide

/-- Em prazo curto, o que pesa é o adicional fixo: num empréstimo de 30 dias, os R$ 38 do
adicional são mais de 60% dos R$ 62,60. -/
theorem adicional_pesa_no_curto :
    (60/100 : Rat) * iof diariaPF [(10000, 30)] < adicional * 10000 := by
  native_decide

/-- Parcelas iguais de principal (tabela SAC), uma a cada 30 dias. -/
def sac (total : Rat) (n : Nat) : Emprestimo :=
  (List.range n).map fun k => (total / n, 30 * (k + 1))

/-- **Parcelado custa menos IOF do que pago no fim**, porque cada parcela de principal paga só os
dias até ser devolvida. R$ 10.000 em 12 parcelas: R$ 197,90 (contra R$ 337,30 pago de uma vez em
um ano). Em 24 parcelas: R$ 267,60; as parcelas depois do 12º mês contam só 365 dias. -/
theorem parcelado :
    iof diariaPF (sac 10000 12) = 1979/10 ∧ iof diariaPF (sac 10000 24) = 2676/10 := by
  native_decide

/-- Empresa do Simples: a taxa reduzida só vale até R$ 30.000 (art. 7º, VI). -/
def diariaSimples (valor : Rat) : Rat :=
  if valor ≤ 30000 then diariaSimplesAte30mil else diariaPJ

/-- **Degrau dos R$ 30 mil no Simples.** Um empréstimo de um ano de R$ 30.000 paga R$ 414,03 de
IOF; um de R$ 30.000,01 paga R$ 1.011,90 (a taxa maior vale sobre tudo). Um centavo a mais
custa R$ 597,87. -/
theorem degrau_simples_30mil :
    iof (diariaSimples 30000) [(30000, 365)] = 41403/100 ∧
      iof (diariaSimples (3000001/100)) [(3000001/100, 365)] = 10119003373/10000000 := by
  native_decide

/-- A taxa diária de hoje é menos de 1/182 do máximo que a lei deixa (1,5% ao dia). -/
theorem longe_do_maximo : 182 * diariaPF < maximoDaLei ∧ maximoDaLei < 183 * diariaPF := by
  native_decide

/-! ## 2. Câmbio -/

/-- Algumas operações de câmbio do art. 15-B e do art. 16 do Decreto 6.306. -/
inductive Cambio where
  /-- 15-B, VII: compra no exterior com cartão de crédito ou débito daqui. -/
  | cartaoNoExterior
  /-- 15-B, IX: saque no exterior com cartão daqui. -/
  | saqueNoExterior
  /-- 15-B, X: carregar cartão pré-pago internacional ou comprar cheque de viagem. -/
  | cartaoPrePago
  /-- 15-B, XX: comprar moeda estrangeira em dinheiro. -/
  | dinheiroEmEspecie
  /-- 15-B, XXI: mandar dinheiro para conta própria (ou de parente) no exterior. -/
  | contaNoExterior
  /-- 15-B, XXI-A: mandar dinheiro para investir no exterior. -/
  | investimentoNoExterior
  /-- 15-B, XXIV: outras saídas de dinheiro. -/
  | outraSaida
  /-- 15-B, XXV: outras entradas de dinheiro. -/
  | outraEntrada
  /-- 15-B, I: receita de exportação. -/
  | exportacao
  /-- Art. 16, I: pagamento de bens importados (isento). -/
  | pagamentoDeImportacao

def aliquotaCambio : Cambio → Rat
  | .cartaoNoExterior => 35/1000
  | .saqueNoExterior => 35/1000
  | .cartaoPrePago => 35/1000
  | .dinheiroEmEspecie => 35/1000
  | .contaNoExterior => 35/1000
  | .investimentoNoExterior => 110/10000
  | .outraSaida => 35/1000
  | .outraEntrada => 38/10000
  | .exportacao => 0
  | .pagamentoDeImportacao => 0

/-- O IOF sobre o valor em reais da operação. -/
def iofCambio (op : Cambio) (reais : Rat) : Rat := aliquotaCambio op * reais

/-- Lei 8.894, art. 5º: o máximo é 25%. -/
def maximoCambio : Rat := 25/100

theorem cambio_dentro_do_maximo (op : Cambio) : aliquotaCambio op ≤ maximoCambio := by
  cases op <;> simp only [aliquotaCambio, maximoCambio] <;> native_decide

/-- **Numa viagem, tanto faz o meio:** cartão de crédito, saque, cartão pré-pago e dinheiro
vivo pagam os mesmos 3,5%. Gastar R$ 1.000 no exterior custa R$ 35 de IOF. -/
theorem viagem_tanto_faz (r : Rat) :
    iofCambio .cartaoNoExterior r = iofCambio .dinheiroEmEspecie r ∧
      iofCambio .cartaoPrePago r = iofCambio .dinheiroEmEspecie r ∧
      iofCambio .saqueNoExterior r = iofCambio .dinheiroEmEspecie r := by
  simp [iofCambio, aliquotaCambio]

theorem viagem_1000 : iofCambio .cartaoNoExterior 1000 = 35 := by native_decide

/-- Mandar R$ 10.000 para uma conta própria lá fora custa R$ 350; para investir lá fora, R$ 110.
A empresa que paga uma importação não paga IOF de câmbio. -/
theorem mandar_para_fora :
    iofCambio .contaNoExterior 10000 = 350 ∧ iofCambio .investimentoNoExterior 10000 = 110 ∧
      iofCambio .pagamentoDeImportacao 10000 = 0 := by
  native_decide

/-! ## 3. Seguros -/

/-- Grupos do art. 22, § 1º, do Decreto 6.306. -/
inductive Seguro where
  /-- II: vida, acidentes pessoais e do trabalho. -/
  | vida
  /-- III: plano de saúde ("seguros privados de assistência à saúde"). -/
  | saude
  /-- IV: os demais (carro, casa, celular...). -/
  | outros
  /-- I: alíquota zero (resseguro, seguro-garantia, habitacional do SFH, exportação, SPVAT...). -/
  | zero

def aliquotaSeguro : Seguro → Rat
  | .vida => 38/10000
  | .saude => 238/10000
  | .outros => 738/10000
  | .zero => 0

/-- Art. 21: a base é o valor do prêmio pago. -/
def iofSeguro (s : Seguro) (premio : Rat) : Rat := aliquotaSeguro s * premio

/-- Lei 9.718, art. 15: o máximo é 25%. -/
theorem seguro_dentro_do_maximo (s : Seguro) : aliquotaSeguro s ≤ 25/100 := by
  cases s <;> simp only [aliquotaSeguro] <;> native_decide

/-- Seguro de carro de R$ 3.000 por ano: R$ 221,40 de IOF. Plano de saúde de R$ 1.000 por mês:
R$ 23,80 por mês. Seguro de vida de R$ 100 por mês: R$ 0,38. -/
theorem exemplos_seguro :
    iofSeguro .outros 3000 = 2214/10 ∧ iofSeguro .saude 1000 = 238/10 ∧
      iofSeguro .vida 100 = 38/100 := by
  native_decide

/-- VGBL (seguro de vida com cobertura por sobrevivência) de pessoa física, de 2026 em diante:
zero até R$ 600 mil aportados no ano somando todas as seguradoras (art. 22, § 1º, I, "e") e 5%
sobre o que passar disso (inciso V). -/
def iofVgbl (aporteNoAno : Rat) : Rat := 5/100 * max 0 (aporteNoAno - 600000)

/-- **Não há degrau nos R$ 600 mil**: os 5% valem só sobre o excesso. Um real a mais custa no
máximo 5 centavos. -/
theorem vgbl_sem_degrau (a b : Rat) (h : a ≤ b) :
    iofVgbl a ≤ iofVgbl b ∧ iofVgbl b - iofVgbl a ≤ 5/100 * (b - a) := by
  simp only [iofVgbl]; constructor <;> grind

/-- Quem aporta R$ 1 milhão num ano paga R$ 20 mil (2% do total). -/
theorem vgbl_1milhao : iofVgbl 1000000 = 20000 := by native_decide

end Iof
