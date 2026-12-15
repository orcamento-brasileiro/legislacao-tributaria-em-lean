/-!
# O Simples Nacional (LC 123/2006, na redação da LC 155/2016, em vigor desde 2018)

Texto lido no Planalto em 15/12/2026:

- art. 18, § 1º-A: alíquota efetiva = (RBT12 × Aliq − PD) / RBT12, com RBT12 a receita dos
  doze meses anteriores, Aliq a alíquota nominal e PD a parcela a deduzir da faixa;
- Anexos I (comércio), II (indústria), III, IV e V (serviços): seis faixas até R$ 4,8 milhões;
- art. 18, § 1º-B, I: a parte do ISS na alíquota efetiva vai no máximo a 5%;
- art. 18, § 5º-J: serviço do Anexo V "será tributado" no Anexo III se a folha (com pró-labore e encargos, § 24) for 28% ou mais
  da receita (o "fator r");
- arts. 19 e 20: acima de R$ 3,6 milhões o ICMS e o ISS saem do Simples e são pagos à parte.

Como o imposto do ano é receita × alíquota efetiva, ele é simplesmente `RBT12 × Aliq − PD`:
uma reta em cada faixa.
-/

namespace Simples

structure Faixa where
  ate : Rat     -- limite de cima da faixa (receita de 12 meses)
  aliq : Rat    -- alíquota nominal
  pd : Rat      -- parcela a deduzir

def limites : List Rat := [180000, 360000, 720000, 1800000, 3600000, 4800000]

def anexo (aliqs pds : List Rat) : List Faixa :=
  (limites.zip (aliqs.zip pds)).map fun (l, a, p) => ⟨l, a, p⟩

def anexoI   := anexo [4/100, 73/1000, 95/1000, 107/1000, 143/1000, 19/100]
                      [0, 5940, 13860, 22500, 87300, 378000]
def anexoII  := anexo [45/1000, 78/1000, 10/100, 112/1000, 147/1000, 30/100]
                      [0, 5940, 13860, 22500, 85500, 720000]
def anexoIII := anexo [6/100, 112/1000, 135/1000, 16/100, 21/100, 33/100]
                      [0, 9360, 17640, 35640, 125640, 648000]
def anexoIV  := anexo [45/1000, 9/100, 102/1000, 14/100, 22/100, 33/100]
                      [0, 8100, 12420, 39780, 183780, 828000]
def anexoV   := anexo [155/1000, 18/100, 195/1000, 205/1000, 23/100, 305/1000]
                      [0, 4500, 9900, 17100, 62100, 540000]

/-- A faixa em que cai a receita (a primeira cujo limite a comporta). -/
def faixa (fs : List Faixa) (r : Rat) : Option Faixa := fs.find? fun f => r ≤ f.ate

/-- O imposto do ano no Simples: RBT12 × Aliq − PD. -/
def imposto (fs : List Faixa) (r : Rat) : Rat :=
  match faixa fs r with
  | some f => r * f.aliq - f.pd
  | none => 0

def efetiva (fs : List Faixa) (r : Rat) : Rat := imposto fs r / r

/-- Na fronteira entre a faixa `i` e a `i+1`, o imposto calculado pelas duas. -/
def saltos (fs : List Faixa) : List Rat :=
  (fs.zip fs.tail).map fun (f, g) => (f.ate * g.aliq - g.pd) - (f.ate * f.aliq - f.pd)

/-- **Sem degrau até R$ 3,6 milhões, nos cinco anexos.** Nas quatro primeiras fronteiras
(180 mil, 360 mil, 720 mil, 1,8 milhão), as duas faixas dão exatamente o mesmo imposto: a parcela
a deduzir foi calculada para isso. Quem passa de faixa não paga mais sobre o que já ganhava. -/
theorem sem_degrau_ate_3_6_milhoes :
    [anexoI, anexoII, anexoIII, anexoIV, anexoV].all (fun fs => (saltos fs).take 4 == [0, 0, 0, 0])
      = true := by
  native_decide

/-- **Em R$ 3,6 milhões o imposto do Simples cai**, nos cinco anexos, porque a 6ª faixa não tem
mais ICMS nem ISS: eles passam a ser pagos fora do Simples (arts. 19 e 20). A queda, em reais:
comércio 121.500, indústria 83.700, Anexo III 90.360, Anexo IV 248.220, Anexo V 207.900. Se há
degrau para a empresa depende do ICMS ou do ISS que ela passa a pagar fora. -/
theorem queda_em_3_6_milhoes :
    [anexoI, anexoII, anexoIII, anexoIV, anexoV].map (fun fs => (saltos fs).getD 4 0)
      = [-121500, -83700, -90360, -248220, -207900] := by
  native_decide

/-- A parte federal (tudo menos ICMS/ISS) logo abaixo e logo acima de R$ 3,6 milhões, pela
repartição dos anexos (ICMS de 33,5% no I e 32% no II; ISS limitado a 5% da receita, R$ 180 mil,
no III e no IV; ISS de 23,5% no V). Ela sobe no comércio, na indústria e no Anexo III, e cai nos
Anexos IV e V: não há um padrão. -/
def federalAntes : List Rat :=
  [427500 * (1 - 335/1000), 443700 * (1 - 32/100), 630360 - 180000, 608220 - 180000,
    765900 * (1 - 235/1000)]

theorem parte_federal_em_3_6_milhoes :
    (([anexoI, anexoII, anexoIII, anexoIV, anexoV].map fun fs => imposto fs 3600001 - 3600001 * (fs.getD 5 ⟨0,0,0⟩).aliq + 3600000 * (fs.getD 5 ⟨0,0,0⟩).aliq).zip federalAntes).map
        (fun (depois, antes) => depois - antes)
      = [43425/2, 58284, 89640, -68220, -55827/2] := by
  native_decide

/-- **O custo de cada real a mais é a alíquota nominal.** Dentro de uma faixa, cada R$ 100 a mais
de receita custam a alíquota nominal da faixa (no Anexo III, 5ª faixa, R$ 21; na 6ª, R$ 33), e
não a efetiva, que é menor. -/
theorem marginal_e_a_nominal (r h : Rat) (h0 : 0 ≤ h) (h1 : 1800000 < r) (h2 : r + h ≤ 3600000) :
    imposto anexoIII (r + h) - imposto anexoIII r = 21/100 * h := by
  have a : ¬ (r + h ≤ 180000) := by grind
  have b : ¬ (r + h ≤ 360000) := by grind
  have c : ¬ (r + h ≤ 720000) := by grind
  have d : ¬ (r + h ≤ 1800000) := by grind
  have a' : ¬ (r ≤ 180000) := by grind
  have b' : ¬ (r ≤ 360000) := by grind
  have c' : ¬ (r ≤ 720000) := by grind
  have d' : ¬ (r ≤ 1800000) := by grind
  have e' : r ≤ 3600000 := by grind
  simp [imposto, faixa, anexoIII, anexo, limites, List.find?, a, b, c, d, a', b', c', d', e', h2]
  grind

/-! ## O fator r: a folha de salários muda o anexo -/

/-- O imposto de uma empresa de serviço do § 5º-I: Anexo III se a folha for pelo menos 28% da
receita, Anexo V se não. -/
def impostoServico (receita folha : Rat) : Rat :=
  if folha ≥ 28/100 * receita then imposto anexoIII receita else imposto anexoV receita

/-- **Degrau do fator r.** Com receita de R$ 1 milhão, pagar R$ 1.000 a mais de salário (folha de
R$ 279 mil para R$ 280 mil) reduz o imposto em R$ 63.540. -/
theorem degrau_fator_r :
    impostoServico 1000000 279000 - impostoServico 1000000 280000 = 63540 := by
  native_decide

/-- O ganho de chegar a 28% de folha, nas fronteiras das faixas (R$ 180 mil, 360 mil, 720 mil,
1,8 milhão, 3,6 milhões e 4,8 milhões). Até R$ 3,6 milhões o Anexo V é sempre mais caro (entre as
fronteiras as duas contas são retas). Em R$ 4,8 milhões a diferença é negativa. -/
theorem ganho_fator_r :
    ([180000, 360000, 720000, 1800000, 3600000, 4800000] : List Rat).map
      (fun r => imposto anexoV r - imposto anexoIII r)
      = [17100, 29340, 50940, 99540, 135540, -12000] := by
  native_decide

/-- **Na 6ª faixa o fator r se inverte.** Acima de R$ 4,32 milhões, o Anexo V fica mais barato que
o III: 30,5% − R$ 540 mil contra 33% − R$ 648 mil. Mas a lei manda para o III quem tem folha de
28% ou mais (§ 5º-J diz "serão tributadas"), então a empresa que emprega mais paga mais. -/
theorem fator_r_invertido (r : Rat) (h1 : 3600000 < r) (h2 : r ≤ 4800000) :
    imposto anexoV r - imposto anexoIII r = 108000 - 25/1000 * r := by
  have a : ¬ (r ≤ 180000) := by grind
  have b : ¬ (r ≤ 360000) := by grind
  have c : ¬ (r ≤ 720000) := by grind
  have d : ¬ (r ≤ 1800000) := by grind
  have e : ¬ (r ≤ 3600000) := by grind
  simp [imposto, faixa, anexoIII, anexoV, anexo, limites, List.find?, a, b, c, d, e, h2]
  grind

theorem inversao_em_4_32_milhoes :
    imposto anexoV 4320000 = imposto anexoIII 4320000 ∧
      imposto anexoV 4800000 - imposto anexoIII 4800000 = -12000 := by
  native_decide

end Simples
