import Legislacao.Patrimonio

/-!
# Imposto de renda sobre aplicações, ações e venda de bens

Textos lidos no Planalto em 15/12/2026:

- Lei 11.033/2004, art. 1º (tabela regressiva das aplicações: 22,5% até 180 dias, 20% até 360,
  17,5% até 720, 15% acima), art. 2º (ações em bolsa: 15%; day trade 20%) e art. 3º, I (vendas
  de ações até R$ 20 mil no mês: isentas). O Planalto marca "Vide MP 1.303/2025 … vigência
  encerrada": a MP que unificava as alíquotas perdeu a validade sem virar lei, e o texto que vale é
  o da tabela regressiva.
- Lei 8.981/1995, art. 21, na redação da Lei 13.259/2016 (ganho de capital na venda de bens: 15%
  até R$ 5 milhões, 17,5% até 10, 20% até 30, 22,5% acima, por faixas; § 3º, venda em partes
  somada até o fim do ano seguinte).
- Lei 9.250/1995, art. 22 (bens de pequeno valor: até R$ 35 mil no mês, isento) e art. 23 (único
  imóvel até R$ 440 mil, sem outra venda em cinco anos, isento).
-/

namespace Investimentos

/-- Alíquota das aplicações pelo prazo, em dias (Lei 11.033, art. 1º). -/
def regressiva (dias : Nat) : Rat :=
  if dias ≤ 180 then 225/1000 else if dias ≤ 360 then 20/100
  else if dias ≤ 720 then 175/1000 else 15/100

/-- Esperar nunca aumenta a alíquota. -/
theorem esperar_nao_piora : ∀ d ∈ List.range 800, regressiva (d + 1) ≤ regressiva d := by
  native_decide

/-- Um dia muda a alíquota sobre o rendimento inteiro: R$ 10 mil de rendimento pagam R$ 2.250
resgatados no dia 180 e R$ 2.000 no dia 181. -/
theorem degrau_um_dia : 10000 * regressiva 180 = 2250 ∧ 10000 * regressiva 181 = 2000 := by
  native_decide

/-- Ações em bolsa (art. 2º e art. 3º, I): 15% do ganho, 20% no day trade, e nada se as vendas do
mês somarem até R$ 20 mil. -/
def acoes (dayTrade : Bool) (vendasMes ganho : Rat) : Rat :=
  if dayTrade then 20/100 * ganho
  else if vendasMes ≤ 20000 then 0 else 15/100 * ganho

/-- O degrau dos R$ 20 mil: quem vende R$ 20 mil com R$ 5 mil de lucro não paga; quem vende
R$ 20.001 com o mesmo lucro paga R$ 750. Dividir as vendas entre meses evita o imposto. -/
theorem degrau_vinte_mil :
    acoes false 20000 5000 = 0 ∧ acoes false 20001 5000 = 750 ∧
    acoes false 20000 5000 + acoes false 20000 5000 = 0 := by
  native_decide

/-- Ganho de capital na venda de bens (Lei 8.981, art. 21): por faixas, como o ITCMD. -/
def ganhoCapital (g : Rat) : Rat :=
  Patrimonio.porFaixas 0 [(5000000, 15/100), (10000000, 175/1000), (30000000, 20/100)] (225/1000) g

theorem faixas_validas :
    Patrimonio.Valida (225/1000) 0 [(5000000, 15/100), (10000000, 175/1000), (30000000, 20/100)] := by
  simp only [Patrimonio.Valida]; native_decide

/-- Nunca passa de 22,5% do ganho (vale o teorema geral do ITCMD). -/
theorem teto_22_5 (g : Rat) : ganhoCapital g ≤ 225/1000 * max 0 (g - 0) :=
  Patrimonio.respeita_teto _ _ _ _ g faixas_validas (by native_decide) (by native_decide)

/-- § 3º: vender o mesmo bem em partes até o fim do ano seguinte soma os ganhos; o total pago é o
do ganho somado (vale o teorema geral das doações). -/
theorem vender_em_partes (ganhos : List Rat) :
    (Patrimonio.pagamentos ganhoCapital 0 ganhos).sum = ganhoCapital (0 + ganhos.sum) - ganhoCapital 0 :=
  Patrimonio.fatiar_nao_adianta ganhoCapital ganhos 0

/-- Exemplos: R$ 1 milhão de ganho paga 15%; R$ 40 milhões pagam R$ 7,875 milhões (19,7%). -/
theorem exemplos_ganho : ganhoCapital 1000000 = 150000 ∧ ganhoCapital 40000000 = 7875000 := by
  native_decide

/-- Isenções da Lei 9.250 (arts. 22 e 23): bem vendido por até R$ 35 mil no mês, ou o único imóvel
vendido por até R$ 440 mil (sem outra venda em cinco anos). Fora delas, a tabela. -/
def vendaDeBem (unicoImovel : Bool) (preco ganho : Rat) : Rat :=
  if preco ≤ 35000 then 0
  else if unicoImovel ∧ preco ≤ 440000 then 0
  else ganhoCapital ganho

/-- O degrau do imóvel: vender o único imóvel por R$ 440 mil com R$ 200 mil de ganho não paga;
por R$ 440.001, paga R$ 30 mil. -/
theorem degrau_imovel :
    vendaDeBem true 440000 200000 = 0 ∧ vendaDeBem true 440001 200000 = 30000 := by
  native_decide

/-! ## Os títulos isentos para a pessoa física

Textos lidos no Planalto em 16/12/2026:

- Lei 11.033/2004, art. 3º, II: isenta "na fonte e na declaração de ajuste anual das pessoas
  físicas, a remuneração produzida por letras hipotecárias, certificados de recebíveis imobiliários
  e letras de crédito imobiliário"; IV (incluído pela Lei 11.311/2006): a do CDA, do WA, do CDCA,
  da LCA e do CRA;
- Lei 13.097/2015, art. 90, I: isentos os rendimentos da LIG (Letra Imobiliária Garantida) quando o
  beneficiário for pessoa física residente no país.

Fora dessas isenções, um título de renda fixa (um CDB, por exemplo) paga pela tabela regressiva. -/

/-- Títulos de renda fixa comprados por pessoa física. -/
inductive Titulo
  | lci | cri | lca | cra | lig | letraHipotecaria | cda | wa | cdca | cdb
  deriving DecidableEq

/-- Isentos para a pessoa física (Lei 11.033, art. 3º, II e IV; Lei 13.097, art. 90, I). -/
def isentoPf : Titulo → Bool
  | .cdb => false
  | _ => true

/-- Imposto de renda da pessoa física sobre o rendimento `rend` de um título resgatado com `dias`
de aplicação. -/
def irTitulo (t : Titulo) (dias : Nat) (rend : Rat) : Rat :=
  if isentoPf t then 0 else regressiva dias * rend

/-- R$ 1.000 de rendimento em um ano (365 dias): o CDB paga R$ 175; LCI e LCA, nada. -/
theorem lci_isenta :
    irTitulo .cdb 365 1000 = 175 ∧ irTitulo .lci 365 1000 = 0 ∧ irTitulo .lca 365 1000 = 0 := by
  native_decide

end Investimentos
