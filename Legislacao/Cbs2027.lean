import Legislacao.Reforma

/-!
# A CBS de 2027 e a água mineral

Textos lidos em 15/12/2026:

- **Resolução do Senado 61/2026** (PRS 76/2026, promulgada em 10/12/2026): CBS de referência de
  10,5% em 2027 (art. 1º) e redutor de 39,7% nas compras do governo (art. 2º).
- **Água mineral.** Lei 12.715/2012, art. 76: PIS e Cofins zero na venda de águas minerais
  naturais (2201.10.00 Ex 01 e Ex 02), sem data para acabar. LC 224/2025, art. 4º, § 3º, III,
  e § 4º, I, e art. 14, I: desde 1º/4/2026, benefício de alíquota zero passa a pagar 10% da
  alíquota padrão (1,65% + 7,6% no regime não cumulativo; 0,65% + 3% no cumulativo), se estiver
  no demonstrativo de gastos tributários (§ 2º, I). A LC 239/2026 subiu para 20%, mas para PIS e
  Cofins só a partir de 1º/3/2027 (art. 15, I), quando eles já terão acabado. Em 2027 a água
  mineral paga a CBS cheia: a LC 214/2025 não cita 22.01 em nenhum anexo de redução (busca no
  texto compilado do Planalto), e o IS só pega bebida açucarada (2202.10.00).
- **PLP 348/2026** (Câmara, 14/12/2026) quer pôr a água mineral natural no Anexo I da LC 214 (imposto
  zero). É só um projeto: não muda nada aqui enquanto não virar lei.
-/

namespace Cbs2027

/-! ## A CBS de 2027 (Resolução do Senado 61/2026) -/

/-- Art. 1º: referência de 10,5%. Em 2027 a CBS cobrada é 0,1 ponto menor e o IBS é de 0,1%
(ADCT, art. 127, e LC 214; ver `Reforma.teste_2026`). -/
def referencia2027 : Rat := 105/1000
def cbs2027 : Rat := referencia2027 - 1/1000
def ibs2027 : Rat := 1/1000
/-- Art. 2º: redutor de 39,7% nas compras do governo. -/
def redutorGoverno : Rat := 397/1000

/-- **Um produto sem benefício paga 10,4% de CBS e 0,1% de IBS: 10,5%.** Numa compra do governo,
a CBS cai para 6,27%. -/
theorem cbs_de_2027 :
    cbs2027 = 104/1000 ∧ cbs2027 + ibs2027 = 105/1000 ∧
      cbs2027 * (1 - redutorGoverno) = 62712/1000000 := by
  native_decide

/-! ## A água mineral -/

/-- PIS + Cofins padrão (LC 224, art. 4º, § 3º, III): 9,25% no não cumulativo, 3,65% no
cumulativo. -/
def padraoNaoCumulativo : Rat := 165/10000 + 76/1000
def padraoCumulativo : Rat := 65/10000 + 3/100

/-- O que a água mineral paga de imposto federal sobre o consumo, por ano: em 2025, zero (Lei
12.715, art. 76); de abril de 2026 em diante, 10% do padrão, se o benefício estiver no
demonstrativo de gastos tributários (LC 224); em 2027, a CBS cheia e o IBS de teste. -/
def aguaFederal (ano : Nat) (naoCumulativo : Bool) : Rat :=
  if ano ≤ 2025 then 0
  else if ano = 2026 then 10/100 * (if naoCumulativo then padraoNaoCumulativo else padraoCumulativo)
  else cbs2027 + ibs2027

/-- **Num galão de R$ 10 antes dos impostos**, o imposto federal sobre o consumo vai de no máximo
R$ 0,09 em 2026 para R$ 1,05 em 2027. O ICMS do estado continua o mesmo até 2028. -/
theorem galao_de_dez :
    10 * aguaFederal 2025 true = 0 ∧ 10 * aguaFederal 2026 true = 925/10000 ∧
      10 * aguaFederal 2026 false = 365/10000 ∧ 10 * aguaFederal 2027 true = 105/100 := by
  native_decide

/-- A LC 239 levaria a parte de 2026 a 20% do padrão (1,85%), mas para PIS e Cofins só a partir
de 1º/3/2027 (art. 15, I): eles acabam em 1º/1/2027, então a água não passa por esse degrau. -/
theorem degrau_que_nao_chega : 20/100 * padraoNaoCumulativo = 185/10000 := by native_decide

/-- **A família do CadÚnico com renda até meio salário mínimo por pessoa** recebe de volta 20% da
CBS e do IBS da água mineral comprada com CPF na nota (LC 214, art. 118; `Reforma.devolvido`):
dos R$ 1,05 do galão de R$ 10, fica com R$ 0,84. A volta de 100% da CBS vale para a água
encanada, não para a mineral. -/
theorem galao_no_cadunico :
    10 * (cbs2027 + ibs2027) - Reforma.devolvido .outra (10 * cbs2027) (10 * ibs2027) = 84/100 := by
  native_decide

end Cbs2027
