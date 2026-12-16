/-!
# Imposto de renda de quem mora fora do Brasil: salário, prêmio e serviço

Texto lido em 16/12/2026 (Planalto, www.planalto.gov.br/ccivil_03/leis/l9779.htm, texto compilado):

- Lei 9.779/1999, art. 7º, na redação da Lei 13.315/2016: "Os rendimentos do trabalho, com ou sem
  vínculo empregatício, de aposentadoria, de pensão e os da prestação de serviços, pagos,
  creditados, entregues, empregados ou remetidos a residentes ou domiciliados no exterior,
  sujeitam-se à incidência do imposto de renda na fonte à alíquota de 25% (vinte e cinco por
  cento)."
- Lei 9.779/1999, art. 8º: quem mora em país que não tributa a renda (ou tributa abaixo de 20%)
  também paga 25% na fonte, sobre "qualquer operação".

Quem paga retém o imposto sobre o valor inteiro: não há tabela progressiva, faixa isenta nem
dedução, como há para quem mora no Brasil (`ImpostoRenda`).
-/

namespace RendaNaoResidentes

/-- Lei 9.779, art. 7º: 25%. -/
def aliquota : Rat := 25 / 100

/-- Lei 9.779, art. 7º: o imposto retido na fonte sobre um rendimento `r` do trabalho (salário,
prêmio) ou de serviço pago a quem mora no exterior. -/
def irFonte (r : Rat) : Rat := aliquota * r

/-- O que chega a quem recebe. -/
def liquido (r : Rat) : Rat := r - irFonte r

/-- De cada R$ 100 pagos a quem mora fora, R$ 25 ficam retidos. -/
theorem de_cada_100 : irFonte 100 = 25 ∧ liquido 100 = 75 := by native_decide

/-- Não há faixa isenta: até R$ 1.000 pagam 25% (R$ 250); um prêmio de R$ 50.000 deixa R$ 12.500
retidos e R$ 37.500 para quem recebe. -/
theorem exemplos :
    irFonte 1000 = 250 ∧ irFonte 50000 = 12500 ∧ liquido 50000 = 37500 := by native_decide

/-- O imposto é sempre um quarto do valor pago. -/
theorem um_quarto (r : Rat) : irFonte r = r / 4 := by
  simp only [irFonte, aliquota]; grind

end RendaNaoResidentes
