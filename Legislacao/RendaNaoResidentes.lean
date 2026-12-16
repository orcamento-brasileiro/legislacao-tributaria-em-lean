import Legislacao.Importacao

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

/-! ## PL 5.742/2026: jogadoras, árbitros e delegações da Copa do Mundo Feminina da FIFA 2027

Mudança feita pelo PL 5.742/2026, art. 12. Texto lido em 16/12/2026: o autógrafo da Câmara,
enviado ao Senado em 15/12/2026
(https://www.camara.leg.br/proposicoesWeb/prop_mostrarintegra?codteor=3216428). O que muda: "Ficam
isentos do IRPF os rendimentos pagos, creditados, empregados, entregues ou remetidos a" (art. 12)
"indivíduos destacados não residentes no País" (I: funcionários e contratados da FIFA, das
confederações, das seleções, da emissora fonte e dos prestadores de serviços, e quem a FIFA nomear,
art. 2º, XXIII), "voluntários não residentes no País" que atuarem nos eventos oficiais, "inclusive os
benefícios, os reembolsos de despesas, os subsídios e as compensações" (II), e "árbitros, jogadoras
de futebol e integrantes das delegações não residentes no País, inclusive quanto ao pagamento de
salário e premiações, independentemente da fonte que realizar o pagamento" (III).
Começa na data da publicação (art. 30): `Importacao.inicioPl5742`. -/

-- @dispositivos pl-5742-2026: art12 art12.I art12.II art12.III art19
/-- Quem recebe um rendimento do trabalho e mora no exterior. -/
inductive QuemRecebe where
  /-- Art. 12, III: jogadora, árbitro ou integrante de delegação. -/
  | jogadoraArbitroOuDelegacao
  /-- Art. 12, I: indivíduo destacado (art. 2º, XXIII). -/
  | destacado
  /-- Art. 12, II: voluntário (art. 2º, XX). -/
  | voluntario
  /-- Qualquer outra pessoa que mora no exterior. -/
  | outro
  deriving DecidableEq, Repr

/-- **Nossa leitura** (não é fato) do art. 12: o texto diz "IRPF", mas quem mora no exterior paga o
imposto de renda só na fonte (art. 7º acima); lemos a isenção como valendo para esse imposto. Ela
alcança os rendimentos ligados aos eventos oficiais (`daCopa`), como pede o art. 19 para todas as
desonerações do PL 5.742/2026. O art. 24 dá prazos para as entidades, não para as pessoas do art. 12:
aqui não há data final. -/
def isentoPl5742 (q : QuemRecebe) (daCopa : Bool) : Bool :=
  daCopa && q != .outro

/-- O imposto na fonte com a mudança feita pelo PL 5.742/2026. -/
def irFontePl5742 (q : QuemRecebe) (daCopa : Bool) (r : Rat) : Rat :=
  if isentoPl5742 q daCopa then 0 else irFonte r

/-- **Uma jogadora estrangeira que ganha R$ 50.000 de prêmio:** pela regra anterior, R$ 12.500
ficam retidos; com o art. 12, nada. Um árbitro estrangeiro que recebe R$ 10.000: R$ 2.500 pela
regra anterior, zero com o art. 12. -/
theorem pl5742_premio :
    irFonte 50000 = 12500 ∧ irFontePl5742 .jogadoraArbitroOuDelegacao true 50000 = 0 ∧
      irFonte 10000 = 2500 ∧ irFontePl5742 .jogadoraArbitroOuDelegacao true 10000 = 0 := by
  native_decide

/-- Quem não está no art. 12, ou um rendimento que não é da Copa, paga como antes. -/
theorem pl5742_fora (q : QuemRecebe) (b : Bool) (r : Rat) :
    irFontePl5742 .outro b r = irFonte r ∧ irFontePl5742 q false r = irFonte r := by
  simp [irFontePl5742, isentoPl5742]
-- @fim

/-- **O imposto na fonte no dia `d`:** a regra anterior (Lei 9.779, art. 7º) até o início da
mudança feita pelo PL 5.742/2026; dali em diante, a do PL. -/
def irFonteNoDia (d : Vigencia.Data) (q : QuemRecebe) (daCopa : Bool) (r : Rat) : Rat :=
  Vigencia.desde Importacao.inicioPl5742 d (irFontePl5742 q daCopa r) (irFonte r)

/-- Antes do início da mudança feita pelo PL 5.742/2026, vale a regra anterior: 25% na fonte. -/
theorem pl5742_antes (d : Vigencia.Data) (q : QuemRecebe) (b : Bool) (r : Rat)
    (h : Vigencia.antesDe Importacao.inicioPl5742 d = true) :
    irFonteNoDia d q b r = irFonte r :=
  Vigencia.desde_antesDe _ _ _ _ h

end RendaNaoResidentes
