import Legislacao.Vigencia
import Legislacao.Cbs2027

/-!
# Resíduos para reciclagem: o crédito presumido de IBS e CBS (LC 214/2025, art. 170)

Texto lido no Planalto em 16/12/2026 (www.planalto.gov.br/ccivil_03/leis/lcp/lcp214.htm, texto
compilado, já com a LC 227/2026): art. 170 e art. 544, III.

**A lei diz:**

* Art. 170, caput: a empresa do regime regular do IBS e da CBS "poderá apropriar créditos
  presumidos dos referidos tributos relativos às aquisições de resíduos sólidos de coletores
  incentivados para utilização em processo de destinação final ambientalmente adequada".
* § 1º, II: coletores incentivados são a pessoa física que coleta ou faz a triagem e vende a quem
  dá destinação adequada (alínea a), a associação ou cooperativa dessas pessoas (b) e a associação
  ou cooperativa dessas cooperativas (c). § 1º, III: destinação adequada é "reutilização,
  reciclagem, compostagem e recuperação", e outras que o regulamento admitir.
* § 2º: o crédito só serve para abater o IBS e a CBS devidos pela empresa e é um percentual "sobre
  o valor da aquisição registrado em documento admitido pela administração tributária": no IBS,
  1,3% em 2029, 2,6% em 2030, 3,9% em 2031, 5,2% em 2032 e 13% a partir de 2033 (inciso I); na CBS,
  7% (inciso II).
* § 3º: não há crédito na compra de agrotóxicos e suas embalagens, medicamentos domiciliares,
  pilhas e baterias, pneus, eletroeletrônicos domésticos, óleos lubrificantes e suas embalagens,
  lâmpadas fluorescentes e de vapor de sódio e mercúrio, e sucata de cobre. § 4º: o óleo
  lubrificante usado comprado por rerrefinador ou coletor autorizado pela ANP volta a ter crédito.
* Art. 544, III (redação da LC 227/2026): os arts. 168 a 171 produzem efeitos "a partir de 1º de
  janeiro de 2027".

**Nossa leitura** (não é fato): antes de 2029 o § 2º, I, não dá percentual de IBS, então o crédito
presumido de IBS é zero em 2027 e 2028; e antes de 2027 não há crédito nenhum (art. 544, III).
O crédito é uma conta sobre o valor da compra: os teoremas abaixo não olham se a empresa tem IBS e
CBS a pagar para abater.
-/

namespace ResiduosReciclagem

/-- O que foi comprado do coletor (art. 170, §§ 3º e 4º). -/
inductive Residuo
  | comum                -- papel, plástico, vidro, alumínio, sucata de ferro e o resto
  | agrotoxico           -- § 3º, I
  | medicamento          -- § 3º, II
  | pilhaBateria         -- § 3º, III
  | pneu                 -- § 3º, IV
  | eletroeletronico     -- § 3º, V
  | oleoLubrificante     -- § 3º, VI
  | oleoUsadoAutorizado  -- § 4º: óleo usado comprado por rerrefinador ou coletor autorizado pela ANP
  | lampada              -- § 3º, VII
  | sucataCobre          -- § 3º, VIII
  deriving DecidableEq, Repr

/-- Art. 170, §§ 3º e 4º: a compra dá direito a crédito presumido? -/
def temCredito : Residuo → Bool
  | .comum | .oleoUsadoAutorizado => true
  | _ => false

/-- Art. 170, § 2º, I: o percentual do crédito presumido de IBS no ano. -/
def percentualIbs (ano : Nat) : Rat :=
  if ano < 2029 then 0
  else if ano = 2029 then 13/1000
  else if ano = 2030 then 26/1000
  else if ano = 2031 then 39/1000
  else if ano = 2032 then 52/1000
  else 13/100

/-- Art. 170, § 2º, II, e art. 544, III: o percentual do crédito presumido de CBS no ano. -/
def percentualCbs (ano : Nat) : Rat :=
  if ano < 2027 then 0 else 7/100

/-- Crédito presumido de IBS na compra de `valor` reais do resíduo `r` no ano. -/
def creditoIbs (ano : Nat) (r : Residuo) (valor : Rat) : Rat :=
  if temCredito r then percentualIbs ano * valor else 0

/-- Crédito presumido de CBS na compra de `valor` reais do resíduo `r` no ano. -/
def creditoCbs (ano : Nat) (r : Residuo) (valor : Rat) : Rat :=
  if temCredito r then percentualCbs ano * valor else 0

/-- **De cada R$ 100 de papelão comprados de uma cooperativa de catadores**, a empresa abate R$ 7 de
CBS de 2027 em diante; de IBS, R$ 0 em 2027 e 2028, R$ 1,30 em 2029 e R$ 13 a partir de 2033. -/
theorem papelao_cem :
    creditoCbs 2027 .comum 100 = 7 ∧ creditoIbs 2027 .comum 100 = 0 ∧
      creditoIbs 2029 .comum 100 = 13/10 ∧ creditoIbs 2032 .comum 100 = 52/10 ∧
      creditoIbs 2033 .comum 100 + creditoCbs 2033 .comum 100 = 20 := by
  native_decide

/-- **R$ 100 de sucata de cobre** não dão crédito (§ 3º, VIII); **R$ 100 de óleo usado** comprados
por um rerrefinador autorizado pela ANP dão os mesmos R$ 7 de CBS que o papelão (§ 4º). -/
theorem cobre_e_oleo :
    creditoCbs 2027 .sucataCobre 100 = 0 ∧ creditoIbs 2040 .sucataCobre 100 = 0 ∧
      creditoCbs 2027 .oleoLubrificante 100 = 0 ∧ creditoCbs 2027 .oleoUsadoAutorizado 100 = 7 := by
  native_decide

/-- Antes de 2027 não há crédito presumido (art. 544, III). -/
theorem nada_antes_de_2027 (ano : Nat) (h : ano < 2027) (r : Residuo) (v : Rat) :
    creditoIbs ano r v = 0 ∧ creditoCbs ano r v = 0 := by
  have h1 : ano < 2029 := by omega
  simp [creditoIbs, creditoCbs, percentualIbs, percentualCbs, h, h1]

/-- **Comparação com a CBS de 2027** (`Cbs2027.cbs2027`, 10,4%): quem compra R$ 100 (fora o imposto) de
insumo de uma empresa do regime regular abate os R$ 10,40 de CBS cobrados na nota; quem compra R$ 100 de resíduo de um coletor
incentivado abate R$ 7. A diferença é R$ 3,40. -/
theorem cbs_2027_comparada : Cbs2027.cbs2027 * 100 - creditoCbs 2027 .comum 100 = 34/10 := by
  native_decide

end ResiduosReciclagem
