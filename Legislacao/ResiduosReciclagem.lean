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

/-! ## PLP 321/2026: crédito presumido maior e diferimento na venda dos coletores

Mudança feita pelo PLP 321/2026 (art. 3º) na LC 214/2025: nova redação do art. 170, § 2º, e novo
art. 170-A. O projeto virou a Lei Complementar nº 242, de 18/12/2026, sem vetos. Texto lido em
23/12/2026 na publicação do Diário Oficial
(https://legis.senado.leg.br/norma/44700678/publicacao/44704561); nos artigos usados aqui ele diz o
mesmo que o texto que foi à sanção (substitutivo do relator, Dep. Arnaldo Jardim,
https://www.camara.leg.br/proposicoesWeb/prop_mostrarintegra?codteor=3216997), só com retoques de
redação.

O que muda:

* Art. 170, § 2º, I: crédito presumido de IBS de "1,7%" em 2029, "3,4%" em 2030, "5,1%" em 2031,
  "6,8%" em 2032 e "17% (dezessete por cento)" a partir de 2033. § 2º, II: crédito presumido de CBS
  de "9,5% (nove inteiros e cinco décimos por cento) a partir de 2027". Os §§ 1º, 3º e 4º do art.
  170 ficam como estavam.
* Art. 170-A, caput: "Fica diferido o recolhimento do IBS e da CBS no fornecimento, para
  contribuinte do IBS e da CBS sujeito ao regime regular, de resíduos sólidos [...] bem como no
  fornecimento de serviços de coleta, triagem, transporte e logística reversa desses resíduos,
  quando fornecidos por coletores incentivados". § 3º: o diferimento se encerra quando a operação
  seguinte não é de coletor incentivado, é isenta, suspensa ou de alíquota zero, ou sai sem nota.
  § 4º: aí o coletor "fica dispensado do recolhimento" e o comprador recolhe o IBS e a CBS
  diferidos. § 5º: o comprador não recolhe se puder tomar crédito "nos termos previstos nos arts. 47
  a 56". § 6º: não vale para os resíduos do § 3º do art. 170, salvo o óleo usado do § 4º.
* Art. 8º, II: essas mudanças valem "a partir de 1º de janeiro de 2027". Se a lei sair depois
  disso, **nossa leitura** (não é fato) é que elas valem da publicação: `inicioEfeitosPlp321`.

O PLP 321/2026 muda também outras leis e outros artigos da LC 214 (transporte aéreo, Copa do Mundo
Feminina, cultura, Parcerias para o Desenvolvimento Produtivo, Fundo Social), que não estão aqui. -/

def situacaoPlp321 : String := "Lei Complementar nº 242 de 18/12/2026, publicada em 18/12/2026" -- @situacao plp-321-2026
/-- Art. 8º: a parte do crédito presumido e do diferimento vale a partir de 1º/1/2027. -/
def inicioPlp321 : Option Vigencia.Data := some ⟨2026, 12, 18⟩ -- @publicacao plp-321-2026

-- @dispositivos plp-321-2026: art8 art8.II
/-- **Nossa leitura** (não é fato) do art. 8º, II: as mudanças do art. 170 e o art. 170-A valem de
1º/1/2027, ou da publicação, se ela vier depois. -/
def inicioEfeitosPlp321 : Option Vigencia.Data :=
  inicioPlp321.map fun p => if Vigencia.ateh ⟨2027, 1, 1⟩ p then p else ⟨2027, 1, 1⟩

/-- Publicada em 20/12/2026, a mudança vale de 1º/1/2027; publicada em 10/3/2027, vale de 10/3/2027. -/
theorem plp321_inicio_exemplos :
    (some (⟨2026, 12, 20⟩ : Vigencia.Data)).map
        (fun p => if Vigencia.ateh ⟨2027, 1, 1⟩ p then p else ⟨2027, 1, 1⟩) = some ⟨2027, 1, 1⟩ ∧
      (some (⟨2027, 3, 10⟩ : Vigencia.Data)).map
        (fun p => if Vigencia.ateh ⟨2027, 1, 1⟩ p then p else ⟨2027, 1, 1⟩) = some ⟨2027, 3, 10⟩ := by
  decide
-- @fim

-- @dispositivos plp-321-2026: art3
/-- Art. 170, § 2º, I, na redação do PLP 321/2026: o percentual do crédito presumido de IBS. -/
def percentualIbsPlp321 (ano : Nat) : Rat :=
  if ano < 2029 then 0
  else if ano = 2029 then 17/1000
  else if ano = 2030 then 34/1000
  else if ano = 2031 then 51/1000
  else if ano = 2032 then 68/1000
  else 17/100

/-- Art. 170, § 2º, II, na redação do PLP 321/2026: 9,5% a partir de 2027. -/
def percentualCbsPlp321 (ano : Nat) : Rat :=
  if ano < 2027 then 0 else 95/1000

/-- **O percentual do crédito presumido de IBS no dia `d`:** o da redação anterior do art. 170
(`percentualIbs`) até o início da mudança feita pelo PLP 321/2026; dali em diante, o do PLP. -/
def percentualIbsNoDia (d : Vigencia.Data) : Rat :=
  Vigencia.desde inicioEfeitosPlp321 d (percentualIbsPlp321 d.ano) (percentualIbs d.ano)

/-- **O percentual do crédito presumido de CBS no dia `d`**, do mesmo jeito. -/
def percentualCbsNoDia (d : Vigencia.Data) : Rat :=
  Vigencia.desde inicioEfeitosPlp321 d (percentualCbsPlp321 d.ano) (percentualCbs d.ano)

/-- Crédito presumido de IBS na compra de `valor` reais do resíduo `r` no dia `d`. A lista do
§ 3º (o que não dá crédito) não muda. -/
def creditoIbsNoDia (d : Vigencia.Data) (r : Residuo) (valor : Rat) : Rat :=
  if temCredito r then percentualIbsNoDia d * valor else 0

/-- Crédito presumido de CBS na compra de `valor` reais do resíduo `r` no dia `d`. -/
def creditoCbsNoDia (d : Vigencia.Data) (r : Residuo) (valor : Rat) : Rat :=
  if temCredito r then percentualCbsNoDia d * valor else 0

/-- **De cada R$ 100 de papelão comprados de uma cooperativa de catadores**, com a mudança feita
pelo PLP 321/2026 a empresa abate R$ 9,50 de CBS de 2027 em diante (eram R$ 7); de IBS, R$ 1,70
em 2029 (era R$ 1,30) e R$ 17 a partir de 2033 (eram R$ 13). Em 2033, R$ 26,50 no total (eram
R$ 20). -/
theorem plp321_papelao_cem :
    percentualCbsPlp321 2027 * 100 = 95/10 ∧ percentualIbsPlp321 2028 * 100 = 0 ∧
      percentualIbsPlp321 2029 * 100 = 17/10 ∧ percentualIbsPlp321 2032 * 100 = 68/10 ∧
      (percentualIbsPlp321 2033 + percentualCbsPlp321 2033) * 100 = 265/10 := by
  native_decide

/-- **Todo ano, o percentual de IBS cresce na mesma proporção**: 17/13 do anterior (13% vira 17%,
1,3% vira 1,7%). O de CBS cresce 19/14 (7% vira 9,5%). -/
theorem plp321_proporcao (ano : Nat) :
    percentualIbsPlp321 ano = 17/13 * percentualIbs ano ∧
      percentualCbsPlp321 ano = 19/14 * percentualCbs ano := by
  unfold percentualIbsPlp321 percentualIbs percentualCbsPlp321 percentualCbs
  constructor
  · repeat (first | (split <;> try native_decide) | native_decide)
  · split <;> native_decide

/-- **Comparação com a CBS de 2027** (`Cbs2027.cbs2027`, 10,4%): com a mudança, a empresa abate R$ 9,50
de cada R$ 100 de resíduo comprado de um coletor, contra R$ 10,40 de cada R$ 100 (fora o imposto)
de insumo comprado de uma empresa do regime regular. A diferença cai de R$ 3,40 para R$ 0,90. -/
theorem plp321_cbs_2027_comparada :
    Cbs2027.cbs2027 * 100 - percentualCbsPlp321 2027 * 100 = 9/10 := by
  native_decide

/-- **Antes do início da mudança feita pelo PLP 321/2026, vale a regra anterior**: o crédito é o
da redação anterior do art. 170. -/
theorem plp321_antes (d : Vigencia.Data) (h : Vigencia.antesDe inicioEfeitosPlp321 d = true)
    (r : Residuo) (v : Rat) :
    creditoIbsNoDia d r v = creditoIbs d.ano r v ∧ creditoCbsNoDia d r v = creditoCbs d.ano r v := by
  simp only [creditoIbsNoDia, creditoCbsNoDia, percentualIbsNoDia, percentualCbsNoDia,
    creditoIbs, creditoCbs, Vigencia.desde_antesDe _ _ _ _ h, and_self]

/-- A sucata de cobre continua sem crédito, em qualquer dia (§ 3º, VIII, que o PLP não muda). -/
theorem plp321_cobre (d : Vigencia.Data) (v : Rat) :
    creditoIbsNoDia d .sucataCobre v = 0 ∧ creditoCbsNoDia d .sucataCobre v = 0 := by
  simp [creditoIbsNoDia, creditoCbsNoDia, temCredito]

/-- **Art. 170-A: quem recolhe o IBS e a CBS na venda de um coletor incentivado.** O coletor vende
`valor` reais de resíduo (fora do § 3º do art. 170, ou óleo usado do § 4º) ou de serviço de coleta,
triagem, transporte ou logística reversa a uma empresa do regime regular, com alíquota somada
`aliquota` de IBS e CBS. **Nossa leitura** (não é fato): a conta olha só o imposto daquela venda,
sem os créditos do próprio coletor; `encerra` diz se a operação seguinte encerra o diferimento
(§ 3º, I); `comNota` diz se a venda saiu com nota (§ 3º, II); `compradorCredita` diz se o comprador
pode tomar crédito pelos arts. 47 a 56 (§ 5º). Devolve (o que o coletor recolhe, o que o comprador
recolhe). -/
def recolhidoPlp321 (aliquota valor : Rat) (r : Residuo) (comNota encerra compradorCredita : Bool) :
    Rat × Rat :=
  if !temCredito r || !comNota then (aliquota * valor, 0)  -- § 6º e § 3º, II: sem diferimento
  else if encerra && !compradorCredita then (0, aliquota * valor)  -- § 4º
  else (0, 0)  -- § 4º, I, e § 5º: diferido, ou dispensado

/-- Regra anterior (sem o art. 170-A): quem vende recolhe o IBS e a CBS da própria venda. -/
def recolhidoAnterior (aliquota valor : Rat) : Rat × Rat := (aliquota * valor, 0)

/-- **Quem recolhe no dia `d`:** a regra anterior até o início da mudança feita pelo PLP 321/2026;
dali em diante, o art. 170-A. -/
def recolhidoNoDia (d : Vigencia.Data) (aliquota valor : Rat) (r : Residuo)
    (comNota encerra compradorCredita : Bool) : Rat × Rat :=
  Vigencia.desde inicioEfeitosPlp321 d (recolhidoPlp321 aliquota valor r comNota encerra compradorCredita)
    (recolhidoAnterior aliquota valor)

/-- **Uma cooperativa vende R$ 1.000 de papelão a uma fábrica**, com IBS e CBS de 10,5% (2027,
`Cbs2027`). Com o art. 170-A, a cooperativa não recolhe os R$ 105; a fábrica, que pode tomar
crédito, também não. Se a fábrica não pudesse tomar crédito, ela recolheria os R$ 105. Se a venda
sai sem nota, a cooperativa recolhe os R$ 105, como antes. -/
theorem plp321_cooperativa_mil :
    recolhidoAnterior (Cbs2027.cbs2027 + Cbs2027.ibs2027) 1000 = (105, 0) ∧
      recolhidoPlp321 (Cbs2027.cbs2027 + Cbs2027.ibs2027) 1000 .comum true true true = (0, 0) ∧
      recolhidoPlp321 (Cbs2027.cbs2027 + Cbs2027.ibs2027) 1000 .comum true true false = (0, 105) ∧
      recolhidoPlp321 (Cbs2027.cbs2027 + Cbs2027.ibs2027) 1000 .comum false true true = (105, 0) := by
  native_decide

/-- Pilhas e baterias (§ 3º, III, do art. 170) ficam fora do diferimento (§ 6º do art. 170-A): o
coletor recolhe como antes. -/
theorem plp321_pilhas (a v : Rat) (nota e c : Bool) :
    recolhidoPlp321 a v .pilhaBateria nota e c = recolhidoAnterior a v := by
  simp [recolhidoPlp321, recolhidoAnterior, temCredito]

/-- Antes do início da mudança feita pelo PLP 321/2026, quem vende recolhe, como na regra anterior. -/
theorem plp321_recolhido_antes (d : Vigencia.Data)
    (h : Vigencia.antesDe inicioEfeitosPlp321 d = true) (a v : Rat) (r : Residuo) (n e c : Bool) :
    recolhidoNoDia d a v r n e c = recolhidoAnterior a v :=
  Vigencia.desde_antesDe _ _ _ _ h
-- @fim

end ResiduosReciclagem
