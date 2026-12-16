import Legislacao.Simples
import Legislacao.Cide

/-!
# IRPJ e CSLL: lucro presumido, lucro real e a saída do Simples

Textos lidos no Planalto em 15/12/2026:

- Lei 9.249/1995, art. 3º: IRPJ de 15%; § 1º: adicional de 10% sobre a parte do lucro "real,
  presumido ou arbitrado" que passar de R$ 20.000 por mês (R$ 240.000 no ano);
- Lei 9.249, art. 15: base presumida do IRPJ, 8% da receita (comércio e indústria), 1,6%
  (revenda de combustível), 16% (transporte de passageiros), 32% (serviços em geral);
- Lei 9.249, art. 20 (redação da LC 167/2019): base presumida da CSLL, 32% (serviços do art. 15,
  § 1º, III), 38,4% (inciso IV) e 12% (demais);
- Lei 7.689/1988, art. 3º, III: CSLL de 9% para as empresas em geral;
- Lei 9.715/1998, art. 8º, I: PIS de 0,65% sobre o faturamento; Lei 9.718/1998, art. 8º: Cofins
  de 3% (regime cumulativo, o do lucro presumido);
- Lei 8.212/1991, art. 22, I: INSS patronal de 20% sobre a folha (fora do Simples). RAT (1% a
  3%) e terceiros (cerca de 5,8%) ficam de fora: o modelo é favorável ao lucro presumido;
- LC 224/2025, art. 4º, § 4º, VII e § 5º, na redação da LC 239/2026: os percentuais de presunção
  sobem 20% só sobre a receita que passar de R$ 5 milhões no ano. Na saída do Simples (R$ 4,8
  milhões) isso ainda não pesa.

Valores anuais.
-/

namespace LucroEmpresas

/-- IRPJ + CSLL sobre uma base de IRPJ `bi` e uma base de CSLL `bc` (no lucro real as duas são o
lucro). -/
def irpjCsll (bi bc : Rat) : Rat :=
  15/100 * bi + 10/100 * max 0 (bi - 240000) + 9/100 * bc

/-- O acréscimo da LC 224/239 na presunção: 20% a mais só sobre a receita acima de R$ 5 milhões. -/
def basePresumida (pct receita : Rat) : Rat :=
  pct * min receita 5000000 + pct * (12/10) * max 0 (receita - 5000000)

/-- Lucro presumido, só IRPJ e CSLL. `pi` e `pc` são os percentuais de presunção. -/
def presumido (pi pc receita : Rat) : Rat :=
  irpjCsll (basePresumida pi receita) (basePresumida pc receita)

def real (lucro : Rat) : Rat := irpjCsll lucro lucro

/-- **Serviços: o lucro presumido empata com o real exatamente na margem de 32%.** Para quem já
passa do adicional, o presumido é melhor se o lucro de verdade for maior que 32% da receita, e
pior se for menor. Vale para qualquer receita até R$ 5 milhões. -/
theorem servicos_empate (receita lucro : Rat) (h1 : 750000 ≤ receita) (h2 : receita ≤ 5000000)
    (h3 : 240000 ≤ lucro) :
    real lucro - presumido (32/100) (32/100) receita = 34/100 * (lucro - 32/100 * receita) := by
  simp only [real, presumido, irpjCsll, basePresumida]
  have a : min receita 5000000 = receita := by grind
  have b : max 0 (receita - 5000000) = 0 := by grind
  have c : max 0 (lucro - 240000) = lucro - 240000 := by grind
  have d : max 0 (32/100 * receita + 32/100 * (12/10) * 0 - 240000)
      = 32/100 * receita - 240000 := by grind
  rw [a, b, d, c]
  grind

/-- **Comércio: o empate não é em 8% nem em 12%.** As bases presumidas do IRPJ (8%) e da CSLL
(12%) são diferentes, e o empate com o lucro real fica em 9,06% de margem: 0,0308 / 0,34. -/
theorem comercio_empate (receita lucro : Rat) (h1 : 3000000 ≤ receita) (h2 : receita ≤ 5000000)
    (h3 : 240000 ≤ lucro) :
    real lucro - presumido (8/100) (12/100) receita = 34/100 * lucro - 308/10000 * receita := by
  simp only [real, presumido, irpjCsll, basePresumida]
  have a : min receita 5000000 = receita := by grind
  have b : max 0 (receita - 5000000) = 0 := by grind
  have c : max 0 (lucro - 240000) = lucro - 240000 := by grind
  have d : max 0 (8/100 * receita + 8/100 * (12/10) * 0 - 240000)
      = 8/100 * receita - 240000 := by grind
  rw [a, b, d, c]
  grind

theorem margem_empate_comercio : (308/10000 : Rat) / (34/100) = 77/850 ∧
    (77/850 : Rat) > 905/10000 ∧ (77/850 : Rat) < 906/10000 := by native_decide

/-- **O acréscimo da LC 224/239 começa em R$ 5 milhões, sem degrau**: só a receita acima disso tem
a presunção 20% maior. Para um serviço, cada R$ 100 a mais acima de R$ 5 milhões aumentam o IRPJ
+ CSLL em R$ 13,06, contra R$ 10,88 abaixo. -/
theorem marginal_acima_de_5_milhoes :
    presumido (32/100) (32/100) 5000100 - presumido (32/100) (32/100) 5000000 = 6528/500 ∧
      presumido (32/100) (32/100) 4999900 - presumido (32/100) (32/100) 4999800 = 1088/100 := by
  native_decide

/-! ## A saída do Simples em R$ 4,8 milhões

Acima de R$ 3,6 milhões o ICMS e o ISS já são pagos fora do Simples, então na comparação de
R$ 4,8 milhões entram só os tributos federais: no Simples, a guia inteira (que inclui o INSS
patronal); fora dele, IRPJ, CSLL, PIS, Cofins e INSS patronal de 20% sobre a folha. -/

/-- Os federais fora do Simples, no lucro presumido, para receita `r` e folha `f`. -/
def foraDoSimples (pi pc r f : Rat) : Rat :=
  presumido pi pc r + 65/10000 * r + 3/100 * r + 20/100 * f

/-- **Comércio (Anexo I).** Em R$ 4,8 milhões o Simples cobra R$ 534 mil. Fora dele, R$ 299.040
mais 20% da folha. Os dois empatam com folha de R$ 1.174.800 (24,5% da receita): com folha menor
que isso, sair do Simples **baixa** o imposto federal. -/
theorem saida_comercio (f : Rat) :
    Simples.imposto Simples.anexoI 4800000 = 534000 ∧
      foraDoSimples (8/100) (12/100) 4800000 f = 299040 + 20/100 * f := by
  constructor
  · native_decide
  · simp only [foraDoSimples, presumido, irpjCsll, basePresumida]
    have a : min (4800000 : Rat) 5000000 = 4800000 := by native_decide
    have b : max (0 : Rat) (4800000 - 5000000) = 0 := by native_decide
    rw [a, b]
    have c : max (0 : Rat) (8/100 * 4800000 + 8/100 * (12/10) * 0 - 240000) = 144000 := by
      native_decide
    rw [c]
    grind

/-- **Serviços do Anexo III (folha de 28% ou mais).** Em R$ 4,8 milhões o Simples cobra R$ 936 mil.
Fora dele, R$ 673.440 mais 20% da folha. Empatam com folha de R$ 1.312.800 (27,35% da receita).
Como essa empresa tem folha de pelo menos 28% (R$ 1.344.000), sair do Simples custa no mínimo
R$ 6.240 a mais, fora RAT e terceiros. -/
theorem saida_servicos_iii :
    Simples.imposto Simples.anexoIII 4800000 = 936000 ∧
      foraDoSimples (32/100) (32/100) 4800000 1344000 - 936000 = 6240 ∧
      foraDoSimples (32/100) (32/100) 4800000 1312800 = 936000 := by
  native_decide

/-- **Serviços do Anexo V (folha abaixo de 28%).** O Simples cobra R$ 924 mil em R$ 4,8 milhões.
Fora dele, R$ 673.440 mais 20% da folha: empatam com folha de R$ 1.252.800 (26,1% da receita).
Com folha menor, sair do Simples baixa o imposto federal; entre 26,1% e 28%, aumenta. -/
theorem saida_servicos_v :
    Simples.imposto Simples.anexoV 4800000 = 924000 ∧
      foraDoSimples (32/100) (32/100) 4800000 1252800 = 924000 ∧
      foraDoSimples (32/100) (32/100) 4800000 480000 = 769440 := by
  native_decide

/-! ## A CSLL dos bancos e das outras instituições financeiras

Lei 7.689/1988, art. 3º, lido no Planalto em 16/12/2026
(https://www.planalto.gov.br/ccivil_03/leis/l7689.htm). A alíquota depende do tipo de empresa:

- I (redação da Lei 15.525/2026): 15% para seguros privados e para as empresas dos incisos II, III,
  V, VI, VII, IX e X do § 1º do art. 1º da LC 105/2001 (distribuidoras e corretoras de valores,
  financeiras, administradoras de cartão, leasing, cooperativas de crédito e outras);
- II-A (redação da LC 224/2025): 20% para as do inciso I do mesmo § 1º, "os bancos de qualquer
  espécie";
- II-B (incluído pela LC 224/2025): instituições de pagamento e incisos VIII, XI, XII e XIII:
  12% até 31/12/2027 e 15% a partir de 1º/1/2028;
- II-C (incluído pela LC 224/2025): inciso IV (bolsas de valores e de mercadorias) e capitalização:
  17,5% até 31/12/2027 e 20% a partir de 1º/1/2028;
- III: 9% para as demais; V (incluído pela Lei 15.525/2026): 9% para as resseguradoras locais. -/

/-- O tipo de empresa, para a alíquota da CSLL. -/
inductive TipoCsll
  | banco | seguradora | pagamento | capitalizacao | resseguradora | demais
  deriving DecidableEq

/-- Alíquota da CSLL, em %, no ano `ano` (Lei 7.689, art. 3º, na redação da LC 224/2025 e da
Lei 15.525/2026). -/
def aliquotaCsll (ano : Nat) : TipoCsll → Rat
  | .banco => 20
  | .seguradora => 15
  | .pagamento => if ano ≤ 2027 then 12 else 15
  | .capitalizacao => if ano ≤ 2027 then 35/2 else 20
  | .resseguradora => 9
  | .demais => 9

/-- CSLL de um ano sobre a base `base` (o lucro ajustado). -/
def csll (ano : Nat) (t : TipoCsll) (base : Rat) : Rat := aliquotaCsll ano t / 100 * base

/-- Um banco com R$ 1 bilhão de lucro paga R$ 200 milhões de CSLL; uma loja com o mesmo lucro,
R$ 90 milhões. Somado o IRPJ (15% mais 10% de adicional), o banco paga 45% e a loja 34%. -/
theorem banco_um_bilhao :
    csll 2027 .banco 1000000000 = 200000000 ∧ csll 2027 .demais 1000000000 = 90000000 ∧
    irpjCsll 1000000000 1000000000 = 340000000 - 24000 ∧
    15/100 * 1000000000 + 10/100 * 1000000000 + csll 2027 .banco 1000000000 = 450000000 := by
  native_decide

/-- As instituições de pagamento sobem de 12% para 15% e as de capitalização de 17,5% para 20%
em 2028: de cada R$ 100 de lucro, R$ 3 e R$ 2,50 a mais. -/
theorem degrau_2028 :
    csll 2028 .pagamento 100 - csll 2027 .pagamento 100 = 3 ∧
    csll 2028 .capitalizacao 100 - csll 2027 .capitalizacao 100 = 5/2 := by
  native_decide

/-! ## PL 6.155/2026: a CSLL dos bancos passa a 25%

Mudança feita pelo PL 6.155/2026, art. 16, no inciso II-A do art. 3º da Lei 7.689/1988. Texto lido
em 16/12/2026: o autógrafo enviado à sanção pela Câmara em 11/12/2026
(https://www.camara.leg.br/proposicoesWeb/prop_mostrarintegra?codteor=3214855). O que muda:
"II-A – 25% (vinte e cinco por cento), no caso das pessoas jurídicas referidas no inciso I do § 1º
do art. 1º da Lei Complementar nº 105, de 10 de janeiro de 2001" (os bancos). As outras alíquotas
do art. 3º não mudam. Começa no primeiro dia do quarto mês depois do mês da publicação (art. 40, I):
`Cide.inicioCapitulosIeIIIPl6155`. -/

-- @dispositivos pl-6155-2026: art16
/-- Alíquota da CSLL, em %, com a mudança do art. 16 do PL 6.155/2026: bancos 25%; os outros como
em `aliquotaCsll`. -/
def aliquotaCsllPl6155 (ano : Nat) : TipoCsll → Rat
  | .banco => 25
  | t => aliquotaCsll ano t

/-- O banco com R$ 1 bilhão de lucro passa de R$ 200 milhões para R$ 250 milhões de CSLL: de cada
R$ 100 de lucro, R$ 5 a mais. Somado o IRPJ (25%), de 45% para 50%. -/
theorem pl6155_banco_um_bilhao :
    aliquotaCsllPl6155 2027 .banco / 100 * 1000000000 = 250000000 ∧
    aliquotaCsllPl6155 2027 .banco - aliquotaCsll 2027 .banco = 5 ∧
    25 + aliquotaCsllPl6155 2027 .banco = 50 := by native_decide

/-- Só os bancos mudam: seguradoras, instituições de pagamento, capitalização e as demais empresas
continuam com a mesma alíquota, em qualquer ano. -/
theorem pl6155_so_bancos (ano : Nat) (t : TipoCsll) (h : t ≠ .banco) :
    aliquotaCsllPl6155 ano t = aliquotaCsll ano t := by
  cases t <;> simp_all [aliquotaCsllPl6155]
-- @fim

/-- **A alíquota da CSLL no dia `d`:** a da Lei 7.689, art. 3º (`aliquotaCsll`), até o início da
mudança do PL 6.155/2026; dali em diante, a do art. 16 do PL. -/
def aliquotaCsllNoDia (d : Vigencia.Data) (t : TipoCsll) : Rat :=
  Vigencia.desde Cide.inicioCapitulosIeIIIPl6155 d (aliquotaCsllPl6155 d.ano t) (aliquotaCsll d.ano t)

/-- Antes do início da mudança, vale a regra anterior: o banco paga 20%. -/
theorem pl6155_csll_antes (d : Vigencia.Data) (t : TipoCsll)
    (h : Vigencia.antesDe Cide.inicioCapitulosIeIIIPl6155 d = true) :
    aliquotaCsllNoDia d t = aliquotaCsll d.ano t :=
  Vigencia.desde_antesDe _ _ _ _ h

/-- Se a lei sair em 20/12/2026, a CSLL do banco é 20% em 31/3/2027 e 25% em 1º/4/2027. -/
theorem pl6155_csll_exemplo_datas :
    Vigencia.desde (some (Vigencia.quartoMesApos ⟨2026, 12, 20⟩)) ⟨2027, 3, 31⟩
      (aliquotaCsllPl6155 2027 .banco) (aliquotaCsll 2027 .banco) = 20 ∧
    Vigencia.desde (some (Vigencia.quartoMesApos ⟨2026, 12, 20⟩)) ⟨2027, 4, 1⟩
      (aliquotaCsllPl6155 2027 .banco) (aliquotaCsll 2027 .banco) = 25 := by native_decide

end LucroEmpresas
