import Legislacao.Simples
import Legislacao.Vigencia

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

/-! ## PL 3.040/2025: dedução do IRPJ para quem capacita jovens em tecnologia

Mudança feita pelo PL 3.040/2025 no IRPJ do lucro real. Texto lido em 18/12/2026: o texto aprovado
pela Comissão de Assuntos Econômicos do Senado em 17/12/2026, na minuta com a assinatura do
Presidente do Senado,
https://legis.senado.leg.br/sdleg-getter/dadosabertos/documento/65ddfe21-2927-4dac-ba55-70eab91169ac.

O que muda:
- art. 2º, caput: as empresas do lucro real "poderão deduzir do Imposto sobre a Renda devido, em
  cada período de apuração, os valores comprovadamente despendidos em programas de capacitação de
  seus empregados em competências voltadas ao setor de TIC";
- art. 2º, § 1º: a dedução "fica limitada a 5% (cinco por cento) do imposto devido";
- art. 2º, § 2º: os programas são para empregados de 18 a 29 anos, em programação, software,
  redes, segurança, dados, inteligência artificial e áreas próximas, feitos em parceria com
  universidade pública, instituto federal, escola técnica pública, Senai ou Senat (art. 4º);
- art. 2º, § 3º: entram os custos diretos (material, instrutores, infraestrutura), o salário
  proporcional do empregado durante o curso e os pagamentos à instituição parceira;
- art. 2º, § 4º: a dedução soma com os outros benefícios (I) e não vale para a CSLL (II);
- art. 3º: o custo para a União fica limitado a R$ 100 milhões por ano (um limite do total, que
  não entra na conta de cada empresa).

A regra anterior é a da Lei 9.249/1995, art. 3º: 15% sobre o lucro real e adicional de 10% sobre
o que passar de R$ 240.000 no ano (`irpjCsll`), e o § 4º diz que o adicional "será recolhido
integralmente, não sendo permitidas quaisquer deduções".

Começa (art. 7º, parágrafo único) em 1º de janeiro do ano seguinte àquele em que o governo puser a
renúncia no demonstrativo que acompanha o projeto de lei do orçamento apresentado mais de 60 dias
depois da publicação (art. 6º): `inicioPl3040`. -/

def situacaoPl3040 : String := "projeto: aprovado em 17/12/2026 na Comissão de Assuntos Econômicos do Senado, em decisão terminativa" -- @situacao pl-3040-2025
/-- O dia em que a lei sai no Diário Oficial. -/
def publicacaoPl3040 : Option Vigencia.Data := none -- @publicacao pl-3040-2025

-- @dispositivos pl-3040-2025: art6 art7.§u
/-- **Nossa leitura** (não é fato) dos arts. 6º e 7º, parágrafo único: o projeto de lei do
orçamento vai ao Congresso até 31 de agosto (ADCT, art. 35, § 2º, III). Se a lei sai até 1º de
julho, o projeto do orçamento daquele ano já é apresentado mais de 60 dias depois e traz a renúncia;
a dedução vale de 1º de janeiro do ano seguinte. Se sai depois, só o projeto do orçamento do ano
seguinte traz a renúncia, e a dedução vale um ano mais tarde. -/
def efeitosPl3040 (publicacao : Vigencia.Data) : Vigencia.Data :=
  if Vigencia.ateh publicacao ⟨publicacao.ano, 7, 1⟩ then ⟨publicacao.ano + 1, 1, 1⟩
  else ⟨publicacao.ano + 2, 1, 1⟩

/-- O primeiro dia da dedução do PL 3.040/2025. -/
def inicioPl3040 : Option Vigencia.Data := publicacaoPl3040.map efeitosPl3040

/-- Publicada em 10/3/2027: vale a partir de 1º/1/2028. Publicada em 1º/9/2027: o orçamento de
2028 já foi enviado sem a renúncia, e a dedução vale a partir de 1º/1/2029. -/
theorem pl3040_inicio_exemplos :
    efeitosPl3040 ⟨2027, 3, 10⟩ = ⟨2028, 1, 1⟩ ∧ efeitosPl3040 ⟨2027, 9, 1⟩ = ⟨2029, 1, 1⟩ := by
  decide
-- @fim

/-- IRPJ do lucro real, na regra anterior (Lei 9.249/1995, art. 3º): 15% do lucro e 10% do que
passar de R$ 240.000 no ano. -/
def irpjReal (lucro : Rat) : Rat := 15/100 * lucro + 10/100 * max 0 (lucro - 240000)

/-- No lucro real, IRPJ mais CSLL é o IRPJ desta conta mais 9% do lucro. -/
theorem irpjReal_mais_csll (lucro : Rat) : real lucro = irpjReal lucro + 9/100 * lucro := by
  simp only [real, irpjCsll, irpjReal]

-- @dispositivos pl-3040-2025: art2 art2.§1 art2.§3 art2.§4.II
/-- **Nossa leitura** (não é fato) do art. 2º, § 1º: o "imposto devido" sobre o qual se conta o
limite de 5% é o IRPJ de 15%, porque do adicional não se deduz nada (Lei 9.249/1995, art. 3º, § 4º).
`gasto` é o que a empresa gastou no ano em programas que cumprem os §§ 2º e 3º. -/
def deducaoTicPl3040 (lucro gasto : Rat) : Rat :=
  min (max 0 gasto) (5/100 * max 0 (15/100 * lucro))

/-- **O IRPJ do lucro real com a mudança feita pelo PL 3.040/2025:** o da regra anterior, menos a
dedução do art. 2º. A CSLL não muda (art. 2º, § 4º, II). -/
def irpjRealPl3040 (lucro gasto : Rat) : Rat := irpjReal lucro - deducaoTicPl3040 lucro gasto

/-- **De cada R$ 100 do IRPJ de 15%, a dedução tira no máximo R$ 5**, gaste a empresa o que gastar. -/
theorem pl3040_teto (lucro gasto : Rat) (h : 0 ≤ lucro) :
    deducaoTicPl3040 lucro gasto ≤ 5/100 * (15/100 * lucro) := by
  unfold deducaoTicPl3040; grind

/-- Exemplos em reais. Empresa com lucro de R$ 1 milhão: IRPJ de R$ 226.000 na regra anterior
(R$ 150.000 de 15% e R$ 76.000 de adicional). O teto da dedução é R$ 7.500 (5% de R$ 150.000):
- gastando R$ 20.000 no programa, deduz R$ 7.500 e paga R$ 218.500;
- gastando R$ 5.000, deduz os R$ 5.000 e paga R$ 221.000.
Empresa com lucro de R$ 10 milhões (IRPJ de R$ 2.476.000) e gasto de R$ 100.000: deduz R$ 75.000 e
paga R$ 2.401.000. Empresa com lucro de R$ 200 mil (sem adicional, IRPJ de R$ 30.000) e gasto de
R$ 10.000: deduz R$ 1.500 e paga R$ 28.500. -/
theorem pl3040_exemplos :
    irpjReal 1000000 = 226000 ∧
    irpjRealPl3040 1000000 20000 = 218500 ∧
    irpjRealPl3040 1000000 5000 = 221000 ∧
    irpjReal 10000000 = 2476000 ∧
    irpjRealPl3040 10000000 100000 = 2401000 ∧
    irpjReal 200000 = 30000 ∧
    irpjRealPl3040 200000 10000 = 28500 := by
  native_decide

/-- Empresa com prejuízo (lucro real de zero) não tem imposto devido e não deduz nada. -/
theorem pl3040_sem_lucro (gasto : Rat) : deducaoTicPl3040 0 gasto = 0 := by
  unfold deducaoTicPl3040; grind
-- @fim

/-- **O IRPJ do lucro real no dia `d`:** a regra anterior (`irpjReal`, Lei 9.249/1995, art. 3º)
até o início da mudança feita pelo PL 3.040/2025; dali em diante, com a dedução do art. 2º
(`irpjRealPl3040`). -/
def irpjRealNoDia (d : Vigencia.Data) (lucro gasto : Rat) : Rat :=
  Vigencia.desde inicioPl3040 d (irpjRealPl3040 lucro gasto) (irpjReal lucro)

/-- Antes do início da mudança feita pelo PL 3.040/2025, vale a regra anterior, com ou sem gasto em
capacitação. -/
theorem pl3040_antes (d : Vigencia.Data) (lucro gasto : Rat)
    (h : Vigencia.antesDe inicioPl3040 d = true) :
    irpjRealNoDia d lucro gasto = irpjReal lucro :=
  Vigencia.desde_antesDe _ d _ _ h

end LucroEmpresas
