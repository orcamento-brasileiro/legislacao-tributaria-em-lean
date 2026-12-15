import Legislacao.Reforma
import Legislacao.Iof

/-!
# Regimes específicos: serviços financeiros (LC 214/2025, arts. 181 a 233)

Textos lidos em 15/12/2026, no texto compilado do Planalto (já com a LC 227/2026). O texto
riscado (estilo `line-through` no HTML do Planalto) foi conferido trecho a trecho e ficou de fora;
vale só a redação em vigor. Atenção ao art. 201, II: a LC 227 revogou só a alínea "c".

- **LC 214/2025, arts. 181 a 233**, inteiros: disposições gerais (181 a 191), crédito, câmbio,
  títulos, securitização e factoring (192 a 200), arrendamento mercantil (201 a 203), consórcio
  (204 a 206), gestão de recursos e fundos (207 a 211), FGTS e fundos garantidores (212 e 213),
  arranjos de pagamento e programas de pontos (214 a 219-A), mercados organizados (220 a 222),
  seguros, resseguros, previdência complementar e capitalização (223 a 228), ativos virtuais (229
  e 230), importação (231), exportação (232) e a transição das alíquotas (233).
- **LC 214, arts. 300 a 307** (disposições comuns aos regimes específicos): apuração mensal
  (300), base negativa (301), crédito das compras (302), proibição de deduzir e creditar o mesmo
  valor (303).
- **Referências conferidas:** LC 214, art. 26 (quem não é contribuinte: fundos de investimento,
  fundos de pensão fechados), art. 271 (cooperativas), arts. 343, 344 e 346 (alíquotas de 2026 a
  2028), art. 473 (compras do governo).
- **EC 132/2023, art. 10** (o que a lei complementar tem de respeitar) e **art. 22** (o que a
  reforma revoga: o IOF não está na lista, continua); **ADCT, arts. 88, 128 a 130** (piso de 2% do
  ISS, a queda do ISS de 2029 a 2032, a CBS repondo o IOF dos seguros); **LC 214, art. 350**.
- Para comparar com hoje: **Lei 10.684/2003, art. 18** (Cofins dos bancos: 4%) e **Lei
  9.718/1998, art. 3º, § 6º, I** (os bancos deduzem as despesas de intermediação financeira).

**Três vozes.** Cada docstring diz de onde vem a regra: "A lei diz" (texto lido), "O órgão diz"
(ato de governo lido; aqui quase nada, porque o regulamento ainda não saiu) e "Nossa leitura"
(interpretação nossa, que pode estar errada).

**Números.** A soma IBS + CBS dos serviços financeiros está na lei (art. 233). A alíquota padrão
de 2033 não está: os exemplos usam 28%, o número ilustrativo dos módulos `Reforma` e
`AnexosLc214`. Os exemplos de juros, Selic e prêmios são inventados para mostrar a conta.
-/

namespace RegimesFinanceiros

/-- Alíquota padrão ilustrativa (não é número da lei; a de 2033 ainda não existe). -/
def padraoIlustrativo : Rat := 28/100

/-! ## 1. As alíquotas e a transição (arts. 189, 212 e 233) -/

/-- **A lei diz** (art. 233, redação da LC 227/2026): a soma das alíquotas de IBS e CBS sobre os
serviços financeiros será 10,85% em 2027 e 2028, 11% em 2029, 11,15% em 2030, 11,30% em 2031,
11,50% em 2032 e 12,50% em 2033. De 2034 em diante, a de 2033 (art. 189, II). Antes de 2027 o
regime não existe: 2026 é o ano de teste (0,9% de CBS e 0,1% de IBS para todos, arts. 343 e 346);
aqui fica 0.

A alíquota é a mesma no país inteiro (art. 189, § 1º): estados e cidades não escolhem a sua. -/
def soma (ano : Nat) : Rat :=
  if ano < 2027 then 0
  else if ano ≤ 2028 then 1085/10000
  else if ano = 2029 then 1100/10000
  else if ano = 2030 then 1115/10000
  else if ano = 2031 then 1130/10000
  else if ano = 2032 then 1150/10000
  else 1250/10000

/-- Os degraus: três de 0,15 ponto, um de 0,20 e o último, em 2033, de 1 ponto inteiro. O último
degrau é quase sete vezes os anteriores. -/
theorem degraus :
    soma 2029 - soma 2028 = 15/10000 ∧ soma 2030 - soma 2029 = 15/10000 ∧
    soma 2031 - soma 2030 = 15/10000 ∧ soma 2032 - soma 2031 = 20/10000 ∧
    soma 2033 - soma 2032 = 100/10000 := by
  native_decide

/-- A alíquota nunca cai: para quaisquer dois anos, a do ano depois é maior ou igual. -/
theorem nunca_cai (a b : Nat) (h : a ≤ b) : soma a ≤ soma b := by
  simp only [soma]
  repeat' split
  all_goals first | omega | grind

/-- De 2033 em diante a soma fica parada em 12,5% (art. 189, II). -/
theorem para_em_2033 (a : Nat) (h : 2033 ≤ a) : soma a = 1250/10000 := by
  simp only [soma]
  repeat' split
  all_goals first | omega | rfl

/-- **A lei diz** (art. 233, § 10, incluído pela LC 227): se o serviço também paga ISS, a soma cai
2 pontos em 2027 e 2028, 1,8 em 2029, 1,6 em 2030, 1,4 em 2031 e 1,2 em 2032. Em 2033 o ISS acaba
(EC 132, art. 22, II) e não há redução. -/
def reducaoIss (ano : Nat) : Rat :=
  if ano < 2027 then 0
  else if ano ≤ 2028 then 2/100
  else if ano = 2029 then 18/1000
  else if ano = 2030 then 16/1000
  else if ano = 2031 then 14/1000
  else if ano = 2032 then 12/1000
  else 0

/-- **Achado: a redução é a de um ISS de exatamente 2%.** Em todo ano a partir de 2027, a
redução é 2% vezes a parte do ISS que ainda existe naquele ano (ADCT, arts. 128 e 129; a mesma
tabela `Reforma.parteIcms`). Dois por cento é o piso do ISS (ADCT, art. 88). -/
theorem reducao_eh_iss_de_2 (ano : Nat) (h : 2027 ≤ ano) :
    reducaoIss ano = 2/100 * Reforma.parteIcms ano := by
  simp only [reducaoIss, Reforma.parteIcms]
  repeat' split
  all_goals first | omega | grind

/-- A carga do serviço que paga ISS à alíquota `s` (2% a 5%, conforme a cidade): IBS + CBS já
reduzidos, mais o ISS que ainda resta no ano. Simplificação: o ISS sobre o mesmo valor, sem o
cálculo "por dentro". -/
def cargaComIss (ano : Nat) (s : Rat) : Rat :=
  (soma ano - reducaoIss ano) + s * Reforma.parteIcms ano

/-- **Provado:** a carga com ISS é a soma do art. 233 mais (ISS − 2%) vezes a parte do ISS que
resta. -/
theorem carga_com_iss (ano : Nat) (h : 2027 ≤ ano) (s : Rat) :
    cargaComIss ano s = soma ano + (s - 2/100) * Reforma.parteIcms ano := by
  simp only [cargaComIss]
  rw [reducao_eh_iss_de_2 ano h]
  grind

/-- **Na cidade de ISS de 2%, a conta fecha:** ISS + IBS + CBS dá exatamente a soma do art. 233,
ano a ano. -/
theorem iss_de_2_fecha (ano : Nat) (h : 2027 ≤ ano) : cargaComIss ano (2/100) = soma ano := by
  rw [carga_com_iss ano h]; grind

/-- **Na cidade de ISS de 5%, não fecha.** Em 2027 a carga é 13,85%, mais que os 12,5% de 2033;
a diferença de 3 pontos é o ISS acima do piso, que a lei não desconta. -/
theorem iss_de_5_em_2027 :
    cargaComIss 2027 (5/100) = 1385/10000 ∧ cargaComIss 2027 (5/100) > soma 2033 ∧
    cargaComIss 2031 (5/100) = 1340/10000 := by
  native_decide

/-- **A lei diz** (EC 132, art. 10, § 1º, II): para os serviços financeiros que não são tarifas de
banco, alíquotas e bases devem manter, "em caráter geral, até o final do quinto ano da entrada em
vigor do regime", a carga dos tributos extintos sobre as operações de crédito.

**Nossa leitura:** o regime entra em 2027 (art. 189, I), então o quinto ano é 2031. A garantia da
Constituição cobre de 2027 a 2031; 2032 e 2033 ficam sem essa âncora, e são justamente os anos em
que a alíquota mais sobe. -/
def ultimoAnoComCargaMantida : Nat := 2027 + 4

theorem depois_da_garantia :
    ultimoAnoComCargaMantida = 2031 ∧ soma 2033 - soma ultimoAnoComCargaMantida = 120/10000 ∧
    soma 2031 - soma 2027 = 45/10000 := by
  native_decide

/-- **A lei diz** (art. 212, § 3º, II, redação da LC 227): as operações do FGTS feitas pelos
agentes financeiros e demais bancos pagam 1% em 2027 e 2028, 1,2% em 2029, 1,4% em 2030, 1,6% em
2031, 1,8% em 2032 e 3% de 2033 em diante. As do agente operador têm alíquota zero (§ 3º, I). -/
def somaFgts (ano : Nat) : Rat :=
  if ano < 2027 then 0
  else if ano ≤ 2028 then 1/100
  else if ano = 2029 then 12/1000
  else if ano = 2030 then 14/1000
  else if ano = 2031 then 16/1000
  else if ano = 2032 then 18/1000
  else 3/100

/-- O FGTS também dá um salto no fim: degraus de 0,2 ponto e, em 2033, 1,2 ponto (seis vezes). A
alíquota triplica de 2027 a 2033. A EC 132 manda manter a carga do FGTS "em caráter específico",
sem o limite de cinco anos; a lei não diz de onde vêm os números. -/
theorem fgts_salta :
    somaFgts 2030 - somaFgts 2029 = 2/1000 ∧ somaFgts 2033 - somaFgts 2032 = 12/1000 ∧
    somaFgts 2033 = 3 * somaFgts 2027 := by
  native_decide

/-- **A lei diz** (art. 189, § 2º; art. 233, § 3º): a soma é dividida entre CBS e IBS na
proporção das alíquotas de referência. Em 2027 e 2028 a referência do IBS é 0,1% (art. 344,
parágrafo único, IV); a da CBS é fixada por resolução do Senado (parâmetro aqui). -/
def parteIbs (somaAno refCbs refIbs : Rat) : Rat := somaAno * (refIbs / (refCbs + refIbs))
def parteCbs (somaAno refCbs refIbs : Rat) : Rat := somaAno * (refCbs / (refCbs + refIbs))

theorem partes_somam (s c i : Rat) (h : c + i ≠ 0) :
    parteCbs s c i + parteIbs s c i = s := by
  simp only [parteCbs, parteIbs]
  rw [← Rat.mul_add, Rat.div_def, Rat.div_def, ← Rat.add_mul, Rat.mul_inv_cancel _ h]
  grind

/-! ## 2. Empréstimo: o banco paga sobre o spread, a empresa credita acima da Selic

**A lei diz:**
- art. 192: a base é a receita da operação (juros e tarifas, sem o principal, § 1º, I) menos a
  despesa de captação (I, sem o principal, § 2º) e as perdas com calote (V), seguindo as regras do
  imposto de renda; despesa administrativa não se deduz (art. 187);
- art. 194: a empresa do regime regular que toma o empréstimo credita, pela mesma alíquota, os
  juros pagos menos o principal e menos a Selic sobre o principal;
- art. 197 (redação da LC 227): não creditam o cooperado de cooperativa que optou pelo art. 271
  (I) e quem toma empréstimo em moeda estrangeira (II);
- quem não é contribuinte (família, nanoempreendedor) não credita nada; quem está no Simples
  também não (`Reforma`, art. 146, § 3º, I, da Constituição). -/

/-- Um empréstimo num período: valores em reais. -/
structure Emprestimo where
  /-- juros e encargos pagos pelo cliente (sem o principal) -/
  juros : Rat
  /-- quanto o banco pagou para captar o dinheiro (sem o principal) -/
  captacao : Rat
  /-- calote dedutível -/
  perdas : Rat
  /-- a Selic sobre o principal no mesmo período (art. 194, II) -/
  selic : Rat

def baseBanco (e : Emprestimo) : Rat := e.juros - e.captacao - e.perdas

/-- O crédito do art. 194. Se os juros ficarem abaixo da Selic (crédito subsidiado), nada. -/
def creditoTomador (t : Rat) (e : Emprestimo) : Rat :=
  if e.juros ≤ e.selic then 0 else t * (e.juros - e.selic)

inductive Tomador where
  | familia
  | simples
  | empresaRegular
  /-- art. 197, I -/
  | cooperadoComOpcao
  /-- art. 197, II -/
  | moedaEstrangeira
  deriving DecidableEq

def credita : Tomador → Bool
  | .empresaRegular => true
  | _ => false

/-- O que fica com o governo depois do crédito de quem tomou o empréstimo. -/
def ficaComOGoverno (t : Rat) (e : Emprestimo) (q : Tomador) : Rat :=
  t * baseBanco e - (if credita q then creditoTomador t e else 0)

/-- **Família: o imposto do spread inteiro fica.** -/
theorem familia_nao_credita (t : Rat) (e : Emprestimo) :
    ficaComOGoverno t e .familia = t * baseBanco e := by
  simp only [ficaComOGoverno, credita]; grind

/-- **Empresa: fica só a alíquota sobre (Selic − captação − calote).** O spread acima da Selic sai
de graça para a empresa. -/
theorem empresa_fica_selic_menos_captacao (t : Rat) (e : Emprestimo) (h : e.selic ≤ e.juros) :
    ficaComOGoverno t e .empresaRegular = t * (e.selic - e.captacao - e.perdas) := by
  simp only [ficaComOGoverno, credita, creditoTomador, baseBanco, ite_true]
  split <;> grind

/-- **Se o banco capta exatamente à Selic e não tem calote, o empréstimo à empresa sai sem
imposto nenhum.** -/
theorem empresa_neutra (t : Rat) (e : Emprestimo) (h : e.selic ≤ e.juros)
    (hc : e.captacao = e.selic) (hp : e.perdas = 0) :
    ficaComOGoverno t e .empresaRegular = 0 := by
  rw [empresa_fica_selic_menos_captacao t e h]; grind

/-- **Achado (nossa leitura): o crédito pode passar do imposto.** O crédito da empresa segue a
Selic, não o custo real do banco. Um banco que capta acima da Selic (CDB a 120% do CDI, por
exemplo) paga menos imposto do que a empresa credita: na conta das duas pontas, o governo devolve
mais do que recebeu. -/
theorem capta_caro_governo_devolve (t : Rat) (e : Emprestimo) (ht : 0 < t)
    (h : e.selic ≤ e.juros) (hc : e.selic < e.captacao) (hp : e.perdas = 0) :
    ficaComOGoverno t e .empresaRegular < 0 := by
  rw [empresa_fica_selic_menos_captacao t e h]
  have : e.selic - e.captacao - e.perdas < 0 := by grind
  have := Rat.mul_lt_mul_of_pos_left this ht
  grind

/-- **O contrário: dinheiro barato (conta corrente, poupança) deixa imposto mesmo no empréstimo à
empresa.** -/
theorem capta_barato_sobra_imposto (t : Rat) (e : Emprestimo) (ht : 0 < t)
    (h : e.selic ≤ e.juros) (hc : e.captacao < e.selic) (hp : e.perdas = 0) :
    0 < ficaComOGoverno t e .empresaRegular := by
  rw [empresa_fica_selic_menos_captacao t e h]
  have : 0 < e.selic - e.captacao - e.perdas := by grind
  have := Rat.mul_lt_mul_of_pos_left this ht
  grind

/-- Empréstimo de R$ 10 mil por um ano (números inventados): R$ 4.000 de juros, o banco paga
R$ 1.500 para captar, a Selic do ano sobre R$ 10 mil é R$ 1.500. -/
def exemplo10mil : Emprestimo := ⟨4000, 1500, 0, 1500⟩

/-- **Com a alíquota de 2033 (12,5%):** a família paga R$ 312,50 de IBS/CBS embutidos no spread;
a empresa do regime regular, zero; a do Simples, os mesmos R$ 312,50. Mais o IOF, que continua
(EC 132, art. 22, não o revoga): para a família, R$ 337,30 (módulo `Iof`). Total da família:
R$ 649,80. -/
theorem emprestimo_10mil_2033 :
    ficaComOGoverno (soma 2033) exemplo10mil .familia = 625/2 ∧
    ficaComOGoverno (soma 2033) exemplo10mil .empresaRegular = 0 ∧
    ficaComOGoverno (soma 2033) exemplo10mil .simples = 625/2 ∧
    ficaComOGoverno (soma 2033) exemplo10mil .familia + Iof.iof Iof.diariaPF [(10000, 365)] =
      6498/10 := by
  native_decide

/-- Se o banco tivesse captado por R$ 1.000 (depósitos baratos), sobrariam R$ 62,50 no empréstimo
à empresa; se tivesse captado por R$ 2.000, o governo devolveria R$ 62,50 a mais do que recebeu. -/
theorem emprestimo_10mil_captacao :
    ficaComOGoverno (soma 2033) ⟨4000, 1000, 0, 1500⟩ .empresaRegular = 125/2 ∧
    ficaComOGoverno (soma 2033) ⟨4000, 2000, 0, 1500⟩ .empresaRegular = -125/2 := by
  native_decide

/-- **Debênture (art. 195).** Na colocação privada, o banco paga sobre (juros − captação) e a
empresa emissora credita acima da Selic. Na oferta pública (§ 1º), o banco exclui da base os
juros acima da Selic e a empresa não credita. **Provado:** as duas formas deixam o mesmo imposto
com o governo. -/
theorem debenture_publica_igual_privada (t juros captacao selic : Rat) (h : selic ≤ juros) :
    let privada := ficaComOGoverno t ⟨juros, captacao, 0, selic⟩ .empresaRegular
    let publica := t * ((juros - (juros - selic)) - captacao)
    privada = publica := by
  simp only
  rw [empresa_fica_selic_menos_captacao t _ h]
  grind

/-! ## 3. Antecipação de recebíveis de cartão × factoring: a mesma operação, duas bases

**A lei diz:**
- art. 219: na antecipação de recebíveis de arranjo de pagamento (o lojista recebe hoje as vendas
  no cartão), a base é o desconto menos a curva de juros futuros do DI pelo prazo (§ 1º), menos
  perdas (§ 2º); a empresa regular credita o desconto acima da mesma curva do DI (§ 5º);
- art. 193: no factoring e na securitização, a base é o desconto menos a despesa *real* de
  captação e as despesas da securitização (§ 1º), menos perdas (§ 2º);
- art. 196: a empresa regular que vende recebíveis ao factoring credita o deságio acima da curva
  do DI. -/

def baseAntecipacao (desconto curvaDI perdas : Rat) : Rat := desconto - curvaDI - perdas

def creditoDesconto (t desconto curvaDI : Rat) : Rat :=
  if desconto ≤ curvaDI then 0 else t * (desconto - curvaDI)

def baseFactoring (desconto captacao despesas perdas : Rat) : Rat :=
  desconto - captacao - despesas - perdas

/-- **Na antecipação de cartão, a base de quem antecipa e o crédito do lojista usam a mesma régua
(o DI): sem calote, para o lojista do regime regular sobra zero.** -/
theorem antecipacao_neutra (t d di : Rat) (h : di ≤ d) :
    t * baseAntecipacao d di 0 - creditoDesconto t d di = 0 := by
  simp only [baseAntecipacao, creditoDesconto]
  split <;> grind

/-- **No factoring, as réguas são diferentes:** a empresa de factoring desconta o custo real, o
cliente credita acima do DI. Sobra a alíquota sobre (DI − captação − despesas), que pode ser
negativa. -/
theorem factoring_sobra (t d cap desp di : Rat) (h : di ≤ d) :
    t * baseFactoring d cap desp 0 - creditoDesconto t d di = t * (di - cap - desp) := by
  simp only [baseFactoring, creditoDesconto]
  split <;> grind

/-- R$ 10 mil em vendas antecipadas por 30 dias, desconto de R$ 200, curva do DI de R$ 120 (números
inventados), alíquota de 2033. Na antecipação de cartão: R$ 10 de imposto; o lojista do regime
regular credita R$ 10, o do Simples e o MEI não. No factoring, com captação de R$ 150 e R$ 20 de
despesas: a empresa de factoring paga R$ 3,75 e o cliente credita R$ 10. -/
theorem recebiveis_10mil :
    soma 2033 * baseAntecipacao 200 120 0 = 10 ∧ creditoDesconto (soma 2033) 200 120 = 10 ∧
    soma 2033 * baseFactoring 200 150 20 0 = 15/4 := by
  native_decide

/-! ## 4. Arranjos de pagamento: a maquininha

**A lei diz** (art. 214, § 3º, redação da LC 227): cada participante (credenciadora, emissor do
cartão, bandeira) paga sobre o que recebe e credita o que pagou aos outros, desde que o imposto
deles tenha sido pago. O lojista do regime regular credita o imposto da taxa de desconto (art.
218). A relação entre o banco e o dono do cartão (anuidade, por exemplo) fica nas regras gerais,
com a alíquota padrão (art. 214, § 2º); os juros do cartão ficam no regime de crédito. -/

/-- Uma venda: taxa de desconto `m` cobrada do lojista; a credenciadora repassa `i` ao emissor
(intercâmbio) e `b` à bandeira. Soma do imposto das três. -/
def arrecadadoArranjo (t m i b : Rat) : Rat :=
  (t * m - t * (i + b)) + t * i + t * b

/-- **Sem cascata dentro do arranjo:** seja qual for a divisão da taxa entre os participantes, o
imposto total é a alíquota sobre a taxa cobrada do lojista. -/
theorem arranjo_sem_cascata (t m i b : Rat) : arrecadadoArranjo t m i b = t * m := by
  simp only [arrecadadoArranjo]; grind

/-- Venda de R$ 100 no cartão com taxa de 3% em 2033: R$ 0,375 de imposto. O lojista do regime
regular recupera; o do Simples e o MEI, não. A anuidade de R$ 400 do cartão de uma família paga a
alíquota padrão: com os 28% ilustrativos, R$ 112, contra R$ 50 se estivesse no regime financeiro. -/
theorem maquininha_e_anuidade :
    arrecadadoArranjo (soma 2033) 3 (17/10) (3/10) = 3/8 ∧
    padraoIlustrativo * 400 = 112 ∧ soma 2033 * 400 = 50 := by
  native_decide

/-- **Programas de pontos (art. 219-A, incluído pela LC 227):** a base do mês é o valor dos pontos
emitidos menos o pago no resgate e o devolvido por pontos não usados; quem compra pontos (o banco
que dá milhas no cartão) não credita. -/
def basePontos (emitidos resgates ressarcidos : Rat) : Rat := emitidos - resgates - ressarcidos

/-- Um mês com mais resgate do que emissão dá base negativa (vai para o art. 301). -/
theorem pontos_pode_ficar_negativo : basePontos 1000000 1200000 0 < 0 := by native_decide

/-! ## 5. Tarifas: banco na regra geral, o resto no regime financeiro

**A lei diz:** as tarifas de serviços que só banco pode prestar (abrir, manter e encerrar conta,
cheque, saque, transferência) vão para as regras gerais, com a alíquota padrão (art. 184; EC 132,
art. 10, § 1º, I). O mesmo para manter conta de pagamento de instituição de pagamento (§ 2º). As
demais tarifas e comissões de crédito, câmbio e títulos ficam no regime financeiro (art. 182,
parágrafo único; art. 198 dá crédito à empresa regular).

**Nossa leitura:** a tarifa de cadastro de um empréstimo não é exclusiva de banco (financeira
também cobra), então fica no regime financeiro. A família paga alíquotas diferentes por duas
tarifas do mesmo banco e não credita nenhuma. -/
theorem duas_tarifas_de_30 :
    padraoIlustrativo * 30 = 42/5 ∧ soma 2033 * 30 = 15/4 := by native_decide

/-! ## 6. Arrendamento mercantil (leasing financeiro)

**A lei diz** (art. 201, I, "c" e "d", e parágrafo único): as parcelas pagam a alíquota financeira;
o valor residual pago na opção de compra paga a alíquota da venda do bem, e essa parte vale no
mínimo o custo de aquisição do bem, "independentemente do montante previsto no contrato" (II); as
duas partes somam tudo o que a arrendadora recebeu (III). A captação e as despesas de arrendamento
só se deduzem "na proporção da participação das receitas obtidas em operações que não gerem
créditos" para o arrendatário (art. 201, II, "a" e "b"); a LC 227 revogou só a alínea "c" (a
provisão para calote). A empresa arrendatária do regime regular credita parcelas e residual (art.
203). -/

/-- A parte tributada como venda: o residual ou o custo do bem, o que for maior. -/
def parteVenda (residual custo : Rat) : Rat := if residual ≤ custo then custo else residual

/-- A dedução do art. 201, II: a captação (e as despesas de arrendamento) vezes a fração da
receita que vem de arrendatários sem crédito (famílias, Simples). -/
def deducaoLeasing (captacao receitaSemCredito receitaTotal : Rat) : Rat :=
  captacao * (receitaSemCredito / receitaTotal)

/-- Arrendadora só com clientes empresas do regime regular não deduz nada; só com famílias, deduz
tudo. -/
theorem deducao_leasing_extremos :
    deducaoLeasing 15000 0 130000 = 0 ∧ deducaoLeasing 15000 130000 130000 = 15000 := by
  native_decide

/-- O imposto do leasing: alíquota da venda sobre `parteVenda`, alíquota financeira sobre o resto
do total recebido, menos a dedução `deducao` do art. 201, II. -/
def impostoLeasing (tVenda tFin total residual custo deducao : Rat) : Rat :=
  tVenda * parteVenda residual custo + tFin * (total - parteVenda residual custo - deducao)

/-- **Residual pequeno não muda o imposto.** Contrato com residual de R$ 1 ou de R$ 1.000 num bem de
R$ 100 mil: o custo inteiro paga a alíquota de venda. O piso do parágrafo único, II, fecha a porta
de jogar valor da venda (alíquota cheia) para as parcelas (alíquota financeira). -/
theorem residual_pequeno_nao_muda (tV tF total r1 r2 custo cap : Rat)
    (h1 : r1 ≤ custo) (h2 : r2 ≤ custo) :
    impostoLeasing tV tF total r1 custo cap = impostoLeasing tV tF total r2 custo cap := by
  simp only [impostoLeasing, parteVenda]
  repeat' split
  all_goals grind

/-- **Para a família, leasing = compra financiada** (nossa leitura). Arrendadora só com famílias
deduz toda a captação (art. 201, II). Se o residual não passa do custo, o leasing paga o mesmo que
comprar o bem (alíquota de venda sobre o custo) com um empréstimo de juros `juros` (alíquota
financeira sobre juros − captação, art. 192). -/
theorem leasing_igual_compra_financiada (tV tF custo juros residual cap : Rat)
    (h : residual ≤ custo) :
    impostoLeasing tV tF (custo + juros) residual custo cap =
      tV * custo + tF * (juros - cap) := by
  simp only [impostoLeasing, parteVenda]
  split <;> grind

/-- **Para a empresa, o leasing sai sem imposto; o empréstimo, não.** Sem dedução (art. 201, II) e
com crédito de tudo o que paga pela mesma alíquota (art. 203), sobra zero. No empréstimo para
comprar o mesmo bem sobraria a alíquota sobre (Selic − captação) (seção 2). -/
theorem leasing_empresa_neutro (tV tF total residual custo : Rat) :
    impostoLeasing tV tF total residual custo 0 -
      (tV * parteVenda residual custo + tF * (total - parteVenda residual custo)) = 0 := by
  simp only [impostoLeasing]; grind

/-- Carro de R$ 100 mil arrendado por uma família, R$ 130 mil recebidos no contrato (residual de
R$ 1.000 incluído), R$ 15 mil de captação; venda a 28% (ilustrativo) e financeiro a 12,5%:
R$ 28.000 + R$ 1.875. Para uma empresa, R$ 28.000 + R$ 3.750, que ela credita inteiros. -/
theorem leasing_carro :
    impostoLeasing padraoIlustrativo (soma 2033) 130000 1000 100000 15000 = 29875 ∧
    impostoLeasing padraoIlustrativo (soma 2033) 130000 1000 100000 0 = 31750 := by
  native_decide

/-! ## 7. Seguros: só a margem das famílias paga

**A lei diz** (art. 223): a base são os prêmios recebidos (I, "a") e parte do rendimento das
reservas (I, "b"), menos as indenizações pagas, **mas só as de segurados que não são do regime
regular** (II, "a"), menos devoluções, corretagem, cosseguro cedido e reservas de seguro
resgatável. A empresa do regime regular credita o imposto sobre o prêmio (§ 1º); a indenização
que recebe não paga imposto nem dá crédito (§ 2º). Resseguro tem alíquota zero (§ 4º).

**Nossa leitura:** a lei fala em indenizações pagas no total, não por apólice; aqui cada apólice
tem o seu sinistro para mostrar de quem vem o imposto. Rendimento das reservas, corretagem e
cosseguro ficam de fora. -/

structure Apolice where
  premio : Rat
  sinistro : Rat
  /-- segurado do regime regular -/
  empresa : Bool

def baseSeguradora : List Apolice → Rat
  | [] => 0
  | a :: as => (if a.empresa then a.premio else a.premio - a.sinistro) + baseSeguradora as

def creditosSegurados (t : Rat) : List Apolice → Rat
  | [] => 0
  | a :: as => (if a.empresa then t * a.premio else 0) + creditosSegurados t as

/-- Prêmio menos sinistro das apólices de famílias (e de quem não está no regime regular). -/
def margemFamilias : List Apolice → Rat
  | [] => 0
  | a :: as => (if a.empresa then 0 else a.premio - a.sinistro) + margemFamilias as

/-- **Provado para qualquer carteira:** o que fica com o governo é a alíquota sobre (prêmio −
sinistro) das famílias. O seguro das empresas sai sem imposto. -/
theorem seguro_so_familias (t : Rat) (as : List Apolice) :
    t * baseSeguradora as - creditosSegurados t as = t * margemFamilias as := by
  induction as with
  | nil => simp only [baseSeguradora, creditosSegurados, margemFamilias]; grind
  | cons a as ih =>
    simp only [baseSeguradora, creditosSegurados, margemFamilias]
    split <;> grind

/-- Seguro de carro de uma família: prêmio de R$ 3.000, R$ 2.100 de sinistros esperados. Em 2033:
R$ 112,50 de IBS/CBS, mais R$ 221,40 de IOF (7,38%, módulo `Iof`) se o decreto do IOF não mudar.

**A lei diz** (ADCT, art. 130, I, "c"; LC 214, art. 350, I, "c"): a CBS deve repor a "redução da
receita" do IOF sobre seguros. **Nossa leitura:** a Constituição prevê que o IOF dos seguros pode
cair (o governo muda a alíquota por decreto) e a CBS cobre a diferença; nenhum texto lido extingue
esse IOF, e o Decreto 6.306 ainda o cobra em 15/12/2026. -/
theorem seguro_carro_familia :
    soma 2033 * baseSeguradora [⟨3000, 2100, false⟩] = 225/2 ∧
    Iof.iofSeguro .outros 3000 = 2214/10 := by
  native_decide

/-- Um ano de enchente: sinistros maiores que prêmios deixam a base negativa (vai para o art.
301). -/
theorem ano_de_enchente : baseSeguradora [⟨3000, 5000, false⟩, ⟨2000, 1000, false⟩] < 0 := by
  native_decide

/-! ## 8. Previdência complementar, fundos e carteira administrada: crédito proibido

**A lei diz:**
- art. 224: na previdência aberta (PGBL) e no VGBL, a base são as contribuições menos a parte que
  vai para as reservas, devoluções, corretagem e benefícios de risco pagos; o rendimento das
  aplicações não entra (§§ 2º a 4º);
- art. 226: "Fica vedado o crédito" na compra de previdência complementar, **mesmo para empresa**;
- art. 26, IX, e § 9º: fundo de pensão fechado (LC 109/2001) não é contribuinte, salvo se
  descumprir o art. 14 do CTN; art. 183, § 1º, XXVI, coloca no regime só as abertas e as
  fechadas que descumprem esses requisitos;
- art. 209: fundo de investimento e cotistas não creditam; art. 211: carteira administrada paga a
  alíquota financeira, "vedado o crédito". -/

inductive Previdencia where
  | aberta
  | fechada
  deriving DecidableEq

/-- Imposto sobre uma contribuição, dado quanto dela vai para a reserva. -/
def impostoPrevidencia (t : Rat) (p : Previdencia) (contribuicao reserva : Rat) : Rat :=
  match p with
  | .aberta => t * (contribuicao - reserva)
  | .fechada => 0

/-- R$ 1.000 de contribuição, R$ 980 para a reserva (taxa de carregamento de 2%), em 2033: no
plano aberto, R$ 2,50; no fundo de pensão fechado, zero. A empresa que paga o plano aberto dos
empregados não credita os R$ 2,50 (art. 226); se pagasse um seguro de vida em grupo, creditaria
tudo (art. 223, § 1º). -/
theorem previdencia_mil :
    impostoPrevidencia (soma 2033) .aberta 1000 980 = 5/2 ∧
    impostoPrevidencia (soma 2033) .fechada 1000 980 = 0 := by
  native_decide

/-! ## 9. Quem credita: a tabela

**A lei diz**, serviço a serviço, se a empresa do regime regular que compra pode creditar. A
família nunca credita: não é contribuinte. -/

structure Servico where
  nome : String
  artigo : String
  empresaCredita : Bool

def servicos : List Servico := [
  ⟨"empréstimo (acima da Selic)", "art. 194", true⟩,
  ⟨"debênture com banco (acima da Selic)", "art. 195", true⟩,
  ⟨"factoring, securitização, desconto (acima do DI)", "art. 196", true⟩,
  ⟨"empréstimo em moeda estrangeira", "art. 197, II", false⟩,
  ⟨"empréstimo de cooperativa que optou pelo art. 271", "art. 197, I", false⟩,
  ⟨"tarifas e comissões de crédito, câmbio e títulos", "art. 198", true⟩,
  ⟨"leasing", "art. 203", true⟩,
  ⟨"administração de consórcio", "art. 205", true⟩,
  ⟨"fundo de investimento (fundo e cotistas)", "art. 209", false⟩,
  ⟨"carteira administrada", "art. 211", false⟩,
  ⟨"maquininha (taxa de desconto)", "art. 218", true⟩,
  ⟨"antecipação de recebíveis de cartão (acima do DI)", "art. 219, § 5º", true⟩,
  ⟨"compra de pontos de programa de fidelidade", "art. 219-A, II", false⟩,
  ⟨"bolsa, registradoras, depositárias", "art. 221", true⟩,
  ⟨"seguro", "art. 223, § 1º", true⟩,
  ⟨"título de capitalização", "art. 225, § 5º", true⟩,
  ⟨"previdência complementar", "art. 226", false⟩,
  ⟨"corretagem de seguro e capitalização", "art. 228, § 2º", true⟩,
  ⟨"ativos virtuais (corretora de cripto)", "art. 230", true⟩
]

/-- 19 serviços na tabela: em 13 a empresa credita, em 6 não. Nos 6, o imposto fica no custo da
empresa e volta a cascata que a reforma promete acabar. -/
theorem contagem_credito :
    servicos.length = 19 ∧ (servicos.filter (·.empresaCredita)).length = 13 ∧
    (servicos.filter (fun s => !s.empresaCredita)).length = 6 := by
  native_decide

/-! ## 10. Base negativa: cinco anos, sem correção (art. 301)

**A lei diz:** a apuração é mensal (art. 300). Se a base do mês for negativa, o valor pode ser
abatido das bases positivas dos meses seguintes, "sem qualquer atualização" (art. 301), em até
5 anos (parágrafo único). No factoring (art. 193, § 3º) e na antecipação de cartão (art. 219,
§ 3º), as perdas que não couberem no mês passam para os meses seguintes, sem prazo escrito.

**Nossa leitura:** as duas regras convivem mal: o art. 301 vale para o regime inteiro e põe prazo;
os arts. 193 e 219 não falam em prazo. Os exemplos mostram as duas contas. -/

/-- Sem prazo: `saldo` é o negativo acumulado. Devolve (base tributada no total, saldo final). -/
def compensa : Rat → List Rat → Rat × Rat
  | c, [] => (0, c)
  | c, b :: bs =>
    if b < 0 then compensa (c - b) bs
    else
      let u := if c ≤ b then c else b
      let r := compensa (c - u) bs
      (b - u + r.1, r.2)

/-- **Provado (sem prazo):** a base tributada no total mais o saldo inicial é igual à soma das
bases mais o que sobrou sem usar. Nada se perde nem se cria: só se adia. -/
theorem compensa_fecha (c : Rat) (bs : List Rat) :
    (compensa c bs).1 + c = bs.sum + (compensa c bs).2 := by
  induction bs generalizing c with
  | nil => simp [compensa]
  | cons b bs ih =>
    simp only [compensa, List.sum_cons]
    split
    · have := ih (c - b); grind
    · split
      · have := ih (c - c); simp only at this ⊢; grind
      · have := ih (c - b); simp only at this ⊢; grind

theorem compensa_saldo_nao_negativo (c : Rat) (hc : 0 ≤ c) (bs : List Rat) :
    0 ≤ (compensa c bs).2 := by
  induction bs generalizing c with
  | nil => simpa [compensa]
  | cons b bs ih =>
    simp only [compensa]
    split
    · exact ih _ (by grind)
    · split
      · exact ih _ (by grind)
      · exact ih _ (by grind)

/-- **Começando do zero, o total tributado nunca é menor que a soma das bases do período.** -/
theorem tributado_ao_menos_a_soma (bs : List Rat) : bs.sum ≤ (compensa 0 bs).1 := by
  have h1 := compensa_fecha 0 bs
  have h2 := compensa_saldo_nao_negativo 0 (by grind) bs
  grind

/-- Com prazo: o saldo é uma lista de (valor, mês em que nasceu), usada do mais antigo para o mais
novo. Devolve (quanto usou, saldo que sobra). -/
def usar : Rat → List (Rat × Nat) → Rat × List (Rat × Nat)
  | _, [] => (0, [])
  | b, (v, m) :: r =>
    if v ≤ b then
      let x := usar (b - v) r
      (v + x.1, x.2)
    else (b, (v - b, m) :: r)

/-- Base tributada no total, mês a mês, com prazo de `prazo` meses para usar cada negativo. -/
def tributadoComPrazo (prazo : Nat) : Nat → List (Rat × Nat) → List Rat → Rat
  | _, _, [] => 0
  | mes, saldo, b :: bs =>
    let vivo := saldo.filter (fun p => decide (mes ≤ p.2 + prazo))
    if b < 0 then tributadoComPrazo prazo (mes + 1) (vivo ++ [(-b, mes)]) bs
    else
      let u := usar b vivo
      (b - u.1) + tributadoComPrazo prazo (mes + 1) u.2 bs

/-- Um mês com R$ 1 milhão de base negativa (uma onda de calote) e depois 100 meses com R$ 10 mil
de base positiva. **Com o prazo de 5 anos (art. 301), só R$ 600 mil são usados: R$ 400 mil de
prejuízo se perdem e pagam imposto. Sem prazo (como nos arts. 193 e 219), tudo seria usado.** -/
theorem onda_de_calote :
    tributadoComPrazo 60 0 [] ((-1000000) :: List.replicate 100 10000) = 400000 ∧
    tributadoComPrazo 1000 0 [] ((-1000000) :: List.replicate 100 10000) = 0 ∧
    (compensa 0 ((-1000000) :: List.replicate 100 10000)).1 = 0 := by
  native_decide

/-- **Sem correção:** com inflação de 0,5% ao mês, R$ 100 de base negativa usados 60 meses depois
valem menos de R$ 75 em dinheiro de hoje. -/
theorem sem_correcao : (100 : Rat) * (200/201) ^ 60 < 75 := by native_decide

/-! ## 11. Exportação e importação

**A lei diz** (art. 232): serviço financeiro prestado a quem mora fora é exportação e é imune.
Mas o banco que também atende o Brasil devolve as deduções na proporção da receita de exportação
(§ 1º). Não é exportação o serviço a empresa lá fora controlada por brasileiro que não é do regime
regular (§ 2º).

Importação (art. 231): mesma alíquota do serviço feito aqui; a base é a receita do fornecedor de
fora vezes um "fator de redução" para uma margem presumida, **a ser previsto no regulamento**
(§ 1º, I; parâmetro aqui). Alíquota zero se o importador é empresa regular com direito a crédito
(§ 1º, II) ou instituição financeira (IV, incluído pela LC 227), salvo o que passar do preço de
mercado entre partes relacionadas (§ 3º). -/

/-- Base de quem tem receita total `r`, deduções totais `d` e fração exportada `s`. -/
def baseComExportacao (r d s : Rat) : Rat := (1 - s) * r - (d - s * d)

/-- **Provado:** a base é a fração doméstica vezes a margem inteira. A dedução não "vaza" da
exportação (imune) para a parte tributada. -/
theorem exportacao_proporcional (r d s : Rat) :
    baseComExportacao r d s = (1 - s) * (r - d) := by
  simp only [baseComExportacao]; grind

/-- Imposto de importação de serviço financeiro, por quem importa. -/
inductive Importador where
  | familia
  | empresaComCredito
  | instituicaoFinanceira
  deriving DecidableEq

def impostoImportacao (t fator receita : Rat) : Importador → Rat
  | .familia => t * (fator * receita)
  | .empresaComCredito => 0
  | .instituicaoFinanceira => 0

/-- Sem o fator do regulamento, não há número: para qualquer fator, a família paga e as empresas
não. -/
theorem importacao_so_familia (t fator receita : Rat) :
    impostoImportacao t fator receita .empresaComCredito = 0 ∧
    impostoImportacao t fator receita .instituicaoFinanceira = 0 ∧
    impostoImportacao t fator receita .familia = t * fator * receita := by
  refine ⟨rfl, rfl, ?_⟩
  simp only [impostoImportacao]; grind

/-! ## 12. Comparação com hoje (PIS/Cofins dos bancos)

**A lei diz** (Lei 10.684/2003, art. 18): a Cofins dos bancos é 4%; e (Lei 9.718/1998, art. 3º,
§ 6º, I) eles deduzem as despesas de intermediação financeira, uma base parecida com o spread do
art. 192. O PIS de 0,65% não foi conferido aqui.

**Nossa leitura:** 10,85% parece o dobro de 4,65%, mas não dá para comparar direto: o PIS/Cofins
é "por dentro" e não dá crédito das compras; o IBS/CBS é "por fora" e o banco credita as compras
(art. 302). A conta que mostrava como os 10,85% mantêm a carga (art. 233, § 1º, com dados de 2022
e 2023 e aprovação do TCU, § 4º) foi revogada pela LC 227, que pôs os números direto na lei. Não
achamos publicada a conta por trás deles. -/

/-- 4,65% "por dentro" equivale a 4,877% "por fora" (conta do módulo `Reforma`). -/
theorem pis_cofins_bancos_por_fora :
    Reforma.equivalentePorFora (465/10000) = 465/9535 ∧
    (465/9535 : Rat) > 48765/1000000 ∧ (465/9535 : Rat) < 48775/1000000 := by
  native_decide

end RegimesFinanceiros
