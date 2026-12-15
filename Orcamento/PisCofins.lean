/-!
# PIS e Cofins

Textos lidos no Planalto em 15/12/2026 (versões compiladas):

- **Lei 9.715/1998, art. 8º, I:** PIS de 0,65% "sobre o faturamento" (regime cumulativo).
- **Lei 9.718/1998:** art. 2º e 3º (a base é o faturamento, a receita bruta); art. 8º (Cofins de
  3%); art. 13 (pode ficar no lucro presumido quem teve receita "igual ou inferior a
  R$ 78.000.000,00" no ano anterior); art. 14 (é obrigada ao lucro real quem passou "superior ao
  limite de R$ 78.000.000,00", e bancos, factoring, empresas com lucro do exterior etc.).
- **Lei 10.637/2002 (PIS não cumulativo):** art. 1º (base: "o total das receitas", sem o ICMS,
  § 3º, XIV); art. 2º (1,65%; § 4º, ZFM: 0,65% na venda a quem está no não cumulativo); art. 3º
  (créditos: revenda, insumos, energia, aluguéis, máquinas; § 1º: o crédito é a alíquota de 1,65%
  "sobre o valor" da compra; § 2º: não dá crédito a mão de obra paga a pessoa física, nem a compra
  não sujeita ao pagamento; § 3º: só compras de pessoa jurídica do país; § 12: compra da ZFM dá
  crédito de 1%); art. 5º (não incide na exportação; o vendedor usa o crédito ou pede de volta em
  dinheiro); art. 8º (quem fica no regime antigo: lucro presumido ou arbitrado, Simples, imunes,
  órgãos públicos e certas receitas).
- **Lei 10.833/2003 (Cofins não cumulativa):** art. 2º (7,6%; § 5º, ZFM: 3% na venda a quem está
  no não cumulativo); art. 3º (créditos, iguais aos do PIS; § 17, III: compra da ZFM dá crédito de
  4,6%); art. 6º (exportação); art. 10 (quem fica no regime antigo, e as receitas que ficam nele
  mesmo no lucro real: telecomunicações, transporte coletivo, hospitais, escolas etc.).
- **Lei 10.147/2000 (monofásico, remédios e cosméticos):** art. 1º (o fabricante e o importador
  pagam 2,1% + 9,9% nos remédios, 2,2% + 10,3% nos cosméticos); art. 2º (a revenda tem alíquota
  zero).
- **Lei 11.033/2004, art. 17:** vender com isenção, alíquota zero ou suspensão "não impedem a
  manutenção, pelo vendedor, dos créditos".
- **Constituição:** art. 195, I, "b", e § 12 (a lei define quem é não cumulativo); art. 239 (PIS);
  ADCT art. 126, II: a partir de 2027 o PIS e a Cofins "serão extintas", trocados pela CBS.

Tudo aqui é sobre empresas privadas. Órgãos públicos pagam PIS de outro jeito (1% sobre as
receitas, Lei 9.715, art. 8º, III) e ficam de fora.
-/

namespace PisCofins

/-! ## As alíquotas -/

/-- PIS + Cofins no regime cumulativo (lucro presumido): 0,65% + 3%. -/
def cum : Rat := 65/10000 + 3/100

/-- PIS + Cofins no regime não cumulativo (lucro real): 1,65% + 7,6%. -/
def nc : Rat := 165/10000 + 76/1000

theorem aliquotas : cum = 365/10000 ∧ nc = 925/10000 := by native_decide

/-! ## Uma empresa sozinha: qual regime pesa menos

No cumulativo, a empresa paga 3,65% de tudo o que vende e não desconta nada. No não cumulativo,
paga 9,25% do que vende e desconta 9,25% do que comprou com direito a crédito (mercadoria para
revender, insumo, energia, aluguel pago a empresa, máquinas). Salário pago a pessoa física não dá
crédito (Lei 10.637, art. 3º, § 2º, I). -/

def devidoCum (receita : Rat) : Rat := cum * receita

/-- Pode dar negativo: é o crédito que sobra e passa para o mês seguinte (art. 3º, § 4º). -/
def devidoNc (receita compras : Rat) : Rat := nc * receita - nc * compras

/-- **O empate.** O não cumulativo pesa menos exatamente quando as compras com crédito passam de
112/185 da receita (60,5%). Dito de outro jeito: quando o que a empresa acrescenta (receita menos
compras com crédito) é menos de 73/185 da receita (39,5%). -/
theorem nc_menor_sse (receita compras : Rat) :
    devidoNc receita compras ≤ devidoCum receita ↔ 112/185 * receita ≤ compras := by
  simp only [devidoNc, devidoCum, nc, cum]
  constructor <;> intro h <;> grind

theorem empate_exato (receita : Rat) :
    devidoNc receita (112/185 * receita) = devidoCum receita := by
  simp only [devidoNc, devidoCum, nc, cum]; grind

/-- O ponto de empate da margem: 3,65 / 9,25 = 73/185, entre 39,45% e 39,46%. -/
theorem margem_empate :
    cum / nc = 73/185 ∧ (73/185 : Rat) > 3945/10000 ∧ (73/185 : Rat) < 3946/10000 := by
  native_decide

/-- Com números (exemplos, não dados reais). Uma loja que vende R$ 1 milhão e comprou R$ 700 mil de
mercadoria: R$ 36.500 no cumulativo, R$ 27.750 no não cumulativo. Um escritório que vende
R$ 1 milhão e só tem R$ 100 mil de compras com crédito (o resto é salário): R$ 36.500 contra
R$ 83.250. -/
theorem exemplos_empresa :
    devidoCum 1000000 = 36500 ∧ devidoNc 1000000 700000 = 27750 ∧
      devidoNc 1000000 100000 = 83250 := by
  native_decide

/-! ## Quem fica em cada regime

A empresa não escolhe o regime do PIS/Cofins direto: ele vem junto com a escolha do imposto de
renda. Lucro real leva ao não cumulativo; lucro presumido ou arbitrado, ao cumulativo (Lei
10.637, art. 8º, II; Lei 10.833, art. 10, II). O Simples paga tudo numa guia só (inciso III). -/

inductive FormaIR where
  | real
  | presumido
  | arbitrado
  | simples
  deriving DecidableEq, Repr

inductive Regime where
  | cumulativo
  | naoCumulativo
  | simples
  deriving DecidableEq, Repr

/-- `excecao`: a receita é de uma das atividades que a lei manda manter no cumulativo mesmo no
lucro real (art. 10 da Lei 10.833: telecomunicações, transporte coletivo, hospitais, escolas e
outras). `imune`: entidade imune a impostos (inciso IV). -/
def regime (forma : FormaIR) (imune excecao : Bool) : Regime :=
  match forma with
  | .simples => .simples
  | .real => if imune || excecao then .cumulativo else .naoCumulativo
  | .presumido => .cumulativo
  | .arbitrado => .cumulativo

/-- Lei 9.718, art. 14, I a VII, resumido: receita do ano anterior acima de R$ 78 milhões, ou uma
das atividades da lista (banco, seguradora, factoring, lucro do exterior, benefício fiscal etc.). -/
def obrigadaAoReal (receitaAnterior : Rat) (atividadeDaLista : Bool) : Bool :=
  decide (receitaAnterior > 78000000) || atividadeDaLista

/-- Lei 9.718, art. 13: pode optar pelo presumido quem teve receita "igual ou inferior" a
R$ 78 milhões. A lista de atividades do art. 14 também impede. -/
def podePresumido (receitaAnterior : Rat) (atividadeDaLista : Bool) : Bool :=
  decide (receitaAnterior ≤ 78000000) && !atividadeDaLista

/-- **Sem buraco e sem sobreposição.** Os arts. 13 e 14 se encaixam: toda empresa ou pode ir ao
presumido ou é obrigada ao real, nunca as duas coisas e nunca nenhuma. Com exatamente
R$ 78 milhões, ainda pode o presumido. -/
theorem treze_e_quatorze (r : Rat) (lista : Bool) :
    podePresumido r lista = !obrigadaAoReal r lista := by
  unfold podePresumido obrigadaAoReal
  cases lista <;> by_cases h : r ≤ 78000000 <;> simp [h] <;> grind

theorem setenta_e_oito_milhoes : podePresumido 78000000 false = true ∧
    obrigadaAoReal (78000000 + 1/100) false = true := by native_decide

/-- Quem passou de R$ 78 milhões não pode ir ao presumido; no lucro real, fora as receitas da
exceção e as imunes, cai no não cumulativo. -/
theorem grande_e_nao_cumulativa (r : Rat) (h : r > 78000000) :
    podePresumido r false = false ∧ regime .real false false = .naoCumulativo := by
  simp [podePresumido, regime]; grind

/-! ## A cadeia: do primeiro vendedor ao consumidor

Cada venda da cadeia tem um vendedor (no cumulativo ou no não cumulativo), um tipo e um preço. O
preço já tem o PIS/Cofins dentro (a base é a receita). -/

inductive Tipo where
  /-- Venda comum, com a alíquota do regime do vendedor. -/
  | normal
  /-- Venda com alíquota zero ou isenção. O comprador não toma crédito (Lei 10.637, art. 3º,
  § 2º, II). O vendedor do não cumulativo mantém o crédito das compras (Lei 11.033, art. 17). -/
  | zero
  /-- Exportação: não incide (Lei 10.637, art. 5º; Lei 10.833, art. 6º). O vendedor do não
  cumulativo usa o crédito ou recebe em dinheiro. -/
  | exportacao
  /-- Monofásico: o fabricante ou importador paga a alíquota `a`, mais alta, por toda a cadeia
  (Lei 10.147, art. 1º: 12% nos remédios, 12,5% nos cosméticos). -/
  | monofasico (a : Rat)
  /-- Revenda de produto monofásico: alíquota zero (Lei 10.147, art. 2º), e quem compra para
  revender não toma crédito (Lei 10.637, art. 3º, I, "b"). -/
  | revendaMonofasico
  /-- Indústria da Zona Franca vendendo a uma empresa do não cumulativo fora dela: paga
  0,65% + 3% (Lei 10.637, art. 2º, § 4º, I, "b"; Lei 10.833, art. 2º, § 5º, I, "b"). -/
  | zfm
  deriving Repr

structure Venda where
  /-- `true`: vendedor no não cumulativo (lucro real); `false`: no cumulativo (presumido). -/
  naoCumulativo : Bool
  tipo : Tipo
  preco : Rat

/-- O PIS/Cofins da nota de venda, antes de descontar o crédito. -/
def cobrado (v : Venda) : Rat :=
  match v.tipo with
  | .normal => (if v.naoCumulativo then nc else cum) * v.preco
  | .monofasico a => a * v.preco
  | .zfm => cum * v.preco
  | _ => 0

/-- Quanto o comprador do não cumulativo desconta por real comprado nessa venda. O crédito é a
alíquota do **comprador** sobre o valor da compra (art. 3º, § 1º): não importa quanto o vendedor
pagou. Compra da ZFM: 1% + 4,6% (Lei 10.637, art. 3º, § 12; Lei 10.833, art. 3º, § 17, III). -/
def taxaCredito : Tipo → Rat
  | .normal => nc
  | .monofasico _ => nc
  | .zfm => 1/100 + 46/1000
  | _ => 0

def ehRevendaMono : Tipo → Bool
  | .revendaMonofasico => true
  | _ => false

/-- O crédito de quem compra. A primeira empresa da cadeia (`none`) comprou de pessoa física, ou
de ninguém, e não credita nada (art. 3º, § 3º). -/
def credito (anterior : Option Venda) (v : Venda) : Rat :=
  match anterior with
  | none => 0
  | some a => if v.naoCumulativo && !ehRevendaMono v.tipo then taxaCredito a.tipo * a.preco else 0

/-- O que a empresa recolhe. Com `ressarce`, o crédito que sobra volta em dinheiro ou abate outros
tributos (art. 5º, §§ 1º e 2º); sem ele, fica parado e a empresa paga zero. -/
def pago (ressarce : Bool) (anterior : Option Venda) (v : Venda) : Rat :=
  if ressarce then cobrado v - credito anterior v else max 0 (cobrado v - credito anterior v)

/-- Tudo o que o governo arrecada de PIS/Cofins na cadeia. -/
def arrecadado (ressarce : Bool) : Option Venda → List Venda → Rat
  | _, [] => 0
  | a, v :: vs => pago ressarce a v + arrecadado ressarce (some v) vs

def ncs (ps : List Rat) : List Venda := ps.map fun p => ⟨true, .normal, p⟩
def cums (ps : List Rat) : List Venda := ps.map fun p => ⟨false, .normal, p⟩

/-- **Sem cascata no não cumulativo.** Numa cadeia só de empresas do lucro real, de qualquer
tamanho e com quaisquer preços, o que o governo arrecada é 9,25% do preço da última venda menos o
crédito da primeira compra. -/
theorem sem_cascata_geral (a : Venda) (p : Rat) (ps : List Rat) :
    arrecadado true (some a) (ncs (ps ++ [p])) = nc * p - taxaCredito a.tipo * a.preco := by
  induction ps generalizing a with
  | nil => simp [ncs, arrecadado, pago, cobrado, credito, ehRevendaMono]; grind
  | cons q qs ih =>
    simp only [ncs, List.cons_append, List.map_cons] at *
    simp only [arrecadado]
    rw [ih]
    have hn : taxaCredito .normal = nc := rfl
    simp [pago, cobrado, credito, ehRevendaMono, hn]
    grind

theorem sem_cascata (p : Rat) (ps : List Rat) :
    arrecadado true none (ncs (ps ++ [p])) = nc * p := by
  cases ps with
  | nil => simp [ncs, arrecadado, pago, cobrado, credito]; grind
  | cons q qs =>
    simp only [ncs, List.cons_append, List.map_cons, arrecadado]
    have h := sem_cascata_geral ⟨true, .normal, q⟩ p qs
    simp only [ncs] at h
    rw [h]
    simp [pago, cobrado, credito, taxaCredito]
    grind

/-- **Cascata no cumulativo.** Numa cadeia só de empresas do presumido, o governo arrecada 3,65%
de **cada** venda: o imposto se soma a cada passo, porque ninguém desconta nada. -/
theorem cascata (a : Option Venda) (ps : List Rat) :
    arrecadado true a (cums ps) = cum * ps.sum := by
  induction ps generalizing a with
  | nil => simp [cums, arrecadado]
  | cons q qs ih =>
    simp only [cums, List.map_cons] at *
    simp only [arrecadado, List.sum_cons]
    rw [ih]
    cases a <;> simp [pago, cobrado, credito] <;> grind

/-- Com números (exemplo): fornecedor vende por R$ 100, a indústria por R$ 300 e a loja por R$ 500.
Todos no presumido: R$ 32,85. Todos no lucro real: R$ 46,25. Em cadeia curta, o não cumulativo
arrecada mais, porque a alíquota é bem maior. -/
theorem exemplo_cadeias :
    arrecadado true none (cums [100, 300, 500]) = 3285/100 ∧
      arrecadado true none (ncs [100, 300, 500]) = 4625/100 := by
  native_decide

/-- Os dois regimes arrecadam o mesmo numa cadeia quando 3,65% da soma de todas as vendas é igual
a 9,25% da última. Com a última venda de R$ 500, a soma de todas tem de chegar a R$ 1.267,12
(185/73 × 500). -/
theorem cadeias_empatam (p : Rat) (ps : List Rat) :
    arrecadado true none (cums (ps ++ [p])) = arrecadado true none (ncs (ps ++ [p])) ↔
      (ps ++ [p]).sum = 185/73 * p := by
  rw [cascata, sem_cascata]
  simp only [cum, nc]
  constructor <;> intro h <;> grind

/-! ### Misturando os regimes -/

/-- **O crédito não depende de quanto o vendedor pagou.** Comprar de uma empresa do presumido (que
pagou 3,65%) dá o mesmo crédito de 9,25% que comprar de uma do lucro real. -/
theorem credito_nao_olha_o_vendedor (p : Rat) (v : Venda) :
    credito (some ⟨false, .normal, p⟩) v = credito (some ⟨true, .normal, p⟩) v := rfl

/-- **Presumido vende ao lucro real.** O fornecedor pagou 3,65%, mas o comprador desconta 9,25%. A
cadeia arrecada 9,25% da venda final **menos** 5,6% da primeira venda: menos do que se todos
estivessem no lucro real. -/
theorem presumido_vende_ao_real (p1 p2 : Rat) :
    arrecadado true none [⟨false, .normal, p1⟩, ⟨true, .normal, p2⟩] = nc * p2 - 56/1000 * p1 := by
  simp [arrecadado, pago, cobrado, credito, ehRevendaMono, taxaCredito, nc, cum]; grind

/-- **Lucro real vende ao presumido.** O comprador não desconta nada: a cadeia arrecada 9,25% da
primeira venda **mais** 3,65% da segunda. Cascata. -/
theorem real_vende_ao_presumido (p1 p2 : Rat) :
    arrecadado true none [⟨true, .normal, p1⟩, ⟨false, .normal, p2⟩] = nc * p1 + cum * p2 := by
  simp [arrecadado, pago, cobrado, credito]; grind

/-! ### Alíquota zero, isenção e exportação -/

/-- **Alíquota zero no meio, com o crédito aproveitado.** A empresa de alíquota zero recebe de
volta o que pagou nas compras, e a seguinte paga 9,25% sem crédito: no fim, o mesmo que sem a
alíquota zero. -/
theorem zero_no_meio (p1 p2 p3 : Rat) :
    arrecadado true none [⟨true, .normal, p1⟩, ⟨true, .zero, p2⟩, ⟨true, .normal, p3⟩] =
      nc * p3 := by
  simp [arrecadado, pago, cobrado, credito, ehRevendaMono, taxaCredito]; grind

/-- **Alíquota zero no meio, com o crédito parado.** Se a empresa de alíquota zero não tem como
usar o crédito (não tem outras vendas tributadas e não consegue ressarcimento), o imposto das
etapas de antes fica preso no preço, e a seguinte paga a alíquota cheia sobre tudo: cascata. -/
theorem zero_no_meio_credito_parado (p1 p2 p3 : Rat) (h1 : 0 ≤ p1) (h3 : 0 ≤ p3) :
    arrecadado false none [⟨true, .normal, p1⟩, ⟨true, .zero, p2⟩, ⟨true, .normal, p3⟩] =
      nc * p1 + nc * p3 := by
  simp [arrecadado, pago, cobrado, credito, ehRevendaMono, taxaCredito, nc]
  grind

/-- **Alíquota zero na venda ao consumidor.** Se o crédito volta, o produto sai sem nenhum
PIS/Cofins. Se não volta, fica o da etapa anterior. (Supondo que cada empresa vende por mais do
que comprou, para nenhuma ter crédito sobrando antes da última.) -/
theorem zero_no_fim (p1 p2 p3 : Rat) (h1 : 0 ≤ p1) (h12 : p1 ≤ p2) :
    arrecadado true none [⟨true, .normal, p1⟩, ⟨true, .normal, p2⟩, ⟨true, .zero, p3⟩] = 0 ∧
      arrecadado false none [⟨true, .normal, p1⟩, ⟨true, .normal, p2⟩, ⟨true, .zero, p3⟩] =
        nc * p2 := by
  simp [arrecadado, pago, cobrado, credito, ehRevendaMono, taxaCredito, nc]
  grind

/-- **Exportação.** O exportador do lucro real recebe de volta o crédito: o produto sai do país
sem PIS/Cofins nenhum. O exportador do presumido não tem crédito: sai com 3,65% de cada venda de
antes dentro do preço. -/
theorem exportacao (p1 p2 p3 : Rat) :
    arrecadado true none [⟨true, .normal, p1⟩, ⟨true, .normal, p2⟩, ⟨true, .exportacao, p3⟩] = 0 ∧
      arrecadado true none [⟨false, .normal, p1⟩, ⟨false, .normal, p2⟩, ⟨false, .exportacao, p3⟩] =
        cum * (p1 + p2) := by
  simp [arrecadado, pago, cobrado, credito, ehRevendaMono, taxaCredito]
  grind

/-! ### Monofásico -/

/-- Remédios (Lei 10.147, art. 1º, I, "a"): 2,1% + 9,9% no fabricante. -/
def remedio : Rat := 21/1000 + 99/1000

theorem remedio_12 : remedio = 12/100 := by native_decide

/-- **Monofásico: paga só o fabricante.** Distribuidora e farmácia não pagam nem creditam. A cadeia
arrecada a alíquota do fabricante sobre o preço dele, menos o crédito dos insumos dele. -/
theorem monofasico (a p0 p1 p2 p3 : Rat) :
    arrecadado true none [⟨true, .normal, p0⟩, ⟨true, .monofasico a, p1⟩,
      ⟨true, .revendaMonofasico, p2⟩, ⟨false, .revendaMonofasico, p3⟩] = a * p1 := by
  simp [arrecadado, pago, cobrado, credito, ehRevendaMono, taxaCredito]; grind

/-- **Quando o monofásico arrecada mais.** Compare 12% sobre o preço de fábrica com 9,25% sobre o
preço da farmácia (como seria numa cadeia toda no lucro real). O monofásico arrecada mais ou igual
se o preço da farmácia for até 48/37 do preço de fábrica, ou seja, até 29,7% acima. Margem maior
que isso entre fábrica e consumidor, e o monofásico arrecada menos. -/
theorem monofasico_compara (pFab pFinal : Rat) :
    nc * pFinal ≤ remedio * pFab ↔ pFinal ≤ 48/37 * pFab := by
  simp only [nc, remedio]
  constructor <;> intro h <;> grind

/-! ### Zona Franca de Manaus -/

/-- **Na venda da ZFM, o comprador desconta mais do que a ZFM pagou.** A indústria da ZFM paga
3,65%; a empresa de fora, no lucro real, credita 5,6%. Nessa etapa o governo arrecada −1,95% do
preço: devolve mais do que recebe. -/
theorem zfm_credito_maior (p1 p2 : Rat) :
    arrecadado true none [⟨true, .zfm, p1⟩, ⟨true, .normal, p2⟩] = nc * p2 - 195/10000 * p1 := by
  simp [arrecadado, pago, cobrado, credito, ehRevendaMono, taxaCredito, nc, cum]; grind

/-! ## O fim em 2027

A Constituição (ADCT art. 126, II) diz que, a partir de 2027, a Cofins e o PIS "serão extintas",
"desde que instituída" a CBS. A CBS foi instituída pela LC 214/2025. Em 2026 já se cobra 0,9% de
CBS de teste, que se compensa com o PIS/Cofins (ADCT art. 125, § 1º; ver `Reforma.teste_2026`). -/

def existe (ano : Nat) : Bool := decide (ano ≤ 2026)

theorem acaba_em_2027 : existe 2026 = true ∧ existe 2027 = false := by native_decide

end PisCofins
