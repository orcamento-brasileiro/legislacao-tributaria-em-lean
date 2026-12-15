import Legislacao.Reforma

/-!
# Reforma tributária: o regime específico dos imóveis

Textos lidos em 15/12/2026, na Lei Complementar 214/2025 compilada pelo Planalto (com a
LC 227/2026; o texto riscado no site foi descartado e valem as redações "dada pela LC 227"):

- Livro I, Título V, Capítulo V, "Dos bens imóveis", arts. 251 a 270, inteiros: quem é
  contribuinte (art. 251), o que é tributado (art. 252), aluguel por temporada (art. 253),
  momento (art. 254), base (arts. 255 e 256), redutor de ajuste (arts. 257 e 258), redutor social
  (arts. 259 e 260), alíquota (art. 261), incorporação e loteamento (art. 262), quem paga
  (arts. 263 e 264), cadastro (arts. 265 a 270).
- Capítulo X do mesmo Título, "Disposições comuns aos regimes específicos", arts. 300 a 307.
- Livro III, Título III, Capítulo IV, a transição dos imóveis, arts. 485 a 490.
- Para conferir remissões: art. 4º, §§ 4º a 6º; art. 12, § 1º; art. 57, § 4º (revogado pela
  LC 227); art. 200; arts. 275 a 283 (bares, restaurantes e hotelaria).

Não foi lido o regulamento (Decreto 12.955/2026, citado no cabeçalho do texto compilado). Os
valores em reais da lei (R$ 240 mil, R$ 100 mil, R$ 30 mil, R$ 600) são corrigidos todo mês pelo
IPCA desde a publicação (arts. 251, § 5º; 259, § 3º; 260, parágrafo único). Aqui eles entram como
**parâmetros**, com o valor de janeiro de 2025; não achamos ato oficial com o valor corrigido.

A alíquota padrão do IBS mais a CBS ainda não foi fixada. Nos exemplos usamos 28%, número
**ilustrativo** (o mesmo do módulo `Reforma`), e nos teoremas gerais ela é uma letra `t`.

Três vozes, como no resto da pasta: **a lei diz** (texto), **o órgão diz** (Receita, Comitê
Gestor; nada lido aqui, só o que a lei manda o regulamento fazer) e **nossa leitura** (onde o
texto deixa escolha e nós escolhemos).
-/

namespace RegimesImoveis

/-- Parte positiva: `pos x = max 0 x`. -/
def pos (x : Rat) : Rat := if x ≤ 0 then 0 else x

/-- O menor de dois números. -/
def menor (a b : Rat) : Rat := if a ≤ b then a else b

theorem pos_nonneg (x : Rat) : 0 ≤ pos x := by
  unfold pos; split <;> grind

/-- Alíquota padrão ilustrativa (IBS + CBS): 28%. Não é oficial. -/
def t28 : Rat := 28 / 100

/-! # 1. Quem é contribuinte (art. 251)

**A lei diz.** Empresa no regime regular sempre entra (art. 251, caput). Pessoa física entra só
nos casos do § 1º, olhando o ano anterior:

- aluguel: receita **acima de R$ 240 mil** no ano **e** **mais de 3** imóveis distintos (inciso I);
- venda: **mais de 3** imóveis vendidos (inciso II), contando só os que estavam há **menos de
  5 anos** no patrimônio (§ 3º); herança, doação e meação contam desde a compra pelo antigo dono
  (§ 4º);
- venda de **mais de 1** imóvel construído pela própria pessoa nos 5 anos anteriores (inciso III).

E no próprio ano (§ 2º): as vendas que passarem desses limites, e o aluguel que passar de 20% acima
de R$ 240 mil (R$ 288 mil). -/

/-- R$ 240 mil por ano de aluguel (art. 251, § 1º, I, a), em valores de janeiro de 2025.
**Parâmetro**: corrigido todo mês pelo IPCA (§ 5º); o valor corrigido não foi verificado. -/
def limite2025 : Rat := 240000

/-- O que a pessoa fez no ano anterior. -/
structure AnoAnterior where
  receitaAluguel : Rat
  imoveisAlugados : Nat
  /-- Imóveis vendidos que estavam há menos de 5 anos com ela (ou com quem deixou de herança). -/
  vendasRecentes : Nat
  /-- Imóveis que ela mesma construiu nos 5 anos antes da venda, e vendeu. -/
  construidosVendidos : Nat

/-- Art. 251, § 1º, I: as duas condições juntas ("e"). -/
def contribuinteNoAluguel (lim : Rat) (a : AnoAnterior) : Bool :=
  decide (lim < a.receitaAluguel) && decide (3 < a.imoveisAlugados)

/-- Art. 251, § 1º, II e III. -/
def contribuinteNaVenda (a : AnoAnterior) : Bool :=
  decide (3 < a.vendasRecentes) || decide (1 < a.construidosVendidos)

/-- **Com até 3 imóveis alugados, nunca**, seja qual for o aluguel. Três salas comerciais de
R$ 30 mil por mês (R$ 1,08 milhão no ano) não fazem de ninguém contribuinte pelo § 1º. -/
theorem ate_tres_imoveis_nunca (lim : Rat) (a : AnoAnterior) (h : a.imoveisAlugados ≤ 3) :
    contribuinteNoAluguel lim a = false := by
  simp [contribuinteNoAluguel]; intro; omega

/-- **Com até R$ 240 mil de aluguel no ano, nunca**, seja qual for o número de imóveis. -/
theorem ate_o_limite_nunca (lim : Rat) (a : AnoAnterior) (h : a.receitaAluguel ≤ lim) :
    contribuinteNoAluguel lim a = false := by
  have : ¬ lim < a.receitaAluguel := by grind
  simp [contribuinteNoAluguel, this]

/-- Receita de um ano com `n` imóveis alugados pelo mesmo valor mensal. -/
def receitaAnual (n : Nat) (aluguel : Rat) : Rat := n * 12 * aluguel

/-- **O degrau do quarto imóvel**: com R$ 300 mil no ano, quem tem 3 imóveis fica de fora; com 4,
entra. -/
theorem degrau_quarto_imovel :
    contribuinteNoAluguel limite2025 ⟨300000, 3, 0, 0⟩ = false ∧
      contribuinteNoAluguel limite2025 ⟨300000, 4, 0, 0⟩ = true := by
  native_decide

/-- O § 2º, II (o mesmo ano) fala só da receita: "em valor que exceda em 20%" o limite. Ele não
repete a condição de mais de 3 imóveis. Duas leituras. -/
inductive Leitura where
  /-- Basta passar de R$ 288 mil no ano, com qualquer número de imóveis. -/
  | soReceita
  /-- Vale também a condição de mais de 3 imóveis do § 1º, I, b. -/
  | receitaEQuantidade
  deriving DecidableEq, Repr

def contribuinteNoProprioAno (l : Leitura) (lim receitaAno : Rat) (imoveis : Nat) : Bool :=
  match l with
  | .soReceita => decide (6 / 5 * lim < receitaAno)
  | .receitaEQuantidade => decide (6 / 5 * lim < receitaAno) && decide (3 < imoveis)

/-- As leituras dão respostas diferentes para quem tem 3 imóveis caros: R$ 300 mil no ano.
Pela letra do § 2º, contribuinte no próprio ano; pela outra, nunca (e pelo § 1º também nunca,
como mostra `ate_tres_imoveis_nunca`). -/
theorem leituras_tres_imoveis_caros :
    contribuinteNoProprioAno .soReceita limite2025 300000 3 = true ∧
      contribuinteNoProprioAno .receitaEQuantidade limite2025 300000 3 = false := by
  native_decide

/-- Art. 251, §§ 3º e 4º: só conta para o limite de vendas o imóvel que estava há menos de 5
anos no patrimônio. Para herança e doação, os anos contam desde a compra pelo antigo dono. -/
def contaParaLimite (anosDesdeACompra : Nat) : Bool := decide (anosDesdeACompra < 5)

def vendasRecentes (anos : List Nat) : Nat := (anos.filter contaParaLimite).length

/-- **Herança não conta.** Quem herda 10 apartamentos que o pai comprou há 10 anos pode vender os
10 no mesmo ano sem virar contribuinte. Quem comprou 4 apartamentos há 2 anos e vende os 4, vira. -/
theorem heranca_antiga_nao_conta :
    contribuinteNaVenda ⟨0, 0, vendasRecentes (List.replicate 10 10), 0⟩ = false ∧
      contribuinteNaVenda ⟨0, 0, vendasRecentes [2, 2, 2, 2], 0⟩ = true := by
  native_decide

/-- Art. 251, § 2º, I: no próprio ano, são tributadas só as vendas "que exceda[m] os limites":
das `n` vendas recentes, as que passam de 3. -/
def vendasTributadasNoAno (n : Nat) : Nat := n - 3

theorem quarta_venda_paga :
    vendasTributadasNoAno 3 = 0 ∧ vendasTributadasNoAno 4 = 1 ∧ vendasTributadasNoAno 6 = 3 := by
  native_decide

/-! ## Uma remissão que ficou para trás

**A lei diz.** O art. 252, § 7º, manda aplicar "o disposto no § 4º do art. 57" ao imóvel da pessoa
física contribuinte que não tem a ver com a atividade dela (a casa onde mora, por exemplo). A
LC 227/2026 revogou esse § 4º do art. 57 e pôs a regra no art. 4º, § 6º ("sujeitam-se às mesmas
regras aplicáveis aos não contribuintes"); tirou a remissão do art. 4º, § 4º, mas não a do
art. 252, § 7º, e ainda reescreveu o § 8º para apontar para o § 7º.

**Nossa leitura.** O efeito continua o mesmo pelo art. 4º, § 6º: a casa própria do locador
contribuinte, vendida, segue a regra de quem não é contribuinte (não paga). Mas o § 7º aponta para
um texto que não existe mais. -/

/-! # 2. Aluguel (arts. 253, 255, 260 e 261)

**A lei diz.** A base é o aluguel, sem IPTU, taxas e condomínio (art. 255, § 2º). No aluguel
**residencial**, tira-se um redutor social de **R$ 600 por mês por imóvel**, até zerar a base,
nunca abaixo de zero (art. 260, com o "por mês" posto pela LC 227). A alíquota é reduzida em
**70%** (art. 261, parágrafo único): paga-se 30% da alíquota padrão. Aluguel por **até 90 dias**
(temporada) segue a hotelaria (art. 253): redução de **40%** (art. 281), sem redutor social. -/

/-- R$ 600 por mês por imóvel (art. 260), em valores de janeiro de 2025. **Parâmetro**: corrigido
pelo IPCA (parágrafo único); o valor corrigido não foi verificado. -/
def redutorAluguel2025 : Rat := 600

def baseAluguel (red aluguel : Rat) (residencial : Bool) : Rat :=
  if residencial then pos (aluguel - red) else aluguel

/-- O imposto de um mês de aluguel de um imóvel, para quem é contribuinte. -/
def impostoAluguel (t red aluguel : Rat) (residencial : Bool) : Rat :=
  3 / 10 * t * baseAluguel red aluguel residencial

/-- Aluguel por até 90 dias: regra da hotelaria, 60% da alíquota sobre o valor todo. -/
def impostoTemporada (t aluguel : Rat) : Rat := 6 / 10 * t * aluguel

/-- **Aluguel residencial até R$ 600 não paga nada**, mesmo de contribuinte. -/
theorem aluguel_ate_600_zero (t red aluguel : Rat) (h : aluguel ≤ red) :
    impostoAluguel t red aluguel true = 0 := by
  have : aluguel - red ≤ 0 := by grind
  simp [impostoAluguel, baseAluguel, pos, this]

/-- A base do aluguel nunca é negativa (com aluguel e redutor não negativos). -/
theorem baseAluguel_nonneg (red aluguel : Rat) (r : Bool) (ha : 0 ≤ aluguel) :
    0 ≤ baseAluguel red aluguel r := by
  cases r <;> simp [baseAluguel, pos_nonneg, ha]

theorem baseAluguel_le (red aluguel : Rat) (r : Bool) (ha : 0 ≤ aluguel) (hr : 0 ≤ red) :
    baseAluguel red aluguel r ≤ aluguel := by
  cases r <;> simp only [baseAluguel, pos] <;> (try split) <;> grind

/-- **Teto: 30% da alíquota padrão.** Com 28%, nenhum aluguel paga mais que 8,4% do valor. -/
theorem aluguel_no_maximo_30_por_cento (t red aluguel : Rat) (r : Bool) (ht : 0 ≤ t)
    (ha : 0 ≤ aluguel) (hr : 0 ≤ red) :
    impostoAluguel t red aluguel r ≤ 3 / 10 * t * aluguel := by
  unfold impostoAluguel
  exact Rat.mul_le_mul_of_nonneg_left (baseAluguel_le red aluguel r ha hr) (by grind)

/-- **Temporada paga pelo menos o dobro** do aluguel comum de mesmo valor (60% da alíquota contra
no máximo 30%, e sem o redutor de R$ 600). -/
theorem temporada_pelo_menos_o_dobro (t red aluguel : Rat) (r : Bool) (ht : 0 ≤ t)
    (ha : 0 ≤ aluguel) (hr : 0 ≤ red) :
    2 * impostoAluguel t red aluguel r ≤ impostoTemporada t aluguel := by
  have h := Rat.mul_le_mul_of_nonneg_left (baseAluguel_le red aluguel r ha hr)
    (by grind : (0 : Rat) ≤ 6 / 10 * t)
  unfold impostoAluguel impostoTemporada
  grind

/-- Com 28%: aluguel de R$ 2.000 paga R$ 117,60 (5,88%); de R$ 10.000, R$ 789,60 (7,9%); de
R$ 600, nada. Por temporada, R$ 3.000 pagam R$ 504; o mesmo valor em contrato comum, R$ 201,60.
Sala comercial de R$ 10.000 (sem redutor social): R$ 840. -/
theorem exemplos_aluguel :
    impostoAluguel t28 redutorAluguel2025 2000 true = 11760 / 100 ∧
      impostoAluguel t28 redutorAluguel2025 10000 true = 78960 / 100 ∧
      impostoAluguel t28 redutorAluguel2025 600 true = 0 ∧
      impostoTemporada t28 3000 = 504 ∧
      impostoAluguel t28 redutorAluguel2025 3000 true = 20160 / 100 ∧
      impostoAluguel t28 redutorAluguel2025 10000 false = 840 := by
  native_decide

/-- **O degrau de R$ 1.** Dez apartamentos de R$ 2.000 dão R$ 240.000 no ano: não é contribuinte.
Um real a mais no ano (R$ 240.001) e, no ano seguinte, com os mesmos aluguéis, paga R$ 14.112. -/
theorem degrau_um_real :
    contribuinteNoAluguel limite2025 ⟨receitaAnual 10 2000, 10, 0, 0⟩ = false ∧
      contribuinteNoAluguel limite2025 ⟨receitaAnual 10 2000 + 1, 10, 0, 0⟩ = true ∧
      10 * 12 * impostoAluguel t28 redutorAluguel2025 2000 true = 14112 := by
  native_decide

/-- **Dividir com a família.** Seis apartamentos que rendem R$ 300 mil no ano: no nome de uma
pessoa, contribuinte; três no nome de cada cônjuge (R$ 150 mil cada), nenhum dos dois. Com os
seis em condomínio meio a meio (art. 263, § 3º), cada um tem R$ 150 mil de receita e também fica
de fora. -/
theorem dividir_com_a_familia :
    contribuinteNoAluguel limite2025 ⟨300000, 6, 0, 0⟩ = true ∧
      contribuinteNoAluguel limite2025 ⟨150000, 3, 0, 0⟩ = false ∧
      contribuinteNoAluguel limite2025 ⟨150000, 6, 0, 0⟩ = false := by
  native_decide

/-- Art. 263, § 3º: na copropriedade, o imposto cai só sobre a parte de quem é contribuinte. -/
def impostoCoproprietario (parte imposto : Rat) (contribuinte : Bool) : Rat :=
  if contribuinte then parte * imposto else 0

theorem coproprietario_meio : impostoCoproprietario (1 / 2) 840 true = 420 ∧
    impostoCoproprietario (1 / 2) 840 false = 0 := by
  native_decide

/-! # 3. Venda (arts. 257 a 259, 261 e 262)

**A lei diz.** A base é o preço (art. 255, I), menos o **redutor de ajuste** (o que o imóvel
custou, corrigido pelo IPCA, mais ITBI, laudêmio e contrapartidas urbanísticas; arts. 257 e 258)
e, no imóvel **residencial novo** ou **lote residencial**, menos o **redutor social** de
R$ 100 mil ou R$ 30 mil, uma vez por imóvel, "até o limite do valor da base de cálculo, após a
dedução do redutor de ajuste" (art. 259). A alíquota é reduzida em 50% (art. 261). Quem constrói
toma crédito do que comprou (art. 302) e, se o crédito passar do débito, pede o dinheiro de volta
(art. 262, § 3º).

**Nossa leitura.** A lei não diz o que acontece se o redutor de ajuste passar do preço (venda com
prejuízo). O art. 301, que deixa levar base negativa para os meses seguintes, vale só para
serviços financeiros, planos de saúde e loterias (Capítulos II a IV), não para imóveis. Lemos que
a base fica em zero e a sobra se perde. -/

inductive Tipo where
  | residencialNovo
  | loteResidencial
  | outro
  deriving DecidableEq, Repr

/-- R$ 100 mil e R$ 30 mil (art. 259), em valores de janeiro de 2025. **Parâmetros**: corrigidos
pelo IPCA (§ 3º); o valor corrigido não foi verificado. -/
def redutorNovo2025 : Rat := 100000
def redutorLote2025 : Rat := 30000

def redutorSocial (rNovo rLote : Rat) : Tipo → Rat
  | .residencialNovo => rNovo
  | .loteResidencial => rLote
  | .outro => 0

/-- A base, na ordem do art. 259: primeiro o redutor de ajuste (base nunca negativa, nossa
leitura), depois o social, só até zerar o que sobrou. -/
def baseVenda (social preco ajuste : Rat) : Rat :=
  pos (preco - ajuste) - menor social (pos (preco - ajuste))

def impostoVenda (t social preco ajuste : Rat) : Rat :=
  1 / 2 * t * baseVenda social preco ajuste

/-- A base é o que sobra do preço depois dos dois redutores, ou zero. -/
theorem baseVenda_eq (social preco ajuste : Rat) (h : 0 ≤ social) :
    baseVenda social preco ajuste = pos (preco - ajuste - social) := by
  simp only [baseVenda, pos, menor]
  repeat' split
  all_goals grind

theorem baseVenda_nonneg (social preco ajuste : Rat) (h : 0 ≤ social) :
    0 ≤ baseVenda social preco ajuste := by
  rw [baseVenda_eq _ _ _ h]; exact pos_nonneg _

/-- **Venda com prejuízo: base zero**, e o que sobra dos redutores não vai para lugar nenhum. -/
theorem prejuizo_some (social preco ajuste : Rat) (h : preco ≤ ajuste) (hs : 0 ≤ social) :
    baseVenda social preco ajuste = 0 := by
  rw [baseVenda_eq _ _ _ hs]; simp only [pos]; split <;> grind

/-- **Imóvel novo cuja margem sobre o terreno é de até R$ 100 mil não paga nada.** -/
theorem novo_barato_zero (preco ajuste : Rat) (h : preco - ajuste ≤ redutorNovo2025) :
    impostoVenda t28 redutorNovo2025 preco ajuste = 0 := by
  have hs : (0 : Rat) ≤ redutorNovo2025 := by native_decide
  have : baseVenda redutorNovo2025 preco ajuste = 0 := by
    rw [baseVenda_eq _ _ _ hs]; simp only [pos]; split <;> grind
  simp [impostoVenda, this]

/-- Quanto maior o redutor de ajuste, menor a base. -/
theorem mais_ajuste_menos_base (social preco a1 a2 : Rat) (hs : 0 ≤ social) (h : a1 ≤ a2) :
    baseVenda social preco a2 ≤ baseVenda social preco a1 := by
  rw [baseVenda_eq _ _ _ hs, baseVenda_eq _ _ _ hs]
  simp only [pos]; repeat' split
  all_goals grind

/-- **O ITBI vira desconto no IBS/CBS** (art. 258, § 6º, I): cada R$ 1 de ITBI pago na compra
entra no redutor de ajuste e tira `t/2` do imposto da venda (enquanto a base for positiva). -/
theorem itbi_vira_desconto (t social preco ajuste itbi : Rat) (hs : 0 ≤ social)
    (h : 0 ≤ preco - ajuste - itbi - social) (hi : 0 ≤ itbi) :
    impostoVenda t social preco (ajuste + itbi) = impostoVenda t social preco ajuste - 1 / 2 * t * itbi := by
  unfold impostoVenda
  rw [baseVenda_eq _ _ _ hs, baseVenda_eq _ _ _ hs]
  have h1 : pos (preco - (ajuste + itbi) - social) = preco - ajuste - itbi - social := by
    simp only [pos]; split <;> grind
  have h2 : pos (preco - ajuste - social) = preco - ajuste - social := by
    simp only [pos]; split <;> grind
  rw [h1, h2]; grind

/-- **Novo × usado, do mesmo contribuinte, mesmo preço e mesmo custo**: o novo nunca paga mais, e a
diferença é no máximo metade da alíquota sobre R$ 100 mil (R$ 14 mil com 28%). Usado vendido por
pessoa física que não é contribuinte não paga IBS/CBS nenhum. -/
theorem novo_nunca_paga_mais (t s preco ajuste : Rat) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    impostoVenda t s preco ajuste ≤ impostoVenda t 0 preco ajuste := by
  unfold impostoVenda
  apply Rat.mul_le_mul_of_nonneg_left _ (by grind)
  rw [baseVenda_eq _ _ _ hs, baseVenda_eq _ _ _ (by grind)]
  simp only [pos]; repeat' split
  all_goals grind

theorem diferenca_novo_usado (t s preco ajuste : Rat) (ht : 0 ≤ t) (hs : 0 ≤ s) :
    impostoVenda t 0 preco ajuste - impostoVenda t s preco ajuste ≤ 1 / 2 * t * s := by
  unfold impostoVenda
  have hb : baseVenda 0 preco ajuste - baseVenda s preco ajuste ≤ s := by
    rw [baseVenda_eq _ _ _ hs, baseVenda_eq _ _ _ (by grind)]
    simp only [pos]; repeat' split
    all_goals grind
  have := Rat.mul_le_mul_of_nonneg_left hb (by grind : (0 : Rat) ≤ 1 / 2 * t)
  grind

/-! ## Quem constrói e vende: a cadeia inteira -/

/-- O que a incorporadora recolhe: o imposto da venda (terreno como redutor de ajuste) menos o
crédito dos materiais, comprados com a alíquota cheia. Negativo quer dizer que o governo devolve
(art. 262, § 3º). -/
def saldoIncorporadora (t social preco terreno materiais : Rat) : Rat :=
  impostoVenda t social preco terreno - t * materiais

/-- O que o governo recebe na cadeia: o fornecedor de materiais mais a incorporadora. -/
def cadeiaNova (t social preco terreno materiais : Rat) : Rat :=
  t * materiais + saldoIncorporadora t social preco terreno materiais

/-- **Sem cascata:** o governo fica com metade da alíquota sobre preço − terreno − redutor social,
qualquer que seja o custo de material. -/
theorem cadeia_nova_eq (t social preco terreno materiais : Rat) :
    cadeiaNova t social preco terreno materiais = impostoVenda t social preco terreno := by
  unfold cadeiaNova saldoIncorporadora; grind

/-- **Imóvel novo nunca paga mais que metade da alíquota sobre o preço** (14% com 28%). -/
theorem nova_no_maximo_metade (t social preco terreno materiais : Rat) (ht : 0 ≤ t)
    (hs : 0 ≤ social) (hp : 0 ≤ preco) (hl : 0 ≤ terreno) :
    cadeiaNova t social preco terreno materiais ≤ 1 / 2 * t * preco := by
  rw [cadeia_nova_eq]; unfold impostoVenda
  apply Rat.mul_le_mul_of_nonneg_left _ (by grind)
  rw [baseVenda_eq _ _ _ hs]; simp only [pos]; split <;> grind

/-- Com 28% e terreno e material como ilustração:

- casa nova de R$ 200 mil, terreno R$ 40 mil, material R$ 80 mil: a incorporadora deve
  R$ 8.400 na venda, tem R$ 22.400 de crédito e **recebe R$ 14.000 de volta**; a cadeia toda paga
  R$ 8.400 (4,2% do preço);
- apartamento de R$ 500 mil, terreno R$ 100 mil, material R$ 150 mil: débito e crédito de
  R$ 42.000, saldo zero; cadeia R$ 42.000 (8,4%);
- apartamento de R$ 1 milhão, terreno R$ 200 mil, material R$ 300 mil: recolhe R$ 14.000; cadeia
  R$ 98.000 (9,8%). -/
theorem exemplos_nova :
    impostoVenda t28 redutorNovo2025 200000 40000 = 8400 ∧
      saldoIncorporadora t28 redutorNovo2025 200000 40000 80000 = -14000 ∧
      saldoIncorporadora t28 redutorNovo2025 500000 100000 150000 = 0 ∧
      cadeiaNova t28 redutorNovo2025 500000 100000 150000 = 42000 ∧
      saldoIncorporadora t28 redutorNovo2025 1000000 200000 300000 = 14000 ∧
      cadeiaNova t28 redutorNovo2025 1000000 200000 300000 = 98000 := by
  native_decide

/-! ## Construir por encomenda × comprar pronto

**A lei diz.** Serviço de construção também é operação deste Capítulo (art. 252, V) e tem a
redução de 50%. Mas quem constrói para quem não é contribuinte (uma família) só aproveita o
crédito do material até o valor do imposto do serviço (art. 255, § 5º). E o redutor social é só da
venda (art. 259), não do contrato de obra. -/

/-- Família compra o terreno de uma pessoa física (sem IBS/CBS) e contrata a obra: o governo
recebe o imposto do material e o que o construtor paga a mais que o crédito aproveitável. -/
def cadeiaEncomenda (t servico materiais : Rat) : Rat :=
  t * materiais + (1 / 2 * t * servico - menor (t * materiais) (1 / 2 * t * servico))

/-- Por encomenda, a cadeia paga pelo menos metade da alíquota sobre a obra inteira: não há
redutor social. -/
theorem encomenda_pelo_menos_metade (t servico materiais : Rat) :
    1 / 2 * t * servico ≤ cadeiaEncomenda t servico materiais := by
  unfold cadeiaEncomenda menor; split <;> grind

/-- **Resíduo:** se o material pesa mais que metade do preço da obra, o crédito que sobra se perde
e a cadeia paga o imposto cheio do material. -/
theorem encomenda_residuo (t servico materiais : Rat)
    (h : 1 / 2 * t * servico < t * materiais) :
    cadeiaEncomenda t servico materiais = t * materiais := by
  unfold cadeiaEncomenda menor; split <;> grind

/-- Com 28%: terreno de R$ 100 mil e obra de R$ 300 mil (R$ 150 mil de material). Por encomenda,
R$ 42.000. A mesma casa comprada pronta de uma incorporadora por R$ 400 mil, R$ 28.000: a
diferença, R$ 14.000, é o redutor social. Com R$ 200 mil de material na mesma obra, a encomenda
paga R$ 56.000. -/
theorem exemplos_encomenda :
    cadeiaEncomenda t28 300000 150000 = 42000 ∧
      cadeiaNova t28 redutorNovo2025 400000 100000 150000 = 28000 ∧
      cadeiaEncomenda t28 300000 200000 = 56000 := by
  native_decide

/-! ## Revenda entre contribuintes (arts. 257, § 4º, I, e 258, § 10)

**A lei diz.** Quando um contribuinte vende para outro, o redutor de ajuste passa junto, com o
mesmo valor, e o comprador ainda credita o IBS/CBS da compra. -/

/-- O segundo vendedor paga só sobre o que vendeu a mais do que comprou: o governo fica, no total,
com o mesmo que ficaria se o primeiro tivesse vendido direto pelo preço final. -/
theorem revenda_paga_a_diferenca (t r p1 p2 : Rat) (h1 : r ≤ p1) (h2 : r ≤ p2) :
    impostoVenda t 0 p2 r - impostoVenda t 0 p1 r = 1 / 2 * t * (p2 - p1) := by
  unfold impostoVenda
  rw [baseVenda_eq _ _ _ (by grind), baseVenda_eq _ _ _ (by grind)]
  have e1 : pos (p1 - r - 0) = p1 - r := by simp only [pos]; split <;> grind
  have e2 : pos (p2 - r - 0) = p2 - r := by simp only [pos]; split <;> grind
  rw [e1, e2]; grind

/-! ## O freio do art. 258, § 5º

**A lei diz.** Quem compra de não contribuinte forma o redutor com o preço pago (art. 258, III).
Mas fica limitado ao que o vendedor pagou, corrigido, se as três coisas acontecerem juntas: o
vendedor tinha o imóvel há menos de 3 anos, o comprou de um contribuinte, e não prova ter pago o
IR sobre o ganho e o ITBI. Fecha o atalho de passar o imóvel por uma pessoa física para inflar o
redutor. -/

def ajusteCompraDeNaoContribuinte (pago custoDoVendedor : Rat)
    (menosDe3Anos vendedorComprouDeContribuinte provouIReITBI : Bool) : Rat :=
  if menosDe3Anos && vendedorComprouDeContribuinte && !provouIReITBI then menor pago custoDoVendedor
  else pago

/-- Maria comprou um apartamento novo de R$ 500 mil e um ano depois vendeu a uma empresa por
R$ 600 mil. Sem provar o IR do ganho, o redutor da empresa é R$ 500 mil; provando, R$ 600 mil. -/
theorem freio_atalho :
    ajusteCompraDeNaoContribuinte 600000 500000 true true false = 500000 ∧
      ajusteCompraDeNaoContribuinte 600000 500000 true true true = 600000 := by
  native_decide

/-! ## Troca de imóveis (art. 252, §§ 2º, I, e 5º-A)

**A lei diz.** Permuta não paga, salvo a torna (o dinheiro que completa a troca). Entre contribuinte
e não contribuinte (§ 5º-A, LC 227), o não contribuinte não forma redutor; o contribuinte fica com
o redutor do imóvel que deu, mais a torna que pagou ou menos a que recebeu, "não podendo ... ser
negativo". -/

inductive Torna where
  | nenhuma
  | pagaPeloContribuinte (v : Rat)
  | pagaPeloOutro (v : Rat)

def ajusteRecebidoNaPermuta (ajusteDado : Rat) : Torna → Rat
  | .nenhuma => ajusteDado
  | .pagaPeloContribuinte v => ajusteDado + v
  | .pagaPeloOutro v => pos (ajusteDado - v)

theorem permuta_nunca_negativo (a : Rat) (tr : Torna) (ha : 0 ≤ a)
    (hv : ∀ v, tr = .pagaPeloContribuinte v → 0 ≤ v) : 0 ≤ ajusteRecebidoNaPermuta a tr := by
  cases tr with
  | nenhuma => simpa [ajusteRecebidoNaPermuta]
  | pagaPeloContribuinte v => have := hv v rfl; simp [ajusteRecebidoNaPermuta]; grind
  | pagaPeloOutro v => exact pos_nonneg _

/-! # 4. Transição (arts. 485 a 488)

**A lei diz.** Até 2028, quem já estava em certos regimes pode pagar uma porcentagem fixa da receita,
sem crédito e sem redutor: incorporação no RET, 2,08%, ou 0,53% na habitação social (art. 485);
loteamento registrado antes de 2029, 3,65% (art. 486); aluguel de contrato assinado até a
publicação da lei (16/01/2025), 3,65% (art. 487), o residencial só até 31/12/2028 e sem o redutor
de R$ 600 (§ 5º). A partir de 2029, quem constrói desconta da base do IBS o que comprou com ICMS ou
ISS entre 2027 e 2032, multiplicado por 1 (2027–2028), 0,9, 0,8, 0,7 e 0,6 (art. 488, § 3º). -/

def ret : Rat := 208 / 10000
def retSocial : Rat := 53 / 10000
def opcionalLoteamento : Rat := 365 / 10000
def opcionalAluguel : Rat := 365 / 10000

/-- Art. 488, § 3º. -/
def fatorDeducao (ano : Nat) : Rat :=
  if ano < 2027 then 0
  else if ano ≤ 2028 then 1
  else if ano = 2029 then 9 / 10
  else if ano = 2030 then 8 / 10
  else if ano = 2031 then 7 / 10
  else if ano = 2032 then 6 / 10
  else 0

/-- **O fator do art. 488 é a parte do ICMS que ainda existe naquele ano** (ADCT arts. 128 e 129,
módulo `Reforma`): a dedução acompanha a troca do ICMS/ISS pelo IBS, ano a ano. -/
theorem fator_igual_parte_icms :
    [2027, 2028, 2029, 2030, 2031, 2032].all
      (fun a => fatorDeducao a == Reforma.parteIcms a) = true := by
  native_decide

/-- **Aluguel residencial antigo: o fixo de 3,65% só compensa acima de ~R$ 1.061 por mês** (com
28% em regime cheio). Abaixo, o regime normal com o redutor de R$ 600 sai mais barato. O ponto
exato é R$ 20.160/19. -/
theorem virada_aluguel_residencial :
    impostoAluguel t28 redutorAluguel2025 1000 true < opcionalAluguel * 1000 ∧
      opcionalAluguel * 1100 < impostoAluguel t28 redutorAluguel2025 1100 true ∧
      impostoAluguel t28 redutorAluguel2025 (20160 / 19) true = opcionalAluguel * (20160 / 19) := by
  native_decide

/-- Aluguel comercial antigo: o fixo de 3,65% é mais barato sempre que 30% da alíquota padrão
passar de 3,65%, isto é, alíquota acima de 12,17%. -/
theorem opcional_comercial_mais_barato (t aluguel : Rat) (ha : 0 ≤ aluguel)
    (ht : opcionalAluguel ≤ 3 / 10 * t) :
    opcionalAluguel * aluguel ≤ impostoAluguel t redutorAluguel2025 aluguel false := by
  have := Rat.mul_le_mul_of_nonneg_right ht ha
  simp only [impostoAluguel, baseAluguel]
  grind

/-- Casa de R$ 200 mil em incorporação no RET: R$ 4.160; na faixa social, R$ 1.060. Lote de
R$ 150 mil no regime opcional: R$ 5.475. O mesmo lote no regime normal, com terreno de
R$ 40 mil no redutor de ajuste e o redutor de R$ 30 mil, R$ 11.200 (antes dos créditos). -/
theorem exemplos_transicao :
    ret * 200000 = 4160 ∧ retSocial * 200000 = 1060 ∧ opcionalLoteamento * 150000 = 5475 ∧
      impostoVenda t28 redutorLote2025 150000 40000 = 11200 := by
  native_decide

end RegimesImoveis
