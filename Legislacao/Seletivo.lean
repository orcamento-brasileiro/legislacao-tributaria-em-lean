/-!
# O Imposto Seletivo (IS)

Textos lidos em 15/12/2026, todos do Planalto:

- Constituição, art. 153, VIII e § 6º (o imposto e suas regras), art. 156-A, § 1º, IX (o IBS
  não entra na base do IS), art. 159, I e II, e § 3º (repartição), art. 62, § 2º (medida
  provisória sobre imposto), ADCT art. 126 (o IPI vai a zero em 2027, menos na Zona Franca).
- Lei Complementar 214/2025, compilada com a LC 227/2026: Livro II, arts. 409 a 438 (o IS);
  art. 12 (base do IBS e da CBS); arts. 149 e 420 (carros de taxistas e de pessoas com
  deficiência); arts. 477 a 479 (a União cobre a perda de estados e cidades com a troca do IPI).
- Medida Provisória 1.399, de 4/11/2026: as alíquotas de 2027 (Anexos I a VI), efeitos a partir
  de 2/2/2027. Pelo art. 62, § 2º, da Constituição, ela só vale em 2027 se virar lei até
  31/12/2026. Em 15/12 ela ainda estava na comissão mista.
- PL 6.155/2026, autógrafo enviado à sanção em 11/12/2026: o Capítulo IV (arts. 17 a 34) repete o
  texto do IS da MP com os mesmos números (MP art. 3º = PL art. 19, 4º = 20, 5º = 21, 6º = 22,
  7º = 23, 8º = 24). Os artigos citados abaixo são os da MP.
- Decreto 12.549/2025, art. 3º, parágrafo único: a alíquota de carro calculada pelas tabelas não
  fica abaixo de 0% (a MP manda aplicar esse artigo no art. 3º, § 2º, I).

Alíquotas aqui estão em "por cento" quando o nome termina em `Pct` (6,3 é `63/10`) e em fração
nos outros casos (6,3% é `63/1000`).
-/

namespace Seletivo

/-! ## 1. Onde o imposto incide -/

/-- Os grupos da LC 214, art. 409, § 1º, e os dois que a Constituição deixa de fora. -/
inductive Grupo where
  | veiculo
  | embarcacaoAeronave
  | fumigeno
  | bebidaAlcoolica
  | bebidaAcucarada
  | bemMineral
  /-- "concursos de prognósticos e fantasy sport" (art. 409, § 1º, VII). -/
  | aposta
  | energiaEletrica
  | telecomunicacao
  | outro
  deriving Repr, DecidableEq

/-- Como o bem chega ao imposto (art. 412). -/
inductive Fato where
  | extracao
  | fornecimento
  | importacao
  deriving Repr, DecidableEq

structure Operacao where
  grupo : Grupo
  fato : Fato
  /-- Vai para fora do país. -/
  exportacao : Bool
  /-- Na embalagem que o consumidor recebe (art. 409, § 2º): só conta para fumo e bebida
  alcoólica. -/
  embalagemDoConsumidor : Bool
  /-- Está na lista dos bens com alíquota reduzida da EC 132, art. 9º, § 1º (art. 413, III). -/
  reducaoDaEC132 : Bool
  deriving Repr

def listado : Grupo → Bool
  | .veiculo | .embarcacaoAeronave | .fumigeno | .bebidaAlcoolica
  | .bebidaAcucarada | .bemMineral | .aposta => true
  | _ => false

def pedeEmbalagem : Grupo → Bool
  | .fumigeno | .bebidaAlcoolica => true
  | _ => false

def ehExtracao : Fato → Bool
  | .extracao => true
  | _ => false

/-- O imposto incide se o bem está na lista, não está na lista da EC 132, vem na embalagem do
consumidor quando a lei pede, e não é exportação, a não ser que seja extração. A última condição
junta duas frases da Constituição (art. 153, § 6º): "não incidirá sobre as exportações" (I) e "na
extração, o imposto será cobrado independentemente da destinação" (VII). Ler a segunda como
exceção da primeira é nossa leitura. -/
def incide (o : Operacao) : Bool :=
  listado o.grupo && !o.reducaoDaEC132
    && (!pedeEmbalagem o.grupo || o.embalagemDoConsumidor)
    && (!o.exportacao || ehExtracao o.fato)

/-- Energia elétrica e telecomunicações nunca pagam (CF art. 153, § 6º, I; LC art. 413, II). -/
theorem energia_e_telefone_nunca (o : Operacao)
    (h : o.grupo = .energiaEletrica ∨ o.grupo = .telecomunicacao) : incide o = false := by
  rcases h with h | h <;> simp [incide, listado, h]

/-- Um carro, uma bebida ou um cigarro exportado não paga. -/
theorem exportado_nao_paga (o : Operacao) (he : o.exportacao = true) (hf : o.fato ≠ .extracao) :
    incide o = false := by
  cases hfato : o.fato <;> simp_all [incide, ehExtracao]

/-- Minério extraído paga mesmo se for exportado; um carro exportado não. -/
theorem minerio_exportado_paga :
    incide ⟨.bemMineral, .extracao, true, false, false⟩ = true ∧
      incide ⟨.veiculo, .fornecimento, true, false, false⟩ = false := by
  decide

/-- Fumo e bebida alcoólica vendidos a granel, fora da embalagem do consumidor, não pagam. -/
theorem granel_nao_paga :
    incide ⟨.bebidaAlcoolica, .fornecimento, false, false, false⟩ = false ∧
      incide ⟨.bebidaAlcoolica, .fornecimento, false, true, false⟩ = true := by
  decide

/-! ## 2. Uma vez só, sem crédito

LC 214, art. 410: o IS "incidirá uma única vez sobre o bem ou serviço, sendo vedado qualquer tipo
de aproveitamento de crédito". Quem paga é o fabricante na primeira venda, o importador ou quem
extrai (art. 424). As vendas seguintes (distribuidor, mercado, bar) não pagam IS. -/

/-- IS de uma cadeia de vendas, da fábrica ao consumidor: só a primeira paga. -/
def naCadeia (s : Rat) : List Rat → Rat
  | [] => 0
  | p :: _ => s * p

/-- Como seria se cada venda pagasse de novo, sem crédito (o que a lei proíbe). -/
def emCadaVenda (s : Rat) : List Rat → Rat
  | [] => 0
  | p :: ps => s * p + emCadaVenda s ps

theorem uma_vez_so (s p : Rat) (ps : List Rat) : naCadeia s (p :: ps) = s * p := rfl

theorem emCadaVenda_nao_negativa (s : Rat) (ps : List Rat) (hs : 0 ≤ s)
    (hp : ∀ q ∈ ps, 0 ≤ q) : 0 ≤ emCadaVenda s ps := by
  induction ps with
  | nil => simp [emCadaVenda]
  | cons q qs ih =>
    simp only [emCadaVenda]
    have h1 : 0 ≤ s * q := Rat.mul_nonneg hs (hp q (by simp))
    have h2 := ih (fun x hx => hp x (by simp [hx]))
    grind

/-- Cobrar em cada venda nunca daria menos do que cobrar uma vez. -/
theorem uma_vez_nao_passa_de_cada_venda (s p : Rat) (ps : List Rat) (hs : 0 ≤ s)
    (hp : ∀ q ∈ ps, 0 ≤ q) : naCadeia s (p :: ps) ≤ emCadaVenda s (p :: ps) := by
  simp only [naCadeia, emCadaVenda]
  have := emCadaVenda_nao_negativa s ps hs hp
  grind

/-- Cerveja a 4,2% (MP 1.399, Anexo IV): a fábrica vende por R$ 100, o distribuidor por R$ 130 e o
bar por R$ 200. O IS é R$ 4,20. Se cada venda pagasse, seriam R$ 18,06. -/
theorem exemplo_cerveja :
    naCadeia (42/1000) [100, 130, 200] = 42/10 ∧ emCadaVenda (42/1000) [100, 130, 200] = 1806/100 := by
  native_decide

/-! ## 3. Imposto sobre imposto: o IS entra na base do IBS e da CBS

- CF art. 153, § 6º, III: o IS "não integrará sua própria base de cálculo".
- CF art. 153, § 6º, IV: o IS "integrará a base de cálculo" do ICMS, do ISS, do IBS e da CBS.
- CF art. 156-A, § 1º, IX: o IBS não entra na base do IS. LC 214, art. 417, I: nem o IBS, nem a
  CBS, nem o próprio IS. Até 2032 o ICMS e o ISS também ficam fora da base do IS (§ 4º).
- LC 214, art. 12: a base do IBS e da CBS inclui os tributos da operação (§ 1º, V), e o IS não
  está na lista do que sai (§ 2º).

Então, num produto de preço `p` sem tributos: o IS é `s × p`, e o IBS/CBS é `t × (p + IS)`. -/

def seletivo (s p : Rat) : Rat := s * p
def ibsCbs (t s p : Rat) : Rat := t * (p + seletivo s p)
def precoFinal (s t p : Rat) : Rat := p + seletivo s p + ibsCbs t s p

/-- O IBS/CBS cobrado em cima do IS: é a alíquota do IBS/CBS vezes o IS. -/
theorem imposto_sobre_imposto (s t p : Rat) : ibsCbs t s p - t * p = t * seletivo s p := by
  simp only [ibsCbs, seletivo]; grind

/-- O preço final é o preço sem tributos vezes (1 + s) vezes (1 + t). -/
theorem preco_final_multiplica (s t p : Rat) : precoFinal s t p = p * (1 + s) * (1 + t) := by
  simp only [precoFinal, ibsCbs, seletivo]; grind

/-- O total de tributos é s + t + s × t do preço sem tributos; o último pedaço é o imposto sobre
imposto. -/
theorem total_de_tributos (s t p : Rat) : precoFinal s t p - p = p * (s + t + s * t) := by
  simp only [precoFinal, ibsCbs, seletivo]; grind

/-- Com o IBS/CBS a 28% (número de exemplo, o mesmo do módulo `Reforma`; a alíquota de verdade só
fica pronta em 2033) e as alíquotas de 2027 da MP 1.399, Anexo IV, num produto de R$ 100 sem
tributos:

- refrigerante (2,6%): IS R$ 2,60, IBS/CBS R$ 28,73, dos quais R$ 0,73 sobre o IS;
- destilado (24%): IS R$ 24, IBS/CBS R$ 34,72, dos quais R$ 6,72 sobre o IS; o consumidor paga
  R$ 158,72 e 37% disso são tributos. -/
theorem exemplos_por_fora :
    seletivo (26/1000) 100 = 26/10 ∧ ibsCbs (28/100) (26/1000) 100 = 28728/1000 ∧
      ibsCbs (28/100) (24/100) 100 - 28 = 672/100 ∧
      precoFinal (24/100) (28/100) 100 = 15872/100 ∧
      (5872/15872 : Rat) > 36/100 ∧ (5872/15872 : Rat) < 38/100 := by
  native_decide

/-! ## 4. As alíquotas

A Constituição deixa a lei usar alíquota sobre o valor ("ad valorem") ou um valor fixo por
unidade ("específica"), ou as duas (art. 153, § 6º, VI). A LC 214 manda somar as duas no cigarro
e na bebida alcoólica, e a específica da bebida vai pelo álcool que ela contém: teor vezes volume
(art. 422, § 1º). -/

structure Aliquota where
  adValorem : Rat
  especifica : Rat
  deriving Repr

def imposto (a : Aliquota) (base unidades : Rat) : Rat := a.adValorem * base + a.especifica * unidades

/-- Litros de álcool de uma bebida: teor (fração) vezes litros. -/
def litrosDeAlcool (teor litros : Rat) : Rat := teor * litros

/-- Pela regra da LC, duas bebidas com o mesmo álcool pagam a mesma parte específica. Uma
cerveja de 1 litro a 5% e 125 ml de cachaça a 40% têm os mesmos 50 ml de álcool. Em 2027 essa
parte é zero (MP 1.399, art. 6º, II), só a alíquota sobre o valor vale. -/
theorem mesma_quantidade_de_alcool (a : Aliquota) (b1 b2 t1 l1 t2 l2 : Rat)
    (h : litrosDeAlcool t1 l1 = litrosDeAlcool t2 l2) :
    imposto a b1 (litrosDeAlcool t1 l1) - a.adValorem * b1 =
      imposto a b2 (litrosDeAlcool t2 l2) - a.adValorem * b2 := by
  simp only [imposto]; rw [h]; grind

theorem cerveja_e_cachaca_mesmo_alcool :
    litrosDeAlcool (5/100) 1 = litrosDeAlcool (40/100) (125/1000) := by native_decide

/-- Minérios: a Constituição põe o teto em 1% do valor de mercado (art. 153, § 6º, VII); a LC 214
em 0,25% (art. 422, § 2º); a MP 1.399 põe zero até o fim de 2027 (art. 6º, III, a, 3). -/
def tetoMineralCF : Rat := 1/100
def tetoMineralLC : Rat := 25/10000

theorem minerio_no_maximo (a v : Rat) (ha : a ≤ tetoMineralLC) (hv : 0 ≤ v) :
    a * v ≤ v / 400 ∧ tetoMineralLC < tetoMineralCF := by
  have : 0 ≤ (tetoMineralLC - a) * v := Rat.mul_nonneg (by grind) hv
  simp only [tetoMineralLC, tetoMineralCF] at *
  constructor
  · grind
  · native_decide

/-! ### Alíquotas de 2027 (MP 1.399, Anexo IV, coluna "Final"), em por cento -/

def refrigerantePct : Rat := 26/10        -- 2202.10.00
def cervejaPct : Rat := 42/10             -- 22.03
def vinhoPct : Rat := 8                   -- 22.04 (menos madeira, porto e xerez)
def cachacaPct : Rat := 20                -- 2208.40.00, menos as de melaço
def destiladoPct : Rat := 24              -- demais da 22.08
def apostaPct : Rat := 5/10               -- art. 7º, sobre a receita própria (LC art. 414, V)

/-! ### O cigarro

MP 1.399: 66,7% sobre o valor e R$ 3,50 por vintena (vinte cigarros) (Anexo IV; art. 3º, § 1º,
II). A base, até o fim de 2027, é 15% do preço de varejo tabelado (art. 6º, I, a). -/

def isCigarro (precoVarejo vintenas : Rat) : Rat :=
  667/1000 * (15/100 * precoVarejo) + 35/10 * vintenas

/-- A parte sobre o valor é 10,005% do preço de varejo. Num maço de 20 a R$ 10 (preço de
exemplo), o IS é R$ 4,50: 45% do preço da prateleira, antes do IBS/CBS. -/
theorem cigarro (pv n : Rat) : isCigarro pv n = 10005/100000 * pv + 35/10 * n := by
  simp only [isCigarro]; grind

theorem exemplo_cigarro : isCigarro 10 1 = 45005/10000 := by native_decide

/-! ### Os carros (MP 1.399, Anexos I, II e V; posição 87.03)

Alíquota inicial = 6,3 + cinco ajustes (combustível, eficiência, potência, segurança,
reciclagem), nunca abaixo de 0 (Decreto 12.549, art. 3º, parágrafo único). Alíquota final =
inicial × 1,21. O fator 1,21 existe porque a base do IS não tem mais ICMS, PIS e Cofins dentro,
que a base do IPI tinha (MP, art. 3º, § 4º). -/

/-- Critério 3 do Anexo II: até quantos kW e o ajuste, em pontos percentuais. Acima de 290 kW,
+6,5. -/
def tabelaPotencia : List (Rat × Rat) :=
  [(55, -215/100), (66, -175/100), (72, -25/100), (85, 0), (105, 75/100), (132, 15/10),
   (165, 3), (200, 35/10), (240, 4), (290, 625/100)]

def acimaDaTabela : Rat := 65/10

/-- A primeira linha cujo limite a potência não passa. -/
def ajustePotencia : List (Rat × Rat) → Rat → Rat
  | [], _ => acimaDaTabela
  | (lim, aj) :: resto, p => if p ≤ lim then aj else ajustePotencia resto p

def crescente : List Rat → Bool
  | a :: b :: r => decide (a ≤ b) && crescente (b :: r)
  | _ => true

/-- A tabela não tem furo (toda potência cai numa linha, por construção) e mais potência nunca
diminui o ajuste: os ajustes, na ordem, só sobem. -/
theorem potencia_nunca_premia :
    crescente ((tabelaPotencia.map Prod.snd) ++ [acimaDaTabela]) = true ∧
      crescente (tabelaPotencia.map Prod.fst) = true := by
  native_decide

def piso0 (x : Rat) : Rat := if x ≤ 0 then 0 else x

structure Carro where
  combustivel : Rat   -- critério 1: elétrico −2, flex 0, gasolina +6,5, diesel +12
  eficiencia : Rat    -- critério 2: −2, −1 ou 0
  potenciaKW : Rat    -- critério 3
  seguranca : Rat     -- critério 4: −1 ou 0
  reciclagem : Rat    -- critério 5: −2, −1 ou 0
  deriving Repr

def inicialPct (c : Carro) : Rat :=
  piso0 (63/10 + c.combustivel + c.eficiencia + ajustePotencia tabelaPotencia c.potenciaKW
    + c.seguranca + c.reciclagem)

def finalPct (c : Carro) : Rat := inicialPct c * (121/100)

/-- Tanto faz pôr o piso de zero antes ou depois de multiplicar por 1,21. -/
theorem piso_antes_ou_depois (x : Rat) : piso0 x * (121/100) = piso0 (x * (121/100)) := by
  unfold piso0
  by_cases h : x ≤ 0
  · have : x * (121/100) ≤ 0 := by grind
    simp [h, this]
  · have : ¬ x * (121/100) ≤ 0 := by grind
    simp [h, this]

/-- Um elétrico pequeno com tudo a favor daria −2,85%: o piso deixa em 0. Um flex de 80 kW sem
bônus: 7,623%. Um a gasolina com mais de 290 kW: 23,353%, o máximo da tabela. -/
theorem exemplos_carro :
    finalPct ⟨-2, -2, 50, -1, -2⟩ = 0 ∧
      finalPct ⟨0, 0, 80, 0, 0⟩ = 7623/1000 ∧
      finalPct ⟨65/10, 0, 300, 0, 0⟩ = 23353/1000 := by
  native_decide

/-- **Degrau na potência.** De 85 kW para 85,01 kW, a alíquota sobe 0,9075 ponto sobre o preço
inteiro do carro: num carro com base de R$ 100 mil, R$ 907,50 a mais. -/
theorem degrau_potencia :
    finalPct ⟨0, 0, 8501/100, 0, 0⟩ - finalPct ⟨0, 0, 85, 0, 0⟩ = 9075/10000 ∧
      (9075/10000 : Rat) / 100 * 100000 = 90750/100 := by
  native_decide

/-! ### Carro de taxista e de pessoa com deficiência

LC 214, art. 420: IS zero para quem tem o benefício do art. 149 (taxistas, pessoas com
deficiência e com autismo). Para pessoas com deficiência e autismo (art. 149, II), só se o preço
ao consumidor, "incluídos os tributos incidentes caso não houvesse as reduções", não passar de
R$ 200 mil (§ 1º). Para taxistas não há teto. A MP 1.399, art. 4º, I, repete a alíquota zero e
remete ao art. 420. -/

inductive Comprador where
  | taxista
  | pessoaComDeficiencia
  | outro
  deriving Repr, DecidableEq

def tetoPcd : Rat := 200000

/-- `precoCheio`: preço ao consumidor como se não houvesse redução; `base`: base do IS. -/
def isCarro (quem : Comprador) (s precoCheio base : Rat) : Rat :=
  match quem with
  | .taxista => 0
  | .pessoaComDeficiencia => if precoCheio ≤ tetoPcd then 0 else s * base
  | .outro => s * base

/-- **Degrau dos R$ 200 mil.** Um centavo acima do teto, a pessoa com deficiência paga o IS
sobre o carro inteiro, igual a qualquer comprador; não só sobre o que passa do teto. -/
theorem degrau_200_mil (s base : Rat) :
    isCarro .pessoaComDeficiencia s 200000 base = 0 ∧
      isCarro .pessoaComDeficiencia s (20000001/100) base = isCarro .outro s 200000 base := by
  have h : ¬ (20000001/100 : Rat) ≤ 200000 := by native_decide
  simp [isCarro, tetoPcd, h]

/-- Com a alíquota de um flex de 80 kW (7,623%) e base de R$ 150 mil: R$ 11.434,50 por um
centavo. -/
theorem exemplo_200_mil :
    isCarro .pessoaComDeficiencia (7623/100000) (20000001/100) 150000 = 1143450/100 := by
  native_decide

theorem taxista_sem_teto (s p b : Rat) : isCarro .taxista s p b = 0 := rfl

/-! ### Pequenos produtores de bebida (MP 1.399, art. 6º, IV e § 1º, Anexo VI)

Quem fornece pouco álcool por ano tem a alíquota sobre o valor reduzida: 40% até 50 mil litros
de álcool, 20% até 125 mil e 10% até 250 mil. -/

def reducaoPequeno (litros : Rat) : Rat :=
  if litros ≤ 50000 then 40/100
  else if litros ≤ 125000 then 20/100
  else if litros ≤ 250000 then 10/100
  else 0

def aliquotaPequenoPct (aliqPct litros : Rat) : Rat := aliqPct * (1 - reducaoPequeno litros)

/-- **Degrau de faixa inteira.** A redução vale para todas as vendas da faixa. Uma vinícola com
50 mil litros de álcool no ano anterior paga 4,8%; com um litro a mais, 6,4% sobre tudo. Em
R$ 1 milhão de vendas, R$ 16 mil a mais. -/
theorem degrau_pequeno_produtor :
    aliquotaPequenoPct vinhoPct 50000 = 48/10 ∧ aliquotaPequenoPct vinhoPct 50001 = 64/10 ∧
      (64/10 - 48/10 : Rat) / 100 * 1000000 = 16000 := by
  native_decide

/-- **Duas regras para quem tem exatamente 250 mil litros.** O art. 6º, IV, diz "não exceda
duzentos e cinquenta mil litros" e o Anexo VI diz "até 250.000": com 250 mil, tem redução de 10%.
O § 1º, III, define pequeno produtor como quem tem volume "inferior a duzentos e cinquenta mil
litros": com 250 mil, não é pequeno produtor. As duas regras só discordam nesse número. -/
def pequenoPeloCaput (litros : Rat) : Prop := litros ≤ 250000
def pequenoPelaDefinicao (litros : Rat) : Prop := litros < 250000

theorem conflito_250_mil :
    pequenoPeloCaput 250000 ∧ ¬ pequenoPelaDefinicao 250000 ∧ reducaoPequeno 250000 = 10/100 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [pequenoPeloCaput]
  · simp [pequenoPelaDefinicao]
  · native_decide

theorem so_discordam_em_250_mil (v : Rat) (h : v ≠ 250000) :
    pequenoPeloCaput v ↔ pequenoPelaDefinicao v := by
  simp only [pequenoPeloCaput, pequenoPelaDefinicao]
  grind

/-! ## 5. Quem fica com o IS: igual ao IPI

CF art. 159, I: 50% do IR, do IPI e do IS vão para estados e cidades: 21,5% ao FPE, 22,5% + 1% +
1% + 1% ao FPM, 3% aos fundos regionais. Art. 159, II: 10% do IPI e do IS aos estados que
exportam produtos industrializados; § 3º: um quarto disso vai às cidades deles (a parte do IS
pelos critérios do art. 158, § 2º). Como no módulo `Reparticao`, o IR que estados e cidades
retêm dos próprios servidores não entra (§ 1º). -/

structure Arrecadacao where
  ir : Rat
  ipi : Rat
  is : Rat
  deriving Repr

def baseI (a : Arrecadacao) : Rat := a.ir + a.ipi + a.is
def fpe (a : Arrecadacao) : Rat := 215/1000 * baseI a
def fpm (a : Arrecadacao) : Rat := (225/1000 + 3/100) * baseI a
def fundosRegionais (a : Arrecadacao) : Rat := 3/100 * baseI a
def exportadores (a : Arrecadacao) : Rat := 1/10 * (a.ipi + a.is)
def exportadoresCidades (a : Arrecadacao) : Rat := 1/4 * exportadores a

/-- O total que a União entrega pelos incisos I e II do art. 159. -/
def entregue (a : Arrecadacao) : Rat := fpe a + fpm a + fundosRegionais a + exportadores a

/-- **Cada real de IS rende a estados e cidades o mesmo que um real de IPI.** Trocar IPI por IS,
real por real, não muda nada no FPE, no FPM nem na cota dos exportadores. -/
theorem is_vale_o_mesmo_que_ipi (ir ipi is : Rat) :
    fpe ⟨ir, ipi, is⟩ = fpe ⟨ir, ipi + is, 0⟩ ∧ fpm ⟨ir, ipi, is⟩ = fpm ⟨ir, ipi + is, 0⟩ ∧
      exportadores ⟨ir, ipi, is⟩ = exportadores ⟨ir, ipi + is, 0⟩ ∧
      entregue ⟨ir, ipi, is⟩ = entregue ⟨ir, ipi + is, 0⟩ := by
  simp only [fpe, fpm, exportadores, entregue, fundosRegionais, baseI]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> grind

/-- De cada R$ 100 de IS: R$ 25,50 ao FPM, R$ 21,50 ao FPE, R$ 3 aos fundos regionais, R$ 10 aos
estados exportadores (R$ 2,50 disso às cidades deles). A União fica com R$ 40. -/
theorem de_cada_100_de_is :
    fpm ⟨0, 0, 100⟩ = 51/2 ∧ fpe ⟨0, 0, 100⟩ = 43/2 ∧ fundosRegionais ⟨0, 0, 100⟩ = 3 ∧
      exportadores ⟨0, 0, 100⟩ = 10 ∧ exportadoresCidades ⟨0, 0, 100⟩ = 5/2 ∧
      100 - entregue ⟨0, 0, 100⟩ = 40 := by
  native_decide

/-! ## 6. A compensação pela troca do IPI (LC 214, arts. 477 a 479)

A partir de 2027 o IPI vai a zero, menos nos produtos da Zona Franca de Manaus (ADCT art. 126,
III). Se o IPI que sobra mais o IS renderem a estados e cidades menos que antes, a União paga a
diferença. Todo mês (art. 477, § 1º): diferença = valor de referência − o que foi entregue pelo
art. 159, I e II, sobre o IPI e o IS. Se a diferença é positiva, a União paga (§ 2º, II, dois meses
depois; aqui não contamos o atraso). Se é negativa, "será deduzido do montante apurado na forma
do § 1º no mês subsequente" (§ 2º, I).

O valor de referência (art. 478): em 2027, a média mensal do que o IPI entregou de 2022 a 2026,
corrigida, mais IPCA, mais 2%; de 2028 em diante, o do mesmo mês do ano anterior corrigido pelo
crescimento da CBS. O TCU publica o número (§ 3º). -/

def referencia2027 (mediaMensal fatorIpca : Rat) : Rat := mediaMensal * fatorIpca * (102/100)

def referenciaDepois (refAnoAnterior cbsAgora cbsAnoAnterior : Rat) : Rat :=
  refAnoAnterior * (cbsAgora / cbsAnoAnterior)

/-- Se o IPI entregava R$ 1 bilhão por mês e o IPCA subiu 4%, a referência de 2027 é R$ 1,0608
bilhão. Se a CBS cresce 5% no ano seguinte, a referência vai a R$ 1,11384 bilhão. (Números de
exemplo.) -/
theorem exemplo_referencia :
    referencia2027 1000 (104/100) = 10608/10 ∧
      referenciaDepois (10608/10) 105 100 = 111384/100 := by
  native_decide

def soma : List Rat → Rat
  | [] => 0
  | x :: xs => x + soma xs

/-! ### Duas leituras do mês negativo

**Leitura A (o saldo negativo vai rolando).** O negativo de um mês desconta do mês seguinte; se o
seguinte continua negativo, o total segue para o outro.

**Leitura B (só um mês para trás).** Desconta-se do mês seguinte só a diferença negativa do mês
anterior, como ela foi apurada; o que sobra não rola.

O texto fala em "valor apurado nos termos do § 1º", que é a diferença crua de cada mês, o que
puxa para B; mas também pode ser lido como A. Não sabemos qual será usada. -/

/-- Leitura A. `c` é o saldo negativo que veio rolando (0 no começo); `ds` são as diferenças
de cada mês (referência − entregue). Devolve o que a União paga em cada mês. -/
def compensaA : Rat → List Rat → List Rat
  | _, [] => []
  | c, d :: ds => if d + c > 0 then (d + c) :: compensaA 0 ds else 0 :: compensaA (d + c) ds

def saldoA : Rat → List Rat → Rat
  | c, [] => c
  | c, d :: ds => if d + c > 0 then saldoA 0 ds else saldoA (d + c) ds

/-- Leitura B. `p` é a diferença do mês anterior, se foi negativa (senão 0). -/
def compensaB : Rat → List Rat → List Rat
  | _, [] => []
  | p, d :: ds =>
    (if d + p > 0 then d + p else 0) :: compensaB (if d < 0 then d else 0) ds

/-- Na leitura A, o que a União paga mais o saldo que sobra é exatamente a soma das diferenças. -/
theorem contaA (c : Rat) (ds : List Rat) :
    soma (compensaA c ds) + saldoA c ds = soma ds + c := by
  induction ds generalizing c with
  | nil => simp [compensaA, saldoA, soma]
  | cons d ds ih =>
    by_cases h : d + c > 0
    · simp only [compensaA, saldoA, h, ↓reduceIte, soma]
      have := ih 0
      grind
    · simp only [compensaA, saldoA, h, ↓reduceIte, soma]
      have := ih (d + c)
      grind

theorem saldoA_nao_positivo (c : Rat) (ds : List Rat) (hc : c ≤ 0) : saldoA c ds ≤ 0 := by
  induction ds generalizing c with
  | nil => simpa [saldoA] using hc
  | cons d ds ih =>
    by_cases h : d + c > 0
    · simp only [saldoA, h, ↓reduceIte]; exact ih 0 (by grind)
    · simp only [saldoA, h, ↓reduceIte]; exact ih (d + c) (by grind)

/-- A União nunca cobra de estados e cidades: todo pagamento é zero ou positivo. -/
theorem compensaA_nao_negativa (c : Rat) (ds : List Rat) : ∀ x ∈ compensaA c ds, 0 ≤ x := by
  induction ds generalizing c with
  | nil => simp [compensaA]
  | cons d ds ih =>
    intro x hx
    by_cases h : d + c > 0
    · simp only [compensaA, h, ↓reduceIte, List.mem_cons] at hx
      rcases hx with hx | hx
      · grind
      · exact ih 0 x hx
    · simp only [compensaA, h, ↓reduceIte, List.mem_cons] at hx
      rcases hx with hx | hx
      · grind
      · exact ih (d + c) x hx

theorem compensaB_nao_negativa (p : Rat) (ds : List Rat) : ∀ x ∈ compensaB p ds, 0 ≤ x := by
  induction ds generalizing p with
  | nil => simp [compensaB]
  | cons d ds ih =>
    intro x hx
    simp only [compensaB, List.mem_cons] at hx
    rcases hx with hx | hx
    · split at hx <;> grind
    · exact ih _ x hx

theorem garantiaB_geral (p : Rat) (ds : List Rat) (hp : p ≤ 0) :
    soma (compensaB p ds) ≥ soma ds + p := by
  induction ds generalizing p with
  | nil => simp [compensaB, soma]; grind
  | cons d ds ih =>
    simp only [compensaB, soma]
    have := ih (if d < 0 then d else 0) (by split <;> grind)
    split <;> split at * <;> grind

/-- **A garantia, nas duas leituras.** Somando todos os meses desde janeiro de 2027, o que
estados e cidades recebem (o entregue mais a compensação) nunca fica abaixo da soma dos valores de
referência. -/
theorem garantia (ref ent : List Rat) :
    soma (compensaA 0 (List.zipWith (· - ·) ref ent)) ≥ soma (List.zipWith (· - ·) ref ent) ∧
      soma (compensaB 0 (List.zipWith (· - ·) ref ent)) ≥ soma (List.zipWith (· - ·) ref ent) := by
  constructor
  · have h1 := contaA 0 (List.zipWith (· - ·) ref ent)
    have h2 := saldoA_nao_positivo 0 (List.zipWith (· - ·) ref ent) (by grind)
    grind
  · have := garantiaB_geral 0 (List.zipWith (· - ·) ref ent) (by grind)
    grind

/-- **As leituras dão contas diferentes.** Dois meses em que o IS rende R$ 10 acima da
referência e um mês em que rende R$ 30 abaixo: na leitura A a União paga R$ 10 no terceiro mês;
na leitura B, R$ 20. -/
theorem leituras_diferentes :
    compensaA 0 [-10, -10, 30] = [0, 0, 10] ∧ compensaB 0 [-10, -10, 30] = [0, 0, 20] := by
  native_decide

end Seletivo
