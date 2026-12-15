import Legislacao.Icms
import Legislacao.Patrimonio
import Legislacao.Rpps

/-!
# Pernambuco: ICMS, IPVA, ITCMD, previdência dos servidores, pessoal e dívida

Textos lidos em 15/12/2026 (detalhes e links em `estados/PE.md`):

- **ICMS:** Lei 15.730/2016, arts. 15, 16, 18, 18-A, 18-B, 40-C e Anexos 1 e 2 (texto consolidado
  da Sefaz-PE; o riscado, marcado por estilo `line-through`, foi tirado). Lei 12.523/2003
  (FECEP, o adicional de 2 pontos do fundo de pobreza), art. 2º.
- **IPVA:** Lei 10.849/1992, arts. 2º-B, 12-A a 12-H, 13-B a 13-E e 15-A (Sefaz-PE, consolidado,
  com a Lei 19.361/2026, que vale a partir de 2027).
- **ITCMD:** Lei 13.974/2009, refeita pela LC 563/2025: Anexo 2 (as regras, desde 1º/1/2026) e
  Anexo 3 (a tabela).
- **Previdência:** LC 423/2019 (muda a LC 28/2000; arts. 70, 71 e 76), no site da Funape.
- **Constituição:** EC 137/2025 (Câmara, publicação original), art. 155, § 6º, III, "e".
  Código de Trânsito, art. 96, II, "a" (Senado), para "veículos de passageiros".
- **Dados:** Siconfi (Tesouro), RGF do 3º quadrimestre e RREO Anexo 14 de 2024 e 2025.

Valores em reais, já com o imposto dentro (como na nota), salvo quando dito.
-/

namespace Estados.PE

/-! ## 1. ICMS -/

/-- Art. 15, VII: 20,5% "nas demais hipóteses" (desde 1º/1/2024). -/
def geral : Rat := 205 / 1000

/-- O que o texto da Lei 15.730 separa. -/
inductive Produto where
  | geral            -- inclui energia elétrica e telecomunicação (não têm inciso próprio)
  | energia | telecom
  | cigarro          -- Anexo 1, item 1 (charutos, cigarros; e armas de fogo)
  | bebidaAlcoolica  -- Anexo 1, item 2 (e barcos, ultraleves, motos > 250 cc, joias)
  | etanol           -- Anexo 1, item 3: álcool combustível (AEHC)
  | refrigerante     -- Anexo 1, item 4 (e água mineral, isotônico, cachaça, saco e copo plástico)
  | cervejaMandioca  -- Anexo 1, item 5: cerveja retornável com 20% de fécula de mandioca
  | perfume          -- Anexo 2: 25% (perfumes, maquiagem, videogame, fogos, tabaco não 2402)
  | trigo            -- art. 15, V: trigo, farinha e pão; e transporte aéreo
  | gesso            -- art. 15, VI: gipsita e gesso; e óleo bunker
  | compraInternacional -- art. 15, IX: remessa do Regime de Tributação Simplificada
  deriving DecidableEq, Repr

/-- A alíquota interna de cada um, com o FECEP já dentro quando há (art. 18-A, § 2º). -/
def aliquota : Produto → Rat
  | .geral | .energia | .telecom => geral
  | .cigarro => 29 / 100
  | .bebidaAlcoolica => 27 / 100
  | .etanol => 1552 / 10000
  | .refrigerante => 225 / 1000
  | .cervejaMandioca => 18 / 100
  | .perfume => 25 / 100
  | .trigo => 12 / 100
  | .gesso => 7 / 100
  | .compraInternacional => 17 / 100

/-- Lei 12.523/2003, art. 2º, I: os produtos com o adicional de 2 pontos do FECEP. Inclui a
gasolina (alínea "b", no regime de valor fixo por litro do art. 40-C) e o etanol (alínea "n"). -/
def fecep : Produto → Rat
  | .cigarro | .bebidaAlcoolica | .etanol | .refrigerante | .cervejaMandioca => 2 / 100
  | _ => 0

/-- Essencial pela LC 194/2022 (CTN, art. 18-A): combustível, energia, comunicação. -/
def essencial : Produto → Bool
  | .energia | .telecom | .etanol => true
  | _ => false

/-- **Provado:** nenhuma alíquota passa de 29%, e só o cigarro chega lá. -/
theorem maior_aliquota : ∀ p : Produto, aliquota p ≤ 29 / 100 := by
  intro p; cases p <;> native_decide

/-- **Provado (LC 194 e STF, Tema 745):** energia, telecomunicação e etanol pagam no máximo a
alíquota geral. Pernambuco cumpre o teto da essencialidade. -/
theorem essencial_nao_passa_da_geral :
    ∀ p : Produto, essencial p = true → aliquota p ≤ geral := by
  intro p h; cases p <;> simp [essencial] at h <;> native_decide

/-- **Achado (nossa leitura):** o etanol carrega o adicional do fundo de pobreza. A Constituição
(ADCT, art. 82, § 1º) só permite o adicional "sobre os produtos e serviços supérfluos", e a LC 194
diz que combustível é essencial. Pela lei de PE, os 15,52% do etanol já têm 2 pontos de FECEP; a
gasolina também paga o adicional (Lei 15.730, art. 40-C, parágrafo único). -/
theorem fundo_de_pobreza_em_produto_essencial :
    essencial .etanol = true ∧ fecep .etanol = 2 / 100 := by native_decide

/-- Tirando o FECEP, o refrigerante paga exatamente a alíquota geral: o adicional é a única
diferença entre ele e um produto comum. Num refrigerante de R$ 10, R$ 0,20 vão para o fundo. -/
theorem refrigerante_e_geral_mais_fecep :
    aliquota .refrigerante - fecep .refrigerante = geral ∧
    fecep .refrigerante * 10 = 2 / 10 := by native_decide

/-- **Achado:** a compra internacional pelo regime simplificado paga 17%, menos que a loja do
Recife (20,5%). Numa compra de R$ 200, R$ 7 a menos de ICMS (sem contar o imposto de importação
federal, que é outro). -/
theorem compra_de_fora_paga_menos :
    aliquota .compraInternacional < geral ∧
    (geral - aliquota .compraInternacional) * 200 = 7 := by native_decide

/-- A cerveja retornável com mandioca paga 18%: um benefício de 9 pontos perto das outras
bebidas (27%). Numa grade de R$ 100, R$ 9 a menos. -/
theorem cerveja_de_mandioca :
    (aliquota .bebidaAlcoolica - aliquota .cervejaMandioca) * 100 = 9 := by native_decide

/-! ### O degrau do carro popular

Lei 12.523, art. 2º, I, "h", e Lei 15.730, art. 18-A, II e § 1º: carro novo paga 22,5% (com o
FECEP), **exceto** o carro 1.0 com preço sugerido até R$ 50.000, que fica na alíquota geral. -/

def icmsCarroNovo (motor1000 : Bool) (preco : Rat) : Rat :=
  if motor1000 ∧ preco ≤ 50000 then geral * preco else 225 / 1000 * preco

/-- **Degrau:** o carro 1.0 de R$ 50.000 paga R$ 10.250 de ICMS (alíquota da nota); com um
centavo a mais, R$ 11.250. Um centavo custa R$ 1.000. O limite de R$ 50 mil é de 2018 (Lei
16.489) e a lei não manda corrigi-lo. -/
theorem degrau_carro_popular :
    icmsCarroNovo true 50000 = 10250 ∧
    icmsCarroNovo true (5000001 / 100) - icmsCarroNovo true 50000 > 1000 := by native_decide

/-- Numa compra de outro estado, o consumidor de PE paga 20,5% de qualquer jeito; a alíquota
entre estados (7% ou 12%) só divide o dinheiro (módulo `Icms`). -/
theorem consumidor_paga_a_de_pe (i p1 p2 : Rat) :
    Icms.origem i p1 + Icms.destino i geral p1 p2 = geral * p2 :=
  Icms.total_e_do_destino i geral p1 p2

/-! ## 2. IPVA (Lei 10.849/1992, como fica em 2027 e 2028) -/

inductive Veiculo where
  | onibus | caminhao                      -- art. 12-B, I: 1%
  | gnv                                   -- II: 1,5% até R$ 100 mil
  | carro                                 -- III: 2,4% (demais)
  | moto (cilindrada : Nat)               -- IV: 1% abaixo de 50 cc; 2% a partir de 50 cc
  | carroEletrico | motoEletrica           -- 13-C, XIII (isenta até R$ 150 mil) e 12-B
  deriving DecidableEq, Repr

/-- "Veículo de passageiros" no Código de Trânsito (art. 96, II, "a"): moto, carro; não ônibus. -/
def dePassageiros : Veiculo → Bool
  | .onibus | .caminhao => false
  | _ => true

def ehMoto : Veiculo → Bool
  | .moto _ | .motoEletrica => true
  | _ => false

/-- Art. 12-B, a partir de 2028 (Lei 19.361/2026). Em 2027 (abril a dezembro), o elétrico acima
de R$ 150 mil paga 1%. -/
def aliquotaIpva (ano : Nat) : Veiculo → Rat → Rat
  | .onibus, _ | .caminhao, _ => 1 / 100
  | .gnv, v => if v ≤ 100000 then 15 / 1000 else 24 / 1000
  | .carro, _ => 24 / 1000
  | .moto cc, _ => if cc < 50 then 1 / 100 else 2 / 100
  | .carroEletrico, v => if v ≤ 150000 then 0 else if ano = 2027 then 1 / 100 else 24 / 1000
  | .motoEletrica, v => if v ≤ 150000 then 0 else if ano = 2027 then 1 / 100 else 2 / 100

/-- Arts. 12-G e 12-H: piso de R$ 120 (R$ 72 para moto) até 20 anos; acima de 20 anos, valor
fixo de R$ 120 (R$ 72). -/
def fixo (t : Veiculo) : Rat := if ehMoto t then 72 else 120

def isento (ano : Nat) (t : Veiculo) (v : Rat) : Bool :=
  (t = .carroEletrico ∨ t = .motoEletrica) ∧ v ≤ 150000 ∧ ano ≥ 2027

/-- O IPVA pelo texto da lei de PE. -/
def ipvaLei (ano : Nat) (t : Veiculo) (v : Rat) (idade : Nat) : Rat :=
  if isento ano t v then 0
  else if idade > 20 then fixo t
  else max (fixo t) (aliquotaIpva ano t v * v)

/-- O IPVA com a imunidade da EC 137/2025: veículo de passageiros com 20 anos ou mais não paga.
**Nossa leitura:** moto também é "veículo de passageiros" (Código de Trânsito, art. 96); a
emenda tira só micro-ônibus, ônibus e reboques, que são da mesma lista. -/
def ipvaCF (ano : Nat) (t : Veiculo) (v : Rat) (idade : Nat) : Rat :=
  if idade ≥ 20 ∧ dePassageiros t then 0 else ipvaLei ano t v idade

/-- **Achado:** a lei de PE (texto da Sefaz em 15/12/2026) ainda cobra R$ 120 do carro com mais
de 20 anos e R$ 72 da moto; pela EC 137, não pode cobrar nada. E o carro com exatamente 20 anos
ainda cai na regra comum: um de R$ 15 mil pagaria R$ 360. -/
theorem lei_cobra_o_que_a_constituicao_proibe :
    ipvaLei 2027 .carro 8000 25 = 120 ∧ ipvaCF 2027 .carro 8000 25 = 0 ∧
    ipvaLei 2027 (.moto 150) 3000 25 = 72 ∧
    ipvaLei 2027 .carro 15000 20 = 360 ∧ ipvaCF 2027 .carro 15000 20 = 0 := by native_decide

/-- **Degrau do GNV:** carro a gás de R$ 100.000 paga R$ 1.500; com um centavo a mais, R$ 2.400. -/
theorem degrau_gnv :
    ipvaLei 2028 .gnv 100000 3 = 1500 ∧
    ipvaLei 2028 .gnv (10000001 / 100) 3 - ipvaLei 2028 .gnv 100000 3 > 899 := by native_decide

/-- **Degrau do elétrico (a partir de 2028):** até R$ 150.000 não paga nada; com um centavo a
mais, paga R$ 3.600. -/
theorem degrau_eletrico :
    ipvaLei 2028 .carroEletrico 150000 1 = 0 ∧
    ipvaLei 2028 .carroEletrico (15000001 / 100) 1 > 3600 := by native_decide

/-- O piso de R$ 120: um carro de R$ 3.000 pagaria R$ 72 pela alíquota, mas paga R$ 120 (4%). -/
theorem piso_carro_barato : ipvaLei 2028 .carro 3000 15 = 120 := by native_decide

/-- Locadora (arts. 13-B a 13-E, frota de 30 carros ou mais, motor até 2.0): base reduzida a 75%
**e** alíquota de 1%. **Nossa leitura:** a lei não diz que um exclui o outro, então somam: 0,75%. -/
def ipvaLocadora (v : Rat) : Rat := 1 / 100 * (75 / 100 * v)

/-- O mesmo carro de R$ 100 mil paga R$ 2.400 de uma pessoa e R$ 750 de uma locadora: a pessoa
paga 3,2 vezes mais. -/
theorem locadora :
    ipvaLei 2028 .carro 100000 1 = 2400 ∧ ipvaLocadora 100000 = 750 := by native_decide

/-- Art. 15-A, § 1º: 7% de desconto no carro usado pago à vista. -/
def avista (imposto : Rat) : Rat := imposto * (93 / 100)

/-! ## 3. ITCMD (Lei 13.974/2009, Anexos 2 e 3, desde 1º/1/2026) -/

/-- Anexo 3: isento até R$ 80 mil; 2% até 350 mil; 4% até 550 mil; 6% até 750 mil; 8% acima.
Faixa por faixa (Anexo 2, art. 11, § 1º). -/
def faixas : List (Rat × Rat) := [(80000, 0), (350000, 2/100), (550000, 4/100), (750000, 6/100)]

def itcmd (q : Rat) : Rat := Patrimonio.porFaixas 0 faixas (8 / 100) q

theorem faixas_validas : Patrimonio.Valida (8 / 100) 0 faixas := by
  simp only [Patrimonio.Valida, faixas]; native_decide

/-- **Provado:** o imposto nunca passa de 8% do quinhão (Resolução do Senado 9/1992). -/
theorem itcmd_ate_8 (q : Rat) : itcmd q ≤ 8 / 100 * max 0 q := by
  have := Patrimonio.respeita_teto (8/100) faixas 0 (8/100) q faixas_validas (by grind) (by grind)
  simp only [itcmd]; rwa [show q - 0 = q by grind] at this

/-- A tabela com "parcela a deduzir" do Anexo 3 (art. 11, § 2º). -/
def itcmdTabela (q : Rat) : Rat :=
  if q ≤ 80000 then 0
  else if q ≤ 350000 then 2/100 * q - 1600
  else if q ≤ 550000 then 4/100 * q - 8600
  else if q ≤ 750000 then 6/100 * q - 19600
  else 8/100 * q - 34600

/-- **Provado: a conta da lei fecha.** As "parcelas a deduzir" do Anexo 3 dão exatamente o mesmo
imposto que a conta faixa por faixa, para qualquer valor. -/
theorem parcela_a_deduzir_fecha (q : Rat) : itcmd q = itcmdTabela q := by
  simp only [itcmd, faixas, itcmdTabela, Patrimonio.porFaixas]
  repeat' split
  all_goals grind

/-- **EC 132: PE cumpre a progressividade pelo quinhão.** Uma herança de R$ 2 milhões paga
R$ 125.400 com um herdeiro e R$ 45.600 com quatro (R$ 500 mil cada): cada herdeiro é um fato
gerador (Anexo 2, art. 5º, § 1º). -/
theorem progressivo_por_quinhao :
    itcmd 2000000 = 125400 ∧ 4 * itcmd 500000 = 45600 := by native_decide

/-- **Achado: doações seguidas.** A LC 227/2026 (art. 155) manda somar as doações do mesmo doador
ao mesmo donatário "no prazo definido na legislação ... estadual". A lei nova de PE não define
prazo nenhum, e a isenção de R$ 80 mil é "no ano civil" (Anexo 2, art. 8º, III). Doar R$ 800 mil
de uma vez custa R$ 29.400; em dez doações anuais de R$ 80 mil, nada. Com a soma da LC 227, as
dez parcelas pagariam os mesmos R$ 29.400. -/
theorem doar_aos_poucos :
    itcmd 800000 = 29400 ∧ 10 * itcmd 80000 = 0 ∧
    (Patrimonio.pagamentos itcmd 0 (List.replicate 10 80000)).sum = 29400 := by native_decide

/-! ## 4. Previdência dos servidores (LC 28/2000 com a LC 423/2019) -/

/-- Art. 71: o servidor paga 14% sobre a remuneração inteira (quem entrou antes da previdência
complementar) ou até o teto do INSS (quem entrou depois: art. 70, IV). -/
def servidorAntigo (s : Rat) : Rat := 14 / 100 * s
def servidorNovo (s : Rat) : Rat := 14 / 100 * Inss.ateTeto s

/-- Art. 76: o Estado paga 14% no fundo novo (FUNAPREV) e 28% no antigo (FUNAFIN). -/
def estadoFunaprev (s : Rat) : Rat := 14 / 100 * s
def estadoFunafin (s : Rat) : Rat := 28 / 100 * s

/-- **Provado:** a parte do Estado fica entre uma e duas vezes a do servidor (Lei 9.717,
art. 2º); no fundo antigo, exatamente o dobro. -/
theorem parte_do_estado_valida (s : Rat) (h : 0 ≤ s) :
    Rpps.parteDoEnteValida (servidorAntigo s) (estadoFunaprev s) ∧
    Rpps.parteDoEnteValida (servidorAntigo s) (estadoFunafin s) := by
  simp only [Rpps.parteDoEnteValida, servidorAntigo, estadoFunaprev, estadoFunafin]; grind

/-- PE tem déficit no fundo antigo (R$ 4,1 bilhões em 2025, RREO Anexo 14), então o piso da EC 103
é a alíquota da União (14%). PE cobra 14%: está no piso. -/
theorem no_piso_da_ec103 : (14 / 100 : Rat) ≥ Rpps.pisoDoEnte true := by native_decide

/-- **Alíquota reta × tabela da União:** com R$ 3 mil, o servidor de PE paga R$ 420 e o da União
R$ 248,60; no teto do serviço público (R$ 46.366,19), PE cobra R$ 6.491,27 e a União R$ 7.552,71.
Quem ganha pouco paga mais em PE; quem ganha muito, menos. -/
theorem reta_contra_tabela :
    servidorAntigo 3000 = 420 ∧ Rpps.faixas 3000 < 249 ∧ Rpps.faixas 3000 > 248 ∧
    servidorAntigo Rpps.tetoConstitucional < Rpps.faixas Rpps.tetoConstitucional := by
  native_decide

/-! ## 5. Pessoal e dívida (LRF), saúde e educação: os números de 2025

RGF do 3º quadrimestre de 2025 (Poder Executivo) e RREO Anexo 14 (6º bimestre), no Siconfi.
Valores em centavos de real. -/

/-- Despesa total com pessoal do Executivo e receita corrente líquida ajustada (RGF Anexo 1). -/
def dtp2025 : Rat := 1947495687637 / 100
def rclPessoal2025 : Rat := 4714095272944 / 100
/-- Dívida consolidada líquida e receita corrente líquida ajustada (RGF Anexo 2). -/
def dcl2025 : Rat := 1498151604050 / 100
def rclDivida2025 : Rat := 4718138493344 / 100

/-- **Provado com os números declarados:** o Executivo gasta com pessoal menos que o limite de
49% da receita (LRF, art. 20, II, "c") e abaixo até do alerta (90% do limite, 44,1%). -/
theorem pessoal_2025 :
    dtp2025 < 49 / 100 * rclPessoal2025 ∧ dtp2025 < 90 / 100 * (49 / 100 * rclPessoal2025) ∧
    dtp2025 > 41 / 100 * rclPessoal2025 := by native_decide

/-- **Provado:** a dívida líquida é 32% da receita, muito abaixo das 2 vezes (200%) da Resolução
do Senado 40/2001. -/
theorem divida_2025 :
    dcl2025 < 2 * rclDivida2025 ∧ dcl2025 < 32 / 100 * rclDivida2025 := by native_decide

/-- RREO Anexo 14, como declarado: educação 25,20% (mínimo 25%) e saúde 15,76% (mínimo 12%). O
gasto em educação declarado é R$ 9.991.567.900,80. -/
def educacao2025 : Rat := 999156790080 / 100

/-- **A folga da educação é pequena:** com 25,2%, sobram uns R$ 79 milhões acima do mínimo; como o
percentual vem arredondado (entre 25,15% e 25,25%), a folga fica entre R$ 59 e R$ 99 milhões, num
gasto de R$ 10 bilhões. -/
def folga (gasto pct : Rat) : Rat := gasto - 25 / pct * gasto

theorem folga_educacao :
    folga educacao2025 (2515 / 100) > 59000000 ∧ folga educacao2025 (2525 / 100) < 99000000 ∧
    folga educacao2025 (252 / 10) > 79000000 := by native_decide

end Estados.PE
