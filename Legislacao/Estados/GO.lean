import Legislacao.Estados.SC

/-!
# Goiás: ICMS, IPVA, ITCD, previdência dos servidores, Recuperação Fiscal, Propag e LRF

Textos lidos em 15/12/2026 (detalhes e links em `estados/GO.md`):

- **ICMS, IPVA e ITCD:** Código Tributário do Estado de Goiás (Lei 11.651/1991), texto consolidado da
  Secretaria da Economia: art. 27 (alíquotas do ICMS, com o adicional do Protege Goiás no § 5º e os
  valores por litro de 2026 no § 8º), Anexos I (25%) e VII (adicional de 2%), art. 78 e 79 (ITCD),
  arts. 93 e 94 (IPVA). O site marca o texto revogado com a classe `TextoRevo`, não com risco:
  limpamos as duas marcas.
- **Previdência:** LC 161/2020, art. 18 (texto compilado da Casa Civil até a LC 214/2026; § 2º na
  redação da LC 168/2021).
- **Recuperação Fiscal:** LC 159/2017 (Planalto), arts. 2º, 3º, 4º-A e 9º, redação da LC 178/2021.
- **Propag:** LC 212/2025 (Planalto), arts. 5º e 7º; Nota Técnica STN 2437/2026 (apuração do teto).
- **Gasto e dívida:** as mesmas regras de `Estados.SC` (LRF, Senado, LC 141, CF 212); números de 2025
  do Siconfi.
-/

namespace Estados.GO

/-! ## 1. ICMS (CTE, art. 27) -/

/-- Alíquota geral: 19% desde 1º/4/2024 (Lei 22.460/2023; antes, 17%). -/
def geral : Rat := 19/100

/-- O adicional de 2 pontos do Fundo de Proteção Social (Protege Goiás, art. 27, § 5º): vale para a
gasolina e para os produtos do Anexo VII (bebidas, cerveja, refrigerante, cigarro, perfume,
cosméticos, joias, armas, iates). -/
def protege : Rat := 2/100

inductive Produto where
  | outro
  | bebidaAlcoolicaOuFumo   -- Anexo I (25%) e Anexo VII (+2): cerveja, vinho, cachaça, cigarro
  | armaOuIate              -- Anexo I (25%) e Anexo VII (+2)
  | perfumeOuJoia           -- só no Anexo VII: geral + 2
  | cestaBasica             -- art. 27, II: arroz, feijão, leite, carne, pão… 12%
  | insumoAgropecuario      -- art. 27, VII: 7%
  | energia                 -- os 25% e 27% do texto antigo caíram (LC 194 e STF)
  | telecom                 -- idem
  deriving DecidableEq, Repr

/-- Alíquota interna com o adicional. -/
def aliquota : Produto → Rat
  | .bebidaAlcoolicaOuFumo | .armaOuIate => 25/100 + protege
  | .perfumeOuJoia => geral + protege
  | .cestaBasica => 12/100
  | .insumoAgropecuario => 7/100
  | .outro | .energia | .telecom => geral

/-- Cerveja e cigarro pagam 27%; perfume, 21%; o arroz, 12%. -/
theorem exemplos_aliquota :
    aliquota .bebidaAlcoolicaOuFumo = 27/100 ∧ aliquota .perfumeOuJoia = 21/100 ∧
    aliquota .cestaBasica = 12/100 := by native_decide

/-- Goiás cobra 2 pontos a mais que SC no produto comum (19% × 17%) e na cerveja (27% × 25%). -/
theorem mais_que_sc :
    geral - SC.geral = 2/100 ∧ aliquota .bebidaAlcoolicaOuFumo - SC.aliquota .superfluo = 2/100 := by
  native_decide

/-- **Essencialidade.** O texto antigo cobrava 25% a 27% da energia e da telecomunicação; a LC 194
tirou o efeito em 2022 e o STF declarou inconstitucional a partir de 2024 (ADIs 7122 e 7123). O
texto ainda está no código, com a nota. Hoje as duas pagam a geral. -/
def textoAntigoEnergia : Rat := 27/100  -- art. 27, XI, b, 1 (sem efeito desde 2022)
def textoAntigoTelecom : Rat := 27/100  -- art. 27, XI, a (sem efeito desde 2022)

theorem essencialidade :
    geral < textoAntigoEnergia ∧ aliquota .energia = geral ∧ aliquota .telecom = geral := by
  native_decide

/-- **Combustíveis por litro (art. 27, § 8º, valores de 2026, Lei 23.924/2025):** gasolina e etanol
anidro R$ 1,57 por litro, diesel R$ 1,17 por litro, gás de cozinha R$ 1,47 por quilo. -/
def gasolinaPorLitro : Rat := 157/100
def dieselPorLitro : Rat := 117/100
def glpPorQuilo : Rat := 147/100

def icmsGasolina (litros _preco : Rat) : Rat := gasolinaPorLitro * litros

/-- **O adicional de 2% da gasolina não tem onde incidir.** O § 5º manda somar 2 pontos à alíquota
da gasolina, mas desde 2023 o imposto da gasolina é um valor por litro, que não depende do preço:
50 litros pagam R$ 78,50 a R$ 5 ou a R$ 7 o litro. **Nossa leitura:** o § 5º, para a gasolina,
ficou sem efeito; não vimos o que a Secretaria cobra. -/
theorem gasolina_nao_depende_do_preco (l p q : Rat) : icmsGasolina l p = icmsGasolina l q := rfl

theorem cinquenta_litros : icmsGasolina 50 5 = 785/10 ∧ icmsGasolina 50 7 = 785/10 := by
  native_decide

/-- O etanol hidratado: o texto ainda diz 23% (art. 27, IX, a); a nota da Secretaria diz que vale
14,17% desde julho de 2022 (EC 123). Abaixo da geral. -/
def etanolHidratado : Rat := 1417/10000
theorem etanol_abaixo_da_geral : etanolHidratado < geral := by native_decide

/-- Venda para outro estado (art. 27, IV): 12% para todos. Goiás é Centro-Oeste, e a Resolução do
Senado 22/1989 só dá os 7% a quem vende do Sul e do Sudeste. -/
theorem interestadual_doze : (12/100 : Rat) = Icms.interestadualGeral := by native_decide

/-! ## 2. IPVA (CTE, arts. 93 e 94) -/

inductive Veiculo where
  | onibusOuCaminhao   -- 1,25% (art. 93, I)
  | moto               -- 3% (art. 93, II)
  | carroAte100cv      -- 3% (art. 93, II)
  | utilitario         -- 3,45% (art. 93, III)
  | carroMaisDe100cv   -- 3,75% (art. 93, IV)
  | aviaoOuBarco       -- 3,75% (art. 93, IV)
  deriving DecidableEq, Repr

def aliquotaIpva : Veiculo → Rat
  | .onibusOuCaminhao => 125/10000
  | .moto | .carroAte100cv => 3/100
  | .utilitario => 345/10000
  | .carroMaisDe100cv | .aviaoOuBarco => 375/10000

/-- O carro de passeio, conforme a potência. -/
def carro (cv : Nat) : Veiculo := if cv ≤ 100 then .carroAte100cv else .carroMaisDe100cv

/-- O imposto do ano.
- art. 94, X: 15 anos ou mais de uso, isento (a Constituição só exige 20);
- art. 94, XV (desde 2026): moto até 150 cm³ com 6 anos ou mais, isenta;
- art. 94, § 5º, I: carro novo, no ano da compra, isento **se comprado de loja de Goiás**. -/
def ipva (v : Veiculo) (idade cc : Nat) (novoCompradoEmGoias : Bool) (valor : Rat) : Rat :=
  if idade ≥ 15 then 0
  else if v = .moto ∧ cc ≤ 150 ∧ idade ≥ 6 then 0
  else if idade = 0 ∧ novoCompradoEmGoias then 0
  else aliquotaIpva v * valor

/-- **Degrau da potência:** um carro de R$ 100 mil e 3 anos paga R$ 3.000 com 100 cv e R$ 3.750 com
101 cv. -/
theorem degrau_100_cv :
    ipva (carro 100) 3 0 false 100000 = 3000 ∧ ipva (carro 101) 3 0 false 100000 = 3750 := by
  native_decide

/-- **O carro novo comprado fora não ganha a isenção.** O mesmo carro novo de R$ 100 mil (mais de
100 cv) não paga nada no primeiro ano se comprado numa loja de Goiás e paga R$ 3.750 se comprado em
Brasília. **Nossa leitura:** a Constituição (art. 152) proíbe o estado de tratar diferente um bem
"em razão de sua procedência"; não vimos decisão sobre esta regra. -/
theorem novo_de_fora_paga :
    ipva .carroMaisDe100cv 0 0 true 100000 = 0 ∧ ipva .carroMaisDe100cv 0 0 false 100000 = 3750 := by
  native_decide

/-- **Degrau dos 15 anos:** um carro de R$ 25 mil paga R$ 750 com 14 anos e nada com 15. -/
theorem degrau_15_anos :
    ipva (carro 80) 14 0 false 25000 = 750 ∧ ipva (carro 80) 15 0 false 25000 = 0 := by
  native_decide

/-- O mesmo carro de R$ 100 mil e mais de 100 cv: R$ 3.750 em Goiás, R$ 2 mil em SC, R$ 4 mil em SP.
O caminhão de R$ 300 mil: R$ 3.750 em Goiás e R$ 3 mil em SC. -/
theorem comparacao :
    ipva .carroMaisDe100cv 3 0 false 100000 = 3750 ∧
    SC.ipva .passeio false 3 0 false 100000 = 2000 ∧
    Patrimonio.ipvaSP false .outro 3 100000 = 4000 ∧
    ipva .onibusOuCaminhao 3 0 false 300000 = 3750 ∧
    SC.ipva .carga false 3 0 false 300000 = 3000 := by native_decide

/-- Barco: Goiás cobra 3,75%, a maior alíquota da tabela; SC não cobra nada. -/
theorem barco : ipva .aviaoOuBarco 3 0 false 500000 = 18750 ∧
    SC.ipva .embarcacao false 3 0 false 500000 = 0 := by native_decide

/-! ## 3. ITCD (CTE, arts. 78 e 79) -/

/-- Art. 78 (Lei 19.021, desde 2016): 2% até R$ 25 mil, 4% até R$ 200 mil, 6% até R$ 600 mil,
8% acima, cada uma "sobre o valor que exceder". -/
def tabela : List (Rat × Rat) := [(25000, 2/100), (200000, 4/100), (600000, 6/100)]
def topo : Rat := 8/100

def porFaixas (b : Rat) : Rat := Patrimonio.porFaixas 0 tabela topo b

/-- O imposto de quem recebe `b`.
- art. 79, I: até R$ 20 mil, isento (somando o que recebeu nos últimos 2 anos, parágrafo único);
- art. 79, VI: imóvel até R$ 60 mil, para quem não tem outro, isento. -/
def itcd (imovelSemOutro : Bool) (b : Rat) : Rat :=
  if b ≤ 20000 then 0
  else if imovelSemOutro ∧ b ≤ 60000 then 0
  else porFaixas b

/-- **Goiás já era progressivo antes da EC 132** (desde 2016) e fica no teto de 8% do Senado. -/
theorem tabela_valida : Patrimonio.Valida (8/100) 0 tabela := by
  simp only [Patrimonio.Valida, tabela]; native_decide

theorem nunca_passa_de_8 (b : Rat) : porFaixas b ≤ 8/100 * max 0 (b - 0) :=
  Patrimonio.respeita_teto _ _ _ _ _ tabela_valida (by simp [topo]; native_decide) (by simp [topo])

/-- **Degrau da isenção de R$ 20 mil:** quem recebe R$ 20.000 não paga; com R$ 20.001, paga
R$ 400,02. -/
theorem degrau_20_mil : itcd false 20000 = 0 ∧ itcd false 20001 = 40002/100 := by native_decide

/-- **Degrau do imóvel de R$ 60 mil:** o imóvel de R$ 60 mil não paga; o de R$ 60.001 paga
R$ 1.900,04. -/
theorem degrau_imovel : itcd true 60000 = 0 ∧ itcd true 60001 = 190004/100 := by native_decide

/-- Herança de R$ 1 milhão para um herdeiro: R$ 63.500 em Goiás, R$ 65.600 em SC, R$ 40 mil em SP. -/
theorem um_milhao :
    itcd false 1000000 = 63500 ∧ SC.itcmd false 1000000 = 65600 ∧
    Patrimonio.itcmdSP 1000000 = 40000 := by native_decide

/-- Goiás soma o que a pessoa recebeu em **2 anos** para a isenção de R$ 20 mil; SC soma 12 meses
para o imposto inteiro. Duas doações de R$ 15 mil em menos de 2 anos: a segunda faz o total passar
de R$ 20 mil e paga R$ 700 (o imposto de R$ 30 mil); separadas por mais de 2 anos, nenhuma paga.
**Nossa leitura:** o parágrafo único do art. 79 só fala da isenção; não vimos regra de Goiás que
some as doações para a tabela, como a LC 227 (art. 155) pede. -/
theorem janela_de_2_anos :
    (Patrimonio.pagamentos (itcd false) 0 [15000, 15000]).sum = 700 ∧
    itcd false 15000 + itcd false 15000 = 0 := by native_decide

/-! ## 4. Previdência dos servidores (LC 161/2020, art. 18) -/

/-- Art. 18, I: 14,25% sobre o salário, alíquota única. -/
def aliquotaServidor : Rat := 1425/10000

def ativo (s : Rat) : Rat := aliquotaServidor * s

/-- Art. 18, § 1º, II: quem entrou a partir de 7/7/2017 (previdência complementar), ou optou, paga só
até o teto do INSS. -/
def ativoNovo (s : Rat) : Rat := aliquotaServidor * Inss.ateTeto s

/-- Art. 18, § 2º (LC 168/2021): enquanto houver déficit, aposentado e pensionista pagam sobre o que
passa do maior entre R$ 3.000 e um salário mínimo. -/
def limiteAposentado : Rat := max 3000 Inss.minimo

def aposentado (s : Rat) : Rat :=
  if s ≤ limiteAposentado then 0 else aliquotaServidor * (s - limiteAposentado)

/-- Em 2026 o limite é R$ 3.000 (o mínimo é R$ 1.621). O valor é fixo em reais: quando o mínimo
passar de R$ 3.000, o limite passa a ser o mínimo. -/
theorem limite_2026 : limiteAposentado = 3000 := by native_decide

/-- Aposentado com R$ 6 mil: R$ 427,50 em Goiás, R$ 159,18 em SC, zero na União. -/
theorem aposentado_6_mil :
    aposentado 6000 = 855/2 ∧ SC.aposentado false 6000 = 15918/100 ∧ Rpps.aposentado 6000 = 0 := by
  native_decide

theorem dentro_do_permitido (s : Rat) :
    aposentado s ≤ Rpps.aposentadoComDeficit aliquotaServidor s := by
  have h := limite_2026
  simp only [aposentado, Rpps.aposentadoComDeficit, h, aliquotaServidor, Inss.minimo]
  repeat' split
  all_goals grind

/-- Acima do piso de 14% da EC 103 pela alíquota. Contra a tabela da União, o empate é em
R$ 23.606,64: abaixo disso o servidor de Goiás paga mais que o da União, acima paga menos. -/
theorem acima_do_piso : Rpps.pisoDoEnte true < aliquotaServidor := by native_decide

def empate : Rat := 10622987 / 450

theorem empate_exato : Rpps.faixas empate = ativo empate := by native_decide

theorem go_paga_mais_abaixo (s : Rat) (h0 : 0 < s) (h : s < empate) : Rpps.faixas s < ativo s := by
  simp only [Rpps.faixas, Inss.faixas, Inss.descontoMaximo, Inss.minimo, Inss.fim2, Inss.fim3,
    Inss.teto, Rpps.fim5, Rpps.fim6, Rpps.fim7, ativo, aliquotaServidor, empate] at *
  repeat' split
  all_goals grind

theorem go_paga_menos_acima (s : Rat) (h : empate < s) : ativo s < Rpps.faixas s := by
  simp only [Rpps.faixas, Inss.faixas, Inss.descontoMaximo, Inss.minimo, Inss.fim2, Inss.fim3,
    Inss.teto, Rpps.fim5, Rpps.fim6, Rpps.fim7, ativo, aliquotaServidor, empate] at *
  repeat' split
  all_goals grind

/-- Art. 18, III: o estado paga 28,5% (o dobro) por quem entrou até 6/7/2017 e 14,25% (o mesmo) por
quem entrou depois. -/
theorem patronal_valido (s : Rat) (hs : 0 ≤ s) :
    Rpps.parteDoEnteValida (ativo s) (285/1000 * s) ∧ Rpps.parteDoEnteValida (ativo s) (ativo s) := by
  simp only [Rpps.parteDoEnteValida, ativo, aliquotaServidor]
  constructor <;> constructor <;> grind

/-! ## 5. Regime de Recuperação Fiscal (LC 159/2017), em que Goiás esteve de 2021 a 2025 -/

/-- Art. 3º: pode entrar o estado com (I) receita menor que a dívida consolidada, (II) despesa
corrente acima de 95% da receita **ou** pessoal de pelo menos 60% da receita, e (III) mais
obrigações que caixa livre. Tudo como fração da receita corrente líquida. -/
def habilitado (divida correntes pessoal obrigacoesSobreCaixa : Rat) : Prop :=
  1 < divida ∧ (95/100 < correntes ∨ 60/100 ≤ pessoal) ∧ 1 < obrigacoesSobreCaixa

/-- **A porta do pessoal é o próprio limite da LRF.** O limite de pessoal do estado inteiro é 60% da
receita (LRF art. 19, II). Pela porta do inciso II, b, só entra quem já está no limite ou acima:
abaixo dele, a única porta é a despesa corrente acima de 95%. -/
theorem porta_do_pessoal (d c p o : Rat) (hc : c ≤ 95/100) (h : habilitado d c p o) :
    60/100 ≤ p := by
  simp only [habilitado] at h; grind

/-- Art. 9º, § 1º: no primeiro ano o estado não paga nada da dívida com a União; depois paga pelo
menos 11,11 pontos a mais por ano. Fração paga no ano `n` (0 = primeiro ano), na regra mínima. -/
def fracaoPaga (n : Nat) : Rat := min 1 (1111/10000 * n)

/-- Art. 2º, § 6º: o regime dura no máximo 9 anos. No 9º ano, o estado paga 88,88% da parcela. Nos
9 anos somados, paga 3,9996 parcelas anuais de 9: **menos da metade (44,4%)**; o resto é
refinanciado depois (art. 9º-A). -/
theorem nove_anos :
    fracaoPaga 8 = 8888/10000 ∧
    ((List.range 9).map fracaoPaga).sum = 39996/10000 := by native_decide

/-- **A conta não fecha no centésimo:** 9 aumentos de 11,11 pontos dão 99,99%, não 100%. Mesmo que o
regime durasse 10 anos, a regra mínima nunca chegaria à parcela cheia. -/
theorem nunca_cem : fracaoPaga 9 = 9999/10000 := by native_decide

/-! ## 6. Propag (LC 212/2025), em que Goiás entrou em 24/12/2025 -/

/-- Art. 5º: os caminhos possíveis. Para cada caminho: quanto da dívida o estado abateu com bens
(pontos de %), os juros reais por ano, o aporte anual ao Fundo de Equalização Federativa e o
investimento anual obrigatório no próprio estado, os três em pontos de % do saldo da dívida. -/
structure Caminho where
  abateu : Rat
  juros : Rat
  fundo : Rat
  investe : Rat

def caminhos : List Caminho :=
  [ ⟨20, 0, 1, 1⟩, ⟨10, 0, 3/2, 3/2⟩, ⟨0, 0, 2, 2⟩,      -- inciso II, a, b, c
    ⟨20, 1, 1, 0⟩, ⟨10, 1, 3/2, 1/2⟩, ⟨0, 1, 2, 1⟩,      -- inciso III, a, b, c
    ⟨10, 2, 1, 0⟩, ⟨0, 2, 3/2, 1/2⟩ ]                    -- inciso IV, a, b

def esforco (c : Caminho) : Rat := c.juros + c.fundo + c.investe

/-- **O que a lei esconde: o esforço por ano só depende de quanto o estado abateu.** Somando juros,
aporte ao fundo e investimento obrigatório, todo caminho custa 2% do saldo por ano a quem abateu
20%, 3% a quem abateu 10% e 4% a quem não abateu nada. O que muda entre os caminhos é para onde vai
o dinheiro: para a União (juros), para o fundo de todos os estados, ou para obra no próprio estado. -/
theorem esforco_so_depende_do_abatimento :
    caminhos.all (fun c => esforco c = if c.abateu ≥ 20 then 2 else if c.abateu ≥ 10 then 3 else 4)
      = true := by native_decide

/-- **Degrau do abatimento:** abater 19,99% da dívida em vez de 20% custa 1 ponto do saldo por ano,
durante até 30 anos. Na dívida que Goiás refinanciou (R$ 20,87 bilhões, segundo o governo), 1 ponto
é R$ 208,7 milhões no primeiro ano. -/
theorem degrau_um_ponto : (1 : Rat) / 100 * 20870000000 = 208700000 := by native_decide

/-- Art. 5º, § 2º, IX: quem não fizer o aporte perde a taxa e passa a 4% de juros, para trás. -/
def jurosComCastigo : Rat := 4

/-- Art. 7º: o teto de gastos. A despesa primária do ano seguinte pode crescer a inflação mais 0%,
50% ou 70% do crescimento real da receita, conforme o resultado do ano. -/
def fator (crescimentoReal primario : Rat) : Rat :=
  if crescimentoReal ≤ 0 then 0 else if primario ≤ 0 then 1/2 else 7/10

def limite (anterior ipca crescimentoReal primario : Rat) : Rat :=
  anterior * (1 + ipca) * (1 + fator crescimentoReal primario * crescimentoReal)

/-- Em termos reais, o limite cresce no máximo 70% do que a receita cresce: se a receita sobe 10%
acima da inflação, a despesa pode subir no máximo 7%. Sem crescimento real, a despesa fica parada
em termos reais. -/
theorem cresce_menos_que_a_receita (g r : Rat) (hg : 0 ≤ g) :
    fator g r * g ≤ 7/10 * g ∧ (g ≤ 0 → fator g r * g = 0) := by
  simp only [fator]
  constructor
  · repeat' split
    all_goals grind
  · intro h; simp [h]

/-- Goiás fechou 2025 com resultado primário negativo (−R$ 4,45 bilhões, RREO): o fator do ano
seguinte é 50%. Santa Catarina teve resultado positivo (R$ 107 milhões): se estivesse no Propag,
teria 70%. -/
theorem fator_go_e_sc (g : Rat) (hg : 0 < g) :
    fator g (-4450518914.11) = 1/2 ∧ fator g SC.ano2025.primario = 7/10 := by
  simp only [fator, SC.ano2025]
  have h1 : ¬ g ≤ 0 := by grind
  simp only [h1, ↓reduceIte]
  constructor <;> native_decide

/-- **O ano-base é escolha do estado.** A Nota Técnica STN 2437/2026 deixa o estado escolher o ano-base
do teto entre 2021 e 2024. Como o limite é proporcional ao valor-base, quem escolhe o ano de gasto
mais alto ganha um teto mais alto para sempre. -/
theorem base_maior_teto_maior (b1 b2 ipca g r : Rat) (h : b1 ≤ b2) (hi : 0 ≤ 1 + ipca)
    (hf : 0 ≤ 1 + fator g r * g) : limite b1 ipca g r ≤ limite b2 ipca g r := by
  simp only [limite]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.mul_le_mul_of_nonneg_right h hi) hf

/-! ## 7. LRF em 2025 -/

/-- Goiás em 2025 (RGF do 3º quadrimestre e RREO do 6º bimestre, Siconfi). -/
def ano2025 : SC.Ano where
  rcl := 45360605189.14
  pessoalExecutivo := 18124225657.46
  rclDivida := 45369798234.64
  dcl := 15184347199.87
  saudePct := 15.36
  educacaoPct := 25.71
  primario := -4450518914.11

/-- **Goiás cumpre os limites em 2025**: pessoal do Executivo abaixo do alerta, dívida líquida de
33% da receita (limite 200%), saúde 15,36% e educação 25,71% (por 0,71 ponto). -/
theorem cumpre_2025 : SC.cumpre ano2025 := by native_decide

/-- O relatório de Goiás usa para o Executivo o limite de 48,6%, não os 49% da LRF (art. 20, II, c).
Mesmo pelo limite menor, o pessoal (40,0%) fica abaixo do alerta (43,7%). -/
def limiteExecutivoDeclarado : Rat := 486/1000

theorem abaixo_do_alerta_declarado :
    ano2025.pessoalExecutivo ≤ 90/100 * (limiteExecutivoDeclarado * ano2025.rcl) := by native_decide

/-- A dívida líquida subiu de 24,3% para 33,5% da receita em 2025, porque as deduções (caixa e
créditos) caíram de R$ 17,3 bilhões para R$ 13,2 bilhões. -/
theorem divida_2025 :
    33/100 < ano2025.dcl / ano2025.rclDivida ∧ ano2025.dcl / ano2025.rclDivida < 34/100 := by
  native_decide

end Estados.GO
