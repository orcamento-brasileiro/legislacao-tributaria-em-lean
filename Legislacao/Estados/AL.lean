import Legislacao.Icms
import Legislacao.Patrimonio
import Legislacao.Rpps
import Legislacao.Estados.PE
import Legislacao.Estados.BA
import Legislacao.Estados.PB

/-!
# Alagoas: ICMS, IPVA, ITCD, previdência dos servidores, pessoal e dívida

Textos lidos em 15/12/2026 (detalhes e links em `estados/AL.md`). O site da Secretaria da Fazenda
(`sefaz.al.gov.br`, com os textos consolidados) não abriu: o certificado do site não pôde ser
verificado, e não contornamos. As leis originais de 1989 a 2004 (5.077, 5.900, 6.555 e 6.558) não
estão no sistema da Assembleia (SAPL da ALE-AL); lemos ali cada lei que as alterou e montamos o
texto em vigor. O que só existe em cópia de terceiros fica fora das provas e vai para "O que não
conferimos" na nota.

- **ICMS:** Lei 5.900/1996, art. 17, com as Leis 7.225/2010, 8.779/2022 (geral de 19% e bebida
  alcoólica 27%), 8.967/2023 (lista de 12%), 9.440/2024 (revoga luz acima de 150 kWh, comunicação,
  gasolina e etanol), 9.519/2025 (arma a 12%, art. 17-A), 9.776/2025 (geral de 20,5% desde
  1º/4/2026, cesta básica, gás veicular a 12%) e 9.851/2026.
- **Fundo de pobreza (FECOEP):** Lei 6.558/2004, arts. 2º e 2º-A, com as Leis 7.742/2015,
  7.767/2015, 9.127/2023 e 9.440/2024.
- **IPVA:** Lei 6.555/2004, arts. 6º e 8º, com as Leis 7.745/2015, 7.862/2016, 8.785/2022,
  9.093/2023 e 9.780/2025.
- **ITCD:** Lei 5.077/1989, art. 168, com as Leis 7.861/2016 e 9.440/2024.
- **Previdência:** LC 52/2019, arts. 14 a 16, com as LCs 65/2024 e 71/2025.
- **Dados:** Siconfi (Tesouro), RGF do 3º quadrimestre e RREO Anexo 14 de 2025.

Valores em reais, salvo quando dito.
-/

namespace Estados.AL

/-! ## 1. ICMS -/

/-- Art. 17, I, "b" (Lei 9.776/2025): 20,5% "nos demais casos", desde 1º/4/2026. -/
def geral : Rat := 205 / 1000

/-- A geral de antes: 19% (Lei 8.779/2022), de 1º/4/2023 a 31/3/2026. -/
def geralAntes : Rat := 19 / 100

inductive Produto where
  | geral
  | energiaAte150    -- luz residencial até 150 kWh: geral, sem o 1% do fundo (Lei 6.558, art. 2º-A, § 3º, I, "c")
  | energiaAcima150  -- o item 10 da alínea "a" (25%) foi revogado pela Lei 9.440/2024: geral + 1%
  | telecom          -- alínea "d" (28%) revogada pela Lei 9.440/2024: geral + 1%
  | arma             -- art. 17-A (Lei 9.519/2025): 12%, para qualquer comprador; fundo de 2% (art. 2º, I, "c")
  | embarcacao       -- art. 17, I, "c", 3 (Leis 8.967/2023 e 9.851/2026): iate, lancha, jet ski, 12%; fundo de 2% ("d")
  | ultraleve        -- art. 17, I, "c", 4: 12%; fundo de 2% ("f")
  | transporteAereo  -- art. 17, I, "c", 1: 12% + 1%
  | gasVeicular      -- art. 17, I, "c", 5 (Lei 9.776/2025): 12% + 1%
  | cestaReduzida    -- art. 4º-D, II: arroz, feijão, café, leite em pó, óleo... carga de 7%, sem fundo
  | cestaIsenta      -- art. 4º-D, I: hortifrúti, leite, carnes, sardinha em lata: isentos
  deriving DecidableEq, Repr

/-- A alíquota do art. 17 (ou a carga, na cesta básica), sem o fundo. -/
def aliquotaLei : Produto → Rat
  | .arma | .embarcacao | .ultraleve | .transporteAereo | .gasVeicular => 12 / 100
  | .cestaReduzida => 7 / 100
  | .cestaIsenta => 0
  | _ => geral

/-- O FECOEP: 2 pontos nos itens da lista do art. 2º, I (Lei 7.742/2015); 1 ponto em todo o resto
(art. 2º-A, Lei 7.742/2015), menos cesta básica, remédio, material escolar, refeição, ônibus
intermunicipal e luz residencial até 150 kWh (§ 3º). -/
def fundo : Produto → Rat
  | .arma | .embarcacao | .ultraleve => 2 / 100
  | .energiaAte150 | .cestaReduzida | .cestaIsenta => 0
  | _ => 1 / 100

def aliquotaTotal (p : Produto) : Rat := aliquotaLei p + fundo p

/-- Bebida alcoólica, art. 17, I, "h" (Lei 8.779/2022): 27%. Fica fora de `Produto` porque o fundo
da bebida está no texto original da Lei 6.558, que não achamos em fonte oficial. -/
def bebidaAlcoolica : Rat := 27 / 100

/-- Essencial pela LC 194/2022 (CTN, art. 18-A): combustível, energia, comunicação. -/
def essencial : Produto → Bool
  | .energiaAte150 | .energiaAcima150 | .telecom | .gasVeicular => true
  | _ => false

/-- **Provado:** com o fundo, quem compra uma coisa comum em Alagoas paga 21,5%, não 20,5%. -/
theorem geral_com_fundo : aliquotaTotal .geral = 215 / 1000 := by native_decide

/-- **Achado:** arma, iate, lancha e jet ski pagam 14% (12% + 2 do fundo), menos que a conta de luz
e o telefone (21,5%). Um jet ski de R$ 100 mil paga R$ 14 mil; pela alíquota da luz, pagaria
R$ 21,5 mil. Uma pistola de R$ 5 mil paga R$ 700, R$ 375 a menos que um celular do mesmo preço. -/
theorem iate_e_arma_abaixo_da_luz :
    aliquotaTotal .arma = 14 / 100 ∧ aliquotaTotal .embarcacao = 14 / 100 ∧
    aliquotaTotal .embarcacao < aliquotaTotal .energiaAcima150 ∧
    aliquotaTotal .embarcacao * 100000 = 14000 ∧
    aliquotaTotal .energiaAcima150 * 100000 = 21500 ∧
    (aliquotaTotal .geral - aliquotaTotal .arma) * 5000 = 375 := by native_decide

/-- **Provado:** depois da Lei 9.440/2024, luz e telefone não pagam mais que a geral (LC 194). -/
theorem essencial_nao_passa_da_geral :
    ∀ p : Produto, essencial p = true → aliquotaTotal p ≤ aliquotaTotal .geral := by
  intro p; cases p <;> native_decide

/-- **Achado (nossa leitura):** o 1% do art. 2º-A cai sobre quase tudo, inclusive luz acima de
150 kWh, telefone e gás veicular, que a LC 194 chama de essenciais. O ADCT (art. 82, § 1º) só deixa
o adicional "sobre os produtos e serviços supérfluos". -/
theorem fundo_em_essencial :
    essencial .telecom ∧ fundo .telecom > 0 ∧ essencial .energiaAcima150 ∧
    fundo .energiaAcima150 > 0 ∧ essencial .gasVeicular ∧ fundo .gasVeicular > 0 := by
  native_decide

/-- A conta de luz residencial pela letra: o fundo fica de fora "até 150 kWh mensais"; acima,
**nossa leitura**, vale sobre a conta inteira (a lei não diz "sobre o que passar"). -/
def icmsLuz (kwh preco : Rat) : Rat :=
  if kwh ≤ 150 then geral * (kwh * preco) else (geral + 1 / 100) * (kwh * preco)

/-- **Degrau dos 150 kWh:** a R$ 1 o kWh, 150 kWh pagam R$ 30,75 de ICMS e 151 pagam R$ 32,465.
Um kWh a mais (R$ 1) custa R$ 1,715 de imposto. -/
theorem degrau_150_kwh :
    icmsLuz 150 1 = 3075 / 100 ∧ icmsLuz 151 1 = 32465 / 1000 ∧
    icmsLuz 151 1 - icmsLuz 150 1 = 1715 / 1000 := by native_decide

/-- A cesta básica do art. 4º-D: numa compra de R$ 300 de arroz, feijão e café, R$ 21 de ICMS, em
vez de R$ 64,50 pela geral com o fundo. -/
theorem cesta_basica :
    aliquotaTotal .cestaReduzida * 300 = 21 ∧ aliquotaTotal .geral * 300 = 129 / 2 := by
  native_decide

/-- A bebida alcoólica (27%) paga mais que a arma (12%) e que o iate (12%). -/
theorem bebida_mais_que_arma : bebidaAlcoolica > aliquotaLei .arma + 2 / 100 := by native_decide

/-- **A geral subiu duas vezes em três anos:** 19% em 2023 e 20,5% em 2026. Numa compra de
R$ 1.000, o imposto passa de R$ 190 a R$ 205 (mais R$ 10 do fundo, nos dois casos). -/
theorem geral_subiu : geral - geralAntes = 15 / 1000 ∧ geral * 1000 = 205 ∧ geralAntes * 1000 = 190 := by
  native_decide

/-- **Vizinhos:** a geral de Alagoas é a mesma de Pernambuco e da Bahia (20,5%) e meio ponto acima
da Paraíba. Com o fundo de 1% sobre tudo, numa compra comum de R$ 1.000 o alagoano paga R$ 215;
o paraibano, R$ 200. -/
theorem vizinhos_icms :
    geral = PE.geral ∧ geral = BA.geral ∧ geral > PB.geral ∧
    aliquotaTotal .geral * 1000 = 215 ∧ PB.aliquotaTotal .geral * 1000 = 200 := by native_decide

/-- Na compra de outro estado, o consumidor alagoano paga 20,5% de qualquer jeito; a alíquota
entre estados (7% ou 12%) só divide o dinheiro (módulo `Icms`). -/
theorem consumidor_paga_a_de_alagoas (i p1 p2 : Rat) :
    Icms.origem i p1 + Icms.destino i geral p1 p2 = geral * p2 :=
  Icms.total_e_do_destino i geral p1 p2

/-! ## 2. IPVA (Lei 6.555/2004) -/

inductive Veiculo where
  | carro (hp : Nat)                  -- art. 8º, IV: 2,75% até 80 HP; 3% até 160; 3,25% acima
  | moto (cilindrada : Nat) (unica : Bool)  -- art. 8º, II: 2%, 2,75%, 3,25%; art. 6º, XVI: isenta até 175 cc se o dono não tem outro veículo
  | onibusCaminhao                    -- art. 8º, I: 1%
  | eletrico                          -- art. 8º, III (Lei 9.093/2023): 0,5% e depois 1%; isento no ano da compra
  | hibrido                           -- art. 8º, IV, "e": 0,75% e depois 1,5%; isento no ano da compra
  | gasNatural                        -- art. 8º, IV, "d": 1,5%
  | locadora                          -- art. 8º, § 3º: 1%
  | barcoAviao                        -- art. 8º, I (Lei 7.745/2015): 1% para "aeronave e embarcação"
  deriving DecidableEq, Repr

def dePassageiros : Veiculo → Bool
  | .onibusCaminhao | .barcoAviao => false
  | _ => true

/-- A isenção por idade é só para veículo "de uso terrestre". -/
def terrestre : Veiculo → Bool
  | .barcoAviao => false
  | _ => true

/-- O IPVA pela letra. `idade` em anos desde o veículo novo (0 = ano da compra). Art. 6º, V
(Lei 9.780/2025): isento "com 15 (quinze) ou mais anos de fabricação"; art. 6º, XIV: ciclomotor
até 50 cc isento. -/
def ipvaLei (t : Veiculo) (v : Rat) (idade : Nat) : Rat :=
  if idade ≥ 15 ∧ terrestre t = true then 0 else
  match t with
  | .carro hp => if hp ≤ 80 then 275 / 10000 * v else if hp ≤ 160 then 3 / 100 * v
                 else 325 / 10000 * v
  | .moto cc unica =>
      if cc ≤ 50 ∨ (cc ≤ 175 ∧ unica = true) then 0
      else if cc ≤ 150 then 2 / 100 * v else if cc ≤ 400 then 275 / 10000 * v
      else 325 / 10000 * v
  | .onibusCaminhao => 1 / 100 * v
  | .eletrico => if idade = 0 then 0 else if idade = 1 then 5 / 1000 * v else 1 / 100 * v
  | .hibrido => if idade = 0 then 0 else if idade = 1 then 75 / 10000 * v else 15 / 1000 * v
  | .gasNatural => 15 / 1000 * v
  | .locadora => 1 / 100 * v
  | .barcoAviao => 1 / 100 * v

/-- Com a EC 137/2025: veículo de passageiros com 20 anos ou mais não paga. -/
def ipvaCF (t : Veiculo) (v : Rat) (idade : Nat) : Rat :=
  if idade ≥ 20 ∧ dePassageiros t = true then 0 else ipvaLei t v idade

/-- **Provado: Alagoas cumpre a EC 137 com folga.** A isenção começa aos 15 anos e vale para todo
veículo terrestre, então a lei e a Constituição dão o mesmo valor em todo caso. -/
theorem lei_igual_constituicao (t : Veiculo) (v : Rat) (idade : Nat) :
    ipvaCF t v idade = ipvaLei t v idade := by
  unfold ipvaCF
  split
  · next h =>
    have h15 : idade ≥ 15 := by omega
    have ht : terrestre t = true := by cases t <;> simp_all [dePassageiros, terrestre]
    simp only [ipvaLei, h15, ht, and_self, ↓reduceIte]
  · rfl

/-- **Degrau de idade:** um carro popular de R$ 20 mil paga R$ 550 com 14 anos e nada com 15. -/
theorem degrau_15_anos : ipvaLei (.carro 80) 20000 14 = 550 ∧ ipvaLei (.carro 80) 20000 15 = 0 := by
  native_decide

/-- **Degrau de potência:** dois carros de R$ 60 mil, um de 80 HP e outro de 81 HP: R$ 1.650 e
R$ 1.800. -/
theorem degrau_80_hp : ipvaLei (.carro 80) 60000 1 = 1650 ∧ ipvaLei (.carro 81) 60000 1 = 1800 := by
  native_decide

/-- **Achado: a moto isenta depende do resto da garagem.** A moto de 160 cc e R$ 20 mil não paga
nada se for o único veículo do dono; se ele tiver também um carro, paga R$ 550. -/
theorem moto_e_a_garagem :
    ipvaLei (.moto 160 true) 20000 1 = 0 ∧ ipvaLei (.moto 160 false) 20000 1 = 550 ∧
    ipvaLei (.moto 176 true) 20000 1 = 550 := by native_decide

/-- **Achado: o iate paga menos IPVA que o carro popular.** Lancha, iate, jet ski e avião pagam 1%
(art. 8º, I). Uma lancha de R$ 300 mil paga R$ 3 mil; um carro de R$ 300 mil e mais de 160 HP,
R$ 9.750. Com o ICMS de 14% na compra (seção 1), o barco é o bem de luxo mais barato de ter. -/
theorem iate_paga_um_por_cento :
    ipvaLei .barcoAviao 300000 1 = 3000 ∧ ipvaLei (.carro 200) 300000 1 = 9750 ∧
    ipvaLei .barcoAviao 300000 20 = 3000 := by native_decide

/-- **Achado:** a locadora paga 1%, um terço do que paga o dono de um carro igual de 100 HP. Num
carro de R$ 100 mil: R$ 1.000 contra R$ 3.000. -/
theorem locadora_paga_um_terco :
    ipvaLei .locadora 100000 1 = 1000 ∧ ipvaLei (.carro 100) 100000 1 = 3000 := by native_decide

/-- O elétrico de R$ 500 mil: nada no ano da compra, R$ 2.500 no ano seguinte e R$ 5.000 depois.
Na Paraíba, nada; em Pernambuco, R$ 12 mil; na Bahia, R$ 12,5 mil. -/
theorem eletrico :
    ipvaLei .eletrico 500000 0 = 0 ∧ ipvaLei .eletrico 500000 1 = 2500 ∧
    ipvaLei .eletrico 500000 2 = 5000 ∧ PB.ipvaLei .eletrico 500000 1 = 0 ∧
    PE.ipvaLei 2028 .carroEletrico 500000 1 = 12000 ∧ BA.ipva .eletrico 500000 0 = 12500 := by
  native_decide

/-- **Vizinhos:** o carro de R$ 80 mil paga R$ 2.200 (até 80 HP) ou R$ 2.400 (até 160 HP) em
Alagoas; R$ 2.000 na Paraíba e na Bahia; R$ 1.920 em Pernambuco. -/
theorem vizinhos_ipva :
    ipvaLei (.carro 80) 80000 1 = 2200 ∧ ipvaLei (.carro 120) 80000 1 = 2400 ∧
    PB.ipvaLei .carro 80000 1 = 2000 ∧ BA.ipva .carro 80000 1 = 2000 ∧
    PE.ipvaLei 2028 .carro 80000 1 = 1920 := by native_decide

/-! ## 3. ITCD (Lei 5.077/1989, art. 168, com a Lei 9.440/2024) -/

/-- Art. 168, I, herança: 4% "caso a parcela da base de cálculo (quinhão) seja até R$ 1.000.000";
6% se passar de R$ 1 milhão "e até R$ 10.000.000"; 8% acima. Pela letra, a alíquota vale sobre o
quinhão inteiro (degrau). -/
def heranca (q : Rat) : Rat :=
  if q ≤ 0 then 0 else if q ≤ 1000000 then 4 / 100 * q
  else if q ≤ 10000000 then 6 / 100 * q else 8 / 100 * q

/-- Art. 168, II, doação: 1% até R$ 50 mil; 1,5% até R$ 100 mil; 2% acima, também em degrau. -/
def doacao (b : Rat) : Rat :=
  if b ≤ 0 then 0 else if b ≤ 50000 then 1 / 100 * b
  else if b ≤ 100000 then 15 / 1000 * b else 2 / 100 * b

/-- A LC 227/2026 (art. 156, § 2º) manda cada alíquota valer só "naquilo que a exceder" a faixa
anterior. As mesmas faixas de Alagoas, lidas assim: -/
def herancaFaixas (q : Rat) : Rat :=
  Patrimonio.porFaixas 0 [(1000000, 4 / 100), (10000000, 6 / 100)] (8 / 100) q

def doacaoFaixas (b : Rat) : Rat :=
  Patrimonio.porFaixas 0 [(50000, 1 / 100), (100000, 15 / 1000)] (2 / 100) b

theorem faixas_validas :
    Patrimonio.Valida (8 / 100) 0 [(1000000, 4 / 100), (10000000, 6 / 100)] ∧
    Patrimonio.Valida (8 / 100) 0 [(50000, 1 / 100), (100000, 15 / 1000)] := by
  simp only [Patrimonio.Valida]; native_decide

/-- **Provado:** pela letra, o imposto nunca passa de 8% (Resolução do Senado 9/1992); na doação,
nunca passa de 2%. -/
theorem teto (b : Rat) (h : 0 ≤ b) : heranca b ≤ 8 / 100 * b ∧ doacao b ≤ 2 / 100 * b := by
  simp only [heranca, doacao]
  constructor <;> (repeat' split) <;> grind

/-- **Provado:** lida por faixas (LC 227), a herança nunca paga mais que pela letra. -/
theorem faixas_nunca_mais (q : Rat) : herancaFaixas q ≤ heranca q := by
  simp only [herancaFaixas, heranca, Patrimonio.porFaixas]
  repeat' split
  all_goals grind

/-- **Degrau de R$ 1 milhão:** o quinhão de R$ 1 milhão paga R$ 40 mil; o de R$ 1.000.001, pela
letra, R$ 60.000,06. Por faixas, pagaria R$ 40.000,06. -/
theorem degrau_1_milhao :
    heranca 1000000 = 40000 ∧ heranca 1000001 = 6000006 / 100 ∧
    herancaFaixas 1000001 = 4000006 / 100 := by native_decide

/-- **Achado: herdar mais e ficar com menos.** Pela letra, quem herda qualquer quinhão entre
R$ 1 milhão e R$ 1,021 milhão fica, depois do imposto, com menos do que quem herda R$ 1 milhão
exatos. -/
theorem herdar_mais_ficar_com_menos (q : Rat) (h1 : 1000000 < q) (h2 : q < 1021276) :
    q - heranca q < 1000000 - heranca 1000000 := by
  simp only [heranca]
  repeat' split
  all_goals grind

/-- **Provado: Alagoas cobra pelo quinhão, como manda a EC 132.** Uma herança de R$ 2 milhões
dividida entre quatro filhos paga R$ 80 mil; com um herdeiro só, R$ 120 mil. Na Paraíba, que soma
o monte, os quatro pagam R$ 129.500. -/
theorem pelo_quinhao :
    4 * heranca 500000 = 80000 ∧ heranca 2000000 = 120000 ∧ PB.heranca 2000000 = 129500 := by
  native_decide

/-- **Achado:** doar sai pela metade de herdar. R$ 1 milhão doado paga R$ 20 mil; herdado,
R$ 40 mil. Na Paraíba, a mesma doação paga R$ 37.500. -/
theorem doar_pela_metade :
    doacao 1000000 = 20000 ∧ heranca 1000000 = 40000 ∧ PB.doacao 1000000 = 37500 := by
  native_decide

/-- **Doações seguidas.** O parágrafo único, I, do art. 168 soma as doações entre as mesmas
pessoas "nos últimos 12 (doze) meses". Três doações de R$ 100 mil no mesmo ano pagam o mesmo que
uma de R$ 300 mil (R$ 6 mil); uma por ano, sem soma, R$ 4.500. Seis de R$ 50 mil, uma por ano,
pagam R$ 3 mil: metade. -/
theorem doar_aos_poucos :
    (Patrimonio.pagamentos doacao 0 (List.replicate 3 100000)).sum = 6000 ∧
    doacao 300000 = 6000 ∧ 3 * doacao 100000 = 4500 ∧ 6 * doacao 50000 = 3000 := by
  native_decide

/-- **Vizinhos:** quem herda R$ 500 mil paga R$ 20 mil em Alagoas, R$ 19.500 na Paraíba, R$ 11.400
em Pernambuco e R$ 40 mil na Bahia. Quem herda R$ 100 mil paga R$ 4 mil em Alagoas, R$ 2 mil na
Paraíba, R$ 400 em Pernambuco e nada na Bahia. -/
theorem vizinhos_itcd :
    heranca 500000 = 20000 ∧ PB.heranca 500000 = 19500 ∧ PE.itcmd 500000 = 11400 ∧
    BA.heranca 500000 = 40000 ∧
    heranca 100000 = 4000 ∧ PB.heranca 100000 = 2000 ∧ PE.itcmd 100000 = 400 ∧
    BA.heranca 100000 = 0 := by native_decide

/-! ## 4. Previdência dos servidores (LC 52/2019, arts. 14 a 16) -/

/-- Art. 14, I: o servidor paga 14% "sobre a totalidade da remuneração do cargo efetivo". -/
def servidor (s : Rat) : Rat := 14 / 100 * s

/-- Art. 15: o Estado paga 28% no Fundo Financeiro (o antigo). Art. 16 (LC 65/2024): 15% no Fundo
Previdenciário (o novo; era 14%). -/
def estadoFinanceiro (s : Rat) : Rat := 28 / 100 * s
def estadoPrevidenciario (s : Rat) : Rat := 15 / 100 * s

/-- LC 71/2025, art. 2º, I, "a": contribuição extra do Executivo para o déficit, "até duas vezes"
a alíquota do art. 15, por 8 anos. A alíquota exata sai por decreto (não lido). -/
def extraMaximo (s : Rat) : Rat := 2 * (28 / 100) * s

/-- **Provado:** a parte ordinária do Estado fica entre uma e duas vezes a do servidor (Lei 9.717,
art. 2º). -/
theorem parte_do_estado_valida (s : Rat) (h : 0 ≤ s) :
    Rpps.parteDoEnteValida (servidor s) (estadoFinanceiro s) ∧
    Rpps.parteDoEnteValida (servidor s) (estadoPrevidenciario s) := by
  simp only [Rpps.parteDoEnteValida, servidor, estadoFinanceiro, estadoPrevidenciario]; grind

/-- **Provado:** com o extra no máximo, para cada R$ 100 de salário no fundo antigo entram até
R$ 98: R$ 14 do servidor, R$ 28 do Estado e mais R$ 56 de extra. -/
theorem ate_98_por_100 :
    servidor 100 + estadoFinanceiro 100 + extraMaximo 100 = 98 := by native_decide

/-- Alagoas tem déficit, então o piso da EC 103 é 14%. Cobra 14%: está no piso. -/
theorem no_piso_da_ec103 : (14 / 100 : Rat) ≥ Rpps.pisoDoEnte true := by native_decide

/-- Reta × tabela da União: igual à Paraíba, acima de R$ 21.300 o servidor alagoano paga menos que
o federal. -/
theorem abaixo_da_uniao (s : Rat) (h : 21300 ≤ s) : servidor s < Rpps.faixas s := by
  have := PB.abaixo_da_uniao s h
  simpa [servidor, PB.servidor] using this

/-- Art. 14, II: aposentado e pensionista pagam 14% "sobre a parcela dos proventos ou pensão que
for superior ao valor do salário mínimo". É a regra do déficit da Constituição (art. 149, § 1º-A). -/
def aposentado (s : Rat) : Rat := Rpps.aposentadoComDeficit (14 / 100) s

/-- **Achado: o aposentado alagoano paga a partir do salário mínimo.** Com R$ 5 mil, paga R$ 473,06;
na Paraíba e na União, nada. Com R$ 10 mil, paga R$ 1.173,06: mais de cinco vezes o da Paraíba
(R$ 213,42) e o da União (R$ 221,05), e mais que o da Bahia (R$ 719,18), que cobra acima de três
mínimos. -/
theorem aposentado_alagoano :
    aposentado 5000 = 47306 / 100 ∧ PB.aposentado 5000 = 0 ∧ Rpps.aposentado 5000 = 0 ∧
    aposentado 10000 = 117306 / 100 ∧ BA.aposentado 10000 = 71918 / 100 ∧
    aposentado 10000 > 5 * PB.aposentado 10000 ∧ aposentado 10000 > 5 * Rpps.aposentado 10000 := by
  native_decide

/-! ## 5. Pessoal e dívida (LRF), saúde, educação e resultado: os números de 2025

RGF do 3º quadrimestre de 2025 (Poder Executivo) e RREO Anexo 14 (6º bimestre), no Siconfi. -/

/-- Despesa total com pessoal do Executivo e receita corrente líquida ajustada (RGF Anexo 1). -/
def dtp2025 : Rat := 730476826773 / 100
def rclPessoal2025 : Rat := 1884197442643 / 100

/-- **Provado:** o Executivo gastou 38,77% da receita com pessoal, abaixo do alerta (44,1%). A
Paraíba, com 44,74%, passou do alerta. -/
theorem pessoal_2025 :
    PB.situacao dtp2025 rclPessoal2025 = .dentro ∧
    PB.situacao PB.dtp2025 PB.rclPessoal2025 = .alerta ∧
    dtp2025 < 3877 / 10000 * rclPessoal2025 ∧ dtp2025 > 3876 / 10000 * rclPessoal2025 := by
  native_decide

/-- Dívida consolidada líquida (RGF Anexo 2): no fim de 2024 e no fim de 2025. -/
def dcl2024 : Rat := 1282631922178 / 100
def dcl2025 : Rat := 1354974192048 / 100
def rclDivida2025 : Rat := 1896358053743 / 100

/-- **Provado: a dívida de Alagoas é a maior do trio, mas longe do limite.** R$ 13,5 bilhões,
71,45% da receita (limite de 200%, Resolução do Senado 40/2001). Subiu R$ 723 milhões em 2025. Na
Paraíba, a dívida líquida é 3,2% da receita. -/
theorem divida_2025 :
    dcl2025 < 2 * rclDivida2025 ∧ dcl2025 > 71 / 100 * rclDivida2025 ∧
    dcl2025 - dcl2024 > 723000000 ∧ dcl2025 - dcl2024 < 724000000 ∧
    PB.dcl2025 < 4 / 100 * PB.rclDivida2025 := by native_decide

/-- RREO Anexo 14, resultado primário: a meta era um déficit de R$ 1,926 bilhão; deu superávit de
R$ 798 milhões. -/
def metaPrimario2025 : Rat := -1926220505
def primario2025 : Rat := 79805012133 / 100

/-- **A meta foi batida com folga** (R$ 2,72 bilhões melhor). **Achado (forma):** o Anexo 14 diz que
o resultado foi "41,43%" da meta; com a meta negativa e o resultado positivo, a conta dá −41,43%. -/
theorem primario_acima_da_meta :
    primario2025 > 0 ∧ primario2025 - metaPrimario2025 > 2724000000 ∧
    primario2025 / metaPrimario2025 < -4143 / 10000 ∧
    primario2025 / metaPrimario2025 > -4144 / 10000 := by native_decide

/-- Fundo Financeiro dos servidores civis em 2025 (RREO Anexo 14). -/
def receitaPrevidencia2025 : Rat := 137972655613 / 100
def despesaPrevidencia2025 : Rat := 233809763692 / 100

/-- **O fundo antigo pagou R$ 958 milhões a mais do que recebeu** (mais R$ 899 milhões de falta no
dos militares). Para cada R$ 1 que entra, saem R$ 1,69. Na Paraíba, saem mais de R$ 3. -/
theorem previdencia_2025 :
    despesaPrevidencia2025 - receitaPrevidencia2025 > 958000000 ∧
    despesaPrevidencia2025 > 169 / 100 * receitaPrevidencia2025 ∧
    despesaPrevidencia2025 < 170 / 100 * receitaPrevidencia2025 := by native_decide

/-- Educação 25,16% e saúde 13,38%, como declarados. A educação ficou 0,16 ponto acima do mínimo:
pela conta com o próprio percentual, uns R$ 28 milhões de folga. -/
def educacao2025 : Rat := 439567635732 / 100

theorem minimos_2025 :
    (25 : Rat) ≤ 2516 / 100 ∧ (12 : Rat) ≤ 1338 / 100 ∧
    educacao2025 - 25 / 100 * (educacao2025 / (2516 / 10000)) > 27000000 ∧
    educacao2025 - 25 / 100 * (educacao2025 / (2516 / 10000)) < 29000000 := by native_decide

end Estados.AL
