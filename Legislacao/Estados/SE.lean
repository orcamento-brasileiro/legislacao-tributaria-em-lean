import Legislacao.Icms
import Legislacao.Patrimonio
import Legislacao.Rpps
import Legislacao.Estados.PE
import Legislacao.Estados.BA
import Legislacao.Estados.PB
import Legislacao.Estados.AL

/-!
# Sergipe: ICMS, IPVA, ITCMD, previdência dos servidores, pessoal e dívida

Textos lidos em 15/12/2026 (detalhes e links em `estados/SE.md`), na versão compilada que a
Assembleia Legislativa publica (ALESE Legis), com a nota de cada lei que mudou cada inciso. O
portal de legislação da Secretaria da Fazenda (`legislacao.sefaz.se.gov.br`) respondeu "proibido"
(403); a página inicial da Fazenda abriu e dela tiramos a UFP/SE de dezembro de 2026.

- **ICMS:** Lei 3.796/1996, art. 18 (compilada até a Lei 9.577/2024): geral de 19% (Leis
  9.120/2022 e 9.176/2023), 28% para supérfluos (Lei 9.176/2023), cerveja com suco de laranja a
  13% (Lei 8.895/2021).
- **Fundo de pobreza (FECOEP):** Lei 4.731/2002, arts. 2º a 2º-C (compilada até a Lei 9.348/2023).
- **IPVA:** Lei 7.655/2013, arts. 6º e 9º (compilada até a Lei 9.578/2024).
- **ITCMD:** Lei 7.724/2013, arts. 13 e 14 (compilada até a Lei 9.774/2025).
- **Previdência:** LC 113/2005, arts. 94 e 95 (compilada até a LC 449/2026).
- **Dados:** Siconfi (Tesouro), RGF do 2º e 3º quadrimestres e RREO Anexo 14 de 2025.

Valores em reais, salvo quando dito.
-/

namespace Estados.SE

/-! ## 1. ICMS -/

/-- Art. 18, I, "j": 19% "com as demais operações e prestações não especificadas". O compilado
mostra 18% (Lei 8.039/2015), 22% (Lei 9.120/2022) e 19% (Lei 9.176/2023). -/
def geral : Rat := 19 / 100

inductive Produto where
  | geral
  | energiaAte50    -- art. 18, I, "a", 1.1: residencial até 50 kWh, 0%
  | energia         -- "a", 1.2 e 2: residencial acima de 50 kWh e comercial, 19% (Lei 9.176/2023)
  | telecom         -- "c", 2: 19% (Lei 9.176/2023)
  | cigarro         -- "d", 1: 28% (Lei 8.039/2015)
  | bebida          -- "d", 4: bebidas alcoólicas em geral, 25%; "d", 21: cerveja e chope, 25%
  | cervejaLaranja  -- "m" (Lei 8.895/2021): cerveja com 0,35% de suco de laranja, em vidro ou lata, 13%
  | ultraleve       -- "d", 7: 28% (Lei 9.176/2023)
  | embarcacao      -- "d", 8: barco, iate, jet ski, 28% (Lei 9.176/2023)
  | arma            -- "d", 9: 28%, menos as das polícias, bombeiros, guardas e Forças Armadas
  | joia            -- "d", 10: 28%
  | perfume         -- "d", 11: 25%
  | videogame       -- "d", 16: 25%
  | fogos           -- "d", 18: 25%
  | erotico         -- "d", 22: 28%
  | aviao           -- "d", 24 (Lei 9.176/2023): avião e helicóptero particular, 28%
  | sauna           -- "d", 25 (Lei 9.176/2023): 28%
  | refrigerante    -- geral, mas no fundo (Lei 4.731, art. 2º, § 2º, XXI)
  | racaoPet        -- geral, mas no fundo (XVII)
  | cestaBasica     -- "h": 12% (Lei 4.341/2000)
  | informatica     -- "i": 17%
  deriving DecidableEq, Repr

/-- A alíquota do art. 18, sem o fundo. -/
def aliquotaLei : Produto → Rat
  | .energiaAte50 => 0
  | .cigarro | .ultraleve | .embarcacao | .arma | .joia | .erotico | .aviao | .sauna => 28 / 100
  | .bebida | .perfume | .videogame | .fogos => 25 / 100
  | .cervejaLaranja => 13 / 100
  | .cestaBasica => 12 / 100
  | .informatica => 17 / 100
  | _ => geral

/-- Lei 4.731/2002, art. 2º: mais 2 pontos na venda ao consumidor final dos itens do § 2º (fumo,
bebida e cerveja, ultraleve, barco, arma, joia, perfume, fogos, videogame, ração de bicho,
erótico, refrigerante, avião, sauna). Energia (XII), comunicação (XI) e gasolina (V) saíram da
lista (Leis 9.177/2023 e 9.348/2023). O 1% do art. 2º-A, "sobre as mercadorias e serviços
supérfluos ... nos termos do Decreto", fica fora: depende do decreto, que não lemos. -/
def fundo : Produto → Rat
  | .cigarro | .bebida | .cervejaLaranja | .ultraleve | .embarcacao | .arma | .joia | .perfume
  | .videogame | .fogos | .erotico | .aviao | .sauna | .refrigerante | .racaoPet => 2 / 100
  | _ => 0

def aliquotaTotal (p : Produto) : Rat := aliquotaLei p + fundo p

def essencial : Produto → Bool
  | .energiaAte50 | .energia | .telecom => true
  | _ => false

/-- **Provado:** nada passa de 30% (28% + 2 do fundo). -/
theorem maior_aliquota : ∀ p : Produto, aliquotaTotal p ≤ 30 / 100 := by
  intro p; cases p <;> native_decide

/-- **Provado:** luz e telefone pagam no máximo a geral e ficam fora do fundo de 2 pontos (LC 194
e ADCT, art. 82, § 1º). -/
theorem essencial_sem_fundo :
    ∀ p : Produto, essencial p = true → aliquotaTotal p ≤ geral ∧ fundo p = 0 := by
  intro p; cases p <;> native_decide

/-- **Achado: a geral mais baixa da vizinhança.** 19%, contra 20% na Paraíba e 20,5% em Alagoas,
Pernambuco e Bahia. Numa compra comum de R$ 1.000: R$ 190 em Sergipe, R$ 215 em Alagoas (com o
fundo de 1% sobre tudo). -/
theorem geral_mais_baixa :
    geral < PB.geral ∧ PB.geral < AL.geral ∧ AL.geral = PE.geral ∧ AL.geral = BA.geral ∧
    aliquotaTotal .geral * 1000 = 190 ∧ AL.aliquotaTotal .geral * 1000 = 215 := by native_decide

/-- **Achado: o mesmo jet ski, do outro lado do rio São Francisco.** Em Sergipe, barco e arma pagam
30%; em Alagoas, 14%. Um jet ski de R$ 100 mil paga R$ 30 mil de ICMS em Sergipe e R$ 14 mil em
Alagoas; uma pistola de R$ 5 mil, R$ 1.500 e R$ 700. Na Paraíba, a arma paga 27%. -/
theorem jet_ski_dos_dois_lados :
    aliquotaTotal .embarcacao * 100000 = 30000 ∧ AL.aliquotaTotal .embarcacao * 100000 = 14000 ∧
    aliquotaTotal .arma * 5000 = 1500 ∧ AL.aliquotaTotal .arma * 5000 = 700 ∧
    PB.aliquotaTotal .arma = 27 / 100 := by native_decide

/-- **Achado: a cerveja com suco de laranja.** A alínea "m" (Lei 8.895/2021) dá 13% à cerveja
"que contenha, no mínimo, 0,35%" de suco de laranja, em vidro ou lata. Com o fundo, 15% contra 27%
da cerveja comum: em R$ 1.000 de cerveja, R$ 150 contra R$ 270. -/
theorem cerveja_com_laranja :
    aliquotaTotal .cervejaLaranja = 15 / 100 ∧ aliquotaTotal .bebida = 27 / 100 ∧
    (aliquotaTotal .bebida - aliquotaTotal .cervejaLaranja) * 1000 = 120 := by native_decide

/-- A conta de luz residencial pela letra: "consumo até 50 kW" 0%; acima, 19% (**nossa leitura**:
sobre a conta inteira, a lei dá a alíquota por faixa de consumo, não por parcela). -/
def icmsLuz (kwh preco : Rat) : Rat := if kwh ≤ 50 then 0 else geral * (kwh * preco)

/-- **Degrau dos 50 kWh:** a R$ 1 o kWh, 50 kWh não pagam nada; 51 kWh pagam R$ 9,69. -/
theorem degrau_50_kwh : icmsLuz 50 1 = 0 ∧ icmsLuz 51 1 = 969 / 100 := by native_decide

/-- A cesta básica paga 12% em Sergipe e tem carga de 7% em Alagoas: R$ 36 e R$ 21 numa compra de
R$ 300. -/
theorem cesta_basica :
    aliquotaTotal .cestaBasica * 300 = 36 ∧ AL.aliquotaTotal .cestaReduzida * 300 = 21 := by
  native_decide

/-- Refrigerante e ração de bicho pagam 21% (geral + 2 do fundo), mais que a luz (19%). -/
theorem refrigerante_e_racao :
    aliquotaTotal .refrigerante = 21 / 100 ∧ aliquotaTotal .racaoPet = 21 / 100 ∧
    aliquotaTotal .energia = 19 / 100 := by native_decide

/-- Na compra de outro estado, o consumidor sergipano paga 19% de qualquer jeito (módulo `Icms`). -/
theorem consumidor_paga_a_de_sergipe (i p1 p2 : Rat) :
    Icms.origem i p1 + Icms.destino i geral p1 p2 = geral * p2 :=
  Icms.total_e_do_destino i geral p1 p2

/-! ## 2. IPVA (Lei 7.655/2013) -/

inductive Veiculo where
  | carro                          -- art. 9º, IV e VI: 2,5%; 3% "com valor venal a partir de R$ 120.000"
  | moto (cilindrada : Nat) (rodeBem : Bool)  -- art. 9º, III: 2%; art. 6º, V e V-A: isenta até 50 cc, e até 165 cc no programa Rode Bem
  | onibusCaminhao                 -- art. 9º, I: 1%
  | caminhaoGas                    -- art. 9º, § 1º-A (Lei 8.609/2019): 0,2% com GNV ou GNL
  | barco                          -- art. 9º, V: 3,5% para "embarcações recreativas ou esportivas, inclusive Jet ski"
  | aviao                          -- art. 9º, II: 1,5%
  | locadora                       -- art. 9º, § 2º: 1%
  deriving DecidableEq, Repr

def dePassageiros : Veiculo → Bool
  | .onibusCaminhao | .caminhaoGas | .barco | .aviao => false
  | _ => true

def terrestre : Veiculo → Bool
  | .barco | .aviao => false
  | _ => true

/-- O IPVA pela letra. Art. 6º, X: isento "o veículo de uso terrestre com mais de 15 (quinze) anos
de fabricação". Não há isenção para elétrico: paga como carro. -/
def ipvaLei (t : Veiculo) (v : Rat) (idade : Nat) : Rat :=
  if idade > 15 ∧ terrestre t = true then 0 else
  match t with
  | .carro => if v ≥ 120000 then 3 / 100 * v else 25 / 1000 * v
  | .moto cc rodeBem => if cc ≤ 50 ∨ (cc ≤ 165 ∧ rodeBem = true) then 0 else 2 / 100 * v
  | .onibusCaminhao => 1 / 100 * v
  | .caminhaoGas => 2 / 1000 * v
  | .barco => 35 / 1000 * v
  | .aviao => 15 / 1000 * v
  | .locadora => 1 / 100 * v

/-- Com a EC 137/2025: veículo de passageiros com 20 anos ou mais não paga. -/
def ipvaCF (t : Veiculo) (v : Rat) (idade : Nat) : Rat :=
  if idade ≥ 20 ∧ dePassageiros t = true then 0 else ipvaLei t v idade

/-- **Provado: Sergipe cumpre a EC 137 com folga** (isenta aos 16 anos todo veículo terrestre). -/
theorem lei_igual_constituicao (t : Veiculo) (v : Rat) (idade : Nat) :
    ipvaCF t v idade = ipvaLei t v idade := by
  unfold ipvaCF
  split
  · next h =>
    have h15 : idade > 15 := by omega
    have ht : terrestre t = true := by cases t <;> simp_all [dePassageiros, terrestre]
    simp only [ipvaLei, h15, ht, and_self, ↓reduceIte]
  · rfl

/-- **Degrau dos R$ 120 mil:** o carro de R$ 119.999 paga R$ 2.999,975; o de R$ 120.000, R$ 3.600.
R$ 1 a mais no preço custa R$ 600 de imposto por ano. -/
theorem degrau_120_mil :
    ipvaLei .carro 119999 1 = 2999975 / 1000 ∧ ipvaLei .carro 120000 1 = 3600 := by native_decide

/-- **Provado:** de R$ 120 mil para cima, nenhum carro (até 15 anos) paga menos de R$ 3.600; o de
R$ 119.999 paga R$ 3 mil. -/
theorem degrau_vale_para_todos (v : Rat) (h1 : 120000 ≤ v) :
    ipvaLei .carro v 1 ≥ 3600 := by
  have hv : v ≥ 120000 := h1
  simp only [ipvaLei, terrestre, show ¬ (1 > 15) by omega, false_and, ↓reduceIte, hv]
  grind

/-- **Achado: o elétrico paga mais em Sergipe.** Um elétrico de R$ 500 mil paga R$ 15 mil (3%);
em Pernambuco, R$ 12 mil; na Bahia, R$ 12,5 mil; em Alagoas, R$ 5 mil; na Paraíba, nada. -/
theorem eletrico_mais_caro :
    ipvaLei .carro 500000 1 = 15000 ∧ PE.ipvaLei 2028 .carroEletrico 500000 1 = 12000 ∧
    BA.ipva .eletrico 500000 0 = 12500 ∧ AL.ipvaLei .eletrico 500000 2 = 5000 ∧
    PB.ipvaLei .eletrico 500000 1 = 0 := by native_decide

/-- **O barco paga mais que o carro em Sergipe, e 3,5 vezes Alagoas.** Lancha de R$ 300 mil:
R$ 10.500 em Sergipe, R$ 3.000 em Alagoas. E o barco não fica isento com a idade. -/
theorem barco :
    ipvaLei .barco 300000 1 = 10500 ∧ AL.ipvaLei .barcoAviao 300000 1 = 3000 ∧
    ipvaLei .barco 300000 30 = 10500 := by native_decide

/-- Caminhão a gás paga 0,2%, um quinto do caminhão a diesel: R$ 1.000 contra R$ 5.000 num caminhão
de R$ 500 mil. -/
theorem caminhao_a_gas :
    ipvaLei .caminhaoGas 500000 1 = 1000 ∧ ipvaLei .onibusCaminhao 500000 1 = 5000 := by
  native_decide

/-- **Vizinhos:** o carro de R$ 80 mil paga R$ 2.000 em Sergipe, na Paraíba e na Bahia; R$ 2.200 em
Alagoas (até 80 HP); R$ 1.920 em Pernambuco. Com 15 anos, ainda paga R$ 500 (R$ 20 mil) em
Sergipe; em Alagoas, já não paga. -/
theorem vizinhos_ipva :
    ipvaLei .carro 80000 1 = 2000 ∧ PB.ipvaLei .carro 80000 1 = 2000 ∧
    BA.ipva .carro 80000 1 = 2000 ∧ AL.ipvaLei (.carro 80) 80000 1 = 2200 ∧
    PE.ipvaLei 2028 .carro 80000 1 = 1920 ∧
    ipvaLei .carro 20000 15 = 500 ∧ ipvaLei .carro 20000 16 = 0 ∧
    AL.ipvaLei (.carro 80) 20000 15 = 0 := by native_decide

/-! ## 3. ITCMD (Lei 7.724/2013) -/

/-- UFP/SE de dezembro de 2026: R$ 89,07, como mostra a página inicial da Secretaria da Fazenda.
A UFP muda todo mês; os limites em reais mudam com ela. -/
def ufp : Rat := 8907 / 100

/-- Art. 14, I (Lei 8.729/2020 e Lei 9.297/2023), herança: 3% "acima de 500 até 2.417" UFP/SE;
6% até 12.086; 8% acima. Art. 13, IV: isento o quinhão de até 500 UFP/SE. § 1º: a alíquota vale
sobre "o valor do quinhão" (degrau, sobre o valor inteiro). -/
def heranca (q : Rat) : Rat :=
  if q ≤ 500 * ufp then 0 else if q ≤ 2417 * ufp then 3 / 100 * q
  else if q ≤ 12086 * ufp then 6 / 100 * q else 8 / 100 * q

/-- Art. 14, I-A (Lei 9.297/2023): herança de quotas de sociedade, 2% acima de 500 UFP/SE. -/
def herancaQuotas (q : Rat) : Rat := if q ≤ 500 * ufp then 0 else 2 / 100 * q

/-- Art. 14, II: doação de imóvel, 2% até 6.900 UFP/SE; 4% até 12.086; 6% até 27.248; 8% acima. -/
def doacaoImovel (b : Rat) : Rat :=
  if b ≤ 500 * ufp then 0 else if b ≤ 6900 * ufp then 2 / 100 * b
  else if b ≤ 12086 * ufp then 4 / 100 * b else if b ≤ 27248 * ufp then 6 / 100 * b
  else 8 / 100 * b

/-- Art. 14, III-A: doação de bem móvel (dinheiro inclusive), 2% acima de 500 UFP/SE. -/
def doacaoMovel (b : Rat) : Rat := if b ≤ 500 * ufp then 0 else 2 / 100 * b

/-- As mesmas faixas da herança lidas como manda a LC 227/2026 (art. 156, § 2º): cada alíquota
só "naquilo que a exceder" a faixa anterior. -/
def herancaFaixas (q : Rat) : Rat :=
  Patrimonio.porFaixas 0 [(500 * ufp, 0), (2417 * ufp, 3 / 100), (12086 * ufp, 6 / 100)] (8 / 100) q

theorem faixas_validas :
    Patrimonio.Valida (8 / 100) 0 [(500 * ufp, 0), (2417 * ufp, 3 / 100), (12086 * ufp, 6 / 100)] := by
  simp only [Patrimonio.Valida, ufp]; native_decide

/-- Os limites em reais, com a UFP de dezembro de 2026. -/
theorem limites_em_reais :
    500 * ufp = 44535 ∧ 2417 * ufp = 21528219 / 100 ∧ 12086 * ufp = 107650002 / 100 := by
  native_decide

/-- **Provado:** pela letra, nunca passa de 8% (Resolução do Senado 9/1992). -/
theorem teto (q : Rat) (h : 0 ≤ q) : heranca q ≤ 8 / 100 * q := by
  simp only [heranca, ufp]
  repeat' split
  all_goals grind

/-- **Provado:** por faixas (LC 227), nunca se paga mais que pela letra. -/
theorem faixas_nunca_mais (q : Rat) : herancaFaixas q ≤ heranca q := by
  simp only [herancaFaixas, heranca, Patrimonio.porFaixas, ufp]
  repeat' split
  all_goals grind

/-- **Degrau da isenção:** o quinhão de R$ 44.535 não paga; o de R$ 44.536 paga R$ 1.336,08. -/
theorem degrau_isencao : heranca 44535 = 0 ∧ heranca 44536 = 133608 / 100 := by native_decide

/-- **Achado: herdar mais e ficar com menos.** Quem herda entre R$ 44.535 e R$ 45.912 fica, depois
do imposto, com menos do que quem herda R$ 44.535. -/
theorem herdar_mais_ficar_com_menos (q : Rat) (h1 : 44535 < q) (h2 : q < 45912) :
    q - heranca q < 44535 - heranca 44535 := by
  simp only [heranca, ufp]
  repeat' split
  all_goals grind

/-- **Degrau de R$ 1,08 milhão:** R$ 1.076.500 pagam R$ 64.590; R$ 1.076.501, R$ 86.120,08. -/
theorem degrau_8_por_cento :
    heranca 1076500 = 64590 ∧ heranca 1076501 = 8612008 / 100 := by native_decide

/-- **Achado (nossa leitura): a herança em empresa paga um quarto.** R$ 5 milhões em imóveis ou
dinheiro pagam R$ 400 mil; em quotas de uma sociedade, R$ 100 mil. Quem põe o patrimônio numa
empresa (holding) antes de morrer deixa R$ 300 mil a mais para os herdeiros. -/
theorem quotas_pagam_um_quarto :
    heranca 5000000 = 400000 ∧ herancaQuotas 5000000 = 100000 := by native_decide

/-- **Provado: pelo quinhão** (art. 14, § 1º), como manda a EC 132. Herança de R$ 2 milhões para
quatro filhos: R$ 120 mil em Sergipe, R$ 80 mil em Alagoas, R$ 129.500 na Paraíba (pelo monte). -/
theorem pelo_quinhao :
    4 * heranca 500000 = 120000 ∧ 4 * AL.heranca 500000 = 80000 ∧
    PB.heranca 2000000 = 129500 := by native_decide

/-- **Achado:** doar imóvel paga o dobro de doar dinheiro. R$ 1 milhão: R$ 20 mil em dinheiro,
R$ 40 mil em imóvel; deixado de herança, R$ 60 mil. -/
theorem doar_dinheiro_ou_imovel :
    doacaoMovel 1000000 = 20000 ∧ doacaoImovel 1000000 = 40000 ∧ heranca 1000000 = 60000 := by
  native_decide

/-- **Doações seguidas.** A isenção de 500 UFP/SE vale por ano: o § 1º do art. 13 só soma as
doações "no exercício financeiro". Dez doações de R$ 44.535, uma por ano, não pagam nada; de uma
vez, R$ 445.350 pagariam R$ 8.907. -/
theorem doar_aos_poucos : 10 * doacaoMovel 44535 = 0 ∧ doacaoMovel 445350 = 8907 := by
  native_decide

/-- **Vizinhos:** quem herda R$ 500 mil paga R$ 30 mil em Sergipe, R$ 20 mil em Alagoas, R$ 19.500 na
Paraíba, R$ 11.400 em Pernambuco e R$ 40 mil na Bahia. Quem herda R$ 100 mil paga R$ 3 mil em
Sergipe, R$ 4 mil em Alagoas, R$ 2 mil na Paraíba, R$ 400 em Pernambuco e nada na Bahia. -/
theorem vizinhos_itcd :
    heranca 500000 = 30000 ∧ AL.heranca 500000 = 20000 ∧ PB.heranca 500000 = 19500 ∧
    PE.itcmd 500000 = 11400 ∧ BA.heranca 500000 = 40000 ∧
    heranca 100000 = 3000 ∧ AL.heranca 100000 = 4000 ∧ PB.heranca 100000 = 2000 ∧
    PE.itcmd 100000 = 400 ∧ BA.heranca 100000 = 0 := by native_decide

/-! ## 4. Previdência dos servidores (LC 113/2005, arts. 94 e 95) -/

/-- Art. 94 (LC 338/2019): o servidor paga 14%. -/
def servidor (s : Rat) : Rat := 14 / 100 * s

/-- Art. 95 (LC 449/2026): o Estado paga 28%. § 2º: o que faltar para pagar aposentados e
pensionistas o Estado cobre com aporte mensal. -/
def estado (s : Rat) : Rat := 28 / 100 * s

theorem parte_do_estado_valida (s : Rat) (h : 0 ≤ s) :
    Rpps.parteDoEnteValida (servidor s) (estado s) := by
  simp only [Rpps.parteDoEnteValida, servidor, estado]; grind

theorem no_piso_da_ec103 : (14 / 100 : Rat) ≥ Rpps.pisoDoEnte true := by native_decide

theorem abaixo_da_uniao (s : Rat) (h : 21300 ≤ s) : servidor s < Rpps.faixas s := by
  have := PB.abaixo_da_uniao s h
  simpa [servidor, PB.servidor] using this

/-- Art. 94, § 1º: aposentado e pensionista pagam 14% "sobre o valor da parcela dos proventos que
supere o limite máximo" do INSS. -/
def aposentado (s : Rat) : Rat := if s ≤ Inss.teto then 0 else 14 / 100 * (s - Inss.teto)

/-- A regra de 2020 a 2022 (art. 94, § 2º, LC 338/2019, revogado pela LC 372/2022): com déficit,
14% acima de dois salários mínimos. -/
def aposentadoAte2022 (s : Rat) : Rat :=
  if s ≤ 2 * Inss.minimo then 0 else 14 / 100 * (s - 2 * Inss.minimo)

/-- **Achado: Sergipe largou a regra do déficit.** O aposentado de R$ 5 mil pagou até 2022
R$ 246,12 (na conta com o mínimo de hoje); hoje paga nada. Em Alagoas, que cobra acima de um
mínimo, paga R$ 473,06. O fundo de Sergipe pagou R$ 1,51 bilhão a mais do que recebeu em 2025. -/
theorem sem_regra_do_deficit :
    aposentado 5000 = 0 ∧ aposentadoAte2022 5000 = 24612 / 100 ∧ AL.aposentado 5000 = 47306 / 100 ∧
    aposentado 10000 = PB.aposentado 10000 := by native_decide

/-! ## 5. Pessoal e dívida (LRF), saúde, educação e resultado: os números de 2025 -/

def dtp2025 : Rat := 675922773739 / 100
def rclPessoal2025 : Rat := 1639489727556 / 100

/-- **Provado:** pessoal do Executivo em 41,23% da receita, abaixo do alerta (44,1%). Entre
Alagoas (38,77%) e a Paraíba (44,74%, em alerta). -/
theorem pessoal_2025 :
    PB.situacao dtp2025 rclPessoal2025 = .dentro ∧
    dtp2025 > 41 / 100 * rclPessoal2025 ∧ dtp2025 < 4124 / 10000 * rclPessoal2025 := by
  native_decide

def dcl2025 : Rat := 115984492089 / 100
def rclDivida2025 : Rat := 1647481986483 / 100

/-- Dívida líquida de R$ 1,16 bilhão, 7,04% da receita (Alagoas: 71,45%). -/
theorem divida_2025 :
    dcl2025 < 8 / 100 * rclDivida2025 ∧ dcl2025 > 7 / 100 * rclDivida2025 ∧
    AL.dcl2025 > 9 * dcl2025 := by native_decide

/-- Receita corrente líquida (12 meses) no 2º e no 3º quadrimestre de 2025 (RGF Anexo 1). -/
def rcl2q2025 : Rat := 1691115463719 / 100
def rcl3q2025 : Rat := 1648799305683 / 100

/-- **Achado (forma):** a receita de 12 meses caiu R$ 423 milhões entre agosto e dezembro. Pode
ser receita do fim de 2024 que saiu da janela; não conferimos. -/
theorem rcl_caiu : rcl2q2025 - rcl3q2025 > 423000000 ∧ rcl2q2025 - rcl3q2025 < 424000000 := by
  native_decide

def metaPrimario2025 : Rat := 333935000
def primario2025 : Rat := 27889132209 / 100

/-- **A meta do resultado primário não foi cumprida:** superávit de R$ 278,9 milhões contra meta de
R$ 333,9 milhões (R$ 55 milhões a menos, 83,5% da meta). -/
theorem primario_abaixo_da_meta :
    primario2025 < metaPrimario2025 ∧ metaPrimario2025 - primario2025 > 55000000 ∧
    primario2025 / metaPrimario2025 > 835 / 1000 := by native_decide

def receitaPrevidencia2025 : Rat := 111500454151 / 100
def despesaPrevidencia2025 : Rat := 262740782988 / 100

/-- **O fundo dos servidores civis pagou R$ 2,36 para cada R$ 1 que recebeu** (R$ 1,51 bilhão de
falta, mais R$ 499 milhões no dos militares). Alagoas: R$ 1,69. Paraíba: mais de R$ 3. -/
theorem previdencia_2025 :
    despesaPrevidencia2025 - receitaPrevidencia2025 > 1512000000 ∧
    despesaPrevidencia2025 > 235 / 100 * receitaPrevidencia2025 ∧
    despesaPrevidencia2025 < 236 / 100 * receitaPrevidencia2025 := by native_decide

def educacao2025 : Rat := 364820916202 / 100

/-- Educação 25,12% e saúde 16,75%, como declarados. A educação passou do mínimo por uns
R$ 17 milhões. -/
theorem minimos_2025 :
    (25 : Rat) ≤ 2512 / 100 ∧ (12 : Rat) ≤ 1675 / 100 ∧
    educacao2025 - 25 / 100 * (educacao2025 / (2512 / 10000)) > 17000000 ∧
    educacao2025 - 25 / 100 * (educacao2025 / (2512 / 10000)) < 18000000 := by native_decide

end Estados.SE
