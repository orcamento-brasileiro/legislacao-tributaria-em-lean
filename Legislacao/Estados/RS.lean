import Legislacao.Patrimonio
import Legislacao.Rpps
import Legislacao.Minimos

/-!
# Rio Grande do Sul: ICMS, IPVA, ITCD, previdência dos servidores, gasto e dívida

Textos lidos em 15/12/2026 (lista completa, com links, em `estados/RS.md`):

- **ICMS:** Lei 8.820/1989, arts. 12, 13 e 13-A (texto consolidado do Portal de Legislação da
  Sefaz-RS, "atualizado até a Lei 16.496", de 9/4/2026); Regulamento do ICMS (Decreto 37.699/1997),
  Livro I, arts. 26 a 29 e Apêndice I.
- **IPVA:** Lei 8.115/1985 (Sefaz-RS, atualizada até a Lei 16.307/2025), arts. 4º, 9º e 12;
  Regulamento (Decreto 32.144/1985), arts. 12 e 14 (descontos e prazos de 2026).
- **ITCD:** Lei 8.821/1989 (Sefaz-RS, atualizada até a Lei 16.244/2024), arts. 7º, 8º, 18 e 19.
  Comparada com a LC 227/2026, arts. 155 a 157 (Planalto).
- **Previdência:** LC 15.429/2019 (Assembleia Legislativa, texto publicado), que mudou o art. 10-A
  da LC 13.758/2011 e o art. 16 da LC 15.142/2018.
- **Gasto e dívida:** Constituição do Estado (Assembleia, atualizada até a EC 86/2026), arts. 202 e
  244; LC 206/2024 e LC 212/2025 (Propag), arts. 5º e 7º; RGF e RREO de 2025 no Siconfi.

A UPF-RS de 2026 é R$ 28,3264 (Receita Estadual, IN RE 111/25).
-/

namespace Estados.RS

/-- Unidade Padrão Fiscal do RS em 2026: R$ 28,3264. -/
def upf : Rat := 283264 / 10000

/-! ## 1. ICMS -/

/-- Alíquota geral (Lei 8.820, art. 12, II, j): 17% desde 2022. -/
def geral : Rat := 17 / 100

inductive Produto where
  | demais                -- tudo o que não tem alíquota própria
  | energiaResidencial    -- energia de casa acima de 50 kWh por mês
  | energiaComercial      -- energia de comércio e serviço
  | iluminacaoPublica
  | gasolinaEtanol
  | comunicacao           -- telefone e internet
  | tvPorAssinatura
  | bebidaAlcoolica       -- inclusive cerveja
  | cigarro
  | perfume
  | refrigerante
  | cestaBasica           -- arroz, carne, feijão, leite, pão… (art. 12, II, d)
  | dieselGlp             -- diesel, biodiesel, gás de cozinha, gás natural
  | energiaRuralOuPequena -- rural ou casa até 50 kWh
  | carroNovo             -- desde 2026 (Lei 16.357/2025)
  deriving DecidableEq, Repr

/-- O que a **lei** diz (Lei 8.820, art. 12, II): 25% para energia, gasolina, comunicação,
bebida, cigarro e perfume; 20% para iluminação pública; 18% para refrigerante; 12% para a cesta,
o diesel, a energia pequena e o carro novo; 17% o resto. Sem o adicional do Ampara. -/
def aliquotaLei : Produto → Rat
  | .energiaResidencial | .energiaComercial | .gasolinaEtanol | .comunicacao | .tvPorAssinatura
  | .bebidaAlcoolica | .cigarro | .perfume => 25 / 100
  | .iluminacaoPublica => 20 / 100
  | .refrigerante => 18 / 100
  | .cestaBasica | .dieselGlp | .energiaRuralOuPequena | .carroNovo => 12 / 100
  | .demais => geral

/-- O adicional de 2 pontos do fundo de pobreza (Ampara/RS, art. 13-A da lei). -/
def amparaLei : Produto → Rat
  | .bebidaAlcoolica | .cigarro | .perfume | .tvPorAssinatura => 2 / 100
  | _ => 0

/-- Bens e serviços essenciais pela LC 194/2022 (energia, combustível, comunicação; o STF já
dizia o mesmo de energia e telecomunicação no Tema 745). -/
def essencial : Produto → Bool
  | .energiaResidencial | .energiaComercial | .iluminacaoPublica | .gasolinaEtanol
  | .comunicacao | .tvPorAssinatura | .dieselGlp | .energiaRuralOuPequena => true
  | _ => false

/-- O que o **regulamento** aplica (RICMS, Livro I, arts. 27 e 28, notas): "fica suspensa a
eficácia" dos 25% e dos 20% para energia e comunicação "nos termos do art. 24, § 4º, da
Constituição Federal e em cumprimento à Lei Complementar Federal nº 194"; vale a geral. O Ampara da
TV por assinatura também foi suspenso. Gasolina e etanol anidro pagam desde 2023 um valor por litro
igual no país inteiro (LC 192/2022, Convênio ICMS 15/2023): o percentual deixa de valer. -/
def aliquotaRegulamento (p : Produto) : Rat :=
  if essencial p then min (aliquotaLei p) geral else aliquotaLei p

def amparaRegulamento : Produto → Rat
  | .tvPorAssinatura => 0
  | p => amparaLei p

def total (p : Produto) : Rat := aliquotaRegulamento p + amparaRegulamento p

/-- **A lei ainda diz 25%** para energia, gasolina e comunicação, acima da geral, contra a
LC 194. -/
theorem lei_acima_da_geral_em_essencial :
    essencial .energiaResidencial = true ∧ aliquotaLei .energiaResidencial > geral ∧
    essencial .comunicacao = true ∧ aliquotaLei .comunicacao > geral := by native_decide

/-- **O regulamento obedece:** nenhum essencial paga acima da geral. -/
theorem regulamento_respeita_lc194 : ∀ p : Produto, essencial p = true → total p ≤ geral := by
  intro p; cases p <;> native_decide

/-- Em R$ 100 de conta de luz (com o imposto dentro), a lei mandaria R$ 25 de ICMS; o
regulamento cobra R$ 17. -/
theorem conta_de_luz :
    aliquotaLei .energiaResidencial * 100 = 25 ∧ total .energiaResidencial * 100 = 17 := by
  native_decide

/-- "Por dentro": a alíquota vale sobre o preço com o imposto. Sobre o preço sem imposto, a carga
é `a / (1 − a)`. -/
def porFora (a : Rat) : Rat := a / (1 - a)

/-- Cigarro e bebida: 25% + 2% do Ampara = 27% do preço final, ou 37% sobre o preço sem imposto.
A geral (17%) vira 20,5%. -/
theorem cigarro_por_fora :
    total .cigarro = 27 / 100 ∧ porFora (total .cigarro) = 27 / 73 ∧ porFora geral = 17 / 83 := by
  native_decide

/-- A cesta básica gaúcha (art. 23 da lei): a base cai para 41,176% (com 17%), 38,888% (com 18%)
ou 58,333% (com 12%). As três contas dão a mesma carga, 7% do preço, até a 5ª casa. -/
theorem cesta_basica_sete_por_cento :
    let c1 := (17 / 100 : Rat) * (41176 / 100000)
    let c2 := (18 / 100 : Rat) * (38888 / 100000)
    let c3 := (12 / 100 : Rat) * (58333 / 100000)
    (7 / 100 - c1 < 1 / 100000) ∧ (7 / 100 - c2 < 1 / 100000) ∧ (7 / 100 - c3 < 1 / 100000) ∧
      c1 ≤ 7 / 100 ∧ c2 ≤ 7 / 100 ∧ c3 ≤ 7 / 100 := by native_decide

/-- O Ampara não é repartido com as cidades (art. 13-A, § 1º, III; ADCT art. 82, § 1º). Em
R$ 100 de cigarro, R$ 27 de ICMS: as cidades ficam com 25% dos R$ 25 (R$ 6,25), e o Estado com
R$ 20,75. Sem a regra do Ampara, as cidades teriam R$ 6,75. -/
def cotaCidades (p : Produto) (venda : Rat) : Rat := 25 / 100 * (aliquotaRegulamento p * venda)

theorem ampara_fica_com_o_estado :
    cotaCidades .cigarro 100 = 25 / 4 ∧ total .cigarro * 100 - cotaCidades .cigarro 100 = 83 / 4 := by
  native_decide

/-! ## 2. IPVA -/

inductive Veiculo where
  | automovel           -- carro, camioneta, motor-casa
  | lazer               -- barco e avião de lazer
  | moto                -- moto, triciclo, quadriciclo; barco e avião que não são de lazer
  | caminhaoOnibus      -- caminhão, cavalo mecânico, ônibus, micro-ônibus
  | eletrico            -- isento (art. 4º, II)
  | maquinaAgricola     -- isento (art. 4º, II)
  deriving DecidableEq, Repr

/-- Lei 8.115, art. 9º: 3% carro e lazer; 2% moto; 1% caminhão e ônibus; 1% carro de locadora. -/
def aliquotaIpva (locadora : Bool) : Veiculo → Rat
  | .automovel => if locadora then 1 / 100 else 3 / 100
  | .lazer => 3 / 100
  | .moto => 2 / 100
  | .caminhaoOnibus => 1 / 100
  | .eletrico | .maquinaAgricola => 0

def terrestre : Veiculo → Bool
  | .lazer => false
  | _ => true

/-- O IPVA do ano, antes dos descontos. Isentos (art. 4º): elétrico, máquina agrícola, veículo
terrestre "fabricado há mais de 20 anos", e imposto abaixo de 4 UPF (R$ 113,31). -/
def ipva (locadora : Bool) (v : Veiculo) (idade valor : Rat) : Rat :=
  let i := aliquotaIpva locadora v * valor
  if terrestre v ∧ idade > 20 then 0 else if i < 4 * upf then 0 else i

/-- O mesmo carro de R$ 100 mil paga R$ 3 mil de uma pessoa e R$ 1 mil de uma locadora. -/
theorem locadora_paga_um_terco :
    ipva false .automovel 3 100000 = 3000 ∧ ipva true .automovel 3 100000 = 1000 := by native_decide

/-- **Degrau do imposto mínimo:** quem deve menos de 4 UPF não paga nada. Um carro velho de
R$ 3.776 paga zero; um de R$ 3.777 paga R$ 113,31. -/
theorem degrau_do_minimo :
    ipva false .automovel 10 3776 = 0 ∧ ipva false .automovel 10 3777 = 11331 / 100 := by
  native_decide

/-- **A lei gaúcha diz "há mais de 20 anos"; a Constituição (EC 137/2025, art. 155, § 6º, III, e)
diz "20 anos ou mais".** Pela letra da lei estadual, um carro com exatamente 20 anos ainda
pagaria; pela Constituição, não. Com R$ 15 mil, a diferença é de R$ 450. -/
def isentoPelaConstituicao (v : Veiculo) (idade : Rat) : Bool :=
  (v == .automovel) && decide (idade ≥ 20)

theorem vinte_anos_exatos :
    ipva false .automovel 20 15000 = 450 ∧ isentoPelaConstituicao .automovel 20 = true := by
  native_decide

/-- A isenção da pessoa com deficiência vale até 5.094 UPF de valor (R$ 144.294,68; art. 4º,
§ 9º). Um carro de R$ 144.294 não paga; um de R$ 144.295 paga R$ 4.328,85. -/
def ipvaPcd (valor : Rat) : Rat :=
  if valor ≤ 5094 * upf then 0 else ipva false .automovel 0 valor

theorem degrau_pcd : ipvaPcd 144294 = 0 ∧ ipvaPcd 144295 = 86577 / 20 := by native_decide

/-- Descontos de 2026 (Regulamento, arts. 12, §§ 6º e 7º, e 14): Nota Fiscal Gaúcha (1%, 3% ou
5% conforme 51, 100 ou 150 notas no ano) e pagamento antecipado (3% até janeiro, 2% em fevereiro,
1% em março). A antecipação é calculada depois do desconto da nota. -/
def descontoNota (notas : Nat) : Rat :=
  if notas ≥ 150 then 5 / 100 else if notas ≥ 100 then 3 / 100 else if notas ≥ 51 then 1 / 100 else 0

def aPagar (imposto : Rat) (notas : Nat) (antecipacao : Rat) : Rat :=
  imposto * (1 - descontoNota notas) * (1 - antecipacao)

/-- R$ 3.000 de IPVA, com 150 notas e pago em janeiro: R$ 2.764,50. Com 149 notas: R$ 2.822,70. -/
theorem descontos_exemplo :
    aPagar 3000 150 (3 / 100) = 5529 / 2 ∧ aPagar 3000 149 (3 / 100) = 28227 / 10 := by
  native_decide

/-- Lei 8.115, art. 12: "50% constituirá receita do Município". O resto do artigo (50% para o
DAER) foi declarado inconstitucional pelo STF em 1986 (Representação 1.342-1) e continua no texto
da Sefaz, com a observação. A metade do Estado vai para o caixa geral. -/
def cotaCidade (arrecadado : Rat) : Rat := arrecadado / 2

/-! ## 3. ITCD (herança e doação) -/

/-- Herança (Lei 8.821, art. 18): a alíquota sai do valor do quinhão em UPF — 0% até 2.000 UPF,
3% até 10.000, 4% até 30.000, 5% até 50.000, 6% acima — e **vale sobre o quinhão inteiro**
(§ 1º: "aplicação da alíquota correspondente sobre o valor do quinhão"). -/
def herancaLei (q : Rat) : Rat :=
  if q ≤ 2000 * upf then 0 else if q ≤ 10000 * upf then 3 / 100 * q
  else if q ≤ 30000 * upf then 4 / 100 * q else if q ≤ 50000 * upf then 5 / 100 * q
  else 6 / 100 * q

/-- A mesma tabela aplicada como manda a LC 227/2026, art. 156, § 2º: "na faixa inicial e,
naquilo que a exceder, na faixa subsequente". -/
def faixasHeranca : List (Rat × Rat) :=
  [(2000 * upf, 0), (10000 * upf, 3 / 100), (30000 * upf, 4 / 100), (50000 * upf, 5 / 100)]

def herancaLc227 (q : Rat) : Rat := Patrimonio.porFaixas 0 faixasHeranca (6 / 100) q

/-- Doação (art. 19): 3% até 10.000 UPF, 4% acima, também sobre o valor inteiro. -/
def doacaoLei (d : Rat) : Rat := (if d ≤ 10000 * upf then 3 / 100 else 4 / 100) * d

/-- **Degrau de R$ 1.700:** uma herança de R$ 56.652,80 (2.000 UPF) não paga; R$ 1 a mais paga
3% de tudo, R$ 1.699,61. Pela regra da LC 227, o real a mais pagaria 3 centavos. -/
theorem degrau_2000_upf :
    herancaLei (5665280 / 100) = 0 ∧ herancaLei (5665380 / 100) = 849807 / 500 ∧
    herancaLc227 (5665380 / 100) = 3 / 100 := by native_decide

/-- **Degrau de R$ 2.833:** em R$ 283.264 (10.000 UPF) a alíquota passa de 3% para 4% sobre
tudo. -/
theorem degrau_10000_upf :
    herancaLei 283264 = 212448 / 25 ∧ herancaLei 283265 = 56653 / 5 := by native_decide

/-- Herança de R$ 1 milhão para um herdeiro: R$ 50 mil pela lei gaúcha (5% de tudo), R$ 36.969,86
pela regra da LC 227. -/
theorem um_milhao :
    herancaLei 1000000 = 50000 ∧ herancaLc227 1000000 = 4621232 / 125 := by native_decide

/-- A conta da lei gaúcha **nunca cobra menos** que a da LC 227, para qualquer herança. -/
theorem lei_cobra_pelo_menos_lc227 (q : Rat) : herancaLc227 q ≤ herancaLei q := by
  simp only [herancaLc227, herancaLei, faixasHeranca, Patrimonio.porFaixas, upf]
  repeat' split
  all_goals grind

/-- A tabela cabe no teto do Senado (8%) e é válida no sentido do módulo de patrimônio. -/
theorem tabela_valida : Patrimonio.Valida (8 / 100) 0 faixasHeranca := by
  simp only [Patrimonio.Valida, faixasHeranca, upf]; native_decide

/-- Pela regra da LC 227, R$ 1 a mais de herança nunca custa mais que 6 centavos. -/
theorem lc227_sem_degrau (q : Rat) :
    herancaLc227 (q + 1) - herancaLc227 q ≤ 6 / 100 := by
  simp only [herancaLc227, faixasHeranca, Patrimonio.porFaixas, upf]
  grind

/-- Doação: o degrau de 10.000 UPF custa R$ 2.833 por R$ 1. -/
theorem degrau_doacao : doacaoLei 283264 = 212448 / 25 ∧ doacaoLei 283265 = 56653 / 5 := by
  native_decide

/-- Isenção do imóvel urbano para filho, pai, mãe ou cônjuge sem outro imóvel (art. 7º, I): até
4.379 UPF (R$ 124.041,31). R$ 1 acima, sem isenção, paga 3% de tudo: R$ 3.721,27. -/
def herancaImovelUrbano (q : Rat) : Rat := if q ≤ 4379 * upf then 0 else herancaLei q

theorem degrau_isencao_imovel :
    herancaImovelUrbano 124041 = 0 ∧ herancaImovelUrbano 124042 = 372126 / 100 := by native_decide

/-! ## 4. Previdência dos servidores do Estado -/

/-- LC 15.429/2019: 14% "reduzida ou majorada" por faixa (−6,5, −5, −2, 0, +0,5, +2,5, +5 e +8
pontos), progressiva faixa por faixa, com limites de 2019 (salário mínimo, R$ 2 mil, R$ 3 mil,
R$ 5.839,45, R$ 10 mil, R$ 20 mil, R$ 39 mil) reajustados "com o mesmo índice" dos benefícios do
INSS. São as mesmas oito alíquotas e os mesmos limites de 2019 da União; com o mesmo reajuste, a
tabela de 2026 é a da União. **Nossa leitura:** não achamos a tabela de 2026 publicada pelo Estado. -/
def ativo (s : Rat) : Rat := Rpps.faixas s

/-- Os limites de 2019 da lei gaúcha, corrigidos pelo mesmo fator que levou o teto do INSS de
R$ 5.839,45 a R$ 8.475,55, dão os limites da União de 2026 (diferenças de centavos). -/
theorem limites_2019_viram_os_da_uniao :
    let f : Rat := Inss.teto / (583945 / 100)
    (Rpps.fim5 - 10000 * f) * (Rpps.fim5 - 10000 * f) < 1 / 100 ∧
    (Rpps.fim7 - 39000 * f) * (Rpps.fim7 - 39000 * f) < 1 / 100 := by native_decide

/-- Aposentado e pensionista (art. 10-A, §§ 4º a 6º): fora de déficit, paga sobre o que passa do
teto do INSS; **com déficit atuarial, sobre o que passa do salário mínimo**, "considerada a
totalidade do valor do benefício para fins de definição das alíquotas". O RS tem déficit, e a lei
mantém a regra "enquanto este perdurar". Nossa leitura do "totalidade": a tabela faixa por faixa
sobre o benefício inteiro, tirada a parte até o salário mínimo. -/
def aposentado (deficit : Bool) (s : Rat) : Rat :=
  if deficit then (if s ≤ Inss.minimo then 0 else Rpps.faixas s - Rpps.faixas Inss.minimo)
  else Rpps.aposentado s

/-- Aposentado com R$ 5 mil: na União, nada; no RS com déficit, R$ 379,94 por mês. -/
theorem aposentado_cinco_mil :
    Rpps.aposentado 5000 = 0 ∧ aposentado true 5000 = 1899697 / 5000 := by native_decide

/-- Com R$ 10 mil, o aposentado gaúcho paga R$ 1.087,56; o da União, R$ 221,05. -/
theorem aposentado_dez_mil :
    aposentado true 10000 = 108756165 / 100000 ∧ Rpps.aposentado 10000 = 22104525 / 100000 := by
  native_decide

/-- Piso da EC 103 (art. 9º, § 4º): com déficit, o Estado não pode cobrar do ativo menos que a
União. Como a tabela é a mesma, cobra exatamente igual. -/
theorem ativo_igual_uniao (s : Rat) : ativo s = Rpps.ativoAntigo s := rfl

/-- O Estado paga o dobro do servidor no regime antigo (repartição, art. 14 da LC 13.758) e o
mesmo valor no FUNDOPREV (art. 16): as duas dentro do intervalo de uma a duas vezes da Lei
9.717. -/
theorem parte_do_estado (c : Rat) (h : 0 ≤ c) :
    Rpps.parteDoEnteValida c (2 * c) ∧ Rpps.parteDoEnteValida c c := by
  simp only [Rpps.parteDoEnteValida]; grind

/-! ## 5. Gasto e dívida: a regra e os números de 2025 (Siconfi) -/

/-- Pessoal do Poder Executivo estadual (LRF, art. 20, II, c): 49% da receita corrente líquida;
prudencial a 95% (46,55%) e alerta a 90% (44,1%). -/
def situacaoExecutivo (d rcl : Rat) : Minimos.Situacao :=
  if d > 49 / 100 * rcl then .acima
  else if d > 95 / 100 * (49 / 100 * rcl) then .prudencial
  else if d > 90 / 100 * (49 / 100 * rcl) then .alerta
  else .dentro

/-- **RGF do 3º quadrimestre de 2025:** despesa com pessoal do Executivo de R$ 28,74 bilhões
sobre receita ajustada de R$ 65,08 bilhões: 44,16%, **acima do alerta de 44,1%**. -/
theorem executivo_2025_em_alerta :
    situacaoExecutivo (2873936802257 / 100) (6508466092812 / 100) = .alerta := by native_decide

/-- Dívida (Resolução do Senado 40/2001, art. 3º, I): a dívida consolidada líquida não pode
passar de 2 vezes a receita corrente líquida. Alerta a 90% do limite (LRF, art. 59, § 1º, III). -/
def dividaDentro (dcl rcl : Rat) : Bool := decide (dcl ≤ 2 * rcl)
def dividaAlerta (dcl rcl : Rat) : Bool := decide (dcl > 9 / 10 * (2 * rcl))

/-- **Fim de 2025:** dívida líquida de R$ 113,4 bilhões e receita de R$ 65,1 bilhões: 1,74 vez,
dentro do limite e abaixo do alerta (1,8). A dívida bruta é 2,06 vezes a receita. -/
theorem divida_2025 :
    dividaDentro (11337758260403 / 100) (6514682730012 / 100) = true ∧
    dividaAlerta (11337758260403 / 100) (6514682730012 / 100) = false ∧
    (13410526626676 / 100 : Rat) > 2 * (6514682730012 / 100) := by native_decide

/-- Mínimos (RREO de 2025, Anexo 14): saúde 12,53% (mínimo 12%, LC 141, art. 6º) e educação
29,58% (mínimo federal 25%, CF art. 212). -/
theorem minimos_federais_2025 : (1253 / 100 : Rat) ≥ 12 ∧ (2958 / 100 : Rat) ≥ 25 := by
  native_decide

/-- **A Constituição do Estado (art. 202) manda 35% na educação.** Com R$ 16,10 bilhões aplicados
e 29,58% declarados, faltaram cerca de R$ 2,95 bilhões em 2025 (a conta usa a base que o próprio
percentual implica). -/
def faltaEducacao (aplicado pct : Rat) : Rat := aplicado * (35 / pct) - aplicado

theorem falta_educacao_2025 :
    let f := faltaEducacao (1609907050369 / 100) (2958 / 100)
    2949 * 10 ^ 6 < f ∧ f < 2951 * 10 ^ 6 := by native_decide

/-- **Teto de gastos do Regime de Recuperação Fiscal, 2025** (o órgão diz): o Tesouro Nacional
achou R$ 218 milhões acima do teto; o Estado diz que R$ 531 milhões gastos para cumprir acordos
judiciais com o Ministério Público sobre os mínimos de saúde e educação não entram. Se não
entrarem, sobram R$ 313 milhões de folga. -/
theorem teto_2025 : (218 : Rat) - 531 = -313 := by native_decide

/-- **LC 206/2024 (enchentes):** juros zerados por até 36 meses na dívida com a União, e o que
deixou de ser pago (calculado com os juros originais) vai para um fundo de reconstrução. Os
contratos da Lei 9.496 cobram IPCA + 4% ao ano (LC 148/2014). Em três anos sem os 4%, deixam de
correr 12,49% do saldo em juros reais. **Nossa leitura** da conta; o saldo exato não foi lido. -/
theorem juros_reais_de_tres_anos : (1 + 4 / 100 : Rat) ^ 3 - 1 = 124864 / 1000000 := by native_decide

/-! ### Propag (LC 212/2025, art. 5º): o RS negocia a entrada (dezembro de 2026)

Os juros reais caem de 4% para 0%, 1% ou 2%, conforme o Estado amortize 20%, 10% ou nada da dívida
na entrada, ponha todo ano uma parte do saldo no Fundo de Equalização Federativa (FEF, que vai para
todos os estados) e invista outra parte em si mesmo (educação técnica, creche, saneamento…). -/

structure Opcao where
  amortizacao : Rat  -- fração da dívida paga na entrada
  juros : Rat        -- juros reais ao ano, em pontos do saldo
  fef : Rat          -- aporte ao fundo, em pontos do saldo
  investimento : Rat -- investimento no próprio Estado, em pontos do saldo

/-- As oito combinações do art. 5º, II a IV, com o § 1º. -/
def opcoes : List Opcao :=
  [ ⟨20/100, 0, 1, 1⟩, ⟨10/100, 0, 3/2, 3/2⟩, ⟨0, 0, 2, 2⟩,
    ⟨20/100, 1, 1, 0⟩, ⟨10/100, 1, 3/2, 1/2⟩, ⟨0, 1, 2, 1⟩,
    ⟨10/100, 2, 1, 0⟩, ⟨0, 2, 3/2, 1/2⟩ ]

/-- **Em toda opção, o Estado continua pondo 4 pontos do saldo por ano, menos 1 ponto para cada
10% amortizados na entrada.** O Propag não corta o esforço; troca juros para a União por fundo e
investimento. -/
theorem propag_quatro_pontos :
    opcoes.all (fun o => o.juros + o.fef + o.investimento == 4 - 10 * o.amortizacao) = true := by
  native_decide

/-- Limite de gasto do Propag (art. 7º) para quem teve dívida suspensa, como o RS: a despesa
primária cresce no máximo a inflação mais 0%, 50% ou 70% do crescimento real da receita
(sem crescimento real, com resultado primário nulo ou negativo, ou positivo). -/
def tetoPropag (inflacao crescReal : Rat) (primarioPositivo : Bool) : Rat :=
  if crescReal ≤ 0 then inflacao
  else if primarioPositivo then inflacao + 7 / 10 * crescReal else inflacao + 1 / 2 * crescReal

/-- Com inflação de 4% e receita crescendo 3% acima dela: 5,5% com déficit primário (o RS teve
déficit em 2025), 6,1% com superávit. -/
theorem teto_propag_exemplo :
    tetoPropag (4 / 100) (3 / 100) false = 55 / 1000 ∧
    tetoPropag (4 / 100) (3 / 100) true = 61 / 1000 := by native_decide

end Estados.RS
