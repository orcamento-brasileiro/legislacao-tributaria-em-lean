import Legislacao.Estados.SP

/-!
# Rio de Janeiro: ICMS e FECP, IPVA, ITD, previdência dos servidores, gasto e dívida

Textos lidos em 15/12/2026 na base de leis da Alerj (alerjln1.alerj.rj.gov.br/contlei.nsf), com
o texto riscado (`<s>`) descartado:

- ICMS: Lei 2.657/1996, art. 14 (alíquotas), nas redações das Leis 7.071/2015, 7.175/2015,
  7.508/2016, 7.982/2018, 9.449/2021 e 10.253/2023 (geral de 20% desde 20/03/2024).
- Fundo de pobreza: Lei Complementar 210/2023, art. 2º, com a LC 217/2023 (FECP).
- IPVA: Lei 2.877/1997, arts. 5º (isenções) e 10 (alíquotas), redações das Leis 7.068/2015 e
  7.215/2016.
- ITD (o ITCMD do RJ): Lei 7.174/2015, arts. 8º (isenções) e 26 (alíquotas, Lei 7.786/2017).
- UFIR-RJ 2026: R$ 4,9604 (Resolução Sefaz 849/2025; o portal da Sefaz-RJ bloqueia o nosso
  acesso, o valor foi visto na página da Sefaz pela busca).
- Previdência: Lei 3.189/1999 (Rioprevidência) e LC 195/2021, arts. 10 a 12.
- Constituição do Estado, art. 314 (35% na educação, suspenso pelo STF na ADI 4102).
- Dados de 2025: RGF (3º quadrimestre, Anexos 1 e 2, Executivo) e RREO (6º bimestre, Anexo 14)
  do Siconfi, pela API do Tesouro, em 15/12/2026.

STF: ADIs 7077, 7634 e 7716, julgadas em 4/3/2026 (notícias do STF e do MPF, lidas em 31/12/2026; não
lemos o acórdão).

Federais: CTN art. 18-A (LC 194/2022); ADCT art. 82, § 1º; EC 42/2003, art. 4º; EC 67/2010,
art. 1º; LC 212/2025 (Propag), art. 5º.
-/

namespace Estados.RJ

/-! ## 1. ICMS e o fundo de pobreza (FECP) -/

/-- Lei 2.657, art. 14, I (Lei 10.253/2023): 20%. -/
def geral : Rat := 20/100

inductive Produto
  | geral | gasolina | alcool | diesel | telecom | cerveja | aguardente | outrasBebidas | cigarro
  deriving DecidableEq

/-- O que o **texto da lei** diz hoje (Alerj, 15/12/2026). -/
def aliquotaLei : Produto → Rat
  | .geral => geral
  | .gasolina => 32/100        -- XXVII (Lei 7.508/2016)
  | .alcool => 30/100          -- XX (Lei 7.508/2016)
  | .diesel => 12/100          -- XIII, a (Lei 7.982/2018)
  | .telecom => 28/100         -- VIII (Lei 7.508/2016)
  | .cerveja => 18/100         -- XXII (Lei 7.508/2016)
  | .aguardente => 17/100      -- XXIV
  | .outrasBebidas => 37/100   -- VII, c
  | .cigarro => 35/100         -- XIX

/-- LC 210/2023, art. 2º, I: mais 2 pontos sobre quase tudo (fora cesta básica, remédios, gás de
cozinha, diesel...); IV: mais 2 pontos, até 2031, sobre energia acima de 300 kWh e telecomunicação. -/
def fecp : Produto → Rat
  | .diesel => 0
  | .telecom => 4/100
  | _ => 2/100

def total (p : Produto) : Rat := aliquotaLei p + fecp p

def essencial : Produto → Bool
  | .gasolina | .alcool | .diesel | .telecom => true
  | _ => false

/-- **Achado (texto que o CTN proíbe):** a lei do RJ ainda traz gasolina a 32%, álcool a 30% e
telecomunicação a 28%, acima dos 20% gerais. O CTN, art. 18-A (LC 194/2022), veda alíquota de
combustível, energia e comunicação "em patamar superior ao das operações em geral". -/
theorem essenciais_acima_da_geral :
    [Produto.gasolina, .alcool, .telecom].all (fun p => essencial p && decide (aliquotaLei p > geral))
      = true := by native_decide

/-- Com o FECP, o texto da lei dá 34% na gasolina e 32% no telefone, contra 22% no geral. -/
theorem totais_pela_lei : total .gasolina = 34/100 ∧ total .telecom = 32/100 ∧
    total .geral = 22/100 := by native_decide

/-- **Achado (fundo de pobreza acima do limite):** o ADCT, art. 82, § 1º, permite adicional "de
até dois pontos percentuais" e só "sobre os produtos e serviços supérfluos". A lei do RJ cobra 2
pontos sobre quase tudo e 4 sobre energia acima de 300 kWh e telecomunicação, que o CTN, art. 18-A,
diz que "não podem ser tratados como supérfluos". **O STF decidiu** (4/3/2026, por unanimidade): em
energia e telecomunicação o adicional ficou inconstitucional com a LC 194/2022, mas pode ser cobrado
até 31/12/2026, sem devolução (`fecpNoAno`). Para os outros produtos, a EC 42/2003, art. 4º, deixou
valer os adicionais anteriores a ela até 2010, e a EC 67/2010 prorrogou "o prazo de vigência do
Fundo". -/
def limiteAdct : Rat := 2/100

theorem fecp_telecom_passa_do_limite : fecp .telecom > limiteAdct := by native_decide

/-- O fundo com a decisão do STF: nada em telecomunicação a partir de 2027. -/
def fecpNoAno (ano : Nat) (p : Produto) : Rat :=
  if p = .telecom ∧ 2026 < ano then 0 else fecp p

/-- **Em dinheiro:** numa conta de telefone de R$ 100, o fundo leva R$ 4 em 2026 e nada em 2027. -/
theorem fundo_do_telefone_acaba_em_2027 :
    fecpNoAno 2026 .telecom * 100 = 4 ∧ fecpNoAno 2027 .telecom * 100 = 0 ∧
    fecpNoAno 2027 .cerveja = 2/100 := by native_decide

/-- O FECP não vai para as cidades (LC 210, art. 2º, § 1º): de R$ 100 de cerveja, o estado
arrecada R$ 20 e as cidades recebem R$ 4,50 (25% de R$ 18). -/
def cotaCidades (p : Produto) (valor : Rat) : Rat := 25/100 * (aliquotaLei p * valor)

theorem cerveja_cidades : total .cerveja * 100 = 20 ∧ cotaCidades .cerveja 100 = 45/10 := by
  native_decide

/-- Comparação com SP: a cerveja paga 20% no RJ e 22% em SP; o cigarro, 37% no RJ e 32% em SP. -/
theorem rj_sp_bebida_cigarro :
    total .cerveja = 20/100 ∧ SP.total .cerveja = 22/100 ∧
    total .cigarro = 37/100 ∧ SP.total .fumo = 32/100 := by native_decide

/-! ### Energia elétrica: o degrau dos 300 kWh

Art. 14, VI (Lei 7.508/2016): 18% até 300 kWh; 27% até 450 kWh; 28% acima. O FECP não incide na
conta residencial até 300 kWh (LC 210, art. 2º, I, e) e soma 4 pontos acima (I e IV). A
alíquota vale para a conta inteira. Pelo CTN, art. 18-A, a energia não pode passar da geral;
lemos o limite como 22% (20% mais o FECP geral) até 31/12/2026 e 20% a partir de 2027, quando o STF
manda parar de cobrar o fundo na energia. Como ele deixou cobrar o fundo inteiro (4 pontos) até lá, o
limite de 2026 pode ser 24%. Tarifa de R$ 0,80/kWh: **exemplo nosso**. -/

def energiaLei (kwh : Rat) : Rat :=
  if kwh ≤ 300 then 18/100 else if kwh ≤ 450 then 27/100 + 4/100 else 28/100 + 4/100

def energiaComLimite (kwh : Rat) : Rat := min (energiaLei kwh) (geral + 2/100)

def icms (a tarifa kwh : Rat) : Rat := a * (tarifa * kwh / (1 - a))

/-- **Degrau:** a conta de 300 kWh paga R$ 52,68 de ICMS. Com 301 kWh, pelo texto da lei
(31%), pagaria R$ 108,19; com o limite do CTN (22%), R$ 67,92. Mesmo com o limite, 1 kWh a mais
custa R$ 15 de imposto. -/
theorem degrau_300_kwh :
    icms (energiaLei 300) (8/10) 300 = 2160/41 ∧
    icms (energiaLei 301) (8/10) 301 = 37324/345 ∧
    icms (energiaComLimite 301) (8/10) 301 = 13244/195 ∧
    icms (energiaComLimite 301) (8/10) 301 - icms (energiaLei 300) (8/10) 300 > 15 := by
  native_decide

/-- A energia a partir de 2027: sem o fundo, no máximo a geral de 20%. -/
def energiaDesde2027 (kwh : Rat) : Rat := if kwh ≤ 300 then 18/100 else geral

/-- **O degrau cai pela metade em 2027:** a conta de 301 kWh passa a pagar R$ 60,20 de ICMS, R$ 7,52 a
mais que a de 300 kWh. -/
theorem degrau_300_kwh_em_2027 :
    icms (energiaDesde2027 301) (8/10) 301 = 602/10 ∧
    icms (energiaDesde2027 301) (8/10) 301 - icms (energiaDesde2027 300) (8/10) 300 > 751/100 ∧
    icms (energiaDesde2027 301) (8/10) 301 - icms (energiaDesde2027 300) (8/10) 300 < 752/100 := by
  native_decide

/-! ## 2. IPVA -/

inductive Veiculo
  | passeio | utilitario | moto | onibus | caminhao | taxiPJ | alcool | gnvOuHibrido | eletrico
  | outro
  deriving DecidableEq

/-- Lei 2.877, art. 10. -/
def aliquotaIpva : Veiculo → Rat
  | .passeio | .outro => 4/100
  | .utilitario => 3/100
  | .moto | .onibus | .alcool => 2/100
  | .caminhao | .taxiPJ => 1/100
  | .gnvOuHibrido => 15/1000
  | .eletrico => 5/1000

/-- Art. 10, VIII e § 7º: carro de locadora com até 3 anos, de empresa com frota de pelo menos 20
carros no estado, paga 0,5%. Art. 5º, VII: terrestre "com mais de 15 anos" não paga. -/
def ipva (v : Veiculo) (locadora : Bool) (frota : Nat) (idade valor : Rat) : Rat :=
  if idade > 15 then 0
  else if locadora ∧ v = .passeio ∧ idade ≤ 3 ∧ 20 ≤ frota then 5/1000 * valor
  else aliquotaIpva v * valor

/-- **Degrau da frota:** o mesmo carro de R$ 100 mil paga R$ 4.000 numa locadora de 19 carros e
R$ 500 numa de 20. -/
theorem degrau_frota :
    ipva .passeio true 19 1 100000 = 4000 ∧ ipva .passeio true 20 1 100000 = 500 := by
  native_decide

/-- O carro de locadora paga 1/8 do carro de uma pessoa; em SP, 1/4. -/
theorem locadora_rj_sp :
    ipva .passeio true 50 1 100000 = 500 ∧ Patrimonio.ipvaSP true .outro 1 100000 = 1000 := by
  native_decide

/-- Carro elétrico de R$ 200 mil: R$ 1.000 no RJ, R$ 8.000 em SP (que não tem alíquota para
elétrico). -/
theorem eletrico_rj_sp :
    ipva .eletrico false 0 1 200000 = 1000 ∧ SP.ipva2026 true false .outro 0 1 200000 = 8000 := by
  native_decide

/-- Um carro de R$ 20 mil com 15 anos paga R$ 800 no RJ; com 16, nada. Em SP só para com 21. -/
theorem idade_rj_sp :
    ipva .passeio false 0 15 20000 = 800 ∧ ipva .passeio false 0 16 20000 = 0 ∧
    SP.ipva2026 true false .outro 0 16 20000 = 800 := by native_decide

/-! ## 3. ITD (herança e doação) -/

/-- UFIR-RJ de 2026: R$ 4,9604. -/
def ufir : Rat := 49604/10000

/-- Lei 7.174, art. 26 (Lei 7.786/2017): a alíquota da faixa vale sobre o valor todo,
"considerando-se a totalidade dos bens e direitos transmitidos". -/
def aliquotaItd (v : Rat) : Rat :=
  if v ≤ 70000 * ufir then 4/100 else if v ≤ 100000 * ufir then 45/1000
  else if v ≤ 200000 * ufir then 5/100 else if v ≤ 300000 * ufir then 6/100
  else if v ≤ 400000 * ufir then 7/100 else 8/100

def itd (v : Rat) : Rat := aliquotaItd v * v

/-- **Degrau:** a herança de R$ 1.984.160 (400 mil UFIR) paga R$ 138.891,20; com R$ 1 a mais,
paga R$ 158.732,88. Um real a mais custa R$ 19.841,68. -/
theorem degrau_400_mil_ufir :
    400000 * ufir = 1984160 ∧ itd 1984160 = 694456/5 ∧ itd 1984161 = 3968322/25 ∧
    itd 1984161 - itd 1984160 = 496042/25 := by native_decide

/-- Há um degrau em cada faixa: R$ 1 a mais nos limites custa milhares de reais. -/
theorem degraus_em_toda_faixa :
    [70000, 100000, 200000, 300000, 400000].all
      (fun x : Rat => decide (itd (x * ufir + 1) - itd (x * ufir) > 1700)) = true := by
  native_decide

/-- A mesma tabela aplicada "naquilo que exceder" (LC 227, art. 156, § 2º), como em
`Patrimonio.porFaixas`. -/
def itdPorFaixas (v : Rat) : Rat :=
  Patrimonio.porFaixas 0 [(70000 * ufir, 4/100), (100000 * ufir, 45/1000), (200000 * ufir, 5/100),
    (300000 * ufir, 6/100), (400000 * ufir, 7/100)] (8/100) v

theorem por_faixas_respeita_8 (v : Rat) : itdPorFaixas v ≤ 8/100 * max 0 (v - 0) := by
  apply Patrimonio.respeita_teto
  · simp only [Patrimonio.Valida, ufir]; native_decide
  · native_decide
  · native_decide

/-- **Achado (EC 132):** a CF, art. 155, § 1º, VI, manda o ITCMD ser progressivo "em razão do
valor do quinhão". A lei do RJ olha "a totalidade dos bens": uma herança de R$ 4 milhões paga
R$ 320 mil com um herdeiro ou com quatro. Por quinhão e por faixas, pagaria R$ 271.140,06 com um
herdeiro e R$ 183.451,44 com quatro. -/
theorem quinhao_rj :
    itd 4000000 = 320000 ∧ itdPorFaixas 4000000 = 13557003/50 ∧
    4 * itdPorFaixas 1000000 = 4586286/25 := by native_decide

/-- Art. 8º, VII: herança de até 13 mil UFIR (R$ 64.485,20) não paga nada; acima, paga sobre tudo. -/
def itdHeranca (v : Rat) : Rat := if v ≤ 13000 * ufir then 0 else itd v

theorem degrau_isencao :
    itdHeranca 64485.2 = 0 ∧ itdHeranca 64486.2 = 322431/125 := by native_decide

/-- **Achado (erro de digitação):** o art. 26, I diz "4,0% (quatro e meio por cento)". Em número
4%; por extenso 4,5%. Usamos 4%, que é o que dá faixas crescentes (o inciso II já é 4,5%). -/
theorem inciso_I_ambiguo : (4/100 : Rat) ≠ 45/1000 := by native_decide

/-! ## 4. Previdência dos servidores (Rioprevidência) -/

/-- LC 195/2021, art. 10: 14% reto do ativo sobre a remuneração; art. 11, I e II: aposentado e
pensionista sobre o que passa do teto do INSS. -/
def ativo (s : Rat) : Rat := 14/100 * s
def aposentado (s : Rat) : Rat := if s ≤ Inss.teto then 0 else 14/100 * (s - Inss.teto)

/-- **14% único × tabela da União:** o RJ cobra menos de quem ganha a partir de R$ 21.300. No teto do
serviço público, o servidor da União paga R$ 7.552,71 e o do RJ, R$ 6.491,27: R$ 1.061 a menos por
mês. O RJ tem déficit e a EC 103 (art. 9º, § 4º) não o deixa cobrar menos que a União, mas ele cumpre:
pela Portaria MTP 1.467/2022, alíquota única de 14% basta (`Rpps.pisoDoEnte`). -/
theorem rj_menos_que_uniao (s : Rat) (h : 21300 ≤ s) : ativo s < Rpps.faixas s := by
  simp only [ativo, Rpps.faixas, Inss.faixas, Inss.descontoMaximo, Inss.minimo, Inss.fim2,
    Inss.fim3, Inss.teto, Rpps.fim5, Rpps.fim6, Rpps.fim7]
  repeat' split
  all_goals grind

theorem no_teto : Rpps.faixas Rpps.tetoConstitucional - ativo Rpps.tetoConstitucional > 1061 := by
  native_decide

/-- E cobra mais de quem ganha pouco: com R$ 3 mil, R$ 420 contra R$ 248,60 na União (e
R$ 343,79 em SP). -/
theorem rj_mais_embaixo : ativo 3000 = 420 ∧ SP.faixas 3000 = 34379/100 := by native_decide

/-- Art. 12: o Estado paga 28% (plano financeiro) ou 22% (plano previdenciário) sobre a mesma
base: entre uma e duas vezes o servidor, como a Lei 9.717 manda. O inciso II diz "22% (vinte e
um por cento)": mais um número que não bate com o extenso. -/
theorem parte_do_estado (s : Rat) (hs : 0 ≤ s) :
    Rpps.parteDoEnteValida (ativo s) (28/100 * s) ∧ Rpps.parteDoEnteValida (ativo s) (22/100 * s) := by
  simp only [Rpps.parteDoEnteValida, ativo]; constructor <;> constructor <;> grind

/-! ## 5. Gasto e dívida -/

/-- Rio de Janeiro, 2025 (Siconfi: RGF 3º quadrimestre, RREO 6º bimestre). -/
def rj2025 : SP.Contas :=
  { dtpExecutivo := 4595892668455/100, rclPessoal := 10048488351783/100,
    dcl := 21840506316158/100, rclDivida := 10053021064779/100,
    saudePct := 1471/100, educacaoPct := 2687/100 }

/-- **Achado:** em 2025 o pessoal do Executivo ficou em 45,7% da receita, no alerta (acima de
44,1%); a dívida ficou em 2,17 vezes a receita, acima do limite de 2 vezes do Senado, em
R$ 17,3 bi. Saúde (14,71%) e educação (26,87%) cumpriram os mínimos federais. -/
theorem rj_2025 :
    SP.situacaoPessoal rj2025 = .alerta ∧ SP.dividaDentro rj2025 = false ∧
    rj2025.dcl - 2 * rj2025.rclDivida > 17300000000 ∧
    rj2025.saudePct ≥ 12 ∧ rj2025.educacaoPct ≥ 25 := by native_decide

/-- Constituição do Estado, art. 314: "nunca menos de 35%" em educação. O STF suspendeu esse
caput (ADI 4102, cautelar de 2010); vale o mínimo federal de 25%. Pelo texto estadual, 2025
ficaria 8,13 pontos abaixo. -/
theorem educacao_texto_estadual : (35 : Rat) - rj2025.educacaoPct = 813/100 := by native_decide

/-! ### Propag (LC 212/2025): o juro da dívida com a União

Art. 5º: a dívida refinanciada é corrigida pelo IPCA e paga juro real de 0%, 1% ou 2% ao ano,
conforme o estado amortize, ponha dinheiro no fundo de equalização (§ 1º) e invista em educação,
saneamento, transporte etc. (§ 2º). Se atrasar o aporte, volta a 4% ao ano, retroativo. O
governo federal anunciou em 2026 a saída do RJ do Regime de Recuperação Fiscal para o Propag (não
lemos o termo de adesão). -/

/-- Saldo depois de um ano, em reais de hoje (o IPCA já descontado). -/
def saldoAposUmAno (saldo jurosReal : Rat) : Rat := saldo * (1 + jurosReal)

/-- Numa dívida de R$ 200 bi (exemplo próximo do RJ), cada ponto de juro real são R$ 2 bi por
ano; perder o desconto (de 0% para 4%) custa R$ 8 bi no primeiro ano. -/
theorem propag_exemplo :
    saldoAposUmAno 200000000000 (4/100) - saldoAposUmAno 200000000000 0 = 8000000000 ∧
    saldoAposUmAno 200000000000 (1/100) - saldoAposUmAno 200000000000 0 = 2000000000 := by
  native_decide

end Estados.RJ
