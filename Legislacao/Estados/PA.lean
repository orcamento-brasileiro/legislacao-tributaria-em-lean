import Legislacao.Estados.PE
import Legislacao.Estados.GO

/-!
# Pará: ICMS, IPVA, ITCD, previdência dos servidores, pessoal e dívida

Textos lidos em 15/12/2026 (detalhes e links em `estados/PA.md`). O site de leis da Secretaria da
Fazenda (Sefa) não respondeu; tudo vem do Banco de Leis da Assembleia (Alepa), que guarda o texto
de cada lei como publicado e, para as leis antigas, uma consolidação que parou no tempo.

- **ICMS:** Lei 5.530/1989, art. 12 (redação da Lei 7.322/2009, com o inciso VII da Lei 9.755/2022
  e as alíneas "c" e "d" do inciso V das Leis 9.259/2021 e 11.215/2025). Lei 5.546/1989 (a lista
  dos "supérfluos").
- **IPVA:** Lei 6.017/1996, arts. 3º e 10, com as Leis 6.427/2001, 8.867/2019, 10.288/2023,
  10.307/2023, 11.233/2025 e 11.282/2025.
- **ITCD:** Lei 5.529/1989 (art. 3º, isenções) com a Lei 8.868/2019 (art. 1º, § 2º, e art. 8º, a
  tabela, desde 1º/1/2020).
- **Previdência:** LC 39/2002, art. 84, na redação da LC 128/2020.
- **Constituição:** EC 137/2025 (art. 155, § 6º, III, "e"); Código de Trânsito, art. 96.
- **Dados:** Siconfi (Tesouro), RGF do 3º quadrimestre e RREO (Anexos 4, 6 e 14) de 2024 e 2025.

Valores em reais.
-/

namespace Estados.PA

/-! ## 1. ICMS (Lei 5.530/1989, art. 12) -/

/-- Art. 12, VII (Lei 9.755/2022): 19% "nas demais operações e prestações", com efeito 90 dias
depois de 16/12/2022, isto é, desde 16/3/2023. Antes, 17%. -/
def geral : Rat := 19 / 100

inductive Produto where
  | geral
  | superfluo       -- I, a: bebida alcoólica, fumo, arma e munição, fogos, joias (Lei 5.546)
  | comunicacao     -- I, b: 30% no texto
  | gasolina        -- II: 28% no texto (hoje valor fixo por litro, LC 192)
  | energia         -- III, a: 25% no texto
  | alcool          -- III, b: o inciso diz 25%; a alínea diz 26% desde setembro de 2010
  | refrigerante    -- IV: 21%
  | refeicao        -- V, a: 12%
  | carroNovo       -- V, b: 12% (veículo novo vendido com substituição tributária)
  | maquinaIndustria -- V, c (Lei 9.259/2021): 12%
  | maquinaImportada -- VI: 7%
  deriving DecidableEq, Repr

/-- O que o texto do art. 12 diz, alínea por alínea. Para o álcool usamos o número da alínea (26%),
que é a regra mais específica e mais recente do próprio artigo. -/
def aliquotaTexto : Produto → Rat
  | .geral => geral
  | .superfluo | .comunicacao => 30 / 100
  | .gasolina => 28 / 100
  | .energia => 25 / 100
  | .alcool => 26 / 100
  | .refrigerante => 21 / 100
  | .refeicao | .carroNovo | .maquinaIndustria => 12 / 100
  | .maquinaImportada => 7 / 100

/-- Essencial pela LC 194/2022 (CTN, art. 18-A): combustível, energia, comunicação. -/
def essencial : Produto → Bool
  | .comunicacao | .gasolina | .energia | .alcool => true
  | _ => false

/-- O que vale depois da LC 194: essencial não passa da geral. -/
def aliquota (p : Produto) : Rat :=
  if essencial p then min (aliquotaTexto p) geral else aliquotaTexto p

/-- **Provado:** nenhuma alíquota passa de 30%. -/
theorem maior_aliquota : ∀ p : Produto, aliquota p ≤ 30 / 100 := by
  intro p; cases p <;> native_decide

/-- **Achado: texto morto.** O art. 12 ainda cobra 30% da comunicação, 25% da energia, 28% da
gasolina e 26% do álcool, tudo acima da geral de 19%. A LC 194 (e o STF, Tema 745) não deixam;
não achamos lei do Pará que tenha mudado esses incisos depois de 2022. -/
theorem texto_acima_da_geral :
    ∀ p : Produto, essencial p = true → aliquotaTexto p > geral := by
  intro p h; cases p <;> simp [essencial] at h <;> native_decide

/-- **Provado:** com o teto da LC 194, os essenciais ficam na geral. Numa conta de luz de R$ 200,
o texto daria R$ 50 de ICMS; a regra federal dá R$ 38. -/
theorem essencial_na_geral :
    (∀ p : Produto, essencial p = true → aliquota p = geral) ∧
    aliquotaTexto .energia * 200 = 50 ∧ aliquota .energia * 200 = 38 := by
  refine ⟨?_, by native_decide, by native_decide⟩
  intro p h; cases p <;> simp [essencial] at h <;> native_decide

/-- **Achado: o artigo se contradiz no álcool.** O inciso III diz "a alíquota de 25%" e, logo
abaixo, a alínea "b" diz 28% a partir de janeiro de 2010 e 26% a partir de setembro de 2010. A
diferença é 1 ponto: R$ 2 num tanque de R$ 200. (Hoje o teto da LC 194 torna as duas letras
mortas.) -/
def alcoolPeloInciso : Rat := 25 / 100

theorem alcool_dois_numeros :
    aliquotaTexto .alcool - alcoolPeloInciso = 1 / 100 ∧
    (aliquotaTexto .alcool - alcoolPeloInciso) * 200 = 2 := by native_decide

/-- **Achado: o site da Assembleia mostra a alíquota velha.** A Lei 5.530 consolidada no Banco
de Leis da Alepa (arquivo de fevereiro de 2023) ainda traz "17% nas demais operações"; a Lei
9.755/2022, no mesmo site, diz 19%. Quem confiar no texto consolidado erra R$ 2 em cada R$ 100. -/
def geralNoTextoConsolidado : Rat := 17 / 100

theorem consolidado_desatualizado : (geral - geralNoTextoConsolidado) * 100 = 2 := by native_decide

/-- O supérfluo paga 30%: uma cerveja de R$ 10 leva R$ 3 de ICMS (R$ 1,90 se fosse produto
comum). O Pará não tem adicional de fundo de pobreza: não achamos lei de FECOP no Banco de Leis. -/
theorem cerveja : aliquota .superfluo * 10 = 3 ∧ geral * 10 = 19 / 10 := by native_decide

/-- **Carro novo paga menos que pão.** O veículo novo vendido com substituição tributária paga
12% (inciso V, "b"), abaixo da geral: um carro de R$ 80 mil leva R$ 9.600, e não R$ 15.200. Em
Pernambuco, o mesmo carro paga 22,5% (R$ 18.000). -/
theorem carro_novo :
    aliquota .carroNovo * 80000 = 9600 ∧ geral * 80000 = 15200 ∧
    PE.icmsCarroNovo false 80000 = 18000 := by native_decide

/-- Pará contra Pernambuco e Goiás no produto comum: 19%, 20,5% e 19%. -/
theorem geral_vizinhos : geral < PE.geral ∧ geral = GO.geral := by native_decide

/-- Na compra de outro estado, o consumidor do Pará paga 19% de qualquer jeito; a alíquota entre
estados (7% vindo do Sul e Sudeste, 12% do resto) só divide o dinheiro (módulo `Icms`). -/
theorem consumidor_paga_a_do_para (i p1 p2 : Rat) :
    Icms.origem i p1 + Icms.destino i geral p1 p2 = geral * p2 :=
  Icms.total_e_do_destino i geral p1 p2

/-! ## 2. IPVA (Lei 6.017/1996, arts. 3º e 10) -/

inductive Tipo where
  | onibusOuCaminhao  -- art. 10, I: 1% (ônibus, caminhão, cavalo mecânico e "outro veículo")
  | moto              -- art. 10, I: 1%
  | automovel         -- art. 10, III: 2,5% (automóvel e caminhonete)
  | barcoOuAviao      -- art. 10, III: 2,5% (barco de recreio, jet ski, avião particular)
  deriving DecidableEq, Repr

/-- Um veículo, com o que a lei olha. -/
structure Veiculo where
  tipo : Tipo
  valor : Rat
  idade : Nat := 3
  cc : Nat := 0
  eletrico : Bool := false
  /-- Art. 3º, § 6º, II: para o elétrico vale o preço da nota do carro novo, não o de hoje. -/
  valorNota : Rat := 0
  locadora : Bool := false
  /-- Art. 3º, XVIII: o dono não tem outro veículo. -/
  unicoVeiculo : Bool := false
  /-- Multas de trânsito nos últimos 2 anos (art. 3º, § 7º). -/
  multas : Nat := 0

def aliquotaIpva (v : Veiculo) : Rat :=
  if v.locadora then 1 / 100   -- art. 10, IV (Lei 11.233/2025)
  else match v.tipo with
    | .onibusOuCaminhao | .moto => 1 / 100
    | .automovel | .barcoOuAviao => 25 / 1000

/-- "Veículo de uso rodoviário" (art. 3º, VI): tudo menos barco e avião. -/
def rodoviario : Tipo → Bool
  | .barcoOuAviao => false
  | _ => true

/-- "Veículo de passageiros" (Código de Trânsito, art. 96, II, "a"), sem ônibus, que a EC 137
deixa de fora. -/
def dePassageiros : Tipo → Bool
  | .moto | .automovel => true
  | _ => false

/-- Art. 3º, § 7º: a isenção da moto até 200 cc é inteira sem multa nos últimos 2 anos, de 50% com
uma multa e de 30% nos demais casos. -/
def isencaoMoto (multas : Nat) : Rat :=
  if multas = 0 then 1 else if multas = 1 then 1 / 2 else 3 / 10

/-- O IPVA pelo texto da lei do Pará.
- art. 3º, VI: veículo rodoviário com mais de 15 anos, isento;
- art. 3º, III: menos de 50 cc, isento;
- art. 3º, XVII (Lei 11.282/2025): elétrico até R$ 150 mil (pela nota do carro novo), isento;
- art. 3º, XVIII (Lei 11.233/2025): moto até 200 cc de quem não tem outro veículo. -/
def ipvaLei (v : Veiculo) : Rat :=
  if rodoviario v.tipo ∧ v.idade > 15 then 0
  else if v.tipo = .moto ∧ v.cc < 50 then 0
  else if v.eletrico ∧ v.valorNota ≤ 150000 then 0
  else if v.tipo = .moto ∧ v.cc ≤ 200 ∧ v.unicoVeiculo then
    aliquotaIpva v * v.valor * (1 - isencaoMoto v.multas)
  else aliquotaIpva v * v.valor

/-- Com a EC 137/2025: veículo de passageiros com 20 anos ou mais não paga. -/
def ipvaCF (v : Veiculo) : Rat :=
  if v.idade ≥ 20 ∧ dePassageiros v.tipo then 0 else ipvaLei v

/-- **Provado: o Pará já cumpre a EC 137, para qualquer veículo.** A isenção de 15 anos é mais
larga que a da Constituição (20 anos), e vale também para moto. -/
theorem cumpre_ec137 (v : Veiculo) : ipvaLei v = ipvaCF v := by
  unfold ipvaCF
  split
  · rename_i h
    obtain ⟨h1, h2⟩ := h
    have hr : rodoviario v.tipo = true := by
      cases ht : v.tipo <;> simp_all [dePassageiros, rodoviario]
    have hi : v.idade > 15 := by omega
    simp [ipvaLei, hr, hi]
  · rfl

/-- **Degrau dos 15 anos:** um carro de R$ 30 mil paga R$ 750 com 15 anos e nada com 16. -/
theorem degrau_15_anos :
    ipvaLei { tipo := .automovel, valor := 30000, idade := 15 } = 750 ∧
    ipvaLei { tipo := .automovel, valor := 30000, idade := 16 } = 0 := by native_decide

/-- **Degrau do elétrico:** com nota de R$ 150.000 não paga; com nota de R$ 150.000,01, paga
R$ 3.750 por ano. E o valor é o da nota do carro novo (§ 6º, II): o elétrico que custou R$ 160 mil
e hoje vale R$ 90 mil paga R$ 2.250 todo ano, para sempre (até os 15 anos). -/
theorem degrau_eletrico :
    ipvaLei { tipo := .automovel, valor := 150000, eletrico := true, valorNota := 150000 } = 0 ∧
    ipvaLei { tipo := .automovel, valor := 15000001/100, eletrico := true,
              valorNota := 15000001/100 } > 3750 ∧
    ipvaLei { tipo := .automovel, valor := 90000, eletrico := true, valorNota := 160000 } = 2250 := by
  native_decide

/-- **Degrau das cilindradas e as multas.** Uma moto de R$ 20 mil e 200 cc, de quem não tem outro
veículo, paga nada sem multa, R$ 100 com uma multa e R$ 140 com duas; com 201 cc, paga R$ 200.
**Nossa leitura:** a lei amarra um desconto de imposto ao histórico de multas, coisa que outros
estados não fazem; o imposto é sobre a propriedade, e a multa já é a pena da infração. -/
theorem moto_200_cc :
    ipvaLei { tipo := .moto, valor := 20000, cc := 200, unicoVeiculo := true } = 0 ∧
    ipvaLei { tipo := .moto, valor := 20000, cc := 200, unicoVeiculo := true, multas := 1 } = 100 ∧
    ipvaLei { tipo := .moto, valor := 20000, cc := 200, unicoVeiculo := true, multas := 2 } = 140 ∧
    ipvaLei { tipo := .moto, valor := 20000, cc := 201, unicoVeiculo := true } = 200 := by
  native_decide

/-- **Locadora:** o mesmo carro de R$ 100 mil paga R$ 2.500 de uma pessoa e R$ 1.000 de uma
locadora (art. 10, IV). -/
theorem locadora :
    ipvaLei { tipo := .automovel, valor := 100000 } = 2500 ∧
    ipvaLei { tipo := .automovel, valor := 100000, locadora := true } = 1000 := by native_decide

/-- O carro de R$ 100 mil com 3 anos: R$ 2.500 no Pará, R$ 2.400 em Pernambuco, R$ 3.000 em Goiás
(até 100 cv), R$ 2.000 em Santa Catarina e R$ 4.000 em São Paulo. -/
theorem carro_100_mil_vizinhos :
    ipvaLei { tipo := .automovel, valor := 100000 } = 2500 ∧
    PE.ipvaLei 2028 .carro 100000 3 = 2400 ∧
    GO.ipva (GO.carro 100) 3 0 false 100000 = 3000 ∧
    SC.ipva .passeio false 3 0 false 100000 = 2000 ∧
    Patrimonio.ipvaSP false .outro 3 100000 = 4000 := by native_decide

/-- O avião particular de R$ 2 milhões paga R$ 50 mil por ano, mas o barco de pescador e o trator
não pagam: a Lei 11.233/2025 revogou as isenções antigas porque a EC 132 os tornou imunes. -/
theorem aviao : ipvaLei { tipo := .barcoOuAviao, valor := 2000000 } = 50000 := by native_decide

/-! ## 3. ITCD (Lei 5.529/1989 com a Lei 8.868/2019, art. 8º) -/

/-- UPF-PA de 2026: R$ 5,0155 (Portaria Sefa 640/2025, segundo nota da imprensa especializada;
não conferimos no Diário Oficial porque o site da Sefa não respondeu). -/
def upf : Rat := 50155 / 10000

/-- Art. 8º, I: herança. 2% até 15 mil UPF, 3% até 50 mil, 4% até 150 mil, 5% até 350 mil, 6%
acima; "naquilo que a excede, o limite da faixa subsequente" (§ 1º): faixa por faixa. -/
def faixasHeranca : List (Rat × Rat) :=
  [(150465 / 2, 2/100), (250775, 3/100), (752325, 4/100), (1755425, 5/100)]

/-- Art. 8º, II: doação. 2% até 60 mil UPF, 3% até 120 mil, 4% acima. -/
def faixasDoacao : List (Rat × Rat) := [(300930, 2/100), (601860, 3/100)]

theorem faixas_em_reais :
    faixasHeranca.map (·.1) = [15000 * upf, 50000 * upf, 150000 * upf, 350000 * upf] ∧
    faixasDoacao.map (·.1) = [60000 * upf, 120000 * upf] := by native_decide

def heranca (q : Rat) : Rat := Patrimonio.porFaixas 0 faixasHeranca (6 / 100) q
def doacao (b : Rat) : Rat := Patrimonio.porFaixas 0 faixasDoacao (4 / 100) b

theorem faixas_validas :
    Patrimonio.Valida (6 / 100) 0 faixasHeranca ∧ Patrimonio.Valida (4 / 100) 0 faixasDoacao := by
  simp only [Patrimonio.Valida, faixasHeranca, faixasDoacao]; native_decide

/-- **Provado:** a herança nunca paga mais de 6% e a doação mais de 4%: bem abaixo do teto de 8%
do Senado. -/
theorem heranca_ate_6 (q : Rat) : heranca q ≤ 6 / 100 * max 0 q := by
  have := Patrimonio.respeita_teto (6/100) faixasHeranca 0 (6/100) q faixas_validas.1
    (by grind) (by grind)
  simp only [heranca]; rwa [show q - 0 = q by grind] at this

theorem doacao_ate_4 (b : Rat) : doacao b ≤ 4 / 100 * max 0 b := by
  have := Patrimonio.respeita_teto (4/100) faixasDoacao 0 (4/100) b faixas_validas.2
    (by grind) (by grind)
  simp only [doacao]; rwa [show b - 0 = b by grind] at this

/-- **Achado: doar em vida nunca custa mais que deixar de herança, para qualquer valor.** Cada
faixa da doação tem alíquota menor ou igual à da herança no mesmo trecho. -/
theorem doar_nunca_custa_mais (q : Rat) : doacao q ≤ heranca q := by
  simp only [doacao, heranca, faixasDoacao, faixasHeranca, Patrimonio.porFaixas]
  grind

/-- Em reais: R$ 1 milhão paga R$ 39.216,68 de herança e R$ 30.972,10 de doação; R$ 4 milhões,
R$ 211.662,43 e R$ 150.972,10. -/
theorem um_milhao :
    heranca 1000000 = 1568667 / 40 ∧ doacao 1000000 = 309721 / 10 ∧
    heranca 4000000 = 8466497 / 40 ∧ doacao 4000000 = 1509721 / 10 := by native_decide

/-- **Sem isenção por valor.** A herança de R$ 50 mil paga R$ 1.000 no Pará; em Pernambuco
(isenção de R$ 80 mil) não paga nada. A de R$ 1 milhão: R$ 39.216,68 no Pará, R$ 45.400 em
Pernambuco, R$ 63.500 em Goiás e R$ 40 mil em São Paulo. -/
theorem vizinhos_heranca :
    heranca 50000 = 1000 ∧ PE.itcmd 50000 = 0 ∧
    PE.itcmd 1000000 = 45400 ∧ GO.itcd false 1000000 = 63500 ∧
    Patrimonio.itcmdSP 1000000 = 40000 := by native_decide

/-- **EC 132: progressivo pelo quinhão.** "Ocorrem tantos fatos geradores distintos quantos forem
os herdeiros" (art. 1º, § 2º): R$ 4 milhões para um filho pagam R$ 211.662,43; para quatro filhos
(R$ 1 milhão cada), R$ 156.866,70. -/
theorem progressivo_pelo_quinhao :
    heranca 4000000 = 8466497 / 40 ∧ 4 * heranca 1000000 = 1568667 / 10 := by native_decide

/-- **Doações somadas só dentro do ano civil** (art. 8º, § 2º). Doar R$ 600 mil de uma vez paga
R$ 14.990,70; em duas doações de R$ 300 mil no mesmo ano, o mesmo; em dois anos, R$ 12.000.
**Nossa leitura:** a LC 227/2026 (art. 155) deixa o prazo para o estado, e o Pará escolheu o mais
curto possível: virar o ano economiza R$ 2.990,70. -/
theorem virar_o_ano :
    doacao 600000 = 149907 / 10 ∧
    (Patrimonio.pagamentos doacao 0 [300000, 300000]).sum = 149907 / 10 ∧
    2 * doacao 300000 = 12000 := by native_decide

/-! ## 4. Previdência dos servidores (LC 39/2002, art. 84, redação da LC 128/2020) -/

/-- Art. 84, I: o servidor paga 14% sobre a base inteira (até o teto do INSS para quem entrou
depois da previdência complementar, parágrafo único). -/
def servidor (s : Rat) : Rat := 14 / 100 * s

/-- Art. 84, II: aposentado e pensionista pagam 14% do que passa do teto do INSS. -/
def aposentado (s : Rat) : Rat := if s ≤ Inss.teto then 0 else 14 / 100 * (s - Inss.teto)

/-- Art. 84, IV e V: o Estado paga 23% no fundo antigo (FINANPREV) e 14% no novo (FUNPREV). -/
def estadoFinanprev (s : Rat) : Rat := 23 / 100 * s
def estadoFunprev (s : Rat) : Rat := 14 / 100 * s

/-- **Provado:** a parte do Estado fica entre uma e duas vezes a do servidor (Lei 9.717, art. 2º). -/
theorem parte_do_estado_valida (s : Rat) (h : 0 ≤ s) :
    Rpps.parteDoEnteValida (servidor s) (estadoFinanprev s) ∧
    Rpps.parteDoEnteValida (servidor s) (estadoFunprev s) := by
  simp only [Rpps.parteDoEnteValida, servidor, estadoFinanprev, estadoFunprev]; grind

/-- O fundo antigo (em repartição) fechou 2025 com R$ 1,57 bilhão a menos (RREO Anexo 4,
liquidado); o Tesouro pôs R$ 1,45 bilhão. Com déficit, o piso da EC 103 é 14%: o Pará está no piso. -/
def resultadoFundoAntigo2025 : Rat := -156523214951 / 100

theorem no_piso_da_ec103 :
    resultadoFundoAntigo2025 < 0 ∧ (14 / 100 : Rat) ≥ Rpps.pisoDoEnte true := by native_decide

/-- **A reta e a tabela da União se cruzam em R$ 21.245,97.** Abaixo disso o servidor do Pará
paga mais que o federal; acima, menos. Com R$ 3 mil: R$ 420 contra R$ 248,60. -/
def empate : Rat := 10622987 / 500

theorem empate_exato : Rpps.faixas empate = servidor empate ∧
    servidor 3000 = 420 ∧ Rpps.faixas 3000 = 1242999 / 5000 := by native_decide

theorem paga_menos_acima (s : Rat) (h : empate < s) : servidor s < Rpps.faixas s := by
  simp only [Rpps.faixas, Inss.faixas, Inss.descontoMaximo, Inss.minimo, Inss.fim2, Inss.fim3,
    Inss.teto, Rpps.fim5, Rpps.fim6, Rpps.fim7, servidor, empate] at *
  repeat' split
  all_goals grind

/-- **O aposentado paga só acima do teto do INSS, e um pouco menos que na União.** A Constituição
(art. 149, § 1º-A) deixaria o Pará, que tem déficit, cobrar acima do salário mínimo; ele não usa.
Aposentado de R$ 5 mil: nada (com a regra do déficit seriam R$ 473,06). De R$ 10 mil: R$ 213,42 no
Pará e R$ 221,05 na União. -/
theorem aposentado_exemplos :
    aposentado 5000 = 0 ∧ Rpps.aposentadoComDeficit (14/100) 5000 = 47306 / 100 ∧
    aposentado 10000 = 213423 / 1000 ∧ Rpps.aposentado 10000 = 884181 / 4000 := by native_decide

/-! ## 5. Pessoal, dívida, saúde e educação: os números de 2025 (Siconfi) -/

/-- RGF Anexo 1, 3º quadrimestre de 2025, Poder Executivo. -/
def dtp2025 : Rat := 1700118116013 / 100
def rclPessoal2025 : Rat := 4465731294414 / 100

/-- O relatório usa 48,6% como limite do Executivo, não 49%. **A lei diz** (LRF, art. 20, § 4º):
nos estados com Tribunal de Contas dos Municípios, como o Pará, o Legislativo fica com 3,4% e o
Executivo com 48,6%. -/
def limiteExecutivo : Rat := 486 / 1000

/-- **Provado com os números declarados:** pessoal em 38,07% da receita, abaixo do alerta (90% de
48,6% = 43,74%). Em 2024 eram 40,55%. -/
theorem pessoal_2025 :
    dtp2025 < 90 / 100 * (limiteExecutivo * rclPessoal2025) ∧
    38 / 100 * rclPessoal2025 < dtp2025 ∧ dtp2025 < 381 / 1000 * rclPessoal2025 := by native_decide

/-- RGF Anexo 2: dívida consolidada líquida e receita ajustada. -/
def dcl2025 : Rat := 402709405901 / 100
def rclDivida2025 : Rat := 4468834705314 / 100

/-- **Provado:** a dívida líquida é 9% da receita (limite 200%). Em 2024 era 7,2%. -/
theorem divida_2025 :
    dcl2025 < 2 * rclDivida2025 ∧ 9 / 100 * rclDivida2025 < dcl2025 ∧
    dcl2025 < 10 / 100 * rclDivida2025 := by native_decide

/-- RREO Anexo 14, como declarado: educação 28,88% (mínimo 25%), saúde 14,32% (mínimo 12%). Em
2024, a saúde ficou em 12,57%: perto do mínimo. -/
theorem minimos_2025 :
    (25 : Rat) ≤ 2888 / 100 ∧ (12 : Rat) ≤ 1432 / 100 ∧ (12 : Rat) ≤ 1257 / 100 := by native_decide

/-- Gasto de saúde declarado em 2025 e a folga sobre o mínimo: com 14,32% (arredondado, entre
14,315% e 14,325%), sobram entre R$ 834 e 840 milhões acima dos 12%. -/
def saude2025 : Rat := 516367238542 / 100

def folga (gasto pct minimo : Rat) : Rat := gasto - minimo / pct * gasto

theorem folga_saude :
    folga saude2025 (14315 / 1000) 12 > 834000000 ∧ folga saude2025 (14325 / 1000) 12 < 840000000 := by
  native_decide

/-- Resultado primário de 2025 sem a previdência, que é como a meta da LDO é medida (RREO Anexos 6
e 14): −R$ 769,1 milhões, contra uma meta de −R$ 3,85 bilhões. O déficit foi menor que o permitido.
Com a previdência, −R$ 1,22 bilhão. -/
def primario2025 : Rat := -76912670197 / 100
def meta2025 : Rat := -3852857000

theorem primario_melhor_que_a_meta : meta2025 < primario2025 ∧ primario2025 < 0 := by native_decide

end Estados.PA
