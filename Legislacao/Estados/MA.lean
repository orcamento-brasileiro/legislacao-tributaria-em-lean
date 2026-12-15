import Legislacao.Estados.CE
import Legislacao.Pessoal

/-!
# Maranhão: ICMS e fundo de pobreza, IPVA, ITCD, previdência, pessoal e dívida

Textos lidos em 15/12/2026 (detalhes e links em `estados/MA.md`). O Maranhão não publica um texto
consolidado que pudéssemos abrir: o site de legislação da Sefaz-MA recusa a conexão (certificado
inválido). A lei abaixo foi **montada** a partir do texto original da Lei 7.799/2002 e de cada lei que
a mudou, todas em PDF no arquivo oficial da Assembleia (`arquivos.al.ma.leg.br`).

- **ICMS:** Lei 7.799/2002, art. 23, com as Leis 10.542/2016, 10.956/2018, 11.011/2019,
  11.184/2019, 11.224/2020, 11.867/2022 (20% desde 1º/4/2023), 12.120/2023 (22% desde 19/2/2024) e
  12.426/2024 (23% e a nova faixa de 30,5%, desde 23/2/2025).
- **Fundo de pobreza (FUMACOP):** Lei 8.205/2004, arts. 2º, V, e 5º, com as Leis 10.956/2018,
  12.120/2023, 12.426/2024 e 12.577/2025.
- **IPVA:** Lei 7.799, arts. 87, 88 e 92, com as Leis 10.283/2015, 10.956/2018 e 11.184/2019.
- **ITCD:** Lei 7.799, arts. 107-A e 110, com as Leis 9.127/2010 e 10.283/2015.
- **Previdência:** LC 219/2019 (muda os arts. 55 e 58 da LC 73/2004).
- **Dados:** Siconfi, RGF do 3º quadrimestre e RREO Anexo 14 de 2025.
-/

namespace Estados.MA

/-! ## 1. ICMS (Lei 7.799, art. 23) e o FUMACOP (Lei 8.205, art. 5º) -/

/-- Art. 23, III, na redação da Lei 12.426/2024: 23% desde 23/2/2025. Antes: 18% até março de
2023, 20% (Lei 11.867) e 22% (Lei 12.120). -/
def geral : Rat := 23 / 100

def geralNoAno : Nat → Rat
  | 2022 => 18 / 100
  | 2023 => 20 / 100
  | 2024 => 22 / 100
  | _ => geral

/-- Em três anos a alíquota geral subiu 5 pontos: numa compra de R$ 1.000, R$ 50 a mais. -/
theorem subiu_cinco_pontos : (geralNoAno 2025 - geralNoAno 2022) * 1000 = 50 := by native_decide

inductive Produto where
  | geral | energia | telecom | etanol
  | refrigerante        -- III, "g" (geral) + FUMACOP (art. 5º, XIX e XXVII)
  | bebidaAlcoolica     -- VII, "b": 28,5% + FUMACOP (II)
  | energetico          -- VII, "d": 28,5% (sem inciso próprio no FUMACOP)
  | cigarro             -- VIII, "k": 30,5% + FUMACOP (I)
  | arma | joia         -- VIII, "a" e "c": 30,5% + FUMACOP (IX e X)
  | cervejaMandioca     -- II, "m": 12% (pelo menos 15% de fécula, garrafa retornável)
  | bauxita             -- II, "n": 12%
  | dieselTexto         -- II-A: 16,5% + FUMACOP (XXVI); ver a nota sobre o ICMS por litro
  | glpTexto            -- II-B: 14%
  deriving DecidableEq, Repr

/-- A alíquota do art. 23. -/
def aliquota : Produto → Rat
  | .geral | .energia | .telecom | .etanol | .refrigerante => geral
  | .bebidaAlcoolica | .energetico => 285 / 1000
  | .cigarro | .arma | .joia => 305 / 1000
  | .cervejaMandioca | .bauxita => 12 / 100
  | .dieselTexto => 165 / 1000
  | .glpTexto => 14 / 100

/-- Lei 8.205, art. 2º, V, e art. 5º: "parcela adicional ... de dois pontos percentuais". A Lei
12.426 tirou gasolina, telecomunicação e energia da lista (art. 14); o diesel (XXVI, Lei
10.956) ficou. -/
def fumacop : Produto → Rat
  | .refrigerante | .bebidaAlcoolica | .cigarro | .arma | .joia | .dieselTexto => 2 / 100
  | _ => 0

/-- **Nossa leitura:** o adicional soma-se à alíquota do art. 23 (a lei diz "adicional"). -/
def total (p : Produto) : Rat := aliquota p + fumacop p

def essencial : Produto → Bool
  | .energia | .telecom | .etanol | .dieselTexto | .glpTexto => true
  | _ => false

/-- **Provado:** a maior carga é 32,5% (cigarro, arma e joia, com o FUMACOP). -/
theorem maior_carga : ∀ p, total p ≤ 325 / 1000 := by intro p; cases p <;> native_decide

/-- **Provado (LC 194):** desde a Lei 12.426, energia, telecomunicação e etanol pagam a geral, sem
fundo de pobreza. -/
theorem energia_e_telecom_na_geral :
    total .energia = geral ∧ total .telecom = geral ∧ total .etanol = geral := by native_decide

/-- **Achado (nossa leitura): fundo de pobreza no diesel.** A Lei 8.205 ainda lista o óleo diesel e
o biodiesel (art. 5º, XXVI). O ADCT (art. 82, § 1º) só deixa o adicional nos "supérfluos", e a LC
194 diz que combustível é essencial. Desde 2023 o ICMS do diesel é um valor fixo por litro, igual
no país (LC 192), e os 16,5% + 2 do texto não são usados: o texto ficou morto, mas não foi
revogado. -/
theorem fumacop_no_diesel : essencial .dieselTexto = true ∧ fumacop .dieselTexto = 2 / 100 := by
  native_decide

/-- O Maranhão cobra mais que os vizinhos: geral de 23% (PE 20,5%, CE 20%) e cigarro com 32,5%
(PE 29%, CE 28%). Numa compra de R$ 1.000: R$ 25 a mais que no Recife, R$ 30 a mais que em
Fortaleza. -/
theorem mais_caro_que_os_vizinhos :
    geral > PE.geral ∧ geral > CE.geral ∧ total .cigarro > PE.aliquota .cigarro ∧
    (geral - PE.geral) * 1000 = 25 ∧ (geral - CE.geral) * 1000 = 30 := by native_decide

/-! ### Os degraus do FUMACOP (art. 5º, XXIX e XXXII)

Celular "a partir de R$ 5.000" e carro "com valor venal acima de R$ 150.000" pagam os 2 pontos do
fundo sobre o preço inteiro. -/

def icmsCelular (preco : Rat) : Rat := if preco ≥ 5000 then (geral + 2/100) * preco else geral * preco
def icmsCarro (preco : Rat) : Rat := if preco > 150000 then (geral + 2/100) * preco else geral * preco

/-- **Degrau:** um celular de R$ 4.999,99 paga uns R$ 1.150 de ICMS; o de R$ 5.000, R$ 1.250. Um
centavo custa uns R$ 100. -/
theorem degrau_celular :
    icmsCelular (499999 / 100) < 115000 / 100 ∧ icmsCelular 5000 = 1250 := by native_decide

/-- **Degrau:** o carro de R$ 150.000 paga R$ 34.500 de ICMS (alíquota da nota); com um centavo a
mais, R$ 37.500. Um centavo custa R$ 3.000. -/
theorem degrau_carro :
    icmsCarro 150000 = 34500 ∧ icmsCarro (15000001 / 100) - icmsCarro 150000 > 3000 := by
  native_decide

/-! ### A letra que se repetiu (art. 23, VII)

A Lei 10.956/2018 criou o inciso VII (28,5%). No texto publicado pela Assembleia, a alínea "g"
aparece duas vezes ("g) drones", "g) outras aeronaves"), e a lista termina em "i) joias". As leis
seguintes contam como se não houvesse letra repetida: a 12.120/2023 acrescenta a alínea "k" (sem
existir "j"), a 11.867/2022 revoga a "i" querendo tirar a gasolina (LC 194) e a 12.426/2024 revoga a
"j" querendo tirar as joias. -/

inductive ItemVII where
  | armas | bebidas | isotonicos | energeticos | barcos | rodas | drones | aeronaves | gasolina | joias
  deriving DecidableEq, Repr

/-- As letras como as leis seguintes contam (a a j). -/
def letraContada : ItemVII → Char
  | .armas => 'a' | .bebidas => 'b' | .isotonicos => 'c' | .energeticos => 'd' | .barcos => 'e'
  | .rodas => 'f' | .drones => 'g' | .aeronaves => 'h' | .gasolina => 'i' | .joias => 'j'

/-- As letras como estão impressas na Lei 10.956 (com "g" duas vezes). -/
def letraImpressa : ItemVII → Char
  | .armas => 'a' | .bebidas => 'b' | .isotonicos => 'c' | .energeticos => 'd' | .barcos => 'e'
  | .rodas => 'f' | .drones => 'g' | .aeronaves => 'g' | .gasolina => 'h' | .joias => 'i'

/-- A gasolina continua no inciso VII (28,5%) depois da Lei 11.867, que revogou a alínea "i"? -/
def gasolinaFicaEm28 (letra : ItemVII → Char) : Bool := letra .gasolina != 'i'

/-- **Achado (texto contraditório):** pela letra impressa, a Lei 11.867 revogou as joias, e a
gasolina continuaria a 28,5%, acima da geral (o que a LC 194 proíbe); pela contagem das leis
seguintes, revogou a gasolina. Num tanque de R$ 250, a diferença entre as duas leituras é de
R$ 13,75 (5,5 pontos). Lemos como as leis seguintes contam. -/
theorem letra_repetida :
    gasolinaFicaEm28 letraImpressa = true ∧ gasolinaFicaEm28 letraContada = false ∧
    letraImpressa .drones = letraImpressa .aeronaves ∧
    (285 / 1000 - geral) * 250 = 1375 / 100 := by native_decide

/-! ## 2. IPVA (Lei 7.799, arts. 88 e 92, na redação das Leis 10.283, 10.956 e 11.184) -/

inductive Veiculo where
  | onibus | caminhao                   -- 88, I, "a": 1%
  | moto (cilindrada : Nat)            -- 88, I, "b" (até R$ 10 mil): 1%; II (acima): 2%
  | carro                              -- 88, III (até R$ 150 mil): 2,5%; IV, "a" (acima): 3%
  | barco | aeronave                   -- 88, IV, "b": 3%
  deriving DecidableEq, Repr

def aliquotaIpva : Veiculo → Rat → Rat
  | .onibus, _ | .caminhao, _ => 1 / 100
  | .moto _, v => if v ≤ 10000 then 1 / 100 else 2 / 100
  | .carro, v => if v ≤ 150000 then 25 / 1000 else 3 / 100
  | .barco, _ | .aeronave, _ => 3 / 100

def rodoviario : Veiculo → Bool
  | .barco | .aeronave => false
  | _ => true

def dePassageiros : Veiculo → Bool
  | .moto _ | .carro => true
  | _ => false

/-- Art. 92: isento o veículo de até 110 cilindradas (V), o terrestre com mais de 15 anos (X) e o
elétrico **comprado em concessionária do Maranhão** (XI). Art. 88, I, "c" e § 3º: locadora paga 1%,
só no automóvel comprado no estado. -/
def ipva (compradoNoMA locadora eletrico : Bool) (t : Veiculo) (v : Rat) (idade : Nat) : Rat :=
  if rodoviario t ∧ idade > 15 then 0
  else match t with
    | .moto cc => if cc ≤ 110 then 0 else aliquotaIpva t v * v
    | .carro =>
        if eletrico ∧ compradoNoMA then 0
        else if locadora ∧ compradoNoMA then 1 / 100 * v
        else aliquotaIpva t v * v
    | _ => aliquotaIpva t v * v

/-- **Provado: o Maranhão já cumpre a EC 137**, com folga: todo veículo de rua com 16 anos ou mais
não paga, e isso inclui a moto. -/
theorem cumpre_ec137 (c l e : Bool) (t : Veiculo) (v : Rat) (idade : Nat)
    (h : rodoviario t = true) (hi : idade ≥ 20) : ipva c l e t v idade = 0 := by
  simp [ipva, h]; grind

/-- **Degrau do carro:** R$ 150.000 paga R$ 3.750; com um centavo a mais, R$ 4.500. O mesmo
centavo ainda põe os 2 pontos do FUMACOP no ICMS da compra (R$ 3.000). -/
theorem degrau_carro_ipva :
    ipva true false false .carro 150000 1 = 3750 ∧
    ipva true false false .carro (15000001 / 100) 1 - ipva true false false .carro 150000 1 > 750 := by
  native_decide

/-- **Degrau da moto:** a de R$ 10.000 paga R$ 100; com um centavo a mais, R$ 200. E a de 110 cc não
paga nada; com 111 cc, uma moto de R$ 9.000 paga R$ 90. -/
theorem degraus_moto :
    ipva true false false (.moto 160) 10000 1 = 100 ∧
    ipva true false false (.moto 160) (1000001 / 100) 1 > 200 ∧
    ipva true false false (.moto 110) 9000 1 = 0 ∧ ipva true false false (.moto 111) 9000 1 = 90 := by
  native_decide

/-- **Achado (nossa leitura): o lugar da compra muda o imposto.** O mesmo elétrico de R$ 200 mil não
paga nada se comprado em São Luís e paga R$ 6.000 por ano se comprado em outro estado; o carro de
locadora paga R$ 1.000 ou R$ 2.500. A Constituição (art. 152) proíbe "diferença tributária entre
bens ... em razão de sua procedência". -/
theorem lugar_da_compra :
    ipva true false true .carro 200000 1 = 0 ∧ ipva false false true .carro 200000 1 = 6000 ∧
    ipva true true false .carro 100000 1 = 1000 ∧ ipva false true false .carro 100000 1 = 2500 := by
  native_decide

/-- **Degrau dos 15 anos:** um carro de R$ 20 mil paga R$ 500 com 15 anos e nada com 16 (como no
Ceará). -/
theorem degrau_quinze_anos :
    ipva true false false .carro 20000 15 = 500 ∧ ipva true false false .carro 20000 16 = 0 := by
  native_decide

/-- Carro novo de R$ 100 mil: R$ 2.500 em São Luís, R$ 2.400 no Recife (2028), R$ 3.000 em
Fortaleza (150 cv). -/
theorem tres_capitais :
    ipva true false false .carro 100000 1 = 2500 ∧ PE.ipvaLei 2028 .carro 100000 1 = 2400 ∧
    CE.ipva false false (.carro 150) 100000 1 = 3000 := by native_decide

/-! ## 3. ITCD (Lei 7.799, arts. 107-A e 110, na redação da Lei 10.283/2015) -/

/-- Salário mínimo de 2026 (módulo `Inss`): R$ 1.621. -/
def sm : Rat := Inss.minimo

/-- Art. 110, II (herança): 3% até R$ 300 mil; 4% até 600 mil; 5% até 900 mil; 6% até 1,2 milhão;
7% acima. A alíquota é escolhida pela "soma dos valores venais" e vale **sobre o valor todo**. -/
def aliquotaHeranca (v : Rat) : Rat :=
  if v ≤ 300000 then 3/100 else if v ≤ 600000 then 4/100 else if v ≤ 900000 then 5/100
  else if v ≤ 1200000 then 6/100 else 7/100

/-- Art. 107-A, IV: isenta a herança cujo monte não passa de 32 salários mínimos (R$ 51.872). -/
def heranca (v : Rat) : Rat := if v ≤ 32 * sm then 0 else aliquotaHeranca v * v

/-- Art. 110, I (doação): 1% até R$ 100 mil; 1,5% até 300 mil; 2% acima. Art. 107-A, III: isenta
até 21 salários mínimos por donatário. -/
def aliquotaDoacao (v : Rat) : Rat :=
  if v ≤ 100000 then 1/100 else if v ≤ 300000 then 15/1000 else 2/100

def doacao (v : Rat) : Rat := if v ≤ 21 * sm then 0 else aliquotaDoacao v * v

/-- A mesma tabela aplicada faixa por faixa, como pede a LC 227/2026 (art. 156: "naquilo que a
exceder"). -/
def herancaFaixas (v : Rat) : Rat :=
  Patrimonio.porFaixas 0 [(300000, 3/100), (600000, 4/100), (900000, 5/100), (1200000, 6/100)]
    (7/100) v

/-- **Provado:** a herança nunca paga mais de 7% (abaixo do teto de 8% do Senado). -/
theorem heranca_ate_7 (v : Rat) (h : 0 ≤ v) : heranca v ≤ 7 / 100 * v := by
  simp only [heranca, aliquotaHeranca]; repeat' split
  all_goals grind

theorem faixas_ate_8 (v : Rat) : herancaFaixas v ≤ 8 / 100 * max 0 v := by
  have := Patrimonio.respeita_teto (8/100)
    [(300000, 3/100), (600000, 4/100), (900000, 5/100), (1200000, 6/100)] 0 (7/100) v
    (by simp only [Patrimonio.Valida]; native_decide) (by grind) (by grind)
  simp only [herancaFaixas]; rwa [show v - 0 = v by grind] at this

/-- **Degrau de R$ 300 mil:** a herança de R$ 300.000 paga R$ 9.000; com um centavo a mais,
R$ 12.000. Um centavo custa R$ 3.000. Faixa por faixa, o centavo custaria menos de um centavo. -/
theorem degrau_300_mil :
    heranca 300000 = 9000 ∧ heranca (30000001 / 100) - heranca 300000 > 3000 ∧
    herancaFaixas (30000001 / 100) - herancaFaixas 300000 < 1 / 100 := by native_decide

/-- **Degrau da isenção:** o monte de R$ 51.872 (32 mínimos) não paga; com um centavo a mais, paga
3% de tudo, R$ 1.556,16. -/
theorem degrau_isencao :
    heranca 51872 = 0 ∧ heranca (5187201 / 100) > 155616 / 100 := by native_decide

/-- **Achado (nossa leitura): degrau sobre o total.** A LC 227/2026 (art. 156, § 2º) manda a
alíquota de cada faixa valer só "naquilo que a exceder". O Maranhão aplica a alíquota da faixa ao
valor inteiro. Numa herança de R$ 1 milhão, R$ 60.000 pela lei do Maranhão e R$ 42.000 faixa por
faixa. -/
theorem total_contra_faixas : heranca 1000000 = 60000 ∧ herancaFaixas 1000000 = 42000 := by
  native_decide

/-- **Achado: doar em vida custa um terço.** R$ 1 milhão paga R$ 60.000 como herança e R$ 20.000
como doação. -/
theorem doar_em_vida : doacao 1000000 = 20000 ∧ heranca 1000000 = 3 * doacao 1000000 := by
  native_decide

/-- **Doações seguidas.** O art. 110, parágrafo único, I, soma as doações "no mesmo exercício
fiscal" entre o mesmo doador e donatário: o prazo da LC 227 (art. 155) é de um ano. Doar R$ 600 mil
de uma vez custa R$ 12.000; em seis anos de R$ 100 mil, R$ 6.000. -/
theorem doar_aos_poucos : doacao 600000 = 12000 ∧ 6 * doacao 100000 = 6000 := by native_decide

/-- Herança de R$ 1 milhão, um herdeiro: R$ 60.000 em São Luís, R$ 45.400 no Recife, R$ 71.181,79
em Fortaleza. -/
theorem um_milhao_nos_vizinhos :
    heranca 1000000 = 60000 ∧ PE.itcmd 1000000 = 45400 ∧
    CE.ufirce * CE.heranca (1000000 / CE.ufirce) = 71181792 / 1000 := by native_decide

/-! ## 4. Previdência dos servidores (LC 73/2004 com a LC 219/2019) -/

/-- Art. 55, I (LC 219): o servidor paga "no montante previsto no caput do art. 11 da EC 103",
com as faixas do § 1º: a mesma tabela da União (módulo `Rpps`). -/
def servidor (s : Rat) : Rat := Rpps.faixas s

/-- Art. 58, I (LC 219): o Estado paga o dobro do servidor, com no mínimo 15% e no máximo 44% do
salário. -/
def estado (s : Rat) : Rat := max (15 / 100 * s) (min (44 / 100 * s) (2 * servidor s))

/-- **Provado:** o servidor do Maranhão paga exatamente o que paga o da União, para qualquer
salário: cumpre a EC 103 (art. 9º, § 4º) sem dúvida de leitura. -/
theorem igual_a_uniao (s : Rat) : servidor s = Rpps.ativoAntigo s := rfl

/-- **Diferente dos vizinhos:** com R$ 3 mil, o servidor paga R$ 248,60 em São Luís e R$ 420 no
Recife e em Fortaleza (reta de 14%); com R$ 30 mil, R$ 4.443,14 em São Luís e R$ 4.200 nos
vizinhos. -/
theorem contra_a_reta :
    servidor 3000 < 249 ∧ PE.servidorAntigo 3000 = 420 ∧ CE.servidor 2026 3000 = 420 ∧
    servidor 30000 > 4443 ∧ CE.servidor 2026 30000 = 4200 := by native_decide

/-- No salário mínimo, o piso de 15% do Estado é exatamente o dobro dos 7,5% do servidor; acima
disso, vale o dobro. A parte do Estado fica sempre entre uma e duas vezes a do servidor (Lei
9.717, art. 2º). -/
theorem parte_do_estado :
    estado sm = 15 / 100 * sm ∧ estado 3000 = 2 * servidor 3000 ∧
    Rpps.parteDoEnteValida (servidor sm) (estado sm) ∧
    Rpps.parteDoEnteValida (servidor 10000) (estado 10000) ∧
    Rpps.parteDoEnteValida (servidor Rpps.tetoConstitucional) (estado Rpps.tetoConstitucional) := by
  simp only [Rpps.parteDoEnteValida]; native_decide

/-- O aposentado: a LC 219 aplica também os §§ 2º a 4º do art. 11 da EC 103 (só paga sobre o que
passa do teto do INSS), como a União. Um aposentado de R$ 5 mil não paga em São Luís; em Fortaleza
paga R$ 246,12. -/
def aposentado (b : Rat) : Rat := Rpps.aposentado b

theorem aposentado_de_cinco_mil : aposentado 5000 = 0 ∧ CE.aposentado 5000 = 24612 / 100 := by
  native_decide

/-! ## 5. Pessoal, dívida, saúde e educação: os números de 2025 (Siconfi) -/

def dtp2025 : Rat := 974194901451 / 100
def rclPessoal2025 : Rat := 3232588341868 / 100
def dc2025 : Rat := 786547824176 / 100
def dcl2025 : Rat := 173467064067 / 100
def dcl2025q2 : Rat := -374185397441 / 100
def rclDivida2025 : Rat := 3244431768868 / 100
def educacao2025 : Rat := 740992326742 / 100

/-- **Provado:** pessoal do Executivo em 30,1% da receita, o menor dos três vizinhos (PE 41,3%,
CE 40,9%), longe do alerta de 44,1%. -/
theorem pessoal_2025 :
    dtp2025 < 31 / 100 * rclPessoal2025 ∧ dtp2025 > 30 / 100 * rclPessoal2025 ∧
    dtp2025 / rclPessoal2025 < PE.dtp2025 / PE.rclPessoal2025 ∧
    dtp2025 / rclPessoal2025 < CE.dtp2025 / CE.rclPessoal2025 := by native_decide

/-- **Provado:** a dívida líquida é 5,3% da receita (o limite é 200%); em agosto era negativa (o
caixa passava da dívida). A dívida bruta é 24% da receita. -/
theorem divida_2025 :
    dcl2025 < 6 / 100 * rclDivida2025 ∧ dcl2025q2 < 0 ∧ dc2025 < 25 / 100 * rclDivida2025 := by
  native_decide

/-- Educação: 25,86% declarados (mínimo 25%), folga entre R$ 244 e R$ 249 milhões. Saúde: 14,75%
(mínimo 12%). -/
theorem folga_educacao :
    PE.folga educacao2025 (25855 / 1000) > 244000000 ∧
    PE.folga educacao2025 (25865 / 1000) < 249000000 := by native_decide

/-- **Achado: o sinal sumiu.** No RREO Anexo 14 de 2025, a meta de resultado nominal era
+R$ 226.119.775,29 e o resultado, −R$ 841.314.795,31. O relatório diz "372,07" na coluna "% em
Relação à Meta"; a conta dá −372,07%. (O primário bate: R$ 910,8 milhões contra R$ 711,8 milhões de
meta, 127,96%.) -/
theorem percentual_sem_sinal :
    let alvo : Rat := 22611977529 / 100
    let r : Rat := -84131479531 / 100
    r / alvo * 100 < -372 ∧ r / alvo * 100 > -37208 / 100 := by native_decide

end Estados.MA
