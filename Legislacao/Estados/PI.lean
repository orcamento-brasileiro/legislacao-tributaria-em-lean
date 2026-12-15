import Legislacao.Estados.MA

/-!
# Piauí: ICMS e FECOP, IPVA, ITCMD, previdência, pessoal e dívida

Textos lidos em 15/12/2026 (detalhes e links em `estados/PI.md`), todos no SAPL da Assembleia
(`sapl.al.pi.leg.br`). O portal de legislação da Sefaz-PI só abre por um aplicativo que pede senha
à própria API; não o usamos.

- **ICMS:** Lei 4.257/1989, art. 23, reescrito pela LC 269/2022 (21% desde março de 2023; FECOP no
  § 11), com a LC 289/2023 (cesta básica, itens 20 a 22) e a Lei 8.558/2024 (22,5% e cesta básica a
  12%, desde 1º/4/2025).
- **IPVA:** Lei 4.548/1992 (PDF digitalizado; lido com OCR), arts. 5º e 14, com as Leis 6.749/2015
  (2,5% e 3%), LC 269/2022 (moto até 160 cc isenta) e 8.558/2024 (aeronave 1%). Lei 8.946/2026
  (isenções que valem a partir de 2027).
- **ITCMD:** Lei 4.261/1989, arts. 8º e 15, com as Leis 6.744/2015 (faixas), LC 289/2023, 8.558/2024
  e LC 327/2025 (doação em 2% e 4%; alíquota "por quinhão").
- **Previdência:** Emenda 54/2019 à Constituição do Piauí (ADCT estadual, art. 47: 14%; aposentado
  acima do salário mínimo enquanto houver déficit), PDF digitalizado lido com OCR; LC 328/2025 (o
  Estado paga 28%).
- **Dados:** Siconfi, RGF do 3º quadrimestre e RREO Anexo 14 de 2025.
-/

namespace Estados.PI

/-! ## 1. ICMS (Lei 4.257, art. 23) e o FECOP (§ 11) -/

/-- Art. 23, I, "c": 22,5% desde 1º/4/2025 (Lei 8.558). 21% desde março de 2023 (LC 269); 18%
antes. -/
def geral : Rat := 225 / 1000

inductive Produto where
  | geral | energia | telecom | gasolina
  | cigarro | arma                 -- I, "a": 33%; cigarro com FECOP (§ 11, I)
  | bebidaAlcoolica                -- I, "b", 1: 27% + FECOP (§ 11, III)
  | cervejaDeCaju                  -- excluída do item 1: cai na geral, sem FECOP
  | joia | cosmetico               -- I, "b", 4 e 5: 27% (joia, bijuteria; perfume, xampu, desodorante)
  | aeronave | barco               -- I, "b", 2 e 3: 27% (avião; embarcação de recreio)
  | refrigerante                   -- geral + FECOP (§ 11, V)
  | aguardentePiaui | aguardenteDeFora  -- geral; a de fora com FECOP (§ 11, IV)
  | glpTexto                       -- I, "d": 12%
  | cestaBasica                    -- I, "e": 12% (era 7% até março de 2025)
  deriving DecidableEq, Repr

def aliquota : Produto → Rat
  | .geral | .energia | .telecom | .gasolina | .cervejaDeCaju | .refrigerante
  | .aguardentePiaui | .aguardenteDeFora => geral
  | .cigarro | .arma => 33 / 100
  | .bebidaAlcoolica | .joia | .cosmetico | .aeronave | .barco => 27 / 100
  | .glpTexto | .cestaBasica => 12 / 100

/-- § 11: 2 pontos do FECOP. O da gasolina (§ 11, II) "não se aplica enquanto perdurar a eficácia
da LC 194" (§ 12). -/
def fecop : Produto → Rat
  | .cigarro | .bebidaAlcoolica | .refrigerante | .aguardenteDeFora => 2 / 100
  | _ => 0

def total (p : Produto) : Rat := aliquota p + fecop p

/-- **Provado:** a maior carga é 35%, no cigarro (33% + 2). É a mais alta dos quatro vizinhos:
32,5% no Maranhão, 29% em Pernambuco, 28% no Ceará. -/
theorem maior_carga : ∀ p, total p ≤ 35 / 100 := by intro p; cases p <;> native_decide

theorem cigarro_mais_caro :
    total .cigarro = 35 / 100 ∧ total .cigarro > MA.total .cigarro ∧
    total .cigarro > PE.aliquota .cigarro ∧ total .cigarro > CE.aliquota .cigarro := by native_decide

/-- **Provado (LC 194):** energia, telecomunicação e gasolina pagam a geral, sem FECOP. -/
theorem essenciais_na_geral :
    total .energia = geral ∧ total .telecom = geral ∧ total .gasolina = geral := by native_decide

/-- O texto da LC 269 ainda guarda a energia, "sobre as faixas de consumo acima de 200 kWh", e a
comunicação a 27% "até 31 de dezembro de 2023 (ADI 7127)". Em 2023, a cada R$ 200 de luz consumida
acima dos 200 kWh, R$ 12 a mais que a geral (21%). Desde 2024 o item está vencido, mas continua
escrito. -/
def energiaNoAno (ano : Nat) : Rat := if ano ≤ 2023 then 27 / 100 else geral

theorem energia_ate_2023 : (energiaNoAno 2023 - 21 / 100) * 200 = 12 ∧ energiaNoAno 2026 = geral := by
  native_decide

/-- **Achado (nossa leitura): a cachaça de fora paga mais.** O § 11, IV, põe o FECOP só na
"aguardente de cana fabricada em outra Unidade da Federação". A mesma garrafa de R$ 50 paga
R$ 11,25 se feita no Piauí e R$ 12,25 se feita no Ceará. A Constituição (art. 152) proíbe
diferença de imposto "em razão de sua procedência". -/
theorem aguardente_de_fora :
    total .aguardentePiaui * 50 = 1125 / 100 ∧ total .aguardenteDeFora * 50 = 1225 / 100 := by
  native_decide

/-- **Achado: a cesta básica subiu de 7% para 12%** (Lei 8.558, art. 1º, II, que reescreve a alínea
"e": arroz, feijão, leite, ovos, farinha de mandioca...). Numa compra de R$ 500, R$ 25 a mais pela
alíquota da lei. A mesma lei manda um decreto listar a "cesta básica estadual", com tratamento
diferenciado; não lemos o decreto. -/
theorem cesta_basica : (aliquota .cestaBasica - 7 / 100) * 500 = 25 := by native_decide

/-- Perfume, maquiagem, xampu e desodorante (posições 3303, 3304, 3305 e 3307; a 3306, pasta de
dente, fica de fora) pagam 27%, como joia: num xampu de R$ 20, R$ 0,90 a mais que um produto comum. -/
theorem xampu_como_joia :
    aliquota .cosmetico = aliquota .joia ∧ (aliquota .cosmetico - geral) * 20 = 9 / 10 := by
  native_decide

/-- A cerveja com 0,35% de suco de caju (em vidro ou lata) sai do item 1 da alínea "b"; **nossa
leitura:** cai na geral e, como o FECOP do § 11, III, só vale para a bebida "prevista no item 1",
escapa dele também. Numa compra de R$ 100, R$ 6,50 a menos que outra cerveja (29%). -/
theorem cerveja_de_caju : (total .bebidaAlcoolica - total .cervejaDeCaju) * 100 = 65 / 10 := by
  native_decide

/-- Geral de 22,5%: meio ponto abaixo do Maranhão, 2 acima de Pernambuco. -/
theorem geral_nos_vizinhos : geral < MA.geral ∧ geral > PE.geral ∧ geral > CE.geral := by
  native_decide

/-! ## 2. IPVA (Lei 4.548, arts. 5º e 14) -/

inductive Veiculo where
  | onibus | caminhao                -- art. 14, I: 1%
  | aeronave                        -- II: 1% (Lei 8.558)
  | moto (cilindrada : Nat)         -- III: 2%
  | carro                           -- IV e VI: 2,5% até R$ 150 mil; 3% acima
  | barcoRecreio                    -- IV, "a", e VI, "a": como o carro
  deriving DecidableEq, Repr

def aliquotaIpva : Veiculo → Rat → Rat
  | .onibus, _ | .caminhao, _ | .aeronave, _ => 1 / 100
  | .moto _, _ => 2 / 100
  | .carro, v | .barcoRecreio, v => if v ≤ 150000 then 25 / 1000 else 3 / 100

def terrestre : Veiculo → Bool
  | .aeronave | .barcoRecreio => false
  | _ => true

/-- Art. 5º, XII: terrestre com mais de 15 anos não paga. XIII (LC 269): moto de até 160 cc não
paga. -/
def ipva (t : Veiculo) (v : Rat) (idade : Nat) : Rat :=
  if terrestre t ∧ idade > 15 then 0
  else match t with
    | .moto cc => if cc ≤ 160 then 0 else aliquotaIpva t v * v
    | _ => aliquotaIpva t v * v

/-- **Provado:** o Piauí cumpre a EC 137 com folga (16 anos), moto incluída. -/
theorem cumpre_ec137 (t : Veiculo) (v : Rat) (idade : Nat) (h : terrestre t = true)
    (hi : idade ≥ 20) : ipva t v idade = 0 := by
  simp [ipva, h]; grind

/-- **Degrau:** carro de R$ 150 mil paga R$ 3.750; com um centavo a mais, R$ 4.500 (igual ao
Maranhão). -/
theorem degrau_150_mil :
    ipva .carro 150000 1 = 3750 ∧ ipva .carro (15000001 / 100) 1 - ipva .carro 150000 1 > 750 ∧
    ipva .carro 150000 1 = MA.ipva true false false .carro 150000 1 := by native_decide

/-- **Degrau de cilindrada:** a moto de 160 cc não paga; a de 161 cc e R$ 15 mil paga R$ 300.
No Maranhão, a mesma moto de 150 cc paga R$ 300 (lá a isenção vai só até 110 cc); no Ceará, R$ 450;
em Pernambuco, R$ 300. -/
theorem degrau_160_cc :
    ipva (.moto 160) 15000 1 = 0 ∧ ipva (.moto 161) 15000 1 = 300 ∧
    MA.ipva true false false (.moto 150) 15000 1 = 300 ∧ CE.ipva false false (.moto 150) 15000 1 = 450 ∧
    PE.ipvaLei 2028 (.moto 150) 15000 1 = 300 := by native_decide

/-- **Achado:** o barco de recreio e o jet ski pagam como carro (2,5% ou 3%); o avião particular,
1%, desde a Lei 8.558. Um avião de R$ 1 milhão paga R$ 10.000 por ano; uma lancha do mesmo preço,
R$ 30.000. Na compra, os dois pagam o mesmo ICMS de 27% (art. 23, I, "b", 2 e 3). -/
theorem aviao_paga_menos_que_lancha :
    ipva .aeronave 1000000 1 = 10000 ∧ ipva .barcoRecreio 1000000 1 = 30000 ∧
    aliquota .aeronave = 27 / 100 ∧ aliquota .barco = 27 / 100 := by native_decide

/-! ## 3. ITCMD (Lei 4.261, arts. 8º e 15), em UFR-PI

A UFR-PI é corrigida todo ano; não achamos o valor de 2026 num texto oficial, e as contas ficam em
UFR. -/

/-- Art. 15, I (Lei 8.558, desde 1º/4/2025): 2% até 10 mil UFR; 4% até 150 mil; 6% acima. § 1º:
"decomposição em faixas", cada uma com a sua alíquota. § 2º (LC 327): pelo valor "por quinhão". -/
def faixasHeranca : List (Rat × Rat) := [(10000, 2/100), (150000, 4/100)]

def porQuinhao (q : Rat) : Rat := Patrimonio.porFaixas 0 faixasHeranca (6 / 100) q

/-- A tabela de 2015 a março de 2025 (Lei 6.744): 2% até 20 mil, 4% até 500 mil, 6% acima. -/
def porQuinhao2015 (q : Rat) : Rat :=
  Patrimonio.porFaixas 0 [(20000, 2/100), (500000, 4/100)] (6 / 100) q

/-- Art. 8º, I, "c" (Lei 8.558 e LC 327): isenta se "a soma dos valores venais da totalidade da
herança" não passa de 15 mil UFR. A herança é dividida em quinhões iguais. -/
def heranca (herdeiros : Nat) (total : Rat) : Rat :=
  if total ≤ 15000 then 0 else herdeiros * porQuinhao (total / herdeiros)

/-- A regra da LC 289/2023 (até 31/3/2025): isento o quinhão de até 5 mil UFR. -/
def heranca2023 (herdeiros : Nat) (total : Rat) : Rat :=
  if total / herdeiros ≤ 5000 then 0 else herdeiros * porQuinhao2015 (total / herdeiros)

theorem faixas_validas : Patrimonio.Valida (6 / 100) 0 faixasHeranca := by
  simp only [Patrimonio.Valida, faixasHeranca]; native_decide

/-- **Provado:** o imposto nunca passa de 6% do quinhão (o teto do Senado é 8%). -/
theorem ate_6 (q : Rat) : porQuinhao q ≤ 6 / 100 * max 0 q := by
  have := Patrimonio.respeita_teto (6/100) faixasHeranca 0 (6/100) q faixas_validas (by grind) (by grind)
  simp only [porQuinhao]; rwa [show q - 0 = q by grind] at this

/-- **Degrau da isenção:** a herança de 15 mil UFR, um herdeiro, não paga; com um centésimo de UFR a
mais, paga 400 UFR. A isenção olha o total; o imposto, o quinhão. -/
theorem degrau_isencao :
    heranca 1 15000 = 0 ∧ heranca 1 (1500001 / 100) > 400 := by native_decide

/-- **Achado: a isenção trocou de régua.** Quatro filhos herdam 16 mil UFR (4 mil cada). Pela LC
289 (2023), cada quinhão de até 5 mil UFR era isento: zero. Desde abril de 2025 a isenção olha a
herança inteira (até 15 mil): pagam 320 UFR. -/
theorem isencao_trocou_de_regua : heranca2023 4 16000 = 0 ∧ heranca 4 16000 = 320 := by
  native_decide

/-- **Provado (EC 132): progressivo pelo quinhão.** 400 mil UFR com um herdeiro pagam 20.800 UFR;
com quatro (100 mil cada), 15.200. -/
theorem progressivo_por_quinhao : heranca 1 400000 = 20800 ∧ heranca 4 400000 = 15200 := by
  native_decide

/-- **A tabela subiu em 2025:** um quinhão de 200 mil UFR pagava 7.600 UFR e paga 8.800. -/
theorem tabela_subiu : porQuinhao2015 200000 = 7600 ∧ porQuinhao 200000 = 8800 := by native_decide

/-- Art. 15, II (LC 327/2025): doação 2% até 10 mil UFR, 4% acima (antes, 4% sobre tudo). Art. 8º,
II, "a": isenta até 3 mil UFR "no mesmo exercício fiscal". **Nossa leitura:** a decomposição em
faixas do § 1º vale também para a doação. -/
def doacao (d : Rat) : Rat := if d ≤ 3000 then 0 else Patrimonio.porFaixas 0 [(10000, 2/100)] (4/100) d

/-- **Doar aos poucos:** 30 mil UFR de uma vez pagam 1.000 UFR; em dez anos de 3 mil, nada. O prazo
de soma da LC 227 (art. 155) é, no Piauí, o "exercício fiscal". -/
theorem doar_aos_poucos : doacao 30000 = 1000 ∧ 10 * doacao 3000 = 0 := by native_decide

/-! ## 4. Previdência dos servidores (ADCT estadual, art. 47; LC 40/2004 com a LC 328/2025) -/

/-- Art. 47 do ADCT estadual (Emenda 54/2019): 14% sobre a remuneração. -/
def servidor (s : Rat) : Rat := 14 / 100 * s

/-- § 1º: o aposentado paga 14%, "enquanto houver déficit atuarial", sobre o que passa do salário
mínimo (CF, art. 149, § 1º-A). -/
def aposentado (b : Rat) : Rat := 14 / 100 * max 0 (b - Inss.minimo)

/-- LC 40, art. 4º (LC 328/2025): o Estado paga 28%. -/
def estado (s : Rat) : Rat := 28 / 100 * s

theorem parte_do_estado (s : Rat) (h : 0 ≤ s) : Rpps.parteDoEnteValida (servidor s) (estado s) := by
  simp only [Rpps.parteDoEnteValida, servidor, estado]; grind

/-- O Piauí tem déficit (passivo atuarial de R$ 23,4 bilhões no RGF de 2025), então o piso da EC 103
é 14%: cumpre. -/
theorem no_piso : (14 / 100 : Rat) ≥ Rpps.pisoDoEnte true := by native_decide

/-- **O aposentado mais cobrado da vizinhança.** Com R$ 5 mil de aposentadoria: R$ 473,06 no Piauí,
R$ 246,12 no Ceará (acima de 2 mínimos), nada no Maranhão e na União (acima do teto do INSS). -/
theorem aposentado_de_cinco_mil :
    aposentado 5000 = 47306 / 100 ∧ CE.aposentado 5000 = 24612 / 100 ∧
    MA.aposentado 5000 = 0 ∧ Rpps.aposentado 5000 = 0 := by native_decide

/-- **Reta × tabela:** como no Ceará e em Pernambuco, quem ganha R$ 3 mil paga R$ 420 (União e
Maranhão: R$ 248,60); acima de uns R$ 21,2 mil, paga menos que na tabela da União. -/
theorem reta_contra_tabela :
    servidor 3000 = 420 ∧ MA.servidor 3000 < 249 ∧
    servidor 22000 < Rpps.faixas 22000 ∧ servidor 21000 > Rpps.faixas 21000 := by native_decide

/-! ## 5. Pessoal, dívida, saúde e educação: os números de 2025 (Siconfi) -/

def dtp2025 : Rat := 705241764200 / 100
def rclPessoal2025 : Rat := 1865906345664 / 100
def dcl2025 : Rat := 1335054620689 / 100
def rclDivida2025 : Rat := 1871232197164 / 100
def educacao2025 : Rat := 414269896556 / 100
def primario2025 : Rat := -125096090775 / 100
def metaPrimario2025 : Rat := -1176416478

/-- **Provado:** pessoal do Executivo em 37,8% da receita (limite 49%, alerta 44,1%). -/
theorem pessoal_2025 :
    dtp2025 < 38 / 100 * rclPessoal2025 ∧ dtp2025 > 37 / 100 * rclPessoal2025 ∧
    dtp2025 / rclPessoal2025 > MA.dtp2025 / MA.rclPessoal2025 := by native_decide

/-- **Provado:** a dívida líquida é 71,3% da receita: abaixo dos 200%, mas 13 vezes a do Maranhão
(5,3%) e mais que o dobro da de Pernambuco (31,8%). -/
theorem divida_2025 :
    dcl2025 < 72 / 100 * rclDivida2025 ∧ dcl2025 > 71 / 100 * rclDivida2025 ∧
    dcl2025 / rclDivida2025 > 13 * (MA.dcl2025 / MA.rclDivida2025) ∧
    dcl2025 / rclDivida2025 > 2 * (PE.dcl2025 / PE.rclDivida2025) := by native_decide

/-- Educação: 25,24% declarados (mínimo 25%), folga de uns R$ 39 a 41 milhões num gasto de R$ 4,1
bilhões. Saúde: 14,59%. -/
theorem folga_educacao :
    PE.folga educacao2025 (25235 / 1000) > 38000000 ∧
    PE.folga educacao2025 (25245 / 1000) < 41000000 := by native_decide

/-- **Achado: a meta não foi cumprida, e o relatório diz 106,34%.** A meta de resultado primário era
um déficit de R$ 1,176 bilhão; o déficit foi de R$ 1,251 bilhão, R$ 74,5 milhões pior. O "% em
Relação à Meta" divide dois números negativos e dá 106,34, que parece cumprimento. -/
theorem meta_primaria :
    primario2025 < metaPrimario2025 ∧
    metaPrimario2025 - primario2025 > 74500000 ∧
    primario2025 / metaPrimario2025 * 100 > 10633 / 100 ∧
    primario2025 / metaPrimario2025 * 100 < 10635 / 100 := by native_decide

end Estados.PI
