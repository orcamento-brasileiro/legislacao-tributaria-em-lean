import Legislacao.Estados.CE
import Legislacao.Pessoal

/-!
# Acre: ICMS, IPVA, ITCMD, previdência dos servidores, pessoal e dívida

Textos lidos em 15/12/2026 no Portal da Legislação do Acre (Casa Civil, `legis.ac.gov.br`), na
versão compilada; o texto revogado (marcado com `<s>`) foi tirado. Detalhes e links em
`estados/AC.md`.

- **ICMS:** LC 55/1997, art. 18 (alíquotas, redação da LC 422/2022, desde 1º/4/2023; item 6 do
  inciso III, combustíveis a 25%, revogado pela LC 510/2026, publicada em 26/1/2026; inciso XI,
  remessa internacional, da LC 481/2024, desde 1º/5/2025).
- **IPVA:** LC 483/2024 (a lei nova, que revogou a LC 114/2002), arts. 13, 15, 17, 21 e 25, com
  as LC 497/2025 e 524/2026. Lei 4.819/2026 (isenção de agosto de 2026).
- **ITCMD:** LC 373/2020, arts. 4º, 7º, § 2º, 21, 29 e 30 (sem alterações até 15/12/2026).
- **Previdência:** LC 154/2005, art. 17 (redação das LC 494/2025 e 516/2026) e art. 107.
- **Dados:** Siconfi (Tesouro), RGF do 3º quadrimestre e RREO do 6º bimestre de 2024 e 2025.

Valores em reais. Não há fundo de pobreza na LC 55: o Acre não cobra o adicional do ADCT, art. 82.
-/

namespace Estados.AC

/-! ## 1. ICMS (LC 55/1997, art. 18) -/

/-- Art. 18, I: 19% desde 1º/4/2023 (LC 422/2022; antes, 17%). -/
def geral : Rat := 19 / 100

inductive Produto where
  | geral
  | telecom             -- o item 7 do inciso III (comunicação, 25%) caiu em 2023
  | combustivel         -- o item 6 do inciso III (25%) caiu em 26/1/2026
  | cestaBasica         -- X: 17%
  | callCenter          -- II, "b": 12% (comunicação para telemarketing)
  | armaJoiaPerfume     -- III, itens 1 e 3: 25%
  | refrigerante        -- III, item 5: 25% (e cerveja sem álcool, água mineral)
  | cerveja             -- VII: 27%
  | fumo                -- VIII: 30%
  | bebidaAlcoolica     -- IX: 33% (exceto cerveja e chope)
  | remessaInternacional -- XI: 20% (compra do exterior por remessa postal ou expressa)
  deriving DecidableEq, Repr

def aliquota : Produto → Rat
  | .geral | .telecom | .combustivel => geral
  | .cestaBasica => 17 / 100
  | .callCenter => 12 / 100
  | .armaJoiaPerfume | .refrigerante => 25 / 100
  | .cerveja => 27 / 100
  | .fumo => 30 / 100
  | .bebidaAlcoolica => 33 / 100
  | .remessaInternacional => 20 / 100

def essencial : Produto → Bool
  | .telecom | .combustivel => true
  | _ => false

/-- **Provado:** nenhuma alíquota passa de 33%, e só a bebida alcoólica (fora cerveja) chega lá. É
a maior que encontramos entre os estados já formalizados (Pernambuco para em 29%). -/
theorem maior_aliquota : ∀ p : Produto, aliquota p ≤ 33 / 100 := by
  intro p; cases p <;> native_decide

theorem acima_de_pe : aliquota .bebidaAlcoolica > PE.aliquota .cigarro := by native_decide

/-- **Provado (LC 194):** pelo texto de hoje, telecomunicação e combustível não passam da geral. -/
theorem essencial_nao_passa_da_geral :
    ∀ p : Produto, essencial p = true → aliquota p ≤ geral := by
  intro p h; cases p <;> simp [essencial] at h <;> native_decide

/-- **Achado:** o item 6 do art. 18, III (combustíveis, 25%) ficou no texto até a LC 510/2026,
publicada em 26/1/2026: três anos e sete meses depois da LC 194/2022, que proíbe cobrar de
combustível mais que a alíquota geral. Num tanque de R$ 300, a diferença de texto é R$ 18. -/
def combustivelAte2026 : Rat := 25 / 100

theorem combustivel_texto_velho :
    combustivelAte2026 > geral ∧ (combustivelAte2026 - geral) * 300 = 18 := by native_decide

/-- **Achado:** a compra do exterior por remessa paga 20% (inciso XI, desde 1º/5/2025), mais que
a loja de Rio Branco (19%). Em Pernambuco é o contrário (17% contra 20,5%). Numa compra de
R$ 200, o Acre cobra R$ 2 a mais que a loja; Pernambuco, R$ 7 a menos. -/
theorem remessa_paga_mais_que_a_loja :
    aliquota .remessaInternacional > geral ∧
    (aliquota .remessaInternacional - geral) * 200 = 2 ∧
    PE.aliquota .compraInternacional < PE.geral := by native_decide

/-- **Achado (nossa leitura): texto morto.** O inciso IV do art. 18 ainda põe 13% "nas operações de
exportações". Desde a EC 42/2003 a Constituição (art. 155, § 2º, X, "a") diz que o ICMS não
incide sobre exportação, e a LC 87/1996 (art. 3º, II) também. -/
def exportacaoNoTexto : Rat := 13 / 100

def exportacaoNaCF : Rat := 0

theorem exportacao_texto_morto : exportacaoNoTexto - exportacaoNaCF = 13 / 100 := by native_decide

/-! ### A conta de luz (art. 18, V)

"a) consumo mensal de até 100 kWh, isento"; "c) mais de 100 kWh até 140 kWh, dezesseis por cento".
As alíneas "b" e "d" (acima de 140 kWh, 25%) foram revogadas em 2023: acima de 140 kWh vale a
geral. **Nossa leitura:** a alíquota da faixa vale sobre a conta inteira, porque o texto fala do
"consumo mensal", não da parte que passa de cada faixa. -/

def aliquotaLuz (kwh : Nat) : Rat :=
  if kwh ≤ 100 then 0 else if kwh ≤ 140 then 16 / 100 else geral

/-- ICMS de uma conta com o kWh a `preco` reais. -/
def icmsLuz (kwh : Nat) (preco : Rat) : Rat := aliquotaLuz kwh * (kwh * preco)

/-- **Provado:** a luz nunca paga mais que a geral (LC 194 e Tema 745 do STF). -/
theorem luz_nao_passa_da_geral (kwh : Nat) : aliquotaLuz kwh ≤ geral := by
  simp only [aliquotaLuz]; repeat' split
  all_goals native_decide

/-- **Degrau:** com o kWh a R$ 1 (preço ilustrativo), 100 kWh não pagam ICMS e 101 kWh pagam
R$ 16,16. Um kWh a mais custa R$ 17,16 na conta. Em 140 → 141 kWh, R$ 22,40 viram R$ 26,79. -/
theorem degrau_luz :
    icmsLuz 100 1 = 0 ∧ icmsLuz 101 1 = 1616 / 100 ∧
    icmsLuz 140 1 = 224 / 10 ∧ icmsLuz 141 1 = 2679 / 100 := by native_decide

/-- Numa compra de outro estado, o consumidor do Acre paga 19% de qualquer jeito. -/
theorem consumidor_paga_a_do_acre (i p1 p2 : Rat) :
    Icms.origem i p1 + Icms.destino i geral p1 p2 = geral * p2 :=
  Icms.total_e_do_destino i geral p1 p2

/-! ## 2. IPVA (LC 483/2024) -/

inductive Veiculo where
  | carro                -- art. 25, I: 2% (passeio, camioneta mista, utilitário)
  | moto (cc : Nat)      -- II: 1%; III: zero até 170 cc (pessoa natural com um só veículo)
  | onibus | caminhao    -- II: 1%
  deriving DecidableEq, Repr

def dePassageiros : Veiculo → Bool
  | .onibus | .caminhao => false
  | _ => true

/-- Art. 25. `soUmVeiculo`: a pessoa natural não tem outro veículo no nome (inciso III). -/
def aliquotaIpva (soUmVeiculo : Bool) : Veiculo → Rat
  | .carro => 2 / 100
  | .moto cc => if cc ≤ 170 ∧ soUmVeiculo then 0 else 1 / 100
  | .onibus | .caminhao => 1 / 100

/-- O IPVA pela lei do Acre. `anos` = ano do imposto menos o ano de fabricação. Art. 13, VIII:
isento com "20 (vinte) anos de fabricação, contados a partir do ano subsequente". **Nossa
leitura** do "contados a partir do ano subsequente": a contagem começa no ano seguinte ao da
fabricação, então a isenção chega quando `anos − 1 ≥ 20`. -/
def ipvaLei (soUmVeiculo : Bool) (t : Veiculo) (v : Rat) (anos : Nat) : Rat :=
  if anos ≥ 21 then 0 else aliquotaIpva soUmVeiculo t * v

/-- O IPVA com a EC 137/2025 (veículo de passageiros com 20 anos ou mais não paga). -/
def ipvaCF (soUmVeiculo : Bool) (t : Veiculo) (v : Rat) (anos : Nat) : Rat :=
  if anos ≥ 20 ∧ dePassageiros t then 0 else ipvaLei soUmVeiculo t v anos

/-- **Provado:** com 21 anos ou mais, a lei do Acre não cobra nada de veículo nenhum, nem de ônibus
e caminhão, que a EC 137 deixa de fora. Nisso a lei vai além da Constituição. -/
theorem vinte_e_um_anos_nada (s : Bool) (t : Veiculo) (v : Rat) (anos : Nat) (h : anos ≥ 21) :
    ipvaLei s t v anos = 0 := by simp [ipvaLei, h]

/-- **Achado (nossa leitura):** um carro de 2006 vale R$ 15 mil em 2026. Pela EC 137 (20 anos de
fabricação) ele não paga; pelo "contados a partir do ano subsequente" da lei do Acre ele só conta
19 anos e paga R$ 300. -/
theorem um_ano_de_diferenca :
    ipvaLei false .carro 15000 20 = 300 ∧ ipvaCF false .carro 15000 20 = 0 := by native_decide

/-- **Degrau da cilindrada:** a moto de 170 cc de R$ 15 mil não paga; a de 171 cc paga R$ 150. -/
theorem degrau_170cc :
    ipvaLei true (.moto 170) 15000 1 = 0 ∧ ipvaLei true (.moto 171) 15000 1 = 150 := by native_decide

/-- **Degrau do segundo veículo:** a mesma moto de 150 cc e R$ 15 mil paga R$ 150 se o dono também
tem um carro (inciso III só vale para quem tem um veículo). -/
theorem degrau_segundo_veiculo :
    ipvaLei true (.moto 150) 15000 1 = 0 ∧ ipvaLei false (.moto 150) 15000 1 = 150 := by
  native_decide

/-- O mesmo carro de R$ 100 mil paga R$ 2.000 em Rio Branco, R$ 2.400 no Recife (2028) e R$ 3.000 em
Fortaleza (150 cv). O Acre não tem alíquota menor para locadora (a de PE é 0,75%). -/
theorem rio_branco_recife_fortaleza :
    ipvaLei false .carro 100000 1 = 2000 ∧ PE.ipvaLei 2028 .carro 100000 1 = 2400 ∧
    CE.ipva false false (.carro 150) 100000 1 = 3000 := by native_decide

/-- Art. 15, III: a isenção da pessoa com deficiência vale para carro até R$ 120 mil, "incluindo os
tributos". **Degrau:** o carro de R$ 120.000 não paga; com um centavo a mais, paga R$ 2.400. -/
def ipvaPcd (v : Rat) : Rat := if v ≤ 120000 then 0 else 2 / 100 * v

theorem degrau_pcd : ipvaPcd 120000 = 0 ∧ ipvaPcd (12000001 / 100) > 2400 := by native_decide

/-- Art. 26, § 1º: 10% de desconto à vista. -/
def avista (imposto : Rat) : Rat := imposto * (90 / 100)

/-! ## 3. ITCMD (LC 373/2020) -/

/-- Art. 29, I a IV (herança): isento até R$ 50 mil; 4% até R$ 1,5 milhão; 5% até 2,5 milhões; 6%
até 3,5 milhões; 7% acima. Faixa por faixa ("sobre o valor da base de cálculo que exceder"). -/
def faixasHeranca : List (Rat × Rat) :=
  [(50000, 0), (1500000, 4/100), (2500000, 5/100), (3500000, 6/100)]

def heranca (q : Rat) : Rat := Patrimonio.porFaixas 0 faixasHeranca (7 / 100) q

/-- Art. 29, V: "8% para transmissão causa mortis a colaterais" (irmão, sobrinho, tio, primo):
**nossa leitura**, 8% sobre tudo. -/
def herancaColateral (q : Rat) : Rat := 8 / 100 * q

/-- Art. 30 (doação): 2% até R$ 25 mil; 4% até 100 mil; 6% até 200 mil; 8% acima. Sem isenção. -/
def faixasDoacao : List (Rat × Rat) := [(25000, 2/100), (100000, 4/100), (200000, 6/100)]

def doacao (q : Rat) : Rat := Patrimonio.porFaixas 0 faixasDoacao (8 / 100) q

/-- **Provado:** na herança para filhos, pais e cônjuge, o imposto nunca passa de 7% do quinhão. -/
theorem heranca_ate_7 (q : Rat) : heranca q ≤ 7 / 100 * max 0 q := by
  have := Patrimonio.respeita_teto (7/100) faixasHeranca 0 (7/100) q
    (by simp only [Patrimonio.Valida, faixasHeranca]; native_decide) (by grind) (by grind)
  simp only [heranca]; rwa [show q - 0 = q by grind] at this

/-- **Provado:** a doação nunca passa de 8% (Resolução do Senado 9/1992). -/
theorem doacao_ate_8 (q : Rat) : doacao q ≤ 8 / 100 * max 0 q := by
  have := Patrimonio.respeita_teto (8/100) faixasDoacao 0 (8/100) q
    (by simp only [Patrimonio.Valida, faixasDoacao]; native_decide) (by grind) (by grind)
  simp only [doacao]; rwa [show q - 0 = q by grind] at this

/-- **Achado: ganhar em vida custa quase o dobro de herdar.** R$ 1 milhão paga R$ 38.000 como
herança e R$ 73.500 como doação. (No Ceará é o contrário: a herança é que custa mais.) -/
theorem doar_custa_mais_que_herdar : heranca 1000000 = 38000 ∧ doacao 1000000 = 73500 := by
  native_decide

/-- **Achado (nossa leitura): o colateral paga 8% sobre tudo, sem faixas.** A EC 132 (CF, art. 155,
§ 1º, VI) manda o ITCMD ser progressivo "em razão do valor do quinhão". Uma herança de R$ 100 mil
paga R$ 2.000 a um filho e R$ 8.000 a um sobrinho; com R$ 5 milhões, 7% para o sobrinho seriam
o teto da tabela, e ele paga 8% desde o primeiro real. -/
theorem colateral_sem_faixas :
    heranca 100000 = 2000 ∧ herancaColateral 100000 = 8000 ∧
    herancaColateral 5000000 / 5000000 = 8 / 100 := by native_decide

/-- Art. 4º, I: isento "o imóvel ... avaliado em até R$ 250.000,00, desde que seja o único do
monte-mor". **Degrau:** um filho que herda só a casa de R$ 250.000 não paga; se a casa vale
R$ 250.000,01, paga R$ 8.000. Um centavo custa R$ 8 mil. -/
def herancaCasaUnica (v : Rat) : Rat := if v ≤ 250000 then 0 else heranca v

theorem degrau_casa_unica :
    herancaCasaUnica 250000 = 0 ∧ herancaCasaUnica (25000001 / 100) > 8000 := by native_decide

/-- **Achado (nossa leitura): quinhão ou monte?** O art. 7º, § 2º diz que há "tantos fatos geradores
distintos quantos sejam os ... herdeiros" (progressivo por quinhão, como pede a EC 132). Mas o
parágrafo único do art. 29 manda, na sobrepartilha, usar "a alíquota correspondente ao total do
monte-mor". Uma herança de R$ 4 milhões com quatro filhos paga R$ 152.000 pelos quinhões e
R$ 203.000 se a tabela for aplicada ao monte inteiro. -/
theorem quinhao_contra_monte :
    4 * heranca 1000000 = 152000 ∧ heranca 4000000 = 203000 := by native_decide

/-- **Achado: doar aos poucos.** A lei do Acre não manda somar doações seguidas (a LC 227/2026,
art. 155, manda somar no prazo que o estado definir). R$ 250 mil de uma vez pagam R$ 13.500; em
dez doações de R$ 25 mil, R$ 5.000. Somando, como pede a LC 227, de volta aos R$ 13.500. -/
theorem doar_aos_poucos :
    doacao 250000 = 13500 ∧ 10 * doacao 25000 = 5000 ∧
    (Patrimonio.pagamentos doacao 0 (List.replicate 10 25000)).sum = 13500 := by native_decide

/-- Herança de R$ 1 milhão para um filho: R$ 38.000 no Acre, R$ 45.400 em Pernambuco. -/
theorem um_milhao_ac_pe : heranca 1000000 = 38000 ∧ PE.itcmd 1000000 = 45400 := by native_decide

/-! ## 4. Previdência dos servidores (LC 154/2005, art. 17) -/

/-- I: o servidor ativo paga 14% sobre a remuneração. -/
def servidor (s : Rat) : Rat := 14 / 100 * s

/-- II: aposentado e pensionista pagam 14% do que passa do teto do INSS; o inválido, do que passa
de duas vezes o teto. -/
def aposentado (invalido : Bool) (s : Rat) : Rat :=
  let piso := if invalido then 2 * Inss.teto else Inss.teto
  if s ≤ piso then 0 else 14 / 100 * (s - piso)

/-- III (LC 516/2026): o Estado paga 28%. § 8º (LC 494/2025): mais 12% de contribuição
extraordinária, só do Executivo. **Nossa leitura:** sobre a mesma base. -/
def estado (s : Rat) : Rat := 28 / 100 * s
def estadoExecutivo (s : Rat) : Rat := (28 + 12) / 100 * s

/-- Art. 107: ex-governador com subsídio vitalício paga 11% do que passa do teto do INSS. -/
def exGovernador (s : Rat) : Rat := if s ≤ Inss.teto then 0 else 11 / 100 * (s - Inss.teto)

/-- **Provado:** a parte normal do Estado é exatamente o dobro da do servidor, o máximo da Lei
9.717 (art. 2º). Com a extraordinária, o Executivo põe R$ 40 para cada R$ 14 do servidor. -/
theorem parte_do_estado (s : Rat) (h : 0 ≤ s) :
    Rpps.parteDoEnteValida (servidor s) (estado s) ∧ estadoExecutivo s = 40 / 14 * servidor s := by
  simp only [Rpps.parteDoEnteValida, servidor, estado, estadoExecutivo]; grind

/-- O Acre tem déficit (−R$ 484 milhões no fundo em repartição em 2025, RREO Anexo 14): o piso da
EC 103 é 14%, e o Acre está nele. -/
theorem no_piso_da_ec103 : (14 / 100 : Rat) ≥ Rpps.pisoDoEnte true := by native_decide

/-- **Reta × tabela da União:** com R$ 3 mil, o servidor do Acre paga R$ 420 e o da União R$ 248,60;
no teto (R$ 46.366,19), o do Acre paga menos que o da União. -/
theorem reta_contra_tabela :
    servidor 3000 = 420 ∧ Rpps.faixas 3000 < 249 ∧
    servidor Rpps.tetoConstitucional < Rpps.faixas Rpps.tetoConstitucional := by native_decide

/-- **Achado:** com déficit, a Constituição (art. 149, § 1º-A) deixa cobrar do aposentado a partir
do salário mínimo, e o Acre cobra só acima do teto do INSS. O aposentado de R$ 10 mil paga
R$ 213,42 no Acre e R$ 221,05 na União; o de R$ 5 mil, nada nos dois. Se o Acre usasse a regra
do déficit, o de R$ 5 mil pagaria R$ 473,06. -/
theorem aposentado_10_mil :
    aposentado false 10000 = 213423 / 1000 ∧ Rpps.aposentado 10000 = 22104525 / 100000 ∧
    aposentado false 5000 = 0 ∧ Rpps.aposentadoComDeficit (14/100) 5000 = 47306 / 100 := by
  native_decide

/-- O aposentado por invalidez só paga acima de R$ 16.951,10 (dois tetos): com R$ 15 mil, nada. -/
theorem invalido_dois_tetos : aposentado true 15000 = 0 ∧ aposentado false 15000 > 913 := by
  native_decide

/-- **Achado:** o ex-governador paga 11%, menos que os 14% de qualquer aposentado do Estado. Com
R$ 40 mil, R$ 3.467,69 contra R$ 4.413,42. -/
theorem ex_governador_paga_menos :
    exGovernador 40000 < aposentado false 40000 ∧
    aposentado false 40000 - exGovernador 40000 > 945 := by native_decide

/-! ## 5. Pessoal, dívida, saúde e educação: os números de 2025 (Siconfi) -/

/-- RGF Anexo 1 do 3º quadrimestre (Executivo): despesa com pessoal e receita ajustada. -/
def dtp2025 : Rat := 537026074424 / 100
def rcl2025 : Rat := 1119064191227 / 100
def dtp2024 : Rat := 467832545134 / 100
def rcl2024 : Rat := 1000245924599 / 100

/-- **Achado (o órgão declara):** o Executivo gastou com pessoal 47,99% da receita: abaixo do
limite de 49% (LRF, art. 20, II, "c"), mas acima do limite prudencial (95% dele, 46,55%). Acima do
prudencial a LRF (art. 22, parágrafo único) proíbe dar aumento, criar cargo e contratar, salvo
exceções. -/
theorem pessoal_acima_do_prudencial :
    dtp2025 < 49 / 100 * rcl2025 ∧ dtp2025 > 95 / 100 * (49 / 100 * rcl2025) := by native_decide

/-- A folha cresceu mais que a receita: +14,8% contra +11,9% de 2024 para 2025. -/
theorem folha_cresce_mais :
    dtp2025 > 114 / 100 * dtp2024 ∧ rcl2025 < 112 / 100 * rcl2024 := by native_decide

/-- O Acre estava acima do limite em 2021 (51,44%) e entrou na transição da LC 178 (art. 15). O
limite de 50,71% que o relatório publica para 2025 é o da leitura linear do módulo `Pessoal`:
49 + 70% do excesso de 2021. -/
theorem limite_de_transicao :
    49 + Pessoal.tetoLinear (5144 / 100 - 49) 2025 = 50708 / 1000 := by native_decide

/-- RGF Anexo 2: dívida consolidada líquida e receita ajustada. A dívida líquida é 13% da receita,
muito abaixo das 2 vezes (200%) da Resolução do Senado 40/2001. -/
def dcl2025 : Rat := 148569499117 / 100
def rclDivida2025 : Rat := 1123051571808 / 100

theorem divida_2025 : dcl2025 < 2 * rclDivida2025 ∧ dcl2025 < 14 / 100 * rclDivida2025 := by
  native_decide

/-- RREO Anexo 14: educação 25,03% (mínimo 25%); gasto declarado R$ 2.571.790.373,89. -/
def educacao2025 : Rat := 257179037389 / 100

/-- **A folga da educação é de uns R$ 3 milhões** num gasto de R$ 2,6 bilhões: com o percentual
arredondado (entre 25,025% e 25,035%), sobram de R$ 2,5 a 3,6 milhões acima do mínimo. Em 2024
foram 25,05%. -/
theorem folga_educacao :
    PE.folga educacao2025 (25025 / 1000) > 2500000 ∧
    PE.folga educacao2025 (25035 / 1000) < 3600000 := by native_decide

/-- Resultado primário (sem RPPS): R$ 288,5 milhões, acima da meta de R$ 200,1 milhões. -/
theorem primario_2025 : (28854137216 : Rat) / 100 > 200105000 := by native_decide

end Estados.AC
