import Legislacao.Estados.AP
import Legislacao.Estados.BA

/-!
# Tocantins: ICMS, IPVA, ITCD, previdência e os números de 2025

Leis lidas em 15/12/2026, no site da Assembleia Legislativa do Tocantins (`al.to.leg.br`), que
publica a Lei 1.287/2001 compilada: o texto em vigor vem marcado com asterisco e seguido da redação
anterior, que descartamos.

- **ICMS:** Lei 1.287/2001 (Código Tributário), art. 27, nas redações das Leis 3.019/2015
  (supérfluos e energia, fundo de pobreza), 4.141/2023 (geral de 20%) e 4.174/2023 (combustíveis).
- **IPVA:** Lei 1.287/2001, arts. 70, 71, 77 e 78, nas redações das Leis 3.036/2015, 4.140/2023,
  4.426/2024, 4.903/2025, 5.039/2026 (20 anos) e 5.061/2026 (ônibus e caminhão a 1%, elétrico).
- **ITCD:** Lei 1.287/2001, arts. 55 e 61, na redação da Lei 3.019/2015.
- **Previdência:** LC 150/2023 (art. 14) e Lei 3.736/2020 com as Leis 4.505/2024 e 4.924/2025.
- **Constituição e leis federais:** LC 194/2022; ADCT art. 82; EC 132/2023; EC 137/2025;
  LC 227/2026 (art. 156); EC 103/2019; Lei 9.717/1998; LRF.
- **Dados:** Siconfi (Tesouro), RGF do 3º quadrimestre e RREO (Anexos 4, 6 e 14) de 2024 e 2025.

Valores em reais.
-/

namespace Estados.TO

/-! ## 1. ICMS (Lei 1.287/2001, art. 27) -/

/-- Art. 27, II (Lei 4.141/2023): "20% nas operações e prestações internas", desde 1º/4/2023.
Antes, 18%. -/
def geral : Rat := 20 / 100

/-- Art. 27, § 11: o inciso I tem mais 2 pontos para o fundo de combate à pobreza (FECOEP-TO). -/
def fecoep : Rat := 2 / 100

inductive Produto where
  | geral
  | superfluo    -- I: joia, perfume, bebida alcoólica, cerveja (com e sem álcool), fumo, arma, lancha
  | gasolina     -- I, c: 27% no texto
  | alcool       -- I, d: 27% no texto
  | comunicacao  -- I, a: 27% no texto (derrubado pelo STF, ADI 7.113, a partir de 2024)
  | energia      -- VI: 25% no texto (derrubado pelo STF, ADI 7.113, a partir de 2024)
  | diesel       -- sem alínea própria: geral
  | refrigerante -- sem alínea própria: geral
  deriving DecidableEq, Repr

/-- O que o texto do art. 27 diz, já com o adicional do § 11 sobre o inciso I. -/
def aliquotaTexto : Produto → Rat
  | .geral | .diesel | .refrigerante => geral
  | .superfluo | .gasolina | .alcool | .comunicacao => 27 / 100 + fecoep
  | .energia => 25 / 100

def essencial : Produto → Bool
  | .gasolina | .alcool | .comunicacao | .energia | .diesel => true
  | _ => false

/-- O que vale com a LC 194: essencial não passa da geral. -/
def aliquota (p : Produto) : Rat :=
  if essencial p then min (aliquotaTexto p) geral else aliquotaTexto p

/-- **Achado: texto morto.** O art. 27 ainda põe gasolina, álcool e comunicação em 29% (27% mais o
fundo de pobreza) e energia em 25%. A LC 194 e o STF (ADI 7.113) não deixam; o § 14 (Lei
4.174/2023) já manda os combustíveis para o valor fixo por litro da LC 192. -/
theorem texto_acima_da_geral :
    ∀ p : Produto, essencial p = true → p ≠ .diesel → aliquotaTexto p > geral := by
  intro p h hd; cases p <;> simp [essencial] at h hd <;> native_decide

theorem essencial_na_geral : ∀ p : Produto, essencial p = true → aliquota p = geral := by
  intro p h; cases p <;> simp [essencial] at h <;> native_decide

/-- **Achado (nossa leitura): fundo de pobreza sobre gasolina.** A Constituição (ADCT, art. 82,
§ 1º) só deixa o adicional de até 2 pontos sobre produtos supérfluos. O § 11 o põe sobre todo o
inciso I, que inclui gasolina, álcool e comunicação. Pela letra, um tanque de R$ 200 pagaria
R$ 58; pelo que vale hoje, R$ 40. -/
theorem fecoep_na_gasolina :
    aliquotaTexto .gasolina * 200 = 58 ∧ aliquota .gasolina * 200 = 40 := by native_decide

/-- **Achado (nossa leitura): o inciso II perdeu a exceção.** Até 2023 ele dizia "18% nas operações
internas, exceto as de que tratam os incisos I e VI"; a Lei 4.141 reescreveu "20% nas operações e
prestações internas", sem a exceção. Ao pé da letra, os dois incisos valem para a cerveja: R$ 2,90
ou R$ 2 numa lata de R$ 10. Vale a regra especial (29%), mas o texto ficou contraditório. -/
theorem cerveja_dois_numeros :
    aliquotaTexto .superfluo * 10 = 29 / 10 ∧ geral * 10 = 2 := by native_decide

/-- **A geral mais alta do lote.** 20% no Tocantins, 19% no Pará e em Goiás, 18% no Amapá, 20,5% na
Bahia. Numa compra de R$ 100: R$ 20, R$ 19, R$ 18 e R$ 20,50. A conta de luz de R$ 200 paga R$ 40,
contra R$ 38 no Pará e R$ 36 no Amapá. -/
theorem geral_vizinhos :
    AP.geral < PA.geral ∧ PA.geral = GO.geral ∧ GO.geral < geral ∧ geral < BA.geral ∧
    aliquota .energia * 200 = 40 ∧ PA.aliquota .energia * 200 = 38 ∧
    AP.aliquota .energia * 200 = 36 := by native_decide

/-- Cerveja de R$ 10: R$ 2,90 no Tocantins e no Amapá, R$ 3 no Pará. O refrigerante, que no Amapá
paga menos que a geral, aqui paga a geral (20%), e no Pará, 21%. -/
theorem cerveja_e_refrigerante :
    aliquota .superfluo * 10 = AP.aliquota .superfluo * 10 ∧ PA.aliquota .superfluo * 10 = 3 ∧
    aliquota .refrigerante = geral ∧ AP.aliquota .refrigerante < geral ∧
    geral < PA.aliquota .refrigerante := by native_decide

/-- Na compra de outro estado, o consumidor do Tocantins paga 20% de qualquer jeito (módulo
`Icms`). -/
theorem consumidor_paga_a_do_tocantins (i p1 p2 : Rat) :
    Icms.origem i p1 + Icms.destino i geral p1 p2 = geral * p2 :=
  Icms.total_e_do_destino i geral p1 p2

/-! ## 2. IPVA (Lei 1.287/2001, arts. 70, 71, 77 e 78) -/

inductive Tipo where
  | onibusOuCaminhao -- art. 78, I (Lei 5.061/2026): 1%
  | barcoOuAviao     -- art. 78, II: 2%
  | automovel        -- art. 78, IV, a: 2,5% até 100 cv; V, a: 3,5% acima (também picape e furgão)
  | moto             -- art. 78, IV, b: 2,5% até 180 cc; V, b: 3,5% acima
  deriving DecidableEq, Repr

structure Veiculo where
  tipo : Tipo
  valor : Rat
  idade : Nat := 3
  cv : Nat := 0
  cc : Nat := 0
  locadora : Bool := false
  /-- Elétrico ou híbrido comprado em concessionária do Tocantins (art. 71, XIX). -/
  eletricoDoTocantins : Bool := false
  ano : Nat := 2026

def aliquotaIpva (v : Veiculo) : Rat :=
  match v.tipo with
  | .onibusOuCaminhao => 1 / 100
  | .barcoOuAviao => 2 / 100
  | .automovel => if v.locadora then 25 / 1000 else if v.cv ≤ 100 then 25 / 1000 else 35 / 1000
  | .moto => if v.cc ≤ 180 then 25 / 1000 else 35 / 1000

/-- Art. 77, § 4º (Lei 5.061/2026): o elétrico que foi isento tem a base reduzida em 50% em 2028,
40% em 2029 e 30% em 2030. -/
def fatorEletrico (ano : Nat) : Rat :=
  if ano = 2028 then 1 / 2 else if ano = 2029 then 6 / 10 else if ano = 2030 then 7 / 10 else 1

def dePassageiros : Tipo → Bool
  | .automovel | .moto => true
  | _ => false

/-- O cálculo sem as isenções de idade e de valor mínimo. -/
def bruto (v : Veiculo) : Rat :=
  if v.eletricoDoTocantins then aliquotaIpva v * fatorEletrico v.ano * v.valor
  else aliquotaIpva v * v.valor

/-- O IPVA pelo texto:
- art. 70, § 5º (Lei 5.039/2026): passageiros, caminhonete e misto com 20 anos ou mais, não incide;
- art. 71, XIX: elétrico comprado no Tocantins, isento em 2026 e 2027;
- art. 71, XVIII (Lei 4.140/2023): isento se o imposto for de até R$ 200. -/
def ipvaLei (v : Veiculo) : Rat :=
  if v.idade ≥ 20 ∧ dePassageiros v.tipo = true then 0
  else if v.eletricoDoTocantins ∧ (v.ano = 2026 ∨ v.ano = 2027) then 0
  else if bruto v ≤ 200 then 0
  else bruto v

/-- Como era até 2025: sem nenhuma isenção por idade (a de 15 anos, art. 71, XIII, foi revogada pela
Lei 3.019/2015). -/
def ipvaAte2025 (v : Veiculo) : Rat := if bruto v ≤ 200 then 0 else bruto v

def ipvaCF (v : Veiculo) : Rat :=
  if v.idade ≥ 20 ∧ dePassageiros v.tipo = true then 0 else ipvaLei v

/-- **Provado: com a Lei 5.039/2026, o Tocantins cumpre a EC 137, para qualquer veículo.** -/
theorem cumpre_ec137 (v : Veiculo) : ipvaLei v = ipvaCF v := by
  unfold ipvaCF
  split
  · rename_i h; simp [ipvaLei, h]
  · rfl

/-- **Achado: de 2016 a 2025 não havia isenção por idade.** A isenção de 15 anos foi revogada em
2015; só a Lei 5.039/2026 trouxe a de 20 anos que a EC 137 exige. Um carro de 25 anos que vale
R$ 12 mil pagava R$ 300; agora não paga. Com 19 anos, continua pagando: um de R$ 15 mil paga R$ 375
no Tocantins e nada no Pará, em Goiás e no Amapá. **Texto morto:** o art. 71, § 5º, I (redação da Lei
4.140/2023), ainda manda processar "de ofício" a isenção do inciso XIII, que não existe mais. -/
theorem sem_isencao_por_idade :
    ipvaAte2025 { tipo := .automovel, valor := 12000, idade := 25 } = 300 ∧
    ipvaLei { tipo := .automovel, valor := 12000, idade := 25 } = 0 ∧
    ipvaLei { tipo := .automovel, valor := 15000, idade := 19 } = 375 ∧
    PA.ipvaLei { tipo := .automovel, valor := 15000, idade := 19 } = 0 ∧
    AP.ipvaLei { tipo := .automovel, valor := 15000, idade := 19 } = 0 := by native_decide

/-- **Degrau dos 100 cv.** Um carro de R$ 100 mil paga R$ 2.500 com 100 cv e R$ 3.500 com 101 cv:
um cavalo a mais custa R$ 1.000 por ano. Moto de R$ 20 mil: R$ 500 com 180 cc, R$ 700 com 181. -/
theorem degraus_potencia :
    ipvaLei { tipo := .automovel, valor := 100000, cv := 100 } = 2500 ∧
    ipvaLei { tipo := .automovel, valor := 100000, cv := 101 } = 3500 ∧
    ipvaLei { tipo := .moto, valor := 20000, cc := 180 } = 500 ∧
    ipvaLei { tipo := .moto, valor := 20000, cc := 181 } = 700 := by native_decide

/-- **Degrau dos R$ 200** (art. 71, XVIII). Um carro que vale R$ 8.000 daria R$ 200 de imposto e
não paga; um que vale R$ 8.000,04 paga R$ 200,00 (R$ 200,001): quatro centavos a mais no valor do
carro custam R$ 200 de imposto. -/
theorem degrau_200_reais :
    ipvaLei { tipo := .automovel, valor := 8000 } = 0 ∧
    ipvaLei { tipo := .automovel, valor := 800004 / 100 } = 200001 / 1000 := by native_decide

/-- **Achado (nossa leitura): o elétrico só é isento se comprado no Tocantins.** Um elétrico de
R$ 200 mil e 150 cv comprado em Palmas não paga em 2026 e 2027 e paga R$ 3.500, R$ 4.200 e R$ 4.900
de 2028 a 2030; comprado em Goiânia, paga R$ 7.000 já em 2026. A Constituição (art. 152) proíbe
diferença de imposto "em razão de sua procedência"; Goiás faz o mesmo com o carro novo. -/
theorem eletrico_so_do_tocantins :
    ipvaLei { tipo := .automovel, valor := 200000, cv := 150, eletricoDoTocantins := true } = 0 ∧
    ipvaLei { tipo := .automovel, valor := 200000, cv := 150, eletricoDoTocantins := true,
              ano := 2028 } = 3500 ∧
    ipvaLei { tipo := .automovel, valor := 200000, cv := 150, eletricoDoTocantins := true,
              ano := 2029 } = 4200 ∧
    ipvaLei { tipo := .automovel, valor := 200000, cv := 150, eletricoDoTocantins := true,
              ano := 2030 } = 4900 ∧
    ipvaLei { tipo := .automovel, valor := 200000, cv := 150 } = 7000 := by native_decide

/-- O carro de R$ 100 mil, com mais de 100 cv e 3 anos: R$ 3.500 no Tocantins, R$ 3.750 em Goiás,
R$ 3.000 no Amapá (motor acima de 1.0), R$ 2.500 no Pará e na Bahia. -/
theorem carro_100_mil_vizinhos :
    ipvaLei { tipo := .automovel, valor := 100000, cv := 150 } = 3500 ∧
    GO.ipva (GO.carro 150) 3 0 false 100000 = 3750 ∧
    AP.ipvaLei { tipo := .automovel, valor := 100000, cc := 1600 } = 3000 ∧
    PA.ipvaLei { tipo := .automovel, valor := 100000 } = 2500 ∧
    BA.ipva .carro 100000 3 = 2500 := by native_decide

/-- O avião particular de R$ 5 milhões paga R$ 100 mil por ano no Tocantins em qualquer idade; no
Amapá, com 10 anos, não paga mais. Ônibus de R$ 800 mil: R$ 8.000 (1%, desde julho de 2026). -/
theorem aviao_e_onibus :
    ipvaLei { tipo := .barcoOuAviao, valor := 5000000, idade := 15 } = 100000 ∧
    AP.ipvaLei { tipo := .barcoOuAviaoFossil, valor := 5000000, idade := 15 } = 0 ∧
    ipvaLei { tipo := .onibusOuCaminhao, valor := 800000 } = 8000 := by native_decide

/-! ## 3. ITCD (Lei 1.287/2001, arts. 55 e 61, redação da Lei 3.019/2015) -/

/-- Art. 61: 2% "quando a base de cálculo for superior a R$ 25.000,00 e até R$ 100.000,00"; 4% até
R$ 500 mil; 6% até R$ 2 milhões; 8% acima. A mesma tabela para herança e doação. Até R$ 25 mil o
artigo não dá alíquota. **Nossa leitura:** vale para a base inteira (degrau). -/
def aliq (m : Rat) : Rat :=
  if m ≤ 25000 then 0 else if m ≤ 100000 then 2 / 100 else if m ≤ 500000 then 4 / 100
  else if m ≤ 2000000 then 6 / 100 else 8 / 100

/-- Art. 55, I: isento o herdeiro "que receber quinhão ou legado, cujo valor seja igual ou inferior
a R$ 25.000,00". Art. 61, § 1º: a alíquota se acha pelo "valor total dos bens e direitos". -/
def heranca (monte quinhao : Rat) : Rat :=
  if quinhao ≤ 25000 then 0 else aliq monte * quinhao

/-- Art. 55, IV: doação isenta até R$ 1.000. -/
def doacao (b : Rat) : Rat := if b ≤ 1000 then 0 else aliq b * b

def faixas : List (Rat × Rat) := [(25000, 0), (100000, 2/100), (500000, 4/100), (2000000, 6/100)]

def herancaPorFaixas (q : Rat) : Rat := Patrimonio.porFaixas 0 faixas (8/100) q

/-- **Provado:** nunca passa de 8%, o teto do Senado: o Tocantins encosta no teto. -/
theorem heranca_ate_8 (m q : Rat) (hq : 0 ≤ q) : heranca m q ≤ 8 / 100 * q := by
  simp only [heranca, aliq]
  repeat' split
  all_goals grind

/-- **Achado: três degraus caros.** Um centavo acima de R$ 100 mil custa R$ 2.000 de imposto; acima
de R$ 500 mil, R$ 10.000; acima de R$ 2 milhões, R$ 40.000. -/
theorem degraus :
    heranca 100000 100000 = 2000 ∧ heranca (10000001/100) (10000001/100) - 2000 > 2000 ∧
    heranca 500000 500000 = 20000 ∧ heranca (50000001/100) (50000001/100) - 20000 > 10000 ∧
    heranca 2000000 2000000 = 120000 ∧
    heranca (200000001/100) (200000001/100) - 120000 > 40000 := by native_decide

/-- **Degrau da isenção:** quinhão de R$ 25 mil não paga; de R$ 25.000,01, paga R$ 500. -/
theorem degrau_25_mil :
    heranca 25000 25000 = 0 ∧ heranca (2500001/100) (2500001/100) > 500 := by native_decide

/-- **Nossa leitura: a lei cobra mais que a LC 227.** Desde janeiro de 2026, a LC 227 (art. 156,
§ 2º) manda cobrar faixa por faixa. Para um herdeiro só, a lei do Tocantins cobra mais que essa
leitura em toda herança acima de R$ 25 mil. R$ 1 milhão: R$ 60 mil pela lei, R$ 47.500 por faixas. -/
theorem lei_cobra_mais_que_faixas (q : Rat) (h : 25000 < q) : herancaPorFaixas q < heranca q q := by
  simp only [herancaPorFaixas, Patrimonio.porFaixas, faixas, heranca, aliq]
  repeat' split
  all_goals grind

theorem um_milhao_por_faixas : heranca 1000000 1000000 = 60000 ∧ herancaPorFaixas 1000000 = 47500 := by
  native_decide

/-- **Achado (nossa leitura): alíquota pelo monte.** A EC 132 manda a alíquota subir com o
quinhão; o § 1º do art. 61 a acha pelo total. Três filhos herdam R$ 1 milhão cada: pela lei, 8% para
cada um (o monte passa de R$ 2 milhões), R$ 240 mil; pelo quinhão, 6%, R$ 180 mil. E o mesmo quinhão
de R$ 30 mil paga R$ 600 numa herança pequena e R$ 2.400 numa grande. -/
theorem pelo_monte :
    3 * heranca 3000000 1000000 = 240000 ∧ 3 * heranca 1000000 1000000 = 180000 ∧
    heranca 30000 30000 = 600 ∧ heranca 3000000 30000 = 2400 := by native_decide

/-- **Achado: buraco na tabela.** A doação só é isenta até R$ 1.000 (art. 55, IV), mas a tabela só
começa acima de R$ 25 mil. Uma doação de R$ 10 mil não é isenta e não tem alíquota na lei. -/
theorem doacao_sem_aliquota : doacao 10000 = 0 ∧ ¬ (10000 : Rat) ≤ 1000 := by native_decide

/-- A herança de R$ 1 milhão para um filho: R$ 60 mil no Tocantins, R$ 80 mil na Bahia, R$ 63.500
em Goiás, R$ 45.400 em Pernambuco e R$ 39.216,68 no Pará. A de R$ 50 mil: R$ 1.000 no Tocantins e
no Pará, nada na Bahia. -/
theorem vizinhos_heranca :
    heranca 1000000 1000000 = 60000 ∧ BA.heranca 1000000 = 80000 ∧
    GO.itcd false 1000000 = 63500 ∧ PE.itcmd 1000000 = 45400 ∧
    PA.heranca 1000000 = 1568667 / 40 ∧
    heranca 50000 50000 = 1000 ∧ PA.heranca 50000 = 1000 ∧ BA.heranca 50000 = 0 := by
  native_decide

/-! ## 4. Previdência dos servidores (LC 150/2023, art. 14; Lei 3.736/2020) -/

/-- Lei 3.736, art. 1º, II, "a": 14% dos ativos, aposentados e pensionistas. -/
def servidor (s : Rat) : Rat := 14 / 100 * s

/-- LC 150, art. 14, II, III e V: aposentado e pensionista pagam sobre o que passa do teto do INSS;
com doença grave, do dobro do teto. -/
def aposentado (doente : Bool) (s : Rat) : Rat := AP.aposentado doente s

/-- Lei 3.736, art. 1º, II, "b" e "c" (Lei 4.505/2024): o Estado paga 20,20% no plano
capitalizado e 28% no plano em repartição; art. 1º-A (Lei 4.924/2025): mais 8% para professores e
servidores da Unitins no plano em repartição. -/
def estadoPrevidenciario (s : Rat) : Rat := 202 / 1000 * s
def estadoFinanceiro (professor : Bool) (s : Rat) : Rat :=
  (if professor then 36 / 100 else 28 / 100) * s

theorem parte_do_estado_valida (s : Rat) (h : 0 ≤ s) :
    Rpps.parteDoEnteValida (servidor s) (estadoPrevidenciario s) ∧
    Rpps.parteDoEnteValida (servidor s) (estadoFinanceiro false s) := by
  simp only [Rpps.parteDoEnteValida, servidor, estadoPrevidenciario, estadoFinanceiro]; grind

/-- **Com o professor, o Estado põe mais que o dobro.** Com o adicional de 8%, são 36%: num salário de
R$ 6 mil, R$ 2.160 contra R$ 840 do professor. Isso não descumpre a Lei 9.717 (art. 2º), que limita a
parte do ente a duas vezes a do servidor: a lei chama os 8% de "suplementar, de caráter
compensatório", e a alíquota suplementar não entra nesse limite (Portaria MTP 1.467/2022, art. 11,
§ 4º). -/
theorem professor_passa_do_dobro :
    ¬ Rpps.parteDoEnteValida (servidor 6000) (estadoFinanceiro true 6000) ∧
    estadoFinanceiro true 6000 = 2160 ∧ servidor 6000 = 840 := by
  refine ⟨?_, by native_decide, by native_decide⟩
  simp only [Rpps.parteDoEnteValida, servidor, estadoFinanceiro]; native_decide

/-- Igual ao Pará e ao Amapá: 14% fixos, menos que a União acima de R$ 21.245,97. -/
theorem abaixo_da_uniao_acima_do_empate (s : Rat) (h : PA.empate < s) :
    servidor s < Rpps.faixas s := PA.paga_menos_acima s h

/-- O plano em repartição fechou 2025 com R$ 161,7 milhões a menos (RREO Anexo 4, liquidado); o
capitalizado, com R$ 178,6 milhões a mais. Com déficit, o piso da EC 103 é 14%: o Tocantins está no
piso. A Constituição (art. 149, § 1º-A) deixaria cobrar o aposentado acima do salário mínimo; o
Tocantins não usa: o de R$ 5 mil não paga. -/
def resultadoReparticao2025 : Rat := -16165834264 / 100
def resultadoCapitalizado2025 : Rat := 17863298327 / 100

theorem previdencia_2025 :
    resultadoReparticao2025 < 0 ∧ 0 < resultadoCapitalizado2025 ∧
    (14 / 100 : Rat) ≥ Rpps.pisoDoEnte true ∧
    aposentado false 5000 = 0 ∧ Rpps.aposentadoComDeficit (14/100) 5000 = 47306 / 100 := by
  native_decide

/-! ## 5. Pessoal, dívida, saúde e educação: os números de 2025 (Siconfi) -/

/-- RGF Anexo 1, 3º quadrimestre de 2025, Poder Executivo. O Tocantins não tem Tribunal de Contas
dos Municípios: limite de 49%. -/
def dtp2025 : Rat := 687873955238 / 100
def rclPessoal2025 : Rat := 1552345230073 / 100
def limiteExecutivo : Rat := 49 / 100

/-- **Provado com os números declarados: o Tocantins passou do limite de alerta.** Pessoal em
44,31% da receita: acima do alerta (90% de 49% = 44,1%), abaixo do prudencial (95% = 46,55%). Em
2024 eram 46,32%, a 0,23 ponto do prudencial. -/
theorem pessoal_acima_do_alerta :
    90 / 100 * (limiteExecutivo * rclPessoal2025) < dtp2025 ∧
    dtp2025 < 95 / 100 * (limiteExecutivo * rclPessoal2025) ∧
    4431 / 10000 * rclPessoal2025 < dtp2025 ∧ dtp2025 < 4432 / 10000 * rclPessoal2025 := by
  native_decide

/-- RGF Anexo 2: dívida líquida de R$ 2,52 bilhões, 16,2% da receita (limite 200%). Em 2024,
R$ 1,60 bilhão. -/
def dcl2025 : Rat := 252093191296 / 100
def rclDivida2025 : Rat := 1556675607326 / 100

theorem divida_2025 :
    dcl2025 < 2 * rclDivida2025 ∧ 16 / 100 * rclDivida2025 < dcl2025 ∧
    dcl2025 < 17 / 100 * rclDivida2025 := by native_decide

/-- RREO Anexo 14: educação 25,11% (mínimo 25%), saúde 17,22% (mínimo 12%). A folga da educação é
pequena: com 25,11% (arredondado), sobram entre R$ 15 e 16,5 milhões acima do mínimo. -/
def educacao2025 : Rat := 359619285772 / 100

theorem educacao_no_limite :
    (25 : Rat) ≤ 2511 / 100 ∧ (12 : Rat) ≤ 1722 / 100 ∧
    PA.folga educacao2025 (25105 / 1000) 25 > 15000000 ∧
    PA.folga educacao2025 (25115 / 1000) 25 < 16500000 := by native_decide

/-- Resultado primário de 2025 sem a previdência, como a meta é medida (RREO Anexos 6 e 14):
−R$ 141,5 milhões, contra uma meta de −R$ 24,5 milhões. **O Tocantins não cumpriu a meta.** (O
anexo declara "−577,82%" em relação à meta; a conta dá +577,82%.) -/
def primario2025 : Rat := -14152861835 / 100
def meta2025 : Rat := -24493535

theorem primario_abaixo_da_meta :
    primario2025 < meta2025 ∧ primario2025 / meta2025 > 5 := by native_decide

end Estados.TO
