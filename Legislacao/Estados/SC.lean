import Legislacao.Icms
import Legislacao.Patrimonio
import Legislacao.Rpps

/-!
# Santa Catarina: ICMS, IPVA, ITCMD, previdência dos servidores, gasto e dívida

Textos lidos em 15/12/2026 (detalhes e links em `estados/SC.md`):

- **ICMS:** Lei 10.297/1996, arts. 19 e 20 e Anexo I (texto da Sefaz-SC, "redação atual").
- **IPVA:** Lei 7.543/1988, arts. 5º, 6º e 8º (Sefaz-SC).
- **ITCMD:** Lei 13.136/2004, arts. 9º e 10 (Sefaz-SC, redação atual).
- **Previdência:** LC 412/2008, arts. 17 e 61 (Alesc, texto compilado; redações das LCs 662/2015,
  773/2021 e 848/2023).
- **Gasto e dívida:** LRF (LC 101/2000) arts. 19, 20, 22 e 59; Resolução do Senado 40/2001, art. 3º;
  LC 141/2012, art. 6º; CF art. 212. Números de 2025: RGF do 3º quadrimestre e RREO do 6º bimestre
  (Siconfi, Tesouro Nacional, API de dados abertos, baixados em 15/12/2026).

Valores em reais; `Rat` para não perder centavo.
-/

namespace Estados.SC

/-! ## 1. ICMS (Lei 10.297/1996, art. 19) -/

/-- Alíquota geral das operações internas: 17% (art. 19, I). -/
def geral : Rat := 17/100

/-- Os casos que a lei separa. Combustíveis não estão aqui: desde 2023 gasolina, diesel e gás pagam
um valor fixo por litro igual no país inteiro (LC 192/2022 e convênios do Confaz), e não uma
porcentagem da lei estadual. -/
inductive Produto where
  | outro                   -- tudo o que não tem regra própria: 17%
  | superfluo               -- Anexo I, Seção I: cerveja, bebidas alcoólicas, cigarro, perfume, armas
  | energiaNaoResidencial   -- sem regra própria desde que a alínea "a" do inciso II foi revogada
  | telecom                 -- idem, alínea "c" revogada
  | transportePassageiros   -- art. 19, III, c
  | consumoPopular          -- art. 19, III, d e Anexo I, Seção II (carne, leite, pão, café…)
  | restaurante             -- art. 19, III, o
  deriving DecidableEq, Repr

/-- Alíquota interna por produto (art. 19). Energia de casa tem conta própria (`energiaResidencial`). -/
def aliquota : Produto → Rat
  | .superfluo => 25/100
  | .transportePassageiros | .consumoPopular | .restaurante => 12/100
  | .outro | .energiaNaoResidencial | .telecom => geral

/-- Os 25% do supérfluo (cerveja, cigarro…) são o teto da lei; nenhuma alíquota passa disso. -/
theorem nada_passa_de_25 (p : Produto) : aliquota p ≤ 25/100 := by
  cases p <;> simp [aliquota, geral] <;> native_decide

/-- **Energia de casa (art. 19, III, a):** 12% nos primeiros 150 kWh do mês e 17% no resto. A
conta é em "kWh de imposto": o imposto em reais é esse número vezes o preço do kWh. -/
def energiaResidencial (kwh : Rat) : Rat :=
  if kwh ≤ 150 then 12/100 * kwh else 12/100 * 150 + geral * (kwh - 150)

/-- Com R$ 1 por kWh: 100 kWh pagam R$ 12; 300 kWh pagam R$ 43,50 (R$ 18 nos primeiros 150 e
R$ 25,50 no resto), e não R$ 51 como seria a 17% sobre tudo. -/
theorem exemplos_energia :
    energiaResidencial 100 = 12 ∧ energiaResidencial 300 = 87/2 := by native_decide

/-- Por faixas não há degrau: 1 kWh a mais custa entre 12% e 17% do preço dele. -/
theorem energia_sem_degrau (k : Rat) :
    12/100 ≤ energiaResidencial (k + 1) - energiaResidencial k ∧
    energiaResidencial (k + 1) - energiaResidencial k ≤ 17/100 := by
  simp only [energiaResidencial, geral]
  repeat' split
  all_goals grind

/-- **Essencialidade (LC 194/2022; STF, Tema 745):** energia, telecomunicação e transporte não podem
pagar mais que a alíquota geral. Em SC, depois de revogados os 25% da energia e da telecomunicação,
todos estão na geral ou abaixo. -/
theorem essenciais_na_geral_ou_abaixo :
    aliquota .energiaNaoResidencial ≤ geral ∧ aliquota .telecom ≤ geral ∧
    aliquota .transportePassageiros ≤ geral ∧
    ∀ k, 0 ≤ k → energiaResidencial k ≤ geral * k := by
  refine ⟨by simp [aliquota], by simp [aliquota], by simp [aliquota, geral]; native_decide, ?_⟩
  intro k hk
  simp only [energiaResidencial, geral]
  split <;> grind

/-- **Fundo de combate à pobreza:** a Lei 10.297 não cria adicional (procuramos "pobreza",
"adicional" e "fundo" no texto inteiro). Em SC o supérfluo paga 25% e pronto. -/
def adicionalPobreza : Rat := 0

/-- **Venda entre empresas a 12% (art. 19, III, n):** a mercadoria vendida a outra empresa que paga
ICMS sai a 12%, não a 17%. O estado não perde nada no fim: quem compra credita só os 12% e paga o
resto quando vende ao consumidor. O total continua 17% do preço final; o benefício só adia o
imposto. (Usa a conta do módulo `Icms`, com a alíquota "de origem" de 12%.) -/
theorem doze_entre_empresas_so_adia (p1 p2 : Rat) :
    Icms.origem (12/100) p1 + Icms.destino (12/100) geral p1 p2 = geral * p2 :=
  Icms.total_e_do_destino _ _ _ _

/-- Exemplo: o atacado vende por R$ 1.000 a 12% (R$ 120) e o mercado revende por R$ 1.500 a 17%
(R$ 255). O mercado paga R$ 135; o total é R$ 255, igual a 17% de R$ 1.500. -/
theorem exemplo_doze :
    Icms.origem (12/100) 1000 = 120 ∧ Icms.destino (12/100) geral 1000 1500 = 135 := by
  native_decide

/-- **Venda para outro estado (art. 20):** 12% para MG, PR, RJ, RS e SP; 7% para os demais e o DF.
É a regra da Resolução do Senado 22/1989 (módulo `Icms`), para quem está no Sul. -/
def interestadual (destinoSulSudesteSemES : Bool) : Rat :=
  if destinoSulSudesteSemES then 12/100 else 7/100

theorem interestadual_segue_o_senado :
    interestadual true = Icms.interestadualGeral ∧
    interestadual false = Icms.interestadualSulSudesteParaNNECO := by native_decide

/-! ## 2. IPVA (Lei 7.543/1988) -/

inductive Veiculo where
  | passeio | utilitario | motorCasa   -- art. 5º, I: 2%
  | moto                              -- duas ou três rodas: 1% (art. 5º, III)
  | carga | onibus                    -- 1% (art. 5º, III)
  | aeronave                          -- 0,5% (art. 5º, V)
  | embarcacao                        -- a lei não dá alíquota
  deriving DecidableEq, Repr

/-- Art. 5º. Locadora (inciso IV): 1% para qualquer veículo terrestre dela. -/
def aliquotaIpva (locadora : Bool) : Veiculo → Rat
  | .passeio | .utilitario | .motorCasa => if locadora then 1/100 else 2/100
  | .moto | .carga | .onibus => 1/100
  | .aeronave => 5/1000
  | .embarcacao => 0

def terrestre (v : Veiculo) : Bool := v ≠ .aeronave && v ≠ .embarcacao

/-- O imposto do ano. `idade` em anos, `cc` a cilindrada da moto, `multa` = levou multa de trânsito
no ano anterior.
- CF art. 155, § 6º, III, e (EC 137/2025): passeio e utilitário com 20 anos ou mais não pagam;
- art. 8º, V, f: veículo terrestre com 30 anos ou mais, isento;
- art. 8º, V, h e § 5º: moto até 200 cm³ isenta, **se não levou multa no ano anterior**. -/
def ipva (v : Veiculo) (locadora : Bool) (idade cc : Nat) (multa : Bool) (valor : Rat) : Rat :=
  if (v = .passeio ∨ v = .utilitario) ∧ idade ≥ 20 then 0
  else if terrestre v ∧ idade ≥ 30 then 0
  else if v = .moto ∧ cc ≤ 200 ∧ multa = false then 0
  else aliquotaIpva locadora v * valor

/-- O mesmo carro de R$ 100 mil paga R$ 2 mil em SC e R$ 4 mil em SP; numa locadora, R$ 1 mil nos
dois estados. -/
theorem metade_de_sp :
    ipva .passeio false 3 0 false 100000 = 2000 ∧
    Patrimonio.ipvaSP false .outro 3 100000 = 4000 ∧
    ipva .passeio true 3 0 false 100000 = 1000 ∧
    Patrimonio.ipvaSP true .outro 3 100000 = 1000 := by native_decide

/-- **Degrau da cilindrada:** uma moto de R$ 20 mil não paga nada com 200 cm³ e paga R$ 200 com
201 cm³. -/
theorem degrau_200_cilindradas :
    ipva .moto false 2 200 false 20000 = 0 ∧ ipva .moto false 2 201 false 20000 = 200 := by
  native_decide

/-- **A multa de trânsito cobra IPVA:** a mesma moto de 160 cm³ e R$ 15 mil não paga nada sem multa
e paga R$ 150 se o dono levou uma multa no ano anterior (art. 8º, § 5º). -/
theorem multa_vira_ipva :
    ipva .moto false 2 160 false 15000 = 0 ∧ ipva .moto false 2 160 true 15000 = 150 := by
  native_decide

/-- Com 25 anos, o carro de passeio não paga (Constituição, 20 anos) e o caminhão paga (a lei de
SC só isenta aos 30). -/
theorem vinte_e_trinta_anos :
    ipva .passeio false 25 0 false 30000 = 0 ∧ ipva .carga false 25 0 false 200000 = 2000 ∧
    ipva .carga false 30 0 false 200000 = 0 := by native_decide

/-- **Barco não paga, avião paga.** A EC 132 permite cobrar IPVA de barco e avião particulares. A
lei de SC deu alíquota ao avião (0,5%) e não ao barco: uma lancha de R$ 500 mil paga zero, um avião
do mesmo valor paga R$ 2.500. **Nossa leitura:** sem alíquota na lei, o imposto não pode ser
cobrado. -/
theorem barco_e_aviao :
    ipva .embarcacao false 3 0 false 500000 = 0 ∧ ipva .aeronave false 3 0 false 500000 = 2500 := by
  native_decide

/-- Art. 6º, § 11: para o carro usado, a base do ano não passa da base do ano anterior corrigida
pelo IPCA de 12 meses. -/
def baseUsado (tabela baseAnterior ipca : Rat) : Rat :=
  if tabela ≤ baseAnterior * (1 + ipca) then tabela else baseAnterior * (1 + ipca)

theorem base_travada_pelo_ipca (t b i : Rat) : baseUsado t b i ≤ b * (1 + i) := by
  simp only [baseUsado]; split <;> grind

/-! ## 3. ITCMD (Lei 13.136/2004) -/

/-- Art. 9º (redação atual no site da Sefaz-SC): 1% até R$ 20 mil, 3% até R$ 50 mil, 5% até R$ 150 mil,
7% acima, cada uma só na sua faixa. -/
def tabela : List (Rat × Rat) := [(20000, 1/100), (50000, 3/100), (150000, 5/100)]
def topo : Rat := 7/100

def porFaixas (b : Rat) : Rat := Patrimonio.porFaixas 0 tabela topo b

/-- O imposto de cada herdeiro ou donatário sobre o que recebe (`b`).
- Art. 10, IV: quem recebe até R$ 20 mil é isento (somando o que recebeu do mesmo doador em 12
  meses, art. 9º, parágrafo único);
- Art. 10, III: o herdeiro que recebe um único imóvel de moradia, sem ter outro imóvel, até
  R$ 200 mil, é isento (só herança desde 2025; doação só até 31/12/2024). -/
def itcmd (imovelUnicoMoradia : Bool) (b : Rat) : Rat :=
  if b ≤ 20000 then 0
  else if imovelUnicoMoradia ∧ b ≤ 200000 then 0
  else porFaixas b

/-- **SC já cumpre a progressividade da EC 132** e respeita o teto de 8% do Senado: a tabela tem
quatro faixas crescentes, todas até 8%. -/
theorem tabela_valida : Patrimonio.Valida (8/100) 0 tabela ∧ topo ≤ 8/100 := by
  simp only [Patrimonio.Valida, tabela, topo]; native_decide

theorem nunca_passa_de_8 (b : Rat) : porFaixas b ≤ 8/100 * max 0 (b - 0) :=
  Patrimonio.respeita_teto _ _ _ _ _ tabela_valida.1 (by simp [topo]; native_decide) tabela_valida.2

/-- **Degrau da isenção de R$ 20 mil:** quem herda R$ 20.000 não paga; quem herda R$ 20.001 paga
R$ 200,03 (a isenção some e a tabela vale desde o primeiro real). -/
theorem degrau_20_mil : itcmd false 20000 = 0 ∧ itcmd false 20001 = 20003/100 := by native_decide

/-- **Degrau do imóvel único:** o herdeiro de uma casa de R$ 200 mil não paga; se a casa vale
R$ 200.001, paga R$ 9.600,07. Um real a mais de casa custa quase R$ 10 mil. -/
theorem degrau_imovel_unico :
    itcmd true 200000 = 0 ∧ itcmd true 200001 = 960007/100 := by native_decide

/-- Uma herança de R$ 1 milhão para um herdeiro: R$ 65.600 em SC (6,56%) e R$ 40 mil em SP (4%). -/
theorem um_milhao : itcmd false 1000000 = 65600 ∧ Patrimonio.itcmdSP 1000000 = 40000 := by
  native_decide

/-- **A janela de 12 meses (art. 9º, parágrafo único):** duas doações de R$ 150 mil dentro de 12
meses somam e pagam R$ 16.600; com 13 meses entre elas, cada uma é calculada sozinha e as duas pagam
R$ 12.200. Esperar um mês economiza R$ 4.400. **Nossa leitura:** a LC 227/2026, art. 155, manda
somar doações sucessivas; não conferimos se ela fixa uma janela diferente de 12 meses. -/
theorem janela_de_12_meses :
    (Patrimonio.pagamentos (itcmd false) 0 [150000, 150000]).sum = 16600 ∧
    itcmd false 150000 + itcmd false 150000 = 12200 := by native_decide

/-! ## 4. Previdência dos servidores (LC 412/2008, art. 17) -/

/-- Art. 17, I (LC 773/2021): 14% sobre o salário de contribuição, alíquota única. -/
def aliquotaServidor : Rat := 14/100

/-- Quem entrou antes da previdência complementar paga sobre o salário inteiro. -/
def ativo (s : Rat) : Rat := aliquotaServidor * s

/-- Art. 17, § 7º: quem entrou depois da previdência complementar paga só até o teto do INSS. -/
def ativoNovo (s : Rat) : Rat := aliquotaServidor * Inss.ateTeto s

/-- Art. 17, § 2º, III (LC 848/2023): em 2026 o aposentado e o pensionista pagam 14% só sobre o que
passa de **3 salários mínimos** (R$ 4.863). Art. 61: com doença grave, só sobre o que passa do teto
do INSS. -/
def limiteAposentado : Rat := 3 * Inss.minimo

def aposentado (doencaGrave : Bool) (s : Rat) : Rat :=
  let piso := if doencaGrave then Inss.teto else limiteAposentado
  if s ≤ piso then 0 else aliquotaServidor * (s - piso)

theorem tres_minimos : limiteAposentado = 4863 := by native_decide

/-- Aposentado com R$ 6 mil: R$ 159,18 em SC; zero na União (que só cobra acima do teto do INSS). -/
theorem aposentado_6_mil :
    aposentado false 6000 = 15918/100 ∧ Rpps.aposentado 6000 = 0 := by native_decide

/-- A Constituição (art. 149, § 1º-A) deixa o estado com déficit cobrar acima de 1 salário mínimo. SC
cobra acima de 3: nunca mais que o máximo permitido com a mesma alíquota. -/
theorem dentro_do_permitido (s : Rat) :
    aposentado false s ≤ Rpps.aposentadoComDeficit aliquotaServidor s := by
  simp only [aposentado, Rpps.aposentadoComDeficit, limiteAposentado, aliquotaServidor,
    Inss.minimo]
  repeat' split
  all_goals grind

/-- **Alíquota única contra a tabela da União.** Abaixo de R$ 21.245,97 o servidor de SC paga mais
que um servidor da União com o mesmo salário; acima disso, paga menos. Os dois empatam exatamente
nesse valor. -/
def empate : Rat := 10622987 / 500

theorem empate_exato : Rpps.faixas empate = ativo empate := by native_decide

theorem sc_paga_mais_abaixo (s : Rat) (h0 : 0 < s) (h : s < empate) : Rpps.faixas s < ativo s := by
  simp only [Rpps.faixas, Inss.faixas, Inss.descontoMaximo, Inss.minimo, Inss.fim2, Inss.fim3,
    Inss.teto, Rpps.fim5, Rpps.fim6, Rpps.fim7, ativo, aliquotaServidor, empate] at *
  repeat' split
  all_goals grind

theorem sc_paga_menos_acima (s : Rat) (h : empate < s) : ativo s < Rpps.faixas s := by
  simp only [Rpps.faixas, Inss.faixas, Inss.descontoMaximo, Inss.minimo, Inss.fim2, Inss.fim3,
    Inss.teto, Rpps.fim5, Rpps.fim6, Rpps.fim7, ativo, aliquotaServidor, empate] at *
  repeat' split
  all_goals grind

/-- Exemplos: com R$ 5 mil, R$ 700 em SC e R$ 501,51 na União; no teto do serviço público
(R$ 46.366,19), R$ 6.491,27 em SC e R$ 7.552,71 na União. -/
theorem exemplos_ativo :
    ativo 5000 = 700 ∧ Rpps.faixas 5000 = 626893/1250 ∧
    ativo Rpps.tetoConstitucional = 64912666/10000 ∧
    Rpps.faixas Rpps.tetoConstitucional = 604217/80 := by native_decide

/-- **O piso da EC 103 (art. 9º, § 4º).** Com déficit, o estado não pode cobrar menos que a União.
Pela leitura do módulo `Rpps` (comparar com os 14% retos), SC está exatamente no piso. Mas quem
ganha mais de R$ 21.245,97 paga menos em SC do que pagaria na União (teorema acima): pela leitura
"salário a salário", SC fica abaixo do piso nessa faixa. **Nossa leitura:** a emenda não diz qual
comparação vale. -/
theorem no_piso_pela_aliquota : aliquotaServidor = Rpps.pisoDoEnte true := by native_decide

/-- Art. 17, II e IV: o estado paga o dobro (28%) pelo servidor do Fundo Financeiro e o mesmo (14%)
pelo do SC Futuro. Os dois cabem na regra de 1 a 2 vezes da Lei 9.717. -/
theorem patronal_valido (s : Rat) (hs : 0 ≤ s) :
    Rpps.parteDoEnteValida (ativo s) (2 * ativo s) ∧ Rpps.parteDoEnteValida (ativo s) (ativo s) := by
  simp only [Rpps.parteDoEnteValida, ativo, aliquotaServidor]
  constructor <;> constructor <;> grind

/-! ## 5. Gasto e dívida: as regras e os números de 2025 -/

/-- Os números do relatório fiscal de um ano, em reais. -/
structure Ano where
  rcl : Rat            -- receita corrente líquida ajustada (para pessoal)
  pessoalExecutivo : Rat
  rclDivida : Rat      -- receita corrente líquida ajustada (para dívida)
  dcl : Rat            -- dívida consolidada líquida
  saudePct : Rat       -- % aplicado em saúde (RREO, Anexo 14)
  educacaoPct : Rat    -- % aplicado em educação (manutenção e desenvolvimento do ensino)
  primario : Rat       -- resultado primário (sem RPPS)

/-- LRF art. 20, II, c: o Executivo estadual pode gastar com pessoal até 49% da receita corrente
líquida; prudencial a 95% (art. 22) e alerta a 90% (art. 59, § 1º, II). -/
def limiteExecutivo : Rat := 49/100
/-- Resolução do Senado 40/2001, art. 3º, I: dívida consolidada líquida até 2 vezes a receita. -/
def limiteDivida : Rat := 2
/-- LC 141/2012, art. 6º (saúde, 12%) e CF art. 212 (educação, 25%), em %. -/
def minSaude : Rat := 12
def minEducacao : Rat := 25

def cumpre (a : Ano) : Prop :=
  a.pessoalExecutivo ≤ 90/100 * (limiteExecutivo * a.rcl) ∧ a.dcl ≤ limiteDivida * a.rclDivida ∧
  minSaude ≤ a.saudePct ∧ minEducacao ≤ a.educacaoPct

instance (a : Ano) : Decidable (cumpre a) := by unfold cumpre; infer_instance

/-- SC em 2025 (RGF do 3º quadrimestre e RREO do 6º bimestre, Siconfi). -/
def ano2025 : Ano where
  rcl := 50791492656.54
  pessoalExecutivo := 19664563400.03
  rclDivida := 50914789959.54
  dcl := 11876883635.50
  saudePct := 16.19
  educacaoPct := 26.71
  primario := 107290752.53

/-- **SC cumpre tudo em 2025**, e com folga: o pessoal do Executivo está abaixo até do limite de
alerta; a dívida líquida é 23% da receita (o limite é 200%); saúde 16,19% e educação 26,71%. -/
theorem cumpre_2025 : cumpre ano2025 := by native_decide

/-- O pessoal do Executivo foi 38,7% da receita, abaixo do alerta (44,1%). -/
theorem pessoal_2025 :
    ano2025.pessoalExecutivo / ano2025.rcl < 39/100 ∧ 38/100 < ano2025.pessoalExecutivo / ano2025.rcl := by
  native_decide

/-- A dívida líquida ficou entre 23% e 24% da receita, menos de um oitavo do limite. -/
theorem divida_2025 :
    23/100 < ano2025.dcl / ano2025.rclDivida ∧ ano2025.dcl / ano2025.rclDivida < 24/100 := by
  native_decide

end Estados.SC
