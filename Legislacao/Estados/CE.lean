import Legislacao.Estados.PE

/-!
# Ceará: ICMS (com o ICMS educacional), IPVA, ITCD, previdência, pessoal e dívida

Textos lidos em 15/12/2026 (detalhes e links em `estados/CE.md`):

- **ICMS:** Lei 12.670/1996, art. 44 (texto do BELT, o banco de leis da Assembleia, com o riscado
  tirado); Lei 18.305/2023 do Ceará (página do Diário Oficial de 15/2/2023 no processo da
  Assembleia), que põe a alíquota geral em 20% e muda o art. 1º da Lei 18.154/2022 (combustível,
  energia e comunicação a 20%). **O texto consolidado do BELT ainda mostra 17%**: não foi
  atualizado.
- **Cota do ICMS das cidades:** Lei 12.612/1996 com a Lei 14.023/2007 (IPECE, cópia do Diário
  Oficial); Lei 17.540/2021 (BELT); "Notas Explicativas" do IPECE de setembro de 2026.
- **IPVA:** Lei 12.023/1992, arts. 4º e 6º (BELT, última modificação em 2017).
- **ITCD:** Lei 20.075, de 21/12/2026 (Diário Oficial de 22/12/2026), arts. 3º, 9º, 25, 26, 70 e 71,
  em vigor desde 1º/1/2027, lida em 31/12/2026 no LegisWeb; e a lei que ela revogou, a Lei
  15.812/2015, arts. 8º, 16 e 17 (BELT). Ufirce de 2026: R$ 6,29872 (IN Sefaz 152/2025).
- **Previdência:** LC 12/1999, art. 5º, na redação da LC 167/2016 (coletânea oficial da Assembleia,
  "Leis Complementares, Volume V"); LC 210/2019, art. 3º (BELT). **O BELT ainda mostra 11%.**
- **Anistia:** Lei 19.915/2026, art. 2º (BELT).
- **Dados:** Siconfi, RGF do 3º quadrimestre e RREO Anexo 14 de 2024 e 2025.
-/

namespace Estados.CE

/-! ## 1. ICMS -/

/-- Art. 44, I, "c", na redação da Lei 18.305/2023: 20% desde 1º/1/2024. -/
def geral : Rat := 20 / 100

inductive Produto where
  | geral | energia | telecom | combustivel
  | bebidaAlcoolica | cigarro | armas  -- art. 44, I, "a" (25%) + 3 pontos do FECOP (§ 5º, II)
  | joia                               -- art. 44, I, "a": 25%, sem adicional
  | barco                              -- art. 44, I, "b": 28% (barcos, jet-skis, drones, rodas esportivas)
  deriving DecidableEq, Repr

/-- O art. 44 da Lei 12.670 **como está escrito**: energia e gasolina em 25% (alínea "a"),
comunicação em 28% (II, "a"). -/
def aliquotaTexto : Produto → Rat
  | .geral => geral
  | .energia | .combustivel => 25 / 100
  | .telecom => 28 / 100
  | .bebidaAlcoolica | .cigarro | .armas => 28 / 100
  | .joia => 25 / 100
  | .barco => 28 / 100

/-- A Lei 18.154/2022, art. 1º (redação da Lei 18.305/2023): combustível, energia e comunicação
pagam a alíquota geral, 20%, "nos termos" da LC 194. -/
def aliquota (p : Produto) : Rat :=
  if p = .energia ∨ p = .telecom ∨ p = .combustivel then geral else aliquotaTexto p

def essencial (p : Produto) : Bool := p = .energia ∨ p = .telecom ∨ p = .combustivel

/-- **Provado:** com a Lei 18.154, o Ceará cumpre o teto da essencialidade (LC 194; STF, Tema
745). -/
theorem essencial_na_geral : ∀ p, essencial p = true → aliquota p = geral := by
  intro p h; cases p <;> simp_all [essencial, aliquota]

/-- **Achado:** o art. 44 da Lei 12.670 nunca foi reescrito. Lido sozinho, ele cobraria 25% da
conta de luz e 28% do telefone, acima da geral, o que a LC 194 proíbe. A regra certa está numa lei
à parte (18.154), e o texto consolidado da Assembleia não avisa. Numa conta de luz de R$ 200, a
diferença é de R$ 10. -/
theorem texto_velho_furaria_a_lc194 :
    aliquotaTexto .energia > geral ∧ aliquotaTexto .telecom > geral ∧
    (aliquotaTexto .energia - aliquota .energia) * 200 = 10 := by native_decide

/-- As mais altas: 28% (bebida, cigarro, arma, barco). Nenhuma passa de 28%. -/
theorem maior_aliquota : ∀ p, aliquota p ≤ 28 / 100 := by
  intro p; cases p <;> native_decide

/-- Pernambuco cobra 29% do cigarro e 27% da bebida; o Ceará, 28% dos dois. A geral é 20,5% no
Recife e 20% em Fortaleza. -/
theorem ce_e_pe :
    aliquota .cigarro < PE.aliquota .cigarro ∧ aliquota .bebidaAlcoolica > PE.aliquota .bebidaAlcoolica ∧
    geral < PE.geral := by native_decide

/-! ## 2. O ICMS educacional: como as cidades dividem a sua parte

Constituição, art. 158, IV e § 1º (EC 108/2020): 25% do ICMS é das cidades; dessa parte, pelo
menos 65% pelo valor adicionado (a economia da cidade) e até 35% pela lei estadual, com pelo menos
10 pontos "com base em indicadores de melhoria nos resultados de aprendizagem". -/

/-- A participação de uma cidade em cada indicador (fração do total do estado). -/
structure Cidade where
  vaf : Rat  -- valor adicionado fiscal
  iqe : Rat  -- índice de qualidade da educação (aprovação e notas do 2º e 5º ano)
  iqs : Rat  -- saúde (mortalidade infantil)
  iqm : Rat  -- meio ambiente

/-- **O órgão diz** (IPECE, notas de 2026, com base nas Leis 12.612, 14.023 e 17.320): 65% pelo
valor adicionado, 18% pela educação, 15% pela saúde, 2% pelo meio ambiente. -/
def indice (c : Cidade) : Rat := 65/100 * c.vaf + 18/100 * c.iqe + 15/100 * c.iqs + 2/100 * c.iqm

/-- **A lei de 2007 diz** (Lei 14.023, art. 1º): 18% educação, 5% saúde, 2% meio ambiente; o resto
(75%) pelo valor adicionado. -/
def indice2007 (c : Cidade) : Rat := 75/100 * c.vaf + 18/100 * c.iqe + 5/100 * c.iqs + 2/100 * c.iqm

/-- **Provado:** os pesos somam 100% e cumprem a Constituição (65% ou mais pela economia; 10
pontos ou mais pela educação). -/
theorem cumpre_a_constituicao :
    (65 + 18 + 15 + 2 : Rat) = 100 ∧ (65 : Rat) ≥ 65 ∧ (18 : Rat) ≥ 10 ∧ (75 + 18 + 5 + 2 : Rat) = 100 := by
  native_decide

def soma (f : Cidade → Rat) (cs : List Cidade) : Rat := (cs.map f).sum

theorem soma_indice (cs : List Cidade) :
    soma indice cs = 65/100 * soma Cidade.vaf cs + 18/100 * soma Cidade.iqe cs
      + 15/100 * soma Cidade.iqs cs + 2/100 * soma Cidade.iqm cs := by
  induction cs with
  | nil => simp [soma]; grind
  | cons c cs ih => simp only [soma, List.map_cons, List.sum_cons] at *; rw [ih]; simp only [indice]; grind

/-- **Provado: nada some no caminho.** Se cada indicador reparte 100% entre as cidades, o índice
final também reparte exatamente 100%, para qualquer número de cidades. -/
theorem nada_some (cs : List Cidade) (h1 : soma Cidade.vaf cs = 1) (h2 : soma Cidade.iqe cs = 1)
    (h3 : soma Cidade.iqs cs = 1) (h4 : soma Cidade.iqm cs = 1) : soma indice cs = 1 := by
  rw [soma_indice, h1, h2, h3, h4]; grind

/-- Em dinheiro: de cada R$ 100 de ICMS, R$ 25 são das cidades, e R$ 4,50 desses são divididos
pela nota da educação. -/
theorem quatro_e_cinquenta : (100 : Rat) * 25/100 * 18/100 = 45/10 := by native_decide

/-- Uma cidade com 0,5% de tudo que dobra a sua parte na nota da educação (para 1%) sobe o índice
em 0,09 ponto: num bolo de R$ 1 bilhão para as cidades, R$ 900 mil a mais por ano. -/
theorem vale_a_pena_ensinar :
    let a : Cidade := ⟨5/1000, 5/1000, 5/1000, 5/1000⟩
    let b : Cidade := ⟨5/1000, 1/100, 5/1000, 5/1000⟩
    (indice b - indice a) * 1000000000 = 900000 := by native_decide

/-- Desde 2020 a saúde pesa 15 em vez de 5, e a economia 65 em vez de 75: a parte do bolo repartida
por resultado subiu de 25% para 35%. -/
theorem por_resultado_subiu : (18 + 15 + 2 : Rat) - (18 + 5 + 2) = 10 := by native_decide

/-! ## 3. IPVA (Lei 12.023/1992, art. 6º) -/

inductive Veiculo where
  | onibus | caminhao                 -- I: 1%
  | aeronave                          -- II: 2,5%
  | moto (cilindrada : Nat)           -- III: 2% até 125 cc; 3% até 300; 3,5% acima
  | carro (cv : Nat)                  -- IV: 2,5% até 100 cv; 3% até 180; 3,5% acima
  | barco                             -- IV-A: 3,5%
  | outro                             -- V: 2,5%
  deriving DecidableEq, Repr

def aliquotaIpva : Veiculo → Rat
  | .onibus | .caminhao => 1 / 100
  | .aeronave | .outro => 25 / 1000
  | .moto cc => if cc ≤ 125 then 2 / 100 else if cc ≤ 300 then 3 / 100 else 35 / 1000
  | .carro cv => if cv ≤ 100 then 25 / 1000 else if cv ≤ 180 then 3 / 100 else 35 / 1000
  | .barco => 35 / 1000

def rodoviario : Veiculo → Bool
  | .aeronave | .barco => false
  | _ => true

/-- Art. 4º, VIII: rodoviário com mais de 15 anos não paga. § 3º do art. 6º: locadora paga 1%.
Art. 4º, IX: elétrico não paga (texto do BELT; ver as notas). -/
def ipva (locadora eletrico : Bool) (t : Veiculo) (v : Rat) (idade : Nat) : Rat :=
  if eletrico ∨ (rodoviario t ∧ idade > 15) then 0
  else if locadora then 1 / 100 * v else aliquotaIpva t * v

/-- **Provado:** o Ceará já cumpre a EC 137 com folga: todo veículo de rua com 20 anos ou mais (e
já com 16) não paga. -/
theorem cumpre_ec137 (loc el : Bool) (t : Veiculo) (v : Rat) (idade : Nat)
    (h : rodoviario t = true) (hi : idade ≥ 20) : ipva loc el t v idade = 0 := by
  simp [ipva, h]; grind

/-- **Degrau de potência:** o mesmo carro de R$ 100 mil paga R$ 2.500 com 100 cv e R$ 3.000 com
101 cv. Um cavalo a mais custa R$ 500 por ano. -/
theorem degrau_cv : ipva false false (.carro 100) 100000 2 = 2500 ∧
    ipva false false (.carro 101) 100000 2 = 3000 := by native_decide

/-- Na moto: 125 cc ou 126 cc, de R$ 15 mil, pagam R$ 300 ou R$ 450. -/
theorem degrau_cc : ipva false false (.moto 125) 15000 2 = 300 ∧
    ipva false false (.moto 126) 15000 2 = 450 := by native_decide

/-- A locadora paga 1%: o carro de 150 cv e R$ 100 mil paga R$ 3.000 de uma pessoa e R$ 1.000 de
uma locadora. -/
theorem locadora : ipva false false (.carro 150) 100000 2 = 3000 ∧
    ipva true false (.carro 150) 100000 2 = 1000 := by native_decide

/-- **Degrau dos 15 anos:** um carro de R$ 20 mil e 80 cv paga R$ 500 com 15 anos e nada com 16. -/
theorem degrau_quinze_anos : ipva false false (.carro 80) 20000 15 = 500 ∧
    ipva false false (.carro 80) 20000 16 = 0 := by native_decide

/-- O mesmo carro novo de R$ 100 mil e 150 cv: R$ 3.000 em Fortaleza, R$ 2.400 no Recife (2028). -/
theorem fortaleza_e_recife : ipva false false (.carro 150) 100000 1 = 3000 ∧
    PE.ipvaLei 2028 .carro 100000 1 = 2400 := by native_decide

/-! ## 4. ITCD, em Ufirces

A Lei 20.075/2026 substituiu a Lei 15.812/2015 em 1º/1/2027. As faixas e as alíquotas são as mesmas
nas duas. A nova também isenta o quinhão de até 7 mil Ufirces, ou 10 mil para quem está no CadÚnico
(art. 9º), e tira essa parte da conta, salvo na faixa de 8%: não está no modelo. -/

/-- Ufirce de 2026: R$ 6,29872. -/
def ufirce : Rat := 629872 / 100000

/-- Art. 25, I (na lei antiga, art. 16, I), herança: 2% até 10 mil Ufirces; 4% até 20 mil; 6%
até 40 mil; 8% acima. -/
def heranca (b : Rat) : Rat :=
  Patrimonio.porFaixas 0 [(10000, 2/100), (20000, 4/100), (40000, 6/100)] (8/100) b

/-- Art. 25, II, doação: 2% até 25 mil Ufirces; 4% até 150 mil; 6% até 250 mil; 8% acima. A lei antiga
(art. 16, II) dizia "até 150.000 (cem mil)" e "acima de 150.000 (cinquenta mil)"; lida pelos números,
dá as mesmas faixas. -/
def doacao (b : Rat) : Rat :=
  Patrimonio.porFaixas 0 [(25000, 2/100), (150000, 4/100), (250000, 6/100)] (8/100) b

/-- A alínea da lei antiga lida pelo extenso ("cem mil"): a faixa de 4% acabaria em 100 mil. -/
def doacaoExtenso (b : Rat) : Rat :=
  Patrimonio.porFaixas 0 [(25000, 2/100), (100000, 4/100), (250000, 6/100)] (8/100) b

/-- Faixa por faixa (art. 26; na lei antiga, art. 17), sem passar de 8%. -/
theorem heranca_ate_8 (b : Rat) : heranca b ≤ 8 / 100 * max 0 b := by
  have := Patrimonio.respeita_teto (8/100) [(10000, 2/100), (20000, 4/100), (40000, 6/100)] 0
    (8/100) b (by simp only [Patrimonio.Valida]; native_decide) (by grind) (by grind)
  simp only [heranca]; rwa [show b - 0 = b by grind] at this

theorem doacao_ate_8 (b : Rat) : doacao b ≤ 8 / 100 * max 0 b := by
  have := Patrimonio.respeita_teto (8/100) [(25000, 2/100), (150000, 4/100), (250000, 6/100)] 0
    (8/100) b (by simp only [Patrimonio.Valida]; native_decide) (by grind) (by grind)
  simp only [doacao]; rwa [show b - 0 = b by grind] at this

/-- **Até 31/12/2026, número e extenso não batiam.** Numa doação de 150 mil Ufirces (R$ 944.808), a
leitura pelos números dava 5.500 Ufirces de imposto e a pelo extenso 6.500: R$ 6.298,72 de diferença.
A Lei 20.075 escreve "150.000 (cento e cinquenta mil)" e segue os números. -/
theorem numero_contra_extenso :
    doacao 150000 = 5500 ∧ doacaoExtenso 150000 = 6500 ∧
    (doacaoExtenso 150000 - doacao 150000) * ufirce = 629872 / 100 := by native_decide

/-- **Achado: herdar custa o dobro de ganhar em vida.** Os mesmos 100 mil Ufirces (R$ 629.872)
pagam 3.500 Ufirces como doação e 6.600 como herança. -/
theorem doar_em_vida_custa_menos : doacao 100000 = 3500 ∧ heranca 100000 = 6600 := by
  native_decide

/-- **Achado (nossa leitura): o Ceará é progressivo pelo total da herança, não pelo quinhão.** A Lei
20.075/2026 (art. 26, § 1º) manda definir as alíquotas pela "soma do valor da totalidade dos bens e
direitos transmitidos", como a lei antiga já fazia. A Constituição (art. 155, § 1º, VI, desde a
EC 132) diz "em razão do valor do quinhão". Uma herança de 400 mil Ufirces (R$ 2,52 milhões) com
quatro filhos paga 30.600 Ufirces pelo total e 26.400 pelos quinhões: uns R$ 26 mil a mais. -/
theorem total_contra_quinhao :
    heranca 400000 = 30600 ∧ 4 * heranca 100000 = 26400 ∧
    (heranca 400000 - 4 * heranca 100000) * ufirce > 26000 := by native_decide

/-- Art. 3º, § 5º: as doações do mesmo doador à mesma pessoa em 12 meses são somadas, e se desconta o
que já foi pago. **Provado:** dentro de 12 meses, fatiar não muda o imposto. -/
theorem fatiar_em_doze_meses (ds : List Rat) :
    (Patrimonio.pagamentos doacao 0 ds).sum = doacao ds.sum := by
  have z : doacao 0 = 0 := by native_decide
  rw [Patrimonio.fatiar_nao_adianta, z, show (0 : Rat) + ds.sum = ds.sum by grind]
  grind

/-- Herança de R$ 1 milhão, um herdeiro: R$ 71.181,79 no Ceará, R$ 45.400 em
Pernambuco. O Ceará chega a 8% em R$ 252 mil; Pernambuco, em R$ 750 mil. -/
theorem um_milhao :
    ufirce * heranca (1000000 / ufirce) = 71181792 / 1000 ∧
    PE.itcmd 1000000 = 45400 ∧ 40000 * ufirce < 252000 := by native_decide

/-! ## 5. Previdência dos servidores -/

/-- LC 12/1999, art. 5º, § 1º, redação da LC 167/2016: 12% em 2017, 13% em 2018, 14% desde 2019,
sobre a remuneração inteira. -/
def aliquotaServidor (ano : Nat) : Rat :=
  if ano ≤ 2016 then 11/100 else if ano = 2017 then 12/100 else if ano = 2018 then 13/100 else 14/100

def servidor (ano : Nat) (s : Rat) : Rat := aliquotaServidor ano * s

/-- Salário mínimo de 2026 (módulo `Inss`): R$ 1.621. -/
def doisMinimos : Rat := 2 * Inss.minimo

/-- Aposentado: a LC 167 diz 14% sobre o que passa do teto do INSS; a LC 210/2019 (art. 3º,
parágrafo único), mais nova, usa o art. 149, § 1º-A, e cobra sobre o que passa de **dois salários
mínimos**. Seguimos a mais nova. -/
def aposentado (b : Rat) : Rat := 14/100 * max 0 (b - doisMinimos)
def aposentadoLc167 (b : Rat) : Rat := 14/100 * max 0 (b - Inss.teto)

/-- § 3º: a "alíquota especial" (a parte do Estado) é 28%, o dobro da do servidor. -/
theorem estado_paga_o_dobro : Rpps.parteDoEnteValida (14/100) (28/100) := by
  simp only [Rpps.parteDoEnteValida]; native_decide

/-- Aposentado de R$ 5 mil: R$ 246,12 no Ceará; R$ 0 na União. Com R$ 3 mil, não paga. -/
theorem aposentado_de_cinco_mil :
    aposentado 5000 = 24612 / 100 ∧ Rpps.aposentado 5000 = 0 ∧ aposentado 3000 = 0 := by
  native_decide

/-- As duas leis dão valores diferentes: no teto do INSS (R$ 8.475,55), R$ 732,70 pela LC 210 e
nada pela LC 167. -/
theorem duas_leis :
    aposentado Inss.teto = 7326970 / 10000 ∧ aposentadoLc167 Inss.teto = 0 := by native_decide

/-- O piso da EC 103: o Ceará tem déficit (R$ 1,4 bilhão em 2025), então não pode cobrar menos
que a União (14%). Cumpre. E de 2016 para 2019 subiu 3 pontos: R$ 300 por mês em R$ 10 mil. -/
theorem piso_e_aumento :
    aliquotaServidor 2026 ≥ Rpps.pisoDoEnte true ∧
    servidor 2019 10000 - servidor 2016 10000 = 300 := by native_decide

/-- **Reta × tabela da União:** a alíquota é a mesma (14%) para todo salário. A União usa faixas que
sobem até 22%. Até uns R$ 21 mil o servidor do Ceará paga mais que o federal; acima de uns R$ 21,2
mil, paga menos: em R$ 30 mil, R$ 4.200 contra R$ 4.443,14. A EC 103 (art. 9º, § 4º) proíbe "alíquota
inferior à da contribuição dos servidores da União" a quem tem déficit, e o Ceará cumpre: pela
Portaria MTP 1.467/2022, alíquota única de 14% basta (`Rpps.pisoDoEnte`). Pernambuco faz o mesmo. -/
theorem reta_contra_faixas :
    servidor 2026 21000 > Rpps.faixas 21000 ∧ servidor 2026 22000 < Rpps.faixas 22000 ∧
    Rpps.faixas 30000 - servidor 2026 30000 = 607841 / 2500 := by native_decide

/-! ## 6. Anistia de juros e multas (Lei 19.915/2026, art. 2º, § 2º) -/

/-- Quem paga em dia paga o imposto; quem atrasa paga imposto, multa e juros. Com a anistia, à
vista, multa e juros caem 100%; em até 3 parcelas, 90%. -/
def emDia (imposto : Rat) : Rat := imposto
def comAnistia (desconto imposto multa juros : Rat) : Rat :=
  imposto + (1 - desconto) * (multa + juros)

/-- **Provado:** com o desconto de 100%, quem atrasou paga o mesmo que quem pagou em dia, sem
juros: o atraso virou empréstimo de graça. A Lei 19.915/2026 é o terceiro programa desde 2023
(Leis 18.615/2023 e 19.482/2025). O FECOP fica de fora (§ 7º). -/
theorem atrasar_saiu_de_graca (imposto multa juros : Rat) :
    comAnistia 1 imposto multa juros = emDia imposto := by
  simp only [comAnistia, emDia]; grind

/-! ## 7. Pessoal, dívida, saúde e educação: os números de 2025 (Siconfi) -/

def dtp2025 : Rat := 1612911399178 / 100
def rclPessoal2025 : Rat := 3941479967681 / 100
def dcl2025 : Rat := 1196857370441 / 100
def rclDivida2025 : Rat := 3956557660451 / 100
def educacao2025 : Rat := 881872219266 / 100

/-- **Provado:** pessoal do Executivo a 40,9% da receita (limite 49%, alerta 44,1%). -/
theorem pessoal_2025 :
    dtp2025 < 90 / 100 * (49 / 100 * rclPessoal2025) ∧ dtp2025 > 40 / 100 * rclPessoal2025 := by
  native_decide

/-- **Provado:** dívida líquida de 30% da receita, longe dos 200%. -/
theorem divida_2025 : dcl2025 < 31 / 100 * rclDivida2025 := by native_decide

/-- Educação: 25,17% declarados (mínimo 25%), folga entre R$ 57 e R$ 62 milhões. Saúde: 16,09%
(mínimo 12%). -/
theorem folga_educacao :
    PE.folga educacao2025 (25165 / 1000) > 57000000 ∧ PE.folga educacao2025 (25175 / 1000) < 62000000 := by
  native_decide

/-- **Achado: uma conta que não fecha no relatório de 2024.** No RREO Anexo 14 de 2024, a meta de
resultado primário era −R$ 634.143.000 e o resultado foi +R$ 22.050.879,16. O relatório diz
"−0,03" na coluna "% em Relação à Meta"; a conta dá −3,48%. Os outros anos e Pernambuco usam
percentual (ex.: 46,84 em 2025). Parece a razão sem multiplicar por 100. -/
theorem percentual_de_2024 :
    let r : Rat := 2205087916 / 100
    let alvo : Rat := -634143000
    r / alvo * 100 < -347 / 100 ∧ r / alvo * 100 > -348 / 100 := by native_decide

end Estados.CE
