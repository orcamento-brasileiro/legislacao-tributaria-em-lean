import Legislacao.Rpps
import Legislacao.Patrimonio

/-!
# Bahia: ICMS, IPVA, ITD (herança e doação), previdência dos servidores, gasto e dívida

Textos lidos em 15/12/2026 (detalhes e links em `estados/BA.md`):

- **ICMS:** Lei 7.014/1996, arts. 15, 16 e 16-A (Fundo Estadual de Combate e Erradicação da
  Pobreza), no texto "com notas" da Sefaz-BA (alterações até a Lei 14.971/2024), e a nota do
  Decreto 21.796/2022 sobre combustíveis. ADCT art. 82, § 1º; CTN art. 18-A (LC 194/2022).
- **IPVA:** Lei 6.348/1991, arts. 4º (isenções) e 6º (alíquotas), Legisla Bahia.
- **ITD:** Lei 4.826/1989, arts. 4º (isenções) e 9º (alíquotas, na redação da Lei 14.802/2024),
  Legisla Bahia. LC 227/2026, arts. 155 e 156 (Planalto).
- **Previdência:** Lei 11.357/2009, arts. 67 (14%, Lei 14.031/2018; 15% acima de R$ 15 mil, Lei
  14.250/2020), 68 (28% do Estado) e 69 (aposentado acima de 3 mínimos), Legisla Bahia. STF, ADI
  6122 (manteve os 14%).
- **Gasto e dívida:** LRF arts. 19, 20 (com o § 4º: estado com Tribunal de Contas dos Municípios),
  22 e 59; LC 141, art. 6º; CF art. 212.
- **Dados:** RGF do 3º quadrimestre de 2025 (Anexos 1 e 2, Executivo) e RREO do 6º bimestre de
  2025 (Anexo 14), API do Siconfi, baixados em 15/12/2026.
-/

namespace Estados.BA

/-! ## 1. ICMS -/

/-- Alíquota geral: 20,5% desde 07/02/2024 (art. 15, I, Lei 14.629/2023). Era 18% até 2023 e
19% de março de 2023 a fevereiro de 2024. -/
def geral : Rat := 205/1000

inductive Produto
  | outro            -- 20,5%
  | energia          -- art. 15, I, g (desde 2024): 20,5%
  | telecom          -- art. 15, I, h (desde 2024): 20,5%
  | gasolina         -- art. 16, VI: 28%
  | diesel           -- art. 16, II, e: 25% (diesel e etanol anidro)
  | etanolHidratado  -- 20,5% + adicional (art. 16-A, parágrafo único, I)
  | bebidaAlcoolica  -- art. 16, II, b: 25% (inclui cerveja desde 2014)
  | refrigerante     -- 20,5% + adicional
  | cigarro          -- art. 16, VII: 28%
  | arma             -- art. 16, IV: 38%
  | arrozFeijao      -- art. 16, I, a: 7%
  | carro            -- art. 16, III, b: 12%
  deriving DecidableEq, Repr

open Produto

/-- A alíquota da lei, sem o adicional. -/
def aliquotaLei : Produto → Rat
  | gasolina => 28/100
  | diesel => 25/100
  | bebidaAlcoolica => 25/100
  | cigarro => 28/100
  | arma => 38/100
  | arrozFeijao => 7/100
  | carro => 12/100
  | _ => 205/1000

/-- Art. 16-A: mais 2 pontos para o fundo de pobreza nos produtos dos incisos II, IV, V e VII do
art. 16 e, pelo parágrafo único, I, no etanol hidratado, cosméticos, isotônicos, energéticos,
refrigerantes, cervejas e chopes. -/
def temFundo : Produto → Bool
  | diesel | etanolHidratado | bebidaAlcoolica | refrigerante | cigarro | arma => true
  | _ => false

def aliquotaTotal (p : Produto) : Rat := aliquotaLei p + if temFundo p then 2/100 else 0

/-- CTN art. 18-A: combustível, energia e comunicação são essenciais: não podem passar da geral. -/
def essencial : Produto → Bool
  | energia | telecom | gasolina | diesel | etanolHidratado => true
  | _ => false

/-- Luz e telefone já estão na geral desde 2024: a lei baiana foi corrigida (a de Minas não). -/
theorem luz_e_telefone_na_geral : aliquotaTotal energia = geral ∧ aliquotaTotal telecom = geral := by
  native_decide

/-- Pela letra da lei, três combustíveis ficam acima da geral: gasolina 28%, diesel 27% (25% mais
o fundo) e etanol hidratado 22,5%. -/
theorem combustiveis_acima_pela_letra :
    aliquotaTotal gasolina = 28/100 ∧ aliquotaTotal diesel = 27/100 ∧
    aliquotaTotal etanolHidratado = 225/1000 ∧
    [gasolina, diesel, etanolHidratado].all (fun p => essencial p && decide (aliquotaTotal p > geral)) = true := by
  native_decide

/-- **O órgão diz** (Decreto 21.796/2022, art. 2º, citado em nota pela Sefaz): por acordo no STF
(ADI 7191, ADPF 984), as operações com combustíveis pagam a alíquota do art. 15, I. O decreto
troca a **alíquota**; o adicional do art. 16-A é outro artigo e soma pontos "às alíquotas" do
art. 15, I. -/
def aliquotaComDecreto (p : Produto) : Rat :=
  (if p = gasolina ∨ p = diesel then geral else aliquotaLei p) + if temFundo p then 2/100 else 0

/-- **Achado.** Mesmo com o decreto, pela letra, o etanol hidratado paga 22,5%: dois pontos acima
da geral. O adicional do fundo só pode valer sobre "produtos e serviços supérfluos" (ADCT art. 82,
§ 1º) e a LC 194 diz que combustível "não pode ser tratado como supérfluo". **Nossa leitura:** o
adicional no etanol (e no diesel) contraria as duas regras. Não conferimos o regulamento nem o que
a Sefaz cobra na prática (o etanol e o diesel podem estar em outro regime). -/
theorem etanol_acima_mesmo_com_decreto :
    aliquotaComDecreto etanolHidratado = 225/1000 ∧ aliquotaComDecreto etanolHidratado > geral ∧
    aliquotaComDecreto gasolina = geral := by native_decide

/-- O caput do art. 16-A ainda manda somar o adicional nos produtos do **inciso V** do art. 16, que
a Lei 14.629/2023 revogou (era o telefone a 26%). Lei citando inciso revogado. -/
def incisosDoFundo : List Nat := [2, 4, 5, 7]
def incisosRevogadosDoArt16 : List Nat := [5]

theorem cita_inciso_revogado :
    incisosDoFundo.filter (fun i => incisosRevogadosDoArt16.contains i) = [5] := by decide

/-- A cidade fica com 25% do ICMS, mas não do adicional (ADCT art. 82, § 1º). Numa garrafa de
bebida de R$ 100: o estado arrecada R$ 27, a cidade recebe R$ 6,25, não R$ 6,75. -/
def cotaCidade (p : Produto) (preco : Rat) : Rat := 1/4 * (aliquotaLei p * preco)

theorem bebida_cidade : aliquotaTotal bebidaAlcoolica * 100 = 27 ∧
    cotaCidade bebidaAlcoolica 100 = 25/4 := by native_decide

/-- Arma: 38% + 2% = 40% por dentro, que são 66,7% sobre o preço sem imposto. -/
theorem arma_por_fora : aliquotaTotal arma / (1 - aliquotaTotal arma) = 2/3 := by native_decide

/-! ## 2. IPVA (Lei 6.348/1991) -/

inductive Veiculo
  | carro             -- art. 6º, I, b: 2,5%
  | carroDiesel       -- art. 6º, I, a: 3%
  | eletrico          -- art. 4º, XIII e art. 6º, I, c: isento até R$ 300 mil; 2,5% acima
  | motoOnibusCaminhao -- art. 6º, II: 1%
  | barcoAviao        -- art. 6º, III: 1,5%
  | carroLocadora     -- art. 6º, § 2º: 1%
  deriving DecidableEq, Repr

def aliquotaIpva : Veiculo → Rat
  | .carro => 25/1000
  | .carroDiesel => 3/100
  | .eletrico => 25/1000
  | .motoOnibusCaminhao => 1/100
  | .barcoAviao => 15/1000
  | .carroLocadora => 1/100

def terrestre (v : Veiculo) : Bool := v != .barcoAviao

/-- Art. 4º, XI: veículo terrestre "com mais de 15 anos de fabricação" não paga (a Constituição
só exige 20 anos, e só para carro; a Bahia vai além e inclui ônibus e caminhão). -/
def ipva (v : Veiculo) (valor : Rat) (idade : Nat) : Rat :=
  if terrestre v ∧ idade > 15 then 0
  else if v = .eletrico ∧ valor ≤ 300000 then 0
  else aliquotaIpva v * valor

/-- **Degrau.** Elétrico de R$ 300 mil não paga nada; de R$ 300.000,01, paga R$ 7.500. -/
theorem degrau_eletrico : ipva .eletrico 300000 0 = 0 ∧
    ipva .eletrico (30000001/100) 0 = 30000001/4000 := by native_decide

/-- **Degrau de idade.** Carro de R$ 20 mil paga R$ 500 com 15 anos e nada com 16. -/
theorem degrau_15_anos : ipva .carro 20000 15 = 500 ∧ ipva .carro 20000 16 = 0 := by native_decide

/-- Avião ou lancha pagam 1,5%, menos que o carro (2,5%): R$ 10 milhões em avião pagam R$ 150 mil;
em carros, R$ 250 mil. Carro a diesel paga mais que a gasolina (3%). -/
theorem aviao_menos_que_carro : ipva .barcoAviao 10000000 3 = 150000 ∧
    ipva .carro 10000000 3 = 250000 ∧ ipva .carroDiesel 100000 3 = 3000 := by native_decide

/-! ## 3. ITD, o imposto de herança e doação (Lei 4.826/1989, art. 9º, Lei 14.802/2024) -/

/-- Herança, sobre o quinhão de cada herdeiro: isento até R$ 100 mil (art. 4º, V); 4% "acima de
R$ 100 mil a até R$ 200 mil"; 6% até R$ 300 mil; 8% acima. Ao pé da letra, a alíquota da faixa vale
sobre o quinhão **inteiro**. -/
def heranca (q : Rat) : Rat :=
  if q ≤ 100000 then 0 else if q ≤ 200000 then 4/100 * q
  else if q ≤ 300000 then 6/100 * q else 8/100 * q

/-- Doação: 3% até R$ 200 mil; 3,5% até R$ 300 mil; 4% acima, também sobre o valor inteiro. -/
def doacao (b : Rat) : Rat :=
  if b ≤ 200000 then 3/100 * b else if b ≤ 300000 then 35/1000 * b else 4/100 * b

/-- A LC 227/2026, art. 156, § 2º (em vigor desde 14/01/2026): cada alíquota vale só "naquilo que
a exceder" a faixa anterior, como no imposto de renda. As mesmas faixas da Bahia, lidas assim: -/
def herancaPorFaixas (q : Rat) : Rat :=
  Patrimonio.porFaixas 0 [(100000, 0), (200000, 4/100), (300000, 6/100)] (8/100) q

/-- **Degraus.** Quinhão de R$ 100 mil: zero; R$ 100.000,01: R$ 4.000. R$ 300 mil: R$ 18 mil;
R$ 300.000,01: R$ 24 mil. Por faixas, os mesmos quinhões pagariam R$ 0,0004 e R$ 10 mil. -/
theorem degraus_heranca :
    heranca 100000 = 0 ∧ heranca (10000001/100) = 10000001/2500 ∧
    heranca 300000 = 18000 ∧ heranca (30000001/100) = 30000001/1250 ∧
    herancaPorFaixas (10000001/100) = 1/2500 ∧ herancaPorFaixas 300000 = 10000 := by
  native_decide

/-- **Achado: herdar mais pode deixar menos.** Quem herda R$ 300 mil fica com R$ 282 mil; quem
herda qualquer valor entre R$ 300 mil e R$ 306.521,73 fica com menos que isso. -/
theorem herdar_mais_deixa_menos (q : Rat) (h1 : 300000 < q) (h2 : q < 7050000/23) :
    q - heranca q < 300000 - heranca 300000 := by
  simp only [heranca]
  repeat' split
  all_goals grind

/-- A lei baiana cobra mais que a leitura por faixas da LC 227 em todo quinhão acima de
R$ 100 mil. -/
theorem lei_cobra_mais_que_faixas (q : Rat) (h : 100000 < q) : herancaPorFaixas q < heranca q := by
  simp only [herancaPorFaixas, Patrimonio.porFaixas, heranca]
  repeat' split
  all_goals grind

/-- As faixas cabem no teto de 8% do Senado e a tabela é válida (vale para a leitura por faixas). -/
theorem faixas_validas : Patrimonio.Valida (8/100) 0 [(100000, 0), (200000, 4/100), (300000, 6/100)] := by
  simp only [Patrimonio.Valida]; native_decide

/-- É progressiva pelo quinhão: uma herança de R$ 1 milhão paga R$ 80 mil com um herdeiro e nada
com dez (cada um com R$ 100 mil). -/
theorem progressiva_pelo_quinhao : heranca 1000000 = 80000 ∧ 10 * heranca 100000 = 0 := by
  native_decide

/-- Art. 9º, parágrafo único: doações seguidas só somam "dentro do mesmo exercício". Doar
R$ 600 mil de uma vez paga R$ 24 mil; em três anos, R$ 200 mil por ano, paga R$ 18 mil. A LC 227
(art. 155, I) deixa o prazo para o estado; Minas usa três anos. -/
theorem fatiar_por_ano : doacao 600000 = 24000 ∧ 3 * doacao 200000 = 18000 := by native_decide

/-! ## 4. Previdência dos servidores (Lei 11.357/2009) -/

/-- Art. 67: 14%; e 15% sobre o que passa de R$ 15 mil (valor fixo na lei, sem correção). -/
def contribuicao (s : Rat) : Rat :=
  if s ≤ 15000 then 14/100 * s else 2100 + 15/100 * (s - 15000)

theorem sem_degrau (s h : Rat) (hh : 0 ≤ h) :
    14/100 * h ≤ contribuicao (s + h) - contribuicao s ∧
    contribuicao (s + h) - contribuicao s ≤ 15/100 * h := by
  simp only [contribuicao]
  repeat' split
  all_goals grind

/-- Com R$ 5 mil, o servidor baiano paga R$ 700 e o da União R$ 501,51; com R$ 40 mil, o baiano
paga R$ 5.850 e o da União R$ 6.343,14. -/
theorem exemplos_contra_uniao :
    contribuicao 5000 = 700 ∧ Rpps.faixas 5000 = 626893 / 1250 ∧
    contribuicao 40000 = 5850 ∧ Rpps.faixas 40000 = 15857841 / 2500 := by native_decide

/-- **Tabela da Bahia × tabela da União:** acima de R$ 25.500 por mês, o servidor baiano paga menos que
o da União. A Bahia tem déficit (o STF, na ADI 6122, aceitou os 14% justamente por isso), e a EC 103
(art. 9º, § 4º) não a deixa cobrar menos que a União, mas a conta não é salário a salário
(`cumpre_o_piso`). -/
theorem abaixo_da_uniao (s : Rat) (h : 25500 ≤ s) : contribuicao s < Rpps.faixas s := by
  simp only [contribuicao, Rpps.faixas, Inss.faixas, Inss.descontoMaximo, Inss.minimo, Inss.fim2,
    Inss.fim3, Inss.teto, Rpps.fim5, Rpps.fim6, Rpps.fim7]
  repeat' split
  all_goals grind

/-- **Provado: a Bahia cumpre o piso da EC 103**, qualquer que seja a folha. Pela Portaria MTP
1.467/2022 (art. 11, § 1º, II), a tabela tem de arrecadar, de todos juntos, pelo menos o que 14%
arrecadariam; a da Bahia já cobra 14% ou mais de cada um. -/
theorem cumpre_o_piso (folha : List Rat) : Rpps.tabelaVale contribuicao folha := by
  apply Rpps.vale_se_cada_um_paga_14
  intro s _
  simp only [contribuicao]
  split <;> grind

/-- Art. 68: o Estado paga 28% sobre a folha. Fica sempre entre uma e duas vezes o que o servidor
paga (Lei 9.717, art. 2º). -/
theorem patronal_valido (s : Rat) (hs : 0 ≤ s) :
    Rpps.parteDoEnteValida (contribuicao s) (28/100 * s) := by
  simp only [Rpps.parteDoEnteValida, contribuicao]
  split <;> constructor <;> grind

/-- Art. 69 (Lei 14.250/2020): aposentado e pensionista pagam sobre o que passa de três salários
mínimos (R$ 4.863 em 2026), com a alíquota dos ativos. -/
def aposentado (s : Rat) : Rat :=
  if s ≤ 3 * Inss.minimo then 0 else contribuicao s - contribuicao (3 * Inss.minimo)

/-- Aposentado com R$ 8 mil: na União, nada; na Bahia, R$ 439,18. -/
theorem aposentado_8000 : Rpps.aposentado 8000 = 0 ∧ aposentado 8000 = 21959 / 50 := by
  native_decide

/-! ## 5. Gasto e dívida -/

inductive Situacao | dentro | alerta | prudencial | acima
  deriving DecidableEq, Repr

def situacao (lim d rcl : Rat) : Situacao :=
  if d > lim * rcl then .acima
  else if d > 95/100 * (lim * rcl) then .prudencial
  else if d > 90/100 * (lim * rcl) then .alerta
  else .dentro

/-- LRF art. 20, § 4º: onde há Tribunal de Contas dos Municípios (a Bahia tem), o Executivo perde
"0,4%" e o Legislativo ganha. O Tesouro lê como 0,4 ponto: 48,6%. A outra leitura (0,4% do próprio
limite) daria 48,804%. -/
def limiteExecutivo : Rat := 49/100 - 4/1000
def limiteExecutivoOutraLeitura : Rat := 49/100 * (1 - 4/1000)

theorem duas_leituras_do_04 : limiteExecutivo = 486/1000 ∧ limiteExecutivoOutraLeitura = 48804/100000 := by
  native_decide

/-- RGF do Executivo, 3º quadrimestre de 2025: despesa com pessoal R$ 27.772.068.635,09 sobre RCL
ajustada de R$ 68.809.425.557,86 (40,36%). -/
def dtp2025 : Rat := 2777206863509 / 100
def rcl2025 : Rat := 6880942555786 / 100

/-- A Bahia está dentro, abaixo até do alerta, pelas duas leituras. -/
theorem ba_dentro_2025 : situacao limiteExecutivo dtp2025 rcl2025 = .dentro ∧
    situacao limiteExecutivoOutraLeitura dtp2025 rcl2025 = .dentro := by native_decide

/-- Dívida consolidada líquida R$ 24.569.330.296,45 sobre RCL ajustada de R$ 68.871.916.334,20:
35,7%, longe do limite de 200%. -/
def dcl2025 : Rat := 2456933029645 / 100
def rclDivida2025 : Rat := 6887191633420 / 100

theorem divida_2025 : 35/100 * rclDivida2025 < dcl2025 ∧ dcl2025 < 36/100 * rclDivida2025 := by
  native_decide

/-- Saúde 15,93% (mínimo 12%) e educação 25,48% (mínimo 25%), como declarado no RREO. -/
theorem minimos_2025 : (12 : Rat) ≤ 1593/100 ∧ (25 : Rat) ≤ 2548/100 := by native_decide

end Estados.BA
