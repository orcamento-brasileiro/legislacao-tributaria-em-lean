import Legislacao.Estados.PA

/-!
# Amapá: ICMS, IPVA, ITCMD, previdência e os números de 2025

Leis lidas em 15/12/2026, no eLegis da Assembleia Legislativa do Amapá (texto consolidado quando
havia; texto riscado descartado). O site da Sefaz-AP não respondeu.

- **ICMS:** Lei 0400/1997 (Código Tributário), art. 37, nas redações das Leis 1.949/2015 (geral de
  18%), 2.740/2022 (combustíveis), 2.756/2022 (interestaduais) e 2.960/2023 (cesta básica).
- **IPVA:** Lei 3.152/2024 (novo código do IPVA, em vigor desde 1º/1/2025), arts. 5º, 6º e 37.
- **ITCMD:** Lei 3.149/2024 (novo código, em vigor desde 1º/1/2025), arts. 2º, 7º, 8º e 13.
- **Previdência:** Lei 0915/2005, arts. 7º, 88, 89 e 90, na redação da LC 134/2021.
- **Constituição e leis federais:** LC 194/2022; EC 132/2023; EC 137/2025; EC 103/2019; LRF.
- **Dados:** Siconfi (Tesouro), RGF do 3º quadrimestre e RREO (Anexos 4, 6 e 14) de 2024 e 2025.

Valores em reais, salvo o ITCMD, que a lei escreve em UPF/AP (ver a seção 3).
-/

namespace Estados.AP

/-! ## 1. ICMS (Lei 0400/1997, art. 37) -/

/-- Art. 37, III, "i" (Lei 1.949/2015): 18% "para as demais mercadorias e serviços". -/
def geral : Rat := 18 / 100

inductive Produto where
  | geral
  | superfluo      -- III, a: 29% (arma, joia, perfume, bebida alcoólica, cerveja, energético, fumo)
  | gasolina       -- III, f (Lei 2.740/2022): 18%
  | diesel         -- III, m (Lei 2.740/2022): 17%
  | refrigerante   -- III, h: 17%
  | aguaMineral    -- sem alínea própria: cai na geral
  | energia        -- sem alínea própria desde 2015: cai na geral
  | comunicacao    -- tirada da alínea "a" pelo STF (ADI 7.126): cai na geral
  | cestaReduzida  -- III, j (Lei 2.960/2023): 12% (carne congelada, manteiga, creme dental...)
  | cestaIsenta    -- III, l (Lei 2.960/2023): isenta (arroz, feijão, frango, carne resfriada...)
  deriving DecidableEq, Repr

def aliquota : Produto → Rat
  | .geral | .gasolina | .aguaMineral | .energia | .comunicacao => geral
  | .superfluo => 29 / 100
  | .diesel | .refrigerante => 17 / 100
  | .cestaReduzida => 12 / 100
  | .cestaIsenta => 0

/-- Essencial pela LC 194/2022 (CTN, art. 18-A): combustível, energia, comunicação. -/
def essencial : Produto → Bool
  | .gasolina | .diesel | .energia | .comunicacao => true
  | _ => false

/-- **Provado: o Amapá cumpre a LC 194.** Nenhum essencial passa da geral; nenhuma alíquota passa
de 29%. -/
theorem essenciais_na_geral :
    (∀ p : Produto, essencial p = true → aliquota p ≤ geral) ∧
    (∀ p : Produto, aliquota p ≤ 29 / 100) := by
  constructor
  · intro p h; cases p <;> simp [essencial] at h <;> native_decide
  · intro p; cases p <;> native_decide

/-- **A geral mais baixa da região.** 18% no Amapá, 19% no Pará e em Goiás, 20,5% em Pernambuco.
Numa compra de R$ 100, R$ 1 a menos que no Pará. -/
theorem geral_vizinhos :
    geral < PA.geral ∧ PA.geral = GO.geral ∧ geral < PE.geral ∧ (PA.geral - geral) * 100 = 1 := by
  native_decide

/-- Conta de luz de R$ 200: R$ 36 de ICMS no Amapá, R$ 38 no Pará. -/
theorem conta_de_luz : aliquota .energia * 200 = 36 ∧ PA.aliquota .energia * 200 = 38 := by
  native_decide

/-- **Achado (nossa leitura): o refrigerante paga menos que a água.** A alínea "h" dá 17% ao
refrigerante; a água mineral não tem alínea e paga a geral, 18%. Num fardo de R$ 30: R$ 5,10 no
refrigerante e R$ 5,40 na água. No Pará o mesmo fardo de refrigerante paga R$ 6,30 (21%). -/
theorem refrigerante_menos_que_agua :
    aliquota .refrigerante < aliquota .aguaMineral ∧
    aliquota .refrigerante * 30 = 51 / 10 ∧ aliquota .aguaMineral * 30 = 54 / 10 ∧
    PA.aliquota .refrigerante * 30 = 63 / 10 := by native_decide

/-- Cerveja de R$ 10: R$ 2,90 no Amapá (29%), R$ 3 no Pará (30%). -/
theorem cerveja : aliquota .superfluo * 10 = 29 / 10 ∧ PA.aliquota .superfluo * 10 = 3 := by
  native_decide

/-- **Achado: a comunicação a 29% ainda está no texto.** A alínea "a" lista "prestações onerosas de
serviços de comunicação" entre os supérfluos; o STF a derrubou (ADI 7.126, 2022) e o próprio texto
consolidado traz a nota. Numa conta de internet de R$ 100: R$ 29 pela letra, R$ 18 pelo que vale. -/
def comunicacaoNoTexto : Rat := 29 / 100

theorem comunicacao_texto_morto :
    comunicacaoNoTexto * 100 - aliquota .comunicacao * 100 = 11 := by native_decide

/-- **Achado (nossa leitura): a carne congelada tem dois números.** A alínea "j" põe a "carne
bovina congelada, NCM 0201 e 0202" em 12%; a alínea "l" isenta "carnes bovina e bubalina in natura
e/ou resfriadas, NCM 0201 e 0202". A posição 0202 da NCM é justamente a da carne congelada. Num
quilo de R$ 40: R$ 4,80 por uma alínea, zero pela outra. -/
theorem carne_dois_numeros :
    aliquota .cestaReduzida * 40 = 48 / 10 ∧ aliquota .cestaIsenta * 40 = 0 := by native_decide

/-- Na compra de outro estado, o consumidor do Amapá paga 18% de qualquer jeito; a alíquota entre
estados só divide o dinheiro (módulo `Icms`). -/
theorem consumidor_paga_a_do_amapa (i p1 p2 : Rat) :
    Icms.origem i p1 + Icms.destino i geral p1 p2 = geral * p2 :=
  Icms.total_e_do_destino i geral p1 p2

/-! ## 2. IPVA (Lei 3.152/2024, arts. 5º, 6º e 37) -/

inductive Tipo where
  | onibusOuCaminhao   -- art. 5º, I, a: 1,5%
  | moto               -- art. 5º, I, d: 1,5%; IV: 0% para duas rodas até 170 cc
  | automovel          -- art. 5º, I, d: 1,5% até 1000 cc; III: 3% acima
  | utilitario         -- art. 5º, III: 3% (picape, jipe, camioneta)
  | barcoOuAviaoFossil -- art. 5º, II: 2% (lancha, jet ski, avião e helicóptero particulares)
  | barcoOuAviaoLimpo  -- art. 5º, I, c: 1,5% (sem combustível fóssil)
  deriving DecidableEq, Repr

structure Veiculo where
  tipo : Tipo
  valor : Rat
  idade : Nat := 3
  cc : Nat := 0
  locadora : Bool := false
  eletrico : Bool := false
  hibrido : Bool := false
  /-- Ano do imposto (para a escada do elétrico, art. 37). -/
  ano : Nat := 2026

def aliquotaIpva (v : Veiculo) : Rat :=
  match v.tipo with
  | .moto => if v.cc ≤ 170 then 0 else 15 / 1000
  | .automovel =>
      if v.locadora then 15 / 1000 else if v.cc ≤ 1000 then 15 / 1000 else 3 / 100
  | .utilitario => if v.locadora then 15 / 1000 else 3 / 100
  | .onibusOuCaminhao | .barcoOuAviaoLimpo => 15 / 1000
  | .barcoOuAviaoFossil => 2 / 100

/-- Art. 37: elétrico isento até 2026; depois 0,5%, 1%, 2% e 3%. Híbrido: 0,75%, 1,5%, 2,5% e 3%. -/
def aliquotaEletrico (ano : Nat) : Rat :=
  if ano ≤ 2026 then 0 else if ano = 2027 then 5 / 1000 else if ano = 2028 then 1 / 100
  else if ano = 2029 then 2 / 100 else 3 / 100

def aliquotaHibrido (ano : Nat) : Rat :=
  if ano ≤ 2026 then 0 else if ano = 2027 then 75 / 10000 else if ano = 2028 then 15 / 1000
  else if ano = 2029 then 25 / 1000 else 3 / 100

/-- O IPVA pelo texto: art. 6º, I, isenta qualquer veículo "com 10 anos ou mais de uso" (carro,
moto, barco ou avião). -/
def ipvaLei (v : Veiculo) : Rat :=
  if v.idade ≥ 10 then 0
  else if v.eletrico then aliquotaEletrico v.ano * v.valor
  else if v.hibrido then aliquotaHibrido v.ano * v.valor
  else aliquotaIpva v * v.valor

/-- "Veículo de passageiros" (Código de Trânsito, art. 96, II, "a"), sem ônibus. -/
def dePassageiros : Tipo → Bool
  | .moto | .automovel | .utilitario => true
  | _ => false

/-- Com a EC 137/2025: veículo de passageiros com 20 anos ou mais não paga. -/
def ipvaCF (v : Veiculo) : Rat :=
  if v.idade ≥ 20 ∧ dePassageiros v.tipo then 0 else ipvaLei v

/-- **Provado: o Amapá já cumpre a EC 137, para qualquer veículo.** A isenção começa aos 10 anos,
metade do que a Constituição pede. -/
theorem cumpre_ec137 (v : Veiculo) : ipvaLei v = ipvaCF v := by
  unfold ipvaCF
  split
  · rename_i h
    have hi : v.idade ≥ 10 := by omega
    simp [ipvaLei, hi]
  · rfl

/-- **Degrau das 1000 cilindradas.** Um carro de R$ 80 mil paga R$ 1.200 com motor 1.0 e R$ 2.400
com 1001 cc: cada cilindrada a mais custa R$ 1.200 por ano. No Pará, o mesmo carro paga R$ 2.000
com qualquer motor. -/
theorem degrau_1000_cc :
    ipvaLei { tipo := .automovel, valor := 80000, cc := 1000 } = 1200 ∧
    ipvaLei { tipo := .automovel, valor := 80000, cc := 1001 } = 2400 ∧
    PA.ipvaLei { tipo := .automovel, valor := 80000 } = 2000 := by native_decide

/-- **Degrau das 170 cilindradas.** Uma moto de R$ 15 mil não paga com 170 cc e paga R$ 225 com
171 cc. -/
theorem degrau_moto_170 :
    ipvaLei { tipo := .moto, valor := 15000, cc := 170 } = 0 ∧
    ipvaLei { tipo := .moto, valor := 15000, cc := 171 } = 225 := by native_decide

/-- **Degrau dos 10 anos.** Um carro 1.6 de R$ 40 mil paga R$ 1.200 com 9 anos e nada com 10. -/
theorem degrau_10_anos :
    ipvaLei { tipo := .automovel, valor := 40000, cc := 1600, idade := 9 } = 1200 ∧
    ipvaLei { tipo := .automovel, valor := 40000, cc := 1600, idade := 10 } = 0 := by native_decide

/-- **Achado (nossa leitura): a isenção dos 10 anos vale para jatinho e lancha.** O art. 6º, I, não
distingue: um avião particular de R$ 5 milhões paga R$ 100 mil com 9 anos e nada com 10. A EC 137
só exige isentar veículo de passageiros com 20 anos; o resto é escolha do Amapá. -/
theorem jatinho_de_10_anos :
    ipvaLei { tipo := .barcoOuAviaoFossil, valor := 5000000, idade := 9 } = 100000 ∧
    ipvaLei { tipo := .barcoOuAviaoFossil, valor := 5000000, idade := 10 } = 0 := by native_decide

/-- **Locadora paga a metade.** Um carro 2.0 de R$ 100 mil: R$ 3.000 de uma pessoa, R$ 1.500 de uma
locadora (art. 5º, I, "b"). -/
theorem locadora :
    ipvaLei { tipo := .automovel, valor := 100000, cc := 2000 } = 3000 ∧
    ipvaLei { tipo := .automovel, valor := 100000, cc := 2000, locadora := true } = 1500 := by
  native_decide

/-- **A escada do elétrico.** Um elétrico de R$ 200 mil com 3 anos: nada em 2026, R$ 1.000 em 2027,
R$ 2.000 em 2028, R$ 4.000 em 2029 e R$ 6.000 de 2030 em diante, igual ao carro a gasolina. -/
theorem escada_do_eletrico :
    ipvaLei { tipo := .automovel, valor := 200000, eletrico := true, ano := 2026 } = 0 ∧
    ipvaLei { tipo := .automovel, valor := 200000, eletrico := true, ano := 2027 } = 1000 ∧
    ipvaLei { tipo := .automovel, valor := 200000, eletrico := true, ano := 2028 } = 2000 ∧
    ipvaLei { tipo := .automovel, valor := 200000, eletrico := true, ano := 2029 } = 4000 ∧
    ipvaLei { tipo := .automovel, valor := 200000, eletrico := true, ano := 2030 } =
      ipvaLei { tipo := .automovel, valor := 200000, cc := 2000 } := by native_decide

/-- O carro de R$ 100 mil com motor acima de 1.0 e 3 anos: R$ 3.000 no Amapá, R$ 2.500 no Pará,
R$ 2.400 em Pernambuco, R$ 3.000 em Goiás (até 100 cv) e R$ 2.000 em Santa Catarina. -/
theorem carro_100_mil_vizinhos :
    ipvaLei { tipo := .automovel, valor := 100000, cc := 1600 } = 3000 ∧
    PA.ipvaLei { tipo := .automovel, valor := 100000 } = 2500 ∧
    PE.ipvaLei 2028 .carro 100000 3 = 2400 ∧
    GO.ipva (GO.carro 100) 3 0 false 100000 = 3000 ∧
    SC.ipva .passeio false 3 0 false 100000 = 2000 := by native_decide

/-! ## 3. ITCMD (Lei 3.149/2024, art. 13), em UPF/AP

A lei escreve as faixas em UPF/AP. Não achamos o valor da UPF/AP em fonte oficial que abrisse (o
site da Sefaz-AP não respondeu); por isso as contas abaixo estão em UPF, não em reais. -/

/-- Art. 13, I: herança. 2% "quando a base de cálculo for até 5.000 UPF", 3% acima disso até 50 mil,
4% até 100 mil, 5% até 200 mil, 6% acima. **Nossa leitura:** a lei não diz "sobre a parcela que
exceder"; a alíquota da faixa vale para a base inteira (degrau). -/
def aliqHeranca (m : Rat) : Rat :=
  if m ≤ 5000 then 2 / 100 else if m ≤ 50000 then 3 / 100 else if m ≤ 100000 then 4 / 100
  else if m ≤ 200000 then 5 / 100 else 6 / 100

/-- Art. 13, II: doação. 2% até 5 mil UPF, 3% até 50 mil, 4% acima. -/
def aliqDoacao (m : Rat) : Rat :=
  if m ≤ 5000 then 2 / 100 else if m ≤ 50000 then 3 / 100 else 4 / 100

/-- O art. 13, § 1º, manda achar a alíquota pela "soma do valor da totalidade dos bens e direitos
transmitidos" (o monte); o art. 2º, § 2º, diz que há um fato gerador por herdeiro. Juntando as
duas: a alíquota do monte, aplicada ao quinhão de cada um. -/
def heranca (monte quinhao : Rat) : Rat := aliqHeranca monte * quinhao

def doacao (b : Rat) : Rat := aliqDoacao b * b

/-- **Provado:** a herança nunca passa de 6% e a doação de 4%, abaixo do teto de 8% do Senado. -/
theorem heranca_ate_6 (m q : Rat) (hq : 0 ≤ q) : heranca m q ≤ 6 / 100 * q := by
  simp only [heranca, aliqHeranca]
  repeat' split
  all_goals grind

theorem doacao_ate_4 (b : Rat) (hb : 0 ≤ b) : doacao b ≤ 4 / 100 * b := by
  simp only [doacao, aliqDoacao]
  repeat' split
  all_goals grind

/-- **Provado:** a alíquota da doação nunca é maior que a da herança do mesmo valor. -/
theorem doar_nunca_custa_mais (m : Rat) : aliqDoacao m ≤ aliqHeranca m := by
  simp only [aliqDoacao, aliqHeranca]
  repeat' split
  all_goals grind

/-- **Achado: degrau.** Uma herança de 50.000 UPF paga 1.500 UPF (3%); com 1 UPF a mais, paga
2.000,04 UPF (4% sobre tudo): 1 UPF a mais na herança custa 500 UPF a mais de imposto. Pela mesma
tabela cobrada faixa por faixa (como no Pará, e como manda a LC 227/2026, art. 156, § 2º, desde
janeiro de 2026), os 50.001 UPF pagariam 1.450,04. -/
def faixasHeranca : List (Rat × Rat) :=
  [(5000, 2/100), (50000, 3/100), (100000, 4/100), (200000, 5/100)]

theorem degrau_50_mil :
    heranca 50000 50000 = 1500 ∧ heranca 50001 50001 = 200004 / 100 ∧
    heranca 50001 50001 - heranca 50000 50000 = 50004 / 100 ∧
    Patrimonio.porFaixas 0 faixasHeranca (6/100) 50001 = 145004 / 100 := by native_decide

def herancaPorFaixas (q : Rat) : Rat := Patrimonio.porFaixas 0 faixasHeranca (6/100) q

/-- **Nossa leitura: a lei cobra mais que a LC 227.** Para um herdeiro só, a lei do Amapá cobra
mais que a mesma tabela lida faixa por faixa em toda herança acima de 5.000 UPF. -/
theorem lei_cobra_mais_que_faixas (q : Rat) (h : 5000 < q) : herancaPorFaixas q < heranca q q := by
  simp only [herancaPorFaixas, Patrimonio.porFaixas, faixasHeranca, heranca, aliqHeranca]
  repeat' split
  all_goals grind

/-- **Achado (nossa leitura): alíquota pelo monte, não pelo quinhão.** A EC 132 manda a alíquota
subir "em razão do valor do quinhão". Um monte de 400 mil UPF dividido entre quatro filhos (100 mil
cada): pela lei do Amapá, 6% para cada um, 24 mil UPF ao todo; pelo quinhão seriam 4%, 16 mil UPF.
A família paga 50% a mais. -/
theorem pelo_monte_nao_pelo_quinhao :
    4 * heranca 400000 100000 = 24000 ∧ 4 * heranca 100000 100000 = 16000 := by native_decide

/-- **Degrau da isenção da casa** (art. 7º, I, "a"): a casa onde a família mora, se for o único
imóvel, não paga até 20.000 UPF; com 20.001 UPF paga 3% de tudo, 600,03 UPF. -/
def herancaCasa (valor : Rat) : Rat := if valor ≤ 20000 then 0 else heranca valor valor

theorem degrau_da_casa : herancaCasa 20000 = 0 ∧ herancaCasa 20001 = 60003 / 100 := by native_decide

/-- **Doações somadas só dentro do ano civil** (art. 8º, § 4º), como no Pará. Doar 60 mil UPF de uma
vez, ou em duas de 30 mil no mesmo ano, paga 2.400 UPF; em dois anos, 1.800. Virar o ano economiza
600 UPF (25%). -/
theorem virar_o_ano :
    doacao 60000 = 2400 ∧
    (Patrimonio.pagamentos doacao 0 [30000, 30000]).sum = 2400 ∧
    2 * doacao 30000 = 1800 := by native_decide

/-! ## 4. Previdência dos servidores (Lei 0915/2005, arts. 7º, 88, 89 e 90; LC 134/2021) -/

/-- Art. 88: o servidor paga 14% (alíquota única). Igual ao Pará. -/
def servidor (s : Rat) : Rat := 14 / 100 * s

/-- Art. 89: aposentado e pensionista pagam 14% do que passa do teto do INSS; com doença
incapacitante, só do que passa do dobro do teto (parágrafo único). -/
def aposentado (doente : Bool) (s : Rat) : Rat :=
  let limite := if doente then 2 * Inss.teto else Inss.teto
  if s ≤ limite then 0 else 14 / 100 * (s - limite)

/-- Art. 90: o Estado paga 14%, o mínimo que a Lei 9.717 deixa (igual ao servidor). -/
def estado (s : Rat) : Rat := 14 / 100 * s

theorem parte_do_estado_valida (s : Rat) (h : 0 ≤ s) :
    Rpps.parteDoEnteValida (servidor s) (estado s) ∧ estado s = servidor s := by
  simp only [Rpps.parteDoEnteValida, servidor, estado]; grind

/-- **Achado: a lei do Amapá contradiz a si mesma.** O art. 7º, § 1º, diz que a contribuição do
servidor não será "inferior à da contribuição dos servidores titulares de cargo efetivo da União".
Com 14% fixos, acima de R$ 21.245,97 o servidor do Amapá paga menos que o federal (é o mesmo ponto
de empate do Pará): com R$ 30 mil, R$ 4.200 contra R$ 4.443,14 na União. -/
theorem abaixo_da_uniao_acima_do_empate (s : Rat) (h : PA.empate < s) :
    servidor s < Rpps.faixas s := PA.paga_menos_acima s h

theorem trinta_mil : servidor 30000 = 4200 ∧ Rpps.faixas 30000 = 11107841 / 2500 := by native_decide

/-- Aposentado de R$ 20 mil: R$ 1.613,42 por mês; se tiver doença incapacitante, R$ 426,85. -/
theorem aposentado_exemplos :
    aposentado false 20000 = 1613423 / 1000 ∧ aposentado true 20000 = 426846 / 1000 ∧
    aposentado false 8000 = 0 := by native_decide

/-- **O órgão declara:** os dois fundos fecharam 2025 no azul (RREO Anexo 14): R$ 815,7 milhões no
fundo capitalizado e R$ 423,0 milhões no fundo em repartição. O Pará fechou o fundo antigo com
−R$ 1,57 bilhão. -/
def resultadoCapitalizado2025 : Rat := 81565659529 / 100
def resultadoReparticao2025 : Rat := 42296748678 / 100

theorem fundos_no_azul :
    0 < resultadoCapitalizado2025 ∧ 0 < resultadoReparticao2025 ∧
    PA.resultadoFundoAntigo2025 < 0 := by native_decide

/-! ## 5. Pessoal, dívida, saúde e educação: os números de 2025 (Siconfi) -/

/-- RGF Anexo 1, 3º quadrimestre de 2025, Poder Executivo. -/
def dtp2025 : Rat := 372799655980 / 100
def rclPessoal2025 : Rat := 969353394338 / 100

/-- O Amapá não tem Tribunal de Contas dos Municípios: o limite do Executivo é 49% (LRF, art. 20). -/
def limiteExecutivo : Rat := 49 / 100

/-- **Provado com os números declarados:** pessoal em 38,46% da receita (38,459%), abaixo do alerta (90% de
49% = 44,1%). Em 2024 eram 43,51%. -/
theorem pessoal_2025 :
    dtp2025 < 90 / 100 * (limiteExecutivo * rclPessoal2025) ∧
    3845 / 10000 * rclPessoal2025 < dtp2025 ∧ dtp2025 < 3846 / 10000 * rclPessoal2025 := by
  native_decide

/-- RGF Anexo 2: a dívida consolidada é R$ 4,98 bilhões, mas o caixa é maior: a dívida líquida é
negativa, −R$ 771,5 milhões. -/
def dc2025 : Rat := 498213134157 / 100
def dcl2025 : Rat := -77154032156 / 100
def rclDivida2025 : Rat := 970412694338 / 100

theorem divida_negativa :
    dcl2025 < 0 ∧ dc2025 < rclDivida2025 ∧ dcl2025 < 2 * rclDivida2025 := by native_decide

/-- RREO Anexo 14, como declarado (arredondado pelo próprio órgão): educação 30% (mínimo 25%) e
saúde 17%. **O órgão declara** 15% como mínimo da saúde; a LC 141 pede 12% dos estados. -/
theorem minimos_2025 : (25 : Rat) ≤ 30 ∧ (12 : Rat) ≤ 17 ∧ (15 : Rat) ≤ 17 := by native_decide

/-- Resultado primário de 2025 sem a previdência, que é como a meta da LDO é medida (RREO Anexos 6
e 14): +R$ 458,6 milhões, contra uma meta de −R$ 165,8 milhões. Com a previdência, +R$ 314,7 milhões. -/
def primario2025 : Rat := 45862890990 / 100
def meta2025 : Rat := -16584594124 / 100

theorem primario_positivo : meta2025 < primario2025 ∧ 0 < primario2025 := by native_decide

end Estados.AP
