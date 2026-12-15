import Legislacao.Icms
import Legislacao.Patrimonio
import Legislacao.Rpps
import Legislacao.Estados.GO
import Legislacao.Estados.MG

/-!
# Distrito Federal: ICMS, IPVA, ITCD, previdência dos servidores, pessoal e dívida

O DF cobra os impostos de estado **e** os de município (IPTU, ISS, ITBI). Aqui ficam só os de
estado (ICMS, IPVA, ITCD), a previdência e as regras de gasto e dívida; IPTU e ISS ficam de fora.

Textos lidos em 15/12/2026 no SINJ-DF (Sistema Integrado de Normas Jurídicas do DF), texto
compilado, com o riscado (`<s>`) tirado (detalhes e links em `estados/DF.md`):

- **ICMS:** Lei 1.254/1996, arts. 18 e 18-A; Lei 7.326/2023 (geral de 20%); Lei 7.830/2025
  (etanol a 13%). Fundo de pobreza: Lei 4.220/2008, art. 2º, I.
- **IPVA:** Lei federal 7.431/1985 (a lei do IPVA do DF, feita quando o DF não tinha Câmara
  Legislativa), arts. 1º a 3º; Lei 6.445/2019 (alíquotas). Isenções: Lei 6.466/2019, art. 2º e
  art. 16 (só valem até 31/12/2027, Lei 7.376/2023).
- **ITCD:** Lei 3.804/2006, art. 9º (Lei 5.549/2015); isenção na Lei 6.466/2019, art. 6º, V.
- **Previdência:** LC 769/2008, arts. 59 a 61 (LC 932/2017 e LC 970/2020).
- **Dados:** Siconfi (Tesouro), RGF do 3º quadrimestre e RREO Anexo 14 de 2025.

Valores em reais, salvo quando dito.
-/

namespace Estados.DF

/-! ## 1. ICMS (Lei 1.254/1996, art. 18) -/

/-- Art. 18, II, "c": 20% para "demais mercadorias e serviços", desde 1º/1/2024 (Lei 7.326/2023;
antes, 18%). -/
def geral : Rat := 20/100

inductive Produto where
  | outro
  | bebidaAlcoolica | fumo       -- art. 18, II, "g": 29%
  | arma | barco               -- art. 18, II, "a": 25%
  | joia | isotonico           -- geral, com o fundo de pobreza
  | comunicacao               -- art. 18, II, "f": 28% no texto
  | gasNatural                -- art. 18, II, "f": "petróleo e combustíveis gasosos", 28%
  | combustivelLiquido        -- art. 18, II, "a", 14: 25% desde 2024
  | etanol                    -- art. 18, II, "k": 13% (Lei 7.830/2025)
  | medicamento               -- art. 18, II, "i": 17%
  | refeicao                  -- art. 18, II, "d", 1: 12% (bares e restaurantes)
  | compraInternacional       -- art. 18, IV: 18% (remessa postal)
  deriving DecidableEq, Repr

/-- Lei 4.220/2008, art. 2º, I, e Lei 1.254, art. 18-A: 2 pontos a mais para o Fundo de Combate e
Erradicação da Pobreza. A lista: barcos, fumo, isotônicos e energéticos, bebidas alcoólicas, armas,
joias, cerveja sem álcool e ultraleves (perfume só valeu até 2016). Não tem combustível. -/
def fecp : Produto → Rat
  | .bebidaAlcoolica | .fumo | .arma | .barco | .joia | .isotonico => 2/100
  | _ => 0

/-- A alíquota pelo texto do art. 18, com o fundo de pobreza já somado. -/
def aliquotaLei : Produto → Rat
  | .bebidaAlcoolica | .fumo => 29/100 + fecp .fumo
  | .arma | .barco => 25/100 + fecp .arma
  | .joia | .isotonico => geral + fecp .joia
  | .comunicacao | .gasNatural => 28/100
  | .combustivelLiquido => 25/100
  | .etanol => 13/100
  | .medicamento => 17/100
  | .refeicao => 12/100
  | .compraInternacional => 18/100
  | .outro => geral

/-- Essencial pela LC 194/2022 (CTN, art. 18-A): combustível, energia, comunicação. -/
def essencial : Produto → Bool
  | .comunicacao | .gasNatural | .combustivelLiquido | .etanol => true
  | _ => false

/-- O teto da LC 194: produto essencial não paga mais que a geral. -/
def tetoLC194 (p : Produto) : Rat := if essencial p then min (aliquotaLei p) geral else aliquotaLei p

/-- Cerveja e cigarro pagam 31% (29% mais 2 do fundo); arma e barco, 27%; joia, 22%. -/
theorem exemplos_aliquota :
    aliquotaLei .bebidaAlcoolica = 31/100 ∧ aliquotaLei .arma = 27/100 ∧
    aliquotaLei .joia = 22/100 := by native_decide

/-- **Provado:** nenhuma alíquota do texto passa de 31%. -/
theorem maior_aliquota : ∀ p : Produto, aliquotaLei p ≤ 31/100 := by
  intro p; cases p <;> native_decide

/-- **Provado:** o fundo de pobreza do DF só incide em produto que não é essencial. Ao contrário de
Pernambuco, não tem combustível na lista (ADCT, art. 82, § 1º: "supérfluos"). -/
theorem fundo_so_em_superfluo : ∀ p : Produto, 0 < fecp p → essencial p = false := by
  intro p h; cases p <;> simp_all [fecp, essencial] <;> native_decide

/-- **Achado (nossa leitura): o texto em vigor no SINJ ainda cobra acima da geral em produto
essencial.** Comunicação e gás pagam 28% e combustível líquido 25%, contra 20% da geral. A LC 194
proíbe. O SINJ só marca como inconstitucional (ADI 7123) a energia acima de 500 kWh; os outros
números estão no texto sem aviso. Numa conta de celular de R$ 100, o texto dá R$ 28 de ICMS e a LC
194 permite R$ 20. Não conferimos o que a Secretaria de Economia cobra de fato. -/
theorem texto_acima_da_geral :
    aliquotaLei .comunicacao > geral ∧ aliquotaLei .gasNatural > geral ∧
    aliquotaLei .combustivelLiquido > geral ∧
    (aliquotaLei .comunicacao - tetoLC194 .comunicacao) * 100 = 8 := by native_decide

/-- O etanol e o medicamento ficam abaixo da geral. A Lei 7.830, de 23/12/2025, pôs o etanol em 13%
e mandou aplicar a regra **para trás, desde 15/7/2022** (art. 2º, parágrafo único), como se só
explicasse a lei. -/
theorem etanol_e_remedio_abaixo :
    aliquotaLei .etanol < geral ∧ aliquotaLei .medicamento < geral ∧
    tetoLC194 .etanol = aliquotaLei .etanol := by native_decide

/-- A compra internacional pela remessa postal paga 18%, menos que a loja de Brasília (20%). Numa
compra de R$ 200, R$ 4 a menos. -/
theorem compra_de_fora_paga_menos :
    (geral - aliquotaLei .compraInternacional) * 200 = 4 := by native_decide

/-! ### Energia elétrica: a conta de luz em degraus

Art. 18, II: até 200 kWh por mês, 12% ("d", 3); a casa com 301 a 500 kWh e a empresa (indústria e
comércio) acima de 1.000 kWh, 21% ("b"); o resto, a geral. A casa acima de 500 kWh pagava 25%
("a", 13), que a ADI 7123 derrubou: cai na geral. **Nossa leitura:** a alíquota vale para a conta
inteira, conforme a faixa de consumo do mês (o texto não diz "sobre a parcela"). -/

def aliquotaLuzCasa (kwh : Nat) : Rat :=
  if kwh ≤ 200 then 12/100 else if kwh ≤ 300 then geral else if kwh ≤ 500 then 21/100 else geral

/-- Tarifa de exemplo, número redondo: R$ 1 por kWh. -/
def tarifa : Rat := 1

def icmsLuz (kwh : Nat) : Rat := aliquotaLuzCasa kwh * (tarifa * kwh)

/-- **Degrau:** a casa que gasta 200 kWh paga R$ 24 de ICMS; com 201 kWh, R$ 40,20. Um kWh a mais
(R$ 1 na tarifa de exemplo) custa R$ 16,20 de imposto. -/
theorem degrau_200_kwh :
    icmsLuz 200 = 24 ∧ icmsLuz 201 = 4020/100 ∧ icmsLuz 201 - icmsLuz 200 > 16 := by native_decide

/-- **Achado (nossa leitura): gastar mais paga alíquota menor.** Com 400 kWh a casa paga 21%;
com 600 kWh, 20%, porque a faixa de cima caiu no STF e a do meio ficou no texto. E os 21% passam
da geral, o que a LC 194 proíbe. -/
theorem quem_gasta_mais_paga_menos :
    aliquotaLuzCasa 400 = 21/100 ∧ aliquotaLuzCasa 600 = 20/100 ∧ aliquotaLuzCasa 400 > geral := by
  native_decide

/-- Na compra de outro estado, o consumidor do DF paga 20% de qualquer jeito; a alíquota entre
estados só divide o dinheiro (módulo `Icms`). -/
theorem consumidor_paga_a_do_df (i p1 p2 : Rat) :
    Icms.origem i p1 + Icms.destino i geral p1 p2 = geral * p2 :=
  Icms.total_e_do_destino i geral p1 p2

/-- O DF cobra 1 ponto a mais que Goiás (19%) no produto comum, e 4 pontos a mais na cerveja
(31% × 27%). -/
theorem mais_que_goias :
    geral - GO.geral = 1/100 ∧ aliquotaLei .bebidaAlcoolica - GO.aliquota .bebidaAlcoolicaOuFumo = 4/100 := by
  native_decide

/-! ## 2. IPVA (Lei 7.431/1985, art. 3º; isenções na Lei 6.466/2019) -/

inductive Veiculo where
  | carga        -- art. 3º, I: 1% (carga acima de 2 t, ônibus, micro-ônibus, trator)
  | moto         -- art. 3º, II: 2%
  | carro        -- art. 3º, III: 3%
  | eletrico     -- carro elétrico ou híbrido (Lei 6.466, art. 2º, XIII)
  deriving DecidableEq, Repr

def aliquotaIpva (locadora : Bool) : Veiculo → Rat
  | .carga => 1/100
  | .moto => 2/100
  | .carro | .eletrico => if locadora then 1/100 else 3/100   -- art. 3º, § 1º: locadora, 1%

/-- **Texto morto no SINJ.** O art. 3º compilado ainda mostra, sem risco, o inciso III original de
1985 ("2% para os demais veículos") e o inciso IV de 1993 ("4% para automóveis ... de fabricação
estrangeira"), ao lado do III atual (3%, Lei 6.445/2019). Para um carro de R$ 100 mil, o texto
oficial dá três valores. **Nossa leitura:** vale 3%; o IV cobraria mais do carro importado, o que a
Constituição (art. 152) proíbe. -/
def textoAntigoIII : Rat := 2/100
def textoAntigoIV : Rat := 4/100

theorem tres_aliquotas_no_texto :
    textoAntigoIII * 100000 = 2000 ∧ aliquotaIpva false .carro * 100000 = 3000 ∧
    textoAntigoIV * 100000 = 4000 := by native_decide

/-- "Veículo de passageiros" no Código de Trânsito (art. 96, II, "a"): carro e moto, não carga. -/
def dePassageiros : Veiculo → Bool
  | .carga => false
  | _ => true

/-- O IPVA pela lei do DF.
- Lei 6.466, art. 2º, VIII: "tempo de uso superior a 15 anos", isento;
- X: carro novo, no ano da compra, isento **se comprado de loja do DF** (§ 6º, I);
- XIII: elétrico e híbrido, isentos (também só se comprados no DF, § 6º);
- art. 16: as isenções só valem **até 31/12/2027**. -/
def ipvaLei (ano : Nat) (v : Veiculo) (locadora : Bool) (idade : Nat) (compradoNoDF : Bool)
    (valor : Rat) : Rat :=
  if ano ≤ 2027 ∧ idade > 15 then 0
  else if ano ≤ 2027 ∧ idade = 0 ∧ compradoNoDF then 0
  else if ano ≤ 2027 ∧ v = .eletrico ∧ compradoNoDF then 0
  else aliquotaIpva locadora v * valor

/-- Com a imunidade da EC 137/2025: veículo de passageiros com 20 anos ou mais não paga.
**Nossa leitura:** moto também é veículo de passageiros (Código de Trânsito, art. 96). -/
def ipvaCF (ano : Nat) (v : Veiculo) (locadora : Bool) (idade : Nat) (compradoNoDF : Bool)
    (valor : Rat) : Rat :=
  if idade ≥ 20 ∧ dePassageiros v then 0 else ipvaLei ano v locadora idade compradoNoDF valor

/-- **Degrau dos 15 anos (2026):** um carro de R$ 20 mil paga R$ 600 com 15 anos e nada com 16. -/
theorem degrau_15_anos :
    ipvaLei 2026 .carro false 15 false 20000 = 600 ∧ ipvaLei 2026 .carro false 16 false 20000 = 0 := by
  native_decide

/-- Até 2027 o DF vai além da EC 137: todo carro e moto com 16 anos ou mais já não paga. -/
theorem ate_2027_alem_da_ec137 (v : Veiculo) (l c : Bool) (idade : Nat) (x : Rat) (h : 20 ≤ idade) :
    ipvaLei 2026 v l idade c x = 0 := by
  simp only [ipvaLei]
  have : idade > 15 := by omega
  simp [this]

/-- **Achado: as isenções acabam em 2028.** Se a lei não for renovada, o carro de 17 anos e
R$ 15 mil passa de R$ 0 (2026) para R$ 450 (2028). E o carro de 20 anos pagaria R$ 450 pela lei,
mas a EC 137 garante zero. O elétrico de R$ 300 mil passa de zero a R$ 9 mil. -/
theorem fim_das_isencoes_em_2028 :
    ipvaLei 2026 .carro false 17 false 15000 = 0 ∧ ipvaLei 2028 .carro false 17 false 15000 = 450 ∧
    ipvaLei 2028 .carro false 20 false 15000 = 450 ∧ ipvaCF 2028 .carro false 20 false 15000 = 0 ∧
    ipvaLei 2026 .eletrico false 1 true 300000 = 0 ∧ ipvaLei 2028 .eletrico false 1 true 300000 = 9000 := by
  native_decide

/-- **O carro novo comprado fora não ganha a isenção.** O carro novo de R$ 100 mil não paga nada no
primeiro ano se comprado numa loja do DF; comprado em Goiânia, paga R$ 3.000. **Nossa leitura:**
a Constituição (art. 152) proíbe tratar diferente um bem pela sua procedência. Goiás tem a mesma
regra ao contrário (`GO.novo_de_fora_paga`). -/
theorem novo_de_fora_paga :
    ipvaLei 2026 .carro false 0 true 100000 = 0 ∧ ipvaLei 2026 .carro false 0 false 100000 = 3000 := by
  native_decide

/-- Lei 6.466, art. 2º, § 6º-A: quem ganhou a isenção do carro novo paga 0,5 ponto a mais nos 3
anos seguintes (3,5%). Num carro de R$ 100 mil que vale R$ 90, 80 e 70 mil nesses anos, a isenção
de R$ 3.000 volta como R$ 1.200 a mais: o ganho líquido é R$ 1.800. -/
def depois (valor : Rat) : Rat := (3/100 + 5/1000) * valor

theorem isencao_devolvida :
    depois 90000 + depois 80000 + depois 70000 - (3/100) * (90000 + 80000 + 70000) = 1200 ∧
    (3/100 * 100000 : Rat) - 1200 = 1800 := by native_decide

/-- Locadora (art. 3º, § 1º): o mesmo carro de R$ 100 mil paga R$ 3.000 de uma pessoa e R$ 1.000 de
uma locadora. -/
theorem locadora :
    ipvaLei 2026 .carro false 3 false 100000 = 3000 ∧ ipvaLei 2026 .carro true 3 false 100000 = 1000 := by
  native_decide

/-- O carro de R$ 100 mil e 3 anos: R$ 3.000 no DF, R$ 3.750 em Goiás (mais de 100 cv), R$ 4.000 em
São Paulo e em Minas. -/
theorem comparacao :
    ipvaLei 2026 .carro false 3 false 100000 = 3000 ∧
    GO.ipva .carroMaisDe100cv 3 0 false 100000 = 3750 ∧
    Patrimonio.ipvaSP false .outro 3 100000 = 4000 ∧ MG.ipva ⟨.carro, 100000, 3, false⟩ = 4000 := by
  native_decide

/-- Art. 3º, § 4º: 10% de desconto para quem paga a cota única em dia. -/
def avista (imposto : Rat) : Rat := 90/100 * imposto

/-! ## 3. ITCD (Lei 3.804/2006, art. 9º; isenção na Lei 6.466/2019, art. 6º, V) -/

/-- Art. 9º (Lei 5.549/2015): 4% até R$ 1 milhão, 5% de R$ 1 a 2 milhões, 6% acima, cada uma "sobre a
parcela da base de cálculo". -/
def tabela : List (Rat × Rat) := [(1000000, 4/100), (2000000, 5/100)]

def itcd (b : Rat) : Rat := Patrimonio.porFaixas 0 tabela (6/100) b

theorem tabela_valida : Patrimonio.Valida (8/100) 0 tabela := by
  simp only [Patrimonio.Valida, tabela]; native_decide

/-- **Provado:** o imposto nunca passa de 8% (Resolução do Senado 9/1992); no DF, nem de 6%. -/
theorem itcd_ate_8 (b : Rat) : itcd b ≤ 8/100 * max 0 b := by
  have := Patrimonio.respeita_teto (8/100) tabela 0 (6/100) b tabela_valida (by grind) (by grind)
  simp only [itcd]; rwa [show b - 0 = b by grind] at this

/-- **EC 132: o DF cumpre a progressividade pelo quinhão** (art. 9º, § 1º: um fato gerador por
herdeiro). Herança de R$ 4 milhões: R$ 210 mil com um herdeiro, R$ 160 mil com quatro. -/
theorem progressivo_por_quinhao : itcd 4000000 = 210000 ∧ 4 * itcd 1000000 = 160000 := by
  native_decide

/-- A herança. Isenta se tudo o que o falecido deixou não passa de R$ 121.404,40 (art. 6º, V, e
§ 5º, I: "patrimônio total transmitido"), até 2027 (art. 16). Depois, cada herdeiro paga sobre o
seu quinhão. -/
def isencaoHeranca : Rat := 12140440 / 100

def heranca (ano : Nat) (monte : Rat) (herdeiros : Nat) : Rat :=
  if ano ≤ 2027 ∧ monte ≤ isencaoHeranca then 0 else herdeiros * itcd (monte / herdeiros)

/-- **Degrau da isenção:** a herança de R$ 121.404,40 não paga nada; com um centavo a mais, paga
R$ 4.856,18. A isenção é tudo ou nada: não desconta os primeiros R$ 121 mil de quem passa. -/
theorem degrau_isencao :
    heranca 2026 isencaoHeranca 1 = 0 ∧ heranca 2026 (12140441 / 100) 1 > 4856 ∧
    heranca 2026 (12140441 / 100) 2 > 4856 := by native_decide

/-- Em 2028, sem renovar a lei, a herança de R$ 100 mil passa de zero a R$ 4.000. -/
theorem isencao_acaba_em_2028 : heranca 2026 100000 1 = 0 ∧ heranca 2028 100000 1 = 4000 := by
  native_decide

/-- **Doações:** o art. 9º, § 2º, soma as doações do mesmo doador ao mesmo donatário em 12 meses,
como pede a LC 227/2026 (art. 155). Duas doações de R$ 1 milhão no mesmo ano pagam R$ 90 mil; com
mais de 12 meses entre elas, R$ 80 mil. -/
theorem doacoes_em_12_meses :
    (Patrimonio.pagamentos itcd 0 [1000000, 1000000]).sum = 90000 ∧
    itcd 1000000 + itcd 1000000 = 80000 := by native_decide

/-- Herança de R$ 1 milhão para um herdeiro: R$ 40 mil no DF, R$ 50 mil em Minas (5% sobre tudo),
R$ 63.500 em Goiás. -/
theorem um_milhao :
    itcd 1000000 = 40000 ∧ MG.itcd 1000000 = 50000 ∧ GO.itcd false 1000000 = 63500 := by
  native_decide

/-! ## 4. Previdência dos servidores (LC 769/2008) -/

/-- Art. 60 (LC 970/2020): o servidor ativo paga 14% sobre a remuneração. -/
def servidor (s : Rat) : Rat := 14/100 * s

/-- Art. 59 (LC 932/2017): o DF paga o dobro. -/
def patronal (s : Rat) : Rat := 2 * servidor s

theorem patronal_valido (s : Rat) (h : 0 ≤ s) : Rpps.parteDoEnteValida (servidor s) (patronal s) := by
  simp only [Rpps.parteDoEnteValida, servidor, patronal]; grind

/-- Art. 61 (LC 970/2020): aposentado e pensionista não pagam até 1 salário mínimo; pagam 11% do
mínimo até o teto do INSS e 14% acima do teto. **Nossa leitura:** faixa por faixa. -/
def aposentado (s : Rat) : Rat :=
  if s ≤ Inss.minimo then 0
  else if s ≤ Inss.teto then 11/100 * (s - Inss.minimo)
  else 11/100 * (Inss.teto - Inss.minimo) + 14/100 * (s - Inss.teto)

/-- Aposentado com R$ 6 mil: R$ 481,69 no DF, R$ 427,50 em Goiás, zero na União. Com R$ 3 mil,
R$ 151,69 no DF. -/
theorem aposentado_6_mil :
    aposentado 6000 = 48169/100 ∧ GO.aposentado 6000 = 855/2 ∧ Rpps.aposentado 6000 = 0 ∧
    aposentado 3000 = 15169/100 := by native_decide

/-- **Provado:** a regra do DF fica dentro do que a Constituição (art. 149, § 1º-A) deixa um ente
com déficit cobrar: no máximo 14% do que passa do salário mínimo. -/
theorem dentro_do_permitido (s : Rat) : aposentado s ≤ Rpps.aposentadoComDeficit (14/100) s := by
  simp only [aposentado, Rpps.aposentadoComDeficit, Inss.minimo, Inss.teto]
  repeat' split
  all_goals grind

/-- O DF tem déficit no fundo financeiro (R$ 947 milhões em 2025, RREO Anexo 14): o piso da EC 103 é
14%, e o DF cobra 14%. -/
theorem no_piso_da_ec103 : (14/100 : Rat) ≥ Rpps.pisoDoEnte true := by native_decide

/-- **Reta × tabela da União:** com R$ 3 mil, o servidor do DF paga R$ 420 e o federal uns R$ 249; no
teto do serviço público (R$ 46.366,19), o DF cobra menos que a União. -/
theorem reta_contra_tabela :
    servidor 3000 = 420 ∧ Rpps.faixas 3000 < 249 ∧
    servidor Rpps.tetoConstitucional < Rpps.faixas Rpps.tetoConstitucional := by native_decide

/-! ## 5. Pessoal, dívida, saúde e educação em 2025 (Siconfi)

O pessoal pago pela União pelo Fundo Constitucional do DF (polícias, bombeiros, parte da saúde e
da educação) não entra na conta: a LRF tira essa folha da despesa (art. 19, § 1º, V) e o dinheiro
da receita (art. 2º, § 2º). -/

def ano2025 : SC.Ano where
  rcl := 39011021845.82
  pessoalExecutivo := 16175614683.65
  rclDivida := 39090948038.61
  dcl := 6221218399.07
  saudePct := 14.58
  educacaoPct := 25.29
  primario := -821469255.49

/-- **O DF cumpre os limites de 2025:** pessoal do Executivo em 41,46% (alerta 44,1%), dívida líquida
de 15,9% da receita (limite 200%), saúde e educação acima de 12% e 25%. -/
theorem cumpre_2025 : SC.cumpre ano2025 := by native_decide

/-- **Saúde: o mínimo do DF é misto** (LC 141, art. 8º): 12% dos impostos de estado e 15% dos de
município. O relatório declara um mínimo de 13,09% e aplica 14,58%. Sobre os R$ 4,03 bilhões
declarados, a folga é de mais de R$ 400 milhões. -/
def minSaudeDF : Rat := 13.09
def saude2025 : Rat := 4029359445.59

theorem saude_minimo_misto :
    12 < minSaudeDF ∧ minSaudeDF < 15 ∧ minSaudeDF ≤ ano2025.saudePct ∧
    saude2025 - minSaudeDF / ano2025.saudePct * saude2025 > 400000000 := by native_decide

/-- **Educação com pouca folga:** 25,29% declarados (mínimo 25%). Com o percentual arredondado
(entre 25,285% e 25,295%), a folga fica entre R$ 80 e 84 milhões num gasto de R$ 7,14 bilhões. -/
def educacao2025 : Rat := 7144898742.51
def folga (gasto pct : Rat) : Rat := gasto - 25 / pct * gasto

theorem folga_educacao :
    folga educacao2025 25.285 > 80000000 ∧ folga educacao2025 25.295 < 84000000 := by native_decide

/-- Resultado primário: −R$ 821 milhões, melhor que a meta de −R$ 2,05 bilhões. -/
def metaPrimario2025 : Rat := -2049812309.46

theorem primario_melhor_que_a_meta : metaPrimario2025 < ano2025.primario := by native_decide

end Estados.DF
