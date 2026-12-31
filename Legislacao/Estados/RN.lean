import Legislacao.Estados.PI
import Legislacao.Pessoal

/-!
# Rio Grande do Norte: ICMS e FECOP, IPVA, ITCD, previdência, pessoal e dívida

Textos lidos em 15/12/2026 (detalhes e links em `estados/RN.md`), todos no site da Assembleia
(`al.rn.leg.br`). A Secretaria da Fazenda (`set.rn.gov.br`) não respondeu daqui; não há texto
consolidado, e os artigos foram remontados lei a lei.

- **ICMS:** Lei 6.968/1996, art. 27, na redação da Lei 9.991/2015, com as Leis 11.314/2022 (20%
  em 2023, 18% em 2024, cesta básica a 7%) e 11.999/2024 (20% desde 90 dias depois de 20/12/2024;
  revoga energia, gasolina, álcool e comunicação das alíquotas altas; nova lista do FECOP no
  art. 27-A). LC 776/2024 (FECOP).
- **IPVA:** Lei 6.967/1996, art. 4º, com as Leis 9.428/2010 (1% para locadora), 9.992/2015 (3%) e
  12.026/2024 (GNV 1,5%; elétrico de 0,5% subindo meio ponto por ano).
- **ITCD:** Lei 5.887/1989, art. 7º, na redação da Lei 9.993/2015 (3% a 6% em faixas); Lei
  12.963/2026 (soma no ano; isenção de verbas até R$ 30 mil; vale em 2027).
- **Previdência:** Lei 11.109/2022 (11% a 18% em faixas; o Estado de 22% a 28%).
- **Dados:** Siconfi, RGF do 3º quadrimestre e RREO Anexo 14 de 2025; Lei 12.588/2025 (Propag).
-/

namespace Estados.RN

/-! ## 1. ICMS (Lei 6.968, arts. 27 e 27-A) -/

/-- Art. 27, I, "a" (Lei 11.999): 20%. -/
def geral : Rat := 20 / 100

/-- A geral, ano a ano: 18% até março de 2023; 20% de abril a dezembro de 2023 (Lei 11.314); 18%
em 2024; 20% desde março de 2025 (Lei 11.999). Aqui, a do fim de cada ano. -/
def geralNoAno (ano : Nat) : Rat :=
  if ano = 2023 then 20 / 100 else if ano = 2024 then 18 / 100 else if ano ≥ 2025 then geral
  else 18 / 100

inductive Produto where
  | geral | energia | telecom | gasolina | carroNacional
  | carroImportado | tvPorAssinatura   -- "c": 25%, sem FECOP
  | joia | arma | barco               -- "c": 25% + FECOP
  | cigarro | fogos | bebidaAlcoolica | perfume  -- "d": 27% + FECOP
  | aguardente                        -- fora de "d" e do FECOP: geral
  | refrigerante                      -- geral + FECOP (art. 27-A, IX)
  | cestaBasica                       -- "f": 7% (arroz, feijão, café, fubá, óleo, margarina, pão, frango)
  deriving DecidableEq, Repr

def aliquota : Produto → Rat
  | .geral | .energia | .telecom | .gasolina | .carroNacional | .aguardente | .refrigerante => geral
  | .carroImportado | .tvPorAssinatura | .joia | .arma | .barco => 25 / 100
  | .cigarro | .fogos | .bebidaAlcoolica | .perfume => 27 / 100
  | .cestaBasica => 7 / 100

/-- Art. 27-A (Lei 11.999): mais 2 pontos para o FECOP. -/
def fecop : Produto → Rat
  | .joia | .arma | .barco | .cigarro | .fogos | .bebidaAlcoolica | .perfume | .refrigerante => 2 / 100
  | _ => 0

def total (p : Produto) : Rat := aliquota p + fecop p

/-- **Provado:** a maior carga é 29% (cigarro, bebida, perfume, fogos). -/
theorem maior_carga : ∀ p, total p ≤ 29 / 100 := by intro p; cases p <;> native_decide

/-- O cigarro paga 29%, como em Pernambuco; 3,5 pontos a menos que no Maranhão e 6 a menos que no
Piauí. -/
theorem cigarro_nos_vizinhos :
    total .cigarro = PE.aliquota .cigarro ∧ total .cigarro < MA.total .cigarro ∧
    PI.total .cigarro - total .cigarro = 6 / 100 := by native_decide

/-- **Provado (LC 194):** desde 2025, energia, telecomunicação e gasolina pagam a geral. A Lei
11.999 revogou os itens que davam 25% à energia acima de 300 kWh, 27% à gasolina e 28% à
comunicação. -/
theorem essenciais_na_geral :
    total .energia = geral ∧ total .telecom = geral ∧ total .gasolina = geral := by native_decide

/-- A geral subiu, desceu e subiu de novo: 18%, 20% (2023), 18% (2024), 20% (2025). Em R$ 1.000
de compras, R$ 20 de diferença a cada troca. -/
theorem vai_e_volta :
    geralNoAno 2022 = 18 / 100 ∧ (geralNoAno 2023 - geralNoAno 2024) * 1000 = 20 ∧
    (geralNoAno 2025 - geralNoAno 2024) * 1000 = 20 := by native_decide

/-- **Achado (nossa leitura): a TV por assinatura ficou de fora.** A Lei 11.999 revogou os 28% da
comunicação, mas deixou a "televisão por assinatura" na lista dos 25% (art. 27, I, "c", 10). A LC
194 (CTN, art. 18-A) trata a comunicação como essencial: no máximo a geral. Numa assinatura de
R$ 150, R$ 7,50 a mais pela alíquota do texto. Não lemos o regulamento nem o convênio que reduzem a
base da TV paga. -/
theorem tv_por_assinatura :
    aliquota .tvPorAssinatura > geral ∧ (aliquota .tvPorAssinatura - geral) * 150 = 75 / 10 := by
  native_decide

/-- **Achado (nossa leitura): carro importado paga mais.** "Automóveis e motos de fabricação
estrangeira" estão nos 25%; o nacional, na geral. Num carro de R$ 100 mil, R$ 5.000 a mais pela
alíquota do texto. A Constituição (art. 152) proíbe diferença de imposto "em razão de sua
procedência"; não procuramos decisão do STF. -/
theorem importado : (aliquota .carroImportado - aliquota .carroNacional) * 100000 = 5000 := by
  native_decide

/-- Cachaça fora da lista: a garrafa de R$ 50 paga R$ 10; um uísque do mesmo preço, R$ 14,50. No
Piauí, a cachaça local também paga só a geral (R$ 11,25). -/
theorem aguardente :
    total .aguardente * 50 = 10 ∧ total .bebidaAlcoolica * 50 = 1450 / 100 ∧
    PI.total .aguardentePiaui * 50 = 1125 / 100 := by native_decide

/-- Cesta básica a 7% (Lei 11.314): numa compra de R$ 500, R$ 35; no Piauí, pelo texto, R$ 60. -/
theorem cesta_basica :
    aliquota .cestaBasica * 500 = 35 ∧ PI.aliquota .cestaBasica * 500 = 60 := by native_decide

/-- A geral de 20% é a menor do lote, igual à do Ceará: meio ponto abaixo de Pernambuco, 2,5 abaixo
do Piauí e 3 abaixo do Maranhão. -/
theorem geral_nos_vizinhos :
    geral = CE.geral ∧ geral < PE.geral ∧ PI.geral - geral = 25 / 1000 ∧
    MA.geral - geral = 3 / 100 := by native_decide

/-! ## 2. IPVA (Lei 6.967, arts. 4º e 4º-A) -/

inductive Veiculo where
  | onibus | caminhao | daLocadora   -- art. 4º, I: 1% (Lei 9.428)
  | carro | barco                    -- III: 3% (Lei 9.992)
  | gnv                              -- IV: 1,5% (Lei 12.026)
  deriving DecidableEq, Repr

def aliquotaIpva : Veiculo → Rat
  | .onibus | .caminhao | .daLocadora => 1 / 100
  | .carro | .barco => 3 / 100
  | .gnv => 15 / 1000

def ipva (t : Veiculo) (v : Rat) : Rat := aliquotaIpva t * v

/-- Art. 4º-A (Lei 12.026, desde março de 2025): o elétrico paga 0,5%, mais meio ponto a cada
janeiro, até a metade da alíquota do art. 4º (1,5% no carro). -/
def aliquotaEletrico (ano : Nat) : Rat :=
  min (5 / 1000 + 5 / 1000 * ((ano - 2025 : Nat) : Rat)) (aliquotaIpva .carro / 2)

/-- **O carro mais tributado da vizinhança.** Um carro de R$ 100 mil paga R$ 3.000; R$ 2.500 no
Piauí, no Maranhão e no Ceará (até 100 cv), R$ 2.400 em Pernambuco. -/
theorem carro_nos_vizinhos :
    ipva .carro 100000 = 3000 ∧ PI.ipva .carro 100000 1 = 2500 ∧
    MA.ipva true false false .carro 100000 1 = 2500 ∧ CE.ipva false false (.carro 100) 100000 1 = 2500 ∧
    PE.ipvaLei 2028 .carro 100000 1 = 2400 := by native_decide

/-- **Achado: a locadora paga um terço.** O mesmo carro de R$ 100 mil paga R$ 3.000 de uma pessoa
e R$ 1.000 de uma empresa cuja "única atividade" é alugar veículos. Em Pernambuco, R$ 2.400 e
R$ 750. -/
theorem locadora :
    ipva .carro 100000 = 3 * ipva .daLocadora 100000 ∧ ipva .daLocadora 100000 = 1000 ∧
    PE.ipvaLocadora 100000 = 750 := by native_decide

/-- **O elétrico sobe sozinho.** Um elétrico de R$ 200 mil paga R$ 1.000 em 2025, R$ 2.000 em 2026
e R$ 3.000 de 2027 em diante; nunca chega aos R$ 6.000 do carro a combustão. A mesma lei revogou o
inciso XI do art. 8º (isenções); não lemos o texto antigo. -/
theorem eletrico_sobe :
    aliquotaEletrico 2025 * 200000 = 1000 ∧ aliquotaEletrico 2026 * 200000 = 2000 ∧
    aliquotaEletrico 2027 * 200000 = 3000 ∧ aliquotaEletrico 2040 * 200000 = 3000 ∧
    ipva .carro 200000 = 6000 := by native_decide

/-- Carro a gás natural (GNV) de R$ 60 mil: R$ 900, metade dos R$ 1.800 do mesmo carro sem gás. -/
theorem gnv_paga_metade : ipva .gnv 60000 = 900 ∧ ipva .carro 60000 = 1800 := by native_decide

/-! ## 3. ITCD (Lei 5.887, art. 7º, na redação da Lei 9.993/2015) -/

/-- 3% até R$ 500 mil; 4% "para a parcela" até R$ 1 milhão; 5% até R$ 3 milhões; 6% acima. Os
limites estão em reais, sem correção, desde 2016. Vale para herança e doação. -/
def faixas : List (Rat × Rat) := [(500000, 3/100), (1000000, 4/100), (3000000, 5/100)]

def itcd (b : Rat) : Rat := Patrimonio.porFaixas 0 faixas (6 / 100) b

theorem faixas_validas : Patrimonio.Valida (6 / 100) 0 faixas := by
  simp only [Patrimonio.Valida, faixas]; native_decide

/-- **Provado:** nunca passa de 6% (o teto do Senado é 8%). -/
theorem ate_6 (b : Rat) : itcd b ≤ 6 / 100 * max 0 b := by
  have := Patrimonio.respeita_teto (6/100) faixas 0 (6/100) b faixas_validas (by grind) (by grind)
  simp only [itcd]; rwa [show b - 0 = b by grind] at this

/-- **O ITCD mais barato da vizinhança.** Uma herança de R$ 1 milhão paga R$ 35.000: R$ 45.400 em
Pernambuco, R$ 60.000 no Maranhão, uns R$ 71.182 no Ceará. -/
theorem um_milhao_nos_vizinhos :
    itcd 1000000 = 35000 ∧ PE.itcmd 1000000 = 45400 ∧ MA.heranca 1000000 = 60000 := by
  native_decide

/-- Sem faixa isenta: uma herança de R$ 20 mil paga R$ 600 (no Maranhão, R$ 0; isenta até 32
salários mínimos). -/
theorem sem_isencao_geral : itcd 20000 = 600 ∧ MA.heranca 20000 = 0 := by native_decide

/-- Lei 12.963/2026, art. 3º, VII (vale em 2027): salário, aposentadoria, FGTS e PIS não recebidos
em vida, até R$ 30 mil, ficam isentos quando o herdeiro tem justiça gratuita. Sem isso, R$ 30 mil
pagam R$ 900. -/
def verbas (gratuidade : Bool) (v : Rat) : Rat := if gratuidade ∧ v ≤ 30000 then 0 else itcd v

theorem verbas_ate_30_mil : verbas true 30000 = 0 ∧ verbas false 30000 = 900 := by native_decide

/-- **Somar as doações do ano** (Lei 12.963, art. 1º, § 5º, a partir de 2027; **nossa leitura:**
vale para as doações). Duas doações de R$ 300 mil no mesmo ano pagam R$ 19.000 somadas; separadas,
R$ 18.000. Em dois anos diferentes, continuam R$ 18.000. -/
theorem somar_no_ano : itcd 600000 = 19000 ∧ 2 * itcd 300000 = 18000 := by native_decide

/-! ## 4. Previdência dos servidores (Lei 11.109/2022) -/

/-- Art. 1º: 11% até R$ 3.500; 14% até R$ 6.101,06; 15% até R$ 15 mil; 16% até R$ 30 mil; 18%
acima, cada uma na sua faixa (§ 1º). Valores escritos na lei de 2022 (o § 2º manda reajustar com
o INSS; não achamos a tabela atualizada). -/
def servidor (s : Rat) : Rat :=
  Patrimonio.porFaixas 0 [(3500, 11/100), (610106/100, 14/100), (15000, 15/100), (30000, 16/100)]
    (18/100) s

/-- § 3º: o aposentado paga sobre o que passa de R$ 3.500, pelas mesmas faixas. -/
def aposentado (b : Rat) : Rat := max 0 (servidor b - servidor 3500)

/-- Art. 4º: o Estado pagava 22%; +0,5 em 2021 e 2022; +1 por ano desde 2023, até 28%. -/
def estadoNoAno (ano : Nat) : Rat :=
  if ano ≤ 2020 then 22 / 100 else if ano = 2021 then 225 / 1000 else if ano = 2022 then 23 / 100
  else min (28 / 100) (23 / 100 + ((ano - 2022 : Nat) : Rat) / 100)

theorem estado_sobe :
    estadoNoAno 2025 = 26 / 100 ∧ estadoNoAno 2026 = 27 / 100 ∧ estadoNoAno 2027 = 28 / 100 ∧
    estadoNoAno 2035 = 28 / 100 := by native_decide

/-- Quem ganha R$ 3 mil paga R$ 330: menos que no Piauí (R$ 420), mais que na União e no Maranhão
(R$ 248,60). -/
theorem servidor_de_tres_mil :
    servidor 3000 = 330 ∧ PI.servidor 3000 = 420 ∧ Rpps.faixas 3000 < 249 := by native_decide

/-- **No topo, paga menos que na União.** No teto (R$ 46.366,19), R$ 7.429,90 contra R$ 7.552,71: a
última faixa é 18%; a da União chega a 22%. A troca de lado fica entre R$ 30 mil e R$ 35 mil. A EC 103
(art. 9º, § 4º) não deixa quem tem déficit cobrar menos que a União, mas a conta não é salário a
salário (`quando_chega_a_14`). -/
theorem topo_contra_uniao :
    servidor Rpps.tetoConstitucional < Rpps.faixas Rpps.tetoConstitucional ∧
    servidor 30000 > Rpps.faixas 30000 ∧ servidor 35000 < Rpps.faixas 35000 := by native_decide

/-- **Onde a tabela chega a 14%:** quem ganha até R$ 15.800 paga menos de 14% do salário; quem ganha
R$ 15.801 ou mais, mais de 14%. É o que importa para o piso da EC 103: pela Portaria MTP 1.467/2022
(art. 11, § 1º, II), a tabela tem de arrecadar, de todos juntos, pelo menos o que 14% arrecadariam
(`Rpps.tabelaVale`). Depende de quantos ganham de cada lado; não temos a folha para fazer a conta. -/
theorem quando_chega_a_14 (s : Rat) (h0 : 0 < s) :
    (s ≤ 15800 → servidor s < 14/100 * s) ∧ (15801 ≤ s → 14/100 * s < servidor s) := by
  simp only [servidor, Patrimonio.porFaixas]
  constructor <;> intro h <;> grind

/-- O aposentado de R$ 5 mil paga R$ 210: menos que no Piauí (R$ 473,06) e no Ceará (R$ 246,12);
no Maranhão e na União, nada. -/
theorem aposentado_de_cinco_mil :
    aposentado 5000 = 210 ∧ aposentado 3500 = 0 ∧ PI.aposentado 5000 = 47306 / 100 ∧
    CE.aposentado 5000 = 24612 / 100 ∧ MA.aposentado 5000 = 0 := by native_decide

/-- **O dobro, conta a conta.** Em 2025 (26%), para quem ganha R$ 3 mil o Estado põe R$ 780, mais que o
dobro dos R$ 330 do servidor; para quem ganha R$ 10 mil, fica abaixo. Isso não descumpre a Lei 9.717
(art. 2º): o limite do dobro é da soma de todos (Portaria MTP 1.467/2022, art. 11, I), que não
conferimos. -/
theorem dobro_por_salario :
    ¬ Rpps.parteDoEnteValida (servidor 3000) (estadoNoAno 2025 * 3000) ∧
    Rpps.parteDoEnteValida (servidor 10000) (estadoNoAno 2025 * 10000) := by
  simp only [Rpps.parteDoEnteValida]; native_decide

/-! ## 5. Pessoal, dívida, caixa, saúde e educação: os números de 2025 (Siconfi) -/

def dtp2025 : Rat := 1100433190562 / 100
def rclPessoal2025 : Rat := 1950744907852 / 100
def dtp2021 : Rat := 665704150464 / 100
def rclPessoal2021 : Rat := 1219992143483 / 100

/-- Pontos percentuais acima dos 49%. -/
def excesso (dtp rcl : Rat) : Rat := dtp / rcl * 100 - 49

/-- **Provado:** pessoal do Executivo em 56,4% da receita, acima do limite de 49%: R$ 1,44 bilhão
a mais do que a lei permite. -/
theorem pessoal_2025 :
    dtp2025 > 56 / 100 * rclPessoal2025 ∧ dtp2025 - 49 / 100 * rclPessoal2025 > 1445000000 := by
  native_decide

/-- **Achado: fora da transição da LC 178.** O excesso era de 5,57 pontos em 2021; a LC 178
(art. 15) manda cortar pelo menos um décimo dele a cada ano desde 2023 (no máximo 3,90 pontos em
2025). Em 2025 o excesso é de 7,41 pontos: cresceu. -/
theorem fora_da_transicao :
    Pessoal.prazo2025 (excesso dtp2021 rclPessoal2021) (excesso dtp2025 rclPessoal2025) =
      .foraDaTransicao ∧
    excesso dtp2025 rclPessoal2025 > excesso dtp2021 rclPessoal2021 := by native_decide

def dc2025 : Rat := 974159173436 / 100
def dcSegundo2025 : Rat := 629111317793 / 100
def precatorios2025 : Rat := 559540150777 / 100
def precatoriosSegundo2025 : Rat := 295036918635 / 100
def dcl2025 : Rat := 947227721847 / 100
def rclDivida2025 : Rat := 1950934680392 / 100

/-- **Achado: a dívida pulou nos últimos quatro meses.** A dívida consolidada foi de R$ 6,29
bilhões (agosto) a R$ 9,74 bilhões (dezembro); os precatórios vencidos e não pagos, de R$ 2,95
bilhões a R$ 5,60 bilhões. A dívida líquida fica em 48,6% da receita, abaixo dos 200%. -/
theorem divida_pulou :
    dc2025 - dcSegundo2025 > 3450000000 ∧ precatorios2025 - precatoriosSegundo2025 > 2645000000 ∧
    dcl2025 < 49 / 100 * rclDivida2025 := by native_decide

/-- **Achado: o caixa fecha em zero exato.** Em dezembro de 2025, caixa bruto de
R$ 1.549.181.365,36, menos restos a pagar processados de R$ 750.866.596,13 e depósitos de
R$ 798.314.769,23: sobra R$ 0,00. Em dezembro de 2024, outra vez R$ 0,00. Em abril e agosto, sobrava
dinheiro (R$ 267 milhões e R$ 390 milhões). **Nossa leitura:** o manual do Tesouro manda mostrar
zero quando falta caixa; se for isso, o Estado fechou os dois anos devendo mais do que tinha. -/
theorem caixa_zero :
    (154918136536 : Rat) / 100 - 75086659613 / 100 - 79831476923 / 100 = 0 ∧
    (153633108482 : Rat) / 100 - 102563216382 / 100 - 510698921 = 0 ∧
    (183556460024 : Rat) / 100 - 96198395485 / 100 - 60651616932 / 100 > 267000000 := by
  native_decide

def saude2025 : Rat := 219679323448 / 100

/-- Saúde: 12,37% declarados (mínimo 12%): folga de uns R$ 63 a 68 milhões num gasto de R$ 2,2
bilhões. Educação: 27,46%. -/
theorem folga_saude :
    saude2025 - 12 / (12375 / 1000) * saude2025 > 63000000 ∧
    saude2025 - 12 / (12365 / 1000) * saude2025 < 68000000 := by native_decide

end Estados.RN
