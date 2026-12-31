import Legislacao.Rpps
import Legislacao.Patrimonio

/-!
# Minas Gerais: ICMS, IPVA, ITCD, previdência dos servidores, gasto e dívida

Textos lidos em 15/12/2026 (detalhes e links em `estados/MG.md`):

- **ICMS:** Lei 6.763/1975, art. 12 (alíquotas), art. 12-A (adicional do Fundo de Erradicação da
  Miséria, FEM) e Tabela F, no texto atualizado da ALMG. CF art. 152, art. 155 § 2º, art. 158, IV;
  ADCT art. 82 § 1º; CTN art. 18-A (LC 194/2022).
- **IPVA:** Lei 14.937/2003, arts. 3º (isenções), 10 (alíquotas) e 17 (metade para a cidade), ALMG.
  CF art. 155, § 6º, III, e (EC 137/2025). Ufemg de 2026: R$ 5,7899 (Resolução SEF 5.969/2025).
- **ITCD:** Lei 14.941/2003, arts. 3º (isenções), 10 (5%) e 11 (doações somadas em 3 anos), ALMG.
  LC 227/2026, arts. 155 e 156.
- **Previdência:** LC estadual 64/2002, art. 28 (redação da LC 156/2020), arts. 28-A e 30, ALMG.
- **Gasto e dívida:** LRF arts. 19, 20, 22, 59; LC 141, art. 6º (12% em saúde, na redação da
  LC 227); CF art. 212; LC 159/2017 (Regime de Recuperação Fiscal), arts. 2º, 8º e 9º;
  LC 212/2025 (Propag), arts. 4º, 5º e 7º; Lei estadual 25.282/2025 (adesão ao Propag), ALMG.
- **Dados:** RGF do 3º quadrimestre de 2025 (Anexos 1 e 2, Poder Executivo) e RREO do 6º bimestre
  de 2025 (Anexo 14), API do Siconfi, baixados em 15/12/2026.

Valores em reais. `Rat` para não perder centavo.
-/

namespace Estados.MG

/-! ## 1. ICMS -/

/-- Alíquota geral das operações internas: 18% (art. 12, I, d.1). Não mudou desde 1991. -/
def geral : Rat := 18/100

/-- Os produtos que o módulo acompanha. -/
inductive Produto
  | outro                -- tudo o que não tem alíquota própria (18%)
  | energiaResidencial   -- art. 12, I, g.2: 30%
  | energiaComercial     -- Tabela F, item 12: 25%
  | telecom              -- art. 12, I, j: 25% desde 2023
  | gasolina             -- art. 12, I, h: 31%
  | etanol               -- art. 12, I, i: 16%
  | diesel               -- sem alínea própria: 18% (o § 9º autoriza reduzir até 12%)
  | querosenoAviacao     -- Tabela F, item 9: 25%
  | bebidaAlcoolica      -- art. 12, I, g.1: 30% (exceto aguardente)
  | refrigerante         -- 18%
  | cigarroBox           -- 18% (o § 14 autoriza subir até 30% por regulamento)
  | cigarroMaco          -- 18%, e fica FORA do adicional do FEM
  | arma                 -- Tabela F, item 3: 25%
  | perfume              -- Tabela F, item 6: 25% (o § 11 autoriza reduzir até 18%)
  | celular              -- 18%
  | arrozFeijao          -- art. 12, I, b.1: 12%
  | medicamento          -- art. 12, I, b.5: 12%
  deriving DecidableEq, Repr

open Produto

/-- A alíquota que o **texto da lei** traz hoje (ALMG, 15/12/2026), sem o adicional. -/
def aliquotaLei : Produto → Rat
  | energiaResidencial => 30/100
  | energiaComercial => 25/100
  | telecom => 25/100
  | gasolina => 31/100
  | etanol => 16/100
  | querosenoAviacao => 25/100
  | bebidaAlcoolica => 30/100
  | arma => 25/100
  | perfume => 25/100
  | arrozFeijao => 12/100
  | medicamento => 12/100
  | _ => 18/100

/-- CTN art. 18-A (LC 194/2022): combustíveis, gás natural, energia elétrica, comunicações e
transporte coletivo são essenciais e não podem ter alíquota acima da geral. -/
def essencial : Produto → Bool
  | energiaResidencial | energiaComercial | telecom | gasolina | etanol | diesel
  | querosenoAviacao => true
  | _ => false

/-- O que a LC 194 deixa cobrar: nos essenciais, no máximo a geral. -/
def tetoLC194 (p : Produto) : Rat := if essencial p then min (aliquotaLei p) geral else aliquotaLei p

/-- **Achado.** O texto da lei mineira ainda traz cinco alíquotas de essenciais acima dos 18%:
luz de casa (30%), luz do comércio (25%), telefone e internet (25%), gasolina (31%) e querosene de
avião (25%). Para luz de casa e telefone o STF declarou a alínea inconstitucional (ADI 7116, com
efeito a partir de 2024); a ALMG mostra a anotação, mas o número continua no texto. -/
theorem essenciais_acima_do_geral :
    [energiaResidencial, energiaComercial, telecom, gasolina, querosenoAviacao].all
      (fun p => essencial p && decide (aliquotaLei p > geral)) = true := by native_decide

/-- Etanol (16%) e diesel (18%) já cabem no teto. -/
theorem etanol_diesel_cabem : tetoLC194 etanol = aliquotaLei etanol ∧
    tetoLC194 diesel = aliquotaLei diesel := by native_decide

/-- O ICMS é cobrado "por dentro": a alíquota vale sobre o preço que já inclui o imposto. Sobre o
preço sem imposto, a carga é `a / (1 − a)`. -/
def porFora (a : Rat) : Rat := a / (1 - a)

/-- Pela letra da lei, a gasolina pagaria 31% por dentro, que são 44,9% sobre o preço sem imposto
(31/69); a luz de casa, 30% por dentro, 42,9% (3/7). Com o teto da LC 194, 18% por dentro são
22,0% por fora (9/41). -/
theorem gasolina_por_fora : porFora (aliquotaLei gasolina) = 31/69 ∧
    porFora (aliquotaLei energiaResidencial) = 3/7 ∧ porFora geral = 9/41 := by native_decide

/-! ### O adicional do Fundo de Erradicação da Miséria (art. 12-A) -/

/-- Os produtos com o adicional de 2 pontos (art. 12-A, I a XI). Cigarro **em maço** fica fora
(inciso II: "cigarros, exceto os embalados em maço"). -/
def temFEM : Produto → Bool
  | bebidaAlcoolica | refrigerante | cigarroBox | arma | perfume | celular => true
  | _ => false

/-- Art. 12-A, caput: o adicional vale "até 31 de dezembro de 2026". -/
def adicionalFEM (p : Produto) (ano : Nat) : Rat :=
  if temFEM p ∧ ano ≤ 2026 then 2/100 else 0

def aliquotaTotal (p : Produto) (ano : Nat) : Rat := aliquotaLei p + adicionalFEM p ano

/-- **O adicional acaba daqui a 16 dias.** A cerveja paga 32% em 2026 e, sem lei nova, 30% em
2027; o refrigerante, de 20% para 18%. -/
theorem fem_acaba_em_2026 :
    aliquotaTotal bebidaAlcoolica 2026 = 32/100 ∧ aliquotaTotal bebidaAlcoolica 2027 = 30/100 ∧
    aliquotaTotal refrigerante 2026 = 20/100 ∧ aliquotaTotal refrigerante 2027 = 18/100 := by
  native_decide

/-- O mesmo cigarro paga 2 pontos a menos se vier em maço em vez de caixinha (box): num maço de
R$ 10, R$ 0,20. -/
theorem maco_paga_menos :
    (aliquotaTotal cigarroBox 2026 - aliquotaTotal cigarroMaco 2026) * 10 = 2/10 := by native_decide

/-- Repartição: a cidade fica com 25% do ICMS (CF art. 158, IV), mas **não do adicional** (ADCT
art. 82, § 1º: "não se aplicando, sobre este percentual, o disposto no art. 158, IV"). -/
def cotaCidade (p : Produto) (_ano : Nat) (preco : Rat) : Rat := 1/4 * (aliquotaLei p * preco)

/-- Numa cerveja de R$ 100 em 2026, o estado arrecada R$ 32; a cidade recebe R$ 7,50, não R$ 8. -/
theorem cerveja_cidade : aliquotaTotal bebidaAlcoolica 2026 * 100 = 32 ∧
    cotaCidade bebidaAlcoolica 2026 100 = 15/2 := by native_decide

/-- Em geral: com adicional, a parte da cidade é menos de 1/4 do que o estado arrecada. -/
theorem adicional_nao_divide (a d preco : Rat) (hd : 0 < d) (hp : 0 < preco) :
    1/4 * (a * preco) < 1/4 * ((a + d) * preco) := by
  have : 0 < d * preco := Rat.mul_pos hd hp
  grind

/-! ## 2. IPVA (Lei 14.937/2003) -/

inductive Veiculo
  | carro              -- inciso I: 4%
  | furgaoCabineSimples -- inciso II: 3%
  | carroLocadora      -- inciso III: 1%
  | onibusCaminhaoAviao -- inciso IV: 1% (ônibus, micro-ônibus, caminhão e aeronave)
  | moto               -- inciso V: 2%
  | barco              -- inciso VI: 3%
  | carroAluguel       -- inciso VII: 2% (táxi de empresa; o táxi de autônomo é isento)
  | caminhaoLocadora   -- inciso IX: 0,5%
  deriving DecidableEq, Repr

def aliquotaIpva : Veiculo → Rat
  | .carro => 4/100
  | .furgaoCabineSimples => 3/100
  | .carroLocadora => 1/100
  | .onibusCaminhaoAviao => 1/100
  | .moto => 2/100
  | .barco => 3/100
  | .carroAluguel => 2/100
  | .caminhaoLocadora => 5/1000

/-- Ufemg de 2026 (Resolução SEF 5.969/2025): R$ 5,7899. -/
def ufemg : Rat := 57899 / 10000

/-- Art. 3º, XIX (Lei 25.378/2025): carro **novo fabricado em Minas**, elétrico, híbrido, a gás ou
só a etanol, de até 36.000 Ufemgs, não paga. Em 2026: R$ 208.436,40. -/
def limiteVerde : Rat := 36000 * ufemg

theorem limite_verde_2026 : limiteVerde = 20843640 / 100 := by native_decide

/-- Os dados do veículo que mudam o imposto. -/
structure Carro where
  tipo : Veiculo
  valor : Rat
  idade : Nat
  novoVerdeMineiro : Bool   -- novo, fabricado em MG, elétrico/híbrido/gás/etanol

/-- Ao pé da letra da lei estadual (que não tem a regra dos 20 anos; só isenta carro de coleção
com 30 anos ou mais, art. 3º, VII). -/
def ipvaLei (c : Carro) : Rat :=
  if c.novoVerdeMineiro ∧ c.valor ≤ limiteVerde then 0
  else if c.idade ≥ 30 then 0
  else aliquotaIpva c.tipo * c.valor

/-- Com a Constituição (EC 137/2025): carro de passeio, caminhonete e misto com 20 anos ou mais
não pagam. Vale mesmo sem a lei mineira mudar. -/
def ipva (c : Carro) : Rat :=
  if c.idade ≥ 20 ∧ (c.tipo = .carro ∨ c.tipo = .furgaoCabineSimples) then 0 else ipvaLei c

/-- **Degrau.** Um carro elétrico novo, feito em Minas, de R$ 208.436,40 não paga nada; com
R$ 1 a mais, paga 4% do valor inteiro: R$ 8.337,50. -/
theorem degrau_carro_verde :
    ipva ⟨.carro, limiteVerde, 0, true⟩ = 0 ∧
    ipva ⟨.carro, limiteVerde + 1, 0, true⟩ = 1042187 / 125 := by native_decide

/-- O mesmo elétrico de R$ 150 mil paga R$ 6 mil se for feito em outro estado e nada se for feito
em Minas. **Nossa leitura:** a CF, art. 152, proíbe ao estado "estabelecer diferença tributária
entre bens ... em razão de sua procedência"; não vimos decisão sobre este inciso. -/
theorem procedencia : ipva ⟨.carro, 150000, 0, false⟩ = 6000 ∧
    ipva ⟨.carro, 150000, 0, true⟩ = 0 := by native_decide

/-- Avião particular paga 1%, carro 4%: um jatinho de R$ 10 milhões paga R$ 100 mil; R$ 10
milhões em carros pagariam R$ 400 mil. O barco paga 3%. -/
theorem aviao_paga_um_quarto :
    ipva ⟨.onibusCaminhaoAviao, 10000000, 5, false⟩ = 100000 ∧
    ipva ⟨.carro, 10000000, 5, false⟩ = 400000 := by native_decide

/-- Locadora: o mesmo carro de R$ 100 mil paga R$ 4 mil de uma pessoa e R$ 1 mil de uma locadora.
Caminhão de locadora grande: 0,5%. -/
theorem locadora_paga_um_quarto :
    ipva ⟨.carro, 100000, 2, false⟩ = 4000 ∧ ipva ⟨.carroLocadora, 100000, 2, false⟩ = 1000 := by
  native_decide

/-- A lei mineira não acompanhou a EC 137: pela letra dela, um carro de R$ 15 mil com 25 anos
pagaria R$ 600; pela Constituição, nada. -/
theorem lei_atrasada_20_anos : ipvaLei ⟨.carro, 15000, 25, false⟩ = 600 ∧
    ipva ⟨.carro, 15000, 25, false⟩ = 0 := by native_decide

/-- Art. 17: metade fica com a cidade onde o veículo é licenciado. -/
def cotaCidadeIpva (arrecadado : Rat) : Rat := arrecadado / 2

/-! ## 3. ITCD (Lei 14.941/2003) -/

/-- Art. 10: 5% sobre tudo, herança ou doação. -/
def itcd (b : Rat) : Rat := 5/100 * b

/-- Art. 3º, II, a: doação de até 10.000 Ufemgs (R$ 57.899 em 2026) é isenta. -/
def isencaoDoacao : Rat := 10000 * ufemg

def itcdDoacao (b : Rat) : Rat := if b ≤ isencaoDoacao then 0 else itcd b

/-- **Degrau.** Doar R$ 57.899 não paga nada; doar R$ 57.900 paga R$ 2.895. -/
theorem degrau_doacao : isencaoDoacao = 57899 ∧ itcdDoacao 57899 = 0 ∧ itcdDoacao 57900 = 2895 := by
  native_decide

/-- **Não é progressivo.** Com alíquota única, quatro herdeiros de R$ 1 milhão pagam o mesmo que
um herdeiro de R$ 4 milhões. A CF (art. 155, § 1º, VI, EC 132) e a LC 227 (art. 156) mandam ser
progressivo pelo valor do quinhão, por faixas. -/
theorem nao_progressivo (b : Rat) (n : Nat) (hn : 0 < n) : n * itcd (b / n) = itcd b := by
  simp only [itcd]
  have : (n : Rat) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
  grind

/-- Com 5% fixos, a lei respeita o teto de 8% do Senado. -/
theorem cabe_no_teto (b : Rat) (h : 0 ≤ b) : itcd b ≤ 8/100 * b := by simp only [itcd]; grind

/-- Art. 10, parágrafo único, II: o governo **pode** dar desconto de até 50% na doação de até
90.000 Ufemgs (R$ 521.091). Se der o máximo, há outro degrau: R$ 1 a mais de doação custa mais
de R$ 13 mil de imposto. -/
def itcdDoacaoComDesconto (b : Rat) : Rat :=
  if b ≤ isencaoDoacao then 0 else if b ≤ 90000 * ufemg then itcd b / 2 else itcd b

theorem degrau_desconto :
    itcdDoacaoComDesconto 521091 = 521091 / 40 ∧ itcdDoacaoComDesconto 521092 = 130273 / 5 := by
  native_decide

/-! ## 4. Previdência dos servidores (LC 64/2002, art. 28) -/

/-- A tabela da lei, faixa por faixa (§ 3º), com os valores escritos nela (de 2020; o § 5º manda
corrigir pelo índice do INSS, e a tabela corrigida de 2026 não foi lida): 11% até R$ 1.500; 12%,
13%, 14%, 15% a cada R$ 1.000; 15,5% até R$ 6.101,06; 16% acima. -/
def faixas (s : Rat) : Rat :=
  if s ≤ 1500 then 11/100 * s
  else if s ≤ 2500 then 165 + 12/100 * (s - 1500)
  else if s ≤ 3500 then 285 + 13/100 * (s - 2500)
  else if s ≤ 4500 then 415 + 14/100 * (s - 3500)
  else if s ≤ 5500 then 555 + 15/100 * (s - 4500)
  else if s ≤ 610106/100 then 705 + 155/1000 * (s - 5500)
  else 705 + 155/1000 * (610106/100 - 5500) + 16/100 * (s - 610106/100)

/-- Sem degrau: R$ 100 a mais de salário custam entre R$ 11 e R$ 16. -/
theorem sem_degrau (s h : Rat) (hh : 0 ≤ h) :
    11/100 * h ≤ faixas (s + h) - faixas s ∧ faixas (s + h) - faixas s ≤ 16/100 * h := by
  simp only [faixas]
  repeat' split
  all_goals grind

/-- Exemplos: com R$ 5 mil o servidor mineiro paga R$ 630 e o da União R$ 501,51; com R$ 40 mil,
o mineiro paga R$ 6.221,99 e o da União R$ 6.343,14. -/
theorem exemplos_contra_uniao :
    faixas 5000 = 630 ∧ Rpps.faixas 5000 = 626893 / 1250 ∧
    faixas 40000 = 62219947 / 10000 ∧ Rpps.faixas 40000 = 15857841 / 2500 := by native_decide

/-- **Tabela de Minas × tabela da União:** acima de R$ 36 mil por mês, o servidor de Minas paga menos
que o da União, mesmo com os valores de 2020 da tabela (corrigidos, as faixas sobem e ele pagaria
ainda menos). A própria LC 64 (art. 28, § 2º) e a EC 103 (art. 9º, § 4º) dizem que o estado com
déficit não pode cobrar alíquota menor que a da União, mas a conta não é salário a salário
(`quando_chega_a_14`). -/
theorem abaixo_da_uniao (s : Rat) (h : 36000 ≤ s) : faixas s < Rpps.faixas s := by
  simp only [faixas, Rpps.faixas, Inss.faixas, Inss.descontoMaximo, Inss.minimo, Inss.fim2,
    Inss.fim3, Inss.teto, Rpps.fim5, Rpps.fim6, Rpps.fim7]
  repeat' split
  all_goals grind

/-- **Onde a tabela chega a 14%:** quem ganha até R$ 8.900 paga menos de 14% do salário; quem ganha
R$ 8.901 ou mais, mais de 14%. É o que importa para o piso da EC 103: pela Portaria MTP 1.467/2022
(art. 11, § 1º, II), a tabela tem de arrecadar, de todos juntos, pelo menos o que 14% arrecadariam
(`Rpps.tabelaVale`). Depende de quantos ganham de cada lado; não temos a folha para fazer a conta. -/
theorem quando_chega_a_14 (s : Rat) (h0 : 0 < s) :
    (s ≤ 8900 → faixas s < 14/100 * s) ∧ (8901 ≤ s → 14/100 * s < faixas s) := by
  simp only [faixas]
  constructor <;> intro h <;> (repeat' split) <;> grind

/-- Em R$ 35.900 ainda paga mais: o cruzamento fica perto de R$ 35.962. -/
theorem ainda_acima_em_35900 : Rpps.faixas 35900 < faixas 35900 := by native_decide

/-- Art. 28, § 1º: aposentado e pensionista pagam sobre o que passa de **três salários mínimos**
(R$ 4.863 em 2026); na União, só sobre o que passa do teto do INSS (R$ 8.475,55). -/
def tresMinimos : Rat := 3 * Inss.minimo

/-- Leitura A: a tabela vale sobre o benefício inteiro, e se tira o pedaço até 3 mínimos. -/
def aposentadoA (s : Rat) : Rat := if s ≤ tresMinimos then 0 else faixas s - faixas tresMinimos
/-- Leitura B: a tabela começa do zero sobre o que passa de 3 mínimos (11% no primeiro real). -/
def aposentadoB (s : Rat) : Rat := if s ≤ tresMinimos then 0 else faixas (s - tresMinimos)

/-- Aposentado com R$ 8 mil: na União, nada; em Minas, R$ 492,54 (leitura A) ou R$ 367,81
(leitura B). O texto ("incidirá alíquota ... sobre os proventos ... que supere três salários
mínimos", com a tabela "faixa por faixa") admite as duas. -/
theorem aposentado_8000 :
    Rpps.aposentado 8000 = 0 ∧ aposentadoA 8000 = 4925447 / 10000 ∧
    aposentadoB 8000 = 36781 / 100 := by native_decide

/-- Art. 28, § 4º: o estado paga o dobro do servidor (como a União). Mais o art. 28-A: até 22%
"suplementar" para cobrir déficit. -/
def patronal (servidor : Rat) : Rat := 2 * servidor

theorem patronal_igual_uniao (c : Rat) : patronal c = Rpps.parteDaUniao c := by
  simp [patronal, Rpps.parteDaUniao]

/-! ## 5. Gasto e dívida -/

/-- Situação de um Poder diante do limite de pessoal (LRF arts. 20, 22 e 59): `lim` em fração da
receita corrente líquida (49% para o Executivo estadual, art. 20, II, c). -/
inductive Situacao | dentro | alerta | prudencial | acima
  deriving DecidableEq, Repr

def situacao (lim d rcl : Rat) : Situacao :=
  if d > lim * rcl then .acima
  else if d > 95/100 * (lim * rcl) then .prudencial
  else if d > 90/100 * (lim * rcl) then .alerta
  else .dentro

/-- RGF do Executivo de MG, 3º quadrimestre de 2025 (Siconfi): despesa total com pessoal
R$ 53.869.167.715,23 sobre receita corrente líquida ajustada de R$ 111.722.744.769,94. -/
def dtp2025 : Rat := 5386916771523 / 100
def rcl2025 : Rat := 11172274476994 / 100

/-- **Minas fechou 2025 acima do limite prudencial** (48,22% contra 46,55%), a menos de um
ponto do máximo de 49%. Acima do prudencial, a LRF (art. 22, parágrafo único) proíbe aumento,
cargo novo, contratação (salvo reposição em educação, saúde e segurança) e hora extra. -/
theorem mg_prudencial_2025 : situacao (49/100) dtp2025 rcl2025 = .prudencial := by native_decide

/-- Quanto falta até o máximo: R$ 875 milhões (0,78% da receita). -/
theorem folga_ate_o_maximo : 49/100 * rcl2025 - dtp2025 = 4374886110203 / 5000 := by native_decide

/-- Dívida (RGF Anexo 2, 3º quadrimestre de 2025): dívida consolidada líquida de
R$ 187.101.497.500,28 sobre RCL ajustada de R$ 111.728.299.446,62 (167%). O limite do Senado
(Resolução 40/2001, como o RGF mostra) é 2 vezes a receita; o alerta, 1,8 vez. -/
def dcl2025 : Rat := 18710149750028 / 100
def rclDivida2025 : Rat := 11172829944662 / 100

theorem divida_abaixo_do_alerta : dcl2025 < 18/10 * rclDivida2025 ∧
    167/100 * rclDivida2025 < dcl2025 ∧ dcl2025 < 168/100 * rclDivida2025 := by native_decide

/-- Saúde (LC 141, art. 6º: 12%) e educação (CF, art. 212: 25%), como o governo declarou no RREO
Anexo 14 de 2025: 12,29% e 25,53%. Cumpre, com 0,29 e 0,53 ponto de folga. -/
theorem minimos_2025 : (12 : Rat) ≤ 1229/100 ∧ (25 : Rat) ≤ 2553/100 := by native_decide

/-! ### O Regime de Recuperação Fiscal (LC 159/2017), em que Minas estava -/

/-- Art. 9º, § 1º: no 1º ano o estado paga 0% das parcelas da dívida com a União; a parte paga
"aumentará pelo menos 11,11 pontos percentuais a cada exercício". No ano `k` (1 a 9), o mínimo: -/
def parteMinimaRRF (k : Nat) : Rat := (k - 1 : Nat) * (1111 / 10000)

/-- **A conta não fecha.** O regime dura até 9 anos (art. 2º, § 6º): no 9º ano o estado paga
88,88% da parcela; mesmo no 10º, 99,99%, nunca 100%. O 11,11 é 1/9 arredondado para baixo. -/
theorem rrf_nao_chega_a_100 : parteMinimaRRF 9 = 8888/10000 ∧ parteMinimaRRF 10 = 9999/10000 ∧
    parteMinimaRRF 10 < 1 := by native_decide

/-- Somando os 9 anos, o estado paga no mínimo 44,44% do que devia nesse tempo; o resto vira
dívida nova (art. 9º-A). -/
theorem rrf_media : ((List.range 9).map (fun i => parteMinimaRRF (i + 1))).sum = 39996/10000 := by
  native_decide

/-- Vedações do regime (art. 8º), as que mais pesam. -/
inductive VedacaoRRF
  | aumentoDeSalario | cargoNovo | concurso | despesaObrigatoriaNova
  | beneficioFiscalNovo | reduzirImposto | operacaoDeCredito
  deriving DecidableEq, Repr

/-- Art. 2º, § 1º, V: a despesa primária só cresce com a inflação (IPCA). -/
def tetoRRF (despesaAnterior ipca : Rat) : Rat := despesaAnterior * (1 + ipca)

/-! ### O Propag (LC 212/2025), para onde Minas pediu para ir

Lei estadual 25.282/2025 autorizou a adesão e o fim do RRF. **O órgão diz** (SEF/MG, 06/11/2025):
pedido enviado com abatimento de 20% da dívida, IPCA + 0% de juros, 1% do saldo ao Fundo de
Equalização Federativa e 1% em investimentos. Não conferimos se o aditivo foi assinado. -/

/-- Art. 5º: juros reais conforme a entrada (redução da dívida) e as contrapartidas. -/
def jurosReais (reducao : Rat) (fundo investe : Rat) : Rat :=
  if 20/100 ≤ reducao ∧ 1/100 ≤ fundo ∧ 1/100 ≤ investe then 0
  else if 20/100 ≤ reducao ∧ 1/100 ≤ fundo then 1/100
  else 2/100

theorem opcao_de_minas : jurosReais (20/100) (1/100) (1/100) = 0 := by native_decide

/-- Art. 4º, § 6º: quem estava no RRF até 2024 paga 20%, 40%, 60%, 80% e 100% das parcelas nos
cinco primeiros anos; a diferença volta para a dívida. -/
def parteNoAno (k : Nat) : Rat := if k ≥ 5 then 1 else k * (20/100)

/-- Parcela anual (em reais de hoje, porque a correção é o IPCA) com juros reais zero: o saldo
dividido por 30 anos (art. 4º: 360 meses). -/
def parcelaAnualZero (saldo : Rat) : Rat := saldo / 30

/-- **O órgão diz** que a dívida era de R$ 181 bilhões; com 20% abatidos, sobram R$ 144,8 bi.
Com juros zero: R$ 4,83 bi por ano (R$ 402 milhões por mês); no 1º ano, só 20% disso (R$ 965
milhões). As contrapartidas (1% + 1% do saldo) somam R$ 2,9 bi no 1º ano: **no 1º ano, Minas põe
três vezes mais no fundo e nos investimentos obrigatórios do que na dívida.** -/
theorem propag_minas :
    parcelaAnualZero (181000000000 * 8/10) = 4826666666 + 2/3 ∧
    parteNoAno 1 * parcelaAnualZero (181000000000 * 8/10) = 965333333 + 1/3 ∧
    (2/100 : Rat) * (181000000000 * 8/10) = 2896000000 := by native_decide

/-- Art. 7º: enquanto tiver benefício de dívida, a despesa primária cresce no máximo o IPCA mais
0%, 50% ou 70% do crescimento real da receita (sem crescimento real, só o IPCA; com resultado
primário positivo, 70%). -/
def tetoPropag (despesa ipca crescReal : Rat) (primarioPositivo : Bool) : Rat :=
  despesa * (1 + ipca + (if crescReal ≤ 0 then 0 else if primarioPositivo then 7/10 * crescReal
    else 1/2 * crescReal))

/-- O teto do Propag nunca é mais apertado que o do RRF (só IPCA). -/
theorem propag_mais_folgado (d i c : Rat) (b : Bool) (hd : 0 ≤ d) :
    tetoRRF d i ≤ tetoPropag d i c b := by
  simp only [tetoRRF, tetoPropag]
  split
  · grind
  · split
    · have : 0 ≤ d * (7/10 * c) := Rat.mul_nonneg hd (by grind)
      grind
    · have : 0 ≤ d * (1/2 * c) := Rat.mul_nonneg hd (by grind)
      grind

end Estados.MG
