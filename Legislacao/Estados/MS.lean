import Legislacao.Icms
import Legislacao.Patrimonio
import Legislacao.Rpps
import Legislacao.Estados.GO
import Legislacao.Estados.SP
import Legislacao.Estados.PR
import Legislacao.Estados.MT

/-!
# Mato Grosso do Sul: ICMS, IPVA, ITCD, previdência dos servidores, pessoal e dívida

Textos lidos em 15/12/2026, no texto compilado do Governo do Estado (base de legislação da
Secretaria de Governo, `aacpdappls.net.ms.gov.br`), que marca o revogado com `<s>` (riscado) e
avisa com "OBS" quando um texto ainda vai valer (detalhes e links em `estados/MS.md`).

- **ICMS, IPVA e ITCD:** Lei 1.810/1997 (Código Tributário), arts. 41 e 41-A (ICMS), 126 e 129
  (ITCD), 152 a 157 (IPVA). Com as Leis 6.654, de 25/11/2026 (IPVA), 6.666, de 10/12/2026 (ICMS), e
  6.678, de 16/12/2026 (ITCD), esta lida em 31/12/2026 no Diário Oficial de 17/12/2026.
- **Previdência:** Lei 3.150/2005, arts. 19-A, 19-C, 22-A e 23 (LC 274/2020, Lei 6.339/2024).
- **Dados:** Siconfi (Tesouro), RGF do 3º quadrimestre e RREO Anexo 14 de 2025.

Valores em reais, salvo quando dito.
-/

namespace Estados.MS

/-! ## 1. ICMS (Lei 1.810/1997, arts. 41 e 41-A) -/

/-- Momento da lei: até 10/3/2027 e a partir de 11/3/2027 (Lei 6.666, de 10/12/2026). -/
inductive Quando where
  | ate10mar2027
  | desde11mar2027
  deriving DecidableEq, Repr

/-- Art. 41, III: 17% até 10/3/2027; 19% a partir de 11/3/2027. No inciso III estão também a luz, a
comunicação e o etanol. -/
def geral : Quando → Rat
  | .ate10mar2027 => 17/100
  | .desde11mar2027 => 19/100

inductive Produto where
  | outro | energia | comunicacao | etanol   -- art. 41, III
  | joia                                     -- art. 41, III, mais 2 (art. 41-A, I, "e")
  | perfume                                  -- art. 41, IV, "c": 20%, mais 2
  | cosmeticoOuRefrigerante                  -- art. 41, IV, "c": 20%
  | arma                                     -- art. 41, V: 25%, mais 2
  | barco                                    -- art. 41, V: 25%
  | bebidaOuFumo                             -- art. 41, VIII: 28%, mais 2
  deriving DecidableEq, Repr

/-- Art. 41-A: 2 pontos para o Fundo Estadual de Combate e Erradicação da Pobreza (FECOMP) em arma,
fogos, bebida alcoólica, cigarro, joia, peleteria, perfume e obra de arte. -/
def fundo : Produto → Rat
  | .joia | .perfume | .arma | .bebidaOuFumo => 2/100
  | _ => 0

def essencial : Produto → Bool
  | .energia | .comunicacao | .etanol => true
  | _ => false

def aliquota (q : Quando) (p : Produto) : Rat :=
  (match p with
   | .outro | .energia | .comunicacao | .etanol | .joia => geral q
   | .perfume | .cosmeticoOuRefrigerante => 20/100
   | .arma | .barco => 25/100
   | .bebidaOuFumo => 28/100) + fundo p

/-- **Provado:** o fundo só pega produto que não é essencial (ADCT, art. 82), e luz, comunicação e
etanol pagam a geral, antes e depois da alta (LC 194). -/
theorem fundo_so_em_superfluo : ∀ p : Produto, 0 < fundo p → essencial p = false := by
  intro p h; cases p <;> simp_all [fundo, essencial] <;> native_decide

theorem essencial_na_geral : ∀ (q : Quando) (p : Produto), essencial p = true →
    aliquota q p = geral q := by
  intro q p h; cases q <;> cases p <;> simp_all [essencial] <;> native_decide

/-- **A alta de 11/3/2027:** num produto de R$ 100, de R$ 17 para R$ 19. Numa conta de luz de
R$ 200, de R$ 34 para R$ 38. A lei saiu em dezembro de 2026 e vale 90 dias depois, no ano seguinte:
cumpre as duas esperas da Constituição (art. 150, III, "b" e "c"). -/
theorem alta_de_2027 :
    aliquota .ate10mar2027 .outro * 100 = 17 ∧ aliquota .desde11mar2027 .outro * 100 = 19 ∧
    aliquota .ate10mar2027 .energia * 200 = 34 ∧ aliquota .desde11mar2027 .energia * 200 = 38 := by
  native_decide

/-- Bebida e cigarro pagam 30%; nada passa disso. Depois da alta, o perfume (22%) e o cosmético e o
refrigerante (20%) ficam quase na geral (19%). -/
theorem maior_aliquota :
    aliquota .ate10mar2027 .bebidaOuFumo = 30/100 ∧
    (∀ (q : Quando) (p : Produto), aliquota q p ≤ 30/100) ∧
    aliquota .desde11mar2027 .cosmeticoOuRefrigerante - geral .desde11mar2027 = 1/100 := by
  refine ⟨by native_decide, ?_, by native_decide⟩
  intro q p; cases q <;> cases p <;> native_decide

/-- Depois da alta, o MS passa a cobrar mais que os vizinhos no produto comum: 19% contra 17% no
MT, 18% em SP, 19% em Goiás e 19,5% no Paraná. Antes, só o MT cobrava igual. -/
theorem vizinhos :
    geral .ate10mar2027 = MT.geral ∧ geral .desde11mar2027 > MT.geral ∧
    geral .desde11mar2027 > SP.geral ∧ geral .desde11mar2027 = GO.geral ∧
    geral .desde11mar2027 < PR.geral := by native_decide

theorem consumidor_paga_a_do_ms (q : Quando) (i p1 p2 : Rat) :
    Icms.origem i p1 + Icms.destino i (geral q) p1 p2 = geral q * p2 :=
  Icms.total_e_do_destino i (geral q) p1 p2

/-! ## 2. IPVA (Lei 1.810/1997, arts. 152 a 157) -/

inductive Veiculo where
  | carro           -- art. 157, I, "b": 5% até 2026, 3% desde 2027
  | carroDiesel     -- art. 157, I, "c": 6% até 2026 (revogada), 3% desde 2027
  | caminhao        -- art. 157, I, "a": 3% até 2026, 1,5% desde 2027
  | moto            -- art. 157, III: 2%
  deriving DecidableEq, Repr

def dePassageiros : Veiculo → Bool
  | .caminhao => false
  | _ => true

/-- Art. 157 com a Lei 6.654, de 25/11/2026. -/
def aliquotaIpva (ano : Nat) : Veiculo → Rat
  | .carro => if ano ≤ 2026 then 5/100 else 3/100
  | .carroDiesel => if ano ≤ 2026 then 6/100 else 3/100
  | .caminhao => if ano ≤ 2026 then 3/100 else 15/1000
  | .moto => 2/100

/-- Art. 152, parágrafo único, I, "c", 3: isento com mais de 15 anos de fabricação (desde 2022;
entre 2016 e 2021 eram 20). Art. 154: pessoa com deficiência paga 40% (redução de 60%). -/
def ipvaLei (ano : Nat) (v : Veiculo) (pcd : Bool) (idade : Nat) (valor : Rat) : Rat :=
  if idade > 15 then 0
  else (if pcd then 40/100 else 1) * (aliquotaIpva ano v * valor)

def ipvaCF (ano : Nat) (v : Veiculo) (pcd : Bool) (idade : Nat) (valor : Rat) : Rat :=
  if idade ≥ 20 ∧ dePassageiros v then 0 else ipvaLei ano v pcd idade valor

/-- **Provado:** a lei do MS vai além da EC 137, e as duas contas dão sempre o mesmo. -/
theorem lei_cumpre_ec137 (ano : Nat) (v : Veiculo) (p : Bool) (idade : Nat) (x : Rat) :
    ipvaCF ano v p idade x = ipvaLei ano v p idade x := by
  simp only [ipvaCF, ipvaLei]
  by_cases h : idade ≥ 20
  · have : idade > 15 := by omega
    simp [this]
  · simp [h]

/-- **A queda de 2027:** o carro de R$ 100 mil pagava R$ 5.000 em 2026, o mais caro da região; paga
R$ 3.000 em 2027. A caminhonete a diesel de R$ 300 mil, de R$ 18.000 para R$ 9.000. -/
theorem queda_de_2027 :
    ipvaLei 2026 .carro false 3 100000 = 5000 ∧ ipvaLei 2027 .carro false 3 100000 = 3000 ∧
    ipvaLei 2026 .carroDiesel false 3 300000 = 18000 ∧
    ipvaLei 2027 .carroDiesel false 3 300000 = 9000 := by native_decide

/-- Em 2026, o carro de R$ 100 mil paga R$ 5.000 no MS, R$ 4.000 em SP, R$ 3.750 em Goiás, R$ 3.000
no MT. Em 2027, o MS fica igual ao MT. -/
theorem comparacao :
    ipvaLei 2026 .carro false 3 100000 > Patrimonio.ipvaSP false .outro 3 100000 ∧
    Patrimonio.ipvaSP false .outro 3 100000 = 4000 ∧
    GO.ipva .carroMaisDe100cv 3 0 false 100000 = 3750 ∧
    ipvaLei 2027 .carro false 3 100000 = MT.ipvaLei (.carro 1600) false 3 100000 := by
  native_decide

/-- **Degrau dos 15 anos:** o carro de R$ 15 mil paga R$ 450 em 2027 com 15 anos e nada com 16. -/
theorem degrau_15_anos : ipvaLei 2027 .carro false 15 15000 = 450 ∧
    ipvaLei 2027 .carro false 16 15000 = 0 := by native_decide

/-- Pessoa com deficiência: R$ 1.200 no carro de R$ 100 mil em 2027 (sem degrau de valor). -/
theorem pcd : ipvaLei 2027 .carro true 3 100000 = 1200 := by native_decide

/-! ## 3. ITCD (Lei 1.810/1997, arts. 126, 127-B e 129)

A Lei 6.678, de 16/12/2026, troca a alíquota única por faixas, para o que acontecer a partir de
1º/4/2027 (art. 5º, II). O texto compilado do Governo anota 1º/1/2027; seguimos o Diário Oficial. -/

/-! ### Até 31/3/2027 -/

/-- Art. 129: 6% na herança, 3% na doação. Uma alíquota só em cada caso. -/
def itcdHeranca (q : Rat) : Rat := 6/100 * q
def itcdDoacao (d : Rat) : Rat := 3/100 * d

/-- **Achado (nossa leitura): até 31/3/2027, o MS não cumpre a progressividade da EC 132.** Dividir a
herança não muda o imposto. A Lei 6.678 corrige isso a partir de 1º/4/2027
(`progressivo_em_2027`). -/
theorem nao_progressivo (b : Rat) (n : Nat) (hn : 0 < n) :
    n * itcdHeranca (b / n) = itcdHeranca b := by
  simp only [itcdHeranca]
  have : (n : Rat) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
  grind

theorem cabe_no_teto (b : Rat) (h : 0 ≤ b) :
    itcdHeranca b ≤ 8/100 * b ∧ itcdDoacao b ≤ 8/100 * b := by
  simp only [itcdHeranca, itcdDoacao]; constructor <;> grind

/-- Art. 126, III e § 4º: herança de até R$ 100 mil por herdeiro, isenta. Até 31/3/2027. -/
def heranca (q : Rat) : Rat := if q ≤ 100000 then 0 else itcdHeranca q

/-- **Degrau da herança, até 31/3/2027:** R$ 100.000 não pagam; R$ 100.000,01 pagam R$ 6.000. -/
theorem degrau_heranca : heranca 100000 = 0 ∧ heranca (10000001/100) > 6000 := by native_decide

/-- Art. 126, I e §§ 1º a 3º: doação de até R$ 100 mil, isenta. Nas doações "sucessivas" (mesmo
doador e donatário, no mesmo ano civil), a que passa do limite paga só sobre o excesso. Até
31/3/2027. -/
def doacaoUnica (d : Rat) : Rat := if d ≤ 100000 then 0 else itcdDoacao d

/-- A doação que vem depois de outras no mesmo ano: paga só sobre o que passa de R$ 100 mil. -/
def doacaoSucessiva (jaDoado d : Rat) : Rat :=
  itcdDoacao (max 0 (jaDoado + d - max jaDoado 100000))

/-- **Achado: até 31/3/2027, fatiar compensa, o contrário do que a LC 227 quer.** R$ 150 mil de uma
vez pagam R$ 4.500; em duas doações no mesmo ano (R$ 100 mil e R$ 50 mil), pagam R$ 1.500. E se a
segunda cair no ano seguinte, nada. A Lei 6.678 fecha isso dentro de 12 meses
(`fatiar_em_doze_meses`). -/
theorem fatiar_compensa :
    doacaoUnica 150000 = 4500 ∧
    doacaoUnica 100000 + doacaoSucessiva 100000 50000 = 1500 ∧
    doacaoUnica 100000 + doacaoUnica 50000 = 0 := by native_decide

/-! ### Desde 1º/4/2027 (Lei 6.678/2026) -/

/-- Art. 129, § 1º: na herança, 2% até R$ 50 mil, 4% de R$ 50 mil a R$ 100 mil e 6% acima, cada
alíquota só no seu pedaço. Conta o que cada herdeiro recebe (§ 4º, I). -/
def faixasHeranca2027 (q : Rat) : Rat :=
  Patrimonio.porFaixas 0 [(50000, 2/100), (100000, 4/100)] (6/100) q

/-- Art. 129, § 2º: na doação, 1%, 2% e 3%, nos mesmos pedaços. Conta o que a pessoa recebe de cada
doador (§ 4º, II). -/
def faixasDoacao2027 (d : Rat) : Rat :=
  Patrimonio.porFaixas 0 [(50000, 1/100), (100000, 2/100)] (3/100) d

/-- A isenção até R$ 100 mil continua (art. 126, I e III, e § 4º). Quem passa dela paga desde o
primeiro real: na doação a lei diz isso (§ 2º); na herança é **nossa leitura**, porque a isenção é
para "valores [que] não ultrapassem" o limite, e não para o pedaço até ele. -/
def heranca2027 (q : Rat) : Rat := if q ≤ 100000 then 0 else faixasHeranca2027 q
def doacao2027 (d : Rat) : Rat := if d ≤ 100000 then 0 else faixasDoacao2027 d

/-- **O que muda em dinheiro:** acima de R$ 100 mil, toda herança paga R$ 3.000 a menos e toda doação
R$ 1.500 a menos, seja qual for o tamanho. Até R$ 100 mil, continua zero. -/
theorem queda_fixa_em_2027 (x : Rat) (h : 100000 < x) :
    heranca x - heranca2027 x = 3000 ∧ doacaoUnica x - doacao2027 x = 1500 := by
  have : ¬ x ≤ 100000 := by grind
  simp only [heranca, heranca2027, doacaoUnica, doacao2027, itcdHeranca, itcdDoacao,
    faixasHeranca2027, faixasDoacao2027, Patrimonio.porFaixas, this, ite_false]
  constructor <;> grind

/-- **Agora dividir muda o imposto:** R$ 1 milhão para um herdeiro só paga R$ 57.000; para quatro,
R$ 48.000. É a progressividade por quinhão da EC 132. -/
theorem progressivo_em_2027 :
    heranca2027 1000000 = 57000 ∧ 4 * heranca2027 250000 = 48000 := by native_decide

/-- **O degrau continua, pela metade:** R$ 100.000 não pagam; com R$ 0,01 a mais, a herança paga
R$ 3.000 e a doação, R$ 1.500. -/
theorem degrau_em_2027 :
    heranca2027 100000 = 0 ∧ heranca2027 (10000001/100) > 3000 ∧
    doacao2027 100000 = 0 ∧ doacao2027 (10000001/100) > 1500 := by native_decide

/-- Art. 127-B: as doações do mesmo doador à mesma pessoa em 12 meses são somadas, e do imposto se
desconta o que já foi pago. **Provado:** dentro de 12 meses, fatiar não muda nada, em quantas partes
for. -/
theorem fatiar_em_doze_meses (ds : List Rat) :
    (Patrimonio.pagamentos doacao2027 0 ds).sum = doacao2027 ds.sum := by
  have z : doacao2027 0 = 0 := by native_decide
  rw [Patrimonio.fatiar_nao_adianta, z, show (0 : Rat) + ds.sum = ds.sum by grind]
  grind

/-- R$ 150 mil pagam R$ 3.000 de uma vez ou em duas doações (R$ 100 mil e R$ 50 mil) em 12 meses. Com
mais de 12 meses entre as duas, continuam sem pagar nada. A lei só soma doações feitas desde 1º/4/2027
(art. 2º): as de antes não contam. -/
theorem exemplo_doze_meses :
    doacao2027 150000 = 3000 ∧ Patrimonio.pagamentos doacao2027 0 [100000, 50000] = [0, 3000] ∧
    doacao2027 100000 + doacao2027 50000 = 0 := by native_decide

/-- As faixas novas nunca passam de 6%, abaixo do teto de 8% do Senado. -/
theorem cabe_no_teto_em_2027 (b : Rat) :
    faixasHeranca2027 b ≤ 6/100 * max 0 b ∧ faixasDoacao2027 b ≤ 3/100 * max 0 b := by
  have h := Patrimonio.respeita_teto (6/100) [(50000, 2/100), (100000, 4/100)] 0 (6/100) b
    (by simp only [Patrimonio.Valida]; native_decide) (by grind) (by grind)
  have d := Patrimonio.respeita_teto (3/100) [(50000, 1/100), (100000, 2/100)] 0 (3/100) b
    (by simp only [Patrimonio.Valida]; native_decide) (by grind) (by grind)
  rw [show b - 0 = b by grind] at h d
  exact ⟨h, d⟩

/-- Herança de R$ 1 milhão para um herdeiro: no MS, R$ 60 mil até 31/3/2027 e R$ 57 mil depois;
R$ 12.030,50 no MT; R$ 63.500 em Goiás. -/
theorem um_milhao :
    heranca 1000000 = 60000 ∧ heranca2027 1000000 = 57000 ∧
    MT.heranca 1000000 < 12031 ∧ GO.itcd false 1000000 = 63500 := by
  native_decide

/-! ## 4. Previdência dos servidores (Lei 3.150/2005) -/

/-- Art. 22-A, I: 14% sobre a remuneração. -/
def ativo (s : Rat) : Rat := 14/100 * s

/-- Arts. 19-A, III, e 22-A, II: "enquanto perdurar a situação de déficit atuarial", o aposentado
paga 14% sobre o que passa de um salário mínimo. Art. 19-C: com doença grave, sobre o que passa de
3 salários mínimos. -/
def aposentado (doente : Bool) (s : Rat) : Rat :=
  14/100 * max 0 (s - (if doente then 3 else 1) * Inss.minimo)

/-- **O aposentado do MS é o que mais paga no lote.** Com R$ 6 mil: R$ 613,06 no MS, R$ 481,69 no
DF, R$ 427,50 em Goiás, R$ 378 no MT, zero no ES. Com doença grave, R$ 159,18. -/
theorem aposentado_6_mil :
    aposentado false 6000 = 61306/100 ∧ aposentado true 6000 = 15918/100 ∧
    aposentado false 6000 > MT.aposentado 6000 ∧ GO.aposentado 6000 = 855/2 := by native_decide

/-- Art. 23 (Lei 6.339/2024, desde 1º/2/2025): o Estado paga 28%, o dobro do servidor. É o máximo
que a Lei 9.717 deixa. -/
def patronal (s : Rat) : Rat := 28/100 * s

theorem patronal_no_teto (s : Rat) (h : 0 ≤ s) :
    Rpps.parteDoEnteValida (ativo s) (patronal s) ∧ patronal s = 2 * ativo s := by
  simp only [Rpps.parteDoEnteValida, ativo, patronal]; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> grind

theorem no_piso_da_ec103 : (14/100 : Rat) ≥ Rpps.pisoDoEnte true := by native_decide

/-! ## 5. Pessoal, dívida, saúde e educação em 2025 (Siconfi) -/

def ano2025 : SC.Ano where
  rcl := 22108659805.36
  pessoalExecutivo := 9772219791.98
  rclDivida := 22171422799.89
  dcl := 5533343650.69
  saudePct := 12.27
  educacaoPct := 30.9
  primario := -438564520.55

/-- **Achado: o MS passou do limite de alerta.** O pessoal do Executivo ficou em 44,2% da receita;
o alerta é 44,1% (90% de 49%). Ficou abaixo do prudencial (46,55%) e do máximo (49%). Por isso o
teste `SC.cumpre`, que inclui o alerta, falha. Passou do alerta por uns R$ 22 milhões. -/
theorem acima_do_alerta :
    ¬ SC.cumpre ano2025 ∧
    ano2025.pessoalExecutivo > 90/100 * (49/100 * ano2025.rcl) ∧
    ano2025.pessoalExecutivo ≤ 95/100 * (49/100 * ano2025.rcl) ∧
    ano2025.pessoalExecutivo - 90/100 * (49/100 * ano2025.rcl) > 22000000 ∧
    ano2025.pessoalExecutivo - 90/100 * (49/100 * ano2025.rcl) < 23000000 := by native_decide

/-- Dívida, saúde e educação cumprem: dívida em 24,96% da receita (limite 200%), educação 30,9%. -/
theorem resto_cumpre :
    ano2025.dcl ≤ 2 * ano2025.rclDivida ∧ ano2025.dcl < 25/100 * ano2025.rclDivida ∧
    12 ≤ ano2025.saudePct ∧ 25 ≤ ano2025.educacaoPct := by native_decide

/-- **Saúde no limite:** 12,27% (mínimo 12%). Com o arredondamento (12,265% a 12,275%), a folga fica
entre R$ 51 e 54 milhões num gasto de R$ 2,39 bilhões. -/
def saude2025 : Rat := 2393257055.58
def folga (gasto pct : Rat) : Rat := gasto - 12 / pct * gasto

theorem folga_saude : folga saude2025 12.265 > 51000000 ∧ folga saude2025 12.275 < 54000000 := by
  native_decide

/-- **Achado: a meta de primário não foi cumprida.** A LDO pedia +R$ 366 milhões; o resultado foi
−R$ 439 milhões, R$ 805 milhões abaixo. -/
def metaPrimario2025 : Rat := 366207000

theorem primario_abaixo_da_meta :
    ano2025.primario < metaPrimario2025 ∧
    metaPrimario2025 - ano2025.primario > 804000000 ∧
    metaPrimario2025 - ano2025.primario < 805000000 := by native_decide

end Estados.MS
