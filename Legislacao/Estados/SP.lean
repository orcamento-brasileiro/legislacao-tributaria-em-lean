import Legislacao.Patrimonio
import Legislacao.Rpps

/-!
# São Paulo: ICMS, IPVA, ITCMD, previdência dos servidores, gasto e dívida

Textos lidos em 15/12/2026, no texto consolidado da Alesp (www.al.sp.gov.br/repositorio), com o
texto riscado (`<s>`) descartado:

- ICMS: Lei 6.374/1989, art. 34 (alíquotas) — redações das Leis 13.230/2008 (18%), 16.005/2015
  (cerveja 20%, fumo 30%), 17.100/2019 (gasolina e etanol anidro 25%); notas da Alesp sobre a
  ADI 7112 do STF (energia acima de 200 kWh e comunicação a 25%, inconstitucionais desde 2024).
- Fundo de pobreza: Lei 16.006/2015 (FECOEP: mais 2 pontos sobre cerveja e fumo).
- IPVA: Lei 13.296/2008, arts. 7º, 9º, 13 e 13-A; Disposições Transitórias da Lei 18.065/2024
  (arts. 4º e 5º: híbridos a etanol) e Lei 18.386/2025 (moto até 180 cc).
- ITCMD: Lei 10.705/2000, arts. 6º (isenções em UFESP) e 16 (4%).
- UFESP 2026: R$ 38,42 (Comunicado DICAR 88/2025, site da Sefaz-SP).
- Previdência: LC 1.012/2007, arts. 8º e 9º, na redação da LC 1.354/2020 e da LC 1.380/2022.
- Gasto: Constituição do Estado, arts. 217-A, 222 e 255 (EC 55/2024).
- Dados de 2025: RGF (3º quadrimestre, Anexos 1 e 2, Poder Executivo) e RREO (6º bimestre,
  Anexo 14) do Siconfi, baixados pela API do Tesouro em 15/12/2026.

Federais: CTN art. 18-A (LC 194/2022), ADCT art. 82, § 1º, CF art. 155, § 6º.
-/

namespace Estados.SP

/-! ## 1. ICMS -/

/-- Lei 6.374, art. 34, I: alíquota geral interna. -/
def geral : Rat := 18/100

/-- Os produtos do art. 34 que o módulo acompanha. -/
inductive Produto
  | geral | gasolina | etanolHidratado | diesel | cerveja | fumo | vinhoDestilado | perfume
  | telecom
  deriving DecidableEq

/-- A alíquota que o **texto da lei** mostra (Alesp, 15/12/2026), sem o fundo de pobreza. A
comunicação a 25% (§ 1º, item 8) foi derrubada pelo STF (ADI 7112) e cai na geral. -/
def aliquotaLei : Produto → Rat
  | .geral => geral
  | .gasolina => 25/100          -- § 1º, 1, e § 5º, 25 (Lei 17.100/2019)
  | .etanolHidratado => 12/100   -- § 1º, 10, b
  | .diesel => 12/100            -- § 1º, 10, a
  | .cerveja => 20/100           -- § 1º, 25 (posição 22.03)
  | .fumo => 30/100              -- § 1º, 26
  | .vinhoDestilado => 25/100    -- § 5º, 1 (posições 22.04, 22.05, 22.08)
  | .perfume => 25/100           -- § 5º, 3
  | .telecom => geral            -- § 1º, 8: inconstitucional (ADI 7112)

/-- Lei 16.006/2015, art. 2º, I: mais 2 pontos para o FECOEP sobre cerveja (22.03) e fumo. -/
def fecoep : Produto → Rat
  | .cerveja | .fumo => 2/100
  | _ => 0

def total (p : Produto) : Rat := aliquotaLei p + fecoep p

/-- CTN art. 18-A (LC 194/2022): combustível, energia e comunicação são essenciais e não podem ter
alíquota acima da geral. -/
def essencial : Produto → Bool
  | .gasolina | .etanolHidratado | .diesel | .telecom => true
  | _ => false

/-- **Achado (texto desatualizado):** a lei paulista ainda diz 25% para a gasolina, acima dos 18%
gerais, o que o CTN art. 18-A proíbe desde 2022. A gasolina passou depois a pagar valor fixo por
litro (LC 192/2022), mas o art. 34 não foi mudado. -/
theorem gasolina_acima_da_geral : essencial .gasolina = true ∧ total .gasolina > geral := by
  native_decide

/-- Os outros essenciais estão dentro do limite. -/
theorem outros_essenciais_ok :
    [Produto.etanolHidratado, .diesel, .telecom].all (fun p => total p ≤ geral) = true := by
  native_decide

/-- **Achado:** com o FECOEP, a cerveja paga 22%; o vinho e a cachaça destilada, 25%, sem fundo. -/
theorem cerveja_e_vinho : total .cerveja = 22/100 ∧ total .vinhoDestilado = 25/100 ∧
    total .fumo = 32/100 := by native_decide

/-- O adicional do fundo não é dividido com as cidades (ADCT art. 82, § 1º; Lei 16.006, art. 1º,
§ 5º, 1): elas recebem 25% só da parte sem o fundo (CF art. 158, IV). Numa cerveja de R$ 100,
o estado arrecada R$ 22 e as cidades ficam com R$ 5, não com R$ 5,50. -/
def cotaCidades (p : Produto) (valor : Rat) : Rat := 25/100 * (aliquotaLei p * valor)

theorem cerveja_cidades : total .cerveja * 100 = 22 ∧ cotaCidades .cerveja 100 = 5 := by
  native_decide

/-! ### Energia elétrica: o degrau dos 200 kWh

§ 1º, item 4: 12% "em relação à conta residencial que apresente consumo mensal de até 200 kWh";
a alínea b (25% acima disso) caiu na ADI 7112 e a conta acima de 200 kWh vai para a geral (18%).
A alíquota vale para a **conta inteira**. O ICMS é "por dentro" (LC 87, art. 13, § 1º, I): a conta
é `tarifa × kWh / (1 − alíquota)`. A tarifa de R$ 0,80/kWh é **exemplo nosso**. -/

def aliquotaEnergia (kwh : Rat) : Rat := if kwh ≤ 200 then 12/100 else geral

def icmsEnergia (tarifa kwh : Rat) : Rat :=
  let a := aliquotaEnergia kwh
  a * (tarifa * kwh / (1 - a))

/-- **Degrau:** com tarifa de R$ 0,80, a conta de 200 kWh paga R$ 21,82 de ICMS; a de 201 kWh,
R$ 35,30. Um quilowatt-hora a mais (R$ 0,80 de energia) custa R$ 13,48 de imposto. -/
theorem degrau_200_kwh :
    icmsEnergia (8/10) 200 = 240/11 ∧ icmsEnergia (8/10) 201 = 7236/205 ∧
    icmsEnergia (8/10) 201 - icmsEnergia (8/10) 200 > 13 := by
  native_decide

/-- **Achado (erro de digitação no texto da Alesp):** o § 1º, item 15 (materiais de construção)
diz "2% (doze por cento)". Por extenso é 12%; em número, 2%. Registramos as duas leituras. -/
def materialConstrucaoNumero : Rat := 2/100
def materialConstrucaoExtenso : Rat := 12/100
theorem item15_ambiguo : materialConstrucaoNumero ≠ materialConstrucaoExtenso := by native_decide

/-! ## 2. IPVA (estende `Patrimonio.ipvaSP`) -/

/-- Lei 13.296, art. 13, VIII: isento o veículo **com mais de 20 anos** de fabricação, de qualquer
tipo (não só o de passeio, como na CF art. 155, § 6º, III, e). -/
def isentoIdade (idade : Rat) : Bool := decide (idade > 20)

/-- Art. 13, X (Lei 18.386/2025, desde 2026): moto de pessoa física até 180 cc. -/
def isentoMoto (pessoaFisica : Bool) (cc : Nat) : Bool := pessoaFisica && decide (cc ≤ 180)

/-- IPVA de SP em 2026, juntando a lei estadual e a CF (carro de passeio com 20 anos ou mais não
paga, EC 137/2025). `cc` só importa para moto. -/
def ipva2026 (pf locadora : Bool) (v : Patrimonio.Veiculo) (cc : Nat) (idade valor : Rat) : Rat :=
  if isentoIdade idade then 0
  else if v = .moto ∧ isentoMoto pf cc then 0
  else Patrimonio.ipvaSP locadora v idade valor

/-- **Degrau da moto:** uma moto de R$ 20 mil de 180 cc não paga; com 181 cc paga R$ 400. -/
theorem degrau_180cc :
    ipva2026 true false .moto 180 2 20000 = 0 ∧ ipva2026 true false .moto 181 2 20000 = 400 := by
  native_decide

/-- A lei estadual é mais larga que a CF: um caminhão de R$ 200 mil com 21 anos não paga em SP;
pela regra só da CF (`Patrimonio.ipvaSP`), pagaria R$ 3 mil. -/
theorem caminhao_velho :
    ipva2026 false false .caminhao 0 21 200000 = 0 ∧
    Patrimonio.ipvaSP false .caminhao 21 200000 = 3000 := by native_decide

/-- Lei 18.065/2024, Disposições Transitórias, art. 5º: carro híbrido a etanol de até
R$ 250 mil não paga em 2025 e 2026; paga 1% em 2027, 2% em 2028, 3% em 2029 e 4% depois. -/
def ipvaHibridoEtanol (ano : Nat) (valor : Rat) : Rat :=
  if valor ≤ 250000 then
    (if ano ≤ 2026 then 0 else if ano = 2027 then 1/100 else if ano = 2028 then 2/100
     else if ano = 2029 then 3/100 else 4/100) * valor
  else 4/100 * valor

/-- **Degrau dos R$ 250 mil:** em 2026, o híbrido de R$ 250.000 não paga; o de R$ 250.001 paga
R$ 10.000,04. -/
theorem degrau_hibrido :
    ipvaHibridoEtanol 2026 250000 = 0 ∧ ipvaHibridoEtanol 2026 250001 = 1000004/100 := by
  native_decide

/-! ## 3. ITCMD (estende `Patrimonio.itcmdSP`) -/

/-- UFESP de 2026: R$ 38,42 (Comunicado DICAR 88/2025). -/
def ufesp : Rat := 3842/100

/-- Lei 10.705, art. 6º, II, a: doação "cujo valor não ultrapassar 2.500 UFESPs" não paga. Acima,
paga 4% do **valor todo** (art. 16). -/
def itcmdDoacao (valor : Rat) : Rat := if valor ≤ 2500 * ufesp then 0 else Patrimonio.itcmdSP valor

/-- **Degrau:** a doação de R$ 96.050 (2.500 UFESPs) não paga; a de R$ 96.051 paga R$ 3.842,04.
Um real a mais custa 3.842 reais. -/
theorem degrau_doacao :
    2500 * ufesp = 96050 ∧ itcmdDoacao 96050 = 0 ∧ itcmdDoacao 96051 = 384204/100 := by
  native_decide

/-- Art. 6º, I, b: herança de imóvel até 2.500 UFESPs, se for o único bem transmitido, não paga;
I, a: imóvel de residência até 5.000 UFESPs em que a família more e sem outro imóvel. -/
def itcmdHerancaImovelUnico (valor : Rat) : Rat :=
  if valor ≤ 2500 * ufesp then 0 else Patrimonio.itcmdSP valor
def itcmdHerancaResidencia (valor : Rat) : Rat :=
  if valor ≤ 5000 * ufesp then 0 else Patrimonio.itcmdSP valor

/-- **Degrau da casa da família:** R$ 192.100 não paga; R$ 192.101 paga R$ 7.684,04. -/
theorem degrau_residencia :
    itcmdHerancaResidencia 192100 = 0 ∧ itcmdHerancaResidencia 192101 = 768404/100 := by
  native_decide

/-- Com faixas "naquilo que exceder" (LC 227, art. 156, como em `Patrimonio.porFaixas`), uma
isenção até 2.500 UFESPs viraria uma faixa de 0%: R$ 1 a mais custaria 4 centavos. -/
def doacaoPorFaixas (valor : Rat) : Rat := Patrimonio.porFaixas 0 [(2500 * ufesp, 0)] (4/100) valor

theorem por_faixas_sem_degrau : doacaoPorFaixas 96051 - doacaoPorFaixas 96050 = 4/100 := by
  native_decide

/-! ## 4. Previdência dos servidores (SPPREV) -/

/-- Fim da 2ª faixa em 2026. A lei diz R$ 3.000,00 (LC 1.012, art. 8º, II) corrigidos pela
UFESP (§ 8º): 3.000 × 38,42 / 27,61 = R$ 4.174,57. A Sefaz-SP publica R$ 4.174,58 (diferença
de arredondamento; usamos o valor publicado). -/
def fim2 : Rat := 417458/100

theorem fim2_pela_lei : (3000 : Rat) * 3842 / 2761 < fim2 ∧ fim2 - (3000 : Rat) * 3842 / 2761 < 1/100 := by
  native_decide

/-- Leitura do § 7º (incluído pela LC 1.354/2020): "aplicada de forma progressiva ..., incidindo
cada alíquota sobre a faixa de valores". 11%, 12%, 14% e 16%. -/
def faixas (b : Rat) : Rat :=
  if b ≤ Inss.minimo then 11/100 * b
  else if b ≤ fim2 then 11/100 * Inss.minimo + 12/100 * (b - Inss.minimo)
  else if b ≤ Inss.teto then 11/100 * Inss.minimo + 12/100 * (fim2 - Inss.minimo)
    + 14/100 * (b - fim2)
  else 11/100 * Inss.minimo + 12/100 * (fim2 - Inss.minimo) + 14/100 * (Inss.teto - fim2)
    + 16/100 * (b - Inss.teto)

/-- Leitura dos incisos I a IV do mesmo art. 8º: cada um diz "ambas incidindo sobre a totalidade
da base de contribuição", ou seja, a alíquota da faixa sobre o salário todo. **O artigo diz as
duas coisas.** -/
def aliquotaFaixa (b : Rat) : Rat :=
  if b ≤ Inss.minimo then 11/100 else if b ≤ fim2 then 12/100 else if b ≤ Inss.teto then 14/100
  else 16/100
def totalidade (b : Rat) : Rat := aliquotaFaixa b * b

/-- **Degrau na leitura "totalidade":** R$ 0,01 a mais em R$ 4.174,58 custaria R$ 83,49. Na
leitura progressiva, o centavo custa menos de um centavo. -/
theorem degrau_totalidade :
    totalidade (417459/100) - totalidade (417458/100) > 83 ∧
    faixas (417459/100) - faixas (417458/100) < 1/100 := by native_decide

/-- A leitura progressiva nunca tem degrau: R$ 100 a mais custam no máximo R$ 16. -/
theorem sem_degrau (s h : Rat) (hh : 0 ≤ h) :
    0 ≤ faixas (s + h) - faixas s ∧ faixas (s + h) - faixas s ≤ 16/100 * h := by
  simp only [faixas, Inss.minimo, Inss.teto, fim2]
  repeat' split
  all_goals grind

/-- **Tabela de SP × tabela da União:** pela tabela progressiva, SP cobra menos que a União de quem
ganha a partir de R$ 33 mil. No teto do serviço público (R$ 46.366,19), o servidor da União paga
R$ 7.552,71 e o de SP, R$ 7.149,38: R$ 403 a menos por mês. A EC 103 (art. 9º, § 4º) não deixa o
estado com déficit cobrar menos que a União, mas a conta não é salário a salário
(`quando_chega_a_14`). -/
theorem sp_menos_que_uniao (s : Rat) (h : 33000 ≤ s) : faixas s < Rpps.faixas s := by
  simp only [faixas, Rpps.faixas, Inss.faixas, Inss.descontoMaximo, Inss.minimo, Inss.fim2,
    Inss.fim3, Inss.teto, Rpps.fim5, Rpps.fim6, Rpps.fim7, fim2]
  repeat' split
  all_goals grind

theorem no_teto_constitucional :
    Rpps.faixas Rpps.tetoConstitucional - faixas Rpps.tetoConstitucional > 403 := by native_decide

/-- **Onde a tabela chega a 14%:** quem ganha até R$ 13.460 paga menos de 14% do salário; quem ganha
R$ 13.461 ou mais, mais de 14%. É o que importa para o piso da EC 103: pela Portaria MTP 1.467/2022
(art. 11, § 1º, II), a tabela tem de arrecadar, de todos juntos, pelo menos o que 14% arrecadariam
(`Rpps.tabelaVale`). Depende de quantos ganham de cada lado; não temos a folha para fazer a conta. -/
theorem quando_chega_a_14 (s : Rat) (h0 : 0 < s) :
    (s ≤ 13460 → faixas s < 14/100 * s) ∧ (13461 ≤ s → 14/100 * s < faixas s) := by
  simp only [faixas, Inss.minimo, Inss.teto, fim2]
  constructor <;> intro h <;> (repeat' split) <;> grind

/-- E cobra mais que a União de quem ganha pouco: com R$ 3 mil, R$ 343,79 contra R$ 248,60. -/
theorem sp_mais_embaixo : faixas 3000 = 34379/100 ∧ Rpps.faixas 3000 = 1242999/5000 := by
  native_decide

/-- Aposentado e pensionista (art. 9º, LC 1.380/2022): paga "conforme o disposto no artigo 8º"
sobre a parte que passa do teto do INSS. **Duas leituras:** (A) a tabela aplicada a essa parte
como se fosse um salário (começa em 11%); (B) essa parte está toda na faixa acima do teto
(16%). -/
def aposentadoA (s : Rat) : Rat := if s ≤ Inss.teto then 0 else faixas (s - Inss.teto)
def aposentadoB (s : Rat) : Rat := if s ≤ Inss.teto then 0 else faixas s - faixas Inss.teto

/-- Com R$ 10 mil de aposentadoria: R$ 167,69 na leitura A e R$ 243,91 na B. -/
theorem aposentado_duas_leituras :
    aposentadoA 10000 = 1676895/10000 ∧ aposentadoB 10000 = 243912/1000 := by native_decide

/-- A lei paulista cobra do aposentado só acima do teto, mesmo com déficit. De 2020 a 2022 o
§ 2º do art. 9º cobrava a partir do salário mínimo (CF art. 149, § 1º-A); a LC 1.380/2022 o
revogou. Aposentado com R$ 5 mil: R$ 0 hoje; R$ 473,06 com a regra de 2020 a 14%. -/
theorem aposentado_5000 : aposentadoB 5000 = 0 ∧ Rpps.aposentadoComDeficit (14/100) 5000 = 47306/100 := by
  native_decide

/-- A parte do Estado (art. 8º, I a IV): 22%, 24%, 28% e 32%, "sobre a totalidade". Se o Estado
paga a alíquota cheia da faixa sobre o salário todo e o servidor paga por faixas, o Estado põe
mais que o dobro. Com R$ 20 mil: servidor R$ 2.930,79, Estado R$ 6.400 (2,18 vezes). O teto de duas
vezes da Lei 9.717 (art. 2º) é da soma de todos (Portaria MTP 1.467/2022, art. 11, I). **Nossa
leitura**; não vimos a folha. -/
def parteEstado (b : Rat) : Rat := 2 * totalidade b

theorem estado_mais_que_dobro :
    ¬ Rpps.parteDoEnteValida (faixas 20000) (parteEstado 20000) := by
  simp only [Rpps.parteDoEnteValida]; native_decide

/-! ## 5. Gasto e dívida (dados de 2025 no Siconfi) -/

structure Contas where
  dtpExecutivo : Rat    -- RGF Anexo 1, Poder Executivo: despesa total com pessoal
  rclPessoal : Rat      -- RCL ajustada para o limite de pessoal
  dcl : Rat             -- RGF Anexo 2: dívida consolidada líquida no fim do ano
  rclDivida : Rat       -- RCL ajustada para o limite de endividamento
  saudePct : Rat        -- RREO Anexo 14: % aplicado em saúde (mínimo 12%)
  educacaoPct : Rat     -- RREO Anexo 14: % aplicado em educação (mínimo 25%)

/-- São Paulo, 2025 (3º quadrimestre e 6º bimestre). -/
def sp2025 : Contas :=
  { dtpExecutivo := 10972711979717/100, rclPessoal := 26576136258037/100,
    dcl := 33047130111890/100, rclDivida := 26602123407737/100,
    saudePct := 1416/100, educacaoPct := 2634/100 }

inductive Situacao | dentro | alerta | prudencial | acima
  deriving DecidableEq, Repr

/-- LRF, art. 20, II, c: Executivo estadual até 49% da RCL; alerta a 90% (44,1%), prudencial a
95% (46,55%). -/
def situacaoPessoal (c : Contas) : Situacao :=
  let p := c.dtpExecutivo / c.rclPessoal
  if p > 49/100 then .acima else if p > 95/100 * (49/100) then .prudencial
  else if p > 90/100 * (49/100) then .alerta else .dentro

/-- Resolução do Senado 40/2001, art. 3º, I: dívida consolidada líquida até 2 vezes a RCL. -/
def dividaDentro (c : Contas) : Bool := decide (c.dcl ≤ 2 * c.rclDivida)

/-- SP em 2025: pessoal do Executivo em 41,3% (dentro), dívida em 1,24 vez a receita (dentro),
saúde 14,16% (mínimo 12%) e educação 26,34% (mínimo 25%). -/
theorem sp_2025_dentro :
    situacaoPessoal sp2025 = .dentro ∧ dividaDentro sp2025 = true ∧
    sp2025.saudePct ≥ 12 ∧ sp2025.educacaoPct ≥ 25 := by native_decide

/-- Constituição do Estado: até 2024, educação 30% (art. 255). A EC 55/2024 baixou para 25% e
criou o art. 217-A: **mais 5%**, além dos mínimos de educação e saúde, em uma ou outra. Somando,
o piso é 42% da receita de impostos. Como em 2025 as duas bases do RREO coincidem (R$ 222,8 bi
pelas contas do próprio Anexo 14), dá para somar os percentuais. -/
def pisoSomado : Rat := 25 + 12 + 5

/-- **Achado (nossa leitura):** em 2025, educação mais saúde deram 40,50%, abaixo dos 42%. Os
5% extras pedem uns R$ 11,1 bi; o que passou dos mínimos foi 3,50%, uns R$ 7,8 bi. Faltaram
cerca de 1,5 ponto, uns R$ 3,3 bi. Não lemos o parecer do TCE-SP sobre 2025, que pode contar o
art. 217-A de outro jeito. -/
theorem sp_abaixo_do_217A :
    sp2025.saudePct + sp2025.educacaoPct = 4050/100 ∧
    pisoSomado - (sp2025.saudePct + sp2025.educacaoPct) = 150/100 := by native_decide

/-- Em reais, com a base de R$ 222,8 bi (R$ 58,70 bi de educação ÷ 26,34%). -/
theorem falta_em_reais : 150/100/100 * (222800000000 : Rat) = 3342000000 := by native_decide

end Estados.SP
