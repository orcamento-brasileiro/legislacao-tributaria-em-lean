import Legislacao.Estados.AC

/-!
# Amazonas: ICMS (com a Zona Franca e o fundo de pobreza), IPVA, ITCMD, previdência e LRF

Textos lidos em 15/12/2026 (detalhes e links em `estados/AM.md`):

- **Código Tributário do Amazonas** (LC 19/1997), texto "vigente" do SILT, o sistema de legislação
  da Sefaz-AM (o site marca o revogado com as classes `v2_conteudo_revogado` e `tabela_revogada`;
  tiramos). ICMS: arts. 12 (alíquotas, com a LC 244/2023) e 18 (crédito presumido na entrada na
  Zona Franca). ITCMD: arts. 113, § 2º, 118 e 119-A (LC 269/2024 e LC 280/2025). IPVA: arts. 149 e
  150 (LC 280/2025, alíquotas de 2026).
- **Fundo de pobreza:** Lei 4.454/2017 (adicional de 2 pontos), com a Lei 4.519/2017 (SILT).
- **IPVA até R$ 420:** Lei 4.719/2018, art. 10 (redação da Lei 7.051/2024, desde 1º/1/2025).
- **Previdência:** LC 30/2001, art. 50 (texto consolidado de 2012 no SAPL da Assembleia) com as LC
  201/2019 e 262/2024 (arts. 50 e 53: 14%, e 14% ou 28% do Estado).
- **Dados:** Siconfi, RGF do 3º quadrimestre e RREO do 6º bimestre de 2024 e 2025.
-/

namespace Estados.AM

/-! ## 1. ICMS (LC 19/1997, art. 12, e Lei 4.454/2017) -/

/-- Art. 12, I, "b": 20% "para as demais mercadorias e serviços" desde 1º/4/2023 (LC 244/2023). -/
def geral : Rat := 20 / 100

/-- Lei 4.454, art. 1º, § 2º, I: nos carros importados, nos nacionais acima de 2.000 cc e na TV
por assinatura, o adicional de 2 pontos cai 0,1 ponto por ano a partir de 2018. -/
def adicionalDecrescente (ano : Nat) : Rat :=
  if ano ≤ 2017 then 2 / 100 else max 0 (2 / 100 - (ano - 2017 : Nat) / 1000)

theorem adicional_2026 : adicionalDecrescente 2026 = 11 / 1000 := by native_decide

inductive Produto where
  | geral
  | glp                 -- "b": 18%
  | agricolaLocal       -- "c": 12% (produto agrícola comestível produzido no Estado)
  | internet            -- "f": 20%
  | energia             -- "a": 25% no texto da lei
  | combustivel         -- "a": gasolina, álcool, gás natural, querosene de aviação: 25% no texto
  | telecom             -- "e": "serviços de comunicação", 30% no texto
  | tvAssinatura        -- "e" no texto, e adicional decrescente (Lei 4.454, § 1º, X)
  | armaJoiaIate        -- "a": 25%, mais o adicional de 2 pontos (§ 1º, III, IV, VI, VII)
  | fumoBebida          -- "e": 30% (inclui cerveja), mais 2 pontos (§ 1º, I e II)
  | carroGrande         -- carro nacional acima de 2.000 cc: geral, mais o adicional decrescente
  deriving DecidableEq, Repr

/-- O fundo de pobreza (Lei 4.454/2017) no ano. -/
def fundo (ano : Nat) : Produto → Rat
  | .armaJoiaIate | .fumoBebida => 2 / 100
  | .tvAssinatura | .carroGrande => adicionalDecrescente ano
  | _ => 0

/-- A alíquota pelo texto da lei (art. 12), sem o fundo. -/
def baseLei : Produto → Rat
  | .geral | .internet | .carroGrande => geral
  | .glp => 18 / 100
  | .agricolaLocal => 12 / 100
  | .energia | .combustivel | .armaJoiaIate => 25 / 100
  | .telecom | .tvAssinatura | .fumoBebida => 30 / 100

/-- O que a Sefaz aplica: o "Vide Decreto nº 45.973/22" que o próprio SILT põe sob a alínea "b"
"inclui nesta alínea", por causa da LC 194, energia, comunicação, gasolina, gás natural, querosene
de aviação e álcool. -/
def baseSefaz : Produto → Rat
  | .energia | .combustivel | .telecom | .tvAssinatura => geral
  | p => baseLei p

def aliquotaLei (ano : Nat) (p : Produto) : Rat := baseLei p + fundo ano p
def aliquotaSefaz (ano : Nat) (p : Produto) : Rat := baseSefaz p + fundo ano p

def essencial : Produto → Bool
  | .energia | .combustivel | .telecom | .tvAssinatura => true
  | _ => false

/-- **Provado:** nenhuma alíquota passa de 32% (fumo e bebida, com o fundo), nem pela lei nem pela
Sefaz. -/
theorem maior_aliquota : ∀ p : Produto, aliquotaLei 2026 p ≤ 32 / 100 ∧ aliquotaSefaz 2026 p ≤ 32 / 100 := by
  intro p; cases p <;> native_decide

/-- **Achado: a lei ainda cobra 25% da luz e do combustível e 30% do telefone.** A LC 194/2022 (CTN,
art. 18-A) proíbe passar da geral. **O órgão diz** que aplica 20% por um decreto (45.973/2022) que
"inclui" esses itens na alínea "b"; o texto da lei, em 15/12/2026, não mudou. Numa conta de luz de
R$ 300, a diferença entre o texto e o decreto é R$ 15; num plano de celular de R$ 100, R$ 10. -/
theorem lei_contra_lc194 :
    aliquotaLei 2026 .energia > geral ∧ aliquotaLei 2026 .combustivel > geral ∧
    aliquotaLei 2026 .telecom > geral ∧
    (aliquotaLei 2026 .energia - aliquotaSefaz 2026 .energia) * 300 = 15 ∧
    (aliquotaLei 2026 .telecom - aliquotaSefaz 2026 .telecom) * 100 = 10 := by native_decide

/-- Com o decreto, energia, combustível e telefone ficam na geral. -/
theorem sefaz_luz_combustivel_telefone :
    aliquotaSefaz 2026 .energia = geral ∧ aliquotaSefaz 2026 .combustivel = geral ∧
    aliquotaSefaz 2026 .telecom = geral := by native_decide

/-- **Achado (nossa leitura): fundo de pobreza na TV por assinatura.** A Lei 4.454 põe o adicional
na "prestação de serviço de comunicação de televisão por assinatura". Comunicação é essencial pela
LC 194, e o ADCT (art. 82, § 1º) só deixa cobrar o adicional de "supérfluos". Mesmo com o decreto,
a TV por assinatura paga 21,1% em 2026, acima da geral: R$ 1,10 a mais numa mensalidade de R$ 100. -/
theorem fundo_na_tv_por_assinatura :
    essencial .tvAssinatura = true ∧ aliquotaSefaz 2026 .tvAssinatura = 211 / 1000 ∧
    (aliquotaSefaz 2026 .tvAssinatura - geral) * 100 = 11 / 10 := by native_decide

/-- O adicional decrescente some em 2037 (2 pontos menos 0,1 por ano desde 2018). -/
theorem adicional_some_em_2037 :
    adicionalDecrescente 2036 = 1 / 1000 ∧ adicionalDecrescente 2037 = 0 := by native_decide

/-- Cerveja paga o mesmo que cachaça: 30% mais 2 pontos. No Acre, a cerveja paga 27% e a cachaça
33%. -/
theorem bebida_manaus_rio_branco :
    aliquotaSefaz 2026 .fumoBebida = 32 / 100 ∧ AC.aliquota .cerveja = 27 / 100 ∧
    AC.aliquota .bebidaAlcoolica = 33 / 100 := by native_decide

/-! ### A Zona Franca no ICMS (art. 18)

"Na entrada na Zona Franca de Manaus de produtos industrializados de origem nacional, destinados à
comercialização ou industrialização, é concedido crédito fiscal presumido, igual ao montante que
teria sido pago na origem em outras unidades da Federação." -/

/-- O que o Amazonas cobra do lojista de Manaus que compra por `p1` de outro estado (alíquota entre
estados `i`) e vende por `p2`: a alíquota de dentro sobre a venda, menos o crédito presumido. -/
def zonaFranca (i p1 p2 : Rat) : Rat := geral * p2 - i * p1

/-- **Provado:** com o crédito presumido, o Amazonas cobra exatamente o que cobraria se a origem
tivesse recolhido o imposto (a conta do módulo `Icms`). -/
theorem zona_franca_igual_ao_destino (i p1 p2 : Rat) :
    zonaFranca i p1 p2 = Icms.destino i geral p1 p2 := by simp [zonaFranca, Icms.destino]

/-- **Nossa leitura:** o crédito é do imposto que "teria sido pago", e não do que foi pago. Se a
origem nada recolheu, a cadeia inteira paga a alíquota de Manaus menos o crédito. Exemplo: produto
de São Paulo de R$ 1.000 (7% entre estados), vendido em Manaus por R$ 1.500: o Amazonas recebe
R$ 230, e não os R$ 300 da alíquota cheia. -/
theorem zona_franca_exemplo :
    zonaFranca (7 / 100) 1000 1500 = 230 ∧ geral * 1500 - zonaFranca (7 / 100) 1000 1500 = 70 := by
  native_decide

/-! ## 2. IPVA (LC 19/1997, arts. 149 e 150; Lei 4.719/2018, art. 10) -/

inductive Veiculo where
  | carro (cc : Nat)     -- IV e V: 2% acima de 1.000 cc, 1,5% até 1.000 cc (2026)
  | moto (cc : Nat)      -- a mesma regra
  | caminhao | onibus    -- VI: 1%
  | eletrico             -- VIII: 1,5% (elétrico ou híbrido)
  | locadora             -- VII: 0,7% (frota de 20 ou mais, só locação)
  | aviao                -- art. 149, VII: isento
  deriving DecidableEq, Repr

/-- Art. 150, de 2026 em diante (LC 280/2025). Em 2024 e 2025 eram 4% e 3%. -/
def aliquotaIpva (ano : Nat) : Veiculo → Rat
  | .carro cc | .moto cc =>
      if ano ≤ 2025 then (if cc > 1000 then 4 / 100 else 3 / 100)
      else (if cc > 1000 then 2 / 100 else 15 / 1000)
  | .caminhao | .onibus => if ano ≤ 2025 then 2 / 100 else 1 / 100
  | .eletrico => 15 / 1000
  | .locadora => 7 / 1000
  | .aviao => 0

/-- `anos` = anos de uso desde o primeiro licenciamento. Art. 149, V: com "mais de 15 anos de uso"
não paga. Lei 4.719, art. 10: isento o veículo "cujo tributo tenha valor até R$ 420,00". -/
def ipva (ano : Nat) (t : Veiculo) (v : Rat) (anos : Nat) : Rat :=
  let imposto := aliquotaIpva ano t * v
  if anos > 15 ∨ imposto ≤ 420 then 0 else imposto

/-- **Provado:** o Amazonas já cumpre a EC 137 com folga: com 16 anos de uso ou mais, nenhum veículo
paga. -/
theorem cumpre_ec137 (ano : Nat) (t : Veiculo) (v : Rat) (anos : Nat) (h : anos ≥ 16) :
    ipva ano t v anos = 0 := by
  simp only [ipva]; split
  · rfl
  · rename_i h2; exact absurd (Or.inl (by omega)) h2

/-- **Degrau dos R$ 420:** um carro de 1.600 cc que vale R$ 21.000 não paga (o imposto seria
R$ 420); com R$ 0,50 a mais de valor, paga R$ 420,01. -/
theorem degrau_420 :
    ipva 2026 (.carro 1600) 21000 3 = 0 ∧ ipva 2026 (.carro 1600) (42001 / 2) 3 = 42001 / 100 := by
  native_decide

/-- Com a regra dos R$ 420, toda moto ou carro até 1.000 cc que vale até R$ 28 mil não paga. -/
theorem ate_28_mil_nao_paga : ipva 2026 (.moto 160) 28000 1 = 0 ∧ ipva 2026 (.moto 160) 28001 1 > 420 := by
  native_decide

/-- **Degrau da cilindrada:** o mesmo carro de R$ 80 mil paga R$ 1.200 com 1.000 cc e R$ 1.600 com
1.001 cc. -/
theorem degrau_1000cc : ipva 2026 (.carro 1000) 80000 1 = 1200 ∧ ipva 2026 (.carro 1001) 80000 1 = 1600 := by
  native_decide

/-- Em 2026 o IPVA caiu à metade: o carro de R$ 80 mil e 1.600 cc pagou R$ 3.200 em 2025 e paga
R$ 1.600 em 2026. -/
theorem metade_em_2026 : ipva 2025 (.carro 1600) 80000 1 = 3200 ∧ ipva 2026 (.carro 1600) 80000 1 = 1600 := by
  native_decide

/-- **Achado:** o avião particular não paga IPVA no Amazonas (art. 149, VII). A EC 132 passou a
permitir o imposto sobre aeronaves; o Amazonas isenta todas. Um jato de R$ 5 milhões paga zero; o
carro de R$ 100 mil paga R$ 2.000. -/
theorem aviao_nao_paga : ipva 2026 .aviao 5000000 1 = 0 ∧ ipva 2026 (.carro 1600) 100000 1 = 2000 := by
  native_decide

/-- A locadora paga 0,7%: o mesmo carro de R$ 100 mil, R$ 700 contra R$ 2.000. -/
theorem locadora : ipva 2026 .locadora 100000 1 = 700 := by native_decide

/-- **Vizinhos:** uma moto de 150 cc de R$ 15 mil não paga em Manaus (R$ 225 < R$ 420) nem em Rio
Branco (até 170 cc, dono de um veículo só); se o dono tiver também um carro, paga R$ 150 em Rio
Branco e continua sem pagar em Manaus. Um carro de 2006 (R$ 15 mil) paga R$ 300 em Rio Branco e
nada em Manaus. -/
theorem manaus_rio_branco :
    ipva 2026 (.moto 150) 15000 1 = 0 ∧ AC.ipvaLei false (.moto 150) 15000 1 = 150 ∧
    ipva 2026 (.carro 1000) 15000 19 = 0 ∧ AC.ipvaLei false .carro 15000 20 = 300 := by native_decide

/-! ## 3. ITCMD (LC 19/1997, arts. 118 e 119-A, desde 2026) -/

/-- Art. 119-A: 2% sobre "a parcela ... que exceder à faixa de isenção" até R$ 2 milhões; 3% até
R$ 6 milhões; 4% acima. Sobre "o valor do quinhão". **Leitura A (nossa):** a "faixa de isenção" da
herança é o R$ 1 milhão do art. 118, III, "a". -/
def herancaA (q : Rat) : Rat :=
  Patrimonio.porFaixas 0 [(1000000, 0), (2000000, 2/100), (6000000, 3/100)] (4/100) q

/-- **Leitura B:** o art. 118, III, "a" isenta o espólio inteiro até R$ 1 milhão ("valor total do
espólio"); acima disso não há faixa isenta no quinhão e os 2% valem desde o primeiro real. -/
def herancaB (espolio q : Rat) : Rat :=
  if espolio ≤ 1000000 then 0
  else Patrimonio.porFaixas 0 [(2000000, 2/100), (6000000, 3/100)] (4/100) q

/-- **Provado:** pela leitura A, nunca passa de 4% (metade do teto de 8% do Senado). -/
theorem heranca_ate_4 (q : Rat) : herancaA q ≤ 4 / 100 * max 0 q := by
  have := Patrimonio.respeita_teto (4/100) [(1000000, 0), (2000000, 2/100), (6000000, 3/100)] 0
    (4/100) q (by simp only [Patrimonio.Valida]; native_decide) (by grind) (by grind)
  simp only [herancaA]; rwa [show q - 0 = q by grind] at this

/-- **Achado: as duas leituras dão um degrau ou nenhum.** Espólio de R$ 1.000.000 com um herdeiro:
nada nas duas. Com um centavo a mais: na leitura A, menos de um centavo; na B, R$ 20.000. -/
theorem degrau_do_milhao :
    herancaA 1000000 = 0 ∧ herancaB 1000000 1000000 = 0 ∧
    herancaA (100000001 / 100) < 1 / 100 ∧
    herancaB (100000001 / 100) (100000001 / 100) > 20000 := by native_decide

/-- **Vizinhos:** herança de R$ 1 milhão para um filho: nada em Manaus, R$ 38.000 em Rio Branco,
R$ 45.400 no Recife. Herança de R$ 10 milhões: R$ 300 mil em Manaus (leitura A), R$ 623 mil em Rio
Branco. -/
theorem manaus_rio_branco_recife :
    herancaA 1000000 = 0 ∧ AC.heranca 1000000 = 38000 ∧ PE.itcmd 1000000 = 45400 ∧
    herancaA 10000000 = 300000 ∧ AC.heranca 10000000 = 623000 := by native_decide

/-- Doação (art. 118, IV, "d"): isenta até R$ 150 mil "por ano civil, por donatário"; acima, a
mesma tabela (**nossa leitura**: a faixa de isenção da doação é esse R$ 150 mil). -/
def doacao (q : Rat) : Rat :=
  Patrimonio.porFaixas 0 [(150000, 0), (2000000, 2/100), (6000000, 3/100)] (4/100) q

/-- **Achado: "1 ano" e "ano civil".** O art. 119-A, § 3º manda somar as doações "no prazo de 01
(um) ano" (como pede a LC 227). Mas a isenção de R$ 150 mil é "por ano civil". Doar R$ 150 mil em
31 de dezembro e R$ 150 mil em 1º de janeiro: pela soma em um ano, R$ 300 mil pagam R$ 3.000; por
ano civil, cada doação é isenta. E R$ 1,5 milhão em dez anos não paga nada; de uma vez, R$ 27.000. -/
theorem um_ano_e_ano_civil :
    doacao 300000 = 3000 ∧ 2 * doacao 150000 = 0 ∧
    doacao 1500000 = 27000 ∧ 10 * doacao 150000 = 0 := by native_decide

/-! ## 4. Previdência dos servidores (LC 30/2001, arts. 50 e 53) -/

/-- Art. 50 (LC 201/2019 e 262/2024): 14% sobre a remuneração. -/
def servidor (s : Rat) : Rat := 14 / 100 * s

/-- Art. 50, § 1º, II a IV (texto consolidado de 2012): aposentado e pensionista pagam sobre o que
passa do teto do INSS; com doença incapacitante, do que passa do dobro. Igual ao Acre. -/
def aposentado (doente : Bool) (s : Rat) : Rat := AC.aposentado doente s

/-- Art. 53: o Estado paga 14% no fundo capitalizado (FPREV) e 28% no fundo antigo (FFIN). -/
def estadoFprev (s : Rat) : Rat := 14 / 100 * s
def estadoFfin (s : Rat) : Rat := 28 / 100 * s

theorem parte_do_estado (s : Rat) (h : 0 ≤ s) :
    Rpps.parteDoEnteValida (servidor s) (estadoFprev s) ∧
    Rpps.parteDoEnteValida (servidor s) (estadoFfin s) := by
  simp only [Rpps.parteDoEnteValida, servidor, estadoFprev, estadoFfin]; grind

/-- O fundo antigo (FFIN) fechou 2025 com R$ 1,77 bilhão de déficit (RREO Anexo 14): o piso da
EC 103 é 14%, e o Amazonas está nele. Como no Acre, o aposentado de R$ 5 mil não paga nada, e
poderia pagar R$ 473,06 pela regra do déficit (CF, art. 149, § 1º-A). -/
theorem no_piso_da_ec103 :
    (14 / 100 : Rat) ≥ Rpps.pisoDoEnte true ∧ aposentado false 5000 = 0 ∧
    servidor 3000 = AC.servidor 3000 := by native_decide

/-! ## 5. Pessoal, dívida, saúde e educação: os números de 2025 (Siconfi) -/

def dtp2025 : Rat := 1086180255678 / 100
def rcl2025 : Rat := 2851253125914 / 100
def dcl2025 : Rat := 753452430758 / 100
def rclDivida2025 : Rat := 2852508174178 / 100

/-- **Provado com os números declarados:** pessoal do Executivo em 38,1% da receita, abaixo até do
alerta (44,1%); dívida líquida em 26,4% (limite 200%). -/
theorem pessoal_e_divida_2025 :
    dtp2025 < 90 / 100 * (49 / 100 * rcl2025) ∧ dtp2025 < 39 / 100 * rcl2025 ∧
    dcl2025 < 2 * rclDivida2025 ∧ dcl2025 < 27 / 100 * rclDivida2025 := by native_decide

/-- O Acre gasta com pessoal 47,99% da receita; o Amazonas, 38,09%. -/
theorem acre_gasta_mais_com_pessoal :
    AC.dtp2025 / AC.rcl2025 > dtp2025 / rcl2025 + 9 / 100 := by native_decide

/-- **Achado (o órgão declara): a meta de resultado primário não foi cumprida dois anos seguidos.**
Em 2025, R$ 521,8 milhões contra uma meta de R$ 745,5 milhões (70%); em 2024, −R$ 37,2 milhões
contra uma meta de +R$ 392,9 milhões (RREO Anexo 14). -/
def primario2025 : Rat := 52177708503 / 100
def meta2025 : Rat := 745530000
def primario2024 : Rat := -3718855340 / 100
def meta2024 : Rat := 392893000

theorem meta_nao_cumprida :
    primario2025 < meta2025 ∧ primario2024 < meta2024 ∧ primario2024 < 0 := by native_decide

/-- RREO Anexo 14: educação 25,37% (gasto declarado R$ 5.622.962.521,95) e saúde 19,86%. A folga
da educação fica entre R$ 80 e R$ 84 milhões, num gasto de R$ 5,6 bilhões. -/
def educacao2025 : Rat := 562296252195 / 100

theorem folga_educacao :
    PE.folga educacao2025 (25365 / 1000) > 80000000 ∧
    PE.folga educacao2025 (25375 / 1000) < 85000000 := by native_decide

end Estados.AM
