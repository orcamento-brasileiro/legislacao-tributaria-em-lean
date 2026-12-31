import Legislacao.Icms
import Legislacao.Patrimonio
import Legislacao.Rpps
import Legislacao.Estados.PE
import Legislacao.Estados.BA

/-!
# Paraíba: ICMS, IPVA, ITCD, previdência dos servidores, pessoal e dívida

Textos lidos em 15/12/2026 (detalhes e links em `estados/PB.md`). O site da Secretaria da Fazenda
(`receita.pb.gov.br`, com o texto consolidado) recusou a conexão; lemos as leis originais e cada lei
que as alterou, no sistema da Assembleia Legislativa (SAPL da ALPB), e montamos o texto em vigor.

- **ICMS:** Lei 6.379/1996, art. 11, com as Leis 7.598/2004 (comunicação 28%), 9.883/2012 (4% de
  importados), 10.507/2015 (gasolina 27%; revoga a gasolina e o álcool do inciso IV), 10.544/2015
  (revoga o fumo do inciso IV), 10.860/2017 (fumo 29%), 11.247/2018 (energia 25%), 12.488/2022
  (gás 12%, etanol 15,33%) e 12.788/2023 (geral de 20% desde 1º/1/2024; cesta básica 18%).
  STF, ADI 7.114 (anotada pela ALPB): os incisos V e VI (comunicação e energia) valem até 2023.
- **Fundo de pobreza (FUNCEP):** Lei 7.611/2004, art. 2º, I, com as Leis 9.933/2012, 10.507/2015,
  10.802/2016, 11.265/2018 e 11.326/2019. STF, ADI 7.716, julgada em 4/3/2026 (anotada pela ALPB, e
  notícias do STF e do MPF lidas em 31/12/2026).
- **IPVA:** Lei 11.007/2017, arts. 4º, 12 e 13, com as Leis 12.489/2022 (moto até 170 cc: 0%),
  13.347/2024 (elétrico isento), 14.747/2026 e 14.748/2026.
- **ITCD:** Lei 5.123/1989, arts. 5º a 8º, com as Leis 10.507/2015 (faixas e soma do monte),
  11.301/2019, 11.615/2019 (doações no mesmo ano) e 12.585/2023 (a tabela de hoje).
- **Previdência:** Lei 7.517/2003, art. 13, com a Lei 9.939/2012 (inciso XV, aposentados) e a
  LC 161/2020 (14% e 28%/22%).
- **Dados:** Siconfi (Tesouro), RGF do 3º quadrimestre e RREO Anexo 14 de 2025.

Valores em reais, salvo quando dito.
-/

namespace Estados.PB

/-! ## 1. ICMS -/

/-- Art. 11, I (Lei 12.788/2023): 20% "nas operações e prestações internas", desde 1º/1/2024. -/
def geral : Rat := 20 / 100

inductive Produto where
  | geral
  | energia          -- art. 11, VI: 25% (Lei 11.247/2018); FUNCEP acima de 100 kWh residencial
  | telecom          -- art. 11, V: 28% (Lei 7.598/2004)
  | cigarro          -- art. 11, X: 29% (Lei 10.860/2017)
  | bebidaAlcoolica  -- art. 11, IV, "f": 25% (exceto cachaça)
  | arma             -- art. 11, IV, "e": 25%
  | importado        -- art. 11, IV, "d": automóvel importado do exterior, 25%
  | gasolina         -- art. 11, IX: 27% (Lei 10.507/2015); hoje valor fixo por litro (LC 192)
  | etanol           -- art. 11, XII: 15,33% (Lei 12.488/2022)
  | gasNatural       -- art. 11, XI: 12%, da concessionária estadual
  | cestaBasica      -- art. 11, XIII: 18% (arroz, feijão, café, fubá, óleo, margarina, pão, frango)
  | refrigerante | perfume | joia | racaoPet | luminaria | aparelhoGinastica  -- geral + FUNCEP
  deriving DecidableEq, Repr

/-- A alíquota do art. 11, sem o fundo. -/
def aliquotaLei : Produto → Rat
  | .energia => 25 / 100
  | .telecom => 28 / 100
  | .cigarro => 29 / 100
  | .bebidaAlcoolica | .arma | .importado => 25 / 100
  | .gasolina => 27 / 100
  | .etanol => 1533 / 10000
  | .gasNatural => 12 / 100
  | .cestaBasica => 18 / 100
  | _ => geral

/-- Lei 7.611/2004, art. 2º, I: o "adicional de dois pontos percentuais na alíquota" do FUNCEP.
Alíneas "a" (bebida), "b" (arma), "d" (fumo), "f" (gasolina), "g" (comunicação), "h" (energia
residencial acima de 100 kWh), "i" (joia), "j" (refrigerante e isotônico), "k" (perfume),
"l" (ração de bicho de estimação), "q" (luminária, NCM 9405) e "r" (aparelho de ginástica). -/
def temFundo : Produto → Bool
  | .geral | .importado | .etanol | .gasNatural | .cestaBasica => false
  | _ => true

/-- **Nossa leitura:** "adicional ... na alíquota" quer dizer somar 2 pontos à alíquota do art. 11
(como na Bahia). -/
def aliquotaTotal (p : Produto) : Rat := aliquotaLei p + if temFundo p then 2 / 100 else 0

/-- Essencial pela LC 194/2022 (CTN, art. 18-A): combustível, energia, comunicação. -/
def essencial : Produto → Bool
  | .energia | .telecom | .gasolina | .etanol | .gasNatural => true
  | _ => false

/-- **Provado:** pela letra, nenhuma alíquota passa de 31% (cigarro: 29% + 2 do fundo). -/
theorem maior_aliquota : ∀ p : Produto, aliquotaTotal p ≤ 31 / 100 := by
  intro p; cases p <;> native_decide

/-- **Achado (texto morto):** a letra da Lei 6.379 ainda cobra 25% da luz e 28% do telefone, e o
fundo ainda põe mais 2 pontos: 27% e 30%, acima da geral (20%). O STF (ADI 7.114) derrubou os
incisos V e VI a partir de 2024, e a LC 194 manda essencial pagar no máximo a geral. A Assembleia
anota a decisão, mas o texto não foi mudado. -/
theorem letra_cobra_acima_da_geral :
    aliquotaTotal .energia = 27 / 100 ∧ aliquotaTotal .telecom = 30 / 100 ∧
    aliquotaTotal .energia > geral ∧ aliquotaTotal .telecom > geral := by native_decide

/-- O que vale a partir de 2027: luz e telefone na geral, sem fundo. **O STF decidiu** (ADI 7.716, por
unanimidade) que o FUNCEP da comunicação ficou inconstitucional com a LC 194, mas pode ser cobrado até
31/12/2026, sem devolução. A decisão sobre a Paraíba só fala de comunicação; **nossa leitura** estende
à energia, que a LC 194 trata do mesmo jeito. -/
def aliquotaHoje (p : Produto) : Rat :=
  if p = .energia ∨ p = .telecom then geral else aliquotaTotal p

/-- A comunicação em cada ano, desde que a ADI 7.114 a pôs na geral (2024): com o fundo até 2026, sem
ele depois. -/
def telecomNoAno (ano : Nat) : Rat := if ano ≤ 2026 then geral + 2 / 100 else aliquotaHoje .telecom

/-- **Em dinheiro:** numa conta de telefone de R$ 100, o ICMS cai de R$ 22 em 2026 para R$ 20 em
2027. -/
theorem telefone_cai_em_2027 :
    telecomNoAno 2026 * 100 = 22 ∧ telecomNoAno 2027 * 100 = 20 := by native_decide

theorem hoje_luz_e_telefone_na_geral :
    aliquotaHoje .energia = geral ∧ aliquotaHoje .telecom = geral := by native_decide

/-- **Achado (nossa leitura):** a lei do FUNCEP ainda lista gasolina, comunicação e energia,
três coisas que a LC 194 chama de essenciais. O ADCT (art. 82, § 1º) só deixa o adicional sobre
"supérfluos". O STF já derrubou o da comunicação, a partir de 2027 (ADI 7.716); a gasolina e a energia
não estavam nesse processo. -/
theorem fundo_em_essencial :
    essencial .gasolina ∧ temFundo .gasolina ∧ essencial .telecom ∧ temFundo .telecom ∧
    essencial .energia ∧ temFundo .energia := by native_decide

/-! ### O degrau dos 100 kWh (Lei 7.611, art. 2º, I, "h", pela letra) -/

/-- A conta de luz residencial, com a alíquota geral que vale desde a ADI 7.114, e o fundo de
2 pontos "acima da faixa de 100 kWh mensais" sobre a conta inteira (a lei não diz "sobre o que
passar"). -/
def icmsLuzLetra (kwh preco : Rat) : Rat :=
  if kwh ≤ 100 then geral * (kwh * preco) else (geral + 2 / 100) * (kwh * preco)

/-- **Degrau (pela letra):** a R$ 1 o kWh, quem gasta 100 kWh paga R$ 20 de ICMS; quem gasta 101,
R$ 22,22. Um kWh a mais (R$ 1) custa R$ 2,22 de imposto. -/
theorem degrau_100_kwh :
    icmsLuzLetra 100 1 = 20 ∧ icmsLuzLetra 101 1 = 2222 / 100 ∧
    icmsLuzLetra 101 1 - icmsLuzLetra 100 1 = 222 / 100 := by native_decide

/-- **Achado (nossa leitura):** o fundo pega luminária (NCM 9405) e aparelho de ginástica como
"supérfluos": uma lâmpada de R$ 50 paga R$ 1 a mais que outro produto comum. -/
theorem luminaria_e_superflua :
    aliquotaTotal .luminaria = 22 / 100 ∧
    (aliquotaTotal .luminaria - geral) * 50 = 1 := by native_decide

/-- A cesta básica do inciso XIII (arroz, feijão, pão, frango...) paga 18%: numa compra de
R$ 300, R$ 6 a menos que pela geral. -/
theorem cesta_basica : (geral - aliquotaTotal .cestaBasica) * 300 = 6 := by native_decide

/-- O etanol paga 15,33%; a gasolina, pela letra, 29% com o fundo. -/
theorem etanol_contra_gasolina :
    aliquotaTotal .etanol = 1533 / 10000 ∧ aliquotaTotal .gasolina = 29 / 100 := by native_decide

/-- **Vizinhos:** a geral da Paraíba (20%) é menor que a de Pernambuco e a da Bahia (20,5%). Numa
compra de R$ 1.000, R$ 5 a menos. -/
theorem geral_menor_que_vizinhos :
    geral < PE.geral ∧ geral < BA.geral ∧ (PE.geral - geral) * 1000 = 5 := by native_decide

/-- Na compra de outro estado, o consumidor paraibano paga 20% de qualquer jeito; a alíquota
entre estados (7% ou 12%) só divide o dinheiro (módulo `Icms`). -/
theorem consumidor_paga_a_da_paraiba (i p1 p2 : Rat) :
    Icms.origem i p1 + Icms.destino i geral p1 p2 = geral * p2 :=
  Icms.total_e_do_destino i geral p1 p2

/-! ## 2. IPVA (Lei 11.007/2017) -/

inductive Veiculo where
  | carro                    -- art. 12, II: 2,5% (automóvel, caminhonete, micro-ônibus...)
  | onibusCaminhao           -- art. 12, I: 1%
  | moto (cilindrada : Nat)  -- art. 12, II e III: 2,5%, ou 0% até 170 cc; art. 4º, V: isenta até 50 cc
  | eletrico                 -- art. 4º, XIX: isento, sem limite de preço (Lei 13.347/2024)
  | locadora                 -- art. 13, § 8º: base reduzida em 20%
  deriving DecidableEq, Repr

def dePassageiros : Veiculo → Bool
  | .onibusCaminhao => false
  | _ => true

/-- O IPVA pela letra da lei. Art. 4º, IX: isento "com mais de 15 anos de uso". O piso do
art. 13, § 6º (1,5 UFR-PB para moto, 2 UFR-PB para os outros) não está modelado. -/
def ipvaLei (t : Veiculo) (v : Rat) (idade : Nat) : Rat :=
  if idade > 15 then 0 else
  match t with
  | .carro => 25 / 1000 * v
  | .onibusCaminhao => 1 / 100 * v
  | .moto cc => if cc ≤ 170 then 0 else 25 / 1000 * v
  | .eletrico => 0
  | .locadora => 25 / 1000 * (80 / 100 * v)

/-- Com a EC 137/2025: veículo de passageiros com 20 anos ou mais não paga. -/
def ipvaCF (t : Veiculo) (v : Rat) (idade : Nat) : Rat :=
  if idade ≥ 20 ∧ dePassageiros t = true then 0 else ipvaLei t v idade

/-- **Provado: a Paraíba já cumpre a EC 137 com folga.** Como a isenção começa aos 16 anos (e vale
para todo veículo, ônibus e caminhão inclusive), a lei e a Constituição dão o mesmo valor em todo
caso. -/
theorem lei_igual_constituicao (t : Veiculo) (v : Rat) (idade : Nat) :
    ipvaCF t v idade = ipvaLei t v idade := by
  unfold ipvaCF
  split
  · next h =>
    have h16 : idade > 15 := by omega
    simp only [ipvaLei, h16, ↓reduceIte]
  · rfl

/-- **Degrau de idade:** um carro de R$ 20 mil paga R$ 500 com 15 anos e nada com 16. -/
theorem degrau_15_anos : ipvaLei .carro 20000 15 = 500 ∧ ipvaLei .carro 20000 16 = 0 := by
  native_decide

/-- **Degrau de cilindrada:** a moto de 170 cc não paga; a de 171 cc, do mesmo preço (R$ 20 mil),
paga R$ 500. -/
theorem degrau_170_cc :
    ipvaLei (.moto 170) 20000 1 = 0 ∧ ipvaLei (.moto 171) 20000 1 = 500 := by native_decide

/-- **Achado:** o elétrico não paga nada, qualquer que seja o preço. Um elétrico de R$ 500 mil
paga zero; um carro a gasolina de R$ 80 mil paga R$ 2.000. Pernambuco isenta só até R$ 150 mil e
a Bahia até R$ 300 mil. -/
theorem eletrico_sem_teto :
    ipvaLei .eletrico 500000 0 = 0 ∧ ipvaLei .carro 80000 0 = 2000 ∧
    PE.ipvaLei 2028 .carroEletrico 500000 1 = 12000 ∧ BA.ipva .eletrico 500000 0 = 12500 := by
  native_decide

/-- **Vizinhos:** o carro de R$ 80 mil paga R$ 2.000 na Paraíba e na Bahia, e R$ 1.920 em
Pernambuco. A moto de 150 cc e R$ 15 mil não paga na Paraíba e paga R$ 300 em Pernambuco. -/
theorem vizinhos_ipva :
    ipvaLei .carro 80000 1 = 2000 ∧ BA.ipva .carro 80000 1 = 2000 ∧
    PE.ipvaLei 2028 .carro 80000 1 = 1920 ∧
    ipvaLei (.moto 150) 15000 1 = 0 ∧ PE.ipvaLei 2028 (.moto 150) 15000 1 = 300 := by
  native_decide

/-- Locadora: o carro de R$ 100 mil paga R$ 2.000, em vez de R$ 2.500. -/
theorem locadora : ipvaLei .locadora 100000 1 = 2000 ∧ ipvaLei .carro 100000 1 = 2500 := by
  native_decide

/-! ## 3. ITCD (Lei 5.123/1989) -/

/-- Art. 6º, I (Lei 12.585/2023), herança: 2% até R$ 125 mil; 4% até 400 mil; 6% até 1 milhão;
8% acima. Parágrafo único (Lei 10.507/2015): "decomposição em faixas", cada faixa com a sua
alíquota. Não há faixa isenta. -/
def faixasHeranca : List (Rat × Rat) := [(125000, 2/100), (400000, 4/100), (1000000, 6/100)]

/-- Art. 6º, II, doação: 2% até R$ 125 mil; 4% até 1 milhão; 6% até 2 milhões; 8% acima. -/
def faixasDoacao : List (Rat × Rat) := [(125000, 2/100), (1000000, 4/100), (2000000, 6/100)]

def heranca (b : Rat) : Rat := Patrimonio.porFaixas 0 faixasHeranca (8 / 100) b
def doacao (b : Rat) : Rat := Patrimonio.porFaixas 0 faixasDoacao (8 / 100) b

theorem faixas_validas :
    Patrimonio.Valida (8 / 100) 0 faixasHeranca ∧ Patrimonio.Valida (8 / 100) 0 faixasDoacao := by
  simp only [Patrimonio.Valida, faixasHeranca, faixasDoacao]; native_decide

/-- **Provado:** o imposto nunca passa de 8% (Resolução do Senado 9/1992), na herança e na
doação. -/
theorem ate_8 (b : Rat) : heranca b ≤ 8 / 100 * max 0 b ∧ doacao b ≤ 8 / 100 * max 0 b := by
  have h1 := Patrimonio.respeita_teto (8/100) faixasHeranca 0 (8/100) b faixas_validas.1
    (by grind) (by grind)
  have h2 := Patrimonio.respeita_teto (8/100) faixasDoacao 0 (8/100) b faixas_validas.2
    (by grind) (by grind)
  simp only [heranca, doacao]
  rw [show b - 0 = b by grind] at h1 h2
  exact ⟨h1, h2⟩

/-- A mesma tabela escrita como "alíquota menos parcela a deduzir" (a lei não traz parcela; esta é
a nossa conta). Dá exatamente o mesmo imposto que as faixas, para qualquer valor. -/
def herancaTabela (b : Rat) : Rat :=
  if b ≤ 0 then 0
  else if b ≤ 125000 then 2/100 * b
  else if b ≤ 400000 then 4/100 * b - 2500
  else if b ≤ 1000000 then 6/100 * b - 10500
  else 8/100 * b - 30500

theorem parcela_a_deduzir (b : Rat) : heranca b = herancaTabela b := by
  simp only [heranca, faixasHeranca, herancaTabela, Patrimonio.porFaixas]
  repeat' split
  all_goals grind

/-- **Achado (nossa leitura): progressivo pelo monte, não pelo quinhão.** O art. 7º (Lei
10.507/2015) manda definir as alíquotas pela "soma do valor da totalidade dos bens" transmitidos.
A EC 132 (CF, art. 155, § 1º, VI) manda a progressividade "em razão do valor do quinhão". Uma
herança de R$ 2 milhões paga R$ 129.500 pela lei da Paraíba, com um ou com quatro filhos; pelo
quinhão (R$ 500 mil cada), os quatro pagariam R$ 78.000: R$ 51.500 a menos. -/
theorem monte_contra_quinhao :
    heranca 2000000 = 129500 ∧ 4 * heranca 500000 = 78000 := by native_decide

/-- **Achado:** doar em vida sai mais barato que deixar de herança, porque a tabela da doação é
mais larga. R$ 2 milhões doados pagam R$ 97.500; herdados, R$ 129.500. -/
theorem doar_sai_mais_barato : doacao 2000000 = 97500 ∧ heranca 2000000 = 129500 := by
  native_decide

/-- **Achado: doações seguidas.** O art. 8º, § 10 (Lei 11.615/2019) só soma as doações "dentro de
cada exercício civil". Doar R$ 1 milhão de uma vez paga R$ 37.500; em oito anos, R$ 125 mil por
ano, paga R$ 20.000. A LC 227/2026 (art. 155) manda somar no prazo da lei estadual; com a soma,
as oito parcelas pagariam os mesmos R$ 37.500. -/
theorem doar_aos_poucos :
    doacao 1000000 = 37500 ∧ 8 * doacao 125000 = 20000 ∧
    (Patrimonio.pagamentos doacao 0 (List.replicate 8 125000)).sum = 37500 := by native_decide

/-- **Vizinhos:** um filho que herda R$ 500 mil paga R$ 19.500 na Paraíba e R$ 11.400 em
Pernambuco. Quem herda R$ 100 mil paga R$ 2.000 na Paraíba, R$ 400 em Pernambuco e nada na Bahia. -/
theorem vizinhos_itcd :
    heranca 500000 = 19500 ∧ PE.itcmd 500000 = 11400 ∧
    heranca 100000 = 2000 ∧ PE.itcmd 100000 = 400 ∧ BA.heranca 100000 = 0 := by native_decide

/-! ## 4. Previdência dos servidores (Lei 7.517/2003, art. 13, com a LC 161/2020) -/

/-- Art. 13, II: o servidor paga 14% "sobre a totalidade da base de contribuição". -/
def servidor (s : Rat) : Rat := 14 / 100 * s

/-- Art. 13, I: o Estado paga 28% no fundo antigo (Financeiro) e 22% no novo (Capitalizado). -/
def estadoFinanceiro (s : Rat) : Rat := 28 / 100 * s
def estadoCapitalizado (s : Rat) : Rat := 22 / 100 * s

/-- **Provado:** a parte do Estado fica entre uma e duas vezes a do servidor (Lei 9.717, art. 2º). -/
theorem parte_do_estado_valida (s : Rat) (h : 0 ≤ s) :
    Rpps.parteDoEnteValida (servidor s) (estadoFinanceiro s) ∧
    Rpps.parteDoEnteValida (servidor s) (estadoCapitalizado s) := by
  simp only [Rpps.parteDoEnteValida, servidor, estadoFinanceiro, estadoCapitalizado]; grind

/-- A Paraíba tem déficit (o fundo antigo pagou R$ 3,37 bilhões e recebeu R$ 1,12 bilhão em 2025),
então o piso da EC 103 é 14%. A Paraíba cobra 14%: está no piso. -/
theorem no_piso_da_ec103 : (14 / 100 : Rat) ≥ Rpps.pisoDoEnte true := by native_decide

/-- **Reta × tabela da União:** com R$ 3 mil, o servidor paraibano paga R$ 420 e o federal R$ 248,60.
Acima de R$ 21.300, o paraibano paga menos que o federal (a virada fica perto de R$ 21,25 mil). -/
theorem reta_contra_tabela :
    servidor 3000 = 420 ∧ Rpps.faixas 3000 < 249 ∧ Rpps.faixas 3000 > 248 := by native_decide

theorem abaixo_da_uniao (s : Rat) (h : 21300 ≤ s) : servidor s < Rpps.faixas s := by
  simp only [servidor, Rpps.faixas, Inss.faixas, Inss.descontoMaximo, Inss.minimo, Inss.fim2,
    Inss.fim3, Inss.teto, Rpps.fim5, Rpps.fim6, Rpps.fim7]
  repeat' split
  all_goals grind

/-- Art. 13, XV (Lei 9.939/2012): aposentado e pensionista pagam o mesmo percentual dos ativos
"sobre a parcela que supere o limite máximo" do INSS. -/
def aposentado (s : Rat) : Rat := if s ≤ Inss.teto then 0 else 14 / 100 * (s - Inss.teto)

/-- **A Paraíba não usa a regra do déficit.** Com déficit, a Constituição (art. 149, § 1º-A)
deixaria cobrar a partir do salário mínimo; a Paraíba cobra só acima do teto do INSS. O aposentado
de R$ 5 mil paga zero (pagaria R$ 473,06 com a regra do mínimo; R$ 0 na União). Com R$ 10 mil, paga
R$ 213,42: menos que o da União (R$ 221,05) e bem menos que o da Bahia (R$ 719,18), que cobra
acima de três mínimos. -/
theorem aposentado_paraibano :
    aposentado 5000 = 0 ∧ Rpps.aposentadoComDeficit (14/100) 5000 = 47306 / 100 ∧
    aposentado 10000 = 21342 / 100 + 3 / 1000 ∧ Rpps.aposentado 10000 = 22104525 / 100000 ∧
    BA.aposentado 10000 = 71918 / 100 := by native_decide

/-! ## 5. Pessoal e dívida (LRF), saúde, educação e resultado: os números de 2025

RGF do 3º quadrimestre de 2025 (Poder Executivo) e RREO Anexo 14 (6º bimestre), no Siconfi. -/

inductive Situacao | dentro | alerta | prudencial | acima
  deriving DecidableEq, Repr

/-- LRF, art. 20, II, "c" (49%), art. 59, § 1º, II (alerta a 90%) e art. 22 (prudencial a 95%). -/
def situacao (d rcl : Rat) : Situacao :=
  if d > 49 / 100 * rcl then .acima
  else if d > 95 / 100 * (49 / 100 * rcl) then .prudencial
  else if d > 90 / 100 * (49 / 100 * rcl) then .alerta
  else .dentro

/-- Despesa total com pessoal do Executivo e receita corrente líquida ajustada (RGF Anexo 1). -/
def dtp2025 : Rat := 942697290870 / 100
def rclPessoal2025 : Rat := 2107280551855 / 100

/-- **Provado com os números declarados: a Paraíba passou do limite de alerta.** O Executivo gastou
44,74% da receita com pessoal; o alerta é 44,1% (90% de 49%). Ainda está abaixo do prudencial
(46,55%). O excesso sobre o alerta é de uns R$ 134 milhões. -/
theorem pessoal_2025_em_alerta :
    situacao dtp2025 rclPessoal2025 = .alerta ∧
    dtp2025 - 90 / 100 * (49 / 100 * rclPessoal2025) > 133000000 ∧
    dtp2025 - 90 / 100 * (49 / 100 * rclPessoal2025) < 134000000 := by native_decide

/-- Dívida consolidada líquida (RGF Anexo 2): negativa no fim de 2024 (o caixa era maior que a
dívida), positiva no fim de 2025. -/
def dcl2024 : Rat := -44869334172 / 100
def dcl2025 : Rat := 67540720691 / 100
def rclDivida2025 : Rat := 2110940959655 / 100

/-- **Provado:** a dívida líquida passou de negativa (−R$ 449 milhões) para R$ 675 milhões, 3,2% da
receita. Continua muito longe do limite de 200% (Resolução do Senado 40/2001). -/
theorem divida_2025 :
    dcl2024 < 0 ∧ 0 < dcl2025 ∧ dcl2025 < 4 / 100 * rclDivida2025 ∧
    dcl2025 < 2 * rclDivida2025 := by native_decide

/-- RREO Anexo 14, resultado primário: meta de −R$ 1,584 bilhão, resultado de −R$ 1,702 bilhão. -/
def metaPrimario2025 : Rat := -1584102000
def primario2025 : Rat := -170150448220 / 100

/-- **A meta do resultado primário não foi cumprida:** o déficit ficou R$ 117 milhões maior que o
previsto na LDO. -/
theorem primario_abaixo_da_meta :
    primario2025 < metaPrimario2025 ∧
    metaPrimario2025 - primario2025 > 117000000 := by native_decide

/-- Fundo Financeiro (antigo) em 2025: receitas e despesas (RREO Anexo 14). -/
def receitaPrevidencia2025 : Rat := 111792410921 / 100
def despesaPrevidencia2025 : Rat := 336639063298 / 100

/-- **Para cada R$ 1 que entra no fundo antigo, saem mais de R$ 3.** -/
theorem previdencia_tres_por_um : despesaPrevidencia2025 > 3 * receitaPrevidencia2025 := by
  native_decide

/-- Educação 28,13% (mínimo 25%) e saúde 16,54% (mínimo 12%), como declarado. -/
theorem minimos_2025 : (25 : Rat) ≤ 2813 / 100 ∧ (12 : Rat) ≤ 1654 / 100 := by native_decide

end Estados.PB
