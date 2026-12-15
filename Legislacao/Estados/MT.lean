import Legislacao.Icms
import Legislacao.Patrimonio
import Legislacao.Rpps
import Legislacao.Estados.GO
import Legislacao.Estados.DF
import Legislacao.Estados.ES

/-!
# Mato Grosso: ICMS, IPVA, ITCD, previdência dos servidores, pessoal e dívida

Textos lidos em 15/12/2026, no consolidado da Sefaz-MT (detalhes e links em `estados/MT.md`). A
Sefaz-MT deixa a "redação original" e a "redação anterior" no meio do texto, cada uma depois da
nota de quem a mudou. Só o texto em vigor entrou.

- **ICMS:** Lei 7.098/1998, art. 14 (com a LC 708/2021 e a LC 798/2024).
- **IPVA:** Lei 7.301/2000, arts. 6º e 7º.
- **ITCD:** Lei 7.850/2002, arts. 6º e 19 (Lei 10.488/2016). UPF/MT de dezembro de 2026: R$ 265,65.
- **Previdência:** LC 202/2004, art. 2º (LC 654/2020, LC 700/2021, LC 712/2021).
- **Dados:** Siconfi (Tesouro), RGF do 3º quadrimestre e RREO Anexo 14 de 2025.

Valores em reais, salvo quando dito.
-/

namespace Estados.MT

/-! ## 1. ICMS (Lei 7.098/1998, art. 14) -/

/-- Art. 14, I: 17%, o mesmo número desde a lei de 1998. -/
def geral : Rat := 17/100

inductive Produto where
  | outro
  | arma | cigarro                  -- art. 14, IX: 35%
  | bebidaAlcoolica | cerveja       -- art. 14, IV, "a", 8, e IV-A: 25%
  | joia | perfume | barco          -- art. 14, IV, "a", 9 a 11: 25%
  | cervejaArtesanal                -- art. 14, III-A: 18%
  | comunicacao                     -- art. 14, I, "h": 17%
  | cestaBasica                     -- art. 14, II, "c": arroz, feijão, carne, pão, GLP, 12%
  deriving DecidableEq, Repr

/-- Art. 14, § 9º: 2 pontos a mais para o Fundo Estadual de Combate e Erradicação da Pobreza, nos
incisos III-A, IV ("a", 8 a 11), IV-A e IX, **e também nas alíneas "g" e "h" do inciso I, a
comunicação**. A nota da própria Sefaz no § 9º diz que o STF (ADI 7.815) suspendeu os 2 pontos da
comunicação a partir de 1º/1/2027. O parâmetro `ano` guarda isso. -/
def fundo (ano : Nat) : Produto → Rat
  | .comunicacao => if ano ≤ 2026 then 2/100 else 0
  | .outro | .cestaBasica => 0
  | _ => 2/100

def essencial : Produto → Bool
  | .comunicacao | .cestaBasica => true
  | _ => false

def base : Produto → Rat
  | .arma | .cigarro => 35/100
  | .bebidaAlcoolica | .cerveja | .joia | .perfume | .barco => 25/100
  | .cervejaArtesanal => 18/100
  | .cestaBasica => 12/100
  | .comunicacao | .outro => geral

def aliquota (ano : Nat) (p : Produto) : Rat := base p + fundo ano p

/-- Arma e cigarro pagam 37%: o número mais alto deste lote (o DF cobra 31% da bebida e do fumo, o
ES 27%). Nenhum produto passa disso. -/
theorem maior_aliquota : aliquota 2026 .cigarro = 37/100 ∧
    (∀ p : Produto, aliquota 2026 p ≤ 37/100) ∧
    aliquota 2026 .cigarro > DF.aliquotaLei .fumo ∧
    aliquota 2026 .cigarro > ES.aliquota true .fumo := by
  refine ⟨by native_decide, ?_, by native_decide, by native_decide⟩
  intro p; cases p <;> native_decide

/-- **Achado: o fundo de pobreza na conta do celular, até 2026.** A comunicação é essencial (LC 194)
e o ADCT (art. 82) só deixa o adicional em produto supérfluo. Em 2026 ela paga 19%, acima da
geral; numa conta de R$ 100, R$ 2 a mais. Em 2027, com a decisão do STF, volta a 17%. -/
theorem fundo_na_comunicacao :
    aliquota 2026 .comunicacao = 19/100 ∧ aliquota 2026 .comunicacao > geral ∧
    aliquota 2027 .comunicacao = geral ∧
    (aliquota 2026 .comunicacao - aliquota 2027 .comunicacao) * 100 = 2 := by native_decide

/-- **Provado:** a partir de 2027 o fundo só pega produto não essencial e nenhum essencial passa
da geral. -/
theorem a_partir_de_2027 : ∀ p : Produto, essencial p = true →
    fundo 2027 p = 0 ∧ aliquota 2027 p ≤ geral := by
  intro p h; cases p <;> simp_all [essencial] <;> native_decide

/-- A cerveja da microcervejaria artesanal paga 20%; a outra, 27%. Num fardo de R$ 100, R$ 7 a
menos. O critério é o tamanho de quem faz, não o estado de onde vem. -/
theorem cerveja_artesanal :
    aliquota 2026 .cervejaArtesanal = 20/100 ∧ aliquota 2026 .cerveja = 27/100 := by native_decide

/-- O produto comum: 17% no MT, 19% em Goiás, 20% no DF. -/
theorem geral_dos_vizinhos : geral < GO.geral ∧ geral < DF.geral ∧ geral = ES.geral := by
  native_decide

/-! ### A luz de casa: o degrau dos 150 kWh -/

/-- Art. 14, VII, "a": residencial até 150 kWh, 12%; acima, 17%. "a-1": rural até 1.000 kWh, 12%;
acima, 17%. **Nossa leitura:** a alíquota vale para a conta inteira. Tarifa de exemplo: R$ 1/kWh. -/
def icmsLuz (rural : Bool) (kwh : Nat) : Rat :=
  (if kwh ≤ (if rural then 1000 else 150) then 12/100 else 17/100) * kwh

/-- **Degrau:** 150 kWh pagam R$ 18; 151 kWh, R$ 25,67. Um kWh a mais (R$ 1) custa R$ 7,67. No
campo, o degrau é em 1.000 kWh: de R$ 120 para R$ 170,17. -/
theorem degrau_150_kwh :
    icmsLuz false 150 = 18 ∧ icmsLuz false 151 = 2567/100 ∧
    icmsLuz true 1000 = 120 ∧ icmsLuz true 1001 = 17017/100 := by native_decide

theorem consumidor_paga_a_do_mt (i p1 p2 : Rat) :
    Icms.origem i p1 + Icms.destino i geral p1 p2 = geral * p2 :=
  Icms.total_e_do_destino i geral p1 p2

/-! ## 2. IPVA (Lei 7.301/2000) -/

inductive Veiculo where
  | onibusOuCaminhao      -- art. 6º, I: 1%
  | moto (cc : Nat)       -- art. 6º, I-A a IV: 1%, 2,5%, 3%, 3,5%
  | carro (cc : Nat)      -- art. 6º, V e VII: 2% até 1.000 cc, 3% acima
  | utilitario            -- art. 6º, VI: 2,5%
  | competicao            -- art. 6º, VIII: 4%
  deriving DecidableEq, Repr

def dePassageiros : Veiculo → Bool
  | .onibusOuCaminhao => false
  | _ => true

/-- Art. 6º. I-B: locadora paga 1% se o carro é "registrado neste Estado" e, desde 2025 (§ 2º), se
foi comprado de concessionária instalada no MT. -/
def aliquotaIpva (locadoraMT : Bool) : Veiculo → Rat
  | .onibusOuCaminhao => 1/100
  | .moto cc => if cc ≤ 180 then 1/100 else if cc ≤ 300 then 25/1000
                else if cc ≤ 600 then 3/100 else 35/1000
  | .carro cc => if locadoraMT then 1/100 else if cc ≤ 1000 then 2/100 else 3/100
  | .utilitario => if locadoraMT then 1/100 else 25/1000
  | .competicao => 4/100

/-- Art. 7º, IX: "veículo com mais de 18 (dezoito) anos de fabricação", isento. -/
def ipvaLei (v : Veiculo) (locadoraMT : Bool) (idade : Nat) (valor : Rat) : Rat :=
  if idade > 18 then 0 else aliquotaIpva locadoraMT v * valor

/-- Com a EC 137/2025: veículo de passageiros com 20 anos ou mais não paga. -/
def ipvaCF (v : Veiculo) (l : Bool) (idade : Nat) (valor : Rat) : Rat :=
  if idade ≥ 20 ∧ dePassageiros v then 0 else ipvaLei v l idade valor

/-- **Provado:** a lei do MT vai além da EC 137 (isenta a partir de 19 anos); as duas contas dão
sempre o mesmo. -/
theorem lei_cumpre_ec137 (v : Veiculo) (l : Bool) (idade : Nat) (x : Rat) :
    ipvaCF v l idade x = ipvaLei v l idade x := by
  simp only [ipvaCF, ipvaLei]
  by_cases h : idade ≥ 20
  · have : idade > 18 := by omega
    simp [this]
  · simp [h]

/-- **Degrau das 180 cilindradas:** a moto de R$ 20 mil paga R$ 200 com 180 cc e R$ 500 com
181 cc. A de 601 cc paga 3,5%, mais que o carro (3%). -/
theorem degrau_180_cc :
    ipvaLei (.moto 180) false 2 20000 = 200 ∧ ipvaLei (.moto 181) false 2 20000 = 500 ∧
    aliquotaIpva false (.moto 601) > aliquotaIpva false (.carro 2000) := by native_decide

/-- **Degrau dos 1.000 cc:** o carro de R$ 70 mil paga R$ 1.400 com motor 1.0 e R$ 2.100 com
motor de 1.001 cc. -/
theorem degrau_1000_cc :
    ipvaLei (.carro 1000) false 2 70000 = 1400 ∧ ipvaLei (.carro 1001) false 2 70000 = 2100 := by
  native_decide

/-- **Degrau dos 18 anos:** o carro de R$ 15 mil paga R$ 450 com 18 anos e nada com 19. -/
theorem degrau_18_anos :
    ipvaLei (.carro 1600) false 18 15000 = 450 ∧ ipvaLei (.carro 1600) false 19 15000 = 0 := by
  native_decide

/-- **Locadora:** R$ 1.000 num carro de R$ 100 mil comprado de concessionária do MT; R$ 3.000 se
veio de outro estado. **Nossa leitura:** tratar diferente pela procedência esbarra na CF, art. 152. -/
theorem locadora : ipvaLei (.carro 1600) true 1 100000 = 1000 ∧
    ipvaLei (.carro 1600) false 1 100000 = 3000 := by native_decide

/-- O carro de R$ 100 mil e 3 anos (motor acima de 1.0, mais de 100 cv): R$ 3.000 no MT, R$ 3.750
em Goiás, R$ 3.000 no DF, R$ 2.000 no ES. -/
theorem comparacao :
    ipvaLei (.carro 1600) false 3 100000 = 3000 ∧
    GO.ipva .carroMaisDe100cv 3 0 false 100000 = 3750 ∧
    ES.ipvaLei .carro false false 3 100000 = 2000 := by native_decide

/-! ## 3. ITCD (Lei 7.850/2002, art. 19) -/

/-- UPF/MT de dezembro de 2026 (Portaria Sefaz 234/2026). Muda todo mês com o IPCA. -/
def upf : Rat := 26565 / 100

/-- Art. 19, I (herança, "considerado o quinhão de cada herdeiro"): isento até 1.500 UPF; 2% até
4.000; 4% até 8.000; 6% até 16.000; 8% acima. § 3º: cada alíquota só sobre a parte da faixa. -/
def faixasHeranca : List (Rat × Rat) :=
  [(1500 * upf, 0), (4000 * upf, 2/100), (8000 * upf, 4/100), (16000 * upf, 6/100)]

/-- Art. 19, II (doação): isento até 500 UPF; 2% até 1.000; 4% até 4.000; 6% até 10.000; 8% acima. -/
def faixasDoacao : List (Rat × Rat) :=
  [(500 * upf, 0), (1000 * upf, 2/100), (4000 * upf, 4/100), (10000 * upf, 6/100)]

def tabela (fs : List (Rat × Rat)) (b : Rat) : Rat := Patrimonio.porFaixas 0 fs (8/100) b

/-- § 6º: "fica dispensado o pagamento do imposto quando o valor a pagar for inferior a 1 UPF". -/
def devido (fs : List (Rat × Rat)) (b : Rat) : Rat :=
  if tabela fs b < upf then 0 else tabela fs b

def heranca (q : Rat) : Rat := devido faixasHeranca q
def doacao (b : Rat) : Rat := devido faixasDoacao b

theorem tabelas_validas : Patrimonio.Valida (8/100) 0 faixasHeranca ∧
    Patrimonio.Valida (8/100) 0 faixasDoacao := by
  simp only [Patrimonio.Valida, faixasHeranca, faixasDoacao, upf]; native_decide

/-- **Provado:** nunca passa de 8% (Resolução do Senado 9/1992), na herança e na doação. -/
theorem itcd_ate_8 (q : Rat) :
    tabela faixasHeranca q ≤ 8/100 * max 0 q ∧ tabela faixasDoacao q ≤ 8/100 * max 0 q := by
  have h := Patrimonio.respeita_teto (8/100) faixasHeranca 0 (8/100) q tabelas_validas.1
    (by grind) (by grind)
  have d := Patrimonio.respeita_teto (8/100) faixasDoacao 0 (8/100) q tabelas_validas.2
    (by grind) (by grind)
  simp only [tabela]; rw [show q - 0 = q by grind] at h d; exact ⟨h, d⟩

/-- **Achado: o degrau do § 6º.** O imposto abaixo de 1 UPF não se cobra; então a herança de até
R$ 411.757,49 não paga nada, e com um centavo a mais (1.550 UPF) paga R$ 265,65 de uma vez. -/
theorem degrau_dispensa :
    heranca (41175749/100) = 0 ∧ heranca (41175750/100) = upf ∧ upf = 26565/100 := by
  native_decide

/-- **EC 132: o MT cumpre a progressividade pelo quinhão.** Uma herança de R$ 4 milhões para um
só herdeiro paga R$ 168.274,50; dividida entre quatro, cada um com R$ 1 milhão, R$ 12.030,50 cada,
R$ 48.122 no total. -/
theorem progressivo_por_quinhao :
    heranca 4000000 = 33654900/200 ∧ heranca 1000000 = 1203050/100 ∧
    4 * heranca 1000000 = 48122 := by native_decide

/-- Herança de R$ 1 milhão para um herdeiro: R$ 12.030,50 no MT, R$ 40 mil no DF e no ES, R$ 63.500
em Goiás. -/
theorem um_milhao :
    heranca 1000000 < 12031 ∧ DF.heranca 2026 1000000 1 = 40000 ∧ ES.itcmd 1000000 = 40000 ∧
    GO.itcd false 1000000 = 63500 := by native_decide

/-- Art. 19, § 5º: as doações se somam "no mesmo ano civil". Duas doações de R$ 132.825 (500 UPF
cada), uma em dezembro e outra em janeiro, não pagam nada; no mesmo ano, a soma paga R$ 2.656,50.
**Nossa leitura:** como no ES, a virada do ano é um atalho. -/
theorem virada_do_ano :
    doacao 132825 + doacao 132825 = 0 ∧
    (Patrimonio.pagamentos doacao 0 [132825, 132825]).sum = 265650/100 := by native_decide

/-! ## 4. Previdência dos servidores (LC 202/2004, art. 2º) -/

/-- Art. 2º, I: 14% sobre tudo (quem entrou antes da previdência complementar). -/
def ativo (s : Rat) : Rat := 14/100 * s

/-- Art. 2º, II e §§ 5º e 10: por causa do déficit, o aposentado paga 14% sobre o que passa de um
salário mínimo; se ganha até R$ 9.000, só sobre o que passa de R$ 3.300. Valores do texto (o § 11
manda corrigir pela revisão geral; não achamos o valor corrigido). -/
def aposentado (s : Rat) : Rat :=
  if s ≤ 9000 then 14/100 * max 0 (s - 3300) else 14/100 * (s - Inss.minimo)

/-- **Achado: o degrau dos R$ 9 mil.** Quem ganha R$ 9.000 paga R$ 798; quem ganha R$ 9.000,01
paga R$ 1.033,06. Um centavo a mais na aposentadoria custa R$ 235,06 por mês. -/
theorem degrau_9_mil :
    aposentado 9000 = 798 ∧ aposentado (900001/100) - aposentado 9000 > 235 ∧
    aposentado (900001/100) - aposentado 9000 < 23507/100 := by native_decide

/-- O aposentado com R$ 6 mil: R$ 378 no MT, R$ 427,50 em Goiás, R$ 481,69 no DF, zero no ES. -/
theorem aposentado_6_mil :
    aposentado 6000 = 378 ∧ GO.aposentado 6000 = 855/2 ∧ ES.aposentado 6000 = 0 ∧
    aposentado 6000 < DF.aposentado 6000 := by native_decide

/-- Art. 2º, V e § 12 (LC 712/2021): o militar paga 10,5% até R$ 9 mil e 14% só sobre o que passa.
O civil paga 14% sobre tudo. Com R$ 12 mil, R$ 1.365 contra R$ 1.680. -/
def militar (s : Rat) : Rat := 105/1000 * min s 9000 + 14/100 * max 0 (s - 9000)

theorem militar_paga_menos : militar 12000 = 1365 ∧ ativo 12000 = 1680 := by native_decide

/-- § 1º: o Estado paga o mesmo que o servidor (uma vez). Dentro da regra (de 1 a 2 vezes) e no
piso da EC 103 (14%). -/
theorem patronal_valido (s : Rat) (h : 0 ≤ s) : Rpps.parteDoEnteValida (ativo s) (ativo s) := by
  simp only [Rpps.parteDoEnteValida, ativo]; constructor <;> grind

theorem no_piso_da_ec103 : (14/100 : Rat) ≥ Rpps.pisoDoEnte true := by native_decide

/-! ## 5. Pessoal, dívida, saúde e educação em 2025 (Siconfi) -/

def ano2025 : SC.Ano where
  rcl := 37063711759.12
  pessoalExecutivo := 13445354675.7
  rclDivida := 37231695580.12
  dcl := -5549777994.38
  saudePct := 16.74
  educacaoPct := 25.92
  primario := -274442646.78

/-- **O MT cumpre tudo em 2025**: pessoal em 36,28% da receita, dívida líquida negativa. -/
theorem cumpre_2025 : SC.cumpre ano2025 ∧ ano2025.dcl < 0 ∧
    ano2025.pessoalExecutivo < 37/100 * ano2025.rcl := by native_decide

/-- A dívida bruta (R$ 4,43 bilhões) é menor que o caixa e os créditos (R$ 9,98 bilhões). -/
theorem divida_negativa : ano2025.dcl = 4432226453.42 - 9982004447.8 := by native_decide

/-- Resultado primário: −R$ 274 milhões, muito melhor que a meta de −R$ 3,98 bilhões. -/
theorem primario_melhor_que_a_meta : (-3981552558.22 : Rat) < ano2025.primario := by native_decide

end Estados.MT
