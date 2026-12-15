import Legislacao.Estados.AM

/-!
# Rondônia: ICMS, IPVA, ITCD, previdência e LRF

Textos lidos em 15/12/2026 (detalhes e links em `estados/RO.md`), no portal de legislação da Sefin
(`legislacao.sefin.ro.gov.br`, texto consolidado; os dispositivos revogados aparecem só como
"REVOGADO", sem o texto antigo):

- **ICMS:** Lei 688/1996, arts. 27 e 27-A (consolidada até a Lei 6.287/2025), com a Lei 5.364/2022
  (17,5% para os essenciais da LC 194), a Lei 5.629/2023 e a Lei 5.634/2023 (geral de 19,5%).
- **IPVA:** Lei 950/2000, arts. 5º e 6º (consolidada até a Lei 5.706/2023).
- **ITCD:** Lei 959/2000, arts. 5º e 6º (consolidada até a Lei 6.012/2025); UPF/RO de 2026 pela
  Resolução 3/2025/GAB/CRE (R$ 124,46).
- **Previdência:** LC 1.100/2021, art. 57 (consolidação do RPPS; PDF no SAPL da Assembleia), e as
  LC 1.111/2021, 1.162/2022, 1.181/2023, 1.208/2023 e 1.308/2025, que não mexem no art. 57 (só a
  1.111 acrescenta o § 3º, sobre juros de atraso).
- **Constituição:** art. 155, § 6º, III (EC 132 e EC 137), no Planalto.
- **Dados:** Siconfi, RGF do 3º quadrimestre e RREO do 6º bimestre de 2024 e 2025.
-/

namespace Estados.RO

/-! ## 1. ICMS (Lei 688/1996, art. 27) -/

/-- Art. 27, I, "c": 19,5% "nos demais casos", desde 12/1/2024 (Lei 5.634/2023). A Lei 5.629/2023
tinha posto 21%, mas a 5.634 baixou para 19,5% antes de os 21% valerem. -/
def geral : Rat := 195 / 1000

inductive Produto where
  | geral
  | cestaBasica     -- "b": 12% (feijão, farinha de mandioca, carne, peixe, leite, açúcar...)
  | ouro            -- "a": 9%
  | perfume         -- "d", 3: 25%
  | arma            -- "d", 1: 25%, mais 2 do Fecoep
  | barcoDePasseio  -- "d", 5: 25%, mais 2
  | fogos           -- "d", 9: 25%, mais 2
  | cigarro         -- "g": 37%, mais 2
  | bebida          -- "h": 37% (exceto cerveja), mais 2
  | cerveja         -- "k": 34%, mais 2
  | comunicacao     -- "d", 12, pela Lei 5.364/2022: 17,5%
  | querosene       -- "d", 7 e 10 (gasolina e querosene de aviação), pela Lei 5.364/2022: 17,5%
  deriving DecidableEq, Repr

/-- Art. 27-A (Lei 6.287/2025): 2 pontos a mais para o Fecoep. -/
def fecoep : Produto → Rat
  | .arma | .barcoDePasseio | .fogos | .cigarro | .bebida | .cerveja => 2 / 100
  | _ => 0

def base : Produto → Rat
  | .geral => geral
  | .cestaBasica => 12 / 100
  | .ouro => 9 / 100
  | .perfume | .arma | .barcoDePasseio | .fogos => 25 / 100
  | .cigarro | .bebida => 37 / 100
  | .cerveja => 34 / 100
  | .comunicacao | .querosene => 175 / 1000

def aliquota (p : Produto) : Rat := base p + fecoep p

def essencial : Produto → Bool
  | .comunicacao | .querosene => true
  | _ => false

/-- **Provado:** a maior alíquota é 39% (cigarro e bebida, com o fundo): a mais alta dos quatro
estados do lote. -/
theorem maior_aliquota : ∀ p : Produto, aliquota p ≤ 39 / 100 := by
  intro p; cases p <;> native_decide

theorem cigarro_39 : aliquota .cigarro = 39 / 100 := by native_decide

/-- **Provado:** os essenciais ficam abaixo da geral (17,5% contra 19,5%). A Lei 5.364/2022 fixou
17,5%, que era a geral de então; quando a geral subiu, os essenciais ficaram onde estavam. -/
theorem essencial_abaixo_da_geral : ∀ p : Produto, essencial p = true → aliquota p < geral := by
  intro p h; cases p <;> simp_all [essencial] <;> native_decide

/-- **Provado:** o Fecoep só pega o que o ADCT (art. 82, § 1º) chama de supérfluo; desde a Lei
6.287/2025 não pega mais comunicação. -/
theorem fundo_nao_pega_essencial : ∀ p : Produto, essencial p = true → fecoep p = 0 := by
  intro p h; cases p <;> simp_all [essencial, fecoep]

/-- **Vizinhos: o telefone.** Num plano de R$ 100: R$ 17,50 em Porto Velho, R$ 20 em Manaus (o que a
Sefaz-AM aplica; a lei de lá diz R$ 30) e R$ 19 em Rio Branco. A TV por assinatura em Manaus ainda
leva o fundo de pobreza: R$ 21,10. -/
theorem telefone_porto_velho_manaus_rio_branco :
    aliquota .comunicacao * 100 = 35 / 2 ∧ AM.aliquotaSefaz 2026 .telecom * 100 = 20 ∧
    AM.aliquotaLei 2026 .telecom * 100 = 30 ∧ AC.aliquota .telecom * 100 = 19 ∧
    AM.aliquotaSefaz 2026 .tvAssinatura * 100 = 211 / 10 := by native_decide

/-- **Vizinhos: a cerveja.** Numa compra de R$ 10: R$ 3,60 de ICMS em Porto Velho, R$ 3,20 em Manaus,
R$ 2,70 em Rio Branco. -/
theorem cerveja_vizinhos :
    aliquota .cerveja * 10 = 36 / 10 ∧ AM.aliquotaSefaz 2026 .fumoBebida * 10 = 32 / 10 ∧
    AC.aliquota .cerveja * 10 = 27 / 10 := by native_decide

/-- Art. 27, I, "f": luz residencial "com consumo mensal de até 220 kWh", industrial e rural, 17%. Os
itens 2 e 5 (as outras classes) foram revogados pela Lei 5.629/2023; **nossa leitura:** a casa
acima de 220 kWh e o comércio caem nos "demais casos", 19,5%. -/
def aliquotaLuz (kwh : Nat) : Rat := if kwh ≤ 220 then 17 / 100 else geral

def icmsLuz (kwh : Nat) (preco : Rat) : Rat := aliquotaLuz kwh * (kwh * preco)

/-- **Degrau na conta de luz (nossa leitura):** com o kWh a R$ 1, a casa que gasta 220 kWh paga
R$ 37,40 de ICMS; com 221 kWh, R$ 43,10 (a alíquota maior vale para a conta toda). -/
theorem degrau_luz : icmsLuz 220 1 = 374 / 10 ∧ icmsLuz 221 1 = 43095 / 1000 := by native_decide

theorem luz_nao_passa_da_geral (k : Nat) : aliquotaLuz k ≤ geral := by
  simp only [aliquotaLuz]; split <;> native_decide

/-! ## 2. IPVA (Lei 950/2000, arts. 5º e 6º) -/

inductive Veiculo where
  | carro (cc : Nat)      -- II: 2% até 1.000 cc; IV: 3% acima
  | moto (cc : Nat)       -- II: 2%; V: zero com duas rodas até 170 cc
  | caminhao | onibus     -- I, "a": 1%
  | locadora              -- I, "b": 1%
  | aviaoParticular       -- IV: 3% ("veículo aéreo")
  | barcoDePasseio        -- IV: 3% ("veículo aquático")
  | aviaoDeLinha          -- I, "a": 1% ("veículos aéreos ... utilizados no transporte coletivo")
  deriving DecidableEq, Repr

def aliquotaIpva : Veiculo → Rat
  | .carro cc => if cc ≤ 1000 then 2 / 100 else 3 / 100
  | .moto cc => if cc ≤ 170 then 0 else 2 / 100
  | .caminhao | .onibus | .locadora | .aviaoDeLinha => 1 / 100
  | .aviaoParticular | .barcoDePasseio => 3 / 100

/-- Art. 6º, X: isentos "os veículos com 15 (quinze) anos ou mais de uso". -/
def ipva (t : Veiculo) (v : Rat) (anos : Nat) : Rat :=
  if anos ≥ 15 then 0 else aliquotaIpva t * v

/-- **Provado:** cumpre a EC 137 com folga: com 15 anos de uso nenhum veículo paga. -/
theorem cumpre_ec137 (t : Veiculo) (v : Rat) (anos : Nat) (h : anos ≥ 15) : ipva t v anos = 0 := by
  simp [ipva, h]

/-- **Degrau da cilindrada:** o carro de R$ 80 mil paga R$ 1.600 com 1.000 cc e R$ 2.400 com
1.001 cc. -/
theorem degrau_1000cc : ipva (.carro 1000) 80000 1 = 1600 ∧ ipva (.carro 1001) 80000 1 = 2400 := by
  native_decide

/-- **Degrau da moto:** a de 170 cc de R$ 15 mil não paga; a de 171 cc, R$ 300. -/
theorem degrau_170cc : ipva (.moto 170) 15000 1 = 0 ∧ ipva (.moto 171) 15000 1 = 300 := by
  native_decide

/-- **Achado (nossa leitura): avião de linha e barco de transporte pagam 1%.** Desde a EC 132, a
Constituição (art. 155, § 6º, III, "a" e "b") exclui do IPVA as "aeronaves ... de operador
certificado para prestar serviços aéreos a terceiros" e as embarcações de quem tem outorga de
transporte aquaviário. O art. 5º, I, "a" da lei de Rondônia ainda cobra 1% dos "veículos aéreos e
aquáticos utilizados no transporte coletivo": R$ 200 mil num avião de R$ 20 milhões. -/
theorem aviao_de_linha_paga : ipva .aviaoDeLinha 20000000 1 = 200000 := by native_decide

/-- **Vizinhos: o avião particular.** Um jato de R$ 5 milhões paga R$ 150 mil em Rondônia e nada no
Amazonas (que isenta todas as aeronaves). -/
theorem aviao_porto_velho_manaus :
    ipva .aviaoParticular 5000000 1 = 150000 ∧ AM.ipva 2026 .aviao 5000000 1 = 0 := by native_decide

/-- **Vizinhos: o carro.** O de R$ 80 mil e 1.600 cc paga R$ 2.400 em Porto Velho, R$ 1.600 em Manaus
e em Rio Branco. Com 15 anos de uso: nada em Porto Velho, R$ 1.600 em Manaus (lá, só com mais de
15) e em Rio Branco. -/
theorem carro_vizinhos :
    ipva (.carro 1600) 80000 1 = 2400 ∧ AM.ipva 2026 (.carro 1600) 80000 1 = 1600 ∧
    AC.ipvaLei false .carro 80000 1 = 1600 ∧
    ipva (.carro 1600) 80000 15 = 0 ∧ AM.ipva 2026 (.carro 1600) 80000 15 = 1600 ∧
    AC.ipvaLei false .carro 80000 15 = 1600 := by native_decide

/-! ## 3. ITCD (Lei 959/2000, arts. 5º e 6º) -/

/-- UPF/RO de 2026 (Resolução 3/2025/GAB/CRE). -/
def upf : Rat := 12446 / 100

/-- Art. 5º: 2% "quando a base de cálculo for igual ou inferior a 1.250 UPFs"; 3% acima e abaixo de
6.170 UPFs; 4% de 6.170 UPFs em diante. **É uma alíquota só sobre o valor inteiro**, não por
faixas. Art. 6º, IV: isento até 62 UPFs (por herdeiro ou donatário, § 2º). -/
def itcd (b : Rat) : Rat :=
  if b ≤ 62 * upf then 0
  else if b ≤ 1250 * upf then 2 / 100 * b
  else if b < 6170 * upf then 3 / 100 * b
  else 4 / 100 * b

theorem faixas_em_reais :
    62 * upf = 771652 / 100 ∧ 1250 * upf = 155575 ∧ 6170 * upf = 7679182 / 10 := by native_decide

/-- **Provado:** nunca passa de 4% (metade do teto do Senado). -/
theorem itcd_ate_4 (b : Rat) (hb : 0 ≤ b) : itcd b ≤ 4 / 100 * b := by
  simp only [itcd]; repeat' split
  all_goals grind

/-- **Achado: degraus em que quem herda mais fica com menos.** Herança de R$ 155.575: R$ 3.111,50 de
imposto. Com um centavo a mais, toda a base passa a 3%: R$ 4.667,25. Quem herda R$ 155.576 fica
com R$ 1.554,78 a menos que quem herda R$ 155.575. -/
theorem degrau_1250_upf :
    itcd 155575 = 311150 / 100 ∧ itcd (15557501 / 100) > 4667 ∧
    (155575 - itcd 155575) - (155576 - itcd 155576) = 155478 / 100 := by native_decide

/-- No segundo degrau (6.170 UPFs, R$ 767.918,20), um centavo custa R$ 7.679,18. -/
theorem degrau_6170_upf :
    itcd (76791820 / 100) - itcd (76791819 / 100) > 7679 := by native_decide

/-- E no primeiro, a isenção: R$ 7.716,52 não paga; R$ 7.716,53 paga R$ 154,33. -/
theorem degrau_isencao :
    itcd (771652 / 100) = 0 ∧ itcd (771653 / 100) > 154 ∧ itcd (771653 / 100) < 15434 / 100 := by
  native_decide

/-- **Vizinhos:** herança de R$ 1 milhão para um filho: R$ 40.000 em Porto Velho, R$ 38.000 em Rio
Branco, nada em Manaus. De R$ 10 milhões: R$ 400 mil, R$ 623 mil e R$ 300 mil. -/
theorem heranca_vizinhos :
    itcd 1000000 = 40000 ∧ AC.heranca 1000000 = 38000 ∧ AM.herancaA 1000000 = 0 ∧
    itcd 10000000 = 400000 ∧ AC.heranca 10000000 = 623000 ∧ AM.herancaA 10000000 = 300000 := by
  native_decide

/-! ## 4. Previdência dos servidores (LC 1.100/2021, art. 57) -/

/-- II: 14% sobre a remuneração do servidor ativo. -/
def servidor (s : Rat) : Rat := 14 / 100 * s

/-- I: o Estado paga 18% desde 2022 (17% em 2021). -/
def estado (s : Rat) : Rat := 18 / 100 * s

theorem parte_do_estado (s : Rat) (h : 0 ≤ s) : Rpps.parteDoEnteValida (servidor s) (estado s) := by
  simp only [Rpps.parteDoEnteValida, servidor, estado]; grind

/-- III: aposentado e pensionista pagam 14% "sobre o montante de proventos que supere 3 (três)
salários mínimos nacional, enquanto houver déficit atuarial"; sem déficit, do que passa do teto do
INSS. O § 1º diz que segregar massas ou ter plano de amortização "não será considerada ausência de
déficit". -/
def aposentado (deficit : Bool) (s : Rat) : Rat :=
  let piso := if deficit then 3 * Inss.minimo else Inss.teto
  if s ≤ piso then 0 else 14 / 100 * (s - piso)

/-- **Achado: Rondônia usa a regra do déficit, e os vizinhos não.** O aposentado de R$ 5 mil paga
R$ 19,18 em Rondônia, nada no Acre e no Amazonas, e pagaria R$ 473,06 se a regra fosse a do
salário mínimo inteiro. O de R$ 10 mil paga R$ 719,18 em Rondônia e R$ 213,42 no Amazonas. -/
theorem aposentado_vizinhos :
    aposentado true 5000 = 1918 / 100 ∧ AC.aposentado false 5000 = 0 ∧
    AM.aposentado false 5000 = 0 ∧ Rpps.aposentadoComDeficit (14 / 100) 5000 = 47306 / 100 ∧
    aposentado true 10000 = 71918 / 100 ∧ AM.aposentado false 10000 = 213423 / 1000 := by
  native_decide

/-- **Provado:** com déficit, o aposentado nunca paga menos que pagaria sem ele (3 salários mínimos
ficam abaixo do teto). -/
theorem deficit_cobra_mais (s : Rat) : aposentado false s ≤ aposentado true s := by
  have : 3 * Inss.minimo < Inss.teto := by native_decide
  simp only [aposentado, ite_true, Bool.false_eq_true, ite_false]
  repeat' split
  all_goals grind

/-! ## 5. Pessoal, dívida, saúde e educação: os números de 2025 (Siconfi) -/

def dtp2025 : Rat := 608216307321 / 100
def rcl2025 : Rat := 1580058090264 / 100
def dcl2025 : Rat := -79292387156 / 100

/-- **Provado com os números declarados:** pessoal em 38,49% da receita (abaixo do alerta de 44,1%);
a dívida líquida é negativa: o caixa passa a dívida em R$ 793 milhões. -/
theorem pessoal_e_divida_2025 :
    dtp2025 < 90 / 100 * (49 / 100 * rcl2025) ∧ dtp2025 < 385 / 1000 * rcl2025 ∧ dcl2025 < 0 := by
  native_decide

/-- **O órgão declara (RREO Anexo 14): o primário de 2025 foi R$ 293,8 milhões negativo, com meta de
−R$ 33,8 milhões.** O quadro escreve "868,52%" de cumprimento: a conta divide um déficit por outro;
**nossa leitura:** o déficit foi quase nove vezes o previsto, não um cumprimento de 868%. -/
def primario2025 : Rat := -29378353484 / 100
def meta2025 : Rat := -33825619

theorem meta_2025 :
    primario2025 < meta2025 ∧ primario2025 / meta2025 > 868 / 100 ∧ primario2025 / meta2025 < 869 / 100 := by
  native_decide

/-- Educação 25,52% (gasto declarado R$ 3.447.756.492,11): folga entre R$ 69 e R$ 71 milhões. -/
def educacao2025 : Rat := 344775649211 / 100

theorem folga_educacao :
    PE.folga educacao2025 (25515 / 1000) > 69000000 ∧
    PE.folga educacao2025 (25525 / 1000) < 71000000 := by native_decide

end Estados.RO
