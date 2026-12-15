/-!
# Impostos sobre o patrimônio: ITR, ITCMD e IPVA

Textos lidos em 15/12/2026:

- **ITR** (da União): CF art. 153, VI e § 4º; Lei 9.393/1996, arts. 2º (pequena gleba), 10
  (VTN, área tributável, grau de utilização), 11 (alíquota da tabela do Anexo, mínimo de R$ 10) e
  o Anexo (Planalto). Repartição: CF art. 158, II (50% para a cidade, ou 100% se ela cobrar).
- **ITCMD** (dos estados): CF art. 155, I e § 1º, com a EC 132/2023 (progressivo pelo valor do
  quinhão, inciso VI); Resolução do Senado 9/1992 (máximo de 8%; cópia da Câmara, legin);
  LC 227/2026, Livro II, arts. 146 a 164 (Planalto), em especial art. 155 (doações sucessivas
  somadas), art. 156 (progressivo, por faixas "naquilo que a exceder") e arts. 158 e 159 (qual
  estado cobra). Lei de São Paulo 10.705/2000, art. 16 (Alesp, texto consolidado).
- **IPVA** (dos estados): CF art. 155, III e § 6º (EC 132 e EC 137/2025: barcos e aviões entram;
  carro de passeio com 20 anos ou mais fica de fora); art. 158, III (50% para a cidade).
  Lei de São Paulo 13.296/2008, art. 9º (alíquotas; Alesp, texto consolidado).
-/

namespace Patrimonio

/-! ## ITR -/

/-- Faixa de área total (Anexo da Lei 9.393): 0 até 50 ha, …, 5 acima de 5.000 ha. -/
def faixaArea (ha : Rat) : Nat :=
  if ha ≤ 50 then 0 else if ha ≤ 200 then 1 else if ha ≤ 500 then 2
  else if ha ≤ 1000 then 3 else if ha ≤ 5000 then 4 else 5

/-- Faixa do grau de utilização (GU, em %): 0 acima de 80, …, 4 até 30. -/
def faixaGU (gu : Rat) : Nat :=
  if gu > 80 then 0 else if gu > 65 then 1 else if gu > 50 then 2 else if gu > 30 then 3 else 4

/-- O Anexo da Lei 9.393, em % (linha = área, coluna = GU). -/
def anexo : List (List Rat) :=
  [ [3/100,  20/100,  40/100,  70/100,  1],
    [7/100,  40/100,  80/100,  140/100, 2],
    [10/100, 60/100,  130/100, 230/100, 330/100],
    [15/100, 85/100,  190/100, 330/100, 470/100],
    [30/100, 160/100, 340/100, 6,       860/100],
    [45/100, 3,       640/100, 12,      20] ]

def celula (i j : Nat) : Rat := ((anexo.getD i []).getD j 0)

/-- Alíquota do ITR, em %. -/
def aliquotaItr (ha gu : Rat) : Rat := celula (faixaArea ha) (faixaGU gu)

/-- Art. 11: alíquota sobre o valor da terra nua tributável, nunca menos de R$ 10. Art. 2º: a
pequena gleba explorada pelo dono que não tem outro imóvel não paga. -/
def itr (pequenaGleba : Bool) (ha gu vtnt : Rat) : Rat :=
  if pequenaGleba then 0 else max 10 (vtnt * aliquotaItr ha gu / 100)

/-- A tabela é coerente: quanto maior a área, maior a alíquota; quanto menos usada a terra,
maior a alíquota (em toda linha e coluna). -/
theorem anexo_monotono :
    (∀ i < 5, ∀ j < 5, celula i j ≤ celula (i+1) j) ∧
    (∀ i < 6, ∀ j < 4, celula i j ≤ celula i (j+1)) := by
  native_decide

/-- Os extremos: de 0,03% (até 50 ha, bem usada) a 20% (acima de 5.000 ha, até 30% usada). -/
theorem extremos : (∀ i < 6, ∀ j < 5, 3/100 ≤ celula i j ∧ celula i j ≤ 20) ∧
    celula 0 0 = 3/100 ∧ celula 5 4 = 20 := by
  native_decide

/-- Na mesma área grande, a terra pouco usada paga 44 vezes a bem usada (20 / 0,45). -/
theorem improdutiva_paga_44_vezes : celula 5 4 / celula 5 0 = 400 / 9 := by native_decide

/-- Degrau de área: a alíquota vale sobre o valor todo. Uma fazenda de 5.000 ha com R$ 50 milhões
de terra nua e GU até 30% paga 8,6%; com 1 ha a mais (R$ 10 mil), paga 20% sobre tudo. -/
theorem degrau_um_hectare :
    itr false 5000 20 50000000 = 4300000 ∧
    itr false 5001 20 50010000 = 10002000 := by
  native_decide

/-- Degrau de uso: na mesma fazenda grande, passar de 80% para 80,01% de uso derruba a alíquota
de 3% para 0,45%. -/
theorem degrau_uso :
    itr false 6000 80 50000000 = 1500000 ∧ itr false 6000 (8001/100) 50000000 = 225000 := by
  native_decide

/-- O mínimo de R$ 10 (art. 11, § 2º). -/
theorem minimo_dez : itr false 10 90 1000 = 10 := by native_decide

/-- Art. 10, § 1º, III: VTNt = VTN × área tributável / área total (tira APP, reserva legal…). -/
def vtnt (vtn areaTrib areaTotal : Rat) : Rat := vtn * areaTrib / areaTotal

/-- Repartição (CF art. 158, II): 50% do ITR para a cidade; 100% se ela optar por cobrar. -/
def cotaCidadeItr (cobra : Bool) (arrecadado : Rat) : Rat :=
  if cobra then arrecadado else arrecadado / 2

/-! ## ITCMD -/

/-- Tabela progressiva "por faixas" (LC 227, art. 156, § 2º): cada faixa `(teto, alíquota)`
vale só para a parte da base entre o teto anterior e o seu; acima do último teto, `topo`. -/
def porFaixas (piso : Rat) : List (Rat × Rat) → Rat → Rat → Rat
  | [], topo, b => topo * max 0 (b - piso)
  | (teto, a) :: r, topo, b => a * max 0 (min b teto - piso) + porFaixas teto r topo b

/-- Faixas ordenadas a partir de `piso`, todas com alíquota entre 0 e `m`. -/
def Valida (m : Rat) : Rat → List (Rat × Rat) → Prop
  | _, [] => True
  | piso, (teto, a) :: r => piso ≤ teto ∧ 0 ≤ a ∧ a ≤ m ∧ Valida m teto r

private theorem parte (p t b : Rat) (h : p ≤ t) :
    max 0 (min b t - p) + max 0 (b - t) = max 0 (b - p) := by
  grind

/-- Se nenhuma faixa passa de `m` (8% pela Resolução do Senado 9/1992), o imposto nunca passa de
`m` da base, por mais faixas que a tabela tenha. -/
theorem respeita_teto (m : Rat) : ∀ (fs : List (Rat × Rat)) (piso topo b : Rat),
    Valida m piso fs → 0 ≤ topo → topo ≤ m →
    porFaixas piso fs topo b ≤ m * max 0 (b - piso) := by
  intro fs
  induction fs with
  | nil => intro piso topo b _ h0 h1; simp only [porFaixas]
           exact Rat.mul_le_mul_of_nonneg_right h1 (by grind)
  | cons f r ih =>
    intro piso topo b hv h0 h1
    obtain ⟨teto, a⟩ := f
    simp only [Valida] at hv
    obtain ⟨hpt, ha0, ham, hr⟩ := hv
    have hi := ih teto topo b hr h0 h1
    have hp := parte piso teto b hpt
    simp only [porFaixas]
    have e1 : a * max 0 (min b teto - piso) ≤ m * max 0 (min b teto - piso) :=
      Rat.mul_le_mul_of_nonneg_right ham (by grind)
    have : m * max 0 (b - piso) = m * max 0 (min b teto - piso) + m * max 0 (b - teto) := by
      rw [← hp]; grind
    grind

/-- Doações sucessivas (LC 227, art. 155): cada nova doação recalcula o imposto sobre o total já
doado e desconta o que foi pago. -/
def pagamentos (imp : Rat → Rat) : Rat → List Rat → List Rat
  | _, [] => []
  | acum, d :: ds => (imp (acum + d) - imp acum) :: pagamentos imp (acum + d) ds

/-- Fatiar a doação não adianta: a soma das parcelas é o imposto sobre o total, qualquer que
seja a tabela. -/
theorem fatiar_nao_adianta (imp : Rat → Rat) : ∀ (ds : List Rat) (acum : Rat),
    (pagamentos imp acum ds).sum = imp (acum + ds.sum) - imp acum := by
  intro ds
  induction ds with
  | nil => intro acum; simp [pagamentos]; grind
  | cons d ds ih =>
    intro acum
    simp only [pagamentos, List.sum_cons]
    rw [ih (acum + d)]
    have : acum + d + ds.sum = acum + (d + ds.sum) := by grind
    rw [this]; grind

/-- Tabela de EXEMPLO (não é de estado nenhum): 2% até R$ 100 mil, 4% até 500 mil, 6% até
2 milhões, 8% acima. -/
def exemplo (b : Rat) : Rat := porFaixas 0 [(100000, 2/100), (500000, 4/100), (2000000, 6/100)] (8/100) b

theorem exemplo_valido : Valida (8/100) 0 [(100000, 2/100), (500000, 4/100), (2000000, 6/100)] := by
  simp only [Valida]; native_decide

/-- Sem a regra do art. 155, quatro doações de R$ 1 milhão pagariam R$ 192 mil; com ela, pagam
os R$ 268 mil do total de R$ 4 milhões. -/
theorem sem_e_com_soma :
    4 * exemplo 1000000 = 192000 ∧
    (pagamentos exemplo 0 [1000000, 1000000, 1000000, 1000000]).sum = 268000 := by
  native_decide

/-- A progressividade é pelo quinhão de cada herdeiro (CF art. 155, § 1º, VI): uma herança de
R$ 4 milhões paga R$ 268 mil com um herdeiro e R$ 192 mil com quatro. -/
theorem quinhao : exemplo 4000000 = 268000 ∧ 4 * exemplo 1000000 = 192000 := by native_decide

/-- Faixa por faixa não tem degrau: R$ 1 a mais de herança nunca custa mais de R$ 0,08. -/
theorem sem_degrau : ∀ b ∈ [100000, 500000, 2000000],
    exemplo (b + 1) - exemplo b ≤ 8/100 := by native_decide

/-- São Paulo (Lei 10.705/2000, art. 16, no texto consolidado da Alesp em 15/12/2026): 4% sobre
tudo, sem faixas. -/
def itcmdSP (b : Rat) : Rat := 4/100 * b

/-- A de SP cabe no teto de 8%, mas não muda com o tamanho do quinhão: um ou quatro herdeiros
pagam o mesmo. -/
theorem sp_nao_progressivo (b : Rat) (n : Nat) (hn : 0 < n) : n * itcmdSP (b / n) = itcmdSP b := by
  simp only [itcmdSP]
  have : (n : Rat) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
  grind

/-- Qual estado cobra (LC 227, arts. 158 e 159): imóvel, o estado onde ele está; bem móvel, o do
domicílio de quem morreu ou de quem doa (com exceções para quem mora fora). -/
inductive Bem | imovel (uf : String) | movel

def quemCobra (domicilio : String) : Bem → String
  | .imovel uf => uf
  | .movel => domicilio

theorem acoes_vao_para_o_domicilio : quemCobra "SP" .movel = "SP" ∧
    quemCobra "SP" (.imovel "MG") = "MG" := by decide

/-! ## IPVA -/

inductive Veiculo | caminhao | onibus | moto | caminhoneteSimples | maquina | outro
  deriving DecidableEq

/-- São Paulo, Lei 13.296/2008, art. 9º: 1,5% caminhão; 2% ônibus, moto, caminhonete cabine
simples e máquinas; 4% o resto, 1% se for de locadora (§ 1º). -/
def aliquotaSP (locadora : Bool) : Veiculo → Rat
  | .caminhao => 15/1000
  | .onibus | .moto | .caminhoneteSimples | .maquina => 2/100
  | .outro => if locadora then 1/100 else 4/100

/-- CF art. 155, § 6º, III, e (EC 137/2025): carro de passeio, caminhonete e misto com 20 anos ou
mais não pagam. Só a regra da Constituição: as isenções da lei de SP (como a moto de pessoa física
até 180 cc, desde 2026, Lei 18.386/2025) estão em `Estados/SP.lean`, `SP.ipva2026`. -/
def ipvaSP (locadora : Bool) (v : Veiculo) (idade valor : Rat) : Rat :=
  if idade ≥ 20 ∧ (v = .outro ∨ v = .caminhoneteSimples) then 0 else aliquotaSP locadora v * valor

/-- O mesmo carro de R$ 100 mil paga R$ 4 mil para uma pessoa e R$ 1 mil para uma locadora. -/
theorem locadora_paga_um_quarto :
    ipvaSP false .outro 3 100000 = 4000 ∧ ipvaSP true .outro 3 100000 = 1000 := by native_decide

/-- O degrau dos 20 anos: um carro de R$ 20 mil paga R$ 800 com 19 anos e nada com 20. -/
theorem degrau_vinte_anos :
    ipvaSP false .outro 19 20000 = 800 ∧ ipvaSP false .outro 20 20000 = 0 := by native_decide

/-- Repartição (CF art. 158, III): metade do IPVA fica com a cidade onde o carro é licenciado. -/
def cotaCidadeIpva (arrecadado : Rat) : Rat := arrecadado / 2

end Patrimonio
