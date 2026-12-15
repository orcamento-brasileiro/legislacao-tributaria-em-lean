/-!
# As Câmaras de Vereadores: quantos, quanto ganham e quanto gastam

Constituição, lida em 15/12/2026 (texto compilado do Planalto):

- art. 29, IV (EC 58/2009): o número máximo de vereadores, em 24 faixas de população;
- art. 29, VI (EC 25/2000): o salário máximo do vereador, de 20% a 75% do salário do deputado
  estadual, em 6 faixas;
- art. 29, VII (EC 1/1992): todos os vereadores juntos, no máximo 5% da receita do município;
- art. 29-A (EC 58/2009 e EC 109/2021): o gasto da Câmara, de 7% a 3,5% da receita tributária e
  das transferências, em 6 faixas;
- art. 29-A, § 1º (EC 25/2000): a folha da Câmara, no máximo 70% do que ela recebe.

Primeiro o texto ao pé da letra, faixa por faixa, para ver se as faixas se encaixam. Depois a
leitura usada na conferência.
-/

namespace Camara

/-- Uma faixa do texto: a condição sobre a população, como está escrita, e o valor. -/
structure Faixa where
  nome : String
  cabe : Nat → Bool
  valor : Rat

/-- Quais faixas do texto valem para uma população. -/
def quais (fs : List Faixa) (p : Nat) : List String :=
  (fs.filter fun f => f.cabe p).map (·.nome)

/-! ## Ao pé da letra -/

/-- Art. 29-A, I a VI, palavra por palavra. -/
def texto29A : List Faixa :=
  [ ⟨"I (até 100.000)", fun p => p ≤ 100000, 7⟩,
    ⟨"II (entre 100.000 e 300.000)", fun p => 100000 ≤ p && p ≤ 300000, 6⟩,
    ⟨"III (entre 300.001 e 500.000)", fun p => 300001 ≤ p && p ≤ 500000, 5⟩,
    ⟨"IV (entre 500.001 e 3.000.000)", fun p => 500001 ≤ p && p ≤ 3000000, 9/2⟩,
    ⟨"V (entre 3.000.001 e 8.000.000)", fun p => 3000001 ≤ p && p ≤ 8000000, 4⟩,
    ⟨"VI (acima de 8.000.001)", fun p => 8000001 < p, 7/2⟩ ]

/-- Art. 29, VI, "a" a "f": o salário máximo do vereador em % do deputado estadual. "De 10.001"
é o mesmo que "mais de 10.000" para população, que é número inteiro. -/
def texto29VI : List Faixa :=
  [ ⟨"a (até 10.000)", fun p => p ≤ 10000, 20⟩,
    ⟨"b (10.001 a 50.000)", fun p => 10000 < p && p ≤ 50000, 30⟩,
    ⟨"c (50.001 a 100.000)", fun p => 50000 < p && p ≤ 100000, 40⟩,
    ⟨"d (100.001 a 300.000)", fun p => 100000 < p && p ≤ 300000, 50⟩,
    ⟨"e (300.001 a 500.000)", fun p => 300000 < p && p ≤ 500000, 60⟩,
    ⟨"f (mais de 500.000)", fun p => 500000 < p, 75⟩ ]

/-- Art. 29, IV: os limites (de população) de cada alínea, "mais de" `de` e "até" `ate`.
A alínea "o" diz "de 1.350.000 e de até 1.500.000", sem o "mais de" das outras. -/
def texto29IV : List Faixa :=
  let f (nome : String) (de ate : Nat) (n : Nat) (inclusivo := false) : Faixa :=
    ⟨nome, fun p => (if inclusivo then de ≤ p else de < p) && p ≤ ate, n⟩
  [ ⟨"a (até 15.000)", fun p => p ≤ 15000, 9⟩,
    f "b" 15000 30000 11, f "c" 30000 50000 13, f "d" 50000 80000 15,
    f "e" 80000 120000 17, f "f" 120000 160000 19, f "g" 160000 300000 21,
    f "h" 300000 450000 23, f "i" 450000 600000 25, f "j" 600000 750000 27,
    f "k" 750000 900000 29, f "l" 900000 1050000 31, f "m" 1050000 1200000 33,
    f "n" 1200000 1350000 35, f "o (de 1.350.000)" 1350000 1500000 37 (inclusivo := true),
    f "p" 1500000 1800000 39, f "q" 1800000 2400000 41, f "r" 2400000 3000000 43,
    f "s" 3000000 4000000 45, f "t" 4000000 5000000 47, f "u" 5000000 6000000 49,
    f "v" 6000000 7000000 51, f "w" 7000000 8000000 53, ⟨"x (mais de 8.000.000)", fun p => 8000000 < p, 55⟩ ]

/-! ## O que o texto ao pé da letra mostra -/

/-- Art. 29-A: a cidade de exatamente 100.000 habitantes cabe em dois incisos (7% e 6%). -/
theorem cem_mil_em_dois : quais texto29A 100000 = ["I (até 100.000)", "II (entre 100.000 e 300.000)"] := by
  decide

/-- Art. 29-A: a cidade de exatamente 8.000.001 habitantes não cabe em nenhum inciso. -/
theorem oito_milhoes_e_um_em_nenhum : quais texto29A 8000001 = [] := by
  decide

/-- Art. 29, IV: a cidade de exatamente 1.350.000 habitantes cabe em duas alíneas (35 e 37). -/
theorem um_milhao_350_em_duas : quais texto29IV 1350000 = ["n", "o (de 1.350.000)"] := by
  decide

/-- Art. 29, VI não tem furo nem sobreposição: perto de cada fronteira, cada população cabe em
exatamente uma alínea. (Conferido nas fronteiras e um acima e um abaixo de cada.) -/
theorem vi_sem_furo :
    [0, 1, 9999, 10000, 10001, 50000, 50001, 100000, 100001, 300000, 300001, 500000, 500001,
      8000000].all (fun p => (quais texto29VI p).length == 1) = true := by
  decide

/-- Fora das três populações exatas acima, as fronteiras do art. 29-A também se encaixam. -/
theorem fronteiras_29A :
    [0, 99999, 100001, 299999, 300000, 300001, 500000, 500001, 3000000, 3000001, 8000000,
      8000002].all (fun p => (quais texto29A p).length == 1) = true := by
  decide

/-! ## A leitura usada na conferência

Onde o texto sobrepõe, vale a primeira faixa (100.000 fica com 7%; 1.350.000 com 35 vereadores);
onde ele tem furo, vale a faixa seguinte (8.000.001 fica com 3,5%). Nenhuma cidade tem hoje essas
populações exatas; a escolha não muda a conferência. -/

def limiteCamara (p : Nat) : Rat :=
  if p ≤ 100000 then 7 else if p ≤ 300000 then 6 else if p ≤ 500000 then 5
  else if p ≤ 3000000 then 9/2 else if p ≤ 8000000 then 4 else 7/2

def tetoVereadorPct (p : Nat) : Rat :=
  if p ≤ 10000 then 20 else if p ≤ 50000 then 30 else if p ≤ 100000 then 40
  else if p ≤ 300000 then 50 else if p ≤ 500000 then 60 else 75

def maxVereadores (p : Nat) : Nat :=
  let cortes := [15000, 30000, 50000, 80000, 120000, 160000, 300000, 450000, 600000, 750000,
    900000, 1050000, 1200000, 1350000, 1500000, 1800000, 2400000, 3000000, 4000000, 5000000,
    6000000, 7000000, 8000000]
  9 + 2 * (cortes.filter (· < p)).length

/-- Para qualquer população, o art. 29, VI ao pé da letra dá uma faixa só, e é a da leitura. -/
theorem vi_uma_faixa (p : Nat) :
    (texto29VI.filter (fun f => f.cabe p)).map (·.valor) = [tetoVereadorPct p] := by
  simp only [texto29VI, tetoVereadorPct]
  by_cases h1 : p ≤ 10000 <;> by_cases h2 : p ≤ 50000 <;> by_cases h3 : p ≤ 100000 <;>
    by_cases h4 : p ≤ 300000 <;> by_cases h5 : p ≤ 500000 <;>
    simp [List.filter, ← Nat.not_le, h1, h2, h3, h4, h5] <;> omega

/-- Quanto maior a cidade, maior (ou igual) o salário máximo do vereador. -/
theorem teto_cresce (p q : Nat) (h : p ≤ q) : tetoVereadorPct p ≤ tetoVereadorPct q := by
  unfold tetoVereadorPct
  repeat' split
  all_goals first | (exfalso; omega) | native_decide

/-- Quanto maior a cidade, menor (ou igual) a parte da receita que a Câmara pode gastar. -/
theorem limite_cai (p q : Nat) (h : p ≤ q) : limiteCamara q ≤ limiteCamara p := by
  unfold limiteCamara
  repeat' split
  all_goals first | (exfalso; omega) | native_decide

/-- Em reais: o salário máximo do vereador para um salário de deputado estadual. -/
def tetoVereador (p : Nat) (deputado : Rat) : Rat := tetoVereadorPct p / 100 * deputado

/-! ## Os dois limites dos salários são independentes

O limite de cada vereador (art. 29, VI) e o do total (art. 29, VII, 5% da receita) não se
deduzem um do outro: há cidades onde cada um pode ser o único a apertar. -/

/-- Uma cidade pequena e pobre: 9 vereadores no teto passam de 5% da receita. -/
theorem total_aperta_sozinho :
    let p := 5000; let dep : Rat := 34774.64; let receita : Rat := 2000000
    9 * 13 * tetoVereador p dep > 5 / 100 * receita := by
  native_decide

/-- Uma cidade rica: os vereadores podem estar acima do teto e longe dos 5%. -/
theorem individual_aperta_sozinho :
    let p := 5000; let dep : Rat := 34774.64; let receita : Rat := 100000000
    let salario : Rat := 10000
    salario > tetoVereador p dep ∧ 9 * 13 * salario < 5 / 100 * receita := by
  native_decide

end Camara
