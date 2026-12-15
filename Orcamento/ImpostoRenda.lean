/-!
# Imposto de renda das pessoas em 2026

Textos lidos no Planalto em 15/12/2026:

- Lei 11.482/2007, art. 1º, XII, na redação da Lei 15.191/2025: a tabela progressiva mensal a
  partir de maio de 2025 (isento até R$ 2.428,80; 7,5%, 15%, 22,5% e 27,5%, com parcela a deduzir).
- Lei 9.250/1995, art. 3º-A, incluído pela Lei 15.270/2025: a redução mensal a partir de jan/2026.
  Até R$ 5.000 de rendimentos, até R$ 312,89 "de modo que o imposto devido seja zero"; de
  R$ 5.000,01 a R$ 7.350, R$ 978,62 − 0,133145 × rendimentos. A redução não passa do imposto (§ 1º).
- Lei 9.250/1995, art. 16-A, incluído pela Lei 15.270/2025: a tributação mínima de quem tem mais
  de R$ 600 mil de rendimentos no ano. Alíquota % = REND/60.000 − 10, até 10% em R$ 1,2 milhão.

Atenção a uma diferença: a tabela incide sobre a base (rendimento menos deduções, como INSS e
dependentes, ou o desconto simplificado mensal de R$ 607,20), mas a redução é calculada sobre o
rendimento bruto. O modelo guarda as duas coisas.
-/

namespace ImpostoRenda

/-- Tabela progressiva mensal (Lei 11.482, art. 1º, XII), sobre a base de cálculo. -/
def tabela (b : Rat) : Rat :=
  if b ≤ 242880 / 100 then 0
  else if b ≤ 282665 / 100 then 75 / 1000 * b - 18216 / 100
  else if b ≤ 375105 / 100 then 15 / 100 * b - 39416 / 100
  else if b ≤ 466468 / 100 then 225 / 1000 * b - 67549 / 100
  else 275 / 1000 * b - 90873 / 100

/-- A redução de 2026 (art. 3º-A), antes do limite do § 1º. -/
def reducaoBruta (r : Rat) : Rat :=
  if r ≤ 5000 then 31289 / 100
  else if r ≤ 7350 then 97862 / 100 - 133145 / 1000000 * r
  else 0

/-- O imposto do mês: a tabela sobre a base `r - d`, menos a redução, que não passa do imposto. -/
def devido (r d : Rat) : Rat :=
  let imp := tabela (r - d)
  imp - min imp (max 0 (reducaoBruta r))

/-- O desconto simplificado mensal (25% da faixa isenta): a dedução nunca é menor que ele. -/
def simplificado : Rat := 60720 / 100

/-! ## A promessa: quem ganha até R$ 5 mil não paga -/

/-- Com qualquer dedução de pelo menos R$ 607,20 (o desconto simplificado sempre pode ser usado),
quem ganha até R$ 5.000 paga zero. A conta fecha porque a tabela sobre R$ 4.392,80
(R$ 5.000 − R$ 607,20) dá exatamente R$ 312,89. -/
theorem isento_ate_cinco_mil (r d : Rat) (hr : r ≤ 5000) (hd : simplificado ≤ d) :
    devido r d = 0 := by
  simp only [devido, tabela, reducaoBruta, simplificado] at *
  repeat' split
  all_goals grind

/-- Sem o desconto simplificado, a promessa não vale: R$ 5.000 com dedução zero paga R$ 153,38. -/
theorem sem_desconto_paga : devido 5000 0 = 15338 / 100 := by
  native_decide

/-! ## Quanto de cada R$ 100 a mais vai para o imposto -/

/-- Entre R$ 5.000 e R$ 7.350, para quem já está na faixa de 27,5%, cada real a mais paga
27,5% da tabela e mais 13,3145% porque a redução vai sumindo: 40,8145%. -/
theorem marginal_entre_cinco_e_sete (r h d : Rat) (h0 : 0 ≤ h) (h1 : 5000 < r)
    (h2 : r + h ≤ 7350) (hb : 466468 / 100 < r - d) :
    devido (r + h) d - devido r d = 408145 / 1000000 * h := by
  simp only [devido, tabela, reducaoBruta] at *
  repeat' split
  all_goals grind

/-- Acima de R$ 7.350 não há mais redução: cada real a mais paga 27,5%. -/
theorem marginal_acima_de_sete (r h d : Rat) (h0 : 0 ≤ h) (h1 : 7350 < r)
    (hb : 466468 / 100 < r - d) :
    devido (r + h) d - devido r d = 275 / 1000 * h := by
  simp only [devido, tabela, reducaoBruta] at *
  repeat' split
  all_goals grind

/-- Exemplo com o desconto simplificado: de R$ 6.000 para R$ 6.100, R$ 40,81 dos R$ 100 a mais
vão para o imposto; de R$ 8.000 para R$ 8.100, R$ 27,50. -/
theorem exemplos_marginais :
    devido 6100 simplificado - devido 6000 simplificado = 408145 / 10000 ∧
      devido 8100 simplificado - devido 8000 simplificado = 2750 / 100 := by
  native_decide

/-- Sem degrau: de real em real, de R$ 0 a R$ 10.000, com o desconto simplificado, o imposto
nunca sobe mais do que o aumento. Ganhar mais nunca deixa menos no bolso. (Conferido nos
10.001 valores; o teorema geral fica para depois.) -/
theorem sem_degrau_ate_dez_mil :
    (List.range 10000).all (fun n =>
      let r : Rat := n
      devido (r + 1) simplificado - devido r simplificado ≤ 1) = true := by
  native_decide

/-! ## A tributação mínima de quem ganha mais de R$ 600 mil por ano -/

/-- Art. 16-A, § 2º: a alíquota mínima, em fração (10% = 1/10). -/
def aliquotaMinima (rend : Rat) : Rat :=
  if rend ≤ 600000 then 0
  else if rend < 1200000 then (rend / 60000 - 10) / 100
  else 1 / 10

/-- O mínimo antes de descontar o imposto já pago (§ 3º). -/
def minimoBruto (rend : Rat) : Rat := aliquotaMinima rend * rend

/-- A alíquota sobe sem degrau: em R$ 600 mil vale 0 dos dois lados, em R$ 1,2 milhão vale 10%
dos dois lados. -/
theorem aliquota_continua :
    aliquotaMinima 600000 = 0 ∧ (600000 / 60000 - 10 : Rat) = 0 ∧
      aliquotaMinima 1200000 = 1 / 10 ∧ ((1200000 / 60000 - 10) / 100 : Rat) = 1 / 10 := by
  native_decide

/-- Entre R$ 600 mil e R$ 1,2 milhão o mínimo é uma parábola: rend²/6.000.000 − rend/10. -/
theorem minimo_parabola (rend : Rat) (h1 : 600000 < rend) (h2 : rend < 1200000) :
    minimoBruto rend = rend * rend / 6000000 - rend / 10 := by
  simp only [minimoBruto, aliquotaMinima]
  rw [if_neg (by grind), if_pos h2]
  grind

/-- Por isso, perto de R$ 1,2 milhão, cada R$ 100 a mais aumenta o mínimo em quase R$ 30, e logo
acima de R$ 1,2 milhão, em R$ 10. Quem está logo abaixo do teto paga mais sobre o real a mais do
que quem está muito acima. -/
theorem marginal_do_minimo :
    minimoBruto 1200000 - minimoBruto 1190000 = 8950 / 3 ∧
      minimoBruto 1210000 - minimoBruto 1200000 = 1000 := by
  native_decide

/-! ## A fórmula não zera onde o texto diz

O art. 3º-A diz que a redução cai "linearmente até zerar para rendimentos a partir de R$ 7.350,00",
mas R$ 978,62 − 0,133145 × 7.350 dá R$ 0,00425, e não zero: a fórmula só zera em R$ 7.350,03.
Na emenda das faixas em R$ 5.000 a fórmula dá R$ 312,895, meio centavo acima dos R$ 312,89.
O mesmo vale para a tabela anual (art. 11-A): em R$ 88.200 sobra R$ 0,015, e logo acima de
R$ 60.000 a fórmula dá R$ 2.695,23, R$ 1,08 a mais do que os R$ 2.694,15 de quem ganha menos.
São frações de centavo (e um real por ano), sem efeito prático; é arredondamento das constantes. -/

theorem mensal_nao_zera_em_7350 : reducaoBruta 7350 = 17 / 4000 := by native_decide

theorem mensal_emenda_em_5000 : (97862 / 100 - 133145 / 1000000 * 5000 : Rat) - 31289 / 100 = 1 / 200 := by
  native_decide

/-- A redução anual (art. 11-A), antes do limite do § 1º. -/
def reducaoAnualBruta (r : Rat) : Rat :=
  if r ≤ 60000 then 269415 / 100
  else if r ≤ 88200 then 842973 / 100 - 95575 / 1000000 * r
  else 0

theorem anual_nao_zera_em_88200 : reducaoAnualBruta 88200 = 3 / 200 := by native_decide

theorem anual_salta_em_60000 :
    (842973 / 100 - 95575 / 1000000 * 60000 : Rat) - reducaoAnualBruta 60000 = 108 / 100 := by
  native_decide

end ImpostoRenda
