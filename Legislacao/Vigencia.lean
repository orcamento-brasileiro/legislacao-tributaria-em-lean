/-!
# Quando uma regra começa a valer

As leis dizem a data de início de cada parte com frases como "a partir do primeiro dia do quarto
mês subsequente ao de sua publicação". Aqui essas frases viram conta: basta saber o dia em que a lei
saiu no Diário Oficial.

O robô dos projetos de lei (`propostas/`) usa isto: quando um projeto vira lei, ele só preenche a
data de publicação, e as datas de início saem destas funções.
-/

namespace Vigencia

structure Data where
  ano : Nat
  mes : Nat
  dia : Nat
  deriving DecidableEq, Repr

/-- `a` vem antes de `b`, ou é o mesmo dia. -/
def ateh (a b : Data) : Bool :=
  decide (a.ano < b.ano ∨ (a.ano = b.ano ∧ (a.mes < b.mes ∨ (a.mes = b.mes ∧ a.dia ≤ b.dia))))

/-- O primeiro dia do `n`-ésimo mês depois do mês da data. -/
def primeiroDiaDoMesApos (n : Nat) (d : Data) : Data :=
  let m := d.mes - 1 + n
  ⟨d.ano + m / 12, m % 12 + 1, 1⟩

/-- "a partir do primeiro dia do quarto mês subsequente ao de sua publicação": a regra dos 90 dias
dos tributos (Constituição, art. 150, III, c, e art. 195, § 6º), escrita como as leis escrevem. -/
def quartoMesApos : Data → Data := primeiroDiaDoMesApos 4

/-- A LC 239/2026 saiu em 24/11/2026; a parte de PIS e Cofins vale de 1º/3/2027 (art. 15, I). -/
theorem lc239 : quartoMesApos ⟨2026, 11, 24⟩ = ⟨2027, 3, 1⟩ := by decide

/-- Publicada em dezembro, vale em abril do ano seguinte: a conta vira o ano. -/
theorem vira_o_ano : quartoMesApos ⟨2026, 12, 31⟩ = ⟨2027, 4, 1⟩ := by decide

/-- O início fica sempre depois da publicação. -/
theorem depois_da_publicacao (d : Data) (h : 1 ≤ d.mes ∧ d.mes ≤ 12) :
    ateh d (quartoMesApos d) = true := by
  unfold ateh quartoMesApos primeiroDiaDoMesApos
  simp only [decide_eq_true_eq]
  omega

/-! ## "Após decorrido 1 (um) ano de sua publicação oficial"

Três textos dizem como contar:

- **a lei diz** (Lei 810/1949, arts. 1º e 3º): o ano vai "do dia do início ao dia e mês
  correspondentes do ano seguinte"; se esse dia não existe, o prazo acaba "no primeiro dia
  subsequente";
- **a lei diz** (LC 95/1998, art. 8º, § 1º): entram na conta o dia da publicação e o último dia do
  prazo, e a lei vale "no dia subseqüente à sua consumação integral";
- **o tribunal diz** (STJ, Enunciado Administrativo 1): o Código de Processo Civil, publicado em
  17/3/2015 com quase a mesma frase (art. 1.045), vale desde 18/3/2016.

**Nossa leitura** (não é fato): no caso do STJ, o ano acabou em 17/3/2016 e o código valeu no dia
seguinte; a mesma conta serve para toda lei que usa essa frase, com a regra da Lei 810 para 29/2. -/

/-- O ano tem 29 de fevereiro: de 4 em 4 anos, menos os que terminam em 00, a não ser de 400 em
400. -/
def bissexto (ano : Nat) : Bool :=
  decide (ano % 4 = 0 ∧ (ano % 100 ≠ 0 ∨ ano % 400 = 0))

/-- Quantos dias tem o mês. -/
def diasNoMes (ano mes : Nat) : Nat :=
  if mes = 2 then (if bissexto ano then 29 else 28)
  else if mes = 4 ∨ mes = 6 ∨ mes = 9 ∨ mes = 11 then 30
  else 31

/-- A data existe no calendário. -/
def existe (d : Data) : Bool :=
  decide (1 ≤ d.mes ∧ d.mes ≤ 12 ∧ 1 ≤ d.dia ∧ d.dia ≤ diasNoMes d.ano d.mes)

/-- O dia seguinte, com a virada de mês e de ano. -/
def diaSeguinte (d : Data) : Data :=
  if d.dia < diasNoMes d.ano d.mes then ⟨d.ano, d.mes, d.dia + 1⟩
  else if d.mes < 12 then ⟨d.ano, d.mes + 1, 1⟩
  else ⟨d.ano + 1, 1, 1⟩

/-- O último dia do prazo de um ano (Lei 810/1949): o mesmo dia e mês do ano seguinte. Só 29/2 não
existe no ano seguinte; aí o prazo acaba em 1º/3 (art. 3º). -/
def fimDoPrazoDeUmAno (d : Data) : Data :=
  if d.mes = 2 ∧ d.dia = 29 then ⟨d.ano + 1, 3, 1⟩ else ⟨d.ano + 1, d.mes, d.dia⟩

/-- "após decorrido 1 (um) ano de sua publicação oficial": o dia seguinte ao fim do prazo. -/
def umAnoApos (d : Data) : Data := diaSeguinte (fimDoPrazoDeUmAno d)

/-- **O caso que o STJ decidiu:** o Código de Processo Civil saiu em 17/3/2015 e vale desde
18/3/2016. -/
theorem cpc2015 : umAnoApos ⟨2015, 3, 17⟩ = ⟨2016, 3, 18⟩ := by decide

/-- A Lei 15.616/2026 saiu em 29/12/2026. Pela mesma conta, vale em 30/12/2027. -/
theorem lei15616 : umAnoApos ⟨2026, 12, 29⟩ = ⟨2027, 12, 30⟩ := by decide

/-- Publicada no último dia do mês, vale no dia 1º do mês seguinte; em 31/12, a conta vira mais um
ano. -/
theorem umAnoApos_vira_mes_e_ano :
    umAnoApos ⟨2026, 4, 30⟩ = ⟨2027, 5, 1⟩ ∧ umAnoApos ⟨2026, 1, 31⟩ = ⟨2027, 2, 1⟩ ∧
      umAnoApos ⟨2026, 12, 31⟩ = ⟨2028, 1, 1⟩ := by decide

/-- **Fevereiro:** publicada em 28/2/2026, vale em 1º/3/2027; em 28/2/2027, vale em 29/2/2028, que é
ano bissexto; em 29/2/2028, o prazo acaba em 1º/3/2029 e a lei vale em 2/3/2029. -/
theorem umAnoApos_fevereiro :
    umAnoApos ⟨2026, 2, 28⟩ = ⟨2027, 3, 1⟩ ∧ umAnoApos ⟨2027, 2, 28⟩ = ⟨2028, 2, 29⟩ ∧
      umAnoApos ⟨2028, 2, 29⟩ = ⟨2029, 3, 2⟩ := by decide

/-- O início é sempre um dia que existe no calendário. -/
theorem umAnoApos_existe (d : Data) (h : existe d = true) : existe (umAnoApos d) = true := by
  simp only [existe, umAnoApos, diaSeguinte, fimDoPrazoDeUmAno, diasNoMes, bissexto,
    decide_eq_true_eq] at *
  grind

/-- **O ano passa inteiro:** a lei nunca vale no mesmo dia e mês do ano seguinte, só depois. -/
theorem umAnoApos_depois_do_ano (d : Data) :
    ateh (umAnoApos d) ⟨d.ano + 1, d.mes, d.dia⟩ = false := by
  simp only [ateh, umAnoApos, diaSeguinte, fimDoPrazoDeUmAno, diasNoMes, bissexto]
  grind

/-! ## Regra velha e regra nova

Quando uma lei muda outra, as duas regras continuam valendo, cada uma no seu tempo: a velha até a
lei nova começar, a nova dali em diante. Um projeto de lei ainda não tem data (`none`), então nele
vale a regra velha. Quando o projeto vira lei, o robô preenche a data e a regra nova passa a valer
desse dia em diante, sem apagar a velha (que ainda serve para as contas de antes). -/

/-- No dia `d`, vale `nova` se a lei nova já começou (`inicio`), e `antiga` se não. -/
def desde {α : Type} (inicio : Option Data) (d : Data) (nova antiga : α) : α :=
  match inicio with
  | none => antiga
  | some i => if ateh i d then nova else antiga

/-- Enquanto a lei nova não sai, vale a regra velha. -/
theorem desde_sem_data {α : Type} (d : Data) (nova antiga : α) : desde none d nova antiga = antiga :=
  rfl

/-- Do dia de início em diante, vale a regra nova. -/
theorem desde_depois {α : Type} (i d : Data) (nova antiga : α) (h : ateh i d = true) :
    desde (some i) d nova antiga = nova := by
  simp [desde, h]

/-- Antes do dia de início, vale a regra velha. -/
theorem desde_antes {α : Type} (i d : Data) (nova antiga : α) (h : ateh i d = false) :
    desde (some i) d nova antiga = antiga := by
  simp [desde, h]

/-- O dia `d` vem antes do início da lei nova (ou a lei nova ainda não tem data). -/
def antesDe (inicio : Option Data) (d : Data) : Bool :=
  match inicio with
  | none => true
  | some i => !(ateh i d)

/-- Antes do início da lei nova, vale a regra anterior. Vale antes e depois de a lei sair: é o que
garante que a mudança não mexe nas contas dos dias de antes. -/
theorem desde_antesDe {α : Type} (inicio : Option Data) (d : Data) (nova antiga : α)
    (h : antesDe inicio d = true) : desde inicio d nova antiga = antiga := by
  cases inicio with
  | none => rfl
  | some i => simp_all [antesDe, desde]

end Vigencia
