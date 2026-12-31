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

/-- "após decorrido 1 (um) ano de sua publicação oficial": a LC 95/1998, art. 8º, § 1º, conta o
prazo com o dia da publicação e o último dia, e a lei vale no dia seguinte. Publicada em 29/12, o
ano termina em 28/12 do ano seguinte e a lei vale em 29/12. (Uma lei de 29/2 cai num dia que não
existe no ano seguinte; na comparação com `ateh`, ele fica entre 28/2 e 1º/3, então vale em 1º/3.) -/
def umAnoApos (d : Data) : Data := ⟨d.ano + 1, d.mes, d.dia⟩

/-- A Lei 15.616/2026 saiu em 29/12/2026 e diz que vale um ano depois: 29/12/2027. -/
theorem lei15616 : umAnoApos ⟨2026, 12, 29⟩ = ⟨2027, 12, 29⟩ := by decide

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
