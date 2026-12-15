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

end Vigencia
