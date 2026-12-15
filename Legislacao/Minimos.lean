import Legislacao.Reparticao
/-!
# Camada 5: o que cada prefeitura é obrigada a gastar e o máximo que pode gastar com pessoal

- Saúde: LC 141/2012, art. 7º — 15% dos impostos do art. 156, dos recursos do art. 158, da
  alínea "b" do inciso I e do § 3º do art. 159.
- Educação: Constituição, art. 212 — 25% da "receita resultante de impostos, compreendida a
  proveniente de transferências".
- Pessoal: LRF (LC 101/2000), arts. 19, 20, 22, 23 e 59. Prefeitura: 54% da receita corrente
  líquida para o Executivo, 6% para a Câmara; alerta a 90% e "prudencial" a 95% do limite.

Texto lido no Planalto em 15/12/2026 (LC 141 e LC 101) e na Constituição compilada.
-/

namespace Minimos

/-- O que entra na conta de uma prefeitura, em reais de um ano. -/
structure Receita where
  proprios : Rat        -- art. 156: IPTU, ISS, ITBI (com dívida ativa, multa e juros: LC 141, art. 10)
  irServidores : Rat    -- art. 158, I
  itr : Rat             -- art. 158, II
  cotaIpva : Rat        -- art. 158, III
  cotaIcms : Rat        -- art. 158, IV
  fpmRegular : Rat      -- art. 159, I, b
  fpmExtras : Rat       -- art. 159, I, d, e, f
  ipiExportacao : Rat   -- art. 159, § 3º

/-- Base da saúde, ao pé da letra da LC 141, art. 7º: cita a alínea "b" do art. 159, I, e não
cita as alíneas "d", "e" e "f". -/
def baseSaude (r : Receita) : Rat :=
  r.proprios + r.irServidores + r.itr + r.cotaIpva + r.cotaIcms + r.fpmRegular + r.ipiExportacao

/-- Base da educação: todo imposto e toda transferência que vem de imposto. -/
def baseEducacao (r : Receita) : Rat := baseSaude r + r.fpmExtras

def minimoSaude (r : Receita) : Rat := 15 / 100 * baseSaude r
def minimoEducacao (r : Receita) : Rat := 25 / 100 * baseEducacao r

/-- A base da educação é maior que a da saúde exatamente pelas parcelas extras do FPM. -/
theorem bases_diferem (r : Receita) : baseEducacao r - baseSaude r = r.fpmExtras := by
  simp only [baseEducacao]; grind

/-- As parcelas extras são 3 de 25,5 partes do FPM (art. 159, I). Numa cidade que vive de FPM, a
base da saúde ao pé da letra fica 11,8% menor que a da educação. -/
theorem extras_do_fpm (u : Reparticao.Uniao) :
    Reparticao.fpmExtras u = 2 / 17 * Reparticao.fpm u := by
  simp only [Reparticao.fpm, Reparticao.fpmExtras, Reparticao.fpmRegular]; grind

/-- Se a prefeitura usar na saúde a base com o FPM inteiro (como na educação), o mínimo que ela
calcula sobe 15% das parcelas extras. Ou seja, contar as extras só pode deixar a regra mais
exigente; não serve para fugir dela. -/
theorem base_maior_exige_mais (r : Receita) (h : 0 ≤ r.fpmExtras) :
    minimoSaude r ≤ 15 / 100 * baseEducacao r := by
  simp only [minimoSaude, baseEducacao]; grind

/-! ## Impacto de contar as parcelas extras na saúde

`g` é o que a prefeitura gastou em saúde com recursos próprios. O que falta para o mínimo é
`max 0 (mínimo − g)`. -/

def falta (minimo g : Rat) : Rat := max 0 (minimo - g)

/-- Contar as parcelas extras nunca diminui o que falta, e aumenta no máximo 15% das extras.
Quem já gasta 15% da base maior não muda nada. -/
theorem impacto_limitado (r : Receita) (g : Rat) (h : 0 ≤ r.fpmExtras) :
    0 ≤ falta (15 / 100 * baseEducacao r) g - falta (minimoSaude r) g ∧
    falta (15 / 100 * baseEducacao r) g - falta (minimoSaude r) g ≤ 15 / 100 * r.fpmExtras := by
  simp only [falta, minimoSaude, baseEducacao]
  constructor <;> grind

/-- Quem gasta pelo menos 15% da base com as extras não é afetado. -/
theorem quem_gasta_mais_nao_muda (r : Receita) (g : Rat) (h0 : 0 ≤ r.fpmExtras)
    (h : 15 / 100 * baseEducacao r ≤ g) :
    falta (15 / 100 * baseEducacao r) g = 0 ∧ falta (minimoSaude r) g = 0 := by
  simp only [falta, minimoSaude, baseEducacao] at *
  constructor <;> grind

/-! ## Pessoal (LRF) -/

/-- Art. 19 e 20: os pedaços somam o limite global de cada esfera. -/
theorem partilha_municipio : (6 : Rat) + 54 = 60 := by grind
theorem partilha_estado : (3 : Rat) + 6 + 49 + 2 = 60 := by grind
theorem partilha_uniao : (25 / 10 : Rat) + 6 + 409 / 10 + 6 / 10 = 50 := by grind

inductive Situacao where
  | dentro | alerta | prudencial | acima
  deriving DecidableEq, Repr

/-- Situação do Executivo da prefeitura, com a despesa total com pessoal `d` e a receita corrente
líquida `rcl`. Limite 54% (art. 20, III, b); prudencial a 95% dele (art. 22); alerta a 90%
(art. 59, § 1º, II). -/
def situacao (d rcl : Rat) : Situacao :=
  if d > 54 / 100 * rcl then .acima
  else if d > 95 / 100 * (54 / 100 * rcl) then .prudencial
  else if d > 90 / 100 * (54 / 100 * rcl) then .alerta
  else .dentro

/-- Os degraus em % da receita: alerta acima de 48,6%, prudencial acima de 51,3%. -/
theorem degraus_em_percentual : 90 / 100 * (54 / 100 : Rat) = 486 / 1000 ∧
    95 / 100 * (54 / 100 : Rat) = 513 / 1000 := by grind

/-- Art. 23: o excesso `e` (em pontos da receita) tem de sumir em dois quadrimestres, um terço
pelo menos no primeiro. `p1` e `p2` são o que se cortou em cada um. -/
def cumpre23 (e p1 p2 : Rat) : Prop := e / 3 ≤ p1 ∧ e ≤ p1 + p2

/-- Quem corta tudo no primeiro quadrimestre cumpre; quem corta só no segundo, não. -/
theorem corte_cedo_cumpre (e : Rat) (h : 0 ≤ e) : cumpre23 e e 0 := by
  simp only [cumpre23]; grind
theorem corte_tarde_falha (e : Rat) (h : 0 < e) : ¬ cumpre23 e 0 e := by
  simp only [cumpre23]; grind

end Minimos
