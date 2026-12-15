/-!
# Loterias: para onde vai cada real apostado (Lei 13.756/2018, arts. 15 a 20)

Em 2025 a União registrou R$ 3,1 bi de "contribuição sobre as loterias" (a parte da seguridade
social) e R$ 4,8 bi de "parte da União nas loterias" (os outros fundos). Texto lido no Planalto em
15/12/2026, com a **MP 1.407, de 10/12/2026**, que mudou a divisão da Mega-Sena e das outras
loterias de números (art. 16) e vale desde a publicação.

As bets (apostas de quota fixa) estão fora: a MP 1.394/2026 as proibiu.
-/

namespace Loterias

/-- Cada linha: quem recebe e quanto de cada R$ 100 apostados. -/
abbrev Divisao := List (String × Rat)

def soma (d : Divisao) : Rat := (d.map Prod.snd).foldl (· + ·) 0
def parte (d : Divisao) (quem : String) : Rat :=
  ((d.filter (·.1 == quem)).map Prod.snd).foldl (· + ·) 0

/-- Mega-Sena, Quina, Lotofácil (art. 16, II), até 9/12/2026. -/
def numerosAte2026 : Divisao :=
  [("seguridade", 1732/100), ("cultura", 291/100), ("presidios", 3), ("seguranca", 68/10),
   ("esporte", 436/100), ("COB", 173/100), ("CPB", 96/100), ("Caixa", 1913/100),
   ("premios", 4379/100)]

/-- A mesma, desde a MP 1.407 (10/12/2026): mais esporte, Embratur nova, menos prêmio. -/
def numerosMp1407 : Divisao :=
  [("seguridade", 1732/100), ("cultura", 291/100), ("presidios", 3), ("seguranca", 68/10),
   ("esporte", 483/100), ("COB", 224/100), ("CPB", 126/100), ("Caixa", 1913/100),
   ("premios", 4168/100), ("Embratur", 83/100)]

/-- Loteria Federal (art. 15, II). -/
def federal : Divisao :=
  [("seguridade", 1704/100), ("cultura", 5/10), ("presidios", 5/10), ("seguranca", 222/100),
   ("COB", 148/100), ("CPB", 87/100), ("Caixa", 1739/100), ("premios", 60)]

/-- Loteca (prognósticos esportivos, art. 18, II). -/
def loteca : Divisao :=
  [("seguridade", 761/100), ("cultura", 1), ("seguranca", 2), ("esporte", 31/10),
   ("COB", 163/100), ("CPB", 96/100), ("clubes", 957/100), ("Caixa", 1913/100),
   ("premios", 55)]

/-- Raspadinha (Lotex, art. 20). -/
def lotex : Divisao :=
  [("seguridade", 4/10), ("seguranca", 13), ("esporte", 9/10), ("cultura", 9/10),
   ("clubes", 15/10), ("operador", 183/10), ("premios", 65)]

/-- Todas fecham R$ 100. -/
theorem todas_fecham :
    soma numerosAte2026 = 100 ∧ soma numerosMp1407 = 100 ∧ soma federal = 100 ∧
    soma loteca = 100 ∧ soma lotex = 100 := by native_decide

/-- **A MP 1.407 tira R$ 2,11 dos prêmios de cada R$ 100 apostados na Mega-Sena** e dá ao esporte
(R$ 1,28 a mais, somando COB e CPB) e à Embratur (R$ 0,83). Seguridade, segurança, cultura,
presídios e a Caixa não mudam. -/
theorem mp_1407_tira_dos_premios :
    parte numerosAte2026 "premios" - parte numerosMp1407 "premios" = 211/100 ∧
    (parte numerosMp1407 "esporte" + parte numerosMp1407 "COB" + parte numerosMp1407 "CPB") -
      (parte numerosAte2026 "esporte" + parte numerosAte2026 "COB" +
        parte numerosAte2026 "CPB") = 128/100 ∧
    parte numerosMp1407 "Embratur" = 83/100 ∧
    parte numerosMp1407 "seguridade" = parte numerosAte2026 "seguridade" ∧
    parte numerosMp1407 "Caixa" = parte numerosAte2026 "Caixa" := by native_decide

/-- Na Mega-Sena, volta em prêmio menos da metade (R$ 41,68 de R$ 100, e o imposto de renda sai
daí); a Caixa fica com R$ 19,13 para custeio. Na raspadinha volta R$ 65; na Loteria Federal, R$ 60. -/
theorem quanto_volta :
    parte numerosMp1407 "premios" = 4168/100 ∧ parte lotex "premios" = 65 ∧
    parte federal "premios" = 60 ∧ parte numerosMp1407 "Caixa" = 1913/100 := by native_decide

/-- O que vai para o governo e para entidades públicas e do esporte, fora prêmios e custeio. -/
def publico (d : Divisao) : Rat :=
  soma d - parte d "premios" - parte d "Caixa" - parte d "operador"

/-- Na Mega-Sena, R$ 39,19 de cada R$ 100 vão para fundos públicos e esporte; na raspadinha,
R$ 16,70. -/
theorem parte_publica : publico numerosMp1407 = 3919/100 ∧ publico lotex = 167/10 := by
  native_decide

end Loterias
