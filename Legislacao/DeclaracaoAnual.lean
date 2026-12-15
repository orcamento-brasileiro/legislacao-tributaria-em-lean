import Legislacao.ImpostoRenda

/-!
# A declaração anual do imposto de renda (ano-calendário 2026, entregue em 2027)

Textos lidos no Planalto em 15/12/2026:

- Lei 11.482/2007, art. 1º, parágrafo único: a tabela anual é "a soma das tabelas progressivas
  mensais vigentes nos meses de cada ano-calendário". Em 2026 a tabela mensal é a mesma o ano
  todo (Lei 15.191/2025), então a anual é 12 vezes a mensal.
- Lei 9.250/1995, art. 8º (base anual: rendimentos tributáveis menos saúde sem limite, educação
  até R$ 3.561,50 por pessoa, R$ 2.275,08 por dependente, INSS, previdência privada e pensão
  alimentícia judicial), art. 10 (desconto simplificado de 20%, limitado a R$ 17.640 a partir de
  2026, redação da Lei 15.270/2025), art. 11-A (a redução anual de 2026, também da Lei 15.270) e
  art. 12, V (o imposto retido no ano é descontado).
- Lei 9.532/1997, art. 11: previdência privada (PGBL) até 12% dos rendimentos tributáveis.

O 13º salário e as aplicações são tributados à parte e não entram aqui.
-/

namespace DeclaracaoAnual

open ImpostoRenda

/-- Tabela anual = 12 × a mensal (a soma das doze tabelas iguais). -/
def tabelaAnual (b : Rat) : Rat := 12 * tabela (b / 12)

/-- Em números: isento até R$ 29.145,60 e 27,5% acima de R$ 55.976,16, com R$ 10.904,76 a deduzir. -/
theorem tabela_anual_em_numeros :
    tabelaAnual 29145.60 = 0 ∧ tabelaAnual 100000 = 27.5 / 100 * 100000 - 10904.76 := by
  native_decide

/-- A tabela quase nunca cai quando a base sobe: no máximo R$ 0,072. As constantes da tabela
mensal são arredondadas, e nas emendas das faixas (R$ 2.826,65, R$ 3.751,05 e R$ 4.664,68 por
mês) a faixa de cima começa uma fração de centavo abaixo de onde a de baixo terminou. -/
theorem tabela_quase_monotona (a b : Rat) (h : a ≤ b) : tabelaAnual a ≤ tabelaAnual b + 72 / 1000 := by
  simp only [tabelaAnual, tabela]
  repeat' split
  all_goals grind

/-- O caso maior: R$ 1 centavo a mais de base em R$ 55.976,16 baixa o imposto do ano em R$ 0,07. -/
theorem um_centavo_a_mais_paga_menos : tabelaAnual 55976.16 - tabelaAnual 55976.17 = 277 / 4000 := by
  native_decide

/-- Até R$ 48 mil de base, a tabela anual dá no máximo R$ 2.694,12. -/
theorem ate_48_mil (b : Rat) (h : b ≤ 48000) : tabelaAnual b ≤ 269412 / 100 := by
  simp only [tabelaAnual, tabela]
  repeat' split
  all_goals grind

/-- O imposto do ano: a tabela sobre a base, menos a redução de 2026 calculada sobre os
rendimentos (art. 11-A), que não passa do imposto da tabela (§ 1º). -/
def devidoAnual (rend base : Rat) : Rat :=
  let imp := tabelaAnual base
  imp - min imp (max 0 (reducaoAnualBruta rend))

/-- Art. 10: 20% dos rendimentos, até R$ 17.640. -/
def descontoSimplificado (rend : Rat) : Rat := min (rend / 5) 17640

/-- As deduções da declaração completa (art. 8º, II; Lei 9.532, art. 11). -/
structure Despesas where
  inss : Rat
  saude : Rat
  educacao : List Rat   -- o que se pagou de escola para cada pessoa
  dependentes : Nat
  pgbl : Rat
  pensao : Rat

def deducoes (rend : Rat) (d : Despesas) : Rat :=
  d.inss + d.saude + (d.educacao.map (fun e => min e 3561.50)).sum +
  d.dependentes * 2275.08 + min d.pgbl (12 / 100 * rend) + d.pensao

def completa (rend : Rat) (d : Despesas) : Rat := devidoAnual rend (rend - deducoes rend d)
def simplificada (rend : Rat) : Rat := devidoAnual rend (rend - descontoSimplificado rend)

/-- O programa da Receita mostra as duas; fica a menor. -/
def melhor (rend : Rat) (d : Despesas) : Rat := min (completa rend d) (simplificada rend)

/-! ## O simplificado -/

/-- O teto de R$ 17.640 é exatamente 20% de R$ 88.200, o mesmo ponto em que a redução de 2026
acaba: até ali, o desconto é sempre 20%. -/
theorem teto_em_88200 : descontoSimplificado 88200 = 88200 / 5 ∧ (88200 / 5 : Rat) = 17640 := by
  native_decide

/-- **Até R$ 60 mil por ano, ninguém paga**, desde que escolha o simplificado: a base fica em até
R$ 48 mil, a tabela dá no máximo R$ 2.694,12, e a redução é de R$ 2.694,15. -/
theorem ninguem_paga_ate_60_mil (rend : Rat) (h0 : 0 ≤ rend) (h : rend ≤ 60000) :
    simplificada rend = 0 := by
  have hb : rend - descontoSimplificado rend ≤ 48000 := by
    simp only [descontoSimplificado]; grind
  have hm := ate_48_mil _ hb
  have hr : reducaoAnualBruta rend = 269415 / 100 := by
    simp only [reducaoAnualBruta]; simp [h]
  simp only [simplificada, devidoAnual, hr]
  have : tabelaAnual (rend - descontoSimplificado rend) ≤ 269415 / 100 := by grind
  grind

/-- Na completa não há essa garantia: R$ 60 mil com só R$ 6 mil de INSS a deduzir pagam
R$ 1.349,97. Quem tem poucas despesas deve ficar no simplificado. -/
theorem completa_pode_pagar :
    completa 60000 ⟨6000, 0, [], 0, 0, 0⟩ = 1349.97 ∧ melhor 60000 ⟨6000, 0, [], 0, 0, 0⟩ = 0 := by
  native_decide

/-! ## A completa -/

/-- Mais despesa dedutível nunca aumenta o imposto da completa (fora a fração de centavo das
emendas). -/
theorem deduzir_nunca_piora (rend : Rat) (d1 d2 : Rat) (h : d1 ≤ d2) :
    devidoAnual rend (rend - d2) ≤ devidoAnual rend (rend - d1) + 72 / 1000 := by
  have := tabela_quase_monotona (rend - d2) (rend - d1) (by grind)
  simp only [devidoAnual]
  grind

/-- Saúde não tem limite; escola tem. Quem ganha R$ 200 mil e paga R$ 30 mil de escola de um
filho deduz R$ 3.561,50 dela; se forem R$ 30 mil de hospital, deduz tudo. -/
theorem saude_sem_limite_escola_com_limite :
    deducoes 200000 ⟨0, 0, [30000], 0, 0, 0⟩ = 3561.50 ∧
    deducoes 200000 ⟨0, 30000, [], 0, 0, 0⟩ = 30000 := by
  native_decide

/-- O mesmo gasto vale mais para quem ganha mais: R$ 10 mil de despesa médica reduzem o imposto
em R$ 2.750 para quem está na faixa de 27,5% e em nada para quem ganha R$ 30 mil, que já não
pagava. -/
theorem deducao_vale_mais_no_topo :
    completa 200000 ⟨0, 0, [], 0, 0, 0⟩ - completa 200000 ⟨0, 10000, [], 0, 0, 0⟩ = 2750 ∧
    completa 30000 ⟨0, 0, [], 0, 0, 0⟩ - completa 30000 ⟨0, 10000, [], 0, 0, 0⟩ = 0 := by
  native_decide

/-- PGBL: só conta até 12% dos rendimentos. Em R$ 200 mil, depositar R$ 50 mil deduz R$ 24 mil. -/
theorem pgbl_ate_12 : deducoes 200000 ⟨0, 0, [], 0, 50000, 0⟩ = 24000 := by native_decide

/-! ## O ajuste: restituição ou imposto a pagar -/

/-- Saldo do ano (art. 12, V): positivo = pagar, negativo = restituir. -/
def saldo (devido retido : Rat) : Rat := devido - retido

/-- Renda irregular: quem ganha R$ 10 mil por mês durante seis meses e nada nos outros seis tem
imposto descontado todo mês (R$ 1.674,29 × 6, pela tabela mensal com o desconto simplificado), mas
no ano ganhou R$ 60 mil e não deve nada: recebe tudo de volta. -/
theorem renda_irregular :
    devido 10000 simplificado = 167429 / 100 ∧
    simplificada 60000 = 0 ∧
    saldo (simplificada 60000) (6 * devido 10000 simplificado) = -(6 * (167429 / 100)) := by
  native_decide

end DeclaracaoAnual
