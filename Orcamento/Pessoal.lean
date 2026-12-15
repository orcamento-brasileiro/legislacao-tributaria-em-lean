/-!
# Limite de pessoal das prefeituras: a conta declarada e as leituras da lei

Textos lidos no Planalto em 15/12/2026: LRF (LC 101/2000), arts. 18 a 23, e LC 178/2021, arts. 15
e 16. Decisões citadas: STF, ADC 69 (as despesas com inativos, pensionistas e o IR retido na fonte
entram na conta) e ADI 2238 (derrubou a redução de salário do art. 23, §§ 1º e 2º).

O relatório de gestão fiscal (RGF, Anexo 1) traz a conta em peças: a despesa bruta, as despesas
"não computadas" do art. 19, § 1º, linha a linha, e os restos a pagar. Cada leitura é uma escolha
de quais peças podem sair.
-/

namespace Pessoal

/-- As peças do RGF Anexo 1, em reais de 12 meses. -/
structure Rgf where
  bruta : Rat               -- despesa bruta com pessoal (I)
  indenizacoes : Rat        -- art. 19, § 1º, I e II
  judicialAnterior : Rat    -- art. 19, § 1º, IV: decisão judicial de período anterior
  deaAnterior : Rat         -- art. 19, § 1º, IV: despesas de exercícios anteriores
  inativosVinculados : Rat  -- art. 19, § 1º, VI
  agentesSaude : Rat        -- CF, art. 198, § 11
  pisoEnfermagem : Rat      -- piso da enfermagem pago com dinheiro da União
  outras : Rat              -- qualquer outra dedução que a prefeitura lançou
  restosAPagar : Rat        -- (IIIb) despesa inscrita em restos a pagar não processados
  rcl : Rat                 -- receita corrente líquida ajustada

/-- Deduções que a lei e o manual do Tesouro listam. -/
def listadas (r : Rgf) : Rat :=
  r.indenizacoes + r.judicialAnterior + r.deaAnterior + r.inativosVinculados + r.agentesSaude
    + r.pisoEnfermagem

/-- Leitura 0: a conta como a prefeitura lançou. -/
def declarada (r : Rgf) : Rat := r.bruta - (listadas r + r.outras) + r.restosAPagar

/-- Leitura 1, a da lei depois da LC 178: só saem as deduções listadas. O art. 18, § 3º manda
usar "a remuneração bruta do servidor, sem qualquer dedução ou retenção". -/
def daLei (r : Rgf) : Rat := r.bruta - listadas r + r.restosAPagar

/-- Leitura 2, a do "e": o art. 19, § 1º, IV diz "decorrentes de decisão judicial e da
competência de período anterior". Lido como uma condição só (as duas coisas juntas), despesa de
exercício anterior que não veio de decisão judicial não pode sair. -/
def doE (r : Rgf) : Rat := daLei r + r.deaAnterior

/-- Quanto mais estrita a leitura, maior a conta: nenhuma leitura estrita tira prefeitura de
cima do limite. -/
theorem leituras_em_ordem (r : Rgf) (h1 : 0 ≤ r.outras) (h2 : 0 ≤ r.deaAnterior) :
    declarada r ≤ daLei r ∧ daLei r ≤ doE r := by
  simp only [declarada, daLei, doE]; grind

def acima (dtp rcl : Rat) : Prop := dtp > 54 / 100 * rcl

theorem acima_continua (r : Rgf) (h1 : 0 ≤ r.outras) (h2 : 0 ≤ r.deaAnterior)
    (h : acima (declarada r) r.rcl) : acima (daLei r) r.rcl ∧ acima (doE r) r.rcl := by
  have := leituras_em_ordem r h1 h2
  simp only [acima] at *; grind

/-! ## A transição da LC 178, art. 15

Quem estava acima do limite no fim de 2021 "deverá eliminar o excesso à razão de, pelo menos,
10% a cada exercício a partir de 2023 … de forma a se enquadrar no respectivo limite até o término
do exercício de 2032". O excesso é medido em pontos percentuais da receita acima dos 54%. -/

/-- Leitura linear: 10% do excesso de 2021 a cada ano. Teto do excesso no fim do ano `a`. -/
def tetoLinear (e2021 : Rat) (a : Nat) : Rat :=
  if a ≤ 2022 then e2021 else if a ≥ 2032 then 0 else e2021 * (1 - (a - 2022 : Nat) / 10)

/-- Leitura geométrica: 10% do excesso que sobrou, a cada ano. -/
def tetoGeometrico (e2021 : Rat) : Nat → Rat
  | 0 => e2021
  | n + 1 => 9 / 10 * tetoGeometrico e2021 n

/-- Na leitura linear, os dez anos de 2023 a 2032 zeram o excesso, como a lei promete. -/
theorem linear_fecha (e : Rat) : tetoLinear e 2032 = 0 := by simp [tetoLinear]

/-- Na leitura geométrica, depois dos mesmos dez cortes sobra mais de um terço do excesso:
ela não cumpre o "até 2032". Só a leitura linear é coerente com o próprio artigo. -/
theorem geometrico_nao_fecha (e : Rat) (h : 0 < e) : tetoGeometrico e 10 > e / 3 := by
  simp only [tetoGeometrico]; grind

/-- Em 2025, depois de três cortes (2023, 2024 e 2025), o excesso pode ser no máximo 70% do de
2021. -/
theorem teto_2025 (e : Rat) : tetoLinear e 2025 = 7 / 10 * e := by
  simp [tetoLinear]; grind

/-- A situação de uma prefeitura acima do limite no fim de 2025. -/
inductive Prazo where
  | semExcesso         -- dentro do limite
  | dentroDaTransicao  -- acima, mas com excesso de 2021 e dentro do corte de 10% ao ano
  | foraDaTransicao    -- acima, com excesso de 2021, mas cortou menos que o exigido
  | excessoNovo        -- acima, sem estar acima em 2021: vale o prazo do art. 23
  deriving DecidableEq, Repr

/-- Excessos em pontos percentuais da receita (já a partir dos 54%). -/
def prazo2025 (excesso2021 excesso2025 : Rat) : Prazo :=
  if excesso2025 ≤ 0 then .semExcesso
  else if excesso2021 ≤ 0 then .excessoNovo
  else if excesso2025 ≤ tetoLinear excesso2021 2025 then .dentroDaTransicao
  else .foraDaTransicao

end Pessoal
