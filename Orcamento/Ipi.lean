/-!
# IPI: o imposto sobre produtos industrializados

Textos lidos no Planalto em 15/12/2026:

- **Constituição, art. 153, § 3º:** o IPI "será seletivo, em função da essencialidade do produto"
  (I); "será não-cumulativo, compensando-se o que for devido em cada operação com o montante
  cobrado nas anteriores" (II); "não incidirá sobre produtos industrializados destinados ao
  exterior" (III); terá menos peso na compra de máquinas (IV).
- **ADCT, art. 126, III:** a partir de 2027 o IPI "terá suas alíquotas reduzidas a zero, exceto em
  relação aos produtos que tenham industrialização incentivada na Zona Franca de Manaus, conforme
  critérios estabelecidos em lei complementar" (a), e "não incidirá de forma cumulativa" com o
  Imposto Seletivo (b).
- **Lei 4.502/1964:** art. 13 (alíquota da tabela sobre o valor tributável); art. 14, II e § 1º
  (o valor é o da operação: preço, frete e despesas cobradas do comprador); art. 25 (recolhe-se o
  imposto das saídas do mês "diminuído do montante do impôsto relativo aos produtos nêle
  entrados").
- **RIPI, Decreto 7.212/2010:** art. 2º, parágrafo único (produto com "NT" na TIPI está fora do
  imposto; com alíquota zero, está dentro); art. 18, II (exportação imune); art. 24 (quem paga:
  importador, industrial e equiparado); art. 81, II (isenção dos produtos da Zona Franca com
  projeto aprovado, menos armas, fumo, bebida alcoólica, carro de passeio e perfumes); art. 95, III
  e art. 237 (insumo regional da Amazônia Ocidental: isento, e quem compra credita "como se devido
  fosse"); arts. 225 e 226 (o crédito é o imposto das compras de matéria-prima, produto
  intermediário e embalagem); art. 227 (compra de atacadista não contribuinte: crédito da alíquota
  sobre metade do valor); art. 228 (compra do Simples não dá crédito); art. 238 (crédito mantido
  na exportação); art. 256 (o saldo credor passa ao mês seguinte; o que vem de insumo de produto
  isento, de alíquota zero ou exportado pode ser usado em outros tributos ou devolvido, Lei 9.779,
  art. 11).
- **LC 214/2025, art. 454:** em 2027 o IPI vai a zero também para os produtos feitos na Zona
  Franca em 2024 (ou com projeto aprovado de 2022 até a lei) que tinham alíquota abaixo de 6,5% na
  TIPI de 31/12/2023; menos os bens de informática (§ 2º).
-/

namespace Ipi

/-! ## A TIPI: uma alíquota para cada produto

A TIPI é a tabela que dá a alíquota de cada produto pelo código dele. Há duas formas de não pagar
que parecem iguais e não são: "NT" quer dizer que o produto está fora do IPI; "0%" quer dizer que
está dentro, só que com alíquota zero (RIPI, art. 2º, parágrafo único). -/

inductive Aliquota where
  /-- "NT": não tributado, fora do campo do imposto. -/
  | nt
  /-- Uma alíquota, que pode ser zero. -/
  | pct (r : Rat)
  deriving Repr

/-- A TIPI: a cada código de produto, uma alíquota. -/
abbrev Tipi (Codigo : Type) := Codigo → Aliquota

def taxa : Aliquota → Rat
  | .nt => 0
  | .pct r => r

def dentroDoCampo : Aliquota → Bool
  | .nt => false
  | .pct _ => true

/-- O imposto de uma saída: a alíquota da TIPI vezes o valor da operação. -/
def imposto (a : Aliquota) (valor : Rat) : Rat := taxa a * valor

/-- "NT" e "0%" dão o mesmo imposto, zero, mas só o "0%" está dentro do IPI. -/
theorem nt_e_zero (v : Rat) :
    imposto .nt v = imposto (.pct 0) v ∧ dentroDoCampo .nt = false ∧
      dentroDoCampo (.pct 0) = true := by
  simp [imposto, taxa, dentroDoCampo]

/-- O IPI é "por fora": o comprador paga o valor da operação mais o imposto. Com 10% sobre
R$ 1.000 (frete incluído), a nota fecha em R$ 1.100. -/
def totalDaNota (a : Aliquota) (valor : Rat) : Rat := valor + imposto a valor

theorem por_fora (r v : Rat) : totalDaNota (.pct r) v = v * (1 + r) := by
  simp [totalDaNota, imposto, taxa]; grind

theorem exemplo_nota : totalDaNota (.pct (10/100)) 1000 = 1100 := by native_decide

/-- **Seletivo pela essencialidade** (CF art. 153, § 3º, I): a regra pede que um produto mais
essencial nunca tenha alíquota maior que um menos essencial. A Constituição não diz como medir a
essencialidade; aqui ela é um número dado de fora. -/
def seletiva {C : Type} (essencial : C → Nat) (t : Tipi C) : Prop :=
  ∀ a b, essencial a > essencial b → taxa (t a) ≤ taxa (t b)

/-! ## A cadeia: crédito do imposto das compras

Cada saída da cadeia tem um "quem" (como o vendedor paga) e o valor da operação. -/

inductive Quem where
  /-- Indústria (ou importador, ou equiparado) que paga a alíquota `t` do produto e credita o IPI
  das compras (Lei 4.502, art. 25). -/
  | industria (t : Rat)
  /-- Indústria cuja saída é isenta ou tem alíquota zero. Mantém o crédito das compras (RIPI,
  art. 256, § 2º). -/
  | isenta
  /-- Exportação: imune (CF art. 153, § 3º, III), com o crédito das compras mantido (RIPI,
  art. 238). -/
  | exporta
  /-- Indústria no Simples: paga uma fração `s` do valor dentro da guia do Simples, não credita e
  quem compra dela não credita (RIPI, art. 228). -/
  | simples (s : Rat)
  /-- Indústria da Zona Franca com projeto aprovado: isenta (RIPI, art. 81, II). Quem compra não
  tem IPI cobrado para creditar. -/
  | zfm
  /-- Insumo regional da Amazônia Ocidental (RIPI, art. 95, III): isento, mas quem compra credita
  a alíquota `t` "como se devido fosse" (art. 237). -/
  | zfmComCredito (t : Rat)
  /-- Atacadista que não é contribuinte: não paga, mas a indústria que compra dele credita a
  alíquota `t` do produto sobre metade do valor (RIPI, art. 227). -/
  | atacadista (t : Rat)
  /-- Comércio varejista: não é contribuinte, não paga nem credita. -/
  | varejo
  deriving Repr

structure Saida where
  quem : Quem
  valor : Rat

/-- O IPI devido na saída, antes do crédito. -/
def cobrado (s : Saida) : Rat :=
  match s.quem with
  | .industria t => t * s.valor
  | .simples f => f * s.valor
  | _ => 0

/-- Quanto quem compra pode creditar por essa compra. -/
def creditavel (s : Saida) : Rat :=
  match s.quem with
  | .industria t => t * s.valor
  | .zfmComCredito t => t * s.valor
  | .atacadista t => t * (s.valor / 2)
  | _ => 0

/-- Quem toma crédito das compras. -/
def credita : Quem → Bool
  | .industria _ => true
  | .isenta => true
  | .exporta => true
  | _ => false

def credito (anterior : Option Saida) (s : Saida) : Rat :=
  match anterior with
  | none => 0
  | some a => if credita s.quem then creditavel a else 0

/-- Com `ressarce`, o saldo credor volta (abate outros tributos ou vem em dinheiro, Lei 9.779,
art. 11); sem ele, fica parado e a empresa paga zero. -/
def pago (ressarce : Bool) (anterior : Option Saida) (s : Saida) : Rat :=
  if ressarce then cobrado s - credito anterior s else max 0 (cobrado s - credito anterior s)

def arrecadado (ressarce : Bool) : Option Saida → List Saida → Rat
  | _, [] => 0
  | a, s :: ss => pago ressarce a s + arrecadado ressarce (some s) ss

/-- Uma cadeia só de indústrias, cada uma com a alíquota do seu produto. -/
def industrias (xs : List (Rat × Rat)) : List Saida := xs.map fun (t, v) => ⟨.industria t, v⟩

/-- **Sem cascata.** Numa cadeia só de indústrias, de qualquer tamanho, mesmo com alíquotas
diferentes em cada etapa (o pneu numa alíquota, o carro em outra), o governo arrecada a alíquota
do **último** produto sobre o valor da **última** saída industrial, menos o crédito da primeira
compra. As alíquotas do meio não pesam no total. -/
theorem sem_cascata_geral (a : Saida) (t v : Rat) (xs : List (Rat × Rat)) :
    arrecadado true (some a) (industrias (xs ++ [(t, v)])) = t * v - creditavel a := by
  induction xs generalizing a with
  | nil => simp [industrias, arrecadado, pago, cobrado, credito, credita]; grind
  | cons x xs ih =>
    simp only [industrias, List.cons_append, List.map_cons] at *
    simp only [arrecadado]
    rw [ih]
    simp [pago, cobrado, credito, credita, creditavel]
    grind

theorem sem_cascata (t v : Rat) (xs : List (Rat × Rat)) :
    arrecadado true none (industrias (xs ++ [(t, v)])) = t * v := by
  cases xs with
  | nil => simp [industrias, arrecadado, pago, cobrado, credito]; grind
  | cons x xs =>
    simp only [industrias, List.cons_append, List.map_cons, arrecadado]
    have h := sem_cascata_geral ⟨.industria x.1, x.2⟩ t v xs
    simp only [industrias] at h
    rw [h]
    simp [pago, cobrado, credito, creditavel]
    grind

/-- **O varejo não muda nada.** A loja não paga nem credita IPI: o imposto para na última
indústria. O que a loja acrescenta no preço não paga IPI. -/
theorem varejo_nao_paga (t1 v1 t2 v2 v3 : Rat) :
    arrecadado true none [⟨.industria t1, v1⟩, ⟨.industria t2, v2⟩, ⟨.varejo, v3⟩] = t2 * v2 := by
  simp [arrecadado, pago, cobrado, credito, credita, creditavel]; grind

/-- **Crédito acumulado.** Um insumo com alíquota alta e um produto com alíquota baixa: o crédito
passa do débito. Com insumo de R$ 100 a 15% (R$ 15 de crédito) e produto de R$ 200 a 5% (R$ 10 de
débito), sobram R$ 5. Se o saldo volta, a cadeia arrecada R$ 10 (5% do produto final). Se fica
parado, arrecada R$ 15. -/
theorem credito_acumulado :
    pago true (some ⟨.industria (15/100), 100⟩) ⟨.industria (5/100), 200⟩ = -5 ∧
      arrecadado true none [⟨.industria (15/100), 100⟩, ⟨.industria (5/100), 200⟩] = 10 ∧
      arrecadado false none [⟨.industria (15/100), 100⟩, ⟨.industria (5/100), 200⟩] = 15 := by
  native_decide

/-! ### Isenção, exportação e Simples -/

/-- **Isenção no meio da cadeia não cria cascata** (desde que a indústria isenta use o crédito): a
seguinte não tem o que creditar e paga a alíquota cheia. -/
theorem isenta_no_meio (t1 v1 v2 t3 v3 : Rat) :
    arrecadado true none [⟨.industria t1, v1⟩, ⟨.isenta, v2⟩, ⟨.industria t3, v3⟩] = t3 * v3 := by
  simp [arrecadado, pago, cobrado, credito, credita, creditavel]; grind

/-- **Exportação e isenção no fim.** O produto sai sem IPI nenhum se o crédito volta. Se não
volta, fica o IPI do insumo. -/
theorem exporta_sem_ipi (t1 v1 v2 : Rat) (h : 0 ≤ t1 * v1) :
    arrecadado true none [⟨.industria t1, v1⟩, ⟨.exporta, v2⟩] = 0 ∧
      arrecadado true none [⟨.industria t1, v1⟩, ⟨.isenta, v2⟩] = 0 ∧
      arrecadado false none [⟨.industria t1, v1⟩, ⟨.exporta, v2⟩] = t1 * v1 := by
  simp [arrecadado, pago, cobrado, credito, credita, creditavel]
  grind

/-- **Simples no meio: cascata.** A indústria do Simples paga a parte dela na guia, não credita, e
quem compra dela também não credita. Tudo se soma. -/
theorem simples_no_meio (t1 v1 s v2 t3 v3 : Rat) :
    arrecadado true none [⟨.industria t1, v1⟩, ⟨.simples s, v2⟩, ⟨.industria t3, v3⟩] =
      t1 * v1 + s * v2 + t3 * v3 := by
  simp [arrecadado, pago, cobrado, credito, credita, creditavel]; grind

/-- **Compra de atacadista não contribuinte.** O atacadista não paga, e a indústria que compra
dele credita a alíquota sobre metade do valor. Com 10% de alíquota: a indústria de cima vende por
R$ 100 (R$ 10), o atacadista revende por R$ 160 e a indústria de baixo vende por R$ 400 (R$ 40 de
débito, R$ 8 de crédito). O governo fica com R$ 42, não com os R$ 40 de uma cadeia sem o
atacadista. -/
theorem atacadista_exemplo :
    arrecadado true none [⟨.industria (10/100), 100⟩, ⟨.atacadista (10/100), 160⟩,
      ⟨.industria (10/100), 400⟩] = 42 := by
  native_decide

/-! ## Zona Franca de Manaus -/

/-- **A vantagem da Zona Franca, com o mesmo produto.** Um produto feito em São Paulo, com
alíquota `t`, paga `t` sobre o valor. O mesmo produto feito na Zona Franca com projeto aprovado
sai sem IPI. -/
theorem vantagem_zfm (t v : Rat) :
    arrecadado true none [⟨.industria t, v⟩, ⟨.varejo, v⟩] = t * v ∧
      arrecadado true none [⟨.zfm, v⟩, ⟨.varejo, v⟩] = 0 := by
  simp [arrecadado, pago, cobrado, credito, credita]; grind

/-- **Insumo regional da Amazônia Ocidental: crédito sem imposto pago.** Quem compra credita
`t1` sobre o valor do insumo, que não pagou nada. A cadeia arrecada a alíquota final **menos**
esse crédito: menos do que se o insumo fosse de qualquer outro lugar. -/
theorem credito_como_se_devido (t1 v1 t2 v2 : Rat) :
    arrecadado true none [⟨.zfmComCredito t1, v1⟩, ⟨.industria t2, v2⟩] = t2 * v2 - t1 * v1 ∧
      arrecadado true none [⟨.industria t1, v1⟩, ⟨.industria t2, v2⟩] = t2 * v2 := by
  simp [arrecadado, pago, cobrado, credito, credita, creditavel]; grind

/-! ## 2027: o IPI quase acaba

Pelo ADCT art. 126, III, "a", a partir de 2027 o IPI vai a zero, menos nos produtos "que tenham
industrialização incentivada na Zona Franca de Manaus". A LC 214, art. 454, leva a zero também os
produtos feitos na Zona Franca com alíquota abaixo de 6,5% na TIPI de 31/12/2023, menos os de
informática (§ 2º). -/

structure Produto where
  /-- Alíquota do produto na TIPI de 31/12/2023. -/
  tipi2023 : Rat
  /-- Feito na Zona Franca em 2024, ou com projeto aprovado entre 1º/1/2022 e a data da LC 214
  (art. 454, I e II). -/
  daZfm : Bool
  /-- Bem de tecnologia da informação e comunicação (art. 454, § 2º). -/
  informatica : Bool
  /-- Paga Imposto Seletivo. -/
  temSeletivo : Bool

/-- **Nossa leitura** (não é fato) da regra de 2027, juntando o ADCT e a LC 214:
- um produto que não é feito na Zona Franca vai a zero (ADCT);
- um produto feito na Zona Franca com alíquota abaixo de 6,5% vai a zero, salvo informática
  (art. 454);
- o IPI não se soma ao Imposto Seletivo (ADCT, art. 126, III, "b"); aqui, quem paga IS não paga
  IPI. A LC pode ter resolvido isso de outro jeito; não conferimos.

O que sobra é a alíquota de 2023 para quem fabrica **fora** da Zona Franca. Quem fabrica dentro
continua isento (RIPI, art. 81, II). -/
def aliquota2027 (p : Produto) : Rat :=
  if p.temSeletivo then 0
  else if p.daZfm && (decide (p.tipi2023 ≥ 65/1000) || p.informatica) then p.tipi2023
  else 0

/-- Em 2027, só paga IPI quem fabrica fora da Zona Franca um produto que a Zona Franca também faz.
O IPI vira uma cerca que protege a Zona Franca: se o produto não é feito lá, ninguém paga. -/
theorem so_sobra_o_da_zfm (p : Produto) (h : aliquota2027 p ≠ 0) : p.daZfm = true := by
  unfold aliquota2027 at h
  cases hz : p.daZfm <;> simp_all

/-- Alíquota abaixo de 6,5% e fora da informática: vai a zero mesmo sendo da Zona Franca. -/
theorem abaixo_de_6_5 (p : Produto) (h1 : p.tipi2023 < 65/1000) (h2 : p.informatica = false) :
    aliquota2027 p = 0 := by
  unfold aliquota2027
  have : ¬ (p.tipi2023 ≥ 65/1000) := by grind
  simp [h2, this]

/-- Exemplos com alíquotas inventadas: um produto da Zona Franca a 20% continua a 20%; o mesmo a
5% vai a zero; a 5%, mas de informática, continua a 5%; um produto que a Zona Franca não faz vai a
zero, qualquer que fosse a alíquota. -/
theorem exemplos_2027 :
    aliquota2027 ⟨20/100, true, false, false⟩ = 20/100 ∧
      aliquota2027 ⟨5/100, true, false, false⟩ = 0 ∧
      aliquota2027 ⟨5/100, true, true, false⟩ = 5/100 ∧
      aliquota2027 ⟨30/100, false, false, false⟩ = 0 := by
  native_decide

end Ipi
