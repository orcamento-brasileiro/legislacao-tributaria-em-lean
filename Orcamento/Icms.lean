/-!
# ICMS: venda entre estados, DIFAL, guerra fiscal e substituição tributária

Textos lidos em 15/12/2026:

- Resolução do Senado 22/1989 (publicação original, Câmara dos Deputados): alíquota interestadual
  de 12%; 7% das regiões Sul e Sudeste para Norte, Nordeste, Centro-Oeste e Espírito Santo;
- LC 87/1996 (Lei Kandir), art. 13, § 1º, I: "integra a base de cálculo do imposto ... o montante
  do próprio imposto" (cobrança "por dentro");
- LC 87, art. 13, IX e §§ 3º e 6º (redação da LC 190/2022): na compra de outro estado para uso,
  consumo ou ativo de quem é contribuinte, a base do destino é calculada com a alíquota interna do
  destino, e "o imposto a pagar ao Estado de destino será o valor correspondente à diferença entre
  a alíquota interna do Estado de destino e a interestadual";
- LC 87, art. 8º, II: a base da substituição tributária é o preço do substituto mais frete e a
  "margem de valor agregado"; art. 10: restituição quando o "fato gerador presumido ... não se
  realizar".

Valores: `p` é o valor da operação já com o ICMS dentro, como na nota.
-/

namespace Icms

def interestadualGeral : Rat := 12/100
def interestadualSulSudesteParaNNECO : Rat := 7/100

/-! ## Venda entre estados: quem fica com o quê -/

/-- Fábrica no estado A vende ao lojista do estado B por `p1` com a alíquota interestadual `i`; o
lojista vende ao consumidor por `p2` com a alíquota interna `d` de B e credita o que veio na nota. -/
def origem (i p1 : Rat) : Rat := i * p1
def destino (i d p1 p2 : Rat) : Rat := d * p2 - i * p1

/-- O total é sempre a alíquota do destino sobre a venda final; a alíquota interestadual só decide
a divisão entre os estados. -/
theorem total_e_do_destino (i d p1 p2 : Rat) : origem i p1 + destino i d p1 p2 = d * p2 := by
  simp [origem, destino]; grind

/-- Vender do Sudeste para o Nordeste a 7% em vez de 12% passa ao estado de destino 5% do valor
da venda entre estados. Numa venda de R$ 1.000, R$ 50 deixam de ficar na origem. -/
theorem sete_ou_doze (d p1 p2 : Rat) :
    destino interestadualSulSudesteParaNNECO d p1 p2 - destino interestadualGeral d p1 p2 =
      5/100 * p1 := by
  simp [destino, interestadualGeral, interestadualSulSudesteParaNNECO]; grind

/-! ## Guerra fiscal: o benefício dado na origem -/

/-- A origem dá à fábrica um crédito presumido `g` (ela recolhe `i × p1 − g`), mas a nota continua
dizendo `i × p1`. Se o destino aceita o crédito cheio, quem paga o benefício é a própria origem e o
total cai `g`. -/
theorem destino_aceita (i d p1 p2 g : Rat) :
    (origem i p1 - g) + destino i d p1 p2 = d * p2 - g := by
  simp [origem, destino]; grind

/-- Se o destino só aceita o crédito do que foi de fato recolhido (a "glosa"), ele recupera `g` e o
total volta a ser a alíquota do destino sobre a venda final: o benefício some, e a empresa paga a
diferença. É por isso que a guerra fiscal vira briga entre estados sobre o crédito. -/
theorem destino_glosa (i d p1 p2 g : Rat) :
    (origem i p1 - g) + (d * p2 - (i * p1 - g)) = d * p2 := by
  simp [origem]; grind

/-! ## O diferencial de alíquota (DIFAL) na compra para uso e consumo -/

/-- A base do destino (art. 13, § 6º, II): tira o ICMS da origem e põe o do destino por dentro. -/
def baseDestino (i d v : Rat) : Rat := (v - i * v) / (1 - d)

/-- Leitura A do § 3º: a diferença entre o imposto do destino e o da origem. -/
def difalA (i d v : Rat) : Rat := d * baseDestino i d v - i * v
/-- Leitura B do § 3º: a diferença entre as alíquotas, aplicada à base do destino. -/
def difalB (i d v : Rat) : Rat := (d - i) * baseDestino i d v

/-- **Com a leitura A, comprar de fora custa o mesmo imposto que comprar dentro do estado**: o
total é a alíquota do destino por dentro sobre o preço sem imposto. -/
theorem leitura_a_neutra (i d v : Rat) (h : d < 1) :
    i * v + difalA i d v = d * baseDestino i d v := by
  simp [difalA]; grind

/-- **As duas leituras dão valores diferentes** sempre que a base do destino é diferente do valor
da nota: a diferença é a alíquota interestadual vezes essa distância. O texto ("diferença entre a
alíquota interna ... e a interestadual") admite as duas. -/
theorem leituras_diferem (i d v : Rat) :
    difalA i d v - difalB i d v = i * (baseDestino i d v - v) := by
  simp [difalA, difalB]; grind

/-- Exemplo: nota de R$ 100 com 12% de origem e alíquota interna de 18% no destino. A base do
destino é R$ 107,32; a leitura A dá R$ 7,32 de DIFAL e a B dá R$ 6,44. -/
theorem exemplo_difal :
    baseDestino (12/100) (18/100) 100 = 4400/41 ∧ difalA (12/100) (18/100) 100 = 300/41 ∧
      difalB (12/100) (18/100) 100 = 264/41 := by
  native_decide

/-! ## Substituição tributária -/

/-- A fábrica (substituta) recolhe o próprio ICMS e o do resto da cadeia, sobre o preço presumido
`p1 × (1 + mva)`. O lojista depois vende pelo preço real e não paga mais nada. -/
def comST (d p1 mva : Rat) : Rat := d * p1 + (d * (p1 * (1 + mva)) - d * p1)
def semST (d p2 : Rat) : Rat := d * p2

/-- **Com substituição tributária, o estado arrecada sobre o preço que presumiu, não sobre o
preço de verdade.** A diferença para o regime normal é a alíquota vezes o quanto o preço presumido
passa do real. Se o lojista vende mais barato do que a margem presumida, o estado fica com imposto
sobre um valor que não existiu. -/
theorem st_versus_normal (d p1 p2 mva : Rat) :
    comST d p1 mva - semST d p2 = d * (p1 * (1 + mva) - p2) := by
  simp [comST, semST]; grind

/-- Exemplo: alíquota de 18%, fábrica vende por R$ 100, margem presumida de 40% (preço presumido
R$ 140), e o lojista vende por R$ 120. O estado fica com R$ 3,60 a mais do que no regime normal.
O art. 10 da Lei Kandir só garante a devolução se a venda "não se realizar". -/
theorem exemplo_st : comST (18/100) 100 (40/100) - semST (18/100) 120 = 36/10 := by
  native_decide

end Icms
