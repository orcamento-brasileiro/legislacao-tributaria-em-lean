import Legislacao.Reforma

/-!
# A reforma na receita de cada cidade: a cota do imposto estadual

Hoje, 25% do ICMS de cada estado vão para as suas cidades (CF art. 158, IV, a), divididos pelo
§ 1º: pelo menos 65% pelo valor adicionado (onde há indústria e comércio) e até 35% por lei
estadual. Com a reforma, 25% do IBS dos estados vão para as cidades (art. 158, IV, b), divididos
pelo § 2º: 80% pela população, 10% por educação, 5% por meio ambiente e 5% em partes iguais.

A troca é lenta por dois motivos que se somam:

- de 2029 a 2032 o ICMS ainda existe, em 9/10, 8/10, 7/10 e 6/10 (ADCT art. 128; seção 9);
- de 2029 a 2077 parte do IBS é dividida pela receita antiga de cada ente, e não pelas regras novas
  (ADCT art. 131, § 1º: 80% até 2032, 90% em 2033, depois menos 1/45 por ano). Para as cidades,
  a receita antiga conta a cota de ICMS que elas recebiam (§ 2º, III, b), e o § 3º afasta o
  critério da população dessa parte.

Então, no ano `a`, só uma fração `peso a` da cota segue o critério novo; o resto segue o antigo:
`peso a = (1 − parteIcms a) × (1 − retido a)`. A mesma conta vale para o ISS: só `peso a` do que
era ISS passa a ir para o lugar do consumo.
-/

namespace CidadesReforma

open Reforma (parteIcms retido)

def peso (ano : Nat) : Rat := (1 - parteIcms ano) * (1 - retido ano)

/-- O critério novo pesa 2% em 2029, 8% em 2032, 10% em 2033, 54% em 2055 e 98% em 2077, e só
vale inteiro em 2078. -/
theorem pesos :
    peso 2028 = 0 ∧ peso 2029 = 2/100 ∧ peso 2032 = 8/100 ∧ peso 2033 = 10/100 ∧
      peso 2055 = 54/100 ∧ peso 2077 = 98/100 ∧ peso 2078 = 1 := by
  native_decide

/-- O peso nunca diminui de um ano para o outro, de 2026 a 2080. -/
theorem peso_so_sobe :
    (List.range 54).all (fun k => peso (2026 + k) ≤ peso (2027 + k)) = true := by
  native_decide

/-- A cota de uma cidade no ano `a`, como fração do bolo do estado: a parte antiga `h` mais
`peso a` da diferença para a parte nova `n`. -/
def cota (ano : Nat) (h n : Rat) : Rat := h + peso ano * (n - h)

/-- **A troca não cria nem tira dinheiro do conjunto das cidades de um estado**: se as partes
antigas e as novas somam o bolo inteiro, as cotas de cada ano também somam. O que uma cidade
ganha, outra do mesmo estado perde. -/
theorem soma_zero (ano : Nat) (hs ns : List Rat) (h1 : hs.length = ns.length) :
    ((hs.zip ns).map fun (h, n) => cota ano h n).sum
      = hs.sum + peso ano * (ns.sum - hs.sum) := by
  induction hs generalizing ns with
  | nil => cases ns <;> simp_all; grind
  | cons h hs ih =>
    cases ns with
    | nil => simp at h1
    | cons n ns =>
      have hi := ih ns (by simpa using h1)
      simp only [List.zip_cons_cons, List.map_cons, List.sum_cons]
      rw [hi]
      simp only [cota]
      grind

/-- A parte nova de uma cidade: 80% pela população, 5% em partes iguais entre as `m` cidades, e
os 15% de educação e meio ambiente, que dependem de lei estadual, aqui pela população também. -/
def parteNova (popCidade popEstado : Rat) (m : Nat) : Rat :=
  95/100 * (popCidade / popEstado) + 5/100 / m

/-- A tabela do peso de 2026 a 2080, para o cálculo por cidade. -/
def tabelaPesos : String :=
  "{" ++ ", ".intercalate ((List.range 55).map fun k =>
    let a := 2026 + k
    let p := peso a
    s!"\"{a}\": [{p.num}, {p.den}]") ++ "}"

end CidadesReforma
