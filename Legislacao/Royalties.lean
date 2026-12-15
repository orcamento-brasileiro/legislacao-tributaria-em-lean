/-!
# Royalties do petróleo e da mineração

Não são impostos: são o que as empresas pagam ao país para tirar petróleo, gás e minério. A lei
manda dividi-los entre União, estados e cidades.

Textos lidos no Planalto em 15/12/2026:

- **Petróleo:** Lei 9.478/1997, art. 47 (royalties de 10% da produção, até 5% no edital), arts. 48 e
  49 (divisão da parte até 5% e da parte acima de 5%) e art. 50 (participação especial, nos campos
  grandes). Lei 7.990/1989, art. 7º (a divisão dos primeiros 5% antes de 2012). Lei 12.734/2012,
  que mudou a divisão do mar e criou a transição dos arts. 49-A a 49-C e 50-A a 50-E.
- **A mudança de 2012 está suspensa** por liminar no STF (ADI 4917, desde 2013; o Planalto marca
  "Vide ADI 4917"). O julgamento começou em 2026 e, pelo noticiário de outubro, saiu da pauta sem
  data. Por isso o módulo tem as duas regras: a que vale hoje pela liminar (a antiga) e a de 2012.
- **Mineração:** Lei 8.001/1990, art. 2º e Anexo, na redação da Lei 13.540/2017 (CFEM: alíquotas
  por minério, até 4%, e a divisão).

Só o petróleo do mar (plataforma continental) e o regime de concessão; a partilha do pré-sal
(Lei 12.351, art. 42-B) fica para depois.
-/

namespace Royalties

/-- Quem recebe os royalties do mar. -/
structure Divisao where
  estadosConfrontantes : Rat
  municipiosConfrontantes : Rat
  municipiosEmbarque : Rat
  fundoEstados : Rat      -- fundo especial para todos os estados (ou os não produtores)
  fundoMunicipios : Rat   -- idem para as cidades; na regra antiga, um só fundo para os dois
  uniao : Rat             -- Marinha, ministérios, Fundo Social
deriving Repr

def Divisao.soma (d : Divisao) : Rat :=
  d.estadosConfrontantes + d.municipiosConfrontantes + d.municipiosEmbarque +
  d.fundoEstados + d.fundoMunicipios + d.uniao

/-- Os produtores: estado e cidades em frente ao campo e as cidades com instalação de embarque. -/
def Divisao.produtores (d : Divisao) : Rat :=
  d.estadosConfrontantes + d.municipiosConfrontantes + d.municipiosEmbarque

/-! ## A regra que vale hoje (liminar na ADI 4917) -/

/-- Os primeiros 5% (Lei 7.990, art. 7º, § 4º: 1,5 + 0,5 + 1,5 + 1 + 0,5 pontos de 5), em %. O
fundo especial (0,5) é "entre os Estados, Territórios e Municípios"; fica aqui metade em cada. -/
def antigaAte5 : Divisao := ⟨30, 30, 10, 5, 5, 20⟩

/-- O que passa de 5% (Lei 9.478, art. 49, II, texto original): 22,5% estados, 22,5% cidades,
15% Marinha, 7,5% cidades de embarque, 7,5% fundo especial, 25% Ciência e Tecnologia (hoje
União). -/
def antigaAcima5 : Divisao := ⟨45/2, 45/2, 15/2, 15/4, 15/4, 40⟩

/-! ## A regra de 2012 (Lei 12.734), suspensa -/

/-- Royalties do mar, arts. 48, II, e 49, II, com a transição dos arts. 49-A, 49-B e 49-C: as
cidades em frente perdem 2 pontos por ano de 2013 a 2018 e 1 em 2019 (de 17% a 4%); cada fundo
ganha 1 ponto por ano até 24% em 2016, 1,5 em 2017, 1 em 2018 e 0,5 em 2019 (até 27%). -/
def cidadesNova (ano : Nat) : Rat :=
  if ano ≤ 2012 then 17 else if ano ≤ 2018 then 17 - 2 * ((ano : Rat) - 2012) else 4

def fundoNova (ano : Nat) : Rat :=
  if ano ≤ 2012 then 20 else if ano ≤ 2016 then 20 + ((ano : Rat) - 2012)
  else if ano = 2017 then 51/2 else if ano = 2018 then 53/2 else 27

def nova (ano : Nat) : Divisao := ⟨20, cidadesNova ano, 3, fundoNova ano, fundoNova ano, 20⟩

/-- A regra que vale hoje fecha 100% nas duas parcelas. -/
theorem antiga_fecha : antigaAte5.soma = 100 ∧ antigaAcima5.soma = 100 := by native_decide

/-- **A lei de 2012 não fecha 100% a partir de 2017.** Até 2016, o que as cidades em frente perdem
vai para os fundos. Em 2017 elas perdem 2 pontos e os fundos ganham 3 (1,5 cada): as partes somam
101%, e assim ficam de 2019 em diante (4 + 20 + 3 + 27 + 27 + 20). -/
theorem nova_soma_101 :
    (∀ ano ∈ List.range' 2012 5, (nova ano).soma = 100) ∧
    (∀ ano ∈ List.range' 2017 20, (nova ano).soma = 101) := by
  native_decide

/-- Participação especial (art. 50, § 2º), em %: antes, 40% MME + 10% MMA (União), 40% estado,
10% cidade. -/
def peAntiga : Divisao := ⟨40, 10, 0, 0, 0, 50⟩

/-- Na de 2012, com a transição dos arts. 50-A a 50-E; de 2019 em diante, 46% União, 20% estado,
4% cidade e 15% em cada fundo. -/
def peNova (ano : Nat) : Divisao :=
  let uniao : Rat := if ano ≤ 2012 then 42 else if ano ≤ 2016 then 42 + ((ano : Rat) - 2012) else 46
  let estado : Rat := if ano ≤ 2012 then 34 else if ano = 2013 then 32 else if ano = 2014 then 29
    else if ano = 2015 then 26 else if ano ≤ 2018 then 24 - 2 * ((ano : Rat) - 2016) else 20
  let cidade : Rat := if ano ≤ 2018 then 5 else 4
  let fundo : Rat := if ano ≤ 2012 then 19/2 else if ano = 2013 then 10 else if ano = 2014 then 11
    else if ano = 2015 then 12 else if ano = 2016 then 25/2 else if ano = 2017 then 27/2
    else if ano = 2018 then 29/2 else 15
  ⟨estado, cidade, 0, fundo, fundo, uniao⟩

/-- A participação especial fecha 100% nas duas regras, em todos os anos. -/
theorem pe_fecha : peAntiga.soma = 100 ∧ ∀ ano ∈ List.range' 2010 40, (peNova ano).soma = 100 := by
  native_decide

/-- Com royalties de 10% (metade em cada parcela), de cada R$ 100 de royalties do mar os
produtores recebem R$ 61,25 pela regra de hoje e R$ 27 pela de 2012 (de 2019 em diante). -/
def porCem (ate5 acima5 : Divisao) : Rat := (ate5.produtores + acima5.produtores) / 2

theorem produtores_perdem :
    porCem antigaAte5 antigaAcima5 = 245/4 ∧ porCem (nova 2026) (nova 2026) = 27 := by
  native_decide

/-- Na participação especial, o estado produtor cai de 40% para 20% e a cidade de 10% para 4%. -/
theorem pe_produtores : peAntiga.produtores = 50 ∧ (peNova 2026).produtores = 24 := by native_decide

/-! ## Pré-sal: o regime de partilha (Lei 12.351/2010)

Art. 42, § 1º (redação da Lei 12.734): royalties de 15% da produção, sem participação especial
(art. 44); a União fica ainda com o "excedente em óleo" do contrato, que não é dividido com
estados e cidades. A divisão dos royalties da partilha (art. 42-B) é da Lei 12.734 e também está
suspensa pela liminar na ADI 4917. **O órgão diz** (ANP, citada pela imprensa especializada): na
partilha, paga pelos arts. 48 e 49 da Lei 9.478, como na concessão: os primeiros 5 pontos pela
regra dos 5% e os outros 10 pela regra do que passa de 5%. -/

/-- Royalties da partilha: alíquota de 15% (art. 42, § 1º). -/
def aliquotaPartilha : Rat := 15

/-- Divisão de hoje (pela ANP): 1/3 pela regra dos primeiros 5% e 2/3 pela do excedente. -/
def partilhaHoje : Divisao :=
  let a := antigaAte5; let b := antigaAcima5
  ⟨(a.estadosConfrontantes + 2 * b.estadosConfrontantes) / 3,
   (a.municipiosConfrontantes + 2 * b.municipiosConfrontantes) / 3,
   (a.municipiosEmbarque + 2 * b.municipiosEmbarque) / 3,
   (a.fundoEstados + 2 * b.fundoEstados) / 3,
   (a.fundoMunicipios + 2 * b.fundoMunicipios) / 3,
   (a.uniao + 2 * b.uniao) / 3⟩

/-- Divisão da Lei 12.734 para a partilha no mar (art. 42-B, II), suspensa: 22% estados, 5%
cidades em frente, 2% cidades de embarque, 24,5% em cada fundo, 22% União (Fundo Social). -/
def partilhaLei : Divisao := ⟨22, 5, 2, 49/2, 49/2, 22⟩

theorem partilha_fecha : partilhaHoje.soma = 100 ∧ partilhaLei.soma = 100 := by native_decide

/-- De cada R$ 100 de royalties do pré-sal em partilha, os produtores recebem R$ 58,33 hoje e
R$ 29 pela lei suspensa; os fundos de todos os estados e cidades, R$ 8,33 hoje e R$ 49 pela lei. -/
theorem partilha_produtores :
    partilhaHoje.produtores = 175/3 ∧ partilhaLei.produtores = 29 ∧
    partilhaHoje.fundoEstados + partilhaHoje.fundoMunicipios = 25/3 ∧
    partilhaLei.fundoEstados + partilhaLei.fundoMunicipios = 49 := by native_decide

/-- Na partilha, os royalties pesam mais (15% contra 10%), mas não há participação especial. Num
campo que produz R$ 100: na partilha, R$ 15 de royalties, dos quais R$ 8,75 aos produtores; numa
concessão com royalties de 10% e participação especial `pe`, R$ 6,125 de royalties mais metade da
participação especial. A partir de R$ 5,25 de participação especial, a concessão rende mais aos
produtores. -/
theorem partilha_ou_concessao (pe : Rat) :
    aliquotaPartilha * partilhaHoje.produtores / 100 = 35/4 ∧
    (10 * porCem antigaAte5 antigaAcima5 / 100 + pe * peAntiga.produtores / 100 ≥ 35/4 ↔
      pe ≥ 21/4) := by
  constructor
  · native_decide
  · simp only [porCem, Divisao.produtores, antigaAte5, antigaAcima5, peAntiga]
    constructor <;> intro h <;> grind

/-! ## Mineração: CFEM -/

inductive Minerio | construcao | ouro | diamanteEOutros | bauxitaManganesNiobioSal | ferro
  deriving DecidableEq

/-- Anexo da Lei 8.001 (redação da Lei 13.540/2017), em %. O ouro tem regra própria no § 1º, IV
(1% de mineradora, 0,2% nos demais casos); o ferro pode baixar até 2% por decisão da ANM. -/
def aliquotaCfem : Minerio → Rat
  | .construcao => 1
  | .ouro => 3/2
  | .diamanteEOutros => 2
  | .bauxitaManganesNiobioSal => 3
  | .ferro => 7/2

/-- Divisão da CFEM (art. 2º, § 2º): 7% ANM, 1% FNDCT, 1,8% Cetem, 0,2% Ibama, 15% estado
produtor, 60% cidade produtora, 15% cidades afetadas (ferrovia, porto, barragem…). -/
def divisaoCfem : List (String × Rat) :=
  [("ANM", 7), ("FNDCT", 1), ("Cetem", 9/5), ("Ibama", 1/5), ("estado", 15),
   ("cidade produtora", 60), ("cidades afetadas", 15)]

theorem cfem_fecha : (divisaoCfem.map (·.2)).sum = 100 := by native_decide

/-- Toda alíquota respeita o teto de 4% do art. 2º. -/
theorem cfem_teto : ∀ m : Minerio, aliquotaCfem m ≤ 4 := by
  intro m; cases m <;> native_decide

/-- R$ 1 bilhão de minério de ferro vendido: R$ 35 milhões de CFEM, R$ 21 milhões para a cidade
onde fica a mina. Com a redução para 2%, R$ 20 milhões e R$ 12 milhões. -/
theorem ferro_um_bilhao :
    1000000000 * aliquotaCfem .ferro / 100 = 35000000 ∧
    1000000000 * aliquotaCfem .ferro / 100 * 60 / 100 = 21000000 ∧
    1000000000 * 2 / 100 * 60 / 100 = 12000000 := by
  native_decide

end Royalties
