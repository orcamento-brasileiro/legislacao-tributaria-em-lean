import Legislacao.Inss

/-!
# Previdência dos servidores públicos: a contribuição (2026)

Textos lidos em 15/12/2026:

- Constituição, art. 40, § 18 (aposentado paga sobre o que passa do teto do INSS) e art. 149,
  §§ 1º a 1º-C (cada ente cobra dos seus servidores; com déficit, aposentado paga a partir do
  salário mínimo; contribuição extraordinária da União).
- Emenda Constitucional 103/2019, art. 9º, § 4º (estados e cidades não cobram menos que a União,
  salvo sem déficit) e art. 11 (14%, reduzidos ou aumentados por faixa, de 7,5% a 22%).
- Lei 10.887/2004, art. 4º (quem entrou depois da previdência complementar, ou optou por ela, só
  contribui até o teto do INSS) e art. 8º (a União paga o dobro do servidor).
- Lei 9.717/1998, art. 2º (o ente paga entre uma e duas vezes o que o servidor paga).
- Portaria MTP 1.467/2022, art. 11 (como conferir o piso da EC 103 e o limite do dobro), lida em
  31/12/2026 no texto do Ministério da Previdência atualizado até 3/6/2024.
- Portaria Interministerial MPS/MF 13/2026, art. 10 e Anexo III (as faixas de 2026), lida em cópia
  do site Normas Legais.

Este módulo é a regra da **União**. Estados e cidades têm leis próprias (não lidas); a EC 103 só
põe o piso (seção 5).
-/

namespace Rpps

/-! ## 1. As faixas de 2026

As quatro primeiras são as mesmas do INSS (7,5%, 9%, 12% e 14% até R$ 8.475,55). Depois vêm mais
quatro: 14,5%, 16,5%, 19% e 22%. -/

/-- Fim da 5ª faixa: R$ 14.514,30. -/
def fim5 : Rat := 1451430 / 100
/-- Fim da 6ª faixa: R$ 29.028,57. -/
def fim6 : Rat := 2902857 / 100
/-- Fim da 7ª faixa: R$ 56.605,73. Acima disso, 22%. -/
def fim7 : Rat := 5660573 / 100

/-- Subsídio de ministro do STF, o teto do serviço público: R$ 46.366,19 (Lei 14.520/2023,
desde fevereiro de 2025). -/
def tetoConstitucional : Rat := 4636619 / 100

/-- A tabela aplicada faixa por faixa (EC 103, art. 11, § 2º). -/
def faixas (b : Rat) : Rat :=
  if b ≤ Inss.teto then Inss.faixas b
  else if b ≤ fim5 then Inss.descontoMaximo + 145/1000 * (b - Inss.teto)
  else if b ≤ fim6 then Inss.descontoMaximo + 145/1000 * (fim5 - Inss.teto)
    + 165/1000 * (b - fim5)
  else if b ≤ fim7 then Inss.descontoMaximo + 145/1000 * (fim5 - Inss.teto)
    + 165/1000 * (fim6 - fim5) + 19/100 * (b - fim6)
  else Inss.descontoMaximo + 145/1000 * (fim5 - Inss.teto)
    + 165/1000 * (fim6 - fim5) + 19/100 * (fim7 - fim6) + 22/100 * (b - fim7)

/-- Servidor ativo que entrou antes da previdência complementar (2013) e não optou por ela: paga
sobre o salário inteiro (Lei 10.887, art. 4º, I). -/
def ativoAntigo (s : Rat) : Rat := faixas s

/-- Servidor que entrou depois, ou optou: só contribui até o teto do INSS (art. 4º, II). O resto
vai, se ele quiser, para o fundo complementar (Funpresp), que não é tributo. -/
def ativoNovo (s : Rat) : Rat := faixas (Inss.ateTeto s)

/-- Aposentado e pensionista da União: paga só sobre o que passa do teto do INSS (EC 103,
art. 11, § 4º). **Nossa leitura** do "considerada a totalidade do valor do benefício para fins de
definição das alíquotas": a tabela vale faixa por faixa sobre o benefício inteiro, e se tira o
pedaço até o teto. -/
def aposentado (s : Rat) : Rat := if s ≤ Inss.teto then 0 else faixas s - faixas Inss.teto

/-- Outra leitura possível do mesmo trecho: a alíquota da faixa onde cai o benefício inteiro,
cheia, sobre o que passa do teto. -/
def aliquotaDaFaixa (s : Rat) : Rat :=
  if s ≤ Inss.teto then 0 else if s ≤ fim5 then 145/1000 else if s ≤ fim6 then 165/1000
  else if s ≤ fim7 then 19/100 else 22/100

def aposentadoOutraLeitura (s : Rat) : Rat :=
  if s ≤ Inss.teto then 0 else aliquotaDaFaixa s * (s - Inss.teto)

/-! ## 2. Até o teto do INSS, servidor e empregado pagam igual -/

/-- Até R$ 8.475,55 a tabela do servidor é a do INSS, centavo por centavo. -/
theorem ate_o_teto_igual_inss (b : Rat) (h : b ≤ Inss.teto) : faixas b = Inss.faixas b := by
  simp [faixas, h]

/-- O servidor novo (com Funpresp) paga exatamente o que um empregado de empresa paga ao INSS,
qualquer que seja o salário. -/
theorem servidor_novo_igual_empregado (s : Rat) : ativoNovo s = Inss.empregado s := by
  unfold ativoNovo Inss.empregado
  apply ate_o_teto_igual_inss
  unfold Inss.ateTeto; split <;> grind [Inss.teto]

/-! ## 3. Sem degrau, e ninguém chega a 22% do salário -/

/-- Se o salário sobe `h`, a contribuição sobe entre zero e 22% de `h`: nunca cai, e nunca come
mais de R$ 22 de cada R$ 100 a mais. -/
theorem sem_degrau (s h : Rat) (hh : 0 ≤ h) :
    0 ≤ faixas (s + h) - faixas s ∧ faixas (s + h) - faixas s ≤ 22/100 * h := by
  simp only [faixas, Inss.faixas, Inss.descontoMaximo, Inss.minimo, Inss.fim2, Inss.fim3,
    Inss.teto, fim5, fim6, fim7]
  repeat' split
  all_goals grind

/-- A faixa de 22% começa acima do teto do serviço público. Quem ganha até o teto paga no máximo
19% sobre o último real. -/
theorem vinte_e_dois_so_acima_do_teto : tetoConstitucional < fim7 := by native_decide

/-- Quem ganha exatamente o teto (R$ 46.366,19) paga R$ 7.552,71 por mês: 16,3% do salário, não
22%. -/
theorem no_teto : faixas tetoConstitucional = 604217 / 80 := by native_decide

/-- Para qualquer salário positivo, a contribuição fica abaixo de 22% do salário. -/
theorem sempre_abaixo_de_22 (s : Rat) (hs : 0 < s) : faixas s < 22/100 * s := by
  simp only [faixas, Inss.faixas, Inss.descontoMaximo, Inss.minimo, Inss.fim2, Inss.fim3,
    Inss.teto, fim5, fim6, fim7]
  repeat' split
  all_goals grind

/-! ## 4. Aposentados -/

/-- Aposentado da União que ganha até o teto do INSS não paga nada. -/
theorem aposentado_ate_teto (s : Rat) (h : s ≤ Inss.teto) : aposentado s = 0 := by
  simp [aposentado, h]

/-- Com R$ 10 mil, o servidor ativo antigo paga R$ 1.209,14 e o aposentado, R$ 221,05. -/
theorem dez_mil :
    ativoAntigo 10000 = 120913665 / 100000 ∧ aposentado 10000 = 22104525 / 100000 := by
  native_decide

/-- As duas leituras dão valores diferentes: com R$ 20 mil, R$ 1.780,76 na nossa e R$ 1.901,53
na outra. -/
theorem duas_leituras :
    aposentado 20000 = 178075925 / 100000 ∧ aposentadoOutraLeitura 20000 = 190153425 / 100000 := by
  native_decide

/-- A outra leitura nunca cobra menos que a nossa (testado nos degraus de cada faixa). -/
theorem outra_leitura_cobra_mais :
    [10000, 14514.30, 20000, 29028.57, 40000, 56605.73, 80000].all
      (fun s : Rat => aposentado s ≤ aposentadoOutraLeitura s) = true := by native_decide

/-- **Degrau na outra leitura:** ao passar de R$ 14.514,30 para R$ 14.514,31, o aposentado
pagaria R$ 120,78 a mais por um centavo. Na nossa leitura, o centavo custa menos de um centavo. -/
theorem degrau_na_outra_leitura :
    aposentadoOutraLeitura (1451431 / 100) - aposentadoOutraLeitura (1451430 / 100) = 2415533 / 20000 ∧
    aposentado (1451431 / 100) - aposentado (1451430 / 100) < 1 / 100 := by native_decide

/-- Constituição, art. 149, § 1º-A: com déficit, o ente pode cobrar do aposentado sobre o que
passa do **salário mínimo**, não do teto. Exemplo com 14% retos. -/
def aposentadoComDeficit (aliquota s : Rat) : Rat :=
  if s ≤ Inss.minimo then 0 else aliquota * (s - Inss.minimo)

/-- Aposentado com R$ 5 mil: na União, R$ 0; num ente com déficit que use a regra, R$ 473,06. -/
theorem deficit_muda_o_aposentado :
    aposentado 5000 = 0 ∧ aposentadoComDeficit (14/100) 5000 = 47306 / 100 := by native_decide

/-! ## 5. Quem mais paga: o governo, e o piso de estados e cidades -/

/-- Lei 10.887, art. 8º: a União paga o dobro do que o servidor ativo paga. -/
def parteDaUniao (contribuicaoDoServidor : Rat) : Rat := 2 * contribuicaoDoServidor

/-- De cada R$ 3 que entram na previdência dos servidores da União pelo ativo, R$ 2 são do
próprio governo. Servidor no teto: R$ 7.552,71 dele e R$ 15.105,43 do governo. -/
theorem governo_paga_dois_tercos (c : Rat) :
    parteDaUniao c = 2/3 * (c + parteDaUniao c) := by
  unfold parteDaUniao; grind

/-- Lei 9.717, art. 2º: a parte do ente fica entre uma e duas vezes a do servidor. **O órgão diz**
(Portaria MTP 1.467/2022, art. 11, I e § 4º) que a comparação é da soma de todos, e que a alíquota
suplementar, para cobrir déficit, fica de fora. Quem cumpre em cada salário cumpre na soma; o
contrário não vale. -/
def parteDoEnteValida (servidor ente : Rat) : Prop := servidor ≤ ente ∧ ente ≤ 2 * servidor

/-- EC 103, art. 9º, § 4º, para alíquota única: com déficit, estados e cidades cobram pelo menos 14%.
A emenda não diz como comparar com a tabela da União; **o órgão diz** (Portaria MTP 1.467/2022,
art. 11, § 1º, I): 14% bastam. Sem déficit, a alíquota tem de arrecadar pelo menos o que as faixas do
INSS arrecadariam. Aqui usamos 7,5%, a menor faixa do INSS, como piso sem déficit: é uma
simplificação nossa. -/
def pisoDoEnte (temDeficit : Bool) : Rat := if temDeficit then 14/100 else 75/1000

/-- Um estado com déficit que cobrasse 11% retos, como antes de 2019, estaria abaixo do piso. -/
theorem onze_por_cento_nao_basta : (11/100 : Rat) < pisoDoEnte true := by native_decide

/-- O que uma tabela arrecada de uma folha (a lista dos salários). -/
def arrecada (tabela : Rat → Rat) (folha : List Rat) : Rat := (folha.map tabela).sum

/-- Portaria MTP 1.467/2022, art. 11, § 1º, II, "a", para tabela de faixas: com déficit, ela vale se
arrecada de todos juntos pelo menos o que 14% arrecadariam. A conta é da folha inteira, não de cada
salário. -/
def tabelaVale (tabela : Rat → Rat) (folha : List Rat) : Prop :=
  arrecada (fun s => 14/100 * s) folha ≤ arrecada tabela folha

/-- Se a tabela cobra 14% ou mais de cada salário, ela vale para qualquer folha. -/
theorem vale_se_cada_um_paga_14 (tabela : Rat → Rat) : ∀ folha : List Rat,
    (∀ s ∈ folha, 14/100 * s ≤ tabela s) → tabelaVale tabela folha := by
  intro folha
  induction folha with
  | nil => intro _; simp [tabelaVale, arrecada]
  | cons a r ih =>
    intro h
    have ha := h a (by simp)
    have hr := ih (fun s hs => h s (by simp [hs]))
    simp only [tabelaVale, arrecada, List.map_cons, List.sum_cons] at *
    grind

end Rpps
