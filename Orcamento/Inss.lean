/-!
# Contribuições ao INSS sobre o trabalho (2026)

Textos lidos em 15/12/2026:

- Lei 8.212/1991 (Planalto, texto compilado): art. 20 (empregado), art. 21 (contribuinte individual,
  facultativo, plano simplificado de 11% e MEI de 5%), art. 22 (empresa: 20%, RAT de 1% a 3%, 20%
  sobre autônomos, e o § 17 dos municípios pequenos), art. 28 (salário de contribuição, limite
  mínimo e teto), art. 30, § 4º (o autônomo desconta 45% do que a empresa pagou, até 9%).
- Emenda Constitucional 103/2019, art. 28 (Planalto): a tabela progressiva do empregado, "incidindo
  cada alíquota sobre a faixa de valores compreendida nos respectivos limites" (§ 1º).
- Portaria Interministerial MPS/MF 13, de 9/1/2026 (DOU de 12/1/2026; cópia do Ministério da
  Previdência): art. 2º (mínimo R$ 1.621,00 e teto R$ 8.475,55), art. 7º e Anexo II (as faixas).
- Decreto 12.797/2025 (Planalto): salário mínimo de R$ 1.621,00 em 2026.
- Lei 10.666/2003, art. 10, e Decreto 3.048/1999, art. 202-A, § 1º (Planalto): o FAP multiplica o
  RAT por um número entre 0,5 e 2.
- Lei 12.546/2011, art. 9º-A, incluído pela Lei 14.973/2024 (Planalto): a volta gradual da
  contribuição sobre a folha para as empresas desoneradas (2025 a 2027).
- Lei Complementar 123/2006, art. 18-A, § 3º, IV e V, e LC 238/2026 (Planalto): o MEI paga a
  contribuição do art. 21, § 2º, da Lei 8.212.

Alíquotas em fração: 7,5% é `75/1000`. Valores em reais.
-/

namespace Inss

/-! ## 1. Os números de 2026 (Portaria Interministerial MPS/MF 13/2026) -/

/-- Salário mínimo de 2026 (Decreto 12.797/2025), que é também o limite mínimo do salário de
contribuição e o fim da 1ª faixa (Portaria 13/2026, art. 2º e Anexo II). -/
def minimo : Rat := 1621

/-- Fim da 2ª faixa: R$ 2.902,84. -/
def fim2 : Rat := 290284 / 100

/-- Fim da 3ª faixa: R$ 4.354,27. -/
def fim3 : Rat := 435427 / 100

/-- O teto do salário de contribuição: R$ 8.475,55 (art. 2º). -/
def teto : Rat := 847555 / 100

/-! ## 2. O desconto do empregado: a tabela progressiva

EC 103, art. 28, § 1º: cada alíquota só pega o pedaço do salário que cai na sua faixa, como no
imposto de renda. Lei 8.212, art. 28, § 5º: acima do teto, nada mais é descontado. -/

/-- O salário de contribuição, cortado no teto. -/
def ateTeto (s : Rat) : Rat := if s ≤ teto then s else teto

/-- A tabela aplicada faixa por faixa sobre um valor já cortado no teto. -/
def faixas (b : Rat) : Rat :=
  if b ≤ minimo then 75/1000 * b
  else if b ≤ fim2 then 75/1000 * minimo + 9/100 * (b - minimo)
  else if b ≤ fim3 then 75/1000 * minimo + 9/100 * (fim2 - minimo) + 12/100 * (b - fim2)
  else 75/1000 * minimo + 9/100 * (fim2 - minimo) + 12/100 * (fim3 - fim2)
    + 14/100 * (b - fim3)

/-- O desconto do INSS do empregado, do doméstico e do avulso no mês. -/
def empregado (s : Rat) : Rat := faixas (ateTeto s)

/-- O desconto máximo: R$ 988,0914 (R$ 988,09), para quem ganha o teto ou mais. -/
def descontoMaximo : Rat := 9880914 / 10000

/-- O teto limita a contribuição: de R$ 8.475,55 para cima, o desconto é sempre o mesmo. -/
theorem teto_limita (s : Rat) (h : teto ≤ s) : empregado s = descontoMaximo := by
  simp only [empregado, ateTeto, faixas, descontoMaximo, minimo, fim2, fim3, teto] at *
  repeat' split
  all_goals grind

/-- Sem degrau: se o salário sobe `h`, o desconto sobe entre zero e 14% de `h`. Então o desconto
nunca cai quando o salário sobe, e nunca come mais de R$ 14 de cada R$ 100 a mais. -/
theorem sem_degrau (s h : Rat) (hh : 0 ≤ h) :
    0 ≤ empregado (s + h) - empregado s ∧ empregado (s + h) - empregado s ≤ 14/100 * h := by
  simp only [empregado, ateTeto, faixas, minimo, fim2, fim3, teto]
  repeat' split
  all_goals grind

/-- Ganhar mais nunca deixa menos no bolso: de cada R$ 100 de aumento, pelo menos R$ 86 ficam
(sem contar o imposto de renda). -/
theorem aumento_fica_no_bolso (s h : Rat) (hh : 0 ≤ h) :
    86/100 * h ≤ (s + h - empregado (s + h)) - (s - empregado s) := by
  have := (sem_degrau s h hh).2
  grind

/-- O desconto nunca passa do máximo, qualquer que seja o salário. -/
theorem nunca_passa_do_maximo (s : Rat) : empregado s ≤ descontoMaximo := by
  simp only [empregado, ateTeto, faixas, descontoMaximo, minimo, fim2, fim3, teto]
  repeat' split
  all_goals grind

/-- A alíquota efetiva (desconto ÷ salário) nunca passa de 11,66%, embora a última faixa seja de
14%. O pior caso é quem ganha exatamente o teto. -/
theorem efetiva_no_maximo_11_66 (s : Rat) (hs : 0 ≤ s) : empregado s ≤ 1166/10000 * s := by
  simp only [empregado, ateTeto, faixas, minimo, fim2, fim3, teto]
  repeat' split
  all_goals grind

/-- E 11,66% é quase justo: no teto, a efetiva passa de 11,65%. -/
theorem efetiva_no_teto : 1165/10000 * teto < empregado teto ∧ empregado teto = descontoMaximo := by
  native_decide

/-- Para qualquer salário positivo, a efetiva fica abaixo de 14%. -/
theorem efetiva_abaixo_de_14 (s : Rat) (hs : 0 < s) : empregado s < 14/100 * s := by
  have := efetiva_no_maximo_11_66 s (by grind)
  grind

/-- Exemplos: salário mínimo, R$ 3.000, R$ 5.000 e R$ 10.000. -/
theorem exemplos_empregado :
    empregado 1621 = 121575/1000 ∧ empregado 3000 = 2485998/10000 ∧
      empregado 5000 = 5015144/10000 ∧ empregado 10000 = 9880914/10000 := by
  native_decide

/-! ### Como seria sem a regra "faixa por faixa"

O art. 20 da Lei 8.212 ainda diz "de forma não cumulativa": a alíquota da faixa valia para o salário
inteiro. Foi assim até fevereiro de 2020. A EC 103 mudou "até que lei altere as alíquotas"
(art. 28). Com a regra antiga, haveria degraus. -/

def aliquotaDaFaixa (b : Rat) : Rat :=
  if b ≤ minimo then 75/1000 else if b ≤ fim2 then 9/100 else if b ≤ fim3 then 12/100 else 14/100

/-- A alíquota da faixa sobre o salário inteiro (até o teto). -/
def sobreTudo (s : Rat) : Rat := aliquotaDaFaixa (ateTeto s) * ateTeto s

/-- Com a regra antiga, um centavo acima de R$ 1.621 custaria R$ 24,32 a mais de INSS; na regra
de hoje, custa menos de um décimo de centavo. Em R$ 4.354,27, o degrau seria de R$ 87,09. -/
theorem degrau_na_regra_antiga :
    sobreTudo (162101/100) - sobreTudo 1621 = 243159/10000 ∧
      empregado (162101/100) - empregado 1621 = 9/10000 ∧
      sobreTudo (435428/100) - sobreTudo fim3 = 870868/10000 := by
  native_decide

/-! ## 3. O que a empresa paga (Lei 8.212, art. 22)

- I: 20% sobre tudo o que paga aos empregados. Não há teto.
- II: o RAT (risco de acidente), 1%, 2% ou 3% conforme o risco da atividade principal.
- O FAP multiplica o RAT por um número de 0,5 a 2 (Lei 10.666, art. 10; Decreto 3.048,
  art. 202-A, § 1º), conforme os acidentes da própria empresa.
- III: 20% sobre o que paga a autônomos.
- "Terceiros" (salário-educação e Sistema S: Senai, Sesi, Senac, Sesc, Sebrae etc.) são cobrados
  junto, mas não são do INSS. Aqui ficam como um número livre, `terceiros`, só para informação.
- Bancos e seguradoras pagam mais 2,5% (§ 1º); não entra aqui. -/

structure Empresa where
  /-- 1/100, 2/100 ou 3/100. -/
  rat : Rat
  /-- de 1/2 a 2. -/
  fap : Rat
  /-- Salário-educação e Sistema S, em fração da folha. Não lido nesta rodada. -/
  terceiros : Rat

def Empresa.valida (e : Empresa) : Prop :=
  (e.rat = 1/100 ∨ e.rat = 2/100 ∨ e.rat = 3/100) ∧ 1/2 ≤ e.fap ∧ e.fap ≤ 2

def ratAjustado (e : Empresa) : Rat := e.rat * e.fap

/-- Com o FAP, o RAT vai de 0,5% (risco leve e poucos acidentes) a 6% (risco grave e muitos). -/
theorem rat_entre (e : Empresa) (h : e.valida) : 1/200 ≤ ratAjustado e ∧ ratAjustado e ≤ 6/100 := by
  obtain ⟨hr, h1, h2⟩ := h
  simp only [ratAjustado]
  rcases hr with hr | hr | hr <;> rw [hr] <;> constructor <;> grind

/-- A contribuição da empresa sobre um salário (sem teto). -/
def patronal (e : Empresa) (s : Rat) : Rat := 20/100 * s + ratAjustado e * s + e.terceiros * s

/-- O que o empregado custa à empresa: salário mais a contribuição dela. (O FGTS, 8%, não é
contribuição ao INSS e fica de fora.) -/
def custo (e : Empresa) (s : Rat) : Rat := s + patronal e s

/-- Por R$ 1 de salário, a empresa gasta R$ 1 + 20% + RAT×FAP + terceiros. -/
theorem custo_por_real (e : Empresa) (s : Rat) :
    custo e s = s * (1 + 20/100 + ratAjustado e + e.terceiros) := by
  simp only [custo, patronal]; grind

/-- Sem contar os terceiros, cada R$ 1 de salário custa entre R$ 1,205 e R$ 1,26 à empresa. -/
theorem custo_entre (e : Empresa) (h : e.valida) (h0 : e.terceiros = 0) (s : Rat) (hs : 0 ≤ s) :
    1205/1000 * s ≤ custo e s ∧ custo e s ≤ 126/100 * s := by
  have hr := rat_entre e h
  rw [custo_por_real, h0]
  have a := Rat.mul_nonneg hs (show 0 ≤ ratAjustado e - 1/200 by grind)
  have b := Rat.mul_nonneg hs (show 0 ≤ 6/100 - ratAjustado e by grind)
  constructor <;> grind

/-- A parte da empresa não tem teto: acima do teto, o desconto do empregado para, mas a empresa
continua pagando 20% + RAT sobre cada real a mais. -/
theorem empresa_sem_teto (e : Empresa) (s h : Rat) (hs : teto ≤ s) (hh : 0 ≤ h) :
    empregado (s + h) - empregado s = 0 ∧
      patronal e (s + h) - patronal e s = (20/100 + ratAjustado e + e.terceiros) * h := by
  constructor
  · rw [teto_limita s hs, teto_limita (s + h) (by grind)]; grind
  · simp only [patronal]; grind

/-- Exemplo: salário de R$ 3.000, RAT de 2%, FAP 1, sem terceiros. A empresa paga R$ 660, o
empregado R$ 248,60. O INSS leva R$ 908,60 dos R$ 3.660 que o emprego custa: mais de 24%. -/
theorem exemplo_3000 :
    let e : Empresa := ⟨2/100, 1, 0⟩
    patronal e 3000 = 660 ∧ custo e 3000 = 3660 ∧
      patronal e 3000 + empregado 3000 = 9085998/10000 ∧
      (24/100 : Rat) * 3660 < 9085998/10000 := by
  native_decide

/-! ### Prefeituras pequenas (Lei 8.212, art. 22, § 17, na redação da Lei 14.973/2024)

Municípios com coeficiente do FPM abaixo de 4,0 pagam menos que 20% sobre a folha, subindo até
voltar a 20% em 2027. O § 18 exige que a prefeitura esteja em dia com o art. 60 da Lei 9.069. -/

def aliquotaMunicipioPequeno (ano : Nat) : Rat :=
  if ano ≤ 2024 then 8/100
  else if ano = 2025 then 12/100
  else if ano = 2026 then 16/100
  else 20/100

theorem municipio_pequeno_volta_a_20 (ano : Nat) (h : 2027 ≤ ano) :
    aliquotaMunicipioPequeno ano = 20/100 := by
  simp only [aliquotaMunicipioPequeno]
  repeat' split
  all_goals first | rfl | omega

theorem municipio_pequeno_2026 : aliquotaMunicipioPequeno 2026 = 16/100 := by native_decide

/-! ## 4. A volta da contribuição sobre a folha (Lei 12.546, art. 9º-A, pela Lei 14.973/2024)

As empresas dos setores da "desoneração" (arts. 7º e 8º da Lei 12.546) podiam trocar os 20% sobre a
folha por uma alíquota sobre a receita (a CPRB: 4,5% para tecnologia, por exemplo, art. 7º-A).
De 2025 a 2027 elas "poderão" pagar uma mistura:

| ano  | parte da alíquota sobre a receita | parte dos 20% sobre a folha |
|------|-----------------------------------|-----------------------------|
| 2025 | 80% | 25% |
| 2026 | 60% | 50% |
| 2027 | 40% | 75% |

Em 2028 não há mais mistura (art. 9º-B fala de obras; o 9º-A só vai até 2027). O RAT não entra na
troca (a lei só cita os incisos I e III do art. 22). -/

/-- As duas proporções de cada ano: (parte da CPRB, parte dos 20%). -/
def proporcoes (ano : Nat) : Option (Rat × Rat) :=
  if ano = 2025 then some (80/100, 25/100)
  else if ano = 2026 then some (60/100, 50/100)
  else if ano = 2027 then some (40/100, 75/100)
  else none

/-- O que a empresa paga no regime misto, em vez dos 20% sobre a folha. `cprb` é a alíquota sobre
a receita do art. 7º-A ou 8º-A. -/
def misto (ano : Nat) (cprb receita folha : Rat) : Option Rat :=
  (proporcoes ano).map fun (a, b) => a * cprb * receita + b * (20/100) * folha

def soFolha (folha : Rat) : Rat := 20/100 * folha

theorem sem_mistura_em_2028 : proporcoes 2028 = none := by native_decide

/-- Em 2026, a mistura só compensa se a folha for pelo menos 6 vezes a alíquota da CPRB vezes a
receita. Para tecnologia (4,5%): folha de pelo menos 27% da receita. -/
theorem compensa_em_2026 (c r f : Rat) :
    misto 2026 c r f = some (60/100 * c * r + 10/100 * f) ∧
      (60/100 * c * r + 10/100 * f ≤ soFolha f ↔ 6 * (c * r) ≤ f) := by
  constructor
  · simp only [misto, proporcoes]; simp; grind
  · simp only [soFolha]; constructor <;> intro h <;> grind

/-- Em 2025 o corte era 16/3 (5,33) vezes; em 2027 será 8 vezes. Para tecnologia, em 2027 só
compensa com folha de pelo menos 36% da receita. -/
theorem compensa_em_2025_e_2027 (c r f : Rat) :
    (80/100 * c * r + 5/100 * f ≤ soFolha f ↔ 16/3 * (c * r) ≤ f) ∧
      (40/100 * c * r + 15/100 * f ≤ soFolha f ↔ 8 * (c * r) ≤ f) := by
  simp only [soFolha]
  constructor <;> constructor <;> intro h <;> grind

/-- Exemplo: empresa de tecnologia (CPRB de 4,5%) com receita de R$ 1 milhão e folha de R$ 300 mil
no ano. Antes, só CPRB: R$ 45 mil. Mistura: R$ 51 mil (2025), R$ 57 mil (2026), R$ 63 mil (2027).
Só folha: R$ 60 mil. Em 2027 essa empresa paga menos saindo da mistura. -/
theorem exemplo_tecnologia :
    (45/1000 : Rat) * 1000000 = 45000 ∧
      misto 2025 (45/1000) 1000000 300000 = some 51000 ∧
      misto 2026 (45/1000) 1000000 300000 = some 57000 ∧
      misto 2027 (45/1000) 1000000 300000 = some 63000 ∧
      soFolha 300000 = 60000 := by
  native_decide

/-! ## 5. Quem trabalha por conta própria (Lei 8.212, arts. 21, 22, III, 28 e 30, § 4º)

- Contribuinte individual (autônomo): 20% sobre o que ganha no mês, entre o mínimo e o teto.
- Plano simplificado (art. 21, § 2º, I): 11% do salário mínimo, sem aposentadoria por tempo de
  contribuição.
- MEI (art. 21, § 2º, II, a; LC 123, art. 18-A, § 3º, IV): 5% do salário mínimo.
- Autônomo que presta serviço a empresa: a empresa paga 20% (art. 22, III, sem teto) e desconta
  a parte dele (Lei 10.666, art. 4º); ele abate 45% do que a empresa pagou, até 9% (art. 30, § 4º). -/

def autonomo (r : Rat) : Rat := 20/100 * ateTeto r

def simplificado : Rat := 11/100 * minimo

def mei : Rat := 5/100 * minimo

/-- Quanto o autônomo abate: 45% do que a empresa pagou, no máximo 9% da base. -/
def abatimento (pagoPelaEmpresa base : Rat) : Rat :=
  if 45/100 * pagoPelaEmpresa ≤ 9/100 * base then 45/100 * pagoPelaEmpresa else 9/100 * base

/-- A parte do autônomo quando presta serviço a uma empresa. -/
def autonomoParaEmpresa (r : Rat) : Rat :=
  autonomo r - abatimento (20/100 * r) (ateTeto r)

/-- Com a empresa pagando 20%, o abatimento é sempre 9%: o autônomo paga 11% (até o teto). -/
theorem autonomo_paga_11 (r : Rat) : autonomoParaEmpresa r = 11/100 * ateTeto r := by
  simp only [autonomoParaEmpresa, autonomo, abatimento, ateTeto, teto]
  repeat' split
  all_goals grind

theorem valores_fixos :
    simplificado = 17831/100 ∧ mei = 8105/100 ∧ autonomo teto = 169511/100 := by
  native_decide

/-- Para quem ganha pelo menos um salário mínimo, o MEI paga menos que o plano simplificado, que
paga menos ou igual ao autônomo comum. -/
theorem mei_menor (r : Rat) (hr : minimo ≤ r) : mei < simplificado ∧ simplificado ≤ autonomo r := by
  have h2 : minimo ≤ ateTeto r := by
    unfold ateTeto
    split
    · exact hr
    · native_decide
  constructor
  · native_decide
  · simp only [simplificado, autonomo]
    have := Rat.mul_nonneg (show (0 : Rat) ≤ 9/100 by native_decide) (show 0 ≤ minimo by native_decide)
    grind

/-! ## 6. O mesmo trabalho de R$ 3.000 por mês, em quatro formatos

Empresa com RAT de 2% e FAP 1, sem terceiros. Quanto vai ao INSS, quanto custa a quem paga e
quanto fica com quem trabalha (antes do imposto de renda):

| formato                         | INSS do trabalhador | INSS de quem paga | custo   | fica      |
|---------------------------------|---------------------|-------------------|---------|-----------|
| CLT                             | 248,60              | 660               | 3.660   | 2.751,40  |
| autônomo para empresa           | 330                 | 600               | 3.600   | 2.670     |
| autônomo para pessoa física     | 600                 | 0                 | 3.000   | 2.400     |
| autônomo no plano simplificado  | 178,31              | 0                 | 3.000   | 2.821,69  |
| MEI                             | 81,05               | 0                 | 3.000   | 2.918,95  |
-/

theorem comparacao_3000 :
    let e : Empresa := ⟨2/100, 1, 0⟩
    (3000 - empregado 3000 = 27514002/10000 ∧ patronal e 3000 + empregado 3000 = 9085998/10000) ∧
      (autonomoParaEmpresa 3000 = 330 ∧ 20/100 * 3000 + autonomoParaEmpresa 3000 = 930) ∧
      (3000 - autonomo 3000 = 2400) ∧
      (3000 - simplificado = 282169/100) ∧
      (3000 - mei = 291895/100) := by
  native_decide

/-- O INSS total do MEI é fixo: não importa se fatura R$ 2 mil ou R$ 6 mil por mês, paga R$ 81,05.
Na CLT, o total (empresa + empregado) cresce com o salário: de R$ 2.000 para R$ 6.000 ele sobe
R$ 1.365,83 (com RAT de 2% e FAP 1). -/
theorem mei_fixo_clt_cresce :
    let e : Empresa := ⟨2/100, 1, 0⟩
    (patronal e 6000 + empregado 6000) - (patronal e 2000 + empregado 2000) = 13658294/10000 := by
  native_decide

end Inss
