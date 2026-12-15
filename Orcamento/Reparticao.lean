/-!
# Quem fica com cada imposto: a repartição da Constituição (arts. 157 a 159 e 212-A)

Valores em qualquer unidade (no `Confere2025`, R$ bilhões). Texto: Constituição compilada do
Planalto, na cópia de github.com/ctresb/leis (obtida em 20/10/2026), redação atual.

Fica de fora, por enquanto: a CIDE (159, III), o imposto seletivo e o IBS da reforma
(ainda não cobrados em 2025), os royalties (lei, não Constituição) e a regra de cada cidade
dentro do estado (o FPM por cidade está em docs/prototipo-lean-fpm).
-/

namespace Reparticao

/-- O que a União arrecada. `ir` já sem o IR que estados e prefeituras descontam dos próprios
servidores: esse é deles desde o início (157, I; 158, I) e não entra na conta (159, § 1º). -/
structure Uniao where
  ir : Rat
  ipi : Rat
  itr : Rat
  outros : Rat      -- tudo o que a União não reparte (Cofins, INSS, CSLL, IOF…)

/-- O que cada estado arrecada (com o DF fazendo papel de estado). -/
structure Estados where
  icms : Rat
  ipva : Rat
  itcmd : Rat
  irServidores : Rat  -- 157, I
  outros : Rat

/-- O que as prefeituras arrecadam. -/
structure Prefeituras where
  iss : Rat
  iptu : Rat
  itbi : Rat
  irServidores : Rat  -- 158, I
  outros : Rat

/-- Base do art. 159, I: imposto de renda e IPI. -/
def base (u : Uniao) : Rat := u.ir + u.ipi

-- art. 159, I: metade da base, em seis pedaços
def fpe (u : Uniao) : Rat := 215 / 1000 * base u              -- a
def fpmRegular (u : Uniao) : Rat := 225 / 1000 * base u       -- b
def fundosRegionais (u : Uniao) : Rat := 3 / 100 * base u     -- c (FNO, FNE, FCO)
def fpmExtras (u : Uniao) : Rat := 3 / 100 * base u           -- d, e, f (dezembro, julho, setembro)
def fpm (u : Uniao) : Rat := fpmRegular u + fpmExtras u
-- art. 159, II e § 3º: 10% do IPI aos estados exportadores; um quarto disso às cidades
def ipiExportacao (u : Uniao) : Rat := 1 / 10 * u.ipi
def ipiExportacaoCidades (u : Uniao) : Rat := 1 / 4 * ipiExportacao u
-- art. 158, II: metade do ITR (sem contar as cidades que fiscalizam e ficam com tudo)
def itrCidades (u : Uniao) : Rat := 1 / 2 * u.itr
-- art. 158, III e IV
def cotaIpva (e : Estados) : Rat := 1 / 2 * e.ipva
def cotaIcms (e : Estados) : Rat := 1 / 4 * e.icms

/-- As seis alíneas do inciso I somam exatamente a metade prometida no caput. -/
theorem alineas_somam_metade (u : Uniao) :
    fpe u + fpm u + fundosRegionais u = base u / 2 := by
  simp only [fpe, fpm, fpmRegular, fpmExtras, fundosRegionais]; grind

/-- Do IR a União fica com metade; do IPI, com 40%. -/
theorem uniao_fica_com (u : Uniao) :
    base u - (fpe u + fpm u + fundosRegionais u + ipiExportacao u) = u.ir / 2 + 2 / 5 * u.ipi := by
  simp only [base, fpe, fpm, fpmRegular, fpmExtras, fundosRegionais, ipiExportacao]; grind

/-! ## Com quem fica o dinheiro no fim (antes do Fundeb) -/

def ficaUniao (u : Uniao) : Rat :=
  u.ir + u.ipi + u.itr + u.outros
    - (fpe u + fpm u + fundosRegionais u + ipiExportacao u + itrCidades u)

def ficaEstados (u : Uniao) (e : Estados) : Rat :=
  e.icms + e.ipva + e.itcmd + e.irServidores + e.outros + fpe u + ipiExportacao u
    - (cotaIcms e + cotaIpva e + ipiExportacaoCidades u)

def ficaPrefeituras (u : Uniao) (e : Estados) (p : Prefeituras) : Rat :=
  p.iss + p.iptu + p.itbi + p.irServidores + p.outros
    + fpm u + itrCidades u + cotaIcms e + cotaIpva e + ipiExportacaoCidades u

def arrecadado (u : Uniao) (e : Estados) (p : Prefeituras) : Rat :=
  (u.ir + u.ipi + u.itr + u.outros) + (e.icms + e.ipva + e.itcmd + e.irServidores + e.outros)
    + (p.iss + p.iptu + p.itbi + p.irServidores + p.outros)

/-- Nada some e nada aparece: o que fica com cada governo, mais os fundos regionais, é exatamente o
que se arrecadou. É a regra que a página /impostos confere com os dados (e o mesmo teste que
`caminho_impostos.conferir` faz em Python, agora para quaisquer números). -/
theorem nada_some (u : Uniao) (e : Estados) (p : Prefeituras) :
    ficaUniao u + ficaEstados u e + ficaPrefeituras u e p + fundosRegionais u
      = arrecadado u e p := by
  simp only [ficaUniao, ficaEstados, ficaPrefeituras, arrecadado]; grind

/-! ## Fundeb (art. 212-A, II, c): 20% de uma lista fechada

A lista cita as alíneas "a" e "b" do art. 159, I (FPE e FPM regular), mas não as alíneas "d", "e"
e "f". As três parcelas extras de 1% do FPM não pagam Fundeb. -/

def fundebDoFpm (u : Uniao) : Rat := 1 / 5 * fpmRegular u

/-- O FPM regular, já sem o Fundeb, é 18% da base. -/
theorem fpm_regular_liquido (u : Uniao) : fpmRegular u - fundebDoFpm u = 18 / 100 * base u := by
  simp only [fpmRegular, fundebDoFpm]; grind

/-- O FPM regular sem o Fundeb é 12/17 (70,6%) do FPM inteiro, em qualquer cidade e qualquer
ano, desde que a base não seja zero. É a razão de 0,71, igual em todas as cidades, que
docs/conciliacao-federal.md encontrou entre o Portal da Transparência e o FPM que as prefeituras
declaram. Lá estava como hipótese; a Constituição fecha a conta. -/
theorem portal_mostra_12_17 (u : Uniao) (h : base u ≠ 0) :
    (fpmRegular u - fundebDoFpm u) / fpm u = 12 / 17 := by
  simp only [fpm, fpmRegular, fpmExtras, fundebDoFpm]
  grind

/-- Contra o FPM que a cidade declara sem o Fundeb, a mesma razão é 6/7 (85,7%). -/
theorem portal_contra_liquido (u : Uniao) (h : base u ≠ 0) :
    (fpmRegular u - fundebDoFpm u) / (fpm u - fundebDoFpm u) = 6 / 7 := by
  simp only [fpm, fpmRegular, fpmExtras, fundebDoFpm]
  grind

/-- O Fundeb que sai das cidades (art. 212-A, II, c: FPM regular, ITR, cotas do ICMS, do IPVA e
do IPI-exportação). -/
def fundebPrefeituras (u : Uniao) (e : Estados) : Rat :=
  1 / 5 * (fpmRegular u + itrCidades u + cotaIcms e + cotaIpva e + ipiExportacaoCidades u)

/-- O Fundeb que sai dos estados: ICMS, IPVA e ITCMD que ficam com o estado, FPE e o IPI-exportação
que fica com o estado. -/
def fundebEstados (u : Uniao) (e : Estados) : Rat :=
  1 / 5 * (e.icms - cotaIcms e + e.ipva - cotaIpva e + e.itcmd + fpe u
    + ipiExportacao u - ipiExportacaoCidades u)

/-- O fundo de cada estado é 20% da cesta inteira, não importa quem arrecadou: ICMS, IPVA e
IPI-exportação contam uma vez só, somando o lado do estado e o das cidades. -/
theorem fundeb_cesta (u : Uniao) (e : Estados) :
    fundebEstados u e + fundebPrefeituras u e
      = 1 / 5 * (e.icms + e.ipva + e.itcmd + fpe u + fpmRegular u + ipiExportacao u + itrCidades u) := by
  simp only [fundebEstados, fundebPrefeituras, cotaIcms, cotaIpva, ipiExportacaoCidades]; grind

/-- A União completa com pelo menos 23% do que estados e cidades põem (212-A, V). -/
def complementacaoMinima (u : Uniao) (e : Estados) : Rat :=
  23 / 100 * (fundebEstados u e + fundebPrefeituras u e)

end Reparticao
