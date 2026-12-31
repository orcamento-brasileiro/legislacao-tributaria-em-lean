import Legislacao.Patrimonio
import Legislacao.Rpps
import Legislacao.Minimos

/-!
# Paraná: ICMS, IPVA, ITCMD, previdência dos servidores, gasto e dívida

Textos lidos em 15/12/2026 (lista completa, com links, em `estados/PR.md`), todos no portal
Legislação do Estado do Paraná (Casa Civil), versão consolidada com o texto revogado riscado:

- **ICMS:** Lei 11.580/1996, art. 14 (alíquotas), § 9º (consumidor final) e art. 14-A (fundo de
  combate à pobreza, criado pela Lei 18.573/2015). Última mudança lida: Lei 22.962, de 18/12/2025
  (tilápia importada).
- **IPVA:** Lei 14.260/2003, arts. 4º, 14 e 15. A alíquota de 1,9% vem da Lei 22.645, de 23/9/2025.
- **ITCMD:** Lei 18.573/2015, arts. 11 e 22 (a Lei 8.927/1988 foi toda revogada).
- **Previdência:** Lei 12.398/1998 (a tabela antiga de 10% e 14% foi revogada pela Lei 17.435/2012)
  e o que o governo publicou sobre a reforma de 2019 (Agência Estadual de Notícias). A lei nova e a
  Emenda 45/2019 à Constituição do Estado não foram lidas no texto oficial: o portal bloqueou o
  acesso depois de algumas buscas.
- **Gasto e dívida:** RGF e RREO de 2025 no Siconfi.

A UPF/PR de 2026 não foi achada em texto oficial; por isso as contas que dependem dela usam um
valor `u` qualquer e dão o resultado em UPF.
-/

namespace Estados.PR

/-! ## 1. ICMS -/

/-- Alíquota geral (Lei 11.580, art. 14, VIII): 19,5% desde 2024 (Lei 21.850/2023), que vale
também para comunicação. -/
def geral : Rat := 195 / 1000

inductive Produto where
  | demais
  | comunicacao
  | energia            -- exceto rural
  | energiaRural
  | gasolina           -- e álcool anidro
  | diesel
  | etanolHidratado
  | alimentoNatural    -- hortifrúti, carne, peixe fresco, leite, ovos (art. 14, II, g)
  | carroNovo          -- com substituição tributária
  | refrigerante
  | perfume
  | arma
  | cerveja            -- e chope, cachaça, destilados (NCM 22.03, 22.05, 22.06, 22.08)
  | vinho              -- NCM 22.04
  | cigarro            -- fumo manufaturado (NCM 24.02 e 24.03)
  | aguaMineral
  | joia
  | tilapiaImportada
  deriving DecidableEq, Repr

/-- Alíquota do caput do art. 14 (operação entre empresas, ou de quem não está no § 9º). -/
def aliquota : Produto → Rat
  | .demais | .comunicacao | .vinho | .aguaMineral | .joia => 195 / 1000
  | .energia => 19 / 100
  | .energiaRural | .gasolina => 18 / 100
  | .diesel | .etanolHidratado | .alimentoNatural | .carroNovo => 12 / 100
  | .refrigerante => 20 / 100
  | .perfume | .arma => 25 / 100
  | .cerveja | .cigarro => 29 / 100
  | .tilapiaImportada => 22 / 100

/-- Os produtos essenciais da LC 194/2022 (combustível, energia, comunicação). -/
def essencial : Produto → Bool
  | .comunicacao | .energia | .energiaRural | .gasolina | .diesel | .etanolHidratado => true
  | _ => false

/-- **A lei paranaense já respeita a LC 194 e o STF (Tema 745):** nenhum produto essencial paga mais
que a alíquota geral. (Até 2023 a lei cobrava 27% de energia e comunicação para o consumidor
final; o STF derrubou na ADI 7110, com efeito a partir de 2024, e a Lei 21.308/2022 tirou o
adicional do fundo desses itens.) -/
theorem lei_respeita_lc194 : ∀ p, essencial p = true → aliquota p ≤ geral := by
  intro p; cases p <;> native_decide

/-! ### Venda ao consumidor final: § 9º mais o fundo de pobreza (art. 14-A)

Para nove grupos de produtos, a venda ao consumidor final usa uma alíquota menor (§ 9º) mais
2 pontos do Fundo Estadual de Combate à Pobreza (art. 14-A). O ADCT, art. 82, § 1º, deixa os
estados cobrarem esse adicional "sobre os produtos e serviços supérfluos", e esses 2 pontos não
são repartidos com as cidades. -/

/-- Alíquota do § 9º (sem o fundo). `none` = produto fora do § 9º. -/
def paragrafo9 : Produto → Option Rat
  | .aguaMineral | .vinho | .joia => some (175 / 1000)   -- incisos I e II
  | .cerveja | .cigarro => some (27 / 100)                -- incisos III e IV
  | .perfume => some (23 / 100)                           -- inciso VI
  | .refrigerante => some (18 / 100)                      -- inciso VII
  | .carroNovo => some (10 / 100)                         -- inciso IX
  | _ => none

def fundo : Rat := 2 / 100

/-- Alíquota total na venda ao consumidor final. -/
def consumidorFinal (p : Produto) : Rat :=
  match paragrafo9 p with
  | some a => a + fundo
  | none => aliquota p

/-- **O § 9º mais o fundo dá exatamente a alíquota do caput.** O consumidor paga o mesmo; o que
muda é que 2 pontos vão para o fundo e não para o caixa geral (nem para as cidades). -/
theorem fundo_fecha : ∀ p, consumidorFinal p = aliquota p := by
  intro p; cases p <;> native_decide

/-- Parte das cidades (CF, art. 158, IV: 25%), sem o fundo (ADCT, art. 82, § 1º). -/
def cotaCidades (p : Produto) (valor : Rat) : Rat :=
  match paragrafo9 p with
  | some a => 25 / 100 * (a * valor)
  | none => 25 / 100 * (aliquota p * valor)

/-- Em R$ 100 de cerveja vendida ao consumidor, o ICMS é R$ 29; R$ 2 vão ao fundo e as cidades
ficam com R$ 6,75 (e não com R$ 7,25). -/
theorem cerveja_cem_reais :
    consumidorFinal .cerveja * 100 = 29 ∧ fundo * 100 = 2 ∧ cotaCidades .cerveja 100 = 675 / 100 := by
  native_decide

/-- **Vinho paga 19,5% e cerveja 29%.** O inciso V do art. 14 (29%) lista as bebidas alcoólicas
pelas posições 22.03, 22.05, 22.06 e 22.08 e deixa de fora a 22.04 (vinho), que cai na geral; e o
§ 9º, I (Lei 21.850/2023), põe o vinho junto com a água mineral, a 17,5% mais o fundo. -/
theorem vinho_e_cerveja :
    consumidorFinal .vinho * 100 = 195 / 10 ∧ consumidorFinal .cerveja * 100 = 29 := by
  native_decide

/-- **Cigarro: duas alíquotas no mesmo parágrafo.** O § 9º, IV, dá 27% para "fumo e sucedâneos,
manufaturados (NCM 24.02 e 24.03)"; o § 9º, VIII (Lei 21.850/2023), dá 17,5% para "produtos de
tabacaria (NCM 24.01 a 24.99)", faixa que contém o 24.02 e o 24.03. Pela regra do mais específico
(nossa leitura), vale 27% + 2; pela letra do inciso VIII, 17,5% + 2. Em R$ 10 de cigarro, a
diferença é R$ 0,95. -/
def cigarroPelaTabacaria : Rat := 175 / 1000 + fundo

theorem cigarro_duas_leituras :
    consumidorFinal .cigarro * 10 - cigarroPelaTabacaria * 10 = 95 / 100 := by native_decide

/-- **Tilápia:** a importada do exterior paga 22% (art. 14, IX, Lei 22.962/2025); a nacional em
estado natural ("peixes frescos, resfriados ou congelados", art. 14, II, g, 14), 12%. Em R$ 1.000
de tilápia, R$ 100 a mais só pela origem. -/
theorem tilapia :
    aliquota .tilapiaImportada * 1000 - aliquota .alimentoNatural * 1000 = 100 := by native_decide

/-! ## 2. IPVA (Lei 14.260/2003) -/

inductive Veiculo where
  | automovel          -- e moto acima de 170 cc
  | moto               -- moto, motoneta ou ciclomotor
  | eletrico
  | caminhaoOnibus     -- e veículo de aluguel e de carga
  | locadora           -- empresa com 10 ou mais veículos
  | gnv
  deriving DecidableEq, Repr

/-- Art. 4º: 1% (inciso I) para ônibus, caminhão, aluguel, locadora e GNV; 1,9% para os demais
(inciso II, Lei 22.645/2025; antes, 3,5%). O elétrico era isento só até 31/12/2023 e hoje paga
1,9%. -/
def aliquotaIpva : Veiculo → Rat
  | .caminhaoOnibus | .locadora | .gnv => 1 / 100
  | _ => 19 / 1000

/-- Art. 14: isentos a moto até 170 cc (inciso XVI, Lei 22.262/2024), o veículo "com mais de vinte
anos de fabricação" e, para veículo comprado em ano anterior, o imposto menor que 1 UPF/PR
(Lei 22.262/2024). `u` é a UPF/PR. -/
def ipva (u : Rat) (v : Veiculo) (cc idade : Nat) (anoAnterior : Bool) (valor : Rat) : Rat :=
  if v = .moto ∧ cc ≤ 170 then 0
  else if idade > 20 then 0
  else if anoAnterior ∧ aliquotaIpva v * valor < u then 0
  else aliquotaIpva v * valor

/-- **Um carro de R$ 100 mil pagava R$ 3.500 e passou a pagar R$ 1.900.** -/
theorem carro_cem_mil :
    35 / 1000 * (100000 : Rat) = 3500 ∧ ipva 150 .automovel 0 3 true 100000 = 1900 := by
  native_decide

/-- **Degrau das 170 cilindradas:** duas motos de R$ 15 mil, uma de 170 cc e outra de 171 cc: a
primeira não paga nada, a segunda R$ 285. -/
theorem degrau_170cc :
    ipva 150 .moto 170 2 true 15000 = 0 ∧ ipva 150 .moto 171 2 true 15000 = 285 := by
  native_decide

/-- **Degrau de 1 UPF:** quem devia um pouco menos que 1 UPF não paga nada; quem deve 1 UPF paga
tudo. Vale para qualquer UPF. -/
theorem degrau_uma_upf (u valor : Rat) :
    (19 / 1000 * valor < u → ipva u .automovel 0 5 true valor = 0) ∧
    (u ≤ 19 / 1000 * valor → ipva u .automovel 0 5 true valor ≥ u) := by
  simp only [ipva, aliquotaIpva]
  constructor <;> intro h <;> repeat' split
  all_goals first | rfl | grind

/-- **"Mais de vinte anos" × "20 anos ou mais":** a lei paranaense isenta só depois dos 20 anos; a
EC 137/2025 (CF, art. 155, § 6º, III, e) diz "20 anos ou mais". Um carro de R$ 15 mil com 20 anos
exatos paga R$ 285 pela lei estadual e nada pela Constituição. -/
theorem vinte_anos_exatos :
    ipva 150 .automovel 0 20 true 15000 = 285 ∧ ipva 150 .automovel 0 21 true 15000 = 0 := by
  native_decide

/-! ## 3. ITCMD (Lei 18.573/2015, art. 22): 4% sobre tudo -/

/-- "A alíquota do ITCMD é de 4% (quatro por cento) para qualquer transmissão." -/
def itcmd (b : Rat) : Rat := 4 / 100 * b

/-- É a mesma regra de São Paulo, já formalizada em `Patrimonio.itcmdSP`. -/
theorem igual_sp : itcmd = Patrimonio.itcmdSP := rfl

/-- **Não é progressivo.** Dividir uma herança em `n` pedaços não muda o imposto total, e a
alíquota média é sempre 4%: R$ 100 mil e R$ 100 milhões pagam a mesma proporção. A EC 132/2023
(CF, art. 155, § 1º, VI) e a LC 227/2026 (art. 156, § 2º) mandam que seja progressivo; a lei do
Paraná não foi mudada (texto consolidado até a Lei 23.536, de 25/11/2026). -/
theorem nao_progressivo (b : Rat) (n : Nat) (hn : 0 < n) : n * itcmd (b / n) = itcmd b := by
  rw [igual_sp]; exact Patrimonio.sp_nao_progressivo b n hn

theorem media_constante :
    itcmd 100000 / 100000 = 4 / 100 ∧ itcmd 100000000 / 100000000 = 4 / 100 := by native_decide

/-- Isenção do imóvel urbano de moradia de até 2.600 UPF/PR (art. 11). Passou disso, paga 4% do
valor inteiro: o degrau é de 104 UPF. -/
def itcmdMoradia (u valor : Rat) : Rat := if valor ≤ 2600 * u then 0 else itcmd valor

theorem degrau_moradia (u : Rat) :
    itcmdMoradia u (2600 * u) = 0 ∧ itcmdMoradia u (2600 * u + 1) = 104 * u + 4 / 100 := by
  simp only [itcmdMoradia, itcmd]
  constructor
  · simp
  · split <;> grind

/-! ## 4. Previdência dos servidores civis -/

/-- **O órgão diz** (Agência Estadual de Notícias, abril de 2020): desde a reforma estadual de
dezembro de 2019, o servidor ativo paga 14% sobre tudo (alíquota única); o aposentado e o
pensionista, 14% sobre o que passa de **três salários mínimos**. -/
def ativo (s : Rat) : Rat := 14 / 100 * s

def aposentado (s : Rat) : Rat :=
  if s ≤ 3 * Inss.minimo then 0 else 14 / 100 * (s - 3 * Inss.minimo)

/-- Aposentado de R$ 5 mil: paga R$ 19,18 no Paraná; nada na União. Com R$ 10 mil, R$ 719,18 no
Paraná e R$ 221,05 na União. -/
theorem aposentados :
    aposentado 5000 = 1918 / 100 ∧ Rpps.aposentado 5000 = 0 ∧
    aposentado 10000 = 71918 / 100 ∧ Rpps.aposentado 10000 = 22104525 / 100000 := by
  native_decide

/-- **14% único × tabela da União.** A EC 103 (art. 9º, § 4º) proíbe o estado com déficit de
cobrar do servidor "alíquota inferior à da contribuição dos servidores da União". A União cobra
14% com reduções e aumentos por faixa. Quem ganha até R$ 21.245,97 paga mais no Paraná; quem
ganha mais, paga menos. No teto (R$ 46.366,19), R$ 1.061,45 a menos por mês. O Paraná cumpre: pela
Portaria MTP 1.467/2022, alíquota única de 14% basta (`Rpps.pisoDoEnte`). -/
theorem quem_paga_menos :
    let corte : Rat := 10622987 / 500
    ativo corte = Rpps.faixas corte ∧
    ativo 5000 - Rpps.faixas 5000 = 248107 / 1250 ∧
    Rpps.faixas Rpps.tetoConstitucional - ativo Rpps.tetoConstitucional = 10614459 / 10000 := by
  native_decide

/-- Acima do corte, o Paraná sempre cobra menos que a União. -/
theorem acima_do_corte_cobra_menos (s : Rat) (h : 10622987 / 500 < s) :
    ativo s < Rpps.faixas s := by
  simp only [ativo, Rpps.faixas, Rpps.fim5, Rpps.fim6, Rpps.fim7, Inss.faixas, Inss.teto,
    Inss.minimo, Inss.descontoMaximo, Inss.fim2, Inss.fim3] at *
  repeat' split
  all_goals grind

/-! ## 5. Gasto e dívida: a regra e os números de 2025 (Siconfi) -/

/-- Pessoal do Executivo (LRF, art. 20, II, c): 49% da receita corrente líquida; prudencial a
95% e alerta a 90%. -/
def situacaoExecutivo (d rcl : Rat) : Minimos.Situacao :=
  if d > 49 / 100 * rcl then .acima
  else if d > 95 / 100 * (49 / 100 * rcl) then .prudencial
  else if d > 90 / 100 * (49 / 100 * rcl) then .alerta
  else .dentro

/-- **RGF do 3º quadrimestre de 2025:** R$ 30,17 bilhões de pessoal sobre R$ 71,05 bilhões de
receita ajustada: 42,46%, dentro e abaixo do alerta (44,1%). -/
theorem executivo_2025_dentro :
    situacaoExecutivo (3017110360845 / 100) (7105280296307 / 100) = .dentro := by native_decide

/-- **Dívida líquida negativa:** a dívida bruta (R$ 27,33 bilhões, 38,46% da receita) é menor que o
dinheiro em caixa e haveres (R$ 30,82 bilhões). O limite do Senado (2 vezes a receita) é
R$ 142,12 bilhões. -/
theorem divida_2025 :
    let dc : Rat := 2732677334345 / 100
    let deducoes : Rat := 3082201079942 / 100
    let rcl : Rat := 7105969810807 / 100
    dc - deducoes = -(349523745597 / 100) ∧ dc < 2 * rcl ∧ 2 * rcl = 14211939621614 / 100 := by
  native_decide

/-- **Mas o déficit da previdência a longo prazo não entra na conta.** O passivo atuarial
informado no mesmo RGF é R$ 185,86 bilhões: mais que o limite inteiro da dívida (R$ 142,12
bilhões) e 2,6 vezes a receita. -/
theorem passivo_atuarial :
    let passivo : Rat := 18586086270987 / 100
    let rcl : Rat := 7105969810807 / 100
    passivo > 2 * rcl ∧ passivo > 26 / 10 * rcl := by native_decide

/-- Mínimos (RREO de 2025, Anexo 14): saúde 12,21% (mínimo 12%); educação 33,54%, acima dos 25%
da CF e dos 30% da Constituição do Estado (art. 185, segundo o que achamos; não lido no oficial). -/
theorem minimos_2025 :
    (1221 / 100 : Rat) ≥ 12 ∧ (3354 / 100 : Rat) ≥ 30 ∧ (3354 / 100 : Rat) ≥ 25 := by native_decide

/-- Folga na educação sobre os 30% estaduais: cerca de R$ 2,03 bilhões. -/
theorem folga_educacao_2025 :
    let f := (1923403668101 / 100 : Rat) * (1 - 30 / (3354 / 100))
    2030 * 10 ^ 6 < f ∧ f < 2031 * 10 ^ 6 := by native_decide

/-- **Resultado primário de 2025:** a LDO prometia superávit de R$ 2,03 bilhões; o RREO mostra
déficit de R$ 6,06 bilhões. Errou a meta em R$ 8,09 bilhões, gastando parte do caixa. -/
theorem primario_2025 :
    let prometido : Rat := 2028403948
    let apurado : Rat := -(606135739148 / 100)
    apurado - prometido < -8089 * 10 ^ 6 ∧ apurado - prometido > -8090 * 10 ^ 6 := by native_decide

end Estados.PR
