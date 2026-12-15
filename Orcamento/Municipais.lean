/-!
# Os impostos das prefeituras: ISS, IPTU, ITBI, taxas e COSIP

Textos lidos em 15/12/2026 (Planalto, salvo indicação):

- Constituição: art. 145, II e § 2º (taxas); art. 149-A (COSIP); art. 156, I a III, §§ 1º a 3º
  (IPTU, ITBI e ISS); art. 182, § 4º (IPTU progressivo no tempo); ADCT arts. 88, 128 e 129.
- LC 116/2003 (ISS), com as mudanças das LCs 157/2016, 175/2020, 183/2021, 214/2025 e 218/2025:
  arts. 3º (local), 4º, 7º (base), 8º (máximo de 5%), 8º-A (mínimo de 2%) e 8º-B (transição).
- Decreto-Lei 406/1968, art. 9º, §§ 1º e 3º (ISS fixo); LC 116, art. 10 (não revogou o art. 9º).
- Lei 10.257/2001 (Estatuto da Cidade), art. 7º.
- CTN (Lei 5.172/1966), arts. 32 a 42 e 82-A, já com a LC 227/2026 (ITBI: valor de mercado à vista);
  Mensagem de veto 36/2026 (o art. 35-A, ITBI pago na escritura com desconto, foi vetado).
- Tribunais (sites oficiais): STJ Tema 1113; STF Tema 1124 (notícias do STF de 17/02/2021 e
  31/08/2022); STF ADPF 499 e ADIs 5835 e 5862 (notícia do STF de 09/06/2023); Súmulas
  Vinculantes 19, 29 e 41 (caderno oficial do STF).
- São Paulo (Câmara Municipal, textos publicados): Lei 13.250/2001 (como o IPTU usa as faixas),
  Lei 15.889/2013, arts. 3º a 5º (as tabelas de faixas), Lei 18.330/2025, arts. 2º a 4º
  (isenção e desconto de 2026); página "Entenda o Cálculo do IPTU" da Secretaria da Fazenda.

Os valores em reais que não vêm de lei estão marcados como "exemplo".
-/

namespace Municipais

/-- Parte positiva: `pos x = max 0 x`. -/
def pos (x : Rat) : Rat := if x ≤ 0 then 0 else x

/-- O menor de dois números. -/
def menor (a b : Rat) : Rat := if a ≤ b then a else b

/-- O maior de dois números. -/
def maior (a b : Rat) : Rat := if a ≤ b then b else a

/-! # 1. ISS (imposto sobre serviços) -/

/-- Um subitem da lista anexa à LC 116: `(7, 2)` é o 7.02 (construção civil). -/
abbrev Subitem := Nat × Nat

/-- LC 116, art. 8º-A: alíquota mínima de 2%. -/
def aliqMinima : Rat := 2 / 100

/-- LC 116, art. 8º, II: alíquota máxima de 5%. -/
def aliqMaxima : Rat := 5 / 100

/-- Art. 8º-A, § 1º: só três subitens podem ficar abaixo do mínimo: 7.02 e 7.05 (obras) e
16.01 (transporte coletivo municipal). -/
def excecaoDoMinimo (s : Subitem) : Bool :=
  s == (7, 2) || s == (7, 5) || s == (16, 1)

/-- A carga de verdade: a alíquota vezes a parte do preço que entra na base. Uma cidade pode
cobrar 2% sobre só 60% do preço: a carga é 1,2%. -/
def carga (aliq parteDaBase : Rat) : Rat := aliq * parteDaBase

/-- O § 1º do art. 8º-A proíbe chegar abaixo de 2% "direta ou indiretamente", inclusive "de
redução de base de cálculo". -/
def respeitaMinimo (s : Subitem) (aliq parteDaBase : Rat) : Bool :=
  excecaoDoMinimo s || decide (aliqMinima ≤ carga aliq parteDaBase)

/-- Assessoria (17.01) a 2% sobre 60% do preço fura o mínimo; a 5% sobre 40%, não (carga de 2%).
Uma obra (7.02) pode ficar abaixo. -/
theorem reducao_de_base_conta :
    respeitaMinimo (17, 1) (2 / 100) (6 / 10) = false ∧
      respeitaMinimo (17, 1) (5 / 100) (4 / 10) = true ∧
      respeitaMinimo (7, 2) (2 / 100) (6 / 10) = true := by
  native_decide

/-- ADCT art. 88 (regra provisória de 2002): mínimo de 2%, menos nos itens 32, 33 e 34 da lista
do DL 406 (construção civil, demolição e reparação de edifícios). Ela valia "enquanto lei
complementar não disciplinar"; a LC 157/2016 disciplinou. Na lista da LC 116 esses itens são, na
nossa leitura, 7.02, 7.04 e 7.05. -/
def excecaoADCT88 (s : Subitem) : Bool :=
  s == (7, 2) || s == (7, 4) || s == (7, 5)

/-- As duas listas de exceções não são iguais: a demolição (7.04) saiu e o transporte coletivo
(16.01) entrou. -/
theorem excecoes_mudaram :
    excecaoADCT88 (7, 4) = true ∧ excecaoDoMinimo (7, 4) = false ∧
      excecaoADCT88 (16, 1) = false ∧ excecaoDoMinimo (16, 1) = true := by
  native_decide

/-! ## Onde o ISS é pago (LC 116, art. 3º) -/

/-- Três respostas possíveis para "qual cidade cobra". -/
inductive Regra where
  /-- Regra geral: a cidade do estabelecimento de quem presta (ou do domicílio, se não houver). -/
  | estabelecimento
  /-- Onde o serviço acontece: a obra, o bem guardado, o show, o transporte, o porto. -/
  | execucao
  /-- A cidade de quem contrata. -/
  | tomador
  deriving DecidableEq, Repr

/-- Incisos II a XVIII, XXI: subitens cobrados onde o serviço acontece. -/
def execucaoSubitens : List Subitem :=
  [(3, 5), (7, 2), (7, 19), (14, 14), (7, 4), (7, 5), (7, 9), (7, 10), (7, 11), (7, 12),
   (7, 16), (7, 17), (7, 18), (11, 1), (11, 2), (11, 4), (17, 10)]

/-- Incisos XVIII (item 12, menos 12.13), XIX (item 16) e XXII (item 20): itens inteiros. -/
def execucaoItens : List Nat := [12, 16, 20]

/-- Inciso XX (17.05, mão de obra) e incisos XXIII a XXV (planos de saúde 4.22 e 4.23, planos
veterinários 5.09, cartões e fundos 15.01, leasing 15.09): cidade de quem contrata. -/
def tomadorSubitens : List Subitem := [(17, 5), (4, 22), (4, 23), (5, 9), (15, 1), (15, 9)]

/-- O que o STF derrubou em 2023 (ADPF 499, ADIs 5835 e 5862), na nossa leitura: os incisos
XXIII a XXV inteiros. O texto do Planalto ainda os mostra. -/
def derrubadosSTF : List Subitem := [(4, 22), (4, 23), (5, 9), (15, 1), (15, 9)]

/-- A regra como está escrita no Planalto. -/
def regraTexto (s : Subitem) : Regra :=
  if execucaoSubitens.contains s || (execucaoItens.contains s.1 && s != (12, 13)) then .execucao
  else if tomadorSubitens.contains s then .tomador
  else .estabelecimento

/-- A regra depois da decisão do STF: os cinco subitens voltam à regra geral. -/
def regraSTF (s : Subitem) : Regra :=
  if derrubadosSTF.contains s then .estabelecimento else regraTexto s

/-- Uma prestação de serviço. As cidades são números. -/
structure Prestacao where
  subitem : Subitem
  /-- Cidade do estabelecimento de quem presta, se houver (art. 4º). -/
  estabelecimento : Option Nat
  domicilioPrestador : Nat
  /-- Onde o serviço acontece. -/
  ondeAcontece : Nat
  /-- Cidade de quem contrata. -/
  tomador : Nat
  /-- Serviço vindo do exterior (inciso I). -/
  vemDoExterior : Bool

/-- A cidade que cobraria, sem olhar o mínimo. -/
def cidadeNormal (regra : Subitem → Regra) (p : Prestacao) : Nat :=
  if p.vemDoExterior then p.tomador else
  match regra p.subitem with
  | .estabelecimento => p.estabelecimento.getD p.domicilioPrestador
  | .execucao => p.ondeAcontece
  | .tomador => p.tomador

/-- Art. 3º, § 4º: se a lei da cidade que cobraria fura o mínimo de 2%, o ISS vai para a cidade
de quem contrata. `cumpreMinimo c` diz se a lei da cidade `c` respeita o art. 8º-A. -/
def cidadeDoISS (regra : Subitem → Regra) (p : Prestacao) (cumpreMinimo : Nat → Bool) : Nat :=
  if cumpreMinimo (cidadeNormal regra p) then cidadeNormal regra p else p.tomador

/-- Uma obra (7.02) paga onde a obra está, não importa onde fica a construtora. -/
theorem obra_paga_onde_acontece (p : Prestacao) (cm : Nat → Bool) (hs : p.subitem = (7, 2))
    (he : p.vemDoExterior = false) (hc : cm p.ondeAcontece = true) :
    cidadeDoISS regraTexto p cm = p.ondeAcontece := by
  simp [cidadeDoISS, cidadeNormal, regraTexto, hs, he, hc, execucaoSubitens]

/-- A cidade "paraíso fiscal" perde o imposto: se a lei dela fura o mínimo, o ISS de um serviço
comum vai para a cidade de quem contrata. -/
theorem quem_fura_o_minimo_perde (p : Prestacao) (cm : Nat → Bool) (c : Nat)
    (hr : regraTexto p.subitem = .estabelecimento) (he : p.vemDoExterior = false)
    (hest : p.estabelecimento = some c) (hc : cm c = false) :
    cidadeDoISS regraTexto p cm = p.tomador := by
  simp [cidadeDoISS, cidadeNormal, hr, he, hest, hc]

/-- Sem estabelecimento, vale o domicílio de quem presta. -/
theorem sem_estabelecimento_vale_domicilio (p : Prestacao) (cm : Nat → Bool)
    (hr : regraTexto p.subitem = .estabelecimento) (he : p.vemDoExterior = false)
    (hest : p.estabelecimento = none) (hc : cm p.domicilioPrestador = true) :
    cidadeDoISS regraTexto p cm = p.domicilioPrestador := by
  simp [cidadeDoISS, cidadeNormal, hr, he, hest, hc]

/-- Serviço vindo do exterior: sempre a cidade de quem contrata. -/
theorem exterior_vai_ao_tomador (p : Prestacao) (cm : Nat → Bool) (regra : Subitem → Regra)
    (he : p.vemDoExterior = true) : cidadeDoISS regra p cm = p.tomador := by
  simp [cidadeDoISS, cidadeNormal, he]

/-- O STF só mexeu nos cinco subitens: para todos os outros, as duas regras dão o mesmo. -/
theorem stf_so_muda_cinco (s : Subitem) (h : derrubadosSTF.contains s = false) :
    regraSTF s = regraTexto s := by
  unfold regraSTF
  rw [h]
  rfl

/-- Exemplo: plano de saúde (4.22) com sede na cidade 1 e cliente na cidade 2. Pelo texto do
Planalto o ISS iria para a cidade 2; depois do STF, fica na cidade 1. -/
def exPlano : Prestacao :=
  { subitem := (4, 22), estabelecimento := some 1, domicilioPrestador := 1,
    ondeAcontece := 2, tomador := 2, vemDoExterior := false }

theorem plano_de_saude_duas_leituras :
    cidadeDoISS regraTexto exPlano (fun _ => true) = 2 ∧
      cidadeDoISS regraSTF exPlano (fun _ => true) = 1 := by
  native_decide

/-- Arts. 3º, § 1º, e 7º, § 1º: aluguel de postes, cabos e dutos (3.04) cobra em cada cidade
pelo pedaço que passa nela. A base de cada cidade é o preço vezes a sua parte da extensão. -/
def baseRateada (preco : Rat) (extensoes : List Rat) : List Rat :=
  extensoes.map (fun e => preco * e / extensoes.sum)

/-- Exemplo: R$ 1 milhão por um duto de 100 km, 60 km na cidade A, 30 na B, 10 na C. As bases
somam o preço inteiro: nada fica de fora e nada é cobrado duas vezes. -/
theorem rateio_fecha :
    baseRateada 1000000 [60, 30, 10] = [600000, 300000, 100000] ∧
      (baseRateada 1000000 [60, 30, 10]).sum = 1000000 := by
  native_decide

/-! ## ISS fixo de autônomos e sociedades de profissionais (DL 406, art. 9º, §§ 1º e 3º) -/

/-- Como uma sociedade de profissionais (advogados, médicos, contadores...) paga o ISS. -/
inductive RegimeISS where
  /-- § 3º: um valor fixo por profissional que trabalha em nome da sociedade. -/
  | fixoPorProfissional
  /-- Regra geral (LC 116, art. 7º): alíquota sobre o preço. -/
  | sobreOPreco
  deriving DecidableEq, Repr

/-- O ISS do ano. `valorFixo` vem da lei de cada cidade. -/
def issSociedade (r : RegimeISS) (valorFixo : Rat) (profissionais : Nat)
    (aliq faturamento : Rat) : Rat :=
  match r with
  | .fixoPorProfissional => valorFixo * profissionais
  | .sobreOPreco => aliq * faturamento

/-- No regime fixo, faturar mais não muda o imposto. -/
theorem fixo_nao_depende_do_faturamento (v a f1 f2 : Rat) (n : Nat) :
    issSociedade .fixoPorProfissional v n a f1 = issSociedade .fixoPorProfissional v n a f2 := by
  rfl

/-- Exemplo (valores de exemplo): 3 sócios a R$ 1.000 por ano cada, faturando R$ 600 mil. No fixo
pagam R$ 3.000 (0,5% do faturamento); a 5% sobre o preço, R$ 30.000. A carga do fixo fica abaixo
de 2%, que é o mínimo do art. 8º-A para quem paga sobre o preço. -/
theorem exemplo_fixo :
    issSociedade .fixoPorProfissional 1000 3 (5 / 100) 600000 = 3000 ∧
      issSociedade .sobreOPreco 1000 3 (5 / 100) 600000 = 30000 ∧
      (3000 : Rat) / 600000 < aliqMinima := by
  native_decide

/-! ## A transição da reforma: o ISS acaba em 2033 (ADCT arts. 128 e 129; LC 116, art. 8º-B) -/

/-- ADCT art. 128: a fração da alíquota da lei da cidade que vale em cada ano. -/
def fracaoDoISS (ano : Nat) : Rat :=
  if ano ≤ 2028 then 1
  else if ano = 2029 then 9 / 10
  else if ano = 2030 then 8 / 10
  else if ano = 2031 then 7 / 10
  else if ano = 2032 then 6 / 10
  else 0

/-- LC 116, art. 8º-B: a redução, dita do outro jeito ("reduzidas em 10%..."). -/
def reducaoLC (ano : Nat) : Rat :=
  if ano = 2029 then 10 / 100
  else if ano = 2030 then 20 / 100
  else if ano = 2031 then 30 / 100
  else if ano = 2032 then 40 / 100
  else 0

/-- A Constituição e a LC dizem a mesma coisa de 2029 a 2032. -/
theorem cf_e_lc_batem :
    [2029, 2030, 2031, 2032].all (fun a => decide (fracaoDoISS a = 1 - reducaoLC a)) = true := by
  native_decide

/-- Na transição, quem cobra o mínimo de 2% passa a cobrar 1,8%, 1,6%, 1,4% e 1,2%: abaixo do
piso do art. 8º-A, que não foi mudado. -/
theorem minimo_cai_na_transicao :
    [2029, 2030, 2031, 2032].map (fun a => fracaoDoISS a * aliqMinima) =
        [18 / 1000, 16 / 1000, 14 / 1000, 12 / 1000] ∧
      fracaoDoISS 2032 * aliqMinima < aliqMinima := by
  native_decide

/-- O teto também cai: 5% vira 3% em 2032, e o ISS some em 2033. -/
theorem teto_na_transicao :
    fracaoDoISS 2032 * aliqMaxima = 3 / 100 ∧ fracaoDoISS 2033 * aliqMaxima = 0 := by
  native_decide

/-! # 2. IPTU -/

/-! ## Tabela por faixas: duas formas de usar a mesma tabela

Uma tabela é uma lista de pares (início da faixa, alíquota), em ordem, a primeira começando em 0.
Cada faixa vai de "acima de" seu início "até" o início da seguinte. -/

abbrev Tabela := List (Rat × Rat)

/-- Progressivo **por faixa**: cada pedaço do valor paga a alíquota da sua faixa (como o imposto
de renda). -/
def porFaixa : Tabela → Rat → Rat
  | [], _ => 0
  | [(l, a)], v => a * pos (v - l)
  | (l, a) :: (l2, a2) :: r, v => a * pos (menor v l2 - l) + porFaixa ((l2, a2) :: r) v

/-- A alíquota da faixa onde cai o valor inteiro ("até" inclui o limite). -/
def aliquotaDaFaixa : Tabela → Rat → Rat
  | [], _ => 0
  | [(_, a)], _ => a
  | (_, a) :: (l2, a2) :: r, v => if v ≤ l2 then a else aliquotaDaFaixa ((l2, a2) :: r) v

/-- **Alíquota única pelo valor total**: acha a faixa e cobra a alíquota dela sobre tudo. -/
def aliquotaUnica (t : Tabela) (v : Rat) : Rat := aliquotaDaFaixa t v * v

/-! ## São Paulo

Lei 6.989/1966, arts. 7º e 7º-A (redação da Lei 13.250/2001): o imposto predial residencial é
1% do valor venal, e "adiciona-se o desconto ou o acréscimo, calculados sobre a porção do valor
venal do imóvel compreendida em cada uma das faixas". As faixas atuais estão na Lei 15.889/2013,
arts. 3º a 5º. É progressivo por faixa. -/

/-- Lei 15.889/2013, art. 3º (predial residencial): −0,3%, −0,1%, +0,1%, +0,3%, +0,5%. -/
def ajustesResidencial : Tabela :=
  [(0, -3 / 1000), (150000, -1 / 1000), (300000, 1 / 1000), (600000, 3 / 1000),
   (1200000, 5 / 1000)]

/-- Arts. 4º e 5º (predial não residencial e territorial): −0,4%, −0,2%, 0, +0,2%, +0,4%. -/
def ajustesOutros : Tabela :=
  [(0, -4 / 1000), (150000, -2 / 1000), (300000, 0), (600000, 2 / 1000), (1200000, 4 / 1000)]

/-- O IPTU predial residencial de São Paulo, como a lei escreve. -/
def spResidencialLei (v : Rat) : Rat := 1 / 100 * v + porFaixa ajustesResidencial v

/-- O IPTU não residencial e o territorial (base de 1,5%), como a lei escreve. -/
def spOutrosLei (v : Rat) : Rat := 15 / 1000 * v + porFaixa ajustesOutros v

/-- A mesma coisa como alíquotas de cada faixa: 0,7%, 0,9%, 1,1%, 1,3% e 1,5%. -/
def tabelaResidencial : Tabela :=
  [(0, 7 / 1000), (150000, 9 / 1000), (300000, 11 / 1000), (600000, 13 / 1000),
   (1200000, 15 / 1000)]

/-- Não residencial e territorial: 1,1%, 1,3%, 1,5%, 1,7% e 1,9%. -/
def tabelaOutros : Tabela :=
  [(0, 11 / 1000), (150000, 13 / 1000), (300000, 15 / 1000), (600000, 17 / 1000),
   (1200000, 19 / 1000)]

/-- O residencial com "parcela a deduzir", como na tabela do imposto de renda. -/
def spResidencial (v : Rat) : Rat :=
  if v ≤ 150000 then 7 / 1000 * v
  else if v ≤ 300000 then 9 / 1000 * v - 300
  else if v ≤ 600000 then 11 / 1000 * v - 900
  else if v ≤ 1200000 then 13 / 1000 * v - 2100
  else 15 / 1000 * v - 4500

/-- O residencial se a cidade usasse alíquota única pelo valor total. -/
def spResidencialUnica (v : Rat) : Rat :=
  if v ≤ 150000 then 7 / 1000 * v
  else if v ≤ 300000 then 9 / 1000 * v
  else if v ≤ 600000 then 11 / 1000 * v
  else if v ≤ 1200000 then 13 / 1000 * v
  else 15 / 1000 * v

/-- As quatro formas batem, de R$ 500 em R$ 500, de zero a R$ 3 milhões (6.001 valores): a lei
(1% mais ajustes por faixa), a tabela por faixas, a parcela a deduzir; e a alíquota única genérica
com a versão de parcela zero. O não residencial também bate com a sua tabela. -/
theorem formas_batem :
    (List.range 6001).all (fun n =>
      let v : Rat := 500 * n
      decide (spResidencialLei v = spResidencial v) &&
        decide (porFaixa tabelaResidencial v = spResidencial v) &&
        decide (aliquotaUnica tabelaResidencial v = spResidencialUnica v) &&
        decide (spOutrosLei v = porFaixa tabelaOutros v)) = true := by
  native_decide

/-- Sem degrau: cada real a mais de valor venal aumenta o IPTU entre 0,7 e 1,5 centavo. Nunca
um salto. -/
theorem sem_degrau (v h : Rat) (h0 : 0 ≤ h) :
    7 / 1000 * h ≤ spResidencial (v + h) - spResidencial v ∧
      spResidencial (v + h) - spResidencial v ≤ 15 / 1000 * h := by
  simp only [spResidencial]
  repeat' split
  all_goals grind

/-- Por faixa nunca paga mais que alíquota única com a mesma tabela. -/
theorem por_faixa_nunca_paga_mais (v : Rat) : spResidencial v ≤ spResidencialUnica v := by
  simp only [spResidencial, spResidencialUnica]
  repeat' split
  all_goals grind

/-- Com alíquota única há degrau: um imóvel de R$ 150.001 pagaria R$ 300,01 a mais que um de
R$ 150.000. Por faixa, paga R$ 0,009 a mais. -/
theorem degrau_da_aliquota_unica :
    spResidencialUnica 150001 - spResidencialUnica 150000 = 300009 / 1000 ∧
      spResidencial 150001 - spResidencial 150000 = 9 / 1000 := by
  native_decide

/-- Exemplos: uma casa de R$ 500 mil paga R$ 4.600 (0,92%); uma de R$ 2 milhões, R$ 25.500
(1,275%), antes de isenções, descontos e trava. -/
theorem exemplos_sp :
    spResidencial 500000 = 4600 ∧ spResidencial 2000000 = 25500 := by
  native_decide

/-! ## Isenção e desconto de 2026 em São Paulo (Lei 18.330/2025, arts. 2º e 3º)

Imóvel residencial simples (padrões A, B ou C, tipos 1 ou 2), um por dono: isento até R$ 260 mil;
de R$ 260 mil a R$ 390 mil, desconto na base de R$ 780.000 − 2 × valor. Outros imóveis
construídos: isento até R$ 150 mil; de R$ 150 mil a R$ 225 mil, desconto de R$ 450.000 − 2 × valor.
-/

/-- A base depois da isenção e do desconto, residencial simples. -/
def baseSimples (v : Rat) : Rat :=
  if v ≤ 260000 then 0
  else if v < 390000 then v - (780000 - 2 * v)
  else v

/-- A base depois da isenção e do desconto, outros imóveis construídos. -/
def baseOutros (v : Rat) : Rat :=
  if v ≤ 150000 then 0
  else if v < 225000 then v - (450000 - 2 * v)
  else v

/-- Sem degrau nas pontas: a base é zero em R$ 260 mil e igual ao valor em R$ 390 mil, dos dois
lados. -/
theorem desconto_sem_degrau :
    baseSimples 260000 = 0 ∧ (3 * 260000 - 780000 : Rat) = 0 ∧
      baseSimples 390000 = 390000 ∧ (3 * 390000 - 780000 : Rat) = 390000 ∧
      baseOutros 150000 = 0 ∧ (3 * 150000 - 450000 : Rat) = 0 ∧
      baseOutros 225000 = 225000 := by
  native_decide

/-- Mas no meio do caminho cada real de valor venal vale três reais de base. -/
theorem desconto_triplica (v h : Rat) (h0 : 0 ≤ h) (h1 : 260000 < v) (h2 : v + h < 390000) :
    baseSimples (v + h) - baseSimples v = 3 * h := by
  simp only [baseSimples]
  repeat' split
  all_goals grind

/-- Por isso, entre R$ 360 mil e R$ 390 mil, cada R$ 100 a mais de valor venal aumentam o IPTU
em R$ 3,30. Numa mansão, cada R$ 100 a mais aumentam R$ 1,50. -/
theorem marginal_maior_na_saida_do_desconto (v h : Rat) (h0 : 0 ≤ h) (h1 : 360000 < v)
    (h2 : v + h < 390000) :
    spResidencial (baseSimples (v + h)) - spResidencial (baseSimples v) = 33 / 1000 * h := by
  simp only [baseSimples, spResidencial]
  repeat' split
  all_goals grind

theorem marginal_da_mansao (v h : Rat) (h0 : 0 ≤ h) (h1 : 1200000 < v) :
    spResidencial (baseSimples (v + h)) - spResidencial (baseSimples v) = 15 / 1000 * h := by
  simp only [baseSimples, spResidencial]
  repeat' split
  all_goals grind

/-- Exemplo: de R$ 260 mil (IPTU zero) a R$ 390 mil (R$ 3.390). -/
theorem saida_do_desconto :
    spResidencial (baseSimples 260000) = 0 ∧ spResidencial (baseSimples 390000) = 3390 := by
  native_decide

/-! ## IPTU progressivo no tempo (CF art. 182, § 4º, II; Estatuto da Cidade, art. 7º)

Para terreno vazio ou subutilizado que a lei do plano diretor mandou usar. Cada ano a alíquota
pode no máximo dobrar em relação à do ano anterior, até 15%, por cinco anos; depois fica na
máxima até o dono cumprir. Sem isenção nem anistia (§ 3º). -/

def tetoNoTempo : Rat := 15 / 100

/-- A sequência de alíquotas respeita o art. 7º, § 1º, partindo da alíquota de antes. -/
def respeitaArt7 : Rat → List Rat → Bool
  | _, [] => true
  | ant, a :: r => decide (a ≤ 2 * ant) && decide (a ≤ tetoNoTempo) && respeitaArt7 a r

/-- Partindo de 1%, o caminho mais rápido é 2%, 4%, 8% e 15%; 16% no quarto ano passaria do teto;
3% no primeiro ano passaria do dobro. -/
theorem caminho_mais_rapido :
    respeitaArt7 (1 / 100) [2 / 100, 4 / 100, 8 / 100, 15 / 100, 15 / 100] = true ∧
      respeitaArt7 (1 / 100) [2 / 100, 4 / 100, 8 / 100, 16 / 100] = false ∧
      respeitaArt7 (1 / 100) [3 / 100] = false := by
  native_decide

/-- Partindo de 1%, nenhuma lei chega a 15% antes do quarto ano. -/
theorem quinze_so_no_quarto_ano (a0 a1 a2 a3 : Rat) (h0 : a0 = 1 / 100) (h1 : a1 ≤ 2 * a0)
    (h2 : a2 ≤ 2 * a1) (h3 : a3 ≤ 2 * a2) : a3 < tetoNoTempo := by
  subst h0
  simp only [tetoNoTempo]
  grind

/-- Exemplo: terreno de R$ 500 mil no caminho mais rápido paga, em cinco anos, R$ 220 mil
(44% do valor). -/
theorem cinco_anos_no_maximo :
    ([2 / 100, 4 / 100, 8 / 100, 15 / 100, 15 / 100].map (fun a : Rat => a * 500000)).sum
      = 220000 := by
  native_decide

/-! # 3. ITBI (imposto na compra de imóvel) -/

/-- Os passos de uma compra de imóvel. -/
inductive Etapa where
  /-- Promessa (compromisso) de compra e venda. -/
  | compromisso
  /-- Quem prometeu comprar passa o direito a outra pessoa, por dinheiro. -/
  | cessaoDeDireitos
  /-- Escritura no cartório de notas. -/
  | escritura
  /-- Registro no cartório de imóveis: é quando a propriedade muda de dono (Código Civil). -/
  | registro
  deriving DecidableEq, Repr

/-- Duas leituras de quando o ITBI é devido. -/
inductive Leitura where
  /-- A lei diz (CF art. 156, II; CTN art. 35, III): a cessão onerosa de direitos à aquisição
  também é fato gerador, além da transmissão. -/
  | textoDaLei
  /-- O STF disse em 2021 (Tema 1124): "somente ocorre com a efetiva transferência da
  propriedade imobiliária, que se dá mediante o registro". Em 2022 o STF reabriu a questão
  da cessão, que segue sem decisão. -/
  | stf2021
  deriving DecidableEq, Repr

def cobra : Leitura → Etapa → Bool
  | .textoDaLei, .cessaoDeDireitos => true
  | .textoDaLei, .registro => true
  | .stf2021, .registro => true
  | _, _ => false

def vezesQuePaga (l : Leitura) (etapas : List Etapa) : Nat :=
  (etapas.filter (cobra l)).length

/-- Uma compra em que o direito passou por duas pessoas antes do registro: pela letra da lei, o
ITBI é cobrado três vezes; pela tese de 2021, uma. -/
theorem duas_cessoes :
    vezesQuePaga .textoDaLei
        [.compromisso, .cessaoDeDireitos, .cessaoDeDireitos, .escritura, .registro] = 3 ∧
      vezesQuePaga .stf2021
        [.compromisso, .cessaoDeDireitos, .cessaoDeDireitos, .escritura, .registro] = 1 := by
  native_decide

/-- Pela tese de 2021, sem registro não há ITBI, por mais passos que haja. -/
theorem sem_registro_nao_paga (etapas : List Etapa) (h : ∀ e ∈ etapas, e ≠ .registro) :
    vezesQuePaga .stf2021 etapas = 0 := by
  induction etapas with
  | nil => rfl
  | cons e r ih =>
    have he : e ≠ .registro := h e (by simp)
    have hr : ∀ x ∈ r, x ≠ .registro := fun x hx => h x (by simp [hx])
    cases e <;> simp_all [vezesQuePaga, cobra, List.filter]

/-! ## A base do ITBI

CTN art. 38 (LC 227/2026): "valor venal" é "o valor pelo qual o bem ou direito seria negociado à
vista, em condições normais de mercado", estimado por critérios técnicos que a prefeitura tem de
divulgar; o contribuinte pode contestar com avaliação contraditória.

STJ, Tema 1113 (2022): a base não se prende à do IPTU, "que nem sequer pode ser utilizada como
piso"; o valor declarado se presume de mercado, e só um processo administrativo (CTN art. 148)
o afasta; a prefeitura "não pode arbitrar previamente" a base com valor de referência próprio. -/

structure Venda where
  declarado : Rat
  /-- Valor de referência que a prefeitura fixou sozinha. -/
  referencia : Rat
  /-- Valor venal do IPTU. -/
  venalIPTU : Rat
  /-- Valor fixado num processo administrativo, se houve. -/
  avaliadoEmProcesso : Option Rat

/-- A base pela tese do STJ. -/
def baseSTJ (v : Venda) : Rat := v.avaliadoEmProcesso.getD v.declarado

/-- A prática que o STJ proibiu: o maior entre o declarado, a referência e o IPTU. -/
def baseComPiso (v : Venda) : Rat := maior v.declarado (maior v.referencia v.venalIPTU)

/-- Pela tese, a referência da prefeitura e o valor do IPTU não mudam a base. -/
theorem referencia_nao_conta (v : Venda) (r i : Rat) :
    baseSTJ { v with referencia := r, venalIPTU := i } = baseSTJ v := by
  rfl

/-- O piso só pode aumentar a base. -/
theorem le_maior (a b : Rat) : a ≤ maior a b := by
  unfold maior
  split <;> grind

theorem piso_so_aumenta (v : Venda) : v.declarado ≤ baseComPiso v :=
  le_maior _ _

/-- Exemplo (valores de exemplo, alíquota de exemplo de 3%): apartamento vendido por R$ 400 mil,
referência da prefeitura de R$ 520 mil, IPTU de R$ 300 mil. Pela tese, ITBI de R$ 12.000; com o
piso, R$ 15.600. -/
def exVenda : Venda :=
  { declarado := 400000, referencia := 520000, venalIPTU := 300000, avaliadoEmProcesso := none }

theorem exemplo_itbi :
    3 / 100 * baseSTJ exVenda = 12000 ∧ 3 / 100 * baseComPiso exVenda = 15600 := by
  native_decide

/-! ## Imóvel posto numa empresa (CF art. 156, § 2º, I; CTN arts. 36 e 37)

Não há ITBI quando o imóvel entra como capital de uma empresa, salvo se ela vive de vender ou
alugar imóveis: "mais de 50%" da receita operacional nos dois anos antes e nos dois depois; se a
empresa começou há menos de dois anos, nos três primeiros anos depois. -/

/-- "Mais de 50%": metade exata não basta. -/
def preponderante (receitaImobiliaria receitaTotal : Rat) : Bool :=
  decide (receitaTotal < 2 * receitaImobiliaria)

/-- Os anos olhados: (antes, depois), pela idade da empresa na data da compra. -/
def janela (anosDeExistencia : Nat) : Nat × Nat :=
  if 2 ≤ anosDeExistencia then (2, 2) else (0, 3)

theorem metade_exata_nao_paga :
    preponderante 50 100 = false ∧ preponderante (5001 / 100) 100 = true ∧
      janela 5 = (2, 2) ∧ janela 1 = (0, 3) := by
  native_decide

/-! # 4. Taxas e COSIP

CF art. 145, II: taxa só por poder de polícia (fiscalizar, dar alvará) ou por serviço público
"específico e divisível". § 2º: taxa não pode ter "base de cálculo própria de impostos".
Súmula Vinculante 19: a taxa só de coleta de lixo de imóveis é válida. Súmula Vinculante 41:
"O serviço de iluminação pública não pode ser remunerado mediante taxa." Por isso existe a
contribuição do art. 149-A (COSIP), que pode vir na conta de luz e, desde a EC 132/2023, também
pagar câmeras de segurança de ruas e praças. O CTN, art. 82-A (LC 227/2026), detalha: entram
compra, instalação, manutenção e operação, a prevenção a desastres e os "centros integrados de
operação e controle". -/

inductive Servico where
  | coletaDeLixoDomiciliar
  | iluminacaoPublica
  | cameraNaPraca
  /-- Centro integrado de operação e controle (CTN art. 82-A, § 1º, II). -/
  | centroDeOperacao
  | fiscalizacaoEAlvara
  deriving DecidableEq, Repr

inductive Cobranca where
  | taxa
  | cosip
  deriving DecidableEq, Repr

/-- O que pode ser cobrado de que jeito. `depoisEC132`: depois de 20/12/2023. -/
def podeCobrar (depoisEC132 : Bool) : Cobranca → Servico → Bool
  | .taxa, .coletaDeLixoDomiciliar => true
  | .taxa, .fiscalizacaoEAlvara => true
  | .taxa, .iluminacaoPublica => false
  | .taxa, .cameraNaPraca => false
  | .taxa, .centroDeOperacao => false
  | .cosip, .iluminacaoPublica => true
  | .cosip, .cameraNaPraca => depoisEC132
  | .cosip, .centroDeOperacao => depoisEC132
  | .cosip, _ => false

theorem luz_so_por_cosip (d : Bool) :
    podeCobrar d .taxa .iluminacaoPublica = false ∧ podeCobrar d .cosip .iluminacaoPublica = true :=
  by cases d <;> decide

theorem cameras_depois_da_ec132 :
    podeCobrar false .cosip .cameraNaPraca = false ∧ podeCobrar true .cosip .cameraNaPraca = true ∧
      podeCobrar true .cosip .centroDeOperacao = true ∧
      podeCobrar true .taxa .centroDeOperacao = false :=
  by decide

/-- Os elementos que uma conta pode usar. Os do IPTU de São Paulo (Lei 10.235/1986): áreas do
terreno e da construção, valor do metro quadrado da região, tipo e padrão, idade. -/
inductive Elemento where
  | areaTerreno | areaConstruida | valorDoMetroDaRegiao | padrao | idade | numeroDeMoradores
  deriving DecidableEq, Repr

def baseIPTU : List Elemento :=
  [.areaTerreno, .areaConstruida, .valorDoMetroDaRegiao, .padrao, .idade]

/-- Súmula Vinculante 29: a taxa pode usar "um ou mais elementos" da base de um imposto, "desde
que não haja integral identidade entre uma base e outra". -/
def baseDaTaxaValida (elementos : List Elemento) : Bool :=
  !(elementos.all (baseIPTU.contains ·) && baseIPTU.all (elementos.contains ·))

theorem taxa_de_lixo_pela_area :
    baseDaTaxaValida [.areaConstruida] = true ∧
      baseDaTaxaValida [.areaConstruida, .numeroDeMoradores] = true ∧
      baseDaTaxaValida baseIPTU = false := by
  native_decide

end Municipais
