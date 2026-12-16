import Legislacao.Vigencia

/-!
# A regra fiscal da União: quanto o governo pode gastar e a meta de sobra

Lei Complementar 200/2023 (o "arcabouço fiscal"), com as mudanças das LCs 211/2024, 223/2025 e
239/2026, e LRF (LC 101/2000), art. 4º, § 5º, IV, na redação da LC 200. Textos lidos no Planalto
em 16/12/2026 (www.planalto.gov.br/ccivil_03/leis/lcp/lcp200.htm e lcp101.htm), sem o texto
riscado.

As contas são em porcentagem (`2` é 2%) ou em reais, como diz cada função. Em uma frase: o gasto
da União pode crescer, acima da inflação, uma parte do que a receita cresceu (70% ou 50%), nunca
menos que 0,6% nem mais que 2,5% ao ano; e cada ano tem uma meta de resultado primário (a sobra
das contas antes dos juros da dívida), com uma folga de 0,25% do PIB para cada lado.

O que fica de fora: a lista do que não entra no limite (art. 3º, § 2º: transferências a estados e
cidades, créditos extraordinários, complementação do Fundeb e outros), os limites de cada Poder
(art. 3º, I a V) e a regra de cálculo da receita do art. 5º, § 2º (que tira concessões, dividendos,
petróleo e o que vai a estados e cidades). As contas abaixo recebem esses números já prontos.
-/

namespace RegraFiscal

/-! ## A meta e a folga (LRF, art. 4º, § 5º, IV; LC 200, art. 5º, § 3º)

LRF, art. 4º, § 5º, IV: a lei de diretrizes orçamentárias traz "os intervalos de tolerância para
verificação do cumprimento das metas anuais de resultado primário, convertido em valores correntes,
de menos 0,25 p.p. [...] e de mais 0,25 p.p. [...] do PIB previsto no respectivo projeto de lei de
diretrizes orçamentárias". LC 200, art. 5º, § 3º: a meta é cumprida "se o resultado primário do
Governo Central apurado pelo Banco Central do Brasil for superior ao limite inferior do intervalo de
tolerância". -/

/-- A folga da meta, em reais: 0,25% do PIB previsto na lei de diretrizes. -/
def folga (pibPrevisto : Rat) : Rat := 25 / 10000 * pibPrevisto

/-- Onde caiu o resultado primário em relação à meta. -/
inductive Posicao
  | abaixo   -- abaixo da folga de baixo: meta descumprida
  | dentro    -- dentro da folga (inclusive no limite de cima)
  | acima     -- acima da folga de cima: sobra além do previsto
  deriving DecidableEq, Repr

/-- A posição do resultado primário (`resultado`) em relação à meta (`alvo`), em reais. O resultado igual
ao limite de baixo não cumpre a meta: a lei pede "superior". -/
def posicao (alvo pibPrevisto resultado : Rat) : Posicao :=
  if resultado ≤ alvo - folga pibPrevisto then .abaixo
  else if resultado > alvo + folga pibPrevisto then .acima
  else .dentro

/-- A meta foi cumprida (art. 5º, § 3º). -/
def metaCumprida (alvo pibPrevisto resultado : Rat) : Bool :=
  posicao alvo pibPrevisto resultado != .abaixo

/-- Com meta zero e PIB previsto de R$ 12.000 bilhões, a folga é R$ 30 bilhões: um déficit de
R$ 29 bilhões cumpre a meta; um de R$ 30 bilhões, não; uma sobra de R$ 31 bilhões passa da folga de
cima. -/
theorem meta_zero_exemplo :
    folga 12000 = 30 ∧
    metaCumprida 0 12000 (-29) = true ∧
    metaCumprida 0 12000 (-30) = false ∧
    posicao 0 12000 31 = .acima := by native_decide

/-! ## Quanto o gasto pode crescer (LC 200, arts. 4º e 5º)

Art. 4º: os limites "serão corrigidos a cada exercício pela variação acumulada do [IPCA] [...]
apurados no período de 12 (doze) meses encerrado em junho do exercício anterior [...], acrescidos da
variação real da despesa, calculada nos termos do art. 5º".

Art. 5º: a variação real "ficará limitada, em relação à variação real da receita primária [...],
às seguintes proporções: I - 70% (setenta por cento), caso a meta de resultado primário apurada no
exercício anterior ao da elaboração da lei orçamentária anual tenha sido cumprida [...]; ou II - 50%
(cinquenta por cento), caso [...] não tenha sido cumprida". § 1º: o crescimento real "não será
inferior a 0,6% a.a. [...] nem superior a 2,5% a.a.". § 5º (LC 239/2026): "A partir de 2027, no
exercício em que forem adotadas as medidas de que tratam o art. 9º da [LRF] e o art. 6º-C [...], o
crescimento real de que trata o § 1º não será superior a 2% a.a.". -/

/-- A parte do crescimento da receita que o gasto pode acompanhar, em % (art. 5º, I e II). -/
def proporcao (metaCumpridaAntes : Bool) : Rat := if metaCumpridaAntes then 70 else 50

/-- O teto do crescimento real, em % ao ano: 2,5%, ou 2% no ano em que o governo bloqueia gasto
para cumprir a meta, de 2027 em diante (art. 5º, §§ 1º e 5º). -/
def teto (ano : Nat) (bloqueio : Bool) : Rat := if 2027 ≤ ano && bloqueio then 2 else 5 / 2

/-- **Quanto o gasto pode crescer acima da inflação, em %** (art. 5º), dado o crescimento real da
receita (`receitaReal`, em %, nos 12 meses até junho do ano anterior). Nunca menos que 0,6% nem mais
que o teto. -/
def crescimentoReal (ano : Nat) (metaCumpridaAntes bloqueio : Bool) (receitaReal : Rat) : Rat :=
  max (6 / 10) (min (teto ano bloqueio) (proporcao metaCumpridaAntes / 100 * receitaReal))

/-- **O limite de gasto do ano seguinte, em reais** (art. 4º): o do ano anterior corrigido pela
inflação (`ipca`, em %) e pelo crescimento real (em %). **Nossa leitura** (não é fato): as duas
correções se multiplicam, como no cálculo publicado pelo Tesouro. -/
def limiteSeguinte (limiteAnterior ipca real : Rat) : Rat :=
  limiteAnterior * (1 + ipca / 100) * (1 + real / 100)

/-- Se a receita cresceu 2% acima da inflação e a meta foi cumprida, o gasto pode crescer 1,4%; se
a meta não foi cumprida, 1%. Se a receita cresceu 5%, o gasto para no teto de 2,5%. Se a receita
caiu, o gasto ainda pode crescer 0,6%. -/
theorem crescimento_exemplos :
    crescimentoReal 2027 true false 2 = 7 / 5 ∧
    crescimentoReal 2027 false false 2 = 1 ∧
    crescimentoReal 2027 true false 5 = 5 / 2 ∧
    crescimentoReal 2027 true false (-1) = 6 / 10 ∧
    crescimentoReal 2027 true true 5 = 2 := by native_decide

/-- Em reais: um limite de R$ 2.000 bilhões, com inflação de 4% e crescimento real de 1,4%, vai a
R$ 2.109,12 bilhões no ano seguinte. -/
theorem limite_exemplo : limiteSeguinte 2000 4 (7 / 5) = 52728 / 25 := by native_decide

/-- O crescimento real fica sempre entre 0,6% e 2,5% ao ano, qualquer que seja a receita. -/
theorem crescimento_entre (ano : Nat) (m b : Bool) (r : Rat) :
    6 / 10 ≤ crescimentoReal ano m b r ∧ crescimentoReal ano m b r ≤ 5 / 2 := by
  unfold crescimentoReal teto
  constructor
  · grind
  · cases b <;> by_cases h : 2027 ≤ ano <;> simp_all <;> grind

/-- Descumprir a meta nunca deixa o gasto crescer mais do que cumprir, para receita que cresce. -/
theorem descumprir_nao_ajuda (ano : Nat) (b : Bool) (r : Rat) (hr : 0 ≤ r) :
    crescimentoReal ano false b r ≤ crescimentoReal ano true b r := by
  unfold crescimentoReal proporcao
  simp only [Bool.false_eq_true, ite_false, ite_true]
  grind

/-- **O que uma receita a mais faz com o gasto do ano seguinte:** se a receita cresce `extra`
pontos percentuais a mais, o gasto pode crescer 0,7 × `extra` pontos a mais, enquanto não bate no
teto nem no piso. Exemplo: R$ 18 bilhões a mais numa receita de R$ 2.400 bilhões são 0,75 ponto, e
o gasto pode crescer 0,525 ponto a mais (de 1,4% para 1,925%, se a receita crescia 2%). -/
theorem receita_a_mais_exemplo :
    (18 : Rat) / 2400 * 100 = 3 / 4 ∧
    crescimentoReal 2028 true false (2 + 3 / 4) - crescimentoReal 2028 true false 2 = 21 / 40 := by
  native_decide

/-! ## O que acontece quando a meta não é cumprida (LC 200, arts. 6º e 8º)

Art. 6º: se o resultado primário do ano anterior ficar abaixo da folga de baixo, "aplicam-se
imediatamente [...] as vedações previstas nos incisos II, III e VI a X do art. 167-A da Constituição
Federal": criar cargo (II), mudar carreira com aumento de gasto (III), criar ou aumentar auxílio e
bônus de servidor (VI), criar despesa obrigatória (VII), reajustar despesa obrigatória acima da
inflação (VIII), ampliar subsídios (IX) e dar ou ampliar benefício tributário (X). § 1º: no segundo ano seguido, "as vedações previstas nos
incisos I a X": também reajuste de salário de servidor (I), contratação (IV) e concurso (V). § 3º: o reajuste do salário
mínimo pela lei de valorização não é barrado.

Art. 8º: se a despesa obrigatória passou de 95% da despesa primária no ano anterior, valem as
vedações dos incisos I a IX. -/

/-- Os incisos do art. 167-A da Constituição que ficam proibidos, dado quantos anos seguidos a meta
ficou abaixo da folga (`anosAbaixo`) e a parte obrigatória do gasto no ano anterior (em %). -/
def vedacoes167A (anosAbaixo : Nat) (obrigatoriaPct : Rat) : List Nat :=
  let porMeta :=
    if anosAbaixo ≥ 2 then [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
    else if anosAbaixo = 1 then [2, 3, 6, 7, 8, 9, 10]
    else []
  let porObrigatoria := if obrigatoriaPct > 95 then [1, 2, 3, 4, 5, 6, 7, 8, 9] else []
  (List.range 11).filter (fun i => i ∈ porMeta || i ∈ porObrigatoria)

/-- Um ano abaixo da meta: sete proibições, sem mexer em salário (I) nem em contratação (IV). Dois
anos: as dez. Obrigatória em 96% do gasto, com a meta cumprida: nove. -/
theorem vedacoes_exemplos :
    vedacoes167A 1 90 = [2, 3, 6, 7, 8, 9, 10] ∧
    vedacoes167A 2 90 = [1, 2, 3, 4, 5, 6, 7, 8, 9, 10] ∧
    vedacoes167A 0 96 = [1, 2, 3, 4, 5, 6, 7, 8, 9] ∧
    vedacoes167A 0 90 = [] := by native_decide

/-! ## Benefício tributário novo fica proibido depois de déficit (LC 200, arts. 6º-A e 6º-B)

Art. 6º-A (LC 211/2024): "Em caso de apuração de déficit primário do Governo Central [...], a partir
do exercício de 2025, ficam vedadas, no exercício subsequente ao da apuração, e até a constatação de
superávit primário anual: I - a promulgação de lei que conceda, amplie ou prorrogue incentivo ou
benefício de natureza tributária; e II - até 2030, [...] a programação de crescimento anual real do
montante da despesa de pessoal [...] acima do índice inferior" (0,6%).

Art. 6º-B (LC 211/2024): a mesma proibição, "a partir do projeto de lei orçamentária de 2027", se as
despesas discricionárias (as que o governo pode escolher) caírem em reais de um ano para o outro, "e
até que as despesas discricionárias totais voltem a ter crescimento nominal".

As duas travas funcionam do mesmo jeito: ligam com um número negativo e só desligam com um positivo.
Um zero não muda nada. -/

/-- A trava está ligada, olhando a lista de números do mais recente para o mais antigo: o primeiro
número diferente de zero é negativo. -/
def travaLigada : List Rat → Bool
  | [] => false
  | x :: resto => if x < 0 then true else if x > 0 then false else travaLigada resto

/-- **Pode sair lei com benefício tributário novo?** `resultados`: os resultados primários anuais
apurados de 2024 em diante, do mais recente para o mais antigo; `discricionarias`: a variação das
despesas discricionárias, em reais, nos anos que contam para o art. 6º-B (do orçamento de 2027 em
diante), na mesma ordem. Ignora a exceção de calamidade (art. 6º-A, parágrafo único). -/
def podeBeneficioTributario (resultados discricionarias : List Rat) : Bool :=
  !(travaLigada resultados) && !(travaLigada discricionarias)

/-- Déficit de R$ 40 bilhões no último ano: não pode. Sobra de R$ 5 bilhões depois de dois déficits:
pode. Resultado zero depois de um déficit: ainda não pode (falta a sobra). Discricionárias caindo
R$ 3 bilhões, mesmo com sobra: não pode. -/
theorem beneficio_exemplos :
    podeBeneficioTributario [-40] [] = false ∧
    podeBeneficioTributario [5, -40, -30] [] = true ∧
    podeBeneficioTributario [0, -40] [] = false ∧
    podeBeneficioTributario [5] [-3] = false := by native_decide

/-- Com déficit no último ano apurado, nenhuma lei de benefício tributário pode sair. -/
theorem deficit_trava (r : Rat) (resto disc : List Rat) (h : r < 0) :
    podeBeneficioTributario (r :: resto) disc = false := by
  simp [podeBeneficioTributario, travaLigada, h]

/-! ## Quando sobra mais que a meta, e o piso do investimento (LC 200, arts. 9º e 10)

Art. 9º: se o resultado passar da folga de cima, o governo "poderá ampliar as dotações
orçamentárias, em valor equivalente a até 70% (setenta por cento) do montante excedente", para
investimento. § 1º: não vale "quando for apurado déficit no resultado primário". § 3º: nunca mais de
"0,25 p.p. [...] do PIB do exercício anterior".

Art. 10: o investimento no orçamento "não será inferior ao montante equivalente a 0,6% (seis décimos
por cento) do PIB estimado no respectivo projeto". -/

/-- Quanto o governo pode gastar a mais em investimento, em reais, quando a sobra passa da folga de
cima (art. 9º). `pibAnterior`: o PIB do ano anterior. -/
def investimentoExtra (alvo pibPrevisto pibAnterior resultado : Rat) : Rat :=
  if resultado < 0 then 0
  else max 0 (min (70 / 100 * (resultado - (alvo + folga pibPrevisto))) (25 / 10000 * pibAnterior))

/-- O investimento mínimo no orçamento, em reais (art. 10). -/
def investimentoMinimo (pibEstimado : Rat) : Rat := 6 / 1000 * pibEstimado

/-- Meta zero, PIB de R$ 12.000 bilhões: uma sobra de R$ 50 bilhões passa R$ 20 bilhões da folga, e
R$ 14 bilhões podem ir a investimento. Uma sobra de R$ 100 bilhões renderia R$ 49 bilhões, mas o
teto é R$ 30 bilhões. O investimento mínimo é R$ 72 bilhões. -/
theorem excedente_exemplos :
    investimentoExtra 0 12000 12000 50 = 14 ∧
    investimentoExtra 0 12000 12000 100 = 30 ∧
    investimentoExtra 0 12000 12000 20 = 0 ∧
    investimentoMinimo 12000 = 72 := by native_decide

/-! ## Outras regras com número (LC 200, art. 7º, § 2º, e art. 2º, § 5º)

Art. 7º, § 2º: ao bloquear gasto para cumprir a meta, o governo preserva o "nível mínimo de despesas
discricionárias necessárias ao funcionamento regular da administração pública", que "é de 75%
(setenta e cinco por cento) do valor autorizado na respectiva lei orçamentária anual".

Art. 2º, § 5º (LC 239/2026): quando o resultado primário do ano anterior "for inferior a 0,5% (cinco
décimos por cento) do PIB", o governo explica no Congresso "as causas do resultado e as medidas
previstas para a sua melhoria". -/

/-- O máximo que o bloqueio pode tirar das despesas discricionárias, em reais (art. 7º, § 2º). -/
def bloqueioMaximo (discricionariasAutorizadas : Rat) : Rat := 25 / 100 * discricionariasAutorizadas

/-- O governo precisa explicar o resultado no Congresso (art. 2º, § 5º). -/
def precisaExplicar (resultado pib : Rat) : Bool := decide (resultado < 5 / 1000 * pib)

/-- De R$ 200 bilhões de despesas discricionárias, no máximo R$ 50 bilhões podem ser bloqueados sem
infração. Com PIB de R$ 12.000 bilhões, uma sobra abaixo de R$ 60 bilhões já obriga a explicar. -/
theorem outras_exemplos :
    bloqueioMaximo 200 = 50 ∧ precisaExplicar 59 12000 = true ∧ precisaExplicar 60 12000 = false := by
  native_decide

/-! ## PEC 26/2026: o freio de 1,8% quando a dívida cresce

Mudança feita pela PEC 26/2026 (o pacote fiscal) no art. 166 da Constituição (novos §§ 21 a 25) e
no seu art. 2º. Texto lido em 15/12/2026: a redação final aprovada pela Câmara em 11/12/2026
(https://www.camara.leg.br/proposicoesWeb/prop_mostrarintegra?codteor=3216196). O que muda:

- art. 166, § 21: "Na hipótese de apuração, pelo Banco Central do Brasil, de crescimento interanual
  da dívida bruta do governo geral em percentual do Produto Interno Bruto (PIB) em relação ao
  exercício anterior ao da elaboração do projeto de lei orçamentária anual", o orçamento observa
  limites: 70% do valor global para custeio administrativo (I), 90% para emendas parlamentares (II),
  80% do total dos gastos tributários (III), 70% do fundo eleitoral de 2026 corrigido (IV), vedação
  de compensar débitos de contribuições com créditos de outros tributos (V) e pessoal corrigido só
  pelo IPCA (VI). § 22: o custeio é comparado com 2026 corrigido e não inclui saúde nem educação.
  § 23: vale "a partir da lei orçamentária anual de 2027";
- art. 2º, § 2º: quando o § 21 se aplica, "deverá ser limitado a 1,80% [...] o crescimento real da
  despesa sujeita ao limite de despesas primárias [...], não se incorporando tal redução temporária
  à base de cálculo do referido limite, ressalvado o disposto no § 3º";
- art. 2º, § 3º: "No primeiro exercício em que deixar de ser aplicado o disposto no § 21 [...], a
  base de cálculo do limite [...] será o limite de despesas do exercício anterior, considerada a
  redução de que trata o § 2º";
- art. 2º, § 1º: "A redução [...] contribuirá com o resultado primário";
- art. 9º: a emenda entra em vigor na data da publicação.
-/

def situacaoPec26 : String := "projeto: aprovado na Câmara em 11/12/2026; a parte não alterada vai à promulgação" -- @situacao pec-26-2026
/-- Início da mudança: a data da publicação da emenda (art. 9º). O robô preenche. -/
def inicioPec26 : Option Vigencia.Data := none -- @publicacao pec-26-2026

-- @dispositivos pec-26-2026: art1 art2.§2 art2.§3
/-- **Nossa leitura** (não é fato) do art. 166, § 21: o freio liga no orçamento do ano `ano` se a
dívida bruta, em % do PIB, cresceu no ano anterior ao da elaboração do projeto (`dividaPibAntes`,
`dividaPibDepois`: a relação no fim de cada um dos dois anos, apurada pelo Banco Central), a partir do
orçamento de 2027 (§ 23). -/
def freioLigado (ano : Nat) (dividaPibAntes dividaPibDepois : Rat) : Bool :=
  2027 ≤ ano && decide (dividaPibAntes < dividaPibDepois)

/-- O crescimento real do limite de gasto com o freio (art. 2º, § 2º): no máximo 1,8%. -/
def crescimentoComFreio (real : Rat) : Rat := min (18 / 10) real

/-- O limite de gasto de um ano e a base de cálculo que segue para o ano seguinte. Com o freio, o
limite é menor, mas a base continua a de sem freio (art. 2º, § 2º); no primeiro ano sem freio, a
base passa a ser o limite com o corte (§ 3º). -/
structure Limite where
  /-- o limite de gasto do ano, em reais -/
  efetivo : Rat
  /-- a base de onde se calcula o limite do ano seguinte, em reais -/
  base : Rat

/-- **Nossa leitura** (não é fato) do art. 2º, §§ 2º e 3º: o limite do ano, dado o do ano anterior
(`anterior`), se o freio estava ligado no ano anterior (`freioAntes`) e se está agora (`freio`), a
inflação (`ipca`, em %) e o crescimento real pela regra da LC 200 (`real`, em %). -/
def limitePec26 (anterior : Limite) (freioAntes freio : Bool) (ipca real : Rat) : Limite :=
  let base := if freioAntes && !freio then anterior.efetivo else anterior.base
  let semFreio := limiteSeguinte base ipca real
  if freio then ⟨limiteSeguinte base ipca (crescimentoComFreio real), semFreio⟩
  else ⟨semFreio, semFreio⟩

/-- Os outros limites do § 21, em % de cada valor de referência: custeio administrativo (I),
emendas (II), gastos tributários (III) e fundo eleitoral (IV). -/
def limitesDoFreio : List (String × Rat) :=
  [("custeio administrativo, fora saúde e educação", 70), ("emendas parlamentares", 90),
   ("gastos tributários", 80), ("fundo eleitoral", 70)]
-- @fim

/-- **O limite de gasto do ano `ano`:** pela LC 200 até a mudança da PEC 26/2026 começar; dali em
diante, com o freio do art. 2º, § 2º, quando ele está ligado. Conta como começado no ano se a emenda
saiu até 31 de dezembro dele (art. 2º, § 5º: em 2027 o corte pode ser feito por bloqueio). -/
def limiteNoAno (ano : Nat) (anterior : Limite) (freioAntes freio : Bool) (ipca real : Rat) : Limite :=
  Vigencia.desde inicioPec26 ⟨ano, 12, 31⟩ (limitePec26 anterior freioAntes freio ipca real)
    (let l := limiteSeguinte anterior.efetivo ipca real; ⟨l, l⟩)

/-- Antes do início da mudança, vale a regra anterior: o limite cresce pela LC 200, sem freio. -/
theorem pec26_antes_vale_a_anterior (ano : Nat) (a : Limite) (fa f : Bool) (ipca real : Rat)
    (h : Vigencia.antesDe inicioPec26 ⟨ano, 12, 31⟩ = true) :
    limiteNoAno ano a fa f ipca real =
      ⟨limiteSeguinte a.efetivo ipca real, limiteSeguinte a.efetivo ipca real⟩ :=
  Vigencia.desde_antesDe _ _ _ _ h

/-- O freio só liga a partir de 2027 e só quando a dívida cresceu em relação ao PIB. -/
theorem pec26_freio_exemplos :
    freioLigado 2027 76 78 = true ∧ freioLigado 2027 78 76 = false ∧
    freioLigado 2027 77 77 = false ∧ freioLigado 2026 76 78 = false := by native_decide

/-- O freio nunca deixa o gasto crescer mais do que a regra da LC 200, e nunca mais de 1,8%. -/
theorem pec26_freio_so_aperta (r : Rat) :
    crescimentoComFreio r ≤ r ∧ crescimentoComFreio r ≤ 18 / 10 := by
  unfold crescimentoComFreio; constructor <;> grind

/-- **Em reais**, com uma base de R$ 2.400 bilhões, inflação de 4% e crescimento real de 2,5% pela
LC 200 (números de exemplo):
- sem freio, o limite vai a R$ 2.558,40 bilhões;
- com o freio, a R$ 2.540,93 bilhões: R$ 17,47 bilhões a menos, que vão para o resultado (§ 1º);
- se a receita crescesse só 2% (crescimento real de 1,4%), o freio não mudaria nada. -/
theorem pec26_freio_em_reais :
    limiteSeguinte 2400 4 (5 / 2) = 63960 / 25 ∧
    limiteSeguinte 2400 4 (crescimentoComFreio (5 / 2)) = 317616 / 125 ∧
    limiteSeguinte 2400 4 (5 / 2) - limiteSeguinte 2400 4 (crescimentoComFreio (5 / 2)) = 2184 / 125 ∧
    crescimentoComFreio (7 / 5) = 7 / 5 := by native_decide

/-- **O corte vira permanente quando o freio desliga** (§ 3º). Dois anos com base de R$ 2.400
bilhões, inflação de 4% e crescimento de 2,5%: no 1º ano, com freio, o limite é R$ 2.540,93 bilhões
e a base segue sem o corte (R$ 2.558,40 bilhões); no 2º ano, ainda com freio, o limite sai da base
sem corte. Se no 2º ano o freio desligar, o limite sai do limite com corte (R$ 2.540,93 bilhões) e
não da base: R$ 2.708,63 bilhões em vez de R$ 2.727,25 bilhões. -/
theorem pec26_corte_vira_permanente :
    (limitePec26 ⟨2400, 2400⟩ false true 4 (5 / 2)).efetivo = 317616 / 125 ∧
    (limitePec26 ⟨2400, 2400⟩ false true 4 (5 / 2)).base = 63960 / 25 ∧
    (limitePec26 ⟨317616 / 125, 63960 / 25⟩ true true 4 (5 / 2)).efetivo =
      limiteSeguinte (63960 / 25) 4 (18 / 10) ∧
    (limitePec26 ⟨317616 / 125, 63960 / 25⟩ true false 4 (5 / 2)).efetivo =
      limiteSeguinte (317616 / 125) 4 (5 / 2) ∧
    limiteSeguinte (317616 / 125) 4 (5 / 2) < limiteSeguinte (63960 / 25) 4 (5 / 2) := by
  native_decide

end RegraFiscal
