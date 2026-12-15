# Serviços financeiros na reforma ([Legislacao/RegimesFinanceiros.lean](Legislacao/RegimesFinanceiros.lean))

Bancos, seguradoras, maquininhas, fundos e corretoras não pagam IBS e CBS como uma loja. A
reforma põe todos num regime próprio: em vez de cobrar sobre o preço, cobra sobre a margem (o que
entra menos o que custou o dinheiro), com uma alíquota menor e igual no país inteiro.

Este módulo lê esse regime e faz as contas: quanto paga um empréstimo, um seguro, uma venda no
cartão; quem recupera o imposto e quem fica com ele.

## Textos lidos (Planalto, 15/12/2026, texto compilado com a LC 227/2026)

- **LC 214/2025, arts. 181 a 233**, inteiros, e **arts. 300 a 307** (regras comuns aos regimes
  específicos).
- **Referências conferidas na LC 214:** art. 26 (quem não é contribuinte), art. 271 (cooperativas),
  arts. 343, 344, 346 e 347 (2026 a 2028), art. 350 (receita que a CBS repõe), art. 473 (compras do
  governo).
- **EC 132/2023:** art. 10 (o que a lei complementar tem de respeitar nos serviços financeiros) e
  art. 22 (o que a reforma revoga).
- **ADCT:** art. 88 (piso de 2% do ISS), arts. 128 e 129 (o ISS cai de 2029 a 2032 e acaba em 2033),
  art. 130 (a CBS repõe também o IOF dos seguros).
- **Para comparar com hoje:** Lei 10.684/2003, art. 18 (Cofins de 4% dos bancos) e Lei 9.718/1998,
  art. 3º, § 6º, I (os bancos deduzem as despesas de intermediação).

Cuidado com o compilado: em vários artigos (182, 183, 192, 197, 201, 212, 214, 217, 233) o texto
revogado continua na página, riscado (estilo `line-through` no HTML, não a tag `<strike>`). Cada
trecho riscado dos arts. 181 a 233 foi conferido no HTML; nos arts. 300 a 307 não há nenhum. Vale
só a redação em vigor. No art. 201, II, só a alínea "c" está riscada: as alíneas "a" e "b" valem.

## Três vozes

- **A lei diz:** o que está no texto lido.
- **O órgão diz:** quase nada ainda. O regulamento do regime não saiu (ou não foi achado), e ele
  decide coisas grandes: o "fator de redução" da importação, os prazos dos arranjos, as
  informações que os bancos mandam.
- **Nossa leitura:** a nossa interpretação, que pode estar errada. Vai marcada.

## A alíquota

| Ano | IBS + CBS (art. 233) | Com ISS: redução (§ 10) | FGTS (art. 212) |
|---|---|---|---|
| 2027 | 10,85% | −2,0 pontos | 1,0% |
| 2028 | 10,85% | −2,0 | 1,0% |
| 2029 | 11,00% | −1,8 | 1,2% |
| 2030 | 11,15% | −1,6 | 1,4% |
| 2031 | 11,30% | −1,4 | 1,6% |
| 2032 | 11,50% | −1,2 | 1,8% |
| 2033 em diante | 12,50% | — (o ISS acabou) | 3,0% |

A alíquota padrão, a de uma loja, ainda não existe; os exemplos usam 28%, o número ilustrativo
dos outros módulos.

## O que a lei diz, em palavras simples

- **Quem está no regime:** bancos, financeiras, cooperativas de crédito, corretoras, gestoras,
  seguradoras, previdência aberta, capitalização, maquininhas, programas de pontos, corretoras de
  cripto, factoring, empresa simples de crédito e qualquer um que preste serviço financeiro como
  atividade (art. 183).
- **Tarifa de banco não entra.** Abrir e manter conta, cheque, saque e transferência pagam a
  alíquota padrão (art. 184; EC 132, art. 10, § 1º, I).
- **Empréstimo:** o banco paga sobre os juros menos o que pagou para captar e menos o calote
  (art. 192). A empresa que toma o empréstimo recupera o imposto dos juros acima da Selic (art.
  194). Família não recupera nada.
- **Cartão:** cada participante paga sobre o que recebe e credita o que repassa (art. 214, § 3º).
  A anuidade e as tarifas cobradas do dono do cartão pagam a alíquota padrão (§ 2º).
- **Antecipar vendas do cartão:** a base é o desconto acima da curva do DI; o lojista do regime
  regular credita o mesmo (art. 219).
- **Factoring:** a base é o desconto menos o custo real de captação; o cliente credita o que
  passa do DI (arts. 193 e 196).
- **Seguro:** a seguradora desconta os sinistros pagos a famílias, não os pagos a empresas; a
  empresa credita o imposto do prêmio (art. 223). Resseguro é zero (§ 4º).
- **Previdência complementar:** paga sobre a taxa de carregamento; o rendimento não entra (art.
  224). Ninguém credita, nem empresa (art. 226). Fundo de pensão fechado não é contribuinte
  (art. 26, IX).
- **Fundos:** nem o fundo nem o cotista creditam (art. 209); carteira administrada também não
  (art. 211).
- **Base negativa:** passa para os meses seguintes, sem correção, por até 5 anos (art. 301).
- **Exportação:** imune, mas o banco devolve as deduções na proporção do que exportou (art. 232).
- **Importação:** mesma alíquota, sobre a receita do fornecedor de fora vezes um fator que o
  regulamento vai dar (art. 231); zero para empresa que creditaria e para instituição financeira.

## O que foi provado (43 teoremas, sem `sorry`)

- A alíquota nunca cai de um ano para o outro e para em 12,5% a partir de 2033.
- **A redução do ISS (art. 233, § 10) é exatamente a de um ISS de 2%** em todo ano. Na cidade que
  cobra 2%, ISS + IBS + CBS dá a soma do art. 233; na que cobra 5%, em 2027 dá 13,85%, mais do
  que os 12,5% de 2033.
- **Empréstimo a empresa:** depois do crédito, fica com o governo a alíquota sobre (Selic − custo
  de captação − calote). Se o banco capta à Selic, zero. Se capta acima, o governo devolve mais do
  que recebeu; se capta abaixo (conta corrente, poupança), sobra imposto.
- **R$ 10 mil por um ano** (juros de R$ 4.000, captação e Selic de R$ 1.500, números inventados),
  em 2033: a família paga R$ 312,50 de IBS/CBS embutidos, mais R$ 337,30 de IOF, R$ 649,80 no
  total. A empresa do regime regular paga zero de IBS/CBS.
- **Debênture:** oferta pública (o banco exclui os juros acima da Selic, a empresa não credita) e
  colocação privada (o banco paga, a empresa credita) deixam o mesmo imposto com o governo.
- **Antecipação de cartão é neutra para o lojista regular; factoring não:** sobra a alíquota sobre
  (DI − captação − despesas), que pode ser negativa.
- **No arranjo de pagamento não há cascata:** seja qual for a divisão da taxa entre credenciadora,
  emissor e bandeira, o imposto total é a alíquota sobre a taxa do lojista.
- **Seguro, para qualquer carteira:** o governo fica com a alíquota sobre (prêmio − sinistro) das
  famílias; o seguro das empresas sai sem imposto. Seguro de carro de R$ 3.000 com R$ 2.100 de
  sinistros: R$ 112,50, mais R$ 221,40 de IOF.
- **Leasing:** o residual pequeno não muda o imposto (o custo do bem paga sempre a alíquota de
  venda). A captação só se deduz na parte das receitas de arrendatários sem crédito (art. 201,
  II): para a família, leasing paga o mesmo que comprar financiado; para a empresa do regime
  regular, o leasing sai sem imposto (ela credita tudo), enquanto o empréstimo deixa a alíquota
  sobre (Selic − captação).
- **Previdência:** R$ 1.000 de contribuição com 2% de carregamento: R$ 2,50 no plano aberto, zero
  no fundo fechado.
- **Base negativa:** sem prazo, nada se perde, só se adia (a soma fecha); com o prazo de 5 anos,
  uma perda de R$ 1 milhão seguida de R$ 10 mil por mês perde R$ 400 mil. Sem correção, R$ 100
  usados depois de 60 meses de 0,5% de inflação valem menos de R$ 75.
- **Exportação:** a base fica a parte doméstica vezes a margem inteira; a dedução não vaza.
- Dos 19 serviços da tabela, em 6 a empresa não credita.

## Achados

1. **Quem paga é a família** (lei + nossa leitura). Em quase tudo, a empresa do regime regular
   recupera o imposto: empréstimo (acima da Selic), cartão, seguro, leasing, consórcio. A família,
   o MEI e quem está no Simples (salvo se optar pelo regime regular) não recuperam. O regime é,
   na prática, um imposto sobre o spread e a margem cobrados das pessoas.
2. **O crédito da empresa usa a Selic, não o custo do banco** (lei: art. 194; consequência: nossa
   leitura). Banco com dinheiro barato (depósitos à vista, poupança) deixa imposto mesmo no
   empréstimo à empresa; banco que capta caro (fintech pagando 120% do CDI) faz o governo devolver
   mais do que recebeu.
3. **Mesma operação, duas réguas** (lei: arts. 193, 196 e 219). Antecipar vendas do cartão usa o
   DI dos dois lados; o factoring desconta o custo real de um lado e o DI do outro.
4. **Duas tarifas do mesmo banco, duas alíquotas** (lei: art. 184; exemplo: nossa leitura). A
   tarifa da conta paga a padrão (28% ilustrativos: R$ 8,40 em R$ 30); a tarifa de um empréstimo
   fica no regime financeiro (R$ 3,75). A anuidade do cartão paga a padrão (R$ 112 em R$ 400); os
   juros do cartão, a financeira.
5. **A redução do ISS supõe ISS de 2%** (lei: art. 233, § 10, e ADCT art. 88; a conta é nossa).
   Onde a cidade cobra mais, a carga de 2027 a 2032 fica acima da de 2033.
6. **O maior degrau fica fora da garantia** (lei: EC 132, art. 10, § 1º, II; contagem dos anos:
   nossa leitura). A Constituição manda manter a carga sobre o crédito "até o final do quinto
   ano" do regime, 2031. Até ali a alíquota sobe 0,45 ponto; em 2032 e 2033, sobe mais 1,2.
7. **Os números vieram sem a conta** (lei). A LC 227 revogou o método do art. 233, § 1º (dados de
   2022 e 2023 do PIS/Cofins dos bancos, homologação do TCU) e pôs as alíquotas direto na lei. Não
   achamos publicada a conta que mostra que 10,85% mantém a carga. Hoje os bancos pagam Cofins de
   4% sobre o spread (Lei 10.684, art. 18), "por dentro" e sem crédito das compras; não dá para
   comparar direto com 10,85% "por fora" e com crédito.
8. **FGTS triplica** (lei: art. 212, § 3º, II). De 1% em 2027 para 3% em 2033, com salto de 1,2
   ponto no último ano. A EC 132 pede "manter" a carga do FGTS, sem prazo.
9. **Base negativa: duas regras** (lei: arts. 193, § 3º, 219, § 3º, e 301; conflito: nossa
   leitura). O art. 301 dá 5 anos, sem correção; os arts. 193 e 219 deixam passar a perda para os
   meses seguintes sem falar em prazo.
10. **Proteção veicular sem regra** (lei: art. 182, XVII, incluído pela LC 227; leitura nossa). As
    associações de proteção patrimonial mutualista entraram na lista de serviços financeiros, mas
    nenhum artigo diz a base nem as deduções delas, e o art. 182, parágrafo único, e o art. 183,
    § 3º, II, ainda falam em "incisos I a XVI". Pelo art. 185, a base seria a receita, sem
    dedução de sinistro, ao contrário do seguro.
11. **Previdência: crédito proibido até para empresa** (lei: art. 226). Plano aberto pago pela
    empresa aos empregados deixa o imposto no custo; fundo de pensão fechado não paga nada (art.
    26, IX). Seguro de vida em grupo, ao contrário, dá crédito (art. 223, § 1º).
12. **O IOF dos seguros pode ser trocado por CBS** (lei: ADCT, art. 130, I, "c", e LC 214, art.
    350, I, "c"; leitura nossa). A CBS é calculada para repor a "redução da receita" do IOF sobre
    seguros. Nenhum texto lido acaba com esse IOF; hoje ele ainda é cobrado.
13. **Lista repetida** (lei: art. 183). Os correspondentes bancários aparecem como supervisionados
    (§ 1º, X) e como não supervisionados (§ 2º, V). Não muda a conta.
14. **Revogações da LC 227 que mudam a conta:** no leasing, só a dedução da provisão para calote
    (art. 201, II, "c") foi revogada; captação e despesas de arrendamento continuam dedutíveis na
    proporção dos clientes sem crédito. O art. 202 (captação rateada entre as naturezas de receita)
    convive com isso; como os dois se somam não está escrito (nossa leitura). O art. 192, V,
    deixou de cobrir factoring e securitização, que já tinham a regra de perdas no art. 193, § 2º.
    O art. 217 (informações dos arranjos) foi revogado e trocado pelo 218-A.
15. **Leasing e empréstimo, para a empresa** (lei: arts. 194, 201, II, e 203; conta: nossa
    leitura). No leasing a empresa credita tudo e a arrendadora não deduz captação: sobra zero. No
    empréstimo para comprar o mesmo bem sobra a alíquota sobre (Selic − captação), positiva se o
    banco capta barato.

## O que não verificamos

- Se existe ato do governo ou estudo publicado com a conta dos 10,85% e dos 12,5%.
- O regulamento do regime (fator de redução da importação, prazos e retenção dos arranjos, art.
  218-A; critérios do rendimento das reservas de seguro, art. 223, I, "b").
- A alíquota de referência da CBS de 2027 (resolução do Senado), que decide quanto dos 10,85% vai
  para o IBS em 2027 e 2028 (a do IBS é 0,1%, art. 344, parágrafo único, IV).
- Como o art. 347 (CBS 0,1 ponto menor em 2027 e 2028, "observadas as respectivas bases de
  cálculo") convive com a soma fixa do art. 233. Lemos que a soma do art. 233 manda.
- O PIS de 0,65% dos bancos (só a Cofins de 4% foi lida).
- Quais serviços financeiros pagam ISS hoje (lista da LC 116), para saber onde a redução do § 10
  vale.
- A lei complementar que regula a proteção patrimonial mutualista (achamos que é a LC 213/2025;
  número não conferido), que pode ter regra própria.
- O valor real de juros, captação, Selic e sinistros: os exemplos são inventados.
