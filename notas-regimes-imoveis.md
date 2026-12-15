# Reforma tributária: imóveis ([Legislacao/RegimesImoveis.lean](Legislacao/RegimesImoveis.lean))

Como o IBS e a CBS vão cobrar a venda, o aluguel e a construção de imóveis. Regras da Lei
Complementar 214/2025 com as mudanças da LC 227/2026.

Para compilar só este módulo: `lake env lean Legislacao/RegimesImoveis.lean`. Ele ainda não está no
`Legislacao.lean`. 37 teoremas, sem `sorry` nem `axiom`.

## Textos lidos (15/12/2026)

Todos na LC 214/2025 compilada pelo Planalto. Na cópia, o texto antigo aparece riscado ao lado do
novo; valem as redações "dada pela Lei Complementar nº 227, de 2026" (conferido pelo estilo de
riscado do HTML: arts. 252, § 2º, I, e § 5º; 252, § 8º; 258, II, a, e III; 260; 485; 486; 487, § 2º).

- **Livro I, Título V, Capítulo V, "Dos bens imóveis", arts. 251 a 270**, inteiros.
- **Capítulo X, "Disposições comuns aos regimes específicos", arts. 300 a 307.**
- **Livro III, Título III, Capítulo IV, a transição dos imóveis, arts. 485 a 490.**
- Para conferir remissões: art. 4º, §§ 4º a 6º; art. 12, § 1º; art. 57, § 4º (revogado);
  art. 200; arts. 273 a 283 (bares, restaurantes e hotelaria).

Não lidos: o regulamento (Decreto 12.955/2026, citado no cabeçalho do texto compilado) e qualquer
ato da Receita ou do Comitê Gestor. Uma busca na internet não achou ato oficial com os valores
corrigidos pelo IPCA; nenhuma notícia foi usada como fonte de regra.

**Parâmetros não verificados.** R$ 240 mil (art. 251, § 5º), R$ 100 mil e R$ 30 mil (art. 259,
§ 3º) e R$ 600 (art. 260, parágrafo único) são corrigidos todo mês pelo IPCA desde a publicação
(16/01/2025). No Lean eles são `limite2025`, `redutorNovo2025`, `redutorLote2025` e
`redutorAluguel2025`, com o valor da lei. A alíquota padrão IBS + CBS ainda não existe; os
exemplos usam 28% (`t28`), número ilustrativo. Os teoremas gerais valem para qualquer alíquota `t`.

## A lei diz

**Quem paga** (art. 251). Empresa no regime regular, sempre. Pessoa física, só se no ano anterior:

- alugou **mais de 3** imóveis **e** recebeu **mais de R$ 240 mil** (as duas coisas);
- vendeu **mais de 3** imóveis que tinha há **menos de 5 anos** (herança, doação e meação contam
  desde a compra pelo antigo dono, § 4º);
- vendeu **mais de 1** imóvel que ela mesma construiu nos 5 anos antes.

No próprio ano (§ 2º): as vendas que passarem desses limites e o aluguel acima de 20% do limite
(R$ 288 mil). Na copropriedade, o imposto cai só sobre a parte de quem é contribuinte
(art. 263, § 3º). O aluguel por temporada entra na conta dos limites (art. 253, § 2º).

**O que é tributado** (art. 252): venda, direitos reais, aluguel, administração e corretagem,
construção. Permuta não paga, salvo a torna; garantia (hipoteca, alienação fiduciária) não paga.

**Aluguel.** Base é o aluguel, sem IPTU, taxas e condomínio (art. 255, § 2º). No residencial, menos
**R$ 600 por mês por imóvel**, até zerar (art. 260; o "por mês" veio da LC 227). Alíquota reduzida
em **70%** (art. 261, parágrafo único). Por **até 90 dias**, regra da hotelaria (art. 253): redução de
**40%** (art. 281), sem redutor social.

**Venda.** Base é o preço menos o **redutor de ajuste**: o custo do imóvel corrigido pelo IPCA,
mais ITBI, laudêmio e contrapartidas urbanísticas (arts. 257 e 258). Para quem já tem o imóvel em
31/12/2026, o redutor pode ser o valor de referência do fisco, à escolha (art. 258, I, b). No
residencial **novo** ou **lote residencial**, menos ainda o **redutor social**: R$ 100 mil ou
R$ 30 mil, uma vez por imóvel, só até zerar o que sobrou (art. 259). Alíquota reduzida em **50%**
(art. 261). Quem constrói credita o que comprou (art. 302) e, se o crédito passar do débito, pede o
dinheiro de volta (art. 262, § 3º).

**Construção por encomenda.** Serviço de construção também tem redução de 50% (arts. 252, V, e
261). Para quem não é contribuinte, o construtor só aproveita crédito de material até o valor do
imposto do serviço (art. 255, § 5º).

**Revenda entre contribuintes.** O redutor de ajuste passa ao comprador (art. 257, § 4º, I), que
ainda credita o imposto da compra (art. 258, § 10, LC 227).

**Freio do art. 258, § 5º.** Quem compra de pessoa física forma o redutor com o preço pago, mas
fica limitado ao que o vendedor pagou se ele tinha o imóvel há menos de 3 anos, o comprou de um
contribuinte e não prova ter pago o IR do ganho e o ITBI.

**Transição** (arts. 485 a 488). Opções de valor fixo sobre a receita, sem crédito nem redutor:
incorporação no RET, 2,08% (0,53% na habitação social); loteamento com registro pedido antes de
2029, 3,65%; aluguel de contrato assinado até 16/01/2025, 3,65% (o residencial só até 31/12/2028).
A partir de 2029, quem constrói desconta da base do IBS o que comprou com ICMS ou ISS em
2027–2032, vezes 1 (2027–2028), 0,9, 0,8, 0,7 e 0,6.

**O que não vale para imóveis** (art. 301): levar base negativa para os meses seguintes é só para
serviços financeiros, planos de saúde e loterias.

## O órgão diz

Nada lido. A lei deixa para o regulamento: o que são "imóveis distintos" (art. 251, § 6º), o que é
imóvel "novo" (art. 259, § 1º, III), o valor de referência (art. 256) e o redutor de ajuste
(art. 257). O art. 257, § 8º, diz que a falta de regulamento não impede usar o redutor.

## Provado (com 28% nos exemplos)

**Quem entra:**
- Com até 3 imóveis alugados, nunca entra pelo § 1º, qualquer que seja o aluguel. Com até
  R$ 240 mil no ano, nunca, qualquer que seja o número de imóveis.
- **Degrau de R$ 1.** Dez apartamentos de R$ 2.000 dão R$ 240.000 no ano: fora. R$ 240.001: dentro,
  e no ano seguinte, com os mesmos aluguéis, R$ 14.112 de imposto.
- **Degrau do quarto imóvel.** R$ 300 mil no ano com 3 imóveis: fora; com 4: dentro.
- **Herança antiga não conta.** Quem herda 10 apartamentos que o pai comprou há 10 anos pode vender
  os 10 no mesmo ano sem virar contribuinte. Quem comprou 4 há 2 anos e vende os 4, vira; no
  próprio ano, só a quarta venda paga.
- **Dividir com a família.** Seis apartamentos com R$ 300 mil: no nome de uma pessoa, contribuinte;
  três para cada cônjuge, ou os seis meio a meio, nenhum dos dois.

**Aluguel:**
- Aluguel residencial de até R$ 600 por mês não paga nada. A base nunca fica negativa.
- Teto: 30% da alíquota padrão (8,4% com 28%). R$ 2.000 pagam R$ 117,60 (5,88%); R$ 10.000,
  R$ 789,60 (7,9%). Sala comercial de R$ 10.000, R$ 840.
- **Temporada paga pelo menos o dobro** do contrato comum de mesmo valor: R$ 3.000 por temporada,
  R$ 504; em contrato comum, R$ 201,60.

**Venda:**
- A base é o preço menos os dois redutores, ou zero. **Venda com prejuízo: base zero** e a sobra do
  redutor some.
- **Imóvel novo com margem de até R$ 100 mil sobre o custo do terreno não paga nada.**
- Cada R$ 1 de ITBI pago na compra tira `t/2` do imposto da venda futura (14 centavos com 28%).
- Novo nunca paga mais que usado (mesmo vendedor, preço e custo); a diferença é no máximo
  `t/2` × R$ 100 mil (R$ 14 mil).
- **Sem cascata na construção:** o governo fica com `t/2` × (preço − terreno − redutor social),
  qualquer que seja o material. **Nunca mais que metade da alíquota sobre o preço** (14%).
  - Casa nova de R$ 200 mil (terreno R$ 40 mil, material R$ 80 mil): a incorporadora deve R$ 8.400
    e **recebe R$ 14.000 de volta**; a cadeia paga 4,2% do preço.
  - Apartamento de R$ 500 mil (terreno R$ 100 mil, material R$ 150 mil): saldo zero; 8,4%.
  - Apartamento de R$ 1 milhão (terreno R$ 200 mil, material R$ 300 mil): 9,8%.
- **Encomendar paga mais que comprar pronto.** Terreno de R$ 100 mil e obra de R$ 300 mil
  (R$ 150 mil de material): por encomenda, R$ 42.000; a mesma casa pronta por R$ 400 mil,
  R$ 28.000. A diferença é o redutor social, que só existe na venda. Se o material passa de
  metade da obra, o crédito que sobra se perde (R$ 200 mil de material: R$ 56.000).
- **Revenda entre contribuintes:** o segundo paga só `t/2` sobre o que vendeu a mais do que
  comprou; no total, o mesmo que se o primeiro tivesse vendido direto.
- Freio do § 5º: Maria compra novo por R$ 500 mil e vende a uma empresa por R$ 600 mil um ano
  depois. Sem provar o IR, o redutor da empresa fica em R$ 500 mil.
- Permuta (§ 5º-A): o redutor do contribuinte nunca fica negativo.

**Transição:**
- **O fator do art. 488 é exatamente a parte do ICMS que ainda existe em cada ano** (ADCT
  arts. 128 e 129, módulo `Reforma`), de 2027 a 2032.
- Aluguel residencial antigo: os 3,65% fixos só compensam acima de R$ 20.160/19 ≈ R$ 1.061 por mês;
  abaixo, o regime normal com o redutor de R$ 600 é mais barato. No comercial, o fixo é mais barato
  sempre que a alíquota padrão passa de 12,17%.
- Casa de R$ 200 mil no RET: R$ 4.160; na faixa social, R$ 1.060.

## Nossa leitura

1. **O § 2º, II, do art. 251 fala só da receita.** Diz que a pessoa física vira contribuinte no
   próprio ano se o aluguel passar de R$ 288 mil, sem repetir "mais de 3 imóveis". Pela letra,
   quem tem 3 salas que rendem R$ 300 mil entra no mesmo ano, embora pelo § 1º nunca entraria.
   A outra leitura exige também os 4 imóveis. O módulo tem as duas (`Leitura`).
2. **Venda com prejuízo.** A lei não diz o que acontece se o redutor de ajuste passar do preço.
   Lemos que a base fica em zero e a sobra se perde, porque o art. 301 (base negativa para depois)
   não inclui imóveis.
3. **Remissão a texto revogado.** O art. 252, § 7º, aponta para o art. 57, § 4º, que a LC 227
   revogou. A regra foi para o art. 4º, § 6º (imóvel da pessoa física contribuinte fora da
   atividade dela segue a regra de não contribuinte). O efeito continua; o texto ficou errado.
4. **O aluguel efetivo.** Com 28%, nenhum aluguel residencial paga mais que 8,4%; um aluguel de
   R$ 2.000 paga 5,88%. A temporada (Airbnb) paga 16,8% sobre o valor todo. A diferença empurra
   quem aluga por temporada para contratos de mais de 90 dias.
5. **Imóvel novo barato pode dar dinheiro de volta à construtora.** Material comprado com 28% e
   venda com 14% sobre preço − terreno − R$ 100 mil: se o material passa de metade dessa base, o
   saldo é credor e a lei manda devolver (art. 262, § 3º).
6. **Dividir para não pagar.** O limite é por pessoa (CPF) e a copropriedade divide a receita. Um
   casal pode ter até R$ 480 mil de aluguel no ano sem pagar. Doar a filhos não reinicia o prazo
   de 5 anos das vendas (§ 4º), mas divide a receita e a contagem de imóveis do aluguel.
7. **Usado de pessoa física não paga nada.** O IBS/CBS no imóvel pesa sobre o novo (e o lote) e
   sobre quem vive disso. Quem compra usado de outra pessoa física paga só o ITBI.

## Falta

- O regulamento (Decreto 12.955/2026): o que é "imóvel distinto" e "novo", o valor de referência.
- Os valores corrigidos pelo IPCA (R$ 240 mil, R$ 100 mil, R$ 30 mil, R$ 600).
- A alíquota de cada ano de 2027 a 2032 (só a CBS cheia, o IBS em transição) para comparar com os
  fixos de 3,65% e 2,08%.
- Cessão de direitos e corretagem (art. 255, §§ 3º e 4º), leilão (art. 263, § 1º), sociedade em
  conta de participação (art. 264) e fundos imobiliários (art. 26), não modelados.
- O RET comparado com o regime normal por inteiro, com o imposto do material que fica no custo.
