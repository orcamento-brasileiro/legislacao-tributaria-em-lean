# Imposto de importação e IOF ([Legislacao/Importacao.lean](Legislacao/Importacao.lean) e [Legislacao/Iof.lean](Legislacao/Iof.lean))

Dois impostos federais que o governo pode mudar sozinho, por decreto ou portaria, e que valem no
mesmo dia: o imposto de importação (II), cobrado sobre o que entra no país, e o IOF, cobrado sobre
empréstimo, câmbio e seguro.

Para compilar só estes módulos: `lake env lean Legislacao/Importacao.lean` e
`lake env lean Legislacao/Iof.lean`. Eles ainda não estão no `Legislacao.lean`. Os dois passam
sem `sorry` (37 teoremas).

## Textos lidos (em 15/12/2026)

**Importação**

- **Decreto-Lei 37/1966**, art. 2º, II (Planalto): a base do II é o "valor aduaneiro".
- **Regulamento Aduaneiro, Decreto 6.759/2009** (Planalto): arts. 75 e 77 (valor aduaneiro = preço
  mais frete e seguro até o porto ou aeroporto); art. 239 (base do IPI na importação = valor
  aduaneiro mais o II).
- **Lei 10.865/2004** (Planalto): arts. 7º, 8º e 9º (PIS/Cofins-Importação: 2,1% + 9,65% sobre o
  valor aduaneiro; adicional de 0,6% de Cofins em 2026 para alguns produtos; remessas de pessoa
  física e o regime simplificado não pagam).
- **Lei Complementar 87/1996**, art. 13, V e § 1º, I (Planalto), e **Constituição**, art. 155,
  § 2º, XII, "i": o ICMS da importação incide sobre tudo, inclusive sobre ele mesmo.
- **Decreto-Lei 1.804/1980**, compilado (Planalto), com as Leis 14.902/2024, 15.071/2024 e
  **15.502, de 10/09/2026** (conversão da **MP 1.357, de 12/05/2026**): o regime de tributação
  simplificada (RTS) das compras de até US$ 3.000.
- **Portaria MF 156/1999**, com a redação da **Portaria MF 1.342, de 12/05/2026** (texto
  multivigente na base de normas da Receita Federal; o Diário Oficial estava com a busca em
  manutenção).
- **Convênio ICMS 81/2023** (CONFAZ), com o Convênio 135/2024: ICMS de 17% ou 20% nas remessas.
- **Convênio ICMS 60/2018** (CONFAZ): quem recolhe o ICMS das remessas.

**IOF**

- **Lei 5.143/1966** (cria o IOF), **Lei 8.894/1994** (tetos: 1,5% ao dia no crédito, 25% no
  câmbio) e **Lei 9.718/1998**, art. 15 (teto de 25% no seguro), todas no Planalto.
- **Decreto 6.306/2007**, compilado (Planalto), com os Decretos 12.466, 12.467 e 12.499 de 2025.
  Nenhum decreto de 2026 aparece no texto compilado.

**Os dois**

- **Constituição**, art. 153, § 1º, e art. 150, § 1º.

Nenhuma notícia foi usada como fonte. Buscas na internet só serviram para achar o número da
portaria e o andamento no STF; os textos foram lidos nos sites oficiais.

## A lei diz

**O governo muda os dois impostos sozinho.** A Constituição deixa o Poder Executivo "alterar as
alíquotas" do II e do IOF "atendidas as condições e os limites estabelecidos em lei" (art. 153,
§ 1º). E nenhum dos dois precisa esperar: a regra que obriga o aumento de imposto a esperar o ano
seguinte e 90 dias "não se aplica" a eles (art. 150, § 1º). O IPI também pode mudar por decreto,
mas precisa esperar 90 dias.

### Importação comum

- **Um imposto em cima do outro.** O II é cobrado sobre o valor aduaneiro (produto + frete +
  seguro). O IPI é cobrado sobre o valor **mais o II**. O PIS e a Cofins, sobre o valor aduaneiro.
  O ICMS, sobre **tudo isso mais as despesas aduaneiras e mais ele mesmo** ("por dentro").
- **PIS/Cofins:** 2,1% e 9,65% em geral; mais 0,6% de Cofins em 2026 para roupas, calçados, couro,
  carnes e outros da lista (Lei 10.865, art. 8º, § 21-A).
- **IOF:** a empresa que paga uma importação não paga IOF de câmbio (Decreto 6.306, art. 16, I).

### Compras pela internet (até US$ 3.000)

- **Regime simplificado** (DL 1.804): o II é calculado por uma tabela, sem olhar o tipo do produto.
  Não há IPI (§ 1º) nem PIS/Cofins (Lei 10.865, art. 9º, II).
- **A tabela da lei** (§ 2º-A, de 2024): 20% até US$ 50; 60% menos US$ 20 acima.
- **O que o ministro pode fazer** (§ 2º-B, II, Lei 15.502/2026): baixar para **zero** até US$ 50 e
  para **30%** até US$ 3.000, para diferenciar correio de entrega expressa ou quem está no Programa
  Remessa Conforme de quem não está.
- **A tabela de hoje** (Portaria 156, art. 1º-B, § 2º, desde 12/05/2026), para pessoa física que
  compra de empresa do Remessa Conforme:

  | Valor (com frete e seguro) | Alíquota | Desconto |
  |---|---|---|
  | até US$ 50 | zero | — |
  | de US$ 50,01 a US$ 3.000 | 60% | US$ 30 |

- **Fora do programa:** 60% sobre tudo, "sem direito a parcela a reduzir" (art. 1º).
- **Frete conta:** o frete e o seguro entram no valor que decide a faixa (art. 1º, § 4º).
- **Dividir a compra é proibido:** a remessa "fracionada ... visando a elidir" os tributos pode ser
  perdida (DL 37, art. 105, XVI); o governo pode criar limites contra isso (DL 1.804, § 2º-F).
- **ICMS:** cada estado cobra 17% ou 20% (Convênio 81/2023), e a Lei Kandir manda cobrar por dentro.

### IOF

- **Empréstimo** (Decreto 6.306, art. 7º): 0,0082% ao dia para pessoa física e, desde o Decreto
  12.499/2025, também para empresa; mais 0,38% de uma vez só (§ 15). A parte diária conta no
  máximo 365 dias (§ 1º). Num empréstimo parcelado, cada parcela de principal paga só os dias até
  ser devolvida. Empresa do Simples (e MEI) em operação de até R$ 30 mil paga 0,00274% ao dia
  (inciso VI). O teto da lei é 1,5% **ao dia** (Lei 8.894, art. 1º).
- **Câmbio** (art. 15-B, redação do Decreto 12.499): 3,5% para compra com cartão no exterior,
  saque no exterior, cartão pré-pago, dinheiro vivo e envio para conta própria lá fora; 1,1% para
  investir lá fora; 0,38% para outras entradas; zero para exportação; isento para pagar importação
  (art. 16, I). Teto da lei: 25% (Lei 8.894, art. 5º).
- **Seguro** (art. 22): vida 0,38%; plano de saúde 2,38%; os demais (carro, casa) 7,38%; zero para
  resseguro, seguro-garantia e outros. VGBL de pessoa física, de 2026 em diante: zero até
  R$ 600 mil aportados no ano, somando todas as seguradoras, e 5% sobre o que passar. Teto da lei:
  25% (Lei 9.718, art. 15).

## O órgão diz

- **Receita Federal** (Manual de Encomendas Internacionais, atualizado em 23/09/2026): mostra a
  mesma tabela, "desde 12/05/2026": zero até US$ 50; 60% com US$ 30 de desconto acima.
- **Ministério da Fazenda** (exposição de motivos da MP 1.357, na Câmara dos Deputados): diz que a
  mudança "não ocasiona renúncia de receitas tributárias". A mesma exposição explica que o objetivo
  é dar incentivo às empresas para aderir ao Remessa Conforme.
- **Correios** (comunicado de 13/05/2026): as novas regras entram nos sistemas depois que as
  plataformas de venda se ajustarem.
- **STF** (notícia do próprio tribunal, julho de 2025): o ministro Alexandre de Moraes, na ADC 96
  (e ADIs 7827 e 7839), devolveu a validade do Decreto 12.499 desde a data em que foi publicado,
  menos a parte que tratava o "risco sacado" como empréstimo. A decisão era individual e ia ao
  plenário.

## Provado no Lean

**ICMS por dentro**

- **O ICMS por dentro sempre pesa mais do que a alíquota escrita** (para qualquer alíquota entre 0
  e 100%). Sobre o valor sem ICMS, 17% viram 20,48%; 18% viram 21,95%; 20% viram 25%.
- O preço final com ICMS é sempre o valor sem ICMS dividido por (1 − alíquota).

**Importação comum** (exemplo: II 20%, IPI 10%, PIS/Cofins gerais, ICMS 18%; II e IPI de verdade
dependem do produto)

- **R$ 100 viram R$ 175,30.** II R$ 20; IPI R$ 12 (R$ 2 disso é IPI sobre o II); PIS R$ 2,10;
  Cofins R$ 9,65; ICMS R$ 31,55, o maior de todos. Os tributos somam R$ 75,30: 43% do custo final.
- **A soma das alíquotas engana:** 20 + 10 + 2,1 + 9,65 + 18 = 59,75%, mas a carga é 75,30% do
  valor do produto. Os R$ 15,55 de diferença vêm do imposto sobre imposto.
- O custo final é sempre exatamente a base do ICMS.

**Compras pela internet**

- **Não há degrau em US$ 50.** "60% menos US$ 30" é o mesmo que 60% só sobre o que passa de
  US$ 50. Um dólar a mais nunca custa mais de 60 centavos de II. A regra de 2024 (20% e 60% menos
  US$ 20) também não tinha degrau. Nem o preço final tem: com ICMS de 17%, cada dólar a mais custa
  no máximo US$ 1,93.
- **Quanto viram, com ICMS de 17% / 20%:**

  | Compra | Total com 17% | Total com 20% |
  |---|---|---|
  | US$ 50, no programa | US$ 60,24 | US$ 62,50 |
  | US$ 100, no programa | US$ 156,63 | US$ 162,50 |
  | US$ 100, fora do programa | US$ 192,77 | US$ 200,00 |

- **O degrau de verdade é estar ou não no programa:** até US$ 50, fora paga 60% de II e dentro
  paga zero; acima de US$ 50, a diferença é sempre US$ 30.
- **A mudança de maio de 2026 só baixou o II:** 20% a menos até US$ 50 e US$ 10 a menos acima.
- A alíquota efetiva do II sobe com o valor e nunca chega a 60%: 30% em US$ 100, 59% em US$ 3.000.
- **O frete conta:** um produto de US$ 45 com US$ 6 de frete paga US$ 0,60 de II.
- **Por que a lei proíbe dividir a compra:** uma compra de US$ 50 a US$ 100 dividida em duas
  metades deixa de pagar todo o II.
- Até US$ 50, com ICMS de 20%, o total é sempre o preço mais 25%.

**IOF**

- **O IOF de um empréstimo nunca passa do teto**, qualquer que seja o número de parcelas ou o prazo.
  O teto é 3,373% do valor emprestado para pessoa física e para empresa, e 1,3801% para empresa do
  Simples em operação de até R$ 30 mil. Depois de um ano, o IOF para de crescer.
- **Empréstimo pessoal de R$ 10.000 pago de uma vez:**

  | Prazo | IOF |
  |---|---|
  | 30 dias | R$ 62,60 |
  | 90 dias | R$ 111,80 |
  | 180 dias | R$ 185,60 |
  | 1 ano | R$ 337,30 |
  | 2 anos | R$ 337,30 (o teto) |

- **No prazo curto, quem pesa é o 0,38% fixo:** em 30 dias, os R$ 38 do adicional são mais de 60%
  do IOF.
- **Parcelado paga menos:** R$ 10.000 em 12 parcelas mensais iguais de principal pagam R$ 197,90;
  em 24 parcelas, R$ 267,60 (as parcelas depois do 12º mês contam só 365 dias).
- **Degrau dos R$ 30 mil no Simples:** um empréstimo de um ano de R$ 30.000 paga R$ 414,03; um de
  R$ 30.000,01 paga R$ 1.011,90. Um centavo a mais custa R$ 597,87.
- A taxa diária de hoje é menos de 1/182 do máximo da lei.
- **Viagem:** cartão de crédito, saque, pré-pago e dinheiro vivo pagam os mesmos 3,5%. Gastar
  R$ 1.000 lá fora custa R$ 35. Mandar R$ 10.000 para conta própria lá fora custa R$ 350; para
  investir, R$ 110. Todas as alíquotas de câmbio e de seguro estão abaixo do teto de 25%.
- **Seguro:** carro de R$ 3.000 por ano paga R$ 221,40; plano de saúde de R$ 1.000 por mês paga
  R$ 23,80 por mês; seguro de vida de R$ 100 paga R$ 0,38.
- **VGBL:** não há degrau nos R$ 600 mil (os 5% são só sobre o excesso). Quem aporta R$ 1 milhão no
  ano paga R$ 20 mil.

## Nossa leitura (não é fato)

- **ICMS das remessas por dentro.** O Convênio 81 fala em carga "equivalente a 17% ... ou a 20%".
  Lemos que o estado aplica essa alíquota por dentro, como manda a Lei Kandir (art. 13, § 1º, I).
  Não lemos as leis de cada estado. Se algum estado cobrar por fora, o total da remessa fica menor
  (US$ 50 viram US$ 58,50 com 17%, em vez de US$ 60,24).
- **Compra no cartão em dólar paga IOF também.** Se a loja cobra em moeda estrangeira no cartão
  daqui, a operação cai no art. 15-B, VII (3,5%), e não na isenção da importação (art. 16, I), que
  é para quem fecha câmbio para pagar a importação. Se a loja cobra em reais, não há câmbio do lado
  de quem compra. O módulo de importação não soma esse IOF.
- **"Sem renúncia de receita".** O Ministério diz que zerar o II até US$ 50 não reduz a
  arrecadação. Pelas contas do módulo, cada compra de até US$ 50 no programa deixa de pagar 20% de
  II, e cada compra acima paga US$ 10 a menos. Se não há perda, ela teria de vir de mais compras
  ou de mais empresas no programa. Não temos os dados para conferir isso.
- **O teto do empréstimo** vale para empréstimo com principal definido (art. 7º, § 1º). Cheque
  especial e rotativo são cobrados sobre o saldo de cada dia, outra conta, que não está no módulo.

## Atenção

- **Tudo pode mudar sem aviso.** O II das remessas mudou por portaria numa noite (12/05/2026), e o
  IOF mudou três vezes em 2025. O ministro ainda pode baixar a faixa de cima para 30% sem nova lei.
- **IOF e o STF:** o Congresso suspendeu os decretos de 2025 (Decreto Legislativo 176/2025), e o
  ministro Alexandre de Moraes devolveu o Decreto 12.499 (ADC 96), menos o "risco sacado". Não
  conferimos se o plenário do STF já julgou. As alíquotas do módulo são as do texto do Planalto,
  que mostra a redação do 12.499 com a nota "Vide ADC 96".
- **Números de exemplo:** as alíquotas de II (20%) e IPI (10%) da importação comum, os valores
  das compras, dos empréstimos e dos seguros. As alíquotas das remessas e do IOF são as dos textos.
- **Reforma tributária:** em 2026 a CBS (0,9%) e o IBS (0,1%) de teste também existem (LC 214,
  arts. 343 e 346), e em 2027 a CBS toma o lugar do PIS/Cofins-Importação. O módulo usa as regras
  de 2026 sem a CBS/IBS de teste.
- **Fica de fora:** a tabela de II e IPI por produto (TEC e TIPI), a taxa do Siscomex e o AFRMM (o
  módulo deixa um campo para essas despesas, mas os exemplos usam zero), a importação acima de
  US$ 3.000 por pessoa física, o IOF de títulos e de ouro, cheque especial e rotativo, e a
  devolução do II quando a compra é desfeita (DL 1.804, art. 2º-B).
