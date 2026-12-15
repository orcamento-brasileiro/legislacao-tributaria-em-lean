# PIS/Cofins e IPI ([Legislacao/PisCofins.lean](Legislacao/PisCofins.lean), [Legislacao/Ipi.lean](Legislacao/Ipi.lean))

Três tributos federais sobre o que as empresas vendem. O PIS e a Cofins pegam a receita de quase
toda empresa. O IPI pega o produto que sai da indústria. Os três estão no fim: o PIS e a Cofins
acabam em 2027, trocados pela CBS, e o IPI vai a zero em 2027, menos numa parte dos produtos da
Zona Franca de Manaus.

Para compilar só estes módulos: `lake env lean Legislacao/PisCofins.lean` e
`lake env lean Legislacao/Ipi.lean`. Os dois não importam nada e ainda não estão no
`Legislacao.lean`.

## Textos lidos (todos no Planalto, em 15/12/2026)

- **Constituição:** art. 153, § 3º (IPI seletivo, não cumulativo, sem imposto na exportação);
  art. 195, I, "b", e § 12 (Cofins; a lei define quem é não cumulativo); art. 239 (PIS); ADCT
  art. 126 (o que muda em 2027).
- **PIS/Cofins cumulativo:** Lei 9.715/1998, art. 8º (PIS de 0,65%); Lei 9.718/1998, arts. 2º, 3º,
  8º, 13 e 14 (base, Cofins de 3%, limite do lucro presumido).
- **PIS/Cofins não cumulativo:** Lei 10.637/2002 (PIS), arts. 1º a 5º e 8º; Lei 10.833/2003
  (Cofins), arts. 2º, 3º, 6º e 10.
- **Monofásico:** Lei 10.147/2000, arts. 1º e 2º (remédios e cosméticos).
- **Crédito mantido na alíquota zero:** Lei 11.033/2004, art. 17.
- **IPI:** Lei 4.502/1964, arts. 13, 14 e 25; Regulamento do IPI (Decreto 7.212/2010), arts. 2º,
  18, 24, 81, 95, 225 a 228, 237, 238 e 256.
- **IPI em 2027:** LC 214/2025, arts. 454 e 455.

Nenhuma notícia foi usada.

## A lei diz

### PIS e Cofins

**Dois regimes.**

- **Cumulativo:** 0,65% de PIS + 3% de Cofins = **3,65%** sobre a receita, sem descontar nada.
- **Não cumulativo:** 1,65% + 7,6% = **9,25%** sobre a receita, descontando 9,25% do que a empresa
  comprou com direito a crédito: mercadoria para revender, insumo, energia, aluguel pago a outra
  empresa, máquinas (Lei 10.637, art. 3º). Salário pago a pessoa física não dá crédito (§ 2º, I).
  Só dá crédito a compra de empresa do país (§ 3º).

**O crédito é a alíquota do comprador sobre o valor da compra** (art. 3º, § 1º). Não importa
quanto o fornecedor pagou.

**Quem fica em cada regime.** Vem junto com a escolha do imposto de renda: lucro presumido ou
arbitrado fica no cumulativo; lucro real vai ao não cumulativo (Lei 10.637, art. 8º; Lei 10.833,
art. 10). O Simples paga tudo numa guia só. Pode ir ao presumido quem vendeu até R$ 78 milhões no
ano anterior (Lei 9.718, art. 13); acima disso, ou se for banco, factoring etc., é obrigado ao
lucro real (art. 14). Mesmo no lucro real, algumas receitas ficam no cumulativo: telecomunicações,
transporte coletivo, hospitais, escolas e outras (Lei 10.833, art. 10, VII em diante).

**Exportação:** não paga. A empresa usa o crédito para abater outros tributos ou pede de volta em
dinheiro (Lei 10.637, art. 5º).

**Alíquota zero ou isenção:** quem compra não credita (art. 3º, § 2º, II), mas quem vende mantém
o crédito das compras (Lei 11.033, art. 17).

**Monofásico:** em alguns produtos, só o fabricante ou o importador paga, a uma alíquota mais
alta, e o resto da cadeia tem alíquota zero. Remédios: 2,1% + 9,9% = 12%. Cosméticos e higiene:
2,2% + 10,3% = 12,5% (Lei 10.147, arts. 1º e 2º). Quem compra para revender não credita (Lei
10.637, art. 3º, I, "b").

**Zona Franca de Manaus:** a indústria da ZFM que vende a uma empresa do não cumulativo fora dela
paga 0,65% + 3% (Lei 10.637, art. 2º, § 4º; Lei 10.833, art. 2º, § 5º). A empresa que compra
credita 1% + 4,6% = 5,6% (Lei 10.637, art. 3º, § 12; Lei 10.833, art. 3º, § 17, III).

**2027:** o PIS e a Cofins "serão extintas" (ADCT art. 126, II), no lugar da CBS.

### IPI

**Seletivo** "em função da essencialidade do produto" (CF art. 153, § 3º, I). A alíquota de cada
produto está na TIPI. "NT" na TIPI quer dizer que o produto está fora do IPI; "0" quer dizer que
está dentro, com alíquota zero (RIPI art. 2º).

**Por fora:** a alíquota vai sobre o valor da operação (preço, frete e despesas cobradas do
comprador), e o IPI vem somado na nota (Lei 4.502, arts. 13 e 14).

**Não cumulativo:** a indústria recolhe o IPI das saídas do mês menos o IPI das compras de
matéria-prima, produto intermediário e embalagem (CF § 3º, II; Lei 4.502, art. 25; RIPI
arts. 225 e 226). O saldo credor passa ao mês seguinte; o que vem de insumo de produto isento, de
alíquota zero ou exportado pode abater outros tributos ou voltar em dinheiro (RIPI art. 256).

**Quem paga:** importador, indústria e os "equiparados a industrial" (RIPI art. 24). A loja não
paga nem credita.

**Exportação:** imune (CF § 3º, III), com o crédito das compras mantido (RIPI art. 238).

**Simples:** quem compra de indústria do Simples não credita (RIPI art. 228).

**Atacadista que não é contribuinte:** a indústria que compra dele credita a alíquota sobre metade
do valor (RIPI art. 227).

**Zona Franca:** produto feito lá, com projeto aprovado, é isento em todo o país, menos armas,
fumo, bebida alcoólica, carro de passeio e perfumes (RIPI art. 81, II). Produto feito na Amazônia
Ocidental com matéria-prima regional é isento, e quem compra credita o IPI "como se devido fosse"
(arts. 95, III, e 237).

**2027:** o IPI vai a zero, "exceto em relação aos produtos que tenham industrialização
incentivada na Zona Franca de Manaus" (ADCT art. 126, III, "a"), e "não incidirá de forma
cumulativa" com o Imposto Seletivo ("b"). A LC 214, art. 454, leva a zero também os produtos
feitos na Zona Franca com alíquota abaixo de 6,5% na TIPI de 31/12/2023, menos os de informática.

## O órgão diz

Nada lido ainda. Ficam para ler:

- a Instrução Normativa RFB 2.121/2022, que junta as regras do PIS/Cofins, e o que a Receita
  considera "insumo";
- se compra de empresa do Simples dá crédito de PIS/Cofins (a lei não fala; a Receita tem
  respostas a consultas sobre isso);
- as decisões do STF sobre o ICMS fora da base do PIS/Cofins (Tema 69) e sobre o crédito de IPI
  de insumo isento da Zona Franca (Tema 322);
- a lista de produtos que o Executivo vai publicar com o IPI a zero em 2027 (LC 214, art. 454,
  § 3º).

## Provado no Lean

### PIS/Cofins

- **Empate entre os regimes, numa empresa.** O não cumulativo pesa menos exatamente quando as
  compras com crédito passam de 112/185 da receita (60,5%). Ou seja: quando o que a empresa
  acrescenta é menos de 73/185 da receita (39,5%). Exemplos: uma loja que vende R$ 1 milhão e
  comprou R$ 700 mil paga R$ 36.500 no cumulativo e R$ 27.750 no não cumulativo. Um escritório que
  vende R$ 1 milhão com só R$ 100 mil de compras com crédito (o resto é salário) paga R$ 36.500
  contra R$ 83.250.
- **Os arts. 13 e 14 da Lei 9.718 se encaixam.** Toda empresa ou pode ir ao presumido ou é
  obrigada ao real, nunca as duas coisas. Com exatamente R$ 78 milhões, ainda pode o presumido.
- **Sem cascata no não cumulativo.** Numa cadeia de qualquer tamanho só de empresas do lucro
  real, o governo arrecada 9,25% do preço da última venda.
- **Cascata no cumulativo.** Numa cadeia só de empresas do presumido, arrecada 3,65% de cada
  venda, somadas. Exemplo: vendas de R$ 100, R$ 300 e R$ 500. Todos no presumido: R$ 32,85. Todos
  no lucro real: R$ 46,25. Nessa cadeia curta o não cumulativo arrecada mais. Os dois empatam
  quando a soma de todas as vendas é 185/73 (2,53 vezes) da última.
- **O crédito não olha o fornecedor.** Comprar de empresa do presumido (que pagou 3,65%) dá o
  mesmo crédito de 9,25%. Nessa cadeia de duas etapas o governo arrecada 9,25% da venda final
  **menos** 5,6% da primeira. No caminho contrário (lucro real vende ao presumido), soma: 9,25% da
  primeira **mais** 3,65% da segunda.
- **Alíquota zero no meio.** Se a empresa de alíquota zero consegue usar o crédito, nada muda no
  fim: a seguinte paga 9,25% sem crédito. Se o crédito fica parado, o imposto de antes fica preso
  no preço e a cadeia arrecada a mais.
- **Alíquota zero no fim e exportação.** Com o crédito devolvido, o produto sai sem PIS/Cofins.
  Exportador do presumido não tem crédito: o produto sai com 3,65% de cada venda anterior dentro
  do preço.
- **Monofásico.** Só o fabricante paga, e distribuidora e farmácia não pagam nem creditam. Nos
  remédios (12% no fabricante), o monofásico arrecada mais que uma cadeia toda no lucro real se o
  preço da farmácia for até 48/37 do preço de fábrica (29,7% acima). Com margem maior, arrecada
  menos.
- **Zona Franca.** A ZFM paga 3,65% e quem compra credita 5,6%. Nessa etapa o governo arrecada
  −1,95% do preço: devolve mais do que recebeu.

### IPI

- **"NT" e "0%"** dão o mesmo imposto, zero, mas só o "0%" está dentro do IPI.
- **Por fora:** com 10% sobre R$ 1.000, a nota fecha em R$ 1.100.
- **Sem cascata.** Numa cadeia só de indústrias, mesmo com alíquotas diferentes em cada etapa, o
  governo arrecada a alíquota do último produto sobre o valor da última saída industrial. As
  alíquotas do meio não pesam no total.
- **A loja não muda nada.** O que o varejo acrescenta no preço não paga IPI.
- **Crédito acumulado.** Insumo de R$ 100 a 15% e produto de R$ 200 a 5%: a indústria tem R$ 15 de
  crédito e R$ 10 de débito, e sobram R$ 5. Se o saldo volta, a cadeia arrecada R$ 10; se fica
  parado, R$ 15.
- **Isenção no meio** não cria cascata, se a indústria isenta usar o crédito. **Exportação** e
  isenção no fim: o produto sai sem IPI, se o crédito volta.
- **Simples no meio: cascata.** Tudo se soma, porque ninguém credita.
- **Atacadista não contribuinte:** com 10%, vendas de R$ 100, R$ 160 e R$ 400, o governo fica
  com R$ 42, e não com os R$ 40 de uma cadeia sem ele. O crédito de metade do valor não bate com o
  imposto pago antes.
- **Zona Franca.** O mesmo produto paga a alíquota se feito em São Paulo e nada se feito na ZFM.
  O insumo regional da Amazônia Ocidental dá crédito sem imposto pago: a cadeia arrecada a
  alíquota final **menos** esse crédito.
- **2027.** Na regra do módulo (nossa leitura, abaixo), só sobra IPI em produto que a Zona Franca
  faz; produto da ZFM com alíquota abaixo de 6,5% vai a zero, menos informática.

## Nossa leitura (não é fato)

- **O regime do PIS/Cofins não é uma escolha separada.** Vem com a do imposto de renda. Então o
  empate de 39,5% não decide sozinho: a empresa tem de somar IRPJ, CSLL, PIS e Cofins (ver
  `LucroEmpresas.lean`).
- **O não cumulativo não arrecada sempre menos.** A alíquota é 2,5 vezes maior. Em cadeia curta,
  ou em empresa de serviço com pouca compra, arrecada mais que o cumulativo.
- **Em 2027 o IPI vira uma cerca da Zona Franca.** O ADCT leva a zero o IPI dos produtos sem
  "industrialização incentivada" na ZFM; o produto feito lá continua isento. Então quem ainda paga
  IPI é quem fabrica **fora** da ZFM um produto que a ZFM também faz. O módulo junta o ADCT e o
  art. 454 assim; o "conforme critérios estabelecidos em lei complementar" pode ter outros
  detalhes que não lemos (por exemplo o art. 455, produtos novos na ZFM com IPI mínimo de 6,5%).
- **IPI e Imposto Seletivo.** O ADCT diz que um "não incidirá de forma cumulativa" com o outro. O
  módulo lê isso como: produto que paga IS não paga IPI. Não conferimos como a LC 214 regulou.
- **A seletividade não tem régua.** A Constituição diz "em função da essencialidade", mas não diz
  como medir. O módulo só escreve a condição: produto mais essencial não pode ter alíquota maior.

## Atenção

- **Fica de fora:** o PIS/Cofins na importação (Lei 10.865/2004), o crédito presumido do agro,
  a substituição tributária, o ICMS fora da base (Lei 10.637, art. 1º, § 3º, XIV, e art. 3º, § 2º,
  III), o regime de cada receita de uma mesma empresa (rateio), o IPI na importação, a suspensão
  do IPI, as regras de crédito de máquinas e o IPI na base do ICMS.
- **A ZFM do PIS/Cofins está só num caso:** venda a empresa do não cumulativo fora da ZFM. Na
  venda a empresa do presumido ou do Simples, a ZFM paga 1,3% + 6% e o comprador não credita.
- **Números de exemplo:** preços das cadeias, alíquotas de IPI dos exemplos (15%, 5%, 10%, 20%,
  30%) e os valores das empresas. As alíquotas de PIS/Cofins (0,65%, 3%, 1,65%, 7,6%, 12%, 5,6%)
  e o limite de R$ 78 milhões são os da lei.
- **"Crédito volta" é uma hipótese.** Nas contas com `ressarce`, o saldo credor é usado ou
  devolvido. Na prática a devolução tem prazo, fila e condições (RIPI art. 258; Lei 10.637,
  art. 5º, § 2º). O módulo mostra os dois casos: com e sem a volta.
