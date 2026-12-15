# O Imposto Seletivo ([Legislacao/Seletivo.lean](Legislacao/Seletivo.lean))

O "imposto do pecado": a União cobra a mais sobre o que faz mal à saúde ou ao meio ambiente.
Começa em 2027, no lugar do IPI (o IPI vai a zero, menos nos produtos da Zona Franca de Manaus).

Para compilar só este módulo: `lake env lean Legislacao/Seletivo.lean` ou
`lake build Legislacao.Seletivo`. Ele ainda não está no `Legislacao.lean`.

## Textos lidos (todos no Planalto, em 15/12/2026)

- **Constituição:** art. 153, VIII e § 6º (o imposto e suas regras); art. 156-A, § 1º, IX (o IBS
  não entra na base do IS); art. 159, I, II e § 3º (repartição); art. 62, § 2º (medida provisória
  sobre imposto); ADCT art. 126 (o IPI vai a zero em 2027).
- **LC 214/2025, já com as mudanças da LC 227/2026:** Livro II, arts. 409 a 438 (o IS inteiro);
  art. 12 (base do IBS e da CBS); arts. 149 e 420 (carro de taxista e de pessoa com deficiência);
  arts. 477 a 479 (a compensação pela troca do IPI).
- **Medida Provisória 1.399, de 4/11/2026:** as alíquotas de 2027 (Anexos I a VI).
- **Decreto 12.549/2025, art. 3º, parágrafo único:** a alíquota de carro calculada pelas tabelas
  nunca fica abaixo de 0%. A MP manda usar esse artigo (art. 3º, § 2º, I).
- **PL 6.155/2026, autógrafo enviado à sanção em 11/12/2026** (lido na Câmara, que guarda o
  documento assinado): o Capítulo IV (arts. 17 a 34 e Anexos I a VI) repete o texto da MP sobre o
  IS, com os mesmos números. Só os artigos mudam de número: MP art. 3º = PL art. 19, 4º = 20,
  5º = 21, 6º = 22, 7º = 23, 8º = 24. O PL também cria a CIDE-Digital e mexe em outros tributos.
- **Constituição, para a situação da MP e do PL:** art. 57 (fim da sessão legislativa), art. 62,
  § 2º, art. 66, §§ 1º e 3º (prazo da sanção) e art. 150, III, b e c, e § 1º (anterioridade).

Nenhuma notícia foi usada como fonte. Uma busca na internet só serviu para descobrir que a MP e o
PL existiam. Os textos foram lidos no Planalto, na Câmara e nos dados abertos do Senado.

## A lei diz

**Onde incide** (LC art. 409): veículos; barcos e aviões; cigarro e outros fumígenos; bebida
alcoólica; bebida açucarada; minérios; apostas ("concursos de prognósticos e fantasy sport").
Fumo e bebida alcoólica só pagam na embalagem que vai para o consumidor (§ 2º). Não incide sobre
energia elétrica e telecomunicações (CF art. 153, § 6º, I; LC art. 413, II), nem sobre o que tem
alíquota reduzida pela EC 132 (art. 413, III), nem sobre exportações (CF art. 153, § 6º, I). Mas,
"na extração, o imposto será cobrado independentemente da destinação" (§ 6º, VII).

**Uma vez só, sem crédito** (CF art. 153, § 6º, II; LC art. 410): paga o fabricante na primeira
venda, o importador ou quem extrai (art. 424). Ninguém desconta o IS que veio antes.

**Por fora, mas dentro do IBS/CBS.** O IS não entra na própria base (CF § 6º, III), nem o IBS e a
CBS entram nela (CF art. 156-A, § 1º, IX; LC art. 417, I). O contrário é diferente: o IS **entra**
na base do IBS, da CBS, do ICMS e do ISS (CF § 6º, IV; LC art. 12 não o tira da base).

**Alíquota sobre o valor e/ou por unidade** (CF § 6º, VI). No cigarro e na bebida alcoólica, as
duas somadas; a da bebida vai pelo álcool que ela contém, teor vezes volume (LC art. 422, § 1º).
Minério: no máximo 1% pela Constituição (§ 6º, VII) e 0,25% pela LC (art. 422, § 2º).

**Alíquotas de 2027** (MP 1.399; o PL 6.155 repete os mesmos números): refrigerante 2,6%;
cerveja 4,2%; vinho 8%; cachaça 20%; outros destilados 24%; cigarro 66,7% sobre 15% do preço de varejo mais R$ 3,50 por vinte cigarros;
outros fumígenos 37,5%; apostas 0,5% da receita da casa (art. 7º); minério 0% até o fim de 2027
(art. 6º, III). Carro: 6,3% mais ou menos cinco ajustes (combustível, eficiência, potência,
segurança, reciclagem), nunca abaixo de 0, vezes 1,21. Em 2027 a parte por unidade da bebida é
zero (art. 6º, II). Caminhão e veículo de polícia e das Forças Armadas não pagam (art. 5º).

**Para quem é a receita** (CF art. 159): o IS se divide como o IPI. Metade vai a estados e
cidades pelo FPE e pelo FPM (inciso I), e 10% aos estados que exportam produtos industrializados,
que passam um quarto disso às suas cidades (inciso II e § 3º).

**A compensação** (LC arts. 477 a 479): de 2027 em diante, se o IPI que sobra mais o IS
entregarem a estados e cidades menos que um valor de referência, a União paga a diferença, mês a
mês. A referência de 2027 é a média do que o IPI entregou de 2022 a 2026, corrigida, mais o IPCA,
mais 2%. Depois, cresce junto com a CBS. O TCU publica o número.

## O órgão diz

Nada lido ainda. Ficam para ler: a exposição de motivos da MP 1.399 (Ministério da Fazenda),
que explica os fatores de conversão, e os valores de referência que o TCU vai publicar a partir de
2027 (LC art. 478, § 3º).

## Provado no Lean

- **Exportação.** Carro, bebida ou cigarro exportado não paga. Minério extraído paga mesmo se for
  exportado. Energia e telefone nunca pagam. Bebida a granel não paga.
- **Uma vez só.** Numa cadeia de qualquer tamanho, o IS é a alíquota vezes o preço da primeira
  venda. Exemplo com cerveja a 4,2%: fábrica a R$ 100, distribuidor a R$ 130, bar a R$ 200. O IS
  é R$ 4,20; se cada venda pagasse de novo, seriam R$ 18,06.
- **Imposto sobre imposto.** O IBS/CBS cobrado sobre o IS é sempre a alíquota do IBS/CBS vezes o
  IS. O preço final é o preço sem tributos × (1 + IS) × (1 + IBS/CBS). Com IBS/CBS de 28% (número
  de exemplo; a alíquota real só fica pronta em 2033), num destilado de R$ 100 sem tributos: IS de
  R$ 24, IBS/CBS de R$ 34,72, dos quais R$ 6,72 são imposto sobre o IS. O consumidor paga
  R$ 158,72, e 37% disso são tributos. No refrigerante, o imposto sobre o IS é R$ 0,73.
- **Bebida pelo álcool.** Pela regra da LC, uma cerveja de 1 litro a 5% e 125 ml de cachaça a 40%
  têm o mesmo álcool e pagariam a mesma parte por unidade. Em 2027 essa parte é zero.
- **Minério.** Com o teto da LC, de cada R$ 100 de minério no máximo R$ 0,25 vira IS; o teto da LC
  é menor que o da Constituição.
- **Cigarro.** A parte sobre o valor dá 10,005% do preço de varejo. Num maço de 20 a R$ 10 (preço
  de exemplo), o IS é R$ 4,50, ou seja, 45% do preço da prateleira, antes do IBS/CBS.
- **Carros.** Um elétrico pequeno com todos os bônus daria −2,85%; o piso deixa em 0%. Um flex de
  80 kW sem bônus paga 7,623%. Um carro a gasolina com mais de 290 kW, 23,353% (o máximo). Tanto
  faz aplicar o piso antes ou depois do fator 1,21. Na tabela de potência não há buraco, e mais
  potência nunca diminui o ajuste.
- **Degrau na potência.** De 85 kW para 85,01 kW, a alíquota sobe 0,9075 ponto sobre o preço
  inteiro. Num carro com base de R$ 100 mil, são R$ 907,50 a mais.
- **Degrau dos R$ 200 mil.** Uma pessoa com deficiência não paga IS em carro de até R$ 200 mil.
  Um centavo acima, ela paga sobre o carro inteiro, como qualquer pessoa. Com 7,623% e base de
  R$ 150 mil, são R$ 11.434,50 por um centavo. Para taxista não há teto.
- **Degrau dos pequenos produtores.** A redução vale para todas as vendas. Uma vinícola com
  50 mil litros de álcool no ano anterior paga 4,8%; com um litro a mais, 6,4% sobre tudo. Em
  R$ 1 milhão de vendas, R$ 16 mil a mais.
- **Duas regras para 250 mil litros.** O art. 6º, IV, da MP diz "não exceda" 250 mil litros, e o
  Anexo VI diz "até 250.000": com exatamente 250 mil, há redução de 10%. Já o § 1º, III, define
  pequeno produtor como quem tem volume "inferior" a 250 mil: com 250 mil, não é. O Lean prova que
  as duas regras só discordam nesse número. O PL 6.155 repete o mesmo conflito (art. 22, IV e
  § 1º, III, e Anexo VI).
- **Repartição.** Cada real de IS rende a estados e cidades o mesmo que um real de IPI. De cada
  R$ 100 de IS: R$ 25,50 vão ao FPM, R$ 21,50 ao FPE, R$ 3 aos fundos regionais e R$ 10 aos
  estados exportadores (R$ 2,50 disso às cidades deles). A União fica com R$ 40.
- **Compensação.** Somando todos os meses, o que estados e cidades recebem (o entregue mais a
  compensação) nunca fica abaixo da soma das referências. A União nunca cobra deles: o pagamento
  de cada mês é zero ou positivo. Isso vale nas duas leituras abaixo.

## Nossa leitura (não é fato)

- **Minério exportado.** O texto diz que o IS "não incidirá sobre as exportações" e que, "na
  extração", será cobrado "independentemente da destinação". Lemos a segunda frase como exceção
  da primeira: minério paga mesmo se for exportado. O módulo segue essa leitura.
- **O mês em que o IS rende mais que a referência.** O art. 477, § 2º, I, diz que a diferença
  negativa "será deduzido do montante apurado na forma do § 1º no mês subsequente". Isso pode ser
  lido de dois jeitos:
  - **A:** o negativo vai rolando até ser coberto;
  - **B:** só o negativo do mês anterior desconta, e o resto não rola.

  As contas mudam. Por exemplo: dois meses com R$ 10 acima da referência e depois um mês com
  R$ 30 abaixo. Na leitura A, a União paga R$ 10; na B, R$ 20. O texto fala no valor "apurado nos
  termos do § 1º", que é a diferença crua de cada mês, e isso puxa para B. Não sabemos qual leitura
  o TCU e o Tesouro vão usar.
- **"Produção" ou "fornecimento".** O Anexo VI da MP mede o "volume total de produção", mas o
  art. 6º, § 1º, define o "volume total de fornecimento". O módulo usa um número só.

## Atenção: de onde vêm as alíquotas de 2027

Conferido em 15/12/2026. A situação da MP veio dos dados abertos do Senado (atualizados em
14/12) e a do PL, dos dados abertos da Câmara.

**A MP 1.399 não virou lei.** Ela continua na Comissão Mista, com o relator (dep. Reginaldo
Lopes) desde 02/12. A última ação é de 03/12, um pedido de audiência pública. Nenhum parecer foi
votado. O prazo para votar vai até 12/02/2027, e o regime de urgência começa em 19/12/2026.

**O mesmo texto foi por outro caminho: o PL 6.155/2026.** A Câmara aprovou a redação final em
10/12 e mandou o projeto à sanção em 11/12 (Mensagem nº 68/2026). O Capítulo IV do PL é o texto do
IS da MP. Até os dados de hoje, a Câmara não registra sanção nem veto, e no Planalto não achamos a
lei publicada. O art. 40, III, do PL diz que o Capítulo IV produz efeitos a partir de 2/2/2027, e
o parágrafo único diz que ele vale até a lei das alíquotas de 2028 (art. 31).

- **A lei diz:**
  - CF art. 62, § 2º: medida provisória "que implique instituição ou majoração de impostos" só
    produz efeitos no ano seguinte "se houver sido convertida em lei até o último dia" do ano em
    que foi editada. O IS (art. 153, VIII) não está entre as exceções.
  - CF art. 66, §§ 1º e 3º: o presidente tem "quinze dias úteis, contados da data do recebimento"
    para vetar. Depois disso, "o silêncio [...] importará sanção".
  - CF art. 150, III, b e c: um imposto criado ou aumentado não pode ser cobrado no mesmo ano da
    lei, nem "antes de decorridos noventa dias da data em que haja sido publicada a lei". O § 1º
    não tira o IS de nenhuma das duas regras.
- **Os dados mostram:** 4/11/2026, dia da MP, mais 90 dias dá exatamente 2/2/2027, a data de
  efeito que a MP e o PL usam. Se o PL for publicado como lei em dezembro, 90 dias contados dessa
  publicação caem em março de 2027.
- **Nossa leitura (não é fato):**
  - Se o PL for sancionado e publicado até 31/12, as alíquotas de 2027 passam a ter base numa lei,
    sem depender da MP. Fixar as alíquotas pela primeira vez parece "instituição ou majoração", e
    por isso a MP sozinha não bastaria.
  - Fica uma dúvida: os 90 dias contam da MP (4/11) ou da lei nova? O texto da Constituição fala
    na data da "lei". Não achamos texto oficial que diga se vale contar da MP quando o mesmo
    conteúdo vira lei por outro projeto. Se contar da lei, o IS de fevereiro e março de 2027
    poderia ser questionado. Isso é pergunta para quem entende de direito tributário, não uma
    conclusão.
  - Há quem possa sustentar que o IS já foi instituído pela LC 214 e que a lei só detalha as
    alíquotas. Também não achamos texto oficial que decida isso.
- **Para conferir de novo:** a sanção do PL 6.155 (número da lei, data de publicação e vetos,
  sobretudo no Capítulo IV). Se houver veto em algum artigo do IS, o módulo muda.

## Outros cuidados

- **Números de exemplo:** a alíquota de 28% do IBS/CBS, o preço do maço, as bases dos carros e os
  valores da compensação. As alíquotas do IS são as da MP, iguais às do PL.
- **Fica de fora:** o atraso de dois meses no pagamento da compensação, o IS na importação (fator
  de ajuste de 1,17 e 1,45, MP art. 8º), os outros ajustes dos carros e o IPI que continua na Zona
  Franca.
