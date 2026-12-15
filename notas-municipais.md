# Os impostos das prefeituras ([Legislacao/Municipais.lean](Legislacao/Municipais.lean))

ISS (serviços), IPTU (imóvel), ITBI (compra de imóvel), taxas e a contribuição da iluminação
(COSIP). O ISS acaba em 2033 e vira IBS. O IPTU, o ITBI, as taxas e a COSIP continuam.

Para compilar só este módulo: `lake env lean Legislacao/Municipais.lean`. Ele ainda não está no
`Legislacao.lean`.

## Textos lidos (15/12/2026)

- **Constituição** (cópia do Planalto): art. 145, II e § 2º (taxas); art. 149-A (COSIP); art. 156,
  I a III e §§ 1º a 3º; art. 182, § 4º; ADCT arts. 88, 128 e 129.
- **LC 116/2003** (Planalto, texto com todas as mudanças): arts. 3º, 4º, 7º, 8º, 8º-A, 8º-B e 10.
- **Decreto-Lei 406/1968**, art. 9º, §§ 1º e 3º, e a lista de serviços anexa (itens 32 a 34).
- **Estatuto da Cidade** (Lei 10.257/2001), art. 7º.
- **CTN**, arts. 32 a 42 e 82-A, já com a **LC 227/2026** (lida no Planalto, na lei e no CTN
  compilado), e a **Mensagem de veto 36/2026**.
- **STJ**, página oficial do Tema 1113 (base do ITBI).
- **STF**: página do Tema 1124 e duas notícias do próprio STF sobre ele (17/02/2021 e 31/08/2022);
  notícia do STF de 09/06/2023 sobre a ADPF 499 e as ADIs 5835 e 5862 (local do ISS); páginas dos
  Temas 44 (COSIP) e 918 (ISS fixo de advogados), que mostram título e situação, mas não a tese;
  caderno oficial das Súmulas Vinculantes (19, 29 e 41).
- **São Paulo**, textos publicados no site da Câmara Municipal: Lei 13.250/2001 (como as faixas do
  IPTU funcionam), Lei 15.889/2013, arts. 3º a 9º (tabelas e trava), Lei 18.330/2025, arts. 2º a 4º
  (isenção e desconto de 2026). Página "Entenda o Cálculo do IPTU (Regras a partir de 2026)" da
  Secretaria da Fazenda.

Nenhuma notícia de imprensa foi usada. As notícias citadas são do site do STF.

## A lei diz

### ISS

- **Alíquota:** no máximo 5% (LC 116, art. 8º) e no mínimo 2% (art. 8º-A). O mínimo vale para a
  carga de verdade: a cidade não pode chegar abaixo de 2% "direta ou indiretamente", nem por
  "redução de base de cálculo" ou crédito (§ 1º). Só três serviços escapam: obras (7.02 e 7.05)
  e ônibus da cidade (16.01).
- **Quem fura o mínimo perde o imposto:** a lei da cidade é nula para serviços prestados a quem
  está em outra cidade (§ 2º), o prestador pode pedir o dinheiro de volta (§ 3º) e o ISS passa
  para a cidade de quem contratou (art. 3º, § 4º).
- **Onde se paga** (art. 3º): em regra, na cidade do estabelecimento de quem presta o serviço (ou do
  domicílio dele, se não houver estabelecimento). As exceções são serviços que acontecem num lugar
  certo e pagam lá: obras, demolição, limpeza, coleta de lixo, jardinagem, guarda de bens, shows,
  transporte, portos e aeroportos. Serviço vindo do exterior paga na cidade de quem contratou. Na
  mão de obra temporária (17.05) também. Aluguel de postes e dutos e pedágio pagam em cada cidade
  pelo pedaço que passa nela (§§ 1º e 2º; art. 7º, § 1º).
- **Planos de saúde, cartões, fundos, consórcios e leasing:** o texto no Planalto manda pagar na
  cidade do cliente (incisos XXIII a XXV, LCs 157/2016 e 175/2020).
- **ISS fixo:** o profissional autônomo paga um valor fixo, que não depende do quanto cobra
  (DL 406, art. 9º, § 1º). Sociedades de profissionais pagam esse valor por profissional que
  trabalha em nome dela (§ 3º). A LC 116 revogou outros artigos do DL 406, mas não o art. 9º
  (art. 10).
- **ADCT art. 88 (2002):** mínimo de 2%, menos para construção civil, demolição e reparação de
  edifícios (itens 32 a 34 do DL 406), "enquanto lei complementar não disciplinar". A LC 157/2016
  disciplinou.
- **Fim do ISS:** a alíquota da lei da cidade passa a valer 90% em 2029, 80% em 2030, 70% em 2031
  e 60% em 2032 (ADCT art. 128; LC 116, art. 8º-B). Em 2033 o ISS acaba (ADCT art. 129).

### IPTU

- Imposto sobre o imóvel na zona urbana. Base: o valor venal (CTN arts. 32 e 33).
- Pode ser progressivo pelo valor e ter alíquotas diferentes por localização e uso (CF art. 156,
  § 1º, I e II). Desde a EC 132, a prefeitura pode atualizar a base por decreto, "conforme
  critérios estabelecidos em lei municipal" (inciso III).
- **Progressivo no tempo** (CF art. 182, § 4º; Estatuto art. 7º): para terreno vazio ou mal usado
  que a lei mandou ocupar. A alíquota de cada ano não passa do dobro da anterior nem de 15%, por
  cinco anos; depois fica na "alíquota máxima" até o dono cumprir. Sem isenção nem anistia.
- **São Paulo:** imóvel residencial paga 1% do valor venal; os outros prédios e os terrenos,
  1,5%. A esse valor se soma um desconto ou acréscimo "calculados sobre a porção do valor venal do
  imóvel compreendida em cada uma das faixas" (Lei 13.250/2001). As faixas são as da Lei
  15.889/2013: até R$ 150 mil, até R$ 300 mil, até R$ 600 mil, até R$ 1,2 milhão e acima. Na
  prática, o residencial paga 0,7%, 0,9%, 1,1%, 1,3% e 1,5% em cada pedaço; os outros, 1,1%, 1,3%,
  1,5%, 1,7% e 1,9%.
- **São Paulo, 2026** (Lei 18.330/2025): imóvel residencial simples, um por dono, não paga até
  R$ 260 mil de valor venal. Entre R$ 260 mil e R$ 390 mil a base tem desconto de
  R$ 780.000 − 2 × valor. Outros imóveis construídos: isentos até R$ 150 mil, desconto de
  R$ 450.000 − 2 × valor até R$ 225 mil.

### ITBI

- **Fato gerador** (CF art. 156, II; CTN art. 35, na redação da LC 227/2026): a transmissão
  onerosa de imóvel ou de direito real (menos garantia) e a "cessão de direitos a sua aquisição".
  Cabe à cidade onde está o imóvel (CTN art. 41). Paga quem a lei da cidade disser, qualquer das
  partes (art. 42).
- **Base** (CTN art. 38, LC 227/2026): o valor venal, que agora é definido como "o valor pelo qual o
  bem ou direito seria negociado à vista, em condições normais de mercado". A prefeitura estima
  por critérios técnicos, que tem de divulgar; o contribuinte pode contestar com uma avaliação.
  Os cartórios têm de mandar os dados das vendas à prefeitura.
- **O que foi vetado:** o Congresso aprovou um art. 35-A que deixava a cidade cobrar o ITBI na
  escritura, com alíquota menor que a do registro, à escolha do comprador. O presidente vetou por
  "insegurança jurídica" (Mensagem 36/2026). No CTN do Planalto o artigo aparece como "(VETADO)".
- **Imóvel posto numa empresa:** não paga, salvo se a empresa vive de vender ou alugar imóveis:
  "mais de 50%" da receita operacional nos dois anos antes e nos dois depois (ou nos três depois,
  se a empresa é nova) (CF art. 156, § 2º, I; CTN arts. 36 e 37).

### Taxas e COSIP

- Taxa só pode ser cobrada pela fiscalização (poder de polícia) ou por serviço público
  "específico e divisível" (CF art. 145, II), e não pode ter "base de cálculo própria de
  impostos" (§ 2º).
- A COSIP (art. 149-A) paga a iluminação pública e, desde a EC 132/2023, também "sistemas de
  monitoramento para segurança e preservação de logradouros públicos". Pode vir na conta de luz.
- O CTN ganhou um artigo sobre a COSIP (art. 82-A, LC 227/2026). Ele diz o que ela pode pagar:
  compra, instalação, manutenção, operação e gestão da iluminação e das câmeras, em qualquer parte
  da cidade, a prevenção a desastres e os "centros integrados de operação e controle".

## O órgão diz

### Os tribunais

- **STF, Tema 1124 (ITBI, 2021):** tese: "O fato gerador do imposto sobre transmissão inter vivos
  de bens imóveis (ITBI) somente ocorre com a efetiva transferência da propriedade imobiliária, que
  se dá mediante o registro". **Em agosto de 2022** o STF aceitou recurso de São Paulo e reabriu o
  caso: a tese não cobre a cessão de direitos, que será julgada de novo. A página do STF ainda não
  mostra o novo julgamento.
- **STJ, Tema 1113 (base do ITBI, 2022):** a base é o valor de mercado, não a do IPTU, "que nem
  sequer pode ser utilizada como piso"; o valor declarado se presume de mercado e só um processo
  administrativo o afasta; a prefeitura "não pode arbitrar previamente" a base com um valor de
  referência que ela mesma fixou. A página do STJ diz "Acórdão Publicado - RE Pendente": há um
  recurso no STF (RE 1.412.419).
- **STF, ADPF 499 e ADIs 5835 e 5862 (2023):** declarou inconstitucionais as regras que levavam o ISS
  de planos de saúde, fundos, consórcios, cartões e leasing para a cidade do cliente, porque a lei
  não define com clareza quem é o "tomador".
- **STF, Tema 918:** o título diz que o DL 406 foi "recepcionado pela Constituição da República de
  1988 com status de lei complementar nacional", e o caso é sobre cidade que impede sociedade de
  advogados de pagar o ISS fixo. Trânsito em julgado em 01/06/2023. A tese não aparece na página.
- **Súmulas Vinculantes:** 19 (taxa de coleta de lixo de imóveis é válida); 29 (taxa pode usar
  "um ou mais elementos" da base de um imposto, "desde que não haja integral identidade"); 41
  ("O serviço de iluminação pública não pode ser remunerado mediante taxa").

### A prefeitura de São Paulo

A página da Fazenda (10/02/2026) dá as mesmas regras de isenção e desconto da Lei 18.330, com um
exemplo, e diz que a trava de aumento anual é de 10% para residenciais e, "a partir do exercício
de 2026", também 10% para os outros imóveis e terrenos.

## Provado no Lean

### ISS

- **Mínimo pela carga:** 2% sobre 60% do preço fura o mínimo (carga de 1,2%); 5% sobre 40% não
  fura (carga de 2%). Obra pode ficar abaixo.
- **Onde paga:** obra paga onde está, seja qual for a sede da construtora. Se a lei da cidade
  fura o mínimo, o ISS vai para a cidade do cliente. Sem estabelecimento, vale o domicílio de quem
  presta. Serviço vindo do exterior paga na cidade do cliente.
- **Duas leituras do plano de saúde:** sede na cidade 1, cliente na cidade 2: pelo texto do
  Planalto paga na 2; depois do STF, na 1. Para qualquer outro serviço, as duas regras dão o mesmo.
- **Rateio:** R$ 1 milhão por um duto de 100 km, com 60, 30 e 10 km em três cidades: bases de
  R$ 600 mil, R$ 300 mil e R$ 100 mil, que somam o preço inteiro.
- **ISS fixo:** faturar mais não muda o imposto. Exemplo: 3 sócios a R$ 1.000 por ano (valor de
  exemplo) faturando R$ 600 mil pagam R$ 3.000, 0,5% do faturamento; sobre o preço, a 5%, seriam
  R$ 30.000.
- **As listas de exceção ao mínimo mudaram:** a demolição saiu (estava no ADCT 88, não está na
  LC) e o ônibus da cidade entrou.
- **Transição:** a Constituição ("9/10") e a LC ("reduzidas em 10%") dizem o mesmo. Quem cobra
  2% passa a cobrar 1,8%, 1,6%, 1,4% e 1,2% de 2029 a 2032. O teto de 5% vira 3% em 2032.

### IPTU

- **Duas formas de usar a mesma tabela:** "por faixa" (cada pedaço do valor paga a alíquota da
  sua faixa) e "alíquota única" (a faixa do valor inteiro vale para tudo). Com a tabela de São
  Paulo, por faixa nunca paga mais que a alíquota única.
- **São Paulo, conferido:** a lei (1% mais os ajustes por faixa), a tabela por faixas e a conta com
  parcela a deduzir dão o mesmo valor, de R$ 500 em R$ 500, de zero a R$ 3 milhões.
- **Sem degrau:** em São Paulo, cada real a mais de valor venal aumenta o IPTU entre 0,7 e 1,5
  centavo. Com alíquota única, um imóvel de R$ 150.001 pagaria R$ 300,01 a mais que um de
  R$ 150.000; por faixa, R$ 0,009 a mais.
- **Exemplos:** casa de R$ 500 mil, R$ 4.600 por ano (0,92%); de R$ 2 milhões, R$ 25.500 (1,275%),
  antes de isenções, desconto e trava.
- **O desconto de 2026 não tem degrau nas pontas,** mas no meio cada real de valor venal vale
  três de base. Entre R$ 360 mil e R$ 390 mil, cada R$ 100 a mais de valor venal aumentam o IPTU em
  R$ 3,30; numa mansão, R$ 1,50. De R$ 260 mil (IPTU zero) a R$ 390 mil (R$ 3.390).
- **Progressivo no tempo:** partindo de 1%, o caminho mais rápido é 2%, 4%, 8% e 15%. Nenhuma lei
  chega a 15% antes do quarto ano. Um terreno de R$ 500 mil paga, em cinco anos, R$ 220 mil (44%
  do valor).

### ITBI

- **Quantas vezes paga:** compra em que o direito passou por duas pessoas antes do registro. Pela
  letra da lei, três cobranças (duas cessões e o registro); pela tese de 2021, uma. Pela tese de
  2021, sem registro não há ITBI, por mais passos que haja.
- **Base:** pela tese do STJ, a referência da prefeitura e o valor do IPTU não mudam a base. O piso
  só aumenta. Exemplo (valores e alíquota de 3% de exemplo): venda de R$ 400 mil, referência de
  R$ 520 mil: ITBI de R$ 12.000 pela tese e R$ 15.600 com o piso.
- **Empresa:** metade exata da receita com imóveis não basta para pagar; R$ 50,01 em R$ 100 basta.

### Taxas e COSIP

- Iluminação pública: taxa não pode, COSIP pode. Câmera em praça e centro de operação pela COSIP:
  não antes da EC 132, sim depois; por taxa, nunca.
- Taxa de lixo calculada pela área construída é válida (um elemento da base do IPTU); uma taxa
  calculada com todos os elementos do IPTU, não.

## Nossa leitura (não é fato)

- **O mínimo na transição.** O art. 8º-A (mínimo de 2%) não mudou, mas a Constituição manda
  reduzir todas as alíquotas a partir de 2029. Lido ao pé da letra, uma cidade que cobra 2% e
  aplica a redução estaria abaixo do mínimo, e o ISS iria para a cidade do cliente (art. 3º, § 4º).
  Achamos que vale a Constituição: o mínimo cai na mesma proporção (1,8% em 2029 até 1,2% em 2032).
  Não achamos texto oficial que diga isso.
- **O que o STF derrubou.** A notícia fala de planos de saúde, fundos, consórcios, cartões e leasing.
  Lemos que caíram os incisos XXIII a XXV inteiros, também os planos veterinários (5.09), e que
  esses serviços voltam à regra geral. A notícia não diz qual regra vale no lugar.
- **ADCT 88 e a lista nova.** Ligamos os itens 32, 33 e 34 do DL 406 aos subitens 7.02, 7.04 e 7.05
  da LC 116 pelo texto de cada um. Não há tabela oficial de equivalência.
- **ISS fixo e o mínimo.** O ISS fixo pode dar carga bem abaixo de 2% do faturamento. Lemos que o
  mínimo do art. 8º-A vale para quem paga sobre o preço e não derruba o regime fixo, que a LC 116
  manteve e o STF trata como lei complementar em vigor (Tema 918). Não lemos a tese.
- **A base nova do ITBI e o STJ.** A LC 227 deixa a prefeitura estimar o valor de mercado por
  critérios técnicos. Isso pode ser lido como volta do "valor de referência" que o STJ proibiu, ou
  só como o critério que a prefeitura usa no processo para contestar o valor declarado. O módulo
  segue o STJ.
- **"Alíquota máxima" depois dos cinco anos.** O § 2º do art. 7º do Estatuto manda manter "a
  alíquota máxima". Pode ser 15% ou a alíquota do quinto ano. No caminho mais rápido as duas são
  15%.

## Atenção

- **O Planalto ainda mostra as regras que o STF derrubou** (LC 116, art. 3º, XXIII a XXV, e,
  na nossa leitura, os §§ 5º a 12, que os detalham). Quem lê só o Planalto acha que o ISS do plano de saúde vai para a cidade do cliente.
- **ITBI na cessão de direitos está em aberto no STF** (Tema 1124, reaberto em 2022). A base do
  STJ (Tema 1113) também tem recurso pendente no STF.
- **Não há texto consolidado da lei do IPTU de São Paulo.** O site de legislação da prefeitura
  recusou a conexão em 15 e 16/12/2026, também pelo navegador. Conferimos (16/12) nos textos
  publicados do arquivo da Câmara (documentacao.saopaulo.sp.leg.br): Lei 13.250/2001 (1% e 1,5%,
  arts. 7º, 8º e 27 da Lei 6.989), Lei 15.889/2013, arts. 3º a 5º (as tabelas, iguais às do
  módulo), Lei 17.719/2021 (não mexe nas tabelas) e Lei 18.330/2025, arts. 2º a 4º (isenção e
  desconto, iguais aos do módulo). A página da Fazenda cita só a 15.889 e a 18.330. Uma lei do
  meio que não lemos ainda pode ter mexido nas faixas.
- **A trava de aumento** não está no módulo. A Lei 15.889, art. 9º, limita o aumento de um ano
  para o outro a 10% nos residenciais; nos outros era 15%, e a Lei 18.330, art. 10, baixou para
  10% a partir de 2026. Em 2022 a 2024 a trava foi a inflação (Lei 17.719, art. 6º).
- **Teses não lidas:** STF Temas 44 (COSIP) e 918 (ISS fixo). As páginas do STF mostram título e
  situação, mas não o texto da tese.
- **Números de exemplo:** o valor do ISS fixo por profissional, os valores da venda e a alíquota de
  3% do ITBI. As alíquotas e faixas do IPTU são as de São Paulo.
- **Fica de fora:** a lista inteira de serviços; ISS na exportação (CF art. 156, § 3º, II; LC 116,
  art. 2º); a zona urbana do IPTU (CTN art. 32, dois de cinco melhoramentos); a imunidade de
  templos (CF art. 156, § 1º-A); a dedução do ITBI no IR (CTN art. 40); a contribuição de
  melhoria; o efeito do fim do ISS em cada cidade (já feito em `iss_reforma.py`).
