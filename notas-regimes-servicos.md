# Regimes específicos: cooperativas, bares, hotéis, turismo, transporte, SAF e missões ([Legislacao/RegimesServicos.lean](Legislacao/RegimesServicos.lean))

Algumas atividades não pagam o IBS e a CBS pela regra geral: têm "regime específico". Este módulo
cobre os Capítulos VI a X do Título V da LC 214/2025.

Para compilar só este módulo: `lake env lean Legislacao/RegimesServicos.lean`. Ele ainda não está
no `Legislacao.lean`. 37 teoremas, sem `sorry`. Teste de controle: dois teoremas falsos numa cópia
(TEF de 2032 menor que o de 2033; agência pagando só sobre a margem com o hotel somado) foram
recusados pelo Lean.

## Textos lidos (15/12/2026)

- **LC 214/2025, já com as mudanças da LC 227/2026** (Planalto, texto compilado): arts. 271 a 307.
  Para comparar: arts. 49, 51, 52 e 55 (créditos), 138 (insumos agropecuários), 157 (ônibus e metrô
  urbanos), 253, 260 e 261 (aluguel), 542, LXVII, e 544 (fim do TEF antigo).
- **Decreto 12.955/2026, Regulamento da CBS** (Planalto, texto compilado com o Decreto 13.194/2026):
  arts. 391 a 431 (os mesmos regimes) e arts. 278 e 333 (base negativa).
- **Lei 14.193/2021 (Lei da SAF)**, arts. 31 e 32 (Planalto): o TEF antigo, 5% da receita nos cinco
  primeiros anos e 4% depois, cobrindo IRPJ, PIS, CSLL, Cofins e o INSS da empresa. A LC 214 revoga
  esses artigos a partir de 1º/1/2027.
- **Cuidado com a cópia do texto:** na versão "achatada" da LC 214 que usamos, o art. 293, § 4º
  ainda mostrava a redação riscada (1,5% de CBS e 3% de IBS) junto da nova. Conferido no HTML do
  Planalto: as antigas estão riscadas. Valem 1% e 1%.

Nenhuma notícia foi usada como fonte de regra. A internet só serviu para descobrir que o regulamento
da CBS existia; o texto foi lido no Planalto.

## A lei diz

**Cooperativas (arts. 271 e 272).** A cooperativa pode optar por alíquota zero quando o associado
vende para ela e quando ela vende para associado do regime normal. Vale também entre cooperativas,
para os bancos cooperativos e para serviços financeiros aos associados (§§ 1º e 2º). A cooperativa
agropecuária vende a zero ao associado pequeno (fora do regime normal), se anular os créditos dela
sobre aquele bem (§ 1º, II), menos nos insumos com diferimento (§ 4º). O associado pode passar à
cooperativa os créditos do que comprou (art. 272), exceção à proibição do art. 55.

**Bares e restaurantes (arts. 273 a 276).** Comida e bebida não alcoólica preparadas no local:
40% de redução. Fora do regime, com a alíquota cheia: bebida alcoólica (mesmo preparada ali),
produto comprado pronto e refeição por contrato para empresa. Saem da base a gorjeta repassada
inteira ao empregado, "desde que" não passe de 15% do valor da comida e bebida, e o que o aplicativo
de entrega fica para si. Quem compra a refeição não credita.

**Hotel e parques (arts. 277 a 283).** Hotel, pousada, imóvel mobiliado para hospedagem, parque de
diversão e temático: 40% de redução. O hotel credita o que compra; quem paga a diária não credita.
Comida no hotel segue a regra do restaurante (art. 280, parágrafo único, incluído pela LC 227).
Aluguel residencial de até 90 dias segue as regras do hotel (art. 253); acima disso, é aluguel comum,
com 70% de redução (art. 261) e redutor social de R$ 600 por mês (art. 260).

**Transporte (arts. 284 a 287).** Trem e barca urbanos e metropolitanos: redução de 100%, mas sem
crédito para a empresa nem para o passageiro (art. 285). Ônibus, trem e barca intermunicipais e
interestaduais: 40% (art. 286). Avião regional, de passageiro ou de carga: 40% (art. 287). As rotas
regionais dependem de ato conjunto da Fazenda e do Comitê Gestor, com base na ANAC (art. 284, § 3º).
Só vale para transporte público, sob autorização, permissão ou concessão (§ 4º). Ônibus e metrô
urbanos estão em outro lugar: isentos (art. 157).

**Agências de turismo (arts. 288 a 291).** A base é o total cobrado menos o que vai para os
fornecedores (hotel, companhia aérea), mais comissões e incentivos pagos por terceiros à agência.
Alíquota do hotel (40% a menos). Quem compra credita; a agência credita o que compra, menos o que
deduziu da base.

**SAF (arts. 292 a 296).** Pagamento mensal único sobre todas as receitas recebidas, inclusive venda
de atleta: 4% de federais (IRPJ, CSLL e INSS da empresa), 1% de CBS e 1% de IBS, este metade do estado
e metade da cidade (texto da LC 227; o original tinha 1,5% e 3%, total de 8,5%). De 2027 a 2032, a
tabela do art. 294: CBS 0,9% em 2027 e 2028; IBS 0,1% (2027–2028), 0,3% (2029), 0,6% (2030), 0,9%
(2031), 1,2% (2032) e "o percentual integral" de 2033 em diante. A SAF só credita compra de atleta;
quem compra da SAF só credita compra de atleta. Venda de atleta para fora é exportação: sai a parte do
IBS e da CBS. Os 4% se repartem 43,5% IRPJ, 18,6% CSLL e 37,9% INSS (§ 7º).

**Missões diplomáticas (arts. 297 a 299).** O IBS e a CBS pagos por embaixadas, consulados
permanentes e seus funcionários "poderão ser reembolsados", com aprovação do Itamaraty conforme o
tratamento que o outro país dá aos diplomatas brasileiros. Tratados: ato conjunto da Fazenda e do
Comitê Gestor.

**Disposições comuns (arts. 300 a 307).** Serviços financeiros, planos de saúde e loterias apuram por
mês; base negativa pode ser descontada das positivas seguintes, "sem qualquer atualização", por até
cinco anos. Não se credita o que foi deduzido da base. No que o regime não diz, vale a regra geral.

## O órgão diz (Decreto 12.955/2026, Regulamento da CBS)

- **Bares:** o regime alcança também padarias, pastelarias, cafeterias, sorveterias, casas de suco,
  doces e salgados (art. 396). Bebida não alcoólica industrializada fica fora, mesmo misturada com
  outras no local (parágrafo único). Se a nota não separar o que é do regime, a conta inteira paga
  pela regra geral (art. 398). Gorjeta e aplicativo só saem da base se vierem separados na nota
  (art. 399, §§ 2º e 4º). O decreto repete o "desde que não exceda 15%" e não diz se o excesso tira a
  gorjeta inteira da exclusão.
- **Hotel:** inclui motel, flat, day use, albergue (art. 408); estacionamento, lavanderia e limpeza
  cobrados com a diária entram no regime (art. 409).
- **Parques:** comida, guia, foto, vídeo, guarda-volumes e o que não está no ingresso ficam fora do
  regime (art. 413).
- **Transporte:** ônibus e metrô urbanos vão para a isenção do art. 157 (art. 414, § 1º).
- **Agências:** quando a agência vende o serviço ela mesma, sem intermediar, a base é o valor inteiro
  (art. 418, II). O valor deduzido tem que bater com a nota do fornecedor (§ 2º).
- **SAF:** o § 7º reparte só os 4% federais (art. 425, § 1º), não o pagamento inteiro. Luvas pagas ao
  atleta não dão crédito (art. 426, § 2º). O decreto repete o IBS de 1,2% em 2032 e 1% de 2033 em
  diante (art. 425, III).
- **Cooperativas:** o regime não vale com não associados nem para uso pessoal (art. 392); a opção é
  feita de setembro a novembro do ano anterior e vale o ano inteiro (art. 393); o crédito passado à
  cooperativa é limitado e proporcional ao que o associado entregou a cada uma (art. 394).
- **Missões:** o Itamaraty mantém a lista dos países com reciprocidade; o pedido de reembolso tem
  prazo de cinco anos (art. 431).

## Provado (com a alíquota ilustrativa de 26,5% nos exemplos)

- **Cooperativa:** somando fornecedor, associado e cooperativa, o governo recebe a alíquota sobre a
  venda final, qualquer que seja o preço pago ao associado. O regime muda quem recolhe, não quanto.
- **Cooperativa agropecuária e associado pequeno:** alíquota zero com anulação de crédito funciona
  como isenção. Bomba d'água comprada por R$ 1.000 e repassada por R$ 1.200: R$ 265 de imposto no
  preço, em vez de R$ 318.
- **Restaurante:** conta de R$ 100 de comida paga R$ 15,90, contra R$ 26,50 na regra geral. Com R$ 20
  de cerveja nos R$ 100, R$ 18,02. Pedido de R$ 100 no aplicativo, com R$ 27 do aplicativo: o
  restaurante paga sobre R$ 73.
- **Degrau da gorjeta (leitura literal):** numa conta de R$ 100, gorjeta de R$ 15 não paga nada;
  gorjeta de R$ 15,01 faz o restaurante pagar sobre os R$ 15,01 inteiros, R$ 2,39 a mais por um
  centavo. Provado em geral: no teto, qualquer acréscimo põe a gorjeta inteira na base. Na outra
  leitura (só o excesso entra), não há degrau.
- **Aluguel por temporada:** o mesmo apartamento de R$ 3.000 por mês paga R$ 477 por mês num contrato
  de 90 dias e R$ 190,80 num de 91. Provado em geral: acima de R$ 600 por mês, o curto paga mais do
  dobro do longo.
- **Viagem de trabalho:** hotel R$ 1.000, refeições R$ 300, ônibus R$ 200, voo regional R$ 800 e
  agência R$ 100, todos com 40% de redução. Dos R$ 381,60 de imposto, a empresa recupera R$ 174,90
  (transporte e agência) e fica com R$ 206,70 (hotel e refeições).
- **Trem urbano:** "redução de 100%" sem crédito não é passagem sem imposto; o imposto das compras
  da empresa fica na tarifa. Tarifa de R$ 5 com R$ 1,50 de compras tributadas: R$ 0,40 de imposto
  dentro. Com alíquota zero de verdade, seria zero.
- **Agência:** pacote de R$ 5.000 com R$ 4.200 repassados e R$ 150 de incentivo: paga sobre R$ 950,
  R$ 151,05. Hotel e agência juntos pagam o mesmo que se o cliente pagasse tudo ao hotel: sem
  cobrança dupla. Se a agência também creditasse o que deduziu, o imposto do hotel sumiria; por isso
  os arts. 291 e 303 proíbem.
- **SAF:** 6% da receita a partir de 2033 (eram 8,5% no texto original); 5% em 2027 e 2028; **6,2% em
  2032, acima dos 6% de 2033.** Os degraus de 2029 a 2032 são exatamente a fração do ICMS já trocada
  pelo IBS (ADCT art. 128) vezes **3%**, a alíquota antiga. Com o 1% novo seriam 0,1%, 0,2%, 0,3% e
  0,4%: a SAF paga 2 pontos de receita a mais nos quatro anos (R$ 2 milhões para quem recebe
  R$ 100 milhões por ano).
- **SAF, de cada R$ 100 recebidos:** R$ 1,74 de IRPJ, R$ 0,744 de CSLL, R$ 1,516 de INSS, R$ 1 de CBS,
  R$ 0,50 de IBS do estado e R$ 0,50 da cidade. Pelo FPM, as cidades ainda ficam com R$ 0,44 do IRPJ:
  R$ 0,94 no total. Os estados, R$ 0,87.
- **Venda de atleta:** no país, a SAF vendedora paga 6% e a compradora credita 2%; para o exterior,
  4%. Contando o crédito, dá no mesmo. Atleta de R$ 10 milhões: R$ 600 mil pagos e R$ 200 mil
  creditados, ou R$ 400 mil.
- **Base negativa:** o desconto nunca passa do saldo nem deixa base negativa. R$ 100 usados só no fim
  dos cinco anos, com 4,5% de inflação ao ano, valem entre R$ 80 e R$ 81.

## Nossa leitura

- **Gorjeta:** lemos o "desde que" como condição para a gorjeta inteira sair da base, o que cria o
  degrau. A outra leitura (só o excesso entra) é mais razoável, mas não é o que o texto diz. O
  decreto não resolve.
- **Restaurante credita o que compra:** a seção não diz, diferente do hotel (art. 282). Pelo art. 307
  vale a regra geral, e ele credita.
- **Aluguel curto sem redutor social:** o art. 253 manda seguir "as mesmas regras" do hotel; o redutor
  está na seção do aluguel. Lemos que o curto não tem redutor.
- **Trem urbano em dois artigos:** o art. 157 ("metroviário", que inclui "trens urbanos") e o art. 285
  dão o mesmo resultado. Barca urbana só aparece no 285.
- **Fretamento** não é transporte "público" (art. 284, § 4º): regra geral.
- **TEF de 2029 a 2032:** a LC 227 trocou o IBS da SAF de 3% para 1% e não mexeu no art. 294, que
  continua com a escada feita para 3%. Parece esquecimento, mas a lei e o decreto dizem 1,2% em 2032.
- **§ 7º do art. 293:** lido ao pé da letra, reparte todo o pagamento entre IRPJ, CSLL e INSS
  (somam 100%) e não deixaria nada para CBS e IBS. O decreto corrige, aplicando só aos 4%.
- **SAF contra empresa comum:** vendendo ao torcedor (ingresso, sócio-torcedor), a SAF paga bem menos
  IBS e CBS (2% contra 26,5% na cadeia, enquanto as compras tributadas forem até 90% da receita).
  Vendendo a empresas (TV, patrocínio), a conta vira: a emissora não credita, e os 2% mais o imposto
  das compras da SAF ficam presos no caminho, o que numa empresa comum não acontece.
- **Os 4% e a folha:** a empresa comum paga ao menos 20% da folha ao INSS (Lei 8.212, art. 22, I). Se a
  folha passa de um quinto da receita, os 4%, que ainda cobrem IRPJ e CSLL, saem mais baratos. Num
  clube de futebol a folha costuma passar disso de longe. Não lemos o § 6º do art. 22 (o regime antigo
  dos clubes que são associação), que é a comparação mais justa.
- **SAF antes e depois:** o TEF antigo (Lei 14.193) era 4% depois do quinto ano, com PIS e Cofins
  dentro. O novo é 4% sem PIS e Cofins, mais 1% de CBS (que os substitui) e 1% de IBS (que substitui
  ICMS e ISS, que o TEF antigo não cobria). Não somamos o ISS e o ICMS que as SAFs pagam hoje.
- **Para qual estado e cidade vai o IBS da SAF:** a lei diz metade estadual, metade municipal, mas não
  diz de qual estado e de qual cidade; fica para o ato conjunto (art. 293, § 8º).

## Falta / não verificado

- **Regulamento do IBS** (Resolução CGIBS 6/2026): não lido. Só o da CBS.
- **Ato das rotas de aviação regional** (art. 284, § 3º): não achamos publicado. Uma busca mostrou
  só uma proposta do Ministério de Portos e Aeroportos (abril/2026), não lida na fonte.
- **Ato conjunto RFB/Comitê Gestor** sobre como a SAF recolhe (art. 293, § 8º) e sobre o reembolso de
  missões (art. 298): não procurados a fundo.
- **2026:** o TEF novo produz efeitos desde 1º/1/2026 (art. 544, VI), o antigo só sai em 2027
  (art. 542) e a tabela do art. 294 começa em 2027. Não modelamos 2026.
- **Alíquota de referência:** não existe ainda; 26,5% é só ilustração.
- **Redutor social:** R$ 600 é o valor nominal; o art. 260 manda corrigir pelo IPCA desde janeiro de
  2025.
- Lei 8.212, art. 22, § 6º, e o tratamento dos clubes que continuam associação: não lidos.
