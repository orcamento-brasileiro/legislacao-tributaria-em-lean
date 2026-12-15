# Regimes específicos: combustíveis, planos de saúde e loterias ([Legislacao/RegimesCombustiveisSaude.lean](Legislacao/RegimesCombustiveisSaude.lean))

Três setores não seguem a regra comum do IBS e da CBS. No combustível o imposto é por litro e
cobrado uma vez só, na refinaria. No plano de saúde e na loteria o imposto é sobre a "margem": o
que entra menos o que sai em assistência ou em prêmio.

## Textos lidos (Planalto, 15/12/2026, texto compilado com as LC 227/2026 e 235/2026)

- **LC 214/2025, Título V:** combustíveis (arts. 172 a 180), planos de saúde (arts. 234 a 243),
  concursos de prognósticos (arts. 244 a 250) e disposições comuns (arts. 300 a 307).
- **Artigos para onde esses mandam:** art. 47 (crédito; §§ 4º, 5º e 9º), art. 57 (uso pessoal;
  § 1º, II e § 3º, IV, f), art. 127 (profissões com 30%), art. 130 (serviços de saúde), arts.
  343, 344, 347 e 348 (os anos de teste), art. 473 (compras do governo), art. 501 (novo art. 31-A
  da Lei Kandir: a queda do ICMS de 2029 a 2032).
- **Atos do Executivo (o órgão diz), não lidos no original:**
  - Decreto 13.133, de 9/10/2026: dá ao ministro da Fazenda a tarefa de divulgar a CBS dos oito
    combustíveis. Lido em resumo da página do Senado.
  - Portaria MF 3.074, de 9/10/2026 (efeitos em 8/1/2027) e Portaria MF 3.543, de 30/11/2026
    (troca a tabela, efeitos em 1º/3/2027): as alíquotas da CBS por litro. Lidas em **cópia de
    terceiros** (atlaspublico.com.br), não no DOU.
  - MP 1.394, de 25/9/2026: proíbe as bets. Lida em resumo da página do Planalto.
- **Redação em vigor:** o Planalto mostra o texto revogado riscado (estilo `line-through`) ao lado
  do novo. Conferimos no HTML, artigo por artigo (172 a 180, 234 a 250, 300 a 307, 47, 57, 127,
  130, 343 a 348, 473 e o art. 31-A da Lei Kandir), que tudo o que está modelado vem da redação em
  vigor. Os trechos riscados nesses artigos são: a redação antiga do art. 172, I e III (sem as
  "correntes"), a do parágrafo único do art. 238 (remissão ao § 2º do art. 57), a do art. 57, II e
  § 3º, IV, f (que juntava plano de saúde e vale-transporte) e os §§ 4º, 6º e 7º do art. 57.
- **Não lidos:** a Portaria Conjunta MF/CGIBS 14/2026 (a metodologia das alíquotas); a Lei
  14.993/2024 e o ato do CNPE com a mistura obrigatória de etanol (usamos 30% como exemplo).

## A lei diz

### Combustíveis

- Imposto uma vez só (art. 172), sobre gasolina, etanol anidro e hidratado, diesel, biodiesel, GLP,
  querosene de aviação, óleo combustível, gás natural, biometano, GNV e outros que a ANP autorizar.
  Desde a LC 227, também as "correntes" usadas para fazer gasolina e diesel (§ 1º).
- Base é a **quantidade**, não o preço (art. 173). Alíquota em reais por litro (ou quilo), igual no
  país inteiro, diferente por produto (art. 174, I).
- Teto da CBS em 2027: a carga de PIS/Cofins de julho de 2025 a junho de 2026, corrigida, mais o
  imposto "escondido" nos insumos que não virava crédito (art. 174, §§ 1º e 2º). Cortes de
  PIS/Cofins de março a junho de 2026 não contam: usa-se a alíquota de fevereiro (§ 12, da LC
  235/2026).
- Teto do IBS: 10% da carga do ICMS em 2029, 20% em 2030, 30% em 2031, 40% em 2032 e 100% de 2033
  em diante (art. 174, § 4º). Depois, corrigido pelo preço médio na bomba (§§ 3º e 6º).
- Biocombustível paga menos que o fóssil, entre 40% e 90% da alíquota dele (art. 175, § 1º),
  considerando energia, preço e unidade (§ 2º). O governo pode baixar a CBS do biodiesel da
  agricultura familiar (§ 6º).
- Quem paga: refinaria, usina, central petroquímica, unidade de gás, formulador, importador
  (art. 176). Quem compra direto deles responde pelo que eles não pagarem, salvo se pagou com o
  imposto separado na hora (split payment) (art. 177).
- Etanol anidro: a refinaria paga o imposto do etanol da mistura obrigatória (art. 178); a
  distribuidora que mistura mais paga a diferença, a que mistura menos recebe de volta (art. 179).
- Crédito: quem revende não credita (art. 180). A empresa do regime regular que usa o combustível
  credita o que está na nota, sem provar que a refinaria pagou (art. 47, §§ 4º e 5º). Combustível
  do carro dado a sócio ou empregado é uso pessoal e não credita (art. 57, § 1º, II).
- 2026: o teste de 1% não vale para combustíveis (art. 348, III, b). 2027 e 2028: o IBS de 0,1% é
  cobrado sobre o **valor**, não sobre o litro (art. 344, parágrafo único, III), e pode ser
  descontado da CBS (art. 347, § 2º); a CBS dos combustíveis não tem o desconto de 0,1 ponto
  (art. 347, caput).

### Planos de saúde

- Base: mensalidades recebidas e rendimentos das reservas, menos assistência paga (rede e
  reembolso), cancelamentos, corretagem e repasses a administradoras e outras operadoras (art. 235).
  Tudo pelo caixa.
- Alíquota: a de referência menos 60% (art. 237). Plano funerário: igual (art. 236). Plano de
  animal doméstico: menos 30% (art. 243).
- Quem compra o plano não credita (art. 238). Exceção: a empresa do regime regular, para o plano
  dos empregados e dependentes que venha de acordo ou convenção coletiva (art. 57, § 3º, IV, f).
  O crédito é o imposto que a operadora pagou vezes a parte da empresa nas mensalidades, sem a
  parte paga pelo empregado (art. 238, parágrafo único).
- A operadora informa nome e mensalidade de cada titular (art. 239).
- Corretor de plano paga a mesma alíquota do plano (art. 240).
- Plano comprado pelo governo: todo o imposto fica com o governo que comprou (art. 306, art. 473).

### Loterias e apostas

- Toda loteria, física ou virtual: bets, sweepstakes, turfe, fantasy sport (art. 244).
- Base: o arrecadado menos os prêmios **pagos** e menos o que a lei manda a fundos e entidades
  (art. 245). Prêmio não paga IBS e CBS.
- Alíquota: a de referência **cheia** (art. 246). Apostador não credita (art. 247).
- Aposta virtual de quem mora fora é exportação e não paga (art. 250); a mesma pessoa apostando
  presencialmente no Brasil paga (§ 2º). Casa de aposta de fora, se um dia for permitida, paga
  sobre a receita com um redutor do regulamento (art. 249).
- Também há Imposto Seletivo de 0,5% sobre a receita própria (módulo `Seletivo`).

### Comum aos três (arts. 300 a 307)

- Planos e loterias apuram por mês (art. 300). Base negativa passa para os meses seguintes, sem
  correção, por até 5 anos (art. 301).
- Operadora e loteria creditam o que compram (art. 302), mas nada que tenham deduzido da base
  (art. 303).

## O órgão diz

CBS por litro (quilo no GLP e no óleo combustível), em reais:

| Combustível | Janeiro de 2027 (Portaria 3.074) | Março de 2027 (Portaria 3.543) |
|---|---|---|
| Gasolina A | 0,7925 | 0,8404 |
| Etanol anidro | 0,1922 | 0,2097 |
| Diesel | 0,3515 | 0,3771 |
| Biodiesel (sem o da agricultura familiar) | 0,1480 | 0,1480 |
| GLP (sem o botijão doméstico de até 13 kg) | 0,1677 | 0,1840 |
| Etanol hidratado | 0,1922 | 0,2097 |
| Querosene de aviação | 0,0712 | 0,0826 |
| Óleo combustível | 0,3403 | 0,3590 |

Gás natural, biometano e GNV não estão em nenhuma das duas. O IBS por litro só existe a partir de
2029, fixado pelo Comitê Gestor.

## Provado (29 teoremas, sem `sorry`)

- **Mesmo imposto a qualquer preço:** o posto mais caro paga o mesmo por litro; o peso do imposto
  no preço cai quando o preço sobe (teorema geral). Com a gasolina C de março: mais de 10,8% do
  preço a R$ 6, menos de 9,4% a R$ 7.
- **A margem da distribuidora e do posto não paga imposto.** No regime comum, cada R$ 1 a mais no
  preço final paga a alíquota.
- **Quem paga:** consumidor, empresa do Simples e carro de uso pessoal pagam tudo; a empresa do
  regime regular recupera tudo.
- **Etanol anidro:** o imposto do litro de gasolina C depende só da mistura real, não da
  obrigatória; mais etanol, menos imposto (teoremas gerais). Gasolina C com 30% de etanol:
  R$ 0,65119 de CBS por litro, R$ 32,56 num tanque de 50 litros. Etanol hidratado: R$ 0,2097,
  menos de um terço.
- **Piso dos biocombustíveis:** por litro, a tabela de março deixa o etanol em 25% da gasolina A e o
  biodiesel em 39,2% do diesel, abaixo dos 40%. Por energia, cumpre só se um litro de etanol valer
  no máximo 62% de um de gasolina A (ou 80% de um de gasolina C) e um de biodiesel no máximo 98% de
  um de diesel.
- **O teto de 90% por litro não basta:** se o bio rende menos energia por litro do que a fração
  que paga, ele paga mais por quilômetro que o fóssil (teorema geral).
- **ICMS + IBS fecham 100%** em todos os anos de 2027 a 2040, usando a tabela do ICMS do módulo
  `Reforma`.
- **2027–2028:** o IBS de teste sobre o valor, descontado da CBS, não muda o total por litro.
- **Três alíquotas:** plano de saúde < plano de animal < loteria, para qualquer referência; com
  28%: 11,2%, 19,6% e 28%.
- **Operadora:** com R$ 100 de mensalidade, R$ 82 de assistência e R$ 3 de corretagem, a operadora
  paga R$ 1,79. Uma consulta particular de R$ 100 paga R$ 11,20.
- **Cadeia hospital → operadora:** com a mesma alíquota, a cadeia arrecada `t × P − t × t × h`, um
  pouco menos que a alíquota sobre a mensalidade (teorema geral). No exemplo, o hospital paga
  R$ 8,06 e a operadora R$ 2,23.
- **Crédito da empresa:** zero sem convenção coletiva (degrau). Com convenção, R$ 1.000 de planos
  dão R$ 17,92 de crédito, menos de um quinto dos cerca de R$ 103 de imposto embutido.
- **Mês negativo:** o negativo não se perde nem conta duas vezes, e nenhum mês paga imposto
  negativo (teoremas gerais, sem o limite de 5 anos).
- **Loterias:** a base é a parte da Caixa: R$ 19,13 de cada R$ 100 na Mega-Sena e na Loteca,
  R$ 17,39 na Federal, R$ 18,30 na raspadinha. Com 28%, a Mega-Sena pagaria R$ 5,36 de IBS e CBS e
  R$ 0,10 de Seletivo por R$ 100.
- **Mega acumulada:** num mês sem ganhador a base é R$ 60,81, três vezes a de um mês normal; o
  desconto vem depois, sem correção.
- **Estrangeiro:** apostando de casa, não paga; apostando no Brasil, paga.

## Nossa leitura

1. **A margem do posto escapa, mas a alíquota corrige pela média.** Imposto por litro não cobra
   nada sobre o que a distribuidora e o posto ganham. A lei compensa reajustando a alíquota todo
   ano pelo preço médio na bomba (art. 174, §§ 3º e 6º): o posto caro paga como o barato, e quem
   abastece no barato paga uma fração maior do que gasta.
2. **A tabela de março parece abaixo do piso dos biocombustíveis**, se o piso for lido por litro. Só
   fica dentro lendo por energia, e o etanol contra a gasolina C. A metodologia (Portaria Conjunta
   14/2026) não foi lida; pode ser exatamente essa a conta. Mas a revisão de março subiu o diesel
   e manteve o biodiesel, e por litro o biodiesel saiu da faixa que estava em janeiro.
3. **A primeira tabela da CBS parece copiar o PIS/Cofins de hoje.** R$ 0,7925 na gasolina e
   R$ 0,3515 no diesel são, de memória, os valores atuais do PIS/Cofins por litro (Decreto
   5.059/2004). Não conferimos.
4. **O imposto do plano é quase todo do hospital.** A operadora paga sobre a margem; o grosso vem
   do hospital, embutido no que a operadora paga a ele. Por isso a empresa que credita o plano dos
   empregados recupera pouco: o crédito é só a parte da operadora.
5. **Convenção coletiva vira degrau.** O mesmo plano, pago pela mesma empresa, dá crédito se vier
   de convenção coletiva e zero se a empresa der por conta própria. A LC 227 consertou a remissão
   do art. 238: a redação original (hoje riscada no Planalto) apontava para o § 2º do art. 57, que
   fala de *family office*; a redação em vigor aponta para o § 3º, IV, f, a regra certa.
6. **Imposto sobre imposto, ao contrário.** A operadora desconta da base o que paga ao hospital,
   imposto do hospital incluído. O governo deixa de cobrar `t × t` sobre o serviço: cerca de
   R$ 0,90 em cada R$ 100 de mensalidade no exemplo. É pouco, mas é um furo de desenho.
7. **A divisão da loteria não tem linha para o imposto.** A Lei 13.756 reparte 100% do que se
   aposta. O IBS e a CBS sobre a parte da Caixa (R$ 5,36 em R$ 100, com 28%) têm de sair de alguma
   linha, e nenhuma lei diz qual. Se sair da Caixa, ela fica com R$ 13,68 em vez de R$ 19,13.
8. **A loteria paga antes o prêmio acumulado.** O prêmio só sai da base quando é pago. No mês sem
   ganhador, o dinheiro reservado para o prêmio é tributado; o desconto vem no mês do ganhador,
   sem correção, e se o negativo não for usado em 5 anos, se perde.
9. **Bets: regra sem objeto.** A LC 214 tributa as bets, mas a MP 1.394 as proibiu. Se a MP cair
   (os jornais falam em março de 2027, não conferido), a regra volta a valer, com a referência
   cheia. A MP também revogou quase toda a Lei 14.790, de onde vinha a "destinação obrigatória"
   que sai da base. Enquanto a MP vale, não há bet legal nem destinação; se ela cair, a Lei 14.790
   volta junto e a base volta a ser o que sobra depois dos prêmios e da destinação.
10. **Plano de cachorro paga mais que plano de gente** (19,6% contra 11,2% com 28%), e o remédio
    veterinário de animal doméstico paga a alíquota cheia (Anexo IX exclui). O veterinário pessoa
    física ou sociedade de profissionais paga 30% a menos (art. 127, XIII); a clínica empresa, cheio.

## Falta

- Ler no DOU as Portarias MF 3.074 e 3.543 e a Portaria Conjunta 14/2026 (metodologia e fatores de
  energia); saber por que o botijão de 13 kg ficou fora da tabela.
- O ato que adia (ou não) o regime do gás natural, biometano e GNV (art. 172, § 3º).
- A mistura obrigatória de etanol vigente (lei e CNPE).
- A sinistralidade real dos planos (ANS), para trocar o exemplo por números do setor.
- O regulamento do crédito do plano (art. 238, III) e do critério de rateio nos planos coletivos
  (art. 239, § 1º).
- Quem absorve o IBS e a CBS das loterias da Caixa (mudança na Lei 13.756?).
- O fim da MP 1.394.
