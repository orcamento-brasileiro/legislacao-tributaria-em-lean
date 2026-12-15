# Os anexos da LC 214: o que paga menos IBS e CBS ([Legislacao/AnexosLc214.lean](Legislacao/AnexosLc214.lean))

A reforma troca cinco impostos por dois, o IBS e a CBS, com uma alíquota só. Mas a lei
complementar tem listas de coisas que pagam menos: zero, 60% a menos ou 30% a menos. Essas listas
são os anexos.

Aqui estão as regras, o tamanho de cada anexo, uma amostra de cerca de 100 produtos e serviços, e
as contas.

## Textos lidos (Planalto, 15/12/2026, texto compilado com a LC 227/2026)

- **LC 214/2025, arts. 125 a 149:**
  - cesta básica (art. 125);
  - regras gerais (art. 126);
  - profissões com 30% (art. 127);
  - a lista dos 60% (arts. 128 a 142), incluindo o agro *in natura* (art. 137), os insumos agro
    (art. 138), a cultura (art. 139) e a soberania (art. 142);
  - os zeros (arts. 143 a 149), incluindo os dispositivos (arts. 144 e 145) e o novo art. 146 dos
    remédios.
- **Art. 371 e Anexo XVI:** o piso do IBS de estados e cidades de 2029 a 2077.
- **Anexos I a XVII, todos lidos inteiros.** Os itens foram contados um a um.

## Quantos itens tem cada anexo

| Anexo | O quê | Itens | Regime |
|---|---|---|---|
| I | cesta básica | 26 | zero |
| II | educação | 9 | 60% a menos |
| III | saúde | 30 | 60% a menos |
| IV | dispositivos médicos | 105 | 60% a menos; zero se quem compra é o governo ou hospital filantrópico do SUS |
| V | acessibilidade | 26 | 60% a menos; zero para o governo e os filantrópicos do SUS |
| VI | nutrição de hospital e fórmulas para doenças do metabolismo | 81 | 60% a menos; zero para o governo e os filantrópicos do SUS |
| VII | outros alimentos | 17 | 60% a menos |
| VIII | higiene e limpeza | 7 | 60% a menos |
| IX | insumos agro (adubo, agrotóxico, semente, ração, veterinário) | 35 | 60% a menos, e o imposto é adiado na cadeia |
| X | cultura, eventos, jornalismo | 57 | 60% a menos, só produção brasileira |
| XI | soberania e segurança | 10 serviços (outros 4 vetados) e 30 bens | 60% a menos, só vendendo ao governo (ou serviço de segurança digital de empresa com sócio brasileiro de 20%) |
| XII | dispositivos médicos | 17 | zero |
| XIII | acessibilidade | 6 | zero |
| XIV | remédios | revogado | — |
| XV | hortaliças, frutas, flores, ovos | 6 | zero |

Notas sobre a contagem:

- **Anexo V:** os 26 itens estão em três grupos: 13 adaptações de carro, 10 itens para cegos e
  3 para surdos.
- **Agro *in natura* (art. 137):** não tem anexo. Vale para tudo o que é "tal como se encontra na
  natureza".

## A lei diz

- **Zero:**
  - a cesta básica (Anexo I);
  - hortaliças, frutas frescas, flores e ovos (Anexo XV);
  - absorventes (art. 147);
  - os dispositivos dos Anexos XII e XIII, como tomógrafo, ressonância, ultrassom, respirador,
    prótese, cadeira de rodas, aparelho auditivo e implante coclear;
  - soros e vacinas (art. 146, § 1º, III);
  - o carro de taxista e de pessoa com deficiência (art. 149).
- **60% a menos:**
  - escola, saúde e alimentos (Anexo VII);
  - higiene e limpeza;
  - dispositivos dos Anexos IV e V, como marcapasso, stent, seringa, luva, preservativo, DIU,
    bengala e relógio em braille;
  - nutrição de hospital;
  - insumos agro, inclusive agrotóxico;
  - cultura brasileira;
  - equipamento militar e de segurança digital vendido ao governo;
  - agro *in natura*;
  - remédios em geral.
- **Quem compra muda o imposto.** Os dispositivos dos Anexos IV e V, a nutrição do Anexo VI e
  qualquer remédio registrado na Anvisa têm zero quando quem compra é:
  - o governo (administração direta, autarquias, fundações);
  - um hospital filantrópico com Cebas que atende o SUS.

  Para os demais compradores, 60% a menos.
- ***In natura*** quer dizer não industrializado e sem "embalagem de apresentação". Não perde a
  condição o que só foi:
  - seco, limpo, debulhado ou descaroçado;
  - congelado, resfriado ou acondicionado para transporte, estoque ou exposição.
- **Cultura (art. 139):** só tem redução a produção feita no Brasil, com maioria de obras ou
  artistas brasileiros. Obra de arte, só de artista brasileiro.
- **Soberania (art. 142, redação da LC 227):** os bens e serviços do Anexo XI só têm redução
  vendidos ao governo. Há uma exceção: o serviço de segurança digital de empresa com sócio
  brasileiro de pelo menos 20%.
- **Remédios mudaram em 2026.** A LC 227 revogou o Anexo XIV, que listava os remédios com zero.
  Agora têm zero os remédios registrados na Anvisa para:
  - doenças raras e doenças negligenciadas;
  - câncer;
  - diabetes;
  - HIV e outras ISTs;
  - doenças do coração;
  - Farmácia Popular.

  A lista sai por ato conjunto da Fazenda e do Comitê Gestor "a cada 120 dias" (art. 146, § 3º).
  Os outros remédios pagam 60% a menos.
- **Listas que o governo pode aumentar por ato, a cada 120 dias:** Anexos IV, V, VI e a de
  remédios. Só pode incluir produto novo, "inexistente" na revisão anterior. Nos Anexos XII e
  remédios, o governo também pode incluir produtos em emergência de saúde.
- **O piso do IBS (Anexo XVI):** estados e cidades não podem cobrar menos que:
  - 81% da alíquota de referência de 2029 a 2032;
  - 90,5% em 2033;
  - daí, 1,9 ponto a menos por ano, até 6,9% em 2077.

## Provado no Lean (34 teoremas)

Com uma alíquota cheia de 28% (número de exemplo; a de 2033 ainda não foi fixada):

- **Pão:** R$ 10 de pão francês pagam R$ 0; de pão de forma, R$ 1,12.
- **Mesmo código, regimes diferentes:**
  - **Absorvente e fralda** (9619.00.00): o absorvente é zero e a fralda tem 60% a menos.
  - **Sal de cozinha e cloreto de sódio para soro de hospital** (2501.00.90): o sal é zero e o
    cloreto tem 60% a menos.
  - **Válvula para hidrocefalia e implante coclear** (9021.90.19): a válvula tem 60% a menos e o
    implante é zero.
  - **Fórmulas para doenças do metabolismo** (2106.90.90): estão no Anexo I com zero e no Anexo VI
    com 60% a menos.
  - **Vacina para boi e vacina para gato** (3002.42): a do boi tem 60% a menos, a do gato paga
    tudo.
- **Quem compra decide:** um marcapasso de R$ 20 mil paga R$ 2.240 num hospital particular e R$ 0
  num hospital público. Para o governo, todo dispositivo dos quatro anexos é zero (teorema geral).
- **O monitor sozinho é zero; o aparelho de anestesia com monitor tem 60% a menos.** Prótese de
  quadril é zero; implante dentário tem 60% a menos.
- **Bengala e cadeira de rodas:** a bengala comprada na loja tem 60% a menos; a cadeira de rodas é
  zero.
- **O termômetro está em dois anexos.** O Anexo XII dá zero a todo termômetro (posição 90.25). O
  Anexo V dá 60% a menos ao termômetro falante para cegos, que está dentro da mesma posição.
- **Vacinas:** R$ 100 de vacina pagam R$ 0 (de gente), R$ 11,20 (de boi) e R$ 28 (de gato).
- **Flor é zero, muda de árvore nativa tem 60% a menos.**
- **Agrotóxico tem 60% a menos**, como o adubo.
- **Ração de gado tem 60% a menos; a de cachorro paga tudo.**
- **Show e quadro:**
  - um ingresso de R$ 200 paga R$ 22,40 se a banda é brasileira e R$ 56 se é estrangeira;
  - um quadro de R$ 10 mil paga R$ 1.120 de pintor brasileiro e R$ 2.800 de estrangeiro.
- **Firewall:** o mesmo firewall tem 60% a menos vendido ao Exército e paga tudo vendido a um banco.
- **Peixe** (R$ 50):
  - tilápia, R$ 0;
  - camarão, R$ 5,60;
  - salmão inteiro fresco e lagosta congelada também têm 60% a menos: são *in natura* (art. 137);
  - filé de salmão e bacalhau salgado pagam tudo, R$ 14.
- ***In natura*:**
  - tora seca, soja debulhada e peixe resfriado têm 60% a menos;
  - tábua serrada, amêndoa torrada e filé pagam tudo (o amendoim torrado sem sal volta aos 60% pelo Anexo VII, item 17);
  - teorema geral: um único processo fora da lista tira o produto do *in natura*.
- **Óleo:** babaçu zero, soja 60% a menos, azeite cheio.
- **Serviços** (R$ 1.000): advogado paga R$ 196; médico ou dentista, R$ 112; cabeleireiro, R$ 280.
- **Um carrinho de R$ 220** paga R$ 21,62, carga de 9,8%. Só o azeite é R$ 11,20.
- **A ordem dos regimes nunca se inverte**, qualquer que seja a alíquota.
- **O piso do Anexo XVI** bate com a tabela em todos os anos.

## Nossa leitura (não é fato)

- **Sair do anexo não é pagar tudo.** Salmão, atum, bacalhau e lagosta estão fora da cesta e dos
  alimentos com 60%. Mas, inteiros e frescos ou congelados, são produto pesqueiro *in natura* e
  caem nos 60% do art. 137. O mesmo vale para a amêndoa crua.
  - Filetar, salgar ou torrar não está na lista do § 1º, então esses produtos pagam tudo.
  - O regulamento pode dizer outra coisa (§ 2º); não lemos o Decreto 12.955 nem a Resolução
    CGIBS 6/2026.
  - Isso corrige a primeira versão deste módulo, que punha o salmão e o bacalhau como "cheio".
- **Termômetro:** pensamos que o zero do Anexo XII deveria valer também para o termômetro falante.
  A lei não diz qual anexo vence quando um item está em dois.
- **Vacina do gato:** pusemos "paga tudo" porque não é remédio registrado na Anvisa nem está no
  Anexo IX. Um regulamento pode tratá-la de outro jeito.
- **"Casca rija regional":** a lei não diz o que é regional. Pusemos a castanha-do-pará como
  regional e a amêndoa como não regional.
- **O piso do Anexo XVI cobre a parte retida da divisão antiga** (ADCT, art. 131) em todos os anos.
  A folga vai de 1 ponto em 2029 a 4,9 pontos em 2077.
- **Os códigos da amostra** saem do texto do anexo quando ele cita o código. Nos itens fora das
  listas, o código é da NCM, não da lei.
- **Os 28% são exemplo.** Não modelamos quanto as listas sobem a alíquota de todos.

## Atenção

- **A lista de remédios por ato do governo não foi encontrada.** Onde procuramos em 15/12/2026:
  - busca na web, três vezes, inclusive limitada a in.gov.br, gov.br e cgibs.gov.br;
  - a busca do Diário Oficial (in.gov.br): a página não trouxe resultados legíveis;
  - a cartilha de medicamentos da Receita: diz que a lista será publicada.

  O que achamos:
  - **JOTA, 05/11/2026:** a Câmara de Medicamentos (CMED) entregou a relação ao Ministério da
    Saúde, que a mandaria à Receita.
  - **Um blog de contabilidade, 13/12/2026:** diz que ainda não a encontrou.
  - A Nota Técnica 221/2026 da CMED trata de preço, não dessa lista.

  Sem a lista, não modelamos nenhum remédio novo além da regra (insulina zero por ser para
  diabetes).
- **O Anexo XIV aparece no Planalto marcado "Revogado"**, mas com a lista inteira ainda escrita.
- **O carro de pessoa com deficiência** (art. 149, II) tem duas ações no STF (ADIs 7779 e 7790);
  não as lemos.
- **Erros de digitação na lei:**
  - A "água para injeção" do Anexo VI tem o código 2002.10.00, que é de tomate em conserva.
  - O Anexo I, item 26, escreve "2106.9090".
