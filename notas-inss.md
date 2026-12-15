# O INSS sobre o trabalho ([Legislacao/Inss.lean](Legislacao/Inss.lean))

As contribuições à Previdência que saem do salário: o desconto do empregado, a parte da empresa,
a do autônomo e a do MEI. Números de 2026.

Para compilar só este módulo: `lake env lean Legislacao/Inss.lean`. Ele ainda não está no
`Legislacao.lean`.

## Textos lidos (15/12/2026)

- **Lei 8.212/1991**, texto compilado no Planalto: art. 20 (empregado), art. 21 (autônomo,
  facultativo, plano simplificado de 11% e MEI de 5%), art. 22 (empresa: 20%, RAT, 20% sobre
  autônomos, bancos, e o § 17 das prefeituras pequenas), art. 28 (salário de contribuição, mínimo
  e teto), art. 30, § 4º (o abatimento do autônomo).
- **Emenda Constitucional 103/2019**, Planalto: art. 28 (a tabela progressiva do empregado) e
  art. 36, I (o art. 28 vale desde 1º/3/2020).
- **Portaria Interministerial MPS/MF 13, de 9/1/2026**, publicada no Diário Oficial de 12/1/2026:
  art. 2º (mínimo e teto), art. 7º e Anexo II (as faixas de 2026). O site do Diário Oficial pediu
  captcha; lemos a cópia em PDF que o Ministério da Previdência põe na sua página de legislação
  (com o cabeçalho do DOU).
- **Decreto 12.797/2025**, Planalto: salário mínimo de R$ 1.621,00 em 2026.
- **Lei 10.666/2003**, Planalto: art. 4º (a empresa desconta e recolhe a parte do autônomo) e
  art. 10 (o RAT pode cair até a metade ou dobrar).
- **Decreto 3.048/1999**, art. 202-A, § 1º, Planalto: o FAP vai de 0,5 a 2.
- **Lei 12.546/2011**, arts. 7º-A, 8º-A e 9º-A, Planalto, com a **Lei 14.973/2024**: a
  desoneração da folha e a volta gradual dos 20%.
- **Lei Complementar 123/2006**, art. 18-A, § 3º, IV e V, e **LC 238/2026**, Planalto: o MEI.

Nenhuma notícia foi usada como fonte. Uma busca na internet só serviu para achar o número da
portaria e do decreto; os textos foram lidos nas fontes oficiais acima.

## A lei diz

**O desconto do empregado** (EC 103, art. 28; Portaria 13/2026, Anexo II). Vale para empregado,
doméstico e avulso:

| parte do salário            | alíquota |
|-----------------------------|----------|
| até R$ 1.621,00             | 7,5%     |
| de R$ 1.621,01 a R$ 2.902,84 | 9%      |
| de R$ 2.902,85 a R$ 4.354,27 | 12%     |
| de R$ 4.354,28 a R$ 8.475,55 | 14%     |

Cada alíquota pega só o pedaço do salário que cai na sua faixa (EC 103, art. 28, § 1º). Acima de
R$ 8.475,55 (o teto, Portaria art. 2º; Lei 8.212, art. 28, § 5º) não se desconta mais nada.

**A parte da empresa** (Lei 8.212, art. 22):
- 20% sobre tudo o que paga aos empregados, **sem teto** (inciso I);
- o RAT, para acidentes de trabalho: 1%, 2% ou 3%, conforme o risco da atividade principal
  (inciso II). O FAP multiplica esse número por algo entre 0,5 e 2, conforme os acidentes da própria
  empresa (Lei 10.666, art. 10; Decreto 3.048, art. 202-A, § 1º);
- 20% sobre o que paga a autônomos (inciso III);
- bancos, seguradoras e parecidos pagam mais 2,5% (§ 1º).

**Prefeituras pequenas** (art. 22, § 17, pela Lei 14.973/2024): as cidades com coeficiente do FPM
abaixo de 4,0 pagam 8% até 2024, 12% em 2025, **16% em 2026** e 20% a partir de 2027, se
estiverem em dia com o art. 60 da Lei 9.069 (§ 18).

**A volta da folha nas empresas desoneradas** (Lei 12.546, art. 9º-A). Empresas de certos setores
podiam pagar uma porcentagem da receita (de 1% a 4,5%, arts. 7º-A e 8º-A) em vez dos 20% sobre a
folha. De 2025 a 2027, elas "poderão" pagar uma mistura:

| ano  | da alíquota sobre a receita | dos 20% sobre a folha |
|------|-----------------------------|-----------------------|
| 2025 | 80%                         | 25%                   |
| 2026 | 60%                         | 50%                   |
| 2027 | 40%                         | 75%                   |

Na mistura, o 13º salário não paga a parte da folha (§ 1º). Quem entra na mistura promete manter
pelo menos 75% dos empregados do ano anterior (Lei 14.973, art. 4º).

**Quem trabalha por conta própria:**
- autônomo e facultativo: 20% do que ganha (ou declara) no mês, até o teto (Lei 8.212, art. 21 e
  art. 28, III e IV);
- plano simplificado: 11% do salário mínimo, sem direito a aposentadoria por tempo de contribuição
  (art. 21, § 2º, I);
- MEI e dona de casa de baixa renda: 5% do salário mínimo (art. 21, § 2º, II; LC 123,
  art. 18-A, § 3º, IV);
- autônomo que trabalha para empresa: a empresa paga 20% e desconta a parte dele (Lei 10.666,
  art. 4º); ele abate 45% do que a empresa pagou, até 9% do que ganhou (Lei 8.212, art. 30, § 4º).

**Limite do MEI:** R$ 81 mil por ano em 2026; R$ 110 mil em 2027 (LC 238, art. 2º); R$ 140 mil
a partir de 2028 (LC 238, art. 1º e art. 10, I).

## O órgão diz

O Ministério da Previdência repete a tabela e o teto da portaria na notícia de 9/1/2026
("Benefícios com valor acima do salário mínimo são reajustados em 3,9%"). Nada além disso foi lido.
Ficam para ler: as instruções da Receita sobre o FAP e os "terceiros".

## Provado no Lean

- **Sem degrau.** Se o salário sobe R$ 100, o desconto sobe entre R$ 0 e R$ 14. Ganhar mais nunca
  diminui o que sobra: de cada R$ 100 a mais, pelo menos R$ 86 ficam (antes do imposto de renda).
  Vale para qualquer salário.
- **O teto limita.** De R$ 8.475,55 para cima, o desconto é sempre R$ 988,09. Ninguém paga mais
  que isso.
- **A alíquota efetiva nunca passa de 11,66%**, embora a última faixa seja de 14%. O pior caso é
  quem ganha exatamente o teto (11,658%). Acima do teto, a efetiva cai.
- **Exemplos:** salário mínimo, R$ 121,58; R$ 3.000, R$ 248,60; R$ 5.000, R$ 501,51; R$ 10.000,
  R$ 988,09.
- **Como seria a regra antiga** (alíquota da faixa sobre o salário inteiro, que o art. 20 da Lei
  8.212 ainda descreve): um centavo acima de R$ 1.621 custaria R$ 24,32 a mais de INSS; hoje custa
  menos de um décimo de centavo. Em R$ 4.354,27, o degrau seria de R$ 87,09.
- **Empresa.** Com o FAP, o RAT vai de 0,5% a 6%. Sem contar os terceiros, cada R$ 1 de salário
  custa à empresa entre R$ 1,205 e R$ 1,26. A parte da empresa não tem teto: acima de
  R$ 8.475,55, o desconto do empregado para de crescer, mas a empresa continua pagando 20% + RAT
  sobre cada real.
- **Exemplo de R$ 3.000** (RAT 2%, FAP 1): a empresa paga R$ 660 e o empregado R$ 248,60. O INSS
  leva R$ 908,60 dos R$ 3.660 que o emprego custa, mais de 24%.
- **Prefeituras pequenas:** 16% em 2026; de 2027 em diante, 20% como todo mundo.
- **Quando a mistura compensa.** Em 2026, a mistura só sai mais barata que os 20% sobre a folha
  se a folha for pelo menos 6 vezes a alíquota da receita vezes a receita. Em 2025 eram 5,33
  vezes; em 2027 serão 8 vezes. Para uma empresa de tecnologia (4,5% sobre a receita): folha de
  pelo menos 27% da receita em 2026 e 36% em 2027.
- **Exemplo de tecnologia:** receita de R$ 1 milhão e folha de R$ 300 mil no ano. Antes pagava
  R$ 45 mil; na mistura, R$ 51 mil (2025), R$ 57 mil (2026) e R$ 63 mil (2027). Só sobre a folha,
  R$ 60 mil. Em 2027 essa empresa paga menos saindo da mistura.
- **Autônomo para empresa paga 11%:** com a empresa pagando 20%, o abatimento é sempre 9%.
- **Valores fixos de 2026:** plano simplificado R$ 178,31; MEI R$ 81,05; autônomo no teto
  R$ 1.695,11. Para quem ganha pelo menos um salário mínimo, MEI < simplificado ≤ autônomo comum.
- **O mesmo trabalho de R$ 3.000 por mês** (RAT 2%, FAP 1, sem terceiros, antes do imposto de
  renda):

  | formato                        | INSS de quem trabalha | INSS de quem paga | custo    | fica com quem trabalha |
  |--------------------------------|-----------------------|-------------------|----------|------------------------|
  | CLT                            | R$ 248,60             | R$ 660            | R$ 3.660 | R$ 2.751,40            |
  | autônomo para empresa          | R$ 330                | R$ 600            | R$ 3.600 | R$ 2.670               |
  | autônomo para pessoa física    | R$ 600                | –                 | R$ 3.000 | R$ 2.400               |
  | autônomo, plano simplificado   | R$ 178,31             | –                 | R$ 3.000 | R$ 2.821,69            |
  | MEI                            | R$ 81,05              | –                 | R$ 3.000 | R$ 2.918,95            |

- **O MEI paga fixo; a CLT cresce.** Entre R$ 2.000 e R$ 6.000 por mês, o INSS da CLT (empresa +
  empregado) sobe R$ 1.365,83; o do MEI fica em R$ 81,05.

## Nossa leitura (não é fato)

- **O centavo entre as faixas.** A portaria escreve "até 1.621,00" e "de 1.621,01". O módulo
  trata o limite como um ponto só (R$ 1.621,00): o que passa disso paga 9%. Como os salários são
  em centavos, dá o mesmo.
- **O art. 20 da Lei 8.212 ficou velho, mas não foi revogado.** Ele ainda traz a tabela de 1995 e
  diz "de forma não cumulativa". A EC 103 manda usar a tabela nova "até que lei altere as
  alíquotas"; lemos que a EC prevalece, e a portaria segue essa leitura.
- **A comparação de formatos** não diz qual é "melhor". Os formatos dão direitos diferentes:
  quem paga como MEI ou no plano simplificado abre mão da aposentadoria por tempo de contribuição,
  a não ser que complemente a diferença depois (art. 21, § 2º e § 3º). O CLT tem também FGTS,
  férias e 13º. E, se o trabalho tem cara de emprego, contratar como MEI ou autônomo pode ser
  questionado; não lemos essas regras. A tabela só mostra o que a lei cobra de cada formato.
- **A mistura de 2027 pode sair mais cara.** O texto diz "poderão contribuir", e lemos que a
  empresa pode sair da mistura e pagar só sobre a folha. Não conferimos se a lei ou a Receita
  impõem prazo ou condição para essa troca (as regras da opção, no art. 9º da Lei 12.546, não
  foram lidas nesta rodada).

## Atenção

- **Fica de fora:** os "terceiros" (salário-educação e Sistema S), que são cobrados junto com o
  INSS na folha mas não vão para a Previdência; no módulo eles são um número livre, sem valor. O
  FGTS (8%), que não é contribuição ao INSS. O adicional de 2,5% dos bancos. O adicional de quem
  tem aposentadoria especial (não lido). O empregador doméstico, o produtor rural, a agroindústria e os
  clubes de futebol, que têm regras próprias. As atividades do MEI que pagam 20% de patronal
  (LC 123, art. 18-B, não lido). As regras de quem ganha menos que o mínimo no mês (EC 103, art. 29).
- **Números de exemplo:** o RAT de 2% e o FAP 1; a receita e a folha da empresa de tecnologia; os
  salários dos exemplos. As alíquotas, faixas, mínimo e teto são os da lei e da portaria.
- **Tudo muda em janeiro.** As faixas e o teto são corrigidos todo ano pela portaria do reajuste
  dos benefícios (EC 103, art. 28, § 2º); o fim da 1ª faixa acompanha o salário mínimo. Os números
  aqui só valem para 2026.
- **O módulo não usa as contas do imposto de renda.** O INSS descontado entra como dedução no IR
  ([Legislacao/ImpostoRenda.lean](Legislacao/ImpostoRenda.lean)), mas os dois módulos ainda não
  conversam.
