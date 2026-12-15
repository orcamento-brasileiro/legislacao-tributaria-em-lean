# Santa Catarina em Lean: notas

Módulo: [Legislacao/Estados/SC.lean](../Legislacao/Estados/SC.lean) (namespace `Estados.SC`), 31
teoremas, sem `sorry` nem `axiom`. Conferido com `lake env lean Legislacao/Estados/SC.lean` em
15/12/2026. Teste de sanidade: numa cópia, mudar o empate da previdência para `empate + 1` faz o
`grind` recusar a prova.

## Leis lidas (15/12/2026)

| Assunto | Texto | Onde |
|---|---|---|
| ICMS | Lei 10.297/1996, arts. 19 e 20 e Anexo I | [Sefaz-SC](http://legislacao.sef.sc.gov.br/html/leis/1996/lei_96_10297.htm) |
| IPVA | Lei 7.543/1988, arts. 5º, 6º e 8º | [Sefaz-SC](http://legislacao.sef.sc.gov.br/html/leis/1988/lei_88_7543.htm) |
| ITCMD | Lei 13.136/2004, arts. 9º e 10 | [Sefaz-SC](http://legislacao.sef.sc.gov.br/html/leis/2004/lei_04_13136.htm) |
| Previdência | LC 412/2008, arts. 17 e 61 (redações das LCs 662/2015, 773/2021 e 848/2023) | [Alesc, texto compilado](https://leis.alesc.sc.gov.br/ato-normativo/16358) |
| Interestadual | Resolução do Senado 22/1989 | já no módulo `Icms` |
| Gasto e dívida | LRF arts. 19, 20, 22, 59; Resolução do Senado 40/2001, art. 3º; LC 141/2012, art. 6º; CF art. 212 | Planalto (já usados em `Minimos` e `Pessoal`) |
| Números de 2025 | RGF Anexos 1 e 2 (3º quadrimestre), RREO Anexo 14 (6º bimestre) | [API do Siconfi](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf) |

Sobre o texto revogado: o site da Sefaz-SC mostra só a "redação atual" (classe `redaoatual`); os
itens revogados aparecem como "REVOGADA", sem o texto antigo. Na lei da Alesc, o texto antigo vem
marcado e foi limpo (45 mil caracteres de texto riscado descartados).

## O que o módulo diz

### ICMS

- **A lei diz:** 17% em geral; 25% no supérfluo (cerveja, bebidas alcoólicas, cigarro, perfume,
  peles, asa-delta, armas); 12% na energia de casa até 150 kWh, energia do produtor rural até
  500 kWh, transporte de passageiros, cesta popular (carne, leite, pão, café, farinha…), material de
  construção, restaurante e **em toda venda para outra empresa que paga ICMS** (art. 19, III, n).
  Os 25% da energia e da telecomunicação (alíneas "a" e "c" do inciso II) foram revogados. Para
  outro estado: 12% para MG, PR, RJ, RS e SP; 7% para os demais (art. 20).
- **Provado:**
  - nenhuma alíquota passa de 25%; energia, telecom e transporte ficam na geral ou abaixo, como pede
    a LC 194 e o STF (Tema 745);
  - energia de casa por faixas, sem degrau: 300 kWh a R$ 1 pagam R$ 43,50, não R$ 51;
  - **os 12% entre empresas só adiam o imposto:** o total continua 17% do preço final (o atacado
    vende por R$ 1.000 com R$ 120; o mercado revende por R$ 1.500 e paga R$ 135; total R$ 255);
  - as alíquotas para outros estados são as da Resolução do Senado.
- **Nossa leitura:** SC não tem adicional de fundo de combate à pobreza (procuramos no texto
  inteiro). Combustíveis ficaram fora: desde 2023 pagam valor fixo por litro definido no Confaz,
  igual em todos os estados.

### IPVA

- **A lei diz:** 2% carro, utilitário e motor-casa; 1% moto, caminhão, ônibus e qualquer carro de
  locadora; 0,5% avião. Isentos: veículo terrestre com 30 anos ou mais, moto até 200 cm³ (se o dono
  não levou multa no ano anterior), táxi, ônibus urbano, pessoa com deficiência até R$ 200 mil, e
  outros. A base do usado não pode subir mais que o IPCA de 12 meses (art. 6º, § 11).
- **Provado:**
  - o carro de R$ 100 mil paga R$ 2 mil em SC e R$ 4 mil em SP;
  - **degrau da cilindrada:** moto de R$ 20 mil paga zero com 200 cm³ e R$ 200 com 201 cm³;
  - **a multa vira IPVA:** a moto de 160 cm³ e R$ 15 mil paga zero sem multa e R$ 150 com uma multa
    no ano anterior;
  - com 25 anos, o carro não paga (Constituição, 20 anos) e o caminhão paga (a lei de SC só isenta
    aos 30);
  - **barco não paga, avião paga:** lancha de R$ 500 mil, zero; avião de R$ 500 mil, R$ 2.500.
- **Nossa leitura:** a EC 132 permite cobrar de barco, mas a lei de SC não deu alíquota; sem
  alíquota, não há imposto. A isenção dos 30 anos ficou menor que a imunidade de 20 anos da EC 137
  para carro de passeio; vale a Constituição.

### ITCMD

- **A lei diz:** 1% até R$ 20 mil, 3% até R$ 50 mil, 5% até R$ 150 mil e 7% acima, cada faixa só
  na sua parte. Isento quem recebe até R$ 20 mil (somando 12 meses) e o herdeiro de um único imóvel
  de moradia até R$ 200 mil que não tem outro (na doação, essa isenção acabou em 31/12/2024).
  Doações do mesmo doador ao mesmo donatário em 12 meses se somam.
- **Provado:**
  - **SC já cumpre a progressividade da EC 132** e nunca passa de 8%;
  - herança de R$ 1 milhão: R$ 65.600 em SC (6,56%) e R$ 40 mil em SP (4%);
  - **degrau dos R$ 20 mil:** R$ 20.000 não paga; R$ 20.001 paga R$ 200,03;
  - **degrau do imóvel único:** casa de R$ 200 mil, zero; de R$ 200.001, R$ 9.600,07;
  - **a janela de 12 meses:** duas doações de R$ 150 mil no mesmo ano pagam R$ 16.600; com 13 meses
    entre elas, R$ 12.200.
- **Nossa leitura:** a LC 227/2026 (art. 155) manda somar doações sucessivas; não conferimos se ela
  fixa outra janela. Se fixar, a de 12 meses de SC fica para trás.

### Previdência dos servidores

- **A lei diz:** servidor paga 14% sobre o salário (quem entrou depois da previdência complementar,
  só até o teto do INSS). Em 2026, aposentado e pensionista pagam 14% só sobre o que passa de 3
  salários mínimos (R$ 4.863); com doença grave, só sobre o que passa do teto do INSS. O estado paga
  28% pelo servidor do Fundo Financeiro e 14% pelo do SC Futuro.
- **Provado:**
  - aposentado de R$ 6 mil paga R$ 159,18 em SC e nada na União;
  - SC cobra do aposentado sempre menos que o máximo que a Constituição deixa (acima de 1 mínimo);
  - **alíquota única contra a tabela da União:** abaixo de R$ 21.245,97 o servidor de SC paga mais
    que o da União; acima, paga menos; empatam exatamente nesse valor. Com R$ 5 mil: R$ 700 em SC,
    R$ 501,51 na União. No teto do serviço público: R$ 6.491,27 em SC, R$ 7.552,71 na União;
  - a parte do estado (28% e 14%) cabe na regra de 1 a 2 vezes da Lei 9.717.
- **Nossa leitura:** a EC 103 (art. 9º, § 4º) proíbe o estado com déficit de cobrar "inferior" à
  União. Comparando alíquota com alíquota (14% com 14%), SC está no piso. Comparando salário a
  salário, quem ganha mais de R$ 21.245,97 paga menos que pagaria na União. A emenda não diz qual
  comparação vale.

### Gasto e dívida (2025)

- **A lei diz:** pessoal do Executivo até 49% da receita corrente líquida (alerta a 90% disso);
  dívida líquida até 2 vezes a receita; saúde 12% e educação 25% dos impostos.
- **Os dados mostram (Siconfi):** pessoal do Executivo R$ 19,66 bi de R$ 50,79 bi (38,7%, abaixo do
  alerta de 44,1%); dívida líquida R$ 11,88 bi (23,3% da receita); saúde 16,19%; educação 26,71%;
  resultado primário de R$ 107 milhões (a meta era R$ 311 milhões).
- **Provado:** SC cumpre os quatro limites em 2025, com folga.
- **O órgão diz:** a Sefaz-SC criou em abril de 2025 um grupo para estudar a entrada no Propag
  ([notícia](https://www.sef.sc.gov.br/noticias/grupo-de-trabalho-criado-pela-fazenda-estuda-cenarios-para-santa-catarina-decidir-sobre-adesao-ao-propag));
  a dívida com a União era "pouco mais de R$ 11 bilhões".

## O que não foi conferido

- Se SC entrou no Propag (o prazo era 31/12/2025): não achamos aditivo nem notícia oficial.
- Teto de gastos estadual: não achamos regra em vigor (o da renegociação de 2016, LC 156, era de 2
  anos).
- Os benefícios do regulamento do ICMS (RICMS/SC, decreto 2.870/2001), como os regimes especiais de
  importação (TTD): só a lei foi lida.
- O valor por litro dos combustíveis em SC (convênio do Confaz, igual para todos).
- A isenção do IPVA de pessoa com deficiência e os prazos de pagamento (regulamento).
- Os números de 2025 são os declarados pelo estado; não refizemos a conta linha a linha.
- A EC 137 fala de "veículos de passeio"; tratamos utilitário igual ao carro de passeio.

---

## Para colar no README

### 30a. Santa Catarina ([Legislacao/Estados/SC.lean](Legislacao/Estados/SC.lean); detalhes em [estados/SC.md](estados/SC.md))

Lidos em 15/12/2026: Leis 10.297/1996 (ICMS), 7.543/1988 (IPVA) e 13.136/2004 (ITCMD) no site da
Sefaz-SC; LC 412/2008 (previdência) no site da Alesc; RGF e RREO de 2025 no Siconfi. 31 teoremas,
sem `sorry`.

**A lei diz:**
- ICMS de 17%; 25% para cerveja, bebida, cigarro, perfume e armas; 12% para energia de casa até
  150 kWh, transporte de passageiros, comida popular, restaurante e **toda venda para outra empresa**.
- IPVA de 2% para carro (o de SP é 4%), 1% para moto, caminhão, ônibus e locadora, 0,5% para avião.
- ITCMD por faixas, de 1% a 7%. Isentos: quem recebe até R$ 20 mil e o herdeiro de uma única casa
  de até R$ 200 mil.
- O servidor paga 14%; o aposentado paga 14% sobre o que passa de 3 salários mínimos (R$ 4.863).

**Provado:**
- Os 12% entre empresas só adiam o imposto: no fim, o estado recebe os mesmos 17% do preço final.
- Energia, telecomunicação e transporte não pagam mais que a alíquota geral, como manda o STF.
- **Degraus:** uma moto de 201 cm³ paga R$ 200 e a de 200 cm³ não paga nada; quem herda R$ 20.001
  paga R$ 200,03 e quem herda R$ 20.000 não paga; uma casa herdada de R$ 200.001 paga R$ 9.600,07 e
  a de R$ 200.000 não paga nada.
- **A multa de trânsito cobra IPVA:** a moto pequena só é isenta se o dono não levou multa no ano
  anterior; com uma multa, a de R$ 15 mil paga R$ 150.
- Herança de R$ 1 milhão paga R$ 65.600 em SC e R$ 40 mil em SP. SC já é progressivo, como pede a
  EC 132.
- Esperar 13 meses entre duas doações de R$ 150 mil economiza R$ 4.400.
- Servidor de SC paga mais que o da União até R$ 21.245,97 de salário e menos acima disso.
- Em 2025 SC cumpriu tudo, com folga: pessoal do Executivo 38,7% da receita (limite 49%), dívida
  líquida 23% (limite 200%), saúde 16,2% (mínimo 12%), educação 26,7% (mínimo 25%).

**Nossa leitura:**
- Barco não paga IPVA em SC: a EC 132 deixou cobrar, mas a lei não deu alíquota (avião tem 0,5%).
- A EC 103 manda o estado com déficit não cobrar "menos que a União". Com 14% retos, SC empata na
  alíquota, mas cobra menos que a União de quem ganha mais de R$ 21 mil. A emenda não diz qual
  comparação vale.

**Falta:** saber se SC entrou no Propag; o regulamento do ICMS e seus regimes especiais; a janela
da LC 227 para somar doações.
