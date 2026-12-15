# Maranhão: as regras fiscais em Lean

Módulo: [Legislacao/Estados/MA.lean](../Legislacao/Estados/MA.lean). 30 teoremas, sem `sorry` nem
`axiom`. Conferido com `lake env lean Legislacao/Estados/MA.lean` em 15/12/2026. Um teorema falso
numa cópia (herança de R$ 300 mil = R$ 9.001) foi recusado.

**Não há texto consolidado que pudéssemos abrir.** O site de legislação da Sefaz-MA
(`sistemas1.sefaz.ma.gov.br`) recusa a conexão por certificado inválido, e a Assembleia publica cada
lei em PDF, sem versão compilada. Montamos o texto em vigor a partir do original da Lei 7.799/2002 e
de cada lei que mudou os artigos usados, todas baixadas do arquivo oficial da Assembleia. Pode haver
alguma lei que mexeu nesses artigos e que não achamos. Usamos uma cópia de terceiros (OCDE, texto
consolidado até 2012) só para saber quais leis procurar; nenhum número vem dela.

## Leis lidas

| Assunto | Texto | Onde |
|---|---|---|
| ICMS (texto de 2002) | Lei 7.799/2002, art. 23 | [Assembleia](https://arquivos.al.ma.leg.br:8443/ged/legislacao/LEI_7799) |
| ICMS: mudanças | Leis 10.542/2016, 10.956/2018, 11.011/2019, 11.184/2019, 11.224/2020 | [10.542](https://arquivos.al.ma.leg.br:8443/ged/legislacao/LEI_10542), [10.956](https://arquivos.al.ma.leg.br:8443/ged/legislacao/LEI_10956), [11.011](https://arquivos.al.ma.leg.br:8443/ged/legislacao/LEI_11011), [11.184](https://arquivos.al.ma.leg.br:8443/ged/legislacao/LEI_11184), [11.224](https://arquivos.al.ma.leg.br:8443/ged/legislacao/LEI_11224) |
| ICMS: geral de 20%, 22% e 23% | Lei 11.867/2022 (arts. 14 a 16, 49), Lei 12.120/2023 (arts. 41, 42, 45, 46), Lei 12.426/2024 (arts. 3º, 5º, 11, 13, 16) | [11.867](https://arquivos.al.ma.leg.br:8443/ged/legislacao/LEI_11867), [12.120](https://arquivos.al.ma.leg.br:8443/ged/legislacao/LEI_12120), [12.426](https://arquivos.al.ma.leg.br:8443/ged/legislacao/LEI_12426) |
| Fundo de pobreza (FUMACOP) | Lei 8.205/2004, arts. 2º, V, e 5º; Lei 12.577/2025 (art. 9º) | [8.205](https://arquivos.al.ma.leg.br:8443/ged/legislacao/LEI_8205), [12.577](https://arquivos.al.ma.leg.br:8443/ged/legislacao/LEI_12577) |
| IPVA e ITCD | Lei 10.283/2015, art. 6º (arts. 88 e 110 da Lei 7.799) | [Assembleia](https://arquivos.al.ma.leg.br:8443/ged/legislacao/LEI_10283) |
| ITCD: o que não muda | Lei 11.387/2020 | [Assembleia](https://arquivos.al.ma.leg.br:8443/ged/legislacao/LEI_11387) |
| Previdência | LC 219/2019 (arts. 4º e 5º: arts. 55 e 58 da LC 73/2004) | [Assembleia](https://arquivos.al.ma.leg.br:8443/ged/legislacao/LC_219) |
| Pessoal, dívida, saúde, educação | RGF (Anexos 1 e 2) do 3º quadrimestre e RREO Anexo 14 de 2025 | [Siconfi, API do Tesouro](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf?an_exercicio=2025&in_periodicidade=Q&nr_periodo=3&co_tipo_demonstrativo=RGF&no_anexo=RGF-Anexo%2001&co_esfera=E&co_poder=E&id_ente=21) |

## O que achamos

**1. A alíquota geral mais alta da vizinhança.**
- **A lei diz:** 18% até março de 2023, 20% (Lei 11.867), 22% desde 19/2/2024 (Lei 12.120) e 23%
  desde 23/2/2025 (Lei 12.426).
- Em três anos, 5 pontos: numa compra de R$ 1.000, R$ 50 a mais. São R$ 25 a mais que no Recife
  (20,5%) e R$ 30 a mais que em Fortaleza (20%).
- Cigarro, arma, joia e perfume importado pagam 30,5%, mais 2 pontos do fundo de pobreza:
  **32,5%**. Bebida alcoólica, 28,5% + 2 = 30,5%.
- **Nossa leitura:** somamos o adicional do FUMACOP à alíquota do art. 23, porque a Lei 8.205 diz
  "parcela adicional ... de dois pontos percentuais". Não conferimos se a Sefaz faz a mesma conta.

**2. Degraus do fundo de pobreza.** Desde 2024 e 2025, o FUMACOP pega o celular "a partir de
R$ 5.000" e o carro "com valor venal acima de R$ 150.000", sobre o preço inteiro.
- Um celular de R$ 4.999,99 paga uns R$ 1.150 de ICMS; o de R$ 5.000, R$ 1.250.
- Um carro de R$ 150.000 paga R$ 34.500 de ICMS; com um centavo a mais, R$ 37.500. **Um centavo
  custa R$ 3.000.** E o mesmo centavo muda o IPVA de 2,5% para 3%: mais R$ 750 por ano.

**3. Fundo de pobreza no diesel.**
- **A lei diz:** a Lei 8.205 (art. 5º, XXVI, posto em 2018) ainda cobra os 2 pontos no óleo diesel e
  no biodiesel. Em 2025 a Lei 12.426 tirou gasolina, energia e telefonia da lista, mas deixou o
  diesel.
- **Nossa leitura:** não combina com o "supérfluos" do ADCT (art. 82, § 1º) nem com a LC 194. Na
  prática, desde 2023 o ICMS do diesel é um valor fixo por litro, igual no país (LC 192), e os 16,5%
  + 2 do texto não são usados. O texto ficou morto, mas não foi revogado. O mesmo vale para os 14% do
  gás de cozinha.

**4. A letra que se repetiu.**
- **A lei diz:** a Lei 10.956/2018 criou a faixa de 28,5%. No PDF da Assembleia, a alínea "g"
  aparece duas vezes (drones e outras aeronaves), e a lista termina em "i) joias".
- As leis seguintes contam como se não houvesse letra repetida: a 11.867 revoga a alínea "i" para
  tirar a gasolina (LC 194), a 12.120 acrescenta a "k" sem que exista "j", e a 12.426 revoga a "j"
  (joias).
- **Pela letra impressa**, a 11.867 teria revogado as joias e deixado a gasolina a 28,5%, acima da
  geral. Num tanque de R$ 250, R$ 13,75 de diferença.
- **Nossa leitura:** vale a contagem das leis seguintes. O Lean prova as duas leituras.

**5. IPVA: cumpre a EC 137, mas tem degraus.**
- **A lei diz:** carro 2,5% até R$ 150 mil e 3% acima; moto 1% até R$ 10 mil e 2% acima; ônibus e
  caminhão 1%; barco e avião 3%. Isentos: veículo terrestre com mais de 15 anos, moto de até 110 cc,
  táxi, mototáxi até 200 cc.
- **Provado:** todo veículo de rua com 16 anos ou mais não paga, moto incluída. Cumpre a EC 137.
- **Degraus:** carro de R$ 150 mil paga R$ 3.750; com um centavo a mais, R$ 4.500. Moto de
  R$ 10 mil paga R$ 100; com um centavo a mais, R$ 200. A moto de 110 cc não paga; a de 111 cc e
  R$ 9 mil paga R$ 90. Carro de R$ 20 mil paga R$ 500 com 15 anos e nada com 16.
- **A lei diz também** (art. 88, § 2º) que o secretário corrige "os valores que servirão de base de
  cálculo" todo 2 de janeiro. Não está claro se isso inclui os limites de R$ 10 mil e R$ 150 mil.
  Usamos os valores da lei.

**6. O lugar da compra muda o IPVA.**
- **A lei diz:** o elétrico só é isento se comprado em concessionária do Maranhão (art. 92, XI). A
  locadora só paga 1% no automóvel comprado no estado (art. 88, § 3º).
- **Em dinheiro:** o mesmo elétrico de R$ 200 mil não paga nada se comprado em São Luís e paga
  R$ 6.000 por ano se comprado fora. O carro de locadora de R$ 100 mil: R$ 1.000 ou R$ 2.500.
- **Nossa leitura:** a Constituição (art. 152) proíbe "diferença tributária entre bens ... em razão
  de sua procedência". Não procuramos decisão do STF sobre a lei do Maranhão.

**7. ITCD: degraus sobre o total.**
- **A lei diz:** herança 3% até R$ 300 mil, 4% até 600 mil, 5% até 900 mil, 6% até 1,2 milhão e 7%
  acima. Doação 1%, 1,5% e 2%. A alíquota é escolhida pela "soma dos valores venais" e vale sobre o
  valor todo. Isentos: o monte de herança até 32 salários mínimos (R$ 51.872) e a doação até 21
  (R$ 34.041) por donatário.
- **Degraus:** a herança de R$ 300.000 paga R$ 9.000; com um centavo a mais, R$ 12.000. O monte de
  R$ 51.872 não paga; com um centavo a mais, paga R$ 1.556,16.
- **Nossa leitura:** a LC 227/2026 (art. 156, § 2º) manda cada alíquota valer só "naquilo que a
  exceder". Faixa por faixa, R$ 1 milhão pagaria R$ 42.000; pela lei do Maranhão, R$ 60.000. A lei
  também não diz se a "soma" é do quinhão de cada herdeiro ou do monte; a EC 132 pede o quinhão.
- **Doar em vida custa um terço:** R$ 1 milhão paga R$ 60.000 como herança e R$ 20.000 como doação.
- **Doações seguidas:** a lei soma as doações "no mesmo exercício fiscal". Doar R$ 600 mil de uma
  vez custa R$ 12.000; em seis anos de R$ 100 mil, R$ 6.000.

**8. Previdência: igual à União.**
- **A lei diz:** a LC 219/2019 manda o servidor pagar a tabela do art. 11 da EC 103 (7,5% a 22%,
  faixa por faixa), e o Estado o dobro, entre 15% e 44% do salário.
- **Provado:** o servidor do Maranhão paga exatamente o que paga o da União, para qualquer salário.
  Cumpre a EC 103 sem a dúvida de leitura que existe em Pernambuco e no Ceará.
- Com R$ 3 mil, paga R$ 248,60 (R$ 420 no Recife e em Fortaleza). Com R$ 30 mil, R$ 4.443,14
  (R$ 4.200 nos vizinhos).
- O aposentado só paga sobre o que passa do teto do INSS: o de R$ 5 mil não paga nada (em Fortaleza,
  R$ 246,12).
- O fundo tem déficit: −R$ 873 milhões no plano civil maior, −R$ 422 milhões no outro e −R$ 602
  milhões nos militares em 2025.

**9. Contas de 2025 (Siconfi): o Maranhão cumpre tudo, com folga.**
- Pessoal do Executivo: 30,14% da receita (limite 49%). O menor dos três vizinhos (PE 41,3%,
  CE 40,9%).
- Dívida líquida: 5,35% da receita (limite 200%). Em agosto era negativa: o caixa passava da dívida.
  A dívida bruta é 24,2% da receita; R$ 2,6 bilhões dela são precatórios vencidos e não pagos.
- Educação: 25,86% (mínimo 25%), folga de R$ 244 a 249 milhões. Saúde: 14,75% (mínimo 12%).
- Resultado primário: +R$ 910,8 milhões, meta de +R$ 711,8 milhões.
- **O órgão declara** "372,07" como percentual do resultado nominal sobre a meta. A meta era
  +R$ 226,1 milhões e o resultado −R$ 841,3 milhões: a conta dá −372,07%. O sinal sumiu.

## O que cumpre

- Energia, telecomunicação e etanol pagam a geral, sem fundo de pobreza, desde a Lei 12.426.
- Nenhuma alíquota de ICMS passa de 32,5% (com o FUMACOP).
- IPVA: EC 137 cumprida com folga (16 anos), também para moto.
- ITCD: no máximo 7% (abaixo dos 8% do Senado).
- Previdência: tabela igual à da União; parte do Estado entre uma e duas vezes a do servidor.
- Pessoal, dívida, saúde e educação dentro dos limites em 2025.

## O que não conferimos

- O texto consolidado da Lei 7.799: o site da Sefaz-MA não abre (certificado) e a Assembleia não
  tem versão compilada. Pode faltar alguma lei que mudou os arts. 23, 88, 92 ou 110.
- A lista inteira do FUMACOP (art. 5º, incisos XV a XXV), que vem de leis que não achamos, e se a
  vigência do fundo (o art. 1º falava em 2010) foi prorrogada por lei estadual.
- Se a Sefaz soma o FUMACOP à alíquota do art. 23 do jeito que lemos.
- A LC 73/2004 consolidada (o caput do art. 55, que diz quem contribui) e a lei que criou o segundo
  plano previdenciário.
- Se os limites do IPVA (R$ 10 mil e R$ 150 mil) são corrigidos pela resolução anual. O mesmo vale
  para o ITCD: o art. 110, parágrafo único, III, da Lei 10.283/2015 manda o secretário divulgar
  todo 2 de janeiro "os valores que servirão de base de cálculo". Se isso corrige as faixas de
  R$ 300 mil, R$ 600 mil e outras, os degraus mudam de lugar (não mudam de tamanho).
- Propag e Regime de Recuperação Fiscal: não procuramos adesão.
- Os benefícios por decreto e convênio do Confaz.
