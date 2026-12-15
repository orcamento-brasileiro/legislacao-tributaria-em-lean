# Pará: as regras fiscais em Lean

Módulo: [Legislacao/Estados/PA.lean](../Legislacao/Estados/PA.lean). 35 teoremas, sem `sorry` nem
`axiom`. Conferido com `lake env lean Legislacao/Estados/PA.lean` em 15/12/2026. Um teorema falso
numa cópia (doação de R$ 600 mil = R$ 12.000) foi recusado.

Os textos foram lidos em 15/12/2026. O site de leis da Secretaria da Fazenda (Sefa,
`sefa.pa.gov.br`, que manda para `antigo.sefa.pa.gov.br`) não respondeu nem por `curl` nem pela
ferramenta de leitura. Tudo veio do **Banco de Leis da Assembleia** (Alepa), que tem o PDF de cada
lei como publicada e, para as leis antigas, uma consolidação com o texto anterior escrito por
extenso ("A redação anterior continha o seguinte teor"). Usamos só o texto em vigor e juntamos à
mão as leis que mudaram cada artigo.

## Leis lidas

| Assunto | Texto | Onde |
|---|---|---|
| ICMS | Lei 5.530/1989, art. 12 (consolidação da Alepa, até a Lei 7.322/2009) | [Alepa](https://bancodeleis.alepa.pa.gov.br/arquivos/lei5530_1989_48941.pdf) |
| ICMS geral de 19% | Lei 9.755/2022 | [Alepa](https://bancodeleis.alepa.pa.gov.br/arquivos/lei9755_2022_29351.pdf) |
| ICMS: máquinas a 12%; tintas a 12% em 2025 | Leis 9.259/2021 e 11.215/2025 | [9.259](https://bancodeleis.alepa.pa.gov.br/arquivos/lei9259_2021_98164.pdf), [11.215](https://bancodeleis.alepa.pa.gov.br/arquivos/lei11215_2025_15162.pdf) |
| Lista dos "supérfluos" | Lei 5.546/1989 | [Alepa](https://bancodeleis.alepa.pa.gov.br/arquivos/lei5546_1989_73446.pdf) |
| IPVA | Lei 6.017/1996 (consolidação da Alepa, até 2014) | [Alepa](https://bancodeleis.alepa.pa.gov.br/arquivos/lei6017_1996_68315.pdf) |
| IPVA: mudanças | Leis 8.867/2019, 10.288/2023, 10.307/2023, 11.233/2025 (moto até 200 cc, locadora 1%) e 11.282/2025 (elétrico) | [8.867](https://bancodeleis.alepa.pa.gov.br/arquivos/lei8867_2019_47159.pdf), [11.233](https://bancodeleis.alepa.pa.gov.br/arquivos/lei11233_2025_41694.pdf), [11.282](https://bancodeleis.alepa.pa.gov.br/arquivos/lei11282_2025_33352.pdf) |
| ITCD | Lei 5.529/1989 (isenções, art. 3º) e Lei 8.868/2019 (tabela, art. 8º) | [5.529](https://bancodeleis.alepa.pa.gov.br/arquivos/lei5529_1989_11964.pdf), [8.868](https://bancodeleis.alepa.pa.gov.br/arquivos/lei8868_2019_91629.pdf) |
| Previdência | LC 39/2002, art. 84, na redação da LC 128/2020 | [Alepa](https://bancodeleis.alepa.pa.gov.br/arquivos/lei128_2020_84933.pdf) |
| IPVA de carro velho | EC 137/2025 (art. 155, § 6º, III, "e") e Código de Trânsito, art. 96 | lidos por outras sessões |
| Pessoal, dívida, saúde, educação, primário | RGF (Anexos 1 e 2) e RREO (Anexos 4, 6 e 14) de 2024 e 2025 | [Siconfi, API do Tesouro](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf?an_exercicio=2025&in_periodicidade=Q&nr_periodo=3&co_tipo_demonstrativo=RGF&no_anexo=RGF-Anexo%2001&co_esfera=E&co_poder=E&id_ente=15) |

A busca do Banco de Leis tem uma API (`/api/leis.php?q=...&ano=...`) que procura na ementa. Por ela
achamos as leis que mudaram a Lei 5.530 e a Lei 6.017 de 2016 a 2026.

## O que achamos

**1. O texto do ICMS ainda cobra 30% da comunicação e 25% da energia.**
- **A lei diz:** o art. 12 da Lei 5.530 põe a comunicação a 30%, a energia a 25%, a gasolina a 28% e
  o álcool a 26%. A geral é 19%.
- **A lei federal diz:** a LC 194/2022 (Código Tributário Nacional, art. 18-A) proíbe cobrar desses
  itens mais que a geral.
- **Nossa leitura:** os números do art. 12 são texto morto. Não achamos lei do Pará que os tenha
  mudado depois de 2022. Numa conta de luz de R$ 200, o texto daria R$ 50 de ICMS; a regra federal
  dá R$ 38.
- **O órgão:** não vimos o que a Sefa aplica (o site não respondeu).

**2. O artigo se contradiz no álcool.** O inciso III diz "a alíquota de 25%". Logo abaixo, a alínea
"b" diz 28% a partir de janeiro de 2010 e 26% a partir de setembro de 2010. São 2 números para a
mesma coisa no mesmo inciso. A diferença é R$ 2 num tanque de R$ 200. Hoje o teto da LC 194 deixa
os dois sem efeito.

**3. O site da Assembleia mostra a alíquota velha.** A Lei 5.530 consolidada no Banco de Leis
(arquivo de fevereiro de 2023) ainda diz "17% nas demais operações". A Lei 9.755/2022, no mesmo
site, mudou para 19% desde 16/3/2023. Quem lê o texto consolidado erra R$ 2 em cada R$ 100. O mesmo
acontece no ITCD (a consolidação da Lei 5.529 ainda diz 4% para tudo, a regra de antes de 2020) e
no IPVA (a da Lei 6.017 parou em 2014). E o PDF da Lei 10.917/2025, que a busca lista como
mudança do ICMS, é de outra lei (utilidade pública de uma associação).

**4. Carro novo paga menos ICMS que o produto comum.** O veículo novo vendido com substituição
tributária paga 12% (inciso V, "b"). Um carro de R$ 80 mil leva R$ 9.600; pela geral seriam
R$ 15.200. Em Pernambuco, o mesmo carro paga 22,5% (R$ 18.000).

**5. IPVA: o Pará já cumpre a EC 137, e com folga.**
- **A lei diz:** veículo de uso rodoviário com mais de 15 anos não paga (art. 3º, VI).
- **Provado:** para qualquer veículo, a conta do Pará dá o mesmo que a conta com a EC 137.
- **O degrau:** um carro de R$ 30 mil paga R$ 750 com 15 anos e nada com 16.

**6. IPVA: degraus e uma isenção amarrada às multas.**
- **Elétrico:** com nota de R$ 150.000 não paga; com R$ 150.000,01, paga R$ 3.750 por ano. O valor
  que conta é o da nota do carro novo, não o de hoje. O elétrico que custou R$ 160 mil e hoje vale
  R$ 90 mil paga R$ 2.250 todo ano.
- **Moto até 200 cc**, de quem não tem outro veículo (Lei 11.233/2025): isenção inteira sem multa
  nos últimos 2 anos, de 50% com uma multa e de 30% nos demais casos. Uma moto de R$ 20 mil paga
  nada, R$ 100 ou R$ 140. Com 201 cc, paga R$ 200.
- **Nossa leitura:** amarrar o desconto do imposto ao histórico de multas é incomum. O IPVA é sobre
  a propriedade, e a multa já é a pena da infração.
- **Locadora:** o mesmo carro de R$ 100 mil paga R$ 2.500 de uma pessoa e R$ 1.000 de uma
  locadora.

**7. ITCD: doar em vida nunca custa mais que deixar de herança.**
- **A lei diz:** herança paga de 2% a 6%; doação, de 2% a 4%, faixa por faixa. As faixas são em
  UPF-PA (R$ 5,0155 em 2026).
- **Provado para qualquer valor:** a doação nunca paga mais que a herança do mesmo valor. R$ 1
  milhão paga R$ 39.216,68 de herança e R$ 30.972,10 de doação.
- **Sem isenção por valor:** a herança de R$ 50 mil paga R$ 1.000. Em Pernambuco (isenta até R$ 80
  mil), nada.
- **EC 132:** cada herdeiro é um fato gerador. R$ 4 milhões para um filho pagam R$ 211.662,43;
  para quatro filhos, R$ 156.866,70.

**8. Doações somadas só dentro do ano.** A lei soma as doações do mesmo doador ao mesmo donatário
"dentro de cada ano civil" (art. 8º, § 2º). Doar R$ 600 mil de uma vez paga R$ 14.990,70; em duas
vezes no mesmo ano, o mesmo; em dois anos, R$ 12.000. **Nossa leitura:** a LC 227/2026 (art. 155)
deixa o prazo para o estado, e o Pará ficou com o mais curto: virar o ano economiza R$ 2.990,70.

**9. Previdência: reta de 14%, e o aposentado paga só acima do teto do INSS.**
- O servidor paga 14% sobre tudo. A reta cruza a tabela da União em R$ 21.245,97. Com R$ 3 mil, o
  servidor do Pará paga R$ 420 e o federal R$ 248,60.
- O aposentado paga 14% do que passa do teto do INSS. A Constituição (art. 149, § 1º-A) deixaria o
  Pará cobrar acima do salário mínimo, porque o fundo antigo tem déficit (R$ 1,57 bilhão em 2025).
  O Pará não usa essa porta: o aposentado de R$ 5 mil não paga nada.
- O Estado paga 23% no fundo antigo e 14% no novo, dentro da regra de 1 a 2 vezes.

**10. Contas de 2025 (Siconfi): o Pará cumpre tudo, com folga.**
- Pessoal do Executivo: 38,07% da receita. O limite declarado é 48,6%, e está certo: o Pará tem
  Tribunal de Contas dos Municípios (LRF, art. 20, § 4º).
- Dívida líquida: 9,0% da receita (limite 200%). Em 2024, 7,2%.
- Educação 28,88% (mínimo 25%). Saúde 14,32% (mínimo 12%); em 2024 foi 12,57%, perto do mínimo.
- Resultado primário sem a previdência (como a meta é medida): −R$ 769,1 milhões, contra uma meta de
  −R$ 3,85 bilhões (com a previdência, −R$ 1,22 bilhão).

## O que cumpre

- Nenhuma alíquota de ICMS passa de 30%; com o teto da LC 194, energia, comunicação e combustível
  ficam na geral.
- Na compra de outro estado, o consumidor paga a alíquota do Pará de qualquer jeito (módulo `Icms`).
- IPVA: isenção acima de 15 anos, mais larga que a EC 137. As isenções do barco de pescador e da
  máquina agrícola foram revogadas em 2025 porque a EC 132 os tornou imunes.
- ITCD: no máximo 6% (herança) e 4% (doação), abaixo do teto de 8%, e progressivo pelo quinhão.
- Previdência: 14%, no piso da EC 103; parte do Estado dentro da regra.

## O que não conferimos

- O site da Sefa (legislação, UPF-PA, regulamentos). O valor da UPF-PA de 2026 (R$ 5,0155,
  Portaria Sefa 640/2025) veio de nota de imprensa especializada, não do Diário Oficial.
- Como a Sefa aplica a LC 194 (decreto ou ato próprio). Olhamos os decretos de ICMS de 2022 do
  Banco de Leis e não achamos a mudança de alíquota.
- O inciso II do art. 10 do IPVA: a consolidação da Alepa o mostra só com pontos.
- A numeração atual dos incisos do art. 3º do IPVA (a Lei 11.233 revogou "II e IV"; lemos como
  máquina agrícola e barco de pescador, as duas imunes pela EC 132).
- Leis que mudaram esses artigos sem citar a lei no resumo (a busca só olha a ementa).
- O ICMS da gasolina e do diesel por litro (LC 192) e os benefícios por decreto.
- A cota do ICMS das cidades (Lei 9.674/2022), o RRF e o Propag.
