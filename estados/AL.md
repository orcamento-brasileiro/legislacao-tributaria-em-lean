# Alagoas: as regras fiscais em Lean

Módulo: [Legislacao/Estados/AL.lean](../Legislacao/Estados/AL.lean). 37 teoremas, sem `sorry` nem
`axiom`. Conferido com `lake env lean Legislacao/Estados/AL.lean` em 15/12/2026. Um teorema falso
numa cópia (herança de R$ 1 milhão = R$ 41.000 em vez de R$ 40.000) foi recusado.

Os textos foram lidos em 15/12/2026. O site da Secretaria da Fazenda (`sefaz.al.gov.br`), que
publica as leis consolidadas, não abriu: o certificado do site não pôde ser verificado (a cadeia
vem incompleta). Não contornamos a verificação. Lemos, no sistema da Assembleia Legislativa (SAPL
da ALE-AL), cada lei que alterou as leis dos tributos. As leis originais (5.077/1989, 5.900/1996,
6.555/2004 e 6.558/2004) e a Lei 7.740/2015 não têm texto no SAPL; o que depende só delas está em
"O que não conferimos".

## Leis lidas

| Assunto | Texto | Onde |
|---|---|---|
| ICMS: geral de 20,5% desde 1º/4/2026; cesta básica; gás veicular 12% | Lei 9.776/2025, arts. 1º a 3º | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2025/3699/lei_no_9.776_de_22_de_dezembro_de_2025.pdf) |
| ICMS: geral de 19% e bebida alcoólica 27% | Lei 8.779/2022, arts. 1º, 2º e 4º | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2022/2419/lei_no_8.779_de_20_de_dezembro_de_2022.pdf) |
| ICMS: lista de 12% (avião, fogos, barcos, ultraleves) | Lei 8.967/2023 (promulgada pela Assembleia) | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2023/2647/lei_no_8.967_de_20_de_setembro_de_2023.pdf) |
| ICMS: barcos, com peças e motores de centro | Lei 9.851/2026 (promulgada pela Assembleia) | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2026/3812/promulgacao_lei_no_9.851-2026.pdf) |
| ICMS: arma a 12% para policiais e atiradores | Lei 8.355/2020 (art. 17-A, versão antiga) | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2020/1922/lei_no_8.355_de_2_de_dezembro_de_2020.pdf) |
| ICMS: arma a 12% para qualquer comprador | Lei 9.519/2025 (art. 17-A, promulgada pela Assembleia) | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2025/3338/lei_no_9.519_de_10_de_abril_de_2025.pdf) |
| ICMS: revoga luz acima de 150 kWh (25%), comunicação (28%), gasolina (27%), etanol (23%); ITCD novo | Lei 9.440/2024, arts. 5º, 14 e 15 | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2024/3246/lei_no_9.440_de_27_de_dezembro_de_2024_3_-_ultima_publicacao.pdf) |
| ICMS: gasolina e álcool (redação de 2010) | Lei 7.225/2010 | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2010/286/286_texto_integral.pdf) |
| FECOEP: lista de 2% e adicional de 1% sobre o resto | Lei 7.742/2015, arts. 1º e 2º | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2015/746/746_texto_integral.pdf) |
| FECOEP: comunicação na lista de 2% | Lei 7.767/2015 | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2016/1186/1186_texto_integral.pdf) |
| FECOEP: alimentos prejudiciais à saúde; alimentos in natura fora do 1% | Lei 9.127/2023, art. 3º | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2023/2831/lei_no_9.127_de_22_de_dezembro_de_2023_1.pdf) |
| IPVA: alíquotas (versão de 2015) | Lei 7.745/2015, art. 8º | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2015/749/749_texto_integral.pdf) |
| IPVA: alíquotas de hoje (2,75% a 3,25%) | Lei 7.862/2016, art. 1º | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2016/1269/1269_texto_integral.pdf) |
| IPVA: moto até 175 cc isenta; condição da geral de 19% | Lei 8.785/2022, arts. 1º e 3º | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2022/2425/lei_no_8.785_de_22_de_dezembro_de_2022_1.pdf) |
| IPVA: elétrico e híbrido | Lei 9.093/2023 | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2023/2797/lei_no_9.093_de_11_de_dezembro_de_2023.pdf) |
| IPVA: isento com 15 anos; "Troca Arretada" | Lei 9.780/2025, arts. 1º, 2º e 5º | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2025/3703/lei_no_9.780_de_29_de_dezembro_de_2025_4_corrigida.pdf) |
| ITCD: 4% e 2% (versão de 2017 a 2024) | Lei 7.861/2016, art. 2º | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2016/1268/1268_texto_integral.pdf) |
| Previdência: 14%, 28% e 14% | LC 52/2019, arts. 14 a 16 | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2019/1794/lei_complementar_no_52_al-previdencia_-sancionada_pelo_governadorde_30-12-19__1.pdf) |
| Previdência: Estado paga 15% no fundo novo | LC 65/2024 | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2024/3244/lei_complementar_no_65_de_23_de_dezembro_de_2024_1.pdf) |
| Previdência: contribuição extra para o déficit | LC 71/2025, arts. 1º e 2º | [ALE-AL](https://sapl.al.al.leg.br/media/sapl/public/normajuridica/2025/3671/lei_complementar_no_71_de_22_de_dezembro_de_2025.pdf) |
| Pessoal, dívida, resultado, saúde, educação | RGF 3º quadrimestre 2025 (Anexos 1 e 2) e RREO 6º bimestre 2025 (Anexo 14), ente 27 | [Siconfi](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf?an_exercicio=2025&in_periodicidade=Q&nr_periodo=3&co_tipo_demonstrativo=RGF&no_anexo=RGF-Anexo%2001&co_esfera=E&co_poder=E&id_ente=27) |

Também lidas, sem efeito nas contas: Lei 7.863/2016 (ITCD, parcelamento), Lei 8.710/2022 (IPVA
de empresa de turismo), Lei 9.854/2026 (IPVA em 10 parcelas), LCs 44/2017, 54/2021 e 70/2025
(previdência complementar e segregação de massa).

## O que achamos

1. **Arma, iate e jet ski pagam menos ICMS que a conta de luz.** *A lei diz:* 12% para armas de
   fogo, munição e coletes "para todo e qualquer consumidor" (art. 17-A, Lei 9.519/2025) e para
   "embarcações de esporte e recreio ... iates ... jet ski" (art. 17, I, "c", 3, Leis 8.967/2023 e
   9.851/2026). O FECOEP põe mais 2 pontos nesses itens. *Provado:* arma e iate pagam 14%; luz acima
   de 150 kWh e telefone, 21,5%. Um jet ski de R$ 100 mil paga R$ 14 mil, contra R$ 21,5 mil pela
   alíquota da luz. As três leis que baixaram esses itens foram promulgadas pelo presidente da
   Assembleia, não sancionadas pelo governador. *Nossa leitura:* a alínea "e" (29%, só em cópia de
   terceiros) ainda lista arma; a regra especial e mais nova do art. 17-A prevalece.

2. **O fundo de pobreza cobra 1% de quase tudo.** *A lei diz:* "adicional de 1,0% ... incidente
   sobre as mercadorias e serviços não relacionados no inciso I" (Lei 6.558, art. 2º-A, pela Lei
   7.742/2015), com exceção de cesta básica, remédio, material escolar, refeição, ônibus
   intermunicipal e luz residencial até 150 kWh. *Provado:* uma compra comum paga 21,5%, não 20,5%.
   *Nossa leitura:* o ADCT (art. 82, § 1º) permite o adicional só "sobre os produtos e serviços
   supérfluos"; telefone e luz, que a LC 194 chama de essenciais, pagam o 1%. A Paraíba põe o fundo
   só numa lista.

3. **A geral subiu duas vezes.** *A lei diz:* 19% desde 1º/4/2023 (Lei 8.779/2022) e 20,5% desde
   1º/4/2026 (Lei 9.776/2025). A isenção da moto até 175 cc (Lei 8.785/2022, art. 3º) só passou a
   valer porque a geral subiu a 19%: a lei condiciona a vigência a isso. *Provado:* em R$ 1.000, o
   imposto foi de R$ 190 para R$ 205 (mais R$ 10 do fundo).

4. **ITCD em degrau, contra a LC 227.** *A lei diz:* herança a 4% "caso a parcela da base de
   cálculo (quinhão) seja até R$ 1.000.000,00", 6% até R$ 10 milhões, 8% acima; doação a 1%, 1,5% e
   2% (art. 168, Lei 9.440/2024). *Nossa leitura:* a alíquota vale sobre o quinhão inteiro, como na
   Bahia; a LC 227/2026 (art. 156, § 2º) manda cobrar faixa a faixa. *Provado:* o quinhão de
   R$ 1.000.001 paga R$ 60.000,06, R$ 20 mil a mais que o de R$ 1 milhão; quem herda qualquer valor
   entre R$ 1 milhão e R$ 1,021 milhão fica com menos que quem herda R$ 1 milhão. Por faixas, nunca
   se paga mais que pela letra.

5. **Herança pelo quinhão; doação barata.** *Provado:* R$ 2 milhões entre quatro filhos pagam
   R$ 80 mil (na Paraíba, que soma o monte, R$ 129.500). Doar R$ 1 milhão paga R$ 20 mil, metade da
   herança (Paraíba: R$ 37.500). As doações entre as mesmas pessoas "nos últimos 12 (doze) meses"
   se somam (parágrafo único do art. 168), mas seis doações de R$ 50 mil, uma por ano, pagam
   R$ 3 mil em vez de R$ 6 mil.

6. **IPVA mais alto que o dos vizinhos, e a locadora paga um terço.** *A lei diz:* carro 2,75% até
   80 HP, 3% até 160 HP, 3,25% acima; moto 2% a 3,25%; ônibus e caminhão 1%; locadora 1% (art. 8º).
   *Provado:* carro de R$ 80 mil paga R$ 2.200 ou R$ 2.400 (Paraíba e Bahia R$ 2.000, Pernambuco
   R$ 1.920). Locadora com carro de R$ 100 mil paga R$ 1.000; o dono de um carro igual de 100 HP,
   R$ 3.000. Um HP a mais (81 em vez de 80) num carro de R$ 60 mil custa R$ 150. Lancha, iate,
   jet ski e avião pagam 1% ("aeronave e embarcação", art. 8º, I, Lei 7.745/2015), e a isenção por
   idade é só para veículo terrestre: uma lancha de R$ 300 mil paga R$ 3 mil por ano; um carro do
   mesmo preço com mais de 160 HP, R$ 9.750.

7. **A moto isenta depende do resto da garagem.** *A lei diz:* isenta a moto até 175 cc de pessoa
   natural "desde que o interessado não possua mais de 1 (um) veículo registrado em seu nome" (art.
   6º, XVI, Lei 9.780/2025). *Provado:* a moto de 160 cc e R$ 20 mil não paga se for o único veículo;
   com um carro na garagem, paga R$ 550.

8. **EC 137: cumpre com folga.** *A lei diz:* isento o veículo terrestre "com 15 (quinze) ou mais
   anos de fabricação" (art. 6º, V, Lei 9.780/2025, valendo 90 dias depois de 30/12/2025). *Provado:*
   a lei e a Constituição dão o mesmo IPVA em todo caso.

9. **O aposentado paga a partir do salário mínimo.** *A lei diz:* 14% "sobre a parcela dos proventos
   ou pensão que for superior ao valor do salário mínimo" (LC 52/2019, art. 14, II). É a regra que
   a Constituição (art. 149, § 1º-A) deixa usar quando há déficit. *Provado:* com R$ 5 mil, paga
   R$ 473,06 (Paraíba e União: nada); com R$ 10 mil, R$ 1.173,06, mais de cinco vezes o da Paraíba
   e o da União, e mais que o da Bahia (R$ 719,18).

10. **Até R$ 98 por R$ 100 de salário.** *A lei diz:* Estado paga 28% no fundo antigo (art. 15) e
    15% no novo (LC 65/2024); a LC 71/2025 cria uma contribuição extra do Executivo de "até duas
    vezes" os 28%, por 8 anos. *Provado:* no máximo, entram R$ 98 por R$ 100 de salário no fundo
    antigo (14 + 28 + 56). A alíquota extra sai por decreto, que não lemos.

11. **2025: dívida maior do trio, pessoal folgado, meta batida.** *O órgão diz (Siconfi):* pessoal
    do Executivo 38,77% da receita (alerta 44,1%); dívida líquida R$ 13,55 bilhões, 71,45% da
    receita (limite 200%), R$ 723 milhões a mais que no fim de 2024; resultado primário de
    +R$ 798 milhões contra meta de −R$ 1,926 bilhão; educação 25,16% e saúde 13,38%. *Provado:* tudo
    dentro dos limites; a educação passou do mínimo por uns R$ 28 milhões. O fundo antigo dos
    servidores civis pagou R$ 958 milhões a mais do que recebeu (R$ 1,69 por R$ 1), e o dos
    militares, R$ 899 milhões. *Achado (forma):* o Anexo 14 diz que o resultado foi "41,43%" da meta;
    com a meta negativa e o resultado positivo, a conta dá −41,43%.

## O que cumpre

- LC 194: depois da Lei 9.440/2024, luz e telefone pagam a geral (provado: nenhum essencial passa
  da geral).
- EC 132: herança progressiva e pelo quinhão.
- Resolução do Senado 9/1992: herança no máximo 8% (provado, pela letra).
- EC 137: isenção aos 15 anos, antes dos 20 (provado).
- EC 103: servidor paga 14% com déficit; a parte do Estado fica entre uma e duas vezes a do servidor
  (provado).
- LRF: pessoal abaixo do alerta, dívida abaixo de 200%, mínimos de saúde e educação (com os números
  declarados).

## O que não conferimos

- `sefaz.al.gov.br`: o certificado não pôde ser verificado; não contornamos. Por isso não lemos os
  textos consolidados nem os decretos (percentual do ônibus intermunicipal, alíquota extra da
  LC 71/2025, lista de alimentos prejudiciais do FECOEP).
- Leis 5.077/1989, 5.900/1996, 6.555/2004 e 6.558/2004 (textos originais) e Lei 7.740/2015: sem texto
  no SAPL. Ficaram fora das provas, porque só aparecem em cópia de terceiros: a alínea "a" do art. 17
  (25%: perfume, videogame, peles, antiguidades, sauna, rodas esportivas), a alínea "e" (29%:
  cigarro, joia, avião particular, arma), as alíneas "a" e "b" do FECOEP (bebida e fogos) e o texto
  anterior do art. 6º, V, do IPVA (quantos anos antes de 2026).
- Lei 10.091/2026 (ITCD, 10/11/2026): o SAPL não tem o texto. Pelo que se lê fora de fonte oficial,
  é um desconto temporário para dívidas antigas de ITCD até 30/12/2026; não mexe na tabela, mas não
  conferimos.
- O fundo de 1% na luz acima de 150 kWh: se vale sobre a conta inteira ou só sobre o que passa (a
  lei não diz). Modelamos a conta inteira.
- Propag e renegociação da dívida: não lemos a adesão de Alagoas.
- A data exata em que a isenção dos 15 anos (Lei 9.780/2025) passou a valer: 90 dias depois da
  publicação de 30/12/2025.

As cópias baixadas estão em
`/private/tmp/claude-502/s/376167872083/scratchpad/lote-nordeste2/al/leis/` (PDF e texto) e os
JSON do Siconfi em `/private/tmp/claude-502/s/376167872083/scratchpad/lote-nordeste2/siconfi/`.
