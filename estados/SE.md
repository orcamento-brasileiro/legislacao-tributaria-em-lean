# Sergipe: as regras fiscais em Lean

Módulo: [Legislacao/Estados/SE.lean](../Legislacao/Estados/SE.lean). 38 teoremas, sem `sorry` nem
`axiom`. Conferido com `lake env lean Legislacao/Estados/SE.lean` em 15/12/2026. Um teorema falso
numa cópia (herança de R$ 5 milhões em quotas = R$ 90 mil em vez de R$ 100 mil) foi recusado.

Os textos foram lidos em 15/12/2026 na versão compilada da Assembleia Legislativa (ALESE Legis),
que traz o texto em vigor com a nota de cada lei que mudou cada inciso e, nas alíquotas, os
valores antigos riscados ("18% / 22% / 19%": vale o último). O portal de legislação da Secretaria
da Fazenda (`legislacao.sefaz.se.gov.br`) respondeu 403 (proibido). A página inicial da Fazenda
abriu e mostra a UFP/SE de dezembro de 2026 (R$ 89,07). As leis que mudaram o texto não foram
abertas uma a uma: a ALESE não publica o PDF das mais novas, só o compilado.

## Leis lidas

| Assunto | Texto | Onde |
|---|---|---|
| ICMS: alíquotas | Lei 3.796/1996, art. 18 (compilada; última nota: Lei 9.577/2024) | [ALESE](https://aleselegis.al.se.leg.br/Arquivo/Documents/legislacao/html_impressao/L37961996.html) ([ficha](https://aleselegis.al.se.leg.br/legislacao/norma.aspx?id=2300)) |
| Fundo de pobreza (FECOEP) | Lei 4.731/2002, arts. 2º a 2º-C (compilada; última nota: Lei 9.348/2023) | [ALESE](https://aleselegis.al.se.leg.br/Arquivo/Documents/legislacao/html_impressao/L47312002.html) ([ficha](https://aleselegis.al.se.leg.br/legislacao/norma.aspx?id=808)) |
| IPVA | Lei 7.655/2013, arts. 6º e 9º (compilada; última nota: Lei 9.578/2024) | [ALESE](https://aleselegis.al.se.leg.br/Arquivo/Documents/legislacao/html_impressao/L76552013.html) ([ficha](https://aleselegis.al.se.leg.br/legislacao/norma.aspx?id=3209)) |
| IPVA antigo (revogado pela Lei 7.655/2013; só para comparar) | Lei 3.287/1992 | [ALESE](https://aleselegis.al.se.leg.br/Arquivo/Documents/legislacao/html_impressao/L32871992.html) |
| ITCMD | Lei 7.724/2013, arts. 13 e 14 (compilada; última nota: Lei 9.774/2025) | [ALESE](https://aleselegis.al.se.leg.br/Arquivo/Documents/legislacao/html_impressao/L77242013.html) ([ficha](https://aleselegis.al.se.leg.br/legislacao/norma.aspx?id=3275)) |
| Previdência | LC 113/2005, arts. 94 e 95 (compilada; última nota: LC 449/2026) | [ALESE](https://aleselegis.al.se.leg.br/Arquivo/Documents/legislacao/html_impressao/C1132005.html) ([ficha](https://aleselegis.al.se.leg.br/legislacao/norma.aspx?id=9435)) |
| UFP/SE de dezembro de 2026 | Página inicial da Secretaria da Fazenda ("UFP - DEZEMBRO - 2026: R$ 89,07") | [Sefaz-SE](https://www.sefaz.se.gov.br/) |
| Pessoal, dívida, resultado, saúde, educação | RGF 2º e 3º quadrimestres 2025 (Anexos 1 e 2) e RREO 6º bimestre 2025 (Anexo 14), ente 28 | [Siconfi](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf?an_exercicio=2025&in_periodicidade=Q&nr_periodo=3&co_tipo_demonstrativo=RGF&no_anexo=RGF-Anexo%2001&co_esfera=E&co_poder=E&id_ente=28) |

## O que achamos

1. **A geral mais baixa da vizinhança.** *A lei diz:* 19% "com as demais operações e prestações
   não especificadas" (art. 18, I, "j"). O compilado mostra 18% (Lei 8.039/2015), 22% (Lei
   9.120/2022) e 19% (Lei 9.176/2023). *Provado:* menor que Paraíba (20%), Alagoas, Pernambuco e
   Bahia (20,5%); numa compra comum de R$ 1.000, R$ 190 em Sergipe e R$ 215 em Alagoas (com o 1% do
   fundo alagoano).

2. **O mesmo jet ski, dos dois lados do São Francisco.** *A lei diz:* 28% para barco, iate, jet ski,
   arma, joia, avião particular, sauna, cigarro, produtos eróticos (art. 18, I, "d", Lei 9.176/2023,
   desde 1º/1/2024), mais 2 pontos do fundo (Lei 4.731, art. 2º, § 2º). *Provado:* 30% em Sergipe,
   14% em Alagoas. Um jet ski de R$ 100 mil paga R$ 30 mil de ICMS em Sergipe e R$ 14 mil em Alagoas;
   uma lancha de R$ 300 mil paga R$ 10.500 de IPVA por ano em Sergipe (3,5%) e R$ 3 mil em Alagoas
   (1%).

3. **A cerveja com suco de laranja.** *A lei diz:* 13% para "cervejas que contenham, no mínimo,
   0,35% ... de suco de laranja", em vidro ou lata (art. 18, I, "m", Lei 8.895/2021); as outras
   cervejas pagam 25%. *Provado:* com o fundo, 15% contra 27%; em R$ 1.000 de cerveja, R$ 120 a menos.
   *Nossa leitura:* um benefício desenhado para um tipo de produto; não verificamos quem fabrica.

4. **O fundo de pobreza saiu de luz, telefone e gasolina.** *A lei diz:* as Leis 9.177/2023 e
   9.348/2023 tiraram energia (XII), comunicação (XI) e combustível (V) da lista de 2 pontos. Ficou o
   1% "sobre as mercadorias e serviços supérfluos" do art. 2º-A, "nos termos do Decreto". *Provado:*
   nenhum essencial paga o fundo de 2 pontos nem passa da geral. *Nossa leitura:* refrigerante e
   ração de bicho (21%) pagam mais que a luz (19%). O 1% do art. 2º-A depende do decreto, que não
   lemos; a lista de exceções (luz residencial até 150 kWh, cesta, remédio) sugere que luz acima de
   150 kWh entra.

5. **IPVA: degrau dos R$ 120 mil e elétrico sem isenção.** *A lei diz:* 2,5% para automóvel e 3%
   "com valor venal a partir de R$ 120.000,00" (art. 9º, IV e VI); não há isenção para elétrico na
   Lei 7.655/2013 (a lei antiga, de 1992, isentava). *Provado:* o carro de R$ 119.999 paga R$ 3 mil;
   o de R$ 120 mil, R$ 3.600; de R$ 120 mil para cima, ninguém paga menos de R$ 3.600. Um elétrico de
   R$ 500 mil paga R$ 15 mil, o mais caro do grupo (Pernambuco R$ 12 mil, Bahia R$ 12,5 mil, Alagoas
   R$ 5 mil, Paraíba nada).

6. **EC 137: cumpre.** *A lei diz:* isento "o veículo de uso terrestre com mais de 15 (quinze) anos
   de fabricação" (art. 6º, X). *Provado:* lei e Constituição dão o mesmo valor em todo caso. Barco e
   avião não ficam isentos com a idade.

7. **ITCMD em degrau, com isenção que muda todo mês.** *A lei diz:* isento o quinhão de até 500
   UFP/SE (art. 13, IV); herança a 3% até 2.417 UFP/SE, 6% até 12.086, 8% acima, sobre "o valor do
   quinhão" (art. 14, I e § 1º). A UFP/SE muda todo mês. *Provado* (UFP de dezembro de 2026, R$ 89,07):
   R$ 44.535 não pagam; R$ 44.536 pagam R$ 1.336,08; quem herda entre R$ 44.535 e R$ 45.912 fica com
   menos que quem herda R$ 44.535. R$ 1.076.501 pagam R$ 21,5 mil a mais que R$ 1.076.500. Por
   faixas (LC 227, art. 156, § 2º), nunca se pagaria mais. *Nossa leitura:* o degrau não segue a
   LC 227.

8. **Herança em empresa paga um quarto.** *A lei diz:* quotas de sociedade herdadas pagam 2% (art.
   14, I-A, Lei 9.297/2023). *Provado:* R$ 5 milhões pagam R$ 400 mil em bens e R$ 100 mil em quotas.
   *Nossa leitura:* incentiva pôr o patrimônio numa empresa (holding) antes da morte.

9. **Doar dinheiro paga 2%; doar imóvel, até 8%.** *A lei diz:* bem móvel doado paga 2% (art. 14,
   III-A); imóvel, de 2% a 8% (II). A isenção de 500 UFP/SE só soma as doações "no exercício
   financeiro" (art. 13, § 1º). *Provado:* R$ 1 milhão doado paga R$ 20 mil em dinheiro e R$ 40 mil em
   imóvel; herdado, R$ 60 mil. Dez doações de R$ 44.535, uma por ano, não pagam nada.

10. **Aposentado: Sergipe largou a regra do déficit.** *A lei diz:* 14% acima do teto do INSS (art.
    94, § 1º, LC 338/2019). De 2020 a 2022 cobrava acima de dois salários mínimos (§ 2º, revogado pela
    LC 372/2022). Estado paga 28% (art. 95, LC 449/2026) e cobre a falta com aporte mensal (§ 2º).
    *Provado:* o aposentado de R$ 5 mil não paga nada (pela regra antiga, R$ 246,12; em Alagoas,
    R$ 473,06).

11. **2025: meta perdida e receita em queda.** *O órgão diz (Siconfi):* pessoal do Executivo 41,23%
    da receita (alerta 44,1%); dívida líquida R$ 1,16 bilhão, 7,04%; superávit primário de
    R$ 278,9 milhões contra meta de R$ 333,9 milhões; educação 25,12%, saúde 16,75%; fundo dos
    servidores civis com falta de R$ 1,51 bilhão (R$ 2,36 pagos por R$ 1 recebido) e dos militares,
    R$ 499 milhões. *Provado:* a meta ficou R$ 55 milhões abaixo; a educação passou do mínimo por uns
    R$ 17 milhões. *Achado (forma):* a receita corrente líquida de 12 meses caiu R$ 423 milhões do
    2º para o 3º quadrimestre (R$ 16,91 bi para R$ 16,49 bi); não conferimos o motivo.

## O que cumpre

- LC 194: luz e telefone na geral (19%) e fora do fundo de 2 pontos (provado).
- ADCT, art. 82: o fundo de 2 pontos só em lista de supérfluos, que não tem mais essenciais.
- EC 132: herança pelo quinhão. Resolução do Senado 9/1992: no máximo 8% (provado).
- EC 137: isenção aos 16 anos para todo veículo terrestre (provado).
- EC 103: servidor 14%, Estado 28% (entre uma e duas vezes, provado).
- LRF: pessoal abaixo do alerta, dívida baixa, mínimos de saúde e educação (números declarados).

## O que não conferimos

- `legislacao.sefaz.se.gov.br` respondeu 403; não lemos os decretos (lista do 1% "supérfluo" do
  FECOEP, cesta básica, programa Rode Bem das motos).
- Os textos das leis que mudaram as alíquotas (9.120/2022, 9.176/2023, 9.177/2023, 9.348/2023,
  8.895/2021, 9.297/2023): a ficha da ALESE não traz o PDF; usamos o compilado da própria ALESE.
  As datas em que os 22% da Lei 9.120/2022 valeriam e foram trocados por 19% só aparecem em fonte de
  terceiros.
- Se o 0% da luz "até 50 kW" vale para a conta inteira ou só para os primeiros 50 kWh. Modelamos a
  conta inteira.
- A UFP/SE de cada mês (só a de dezembro de 2026, na página da Fazenda).
- O motivo da queda da receita corrente líquida entre o 2º e o 3º quadrimestre.
- Propag e renegociação da dívida.

As cópias baixadas estão em
`/private/tmp/claude-502/s/376167872083/scratchpad/lote-nordeste2/se/leis/` (HTML e texto) e os
JSON do Siconfi em `/private/tmp/claude-502/s/376167872083/scratchpad/lote-nordeste2/siconfi/`.
