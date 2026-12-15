# Distrito Federal: as regras fiscais em Lean

Módulo: [Legislacao/Estados/DF.lean](../Legislacao/Estados/DF.lean). 34 teoremas, sem `sorry` nem
`axiom`. Conferido com `lake env lean Legislacao/Estados/DF.lean` em 15/12/2026. Um teorema falso
numa cópia (herança de R$ 121.404,40 paga R$ 1) foi recusado.

O DF é estado e município ao mesmo tempo: cobra ICMS, IPVA e ITCD, e também IPTU, ISS e ITBI.
Aqui ficam só os impostos de estado, a previdência e as regras de gasto e dívida. **IPTU e ISS
ficam de fora.**

Os textos foram lidos em 15/12/2026 no SINJ-DF, o sistema oficial de leis do DF, no "texto
compilado". O SINJ marca o texto revogado com `<s>` (riscado), e esse texto saiu. Mesmo assim,
alguns trechos velhos ficaram sem risco (achados 2 e 4).

## Leis lidas

| Assunto | Texto | Onde |
|---|---|---|
| ICMS | Lei 1.254/1996 (arts. 18 e 18-A) | [SINJ](https://www.sinj.df.gov.br/sinj/Norma/49208/Lei_1254.html) |
| Geral de 20% | Lei 7.326/2023 | [SINJ](https://www.sinj.df.gov.br/sinj/Norma/f308fe684e544a29af7a1570ee07ce3f/Lei_7326_2023.html) |
| Etanol a 13% | Lei 7.830/2025 | [SINJ](https://www.sinj.df.gov.br/sinj/Norma/0b354e64e11643a89c3a4e7f1330f1f9/Lei_7830_2025.html) |
| Fundo de pobreza | Lei 4.220/2008, art. 2º, I | [SINJ](https://www.sinj.df.gov.br/sinj/Norma/58833/Lei_4220_2008.html) |
| IPVA | Lei federal 7.431/1985 (arts. 1º a 3º), com a Lei 6.445/2019 | [SINJ](https://www.sinj.df.gov.br/sinj/Norma/a915cb5059cf4561a3bbbbe4285317ed/Lei_federal_7431.html), [Lei 6.445](https://www.sinj.df.gov.br/sinj/Norma/a797f1b9fe984552902fde78c5abddfe/Lei_6445_2019.html) |
| Isenções de IPVA e ITCD | Lei 6.466/2019 (arts. 2º, 6º e 16) | [SINJ](https://www.sinj.df.gov.br/sinj/Norma/fa7ffe3f361e4953913e363ffb7a8a53/Lei_6466_2019.html) |
| ITCD | Lei 3.804/2006 (art. 9º) | [SINJ](https://www.sinj.df.gov.br/sinj/Norma/51724/Lei_3804_2006.html) |
| Previdência | LC 769/2008 (arts. 59 a 61) | [SINJ](https://www.sinj.df.gov.br/sinj/Norma/58020/LC_769.html) |
| Pessoal pago pela União | LRF, arts. 2º, § 2º, e 19, § 1º, V | [Planalto](https://www.planalto.gov.br/ccivil_03/leis/lcp/lcp101.htm) |
| Mínimo da saúde no DF | LC 141/2012, art. 8º | [Planalto](https://www.planalto.gov.br/ccivil_03/leis/lcp/lcp141.htm) |
| Pessoal, dívida, saúde, educação | RGF (Anexos 1 e 2) do 3º quadrimestre e RREO Anexo 14 de 2025 | [Siconfi, API do Tesouro](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf?an_exercicio=2025&in_periodicidade=Q&nr_periodo=3&co_tipo_demonstrativo=RGF&no_anexo=RGF-Anexo%2001&co_esfera=E&co_poder=E&id_ente=53) |

A lei do IPVA do DF é uma lei federal de 1985 (Lei 7.431), feita pelo Congresso quando o DF ainda
não tinha Câmara Legislativa. Ela foi mudada depois por leis do DF.

## O que achamos

**1. Produto essencial acima da geral.**
- **A lei diz:** a geral é 20% desde 2024. Mas o texto do art. 18 ainda põe comunicação e gás em
  28%, combustível líquido em 25% e a conta de luz média em 21%.
- **A lei federal diz:** a LC 194/2022 proíbe cobrar de combustível, energia e comunicação mais que
  a geral.
- **O órgão diz:** o SINJ só marca como inconstitucional (ADI 7123) a luz acima de 500 kWh. Os
  outros números estão no texto sem aviso.
- **Nossa leitura:** esses números não podem ser cobrados. Numa conta de celular de R$ 100, o texto
  dá R$ 28 de ICMS, e a LC 194 deixa R$ 20. Não conferimos o que a Secretaria cobra de fato.

**2. A conta de luz em degraus, e gastar mais paga menos.**
- **A lei diz:** até 200 kWh por mês, 12%. A casa com 301 a 500 kWh paga 21%. O resto, a geral.
  A faixa acima de 500 kWh (25%) caiu no STF.
- **Em dinheiro** (tarifa de exemplo de R$ 1 por kWh): com 200 kWh, R$ 24 de ICMS; com 201 kWh,
  R$ 40,20. **Um kWh a mais custa R$ 16,20.**
- **Nossa leitura:** a alíquota vale para a conta toda, pela faixa do mês. Com 400 kWh a casa paga
  21%; com 600 kWh, 20%. Quem gasta mais paga alíquota menor, porque só a faixa de cima caiu.

**3. O fundo de pobreza só em supérfluo.** O DF cobra 2 pontos a mais para o fundo de pobreza em
bebida, fumo, arma, barco, joia, isotônico e energético. Combustível não está na lista, ao contrário
de Pernambuco. Cerveja e cigarro pagam 31% (29% mais 2), a maior alíquota do DF.

**4. Três alíquotas de IPVA para o mesmo carro.**
- **O órgão diz:** o texto compilado do SINJ mostra, sem risco, três números para carro: o
  "2% para os demais veículos" de 1985, os 3% de 2019 e os "4% para automóveis de fabricação
  estrangeira" de 1993.
- **Nossa leitura:** vale 3%. A Lei 6.445/2019 só reescreveu os incisos II e III e não revogou o IV
  de forma expressa. Os 4% para carro importado iriam contra a Constituição (art. 152), que proíbe
  tratar um bem diferente pela origem.
- **Em dinheiro:** num carro de R$ 100 mil, o texto dá R$ 2.000, R$ 3.000 ou R$ 4.000.

**5. As isenções do IPVA e do ITCD acabam em 2028.**
- **A lei diz:** a Lei 6.466/2019, que reúne as isenções, "produz efeitos até 31 de dezembro de
  2027" (art. 16).
- **Hoje:** carro e moto com mais de 15 anos, carro novo no ano da compra, elétrico e híbrido,
  taxista e pessoa com deficiência não pagam IPVA.
- **Em 2028, se a lei não for renovada:** o carro de 17 anos e R$ 15 mil passa de zero para R$ 450.
  O elétrico de R$ 300 mil passa de zero para R$ 9 mil. A herança de R$ 100 mil passa de zero para
  R$ 4.000.
- **A Constituição:** o carro de 20 anos fica protegido pela EC 137 de qualquer jeito.

**6. Carro novo comprado fora do DF paga.**
- **A lei diz:** o carro novo e o elétrico só ficam isentos se comprados em loja do DF (Lei 6.466,
  art. 2º, § 6º, I).
- **Em dinheiro:** o carro novo de R$ 100 mil comprado em Brasília não paga no primeiro ano. Comprado
  em Goiânia, paga R$ 3.000.
- **Nossa leitura:** a Constituição (art. 152) proíbe tratar diferente um bem pela procedência.
  Goiás tem a mesma regra, ao contrário.
- **A isenção volta em parte:** quem ganhou a isenção paga 3,5% em vez de 3% nos três anos
  seguintes. Num carro de R$ 100 mil, são R$ 1.200 a mais, e o ganho líquido fica em R$ 1.800.

**7. ITCD: a isenção é tudo ou nada.**
- **A lei diz:** a herança fica isenta se tudo o que o falecido deixou não passa de
  R$ 121.404,40.
- **Em dinheiro:** com um centavo a mais, paga R$ 4.856,18. A isenção não desconta os primeiros
  R$ 121 mil de quem passa do limite.

**8. Aposentado paga a partir do salário mínimo.**
- **A lei diz:** o aposentado não paga até 1 salário mínimo, paga 11% do mínimo até o teto do INSS e
  14% acima do teto.
- **Em dinheiro:** com R$ 6 mil, paga R$ 481,69. Em Goiás seriam R$ 427,50; na União, nada. Com
  R$ 3 mil, paga R$ 151,69.
- **A Constituição** (art. 149, § 1º-A) deixa cobrar a partir do mínimo quando há déficit, e o DF
  tem: o fundo antigo ficou R$ 947 milhões no vermelho em 2025. Provamos que a regra do DF nunca
  passa de 14% do que excede o mínimo.

## O que cumpre

- ITCD progressivo por herdeiro (EC 132): 4% até R$ 1 milhão, 5% até R$ 2 milhões, 6% acima, faixa
  por faixa. Uma herança de R$ 4 milhões paga R$ 210 mil com um herdeiro e R$ 160 mil com quatro.
- ITCD nunca passa de 8% (teto do Senado). No DF, nem de 6%.
- Doações: o DF soma as do mesmo doador ao mesmo donatário em 12 meses, como pede a LC 227/2026.
  Duas doações de R$ 1 milhão no mesmo ano pagam R$ 90 mil; com mais de um ano entre elas,
  R$ 80 mil.
- Até 2027 o DF vai além da EC 137: carro e moto com mais de 15 anos já não pagam IPVA.
- Previdência: servidor 14% (o piso da EC 103 para quem tem déficit) e o DF paga o dobro (28%),
  dentro da regra de 1 a 2 vezes.
- Contas de 2025 (Siconfi):
  - Pessoal do Executivo: 41,46% da receita (limite 49%, alerta 44,1%). A folha paga pela União
    pelo Fundo Constitucional do DF (polícias, bombeiros, parte da saúde e da educação) fica fora
    da conta, como manda a LRF.
  - Dívida líquida: 15,91% da receita (limite 200%).
  - Saúde: 14,58%. O mínimo do DF é misto (12% dos impostos de estado e 15% dos de município); o
    relatório declara 13,09%. Folga de mais de R$ 400 milhões.
  - Educação: 25,29% (mínimo 25%). Folga de R$ 80 a 84 milhões num gasto de R$ 7,14 bilhões.
  - Resultado primário: −R$ 821 milhões, melhor que a meta de −R$ 2,05 bilhões.

## Comparação com os vizinhos

| | DF | Goiás | Minas | São Paulo |
|---|---|---|---|---|
| ICMS geral | 20% | 19% | 18% | 18% |
| Cerveja | 31% | 27% | | |
| IPVA, carro de R$ 100 mil | R$ 3.000 | R$ 3.750 (mais de 100 cv) | R$ 4.000 | R$ 4.000 |
| ITCD, herança de R$ 1 milhão | R$ 40.000 | R$ 63.500 | R$ 50.000 | R$ 40.000 |
| Aposentado com R$ 6 mil | R$ 481,69 | R$ 427,50 | | |

## O que não conferimos

- O que a Secretaria de Economia cobra de fato de comunicação, gás, combustível e luz média, e se
  há decisão do STF sobre os 28% de comunicação do DF além da ADI 7123.
- O regulamento do ICMS (Decreto 18.955/1997), que pode dizer como a faixa de consumo da luz se
  aplica. A leitura "a conta inteira pela faixa" é nossa.
- Se o DF aderiu ao Propag. O DF não está no Regime de Recuperação Fiscal.
- IPTU, ISS e ITBI do DF (impostos de município), a cota das cidades (o DF não tem municípios) e
  os benefícios por decreto e convênio do Confaz.
- O ICMS da gasolina e do diesel, que desde 2023 é um valor fixo por litro, igual no país (LC 192).
- Os aposentados com doença incapacitante (pagam só acima do dobro do teto) não foram modelados.
