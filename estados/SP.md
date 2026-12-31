# São Paulo: regras fiscais em Lean

Módulo: [Legislacao/Estados/SP.lean](../Legislacao/Estados/SP.lean). 25 teoremas, sem `sorry` nem
`axiom`. Confere com `lake env lean Legislacao/Estados/SP.lean`. Estende
[Patrimonio.lean](../Legislacao/Patrimonio.lean) (IPVA e ITCMD de SP já estavam lá) e usa
[Rpps.lean](../Legislacao/Rpps.lean) para comparar com a União. Feito em 15/12/2026.

## Leis lidas (texto oficial)

Textos consolidados da Alesp, com o riscado (`<s>`) descartado e conferido à mão onde importava:

| Assunto | Lei | Link |
|---|---|---|
| ICMS, alíquotas | Lei 6.374/1989, art. 34 | [Alesp](https://www.al.sp.gov.br/repositorio/legislacao/lei/1989/compilacao-lei-6374-01.03.1989.html) |
| Fundo de pobreza (FECOEP) | Lei 16.006/2015 | [Alesp](https://www.al.sp.gov.br/repositorio/legislacao/lei/2015/lei-16006-24.11.2015.html) |
| IPVA | Lei 13.296/2008, arts. 7º, 9º, 13, 13-A e Disp. Transitórias (Leis 18.065/2024 e 18.386/2025) | [Alesp](https://www.al.sp.gov.br/repositorio/legislacao/lei/2008/compilacao-lei-13296-23.12.2008.html) |
| ITCMD | Lei 10.705/2000, arts. 6º e 16 | [Alesp](https://www.al.sp.gov.br/repositorio/legislacao/lei/2000/compilacao-lei-10705-28.12.2000.html) |
| Ajuste fiscal de 2020 | Lei 17.293/2020 (art. 22 revogado pela Lei 17.627/2023; art. 23) | [Alesp](https://www.al.sp.gov.br/repositorio/legislacao/lei/2020/compilacao-lei-17293-15.10.2020.html) |
| Previdência (SPPREV) | LC 1.012/2007, arts. 8º e 9º (LC 1.354/2020 e LC 1.380/2022) | [Alesp](https://www.al.sp.gov.br/repositorio/legislacao/lei.complementar/2007/compilacao-lei.complementar-1012-05.07.2007.html) |
| Mínimos de gasto | Constituição do Estado, arts. 217-A, 222 e 255 | [Alesp](https://www.al.sp.gov.br/repositorio/legislacao/constituicao/1989/compilacao-constituicao-0-05.10.1989.html) |
| Educação 30% → 25% | Emenda Constitucional 55/2024 | [Alesp](https://www.al.sp.gov.br/repositorio/legislacao/emenda.constitucional/2024/emenda.constitucional-55-27.11.2024.html) |
| UFESP 2026 (R$ 38,42) | Comunicado DICAR 88/2025 | [Sefaz-SP](https://legislacao.fazenda.sp.gov.br/Paginas/Comunicado-DICAR-88-de-2025.aspx) |
| Dados de 2025 | RGF 3º quadrimestre (Anexos 1 e 2, Executivo); RREO 6º bimestre (Anexo 14) | [API do Siconfi](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf) |

Federais usadas: CTN art. 18-A (LC 194/2022, lido no Planalto); CF art. 155, § 6º (EC 132 e
EC 137); ADCT art. 82, § 1º (cópia do Planalto em ctresb/leis); LRF arts. 20, 22 e 59;
Resolução do Senado 40/2001, art. 3º.

## A lei diz

- **ICMS:** 18% geral; 12% para diesel, etanol hidratado, energia residencial até 200 kWh,
  carne, farinha de trigo, materiais de construção, remédio genérico; 20% cerveja;
  25% vinho, destilados, perfume, armas, gasolina e etanol anidro; 30% fumo. O FECOEP soma 2
  pontos em cerveja (22%) e fumo (32%) e não é dividido com as cidades.
- **ADI 7112 (STF):** caíram, desde 2024, os 25% de energia acima de 200 kWh e de comunicação. A
  Alesp marca os dois como "declarado inconstitucional"; a conta vai para os 18%.
- **IPVA:** 4% carro, 2% moto, ônibus e caminhonete cabine simples, 1,5% caminhão, 1% locadora;
  isento com mais de 20 anos (qualquer tipo), táxi, ônibus urbano, transporte escolar e, desde
  2026, moto de pessoa física até 180 cc; híbrido a etanol até R$ 250 mil isento em 2025–2026,
  depois 1%, 2%, 3% e 4% (2030).
- **ITCMD:** 4% sobre tudo. Isentos: doação até 2.500 UFESPs (R$ 96.050 em 2026); herança de
  imóvel único até 2.500 UFESPs; casa da família até 5.000 UFESPs (R$ 192.100); depósitos até
  1.000 UFESPs.
- **Previdência:** 11% até o salário mínimo, 12% até R$ 3.000 (corrigido pela UFESP: R$ 4.174,58
  em 2026), 14% até o teto do INSS, 16% acima. O § 7º manda aplicar por faixas; os incisos dizem
  "incidindo sobre a totalidade". O Estado paga o dobro. Aposentados pagam só sobre o que passa
  do teto do INSS (desde 2023; de 2020 a 2022 era a partir do salário mínimo).
- **Gasto:** educação 25% (era 30% até a EC 55/2024), saúde 12%, e o novo art. 217-A: mais 5% da
  receita de impostos, além dos dois mínimos, em educação ou saúde.

## Provado

- A gasolina está, no texto da lei, a 25%, acima dos 18% gerais, o que o CTN proíbe.
- Cerveja 22%, vinho 25%, fumo 32%. De R$ 100 de cerveja, R$ 22 de ICMS e R$ 5 para as cidades.
- **Degrau da energia:** com tarifa de R$ 0,80/kWh (exemplo), 200 kWh pagam R$ 21,82 de ICMS e
  201 kWh pagam R$ 35,30. Um kWh a mais custa R$ 13,48.
- **Degraus do IPVA:** moto de R$ 20 mil com 180 cc não paga, com 181 cc paga R$ 400; híbrido de
  R$ 250.000 não paga em 2026, o de R$ 250.001 paga R$ 10.000,04; caminhão de 21 anos não paga.
- **Degraus do ITCMD:** doação de R$ 96.050 não paga, de R$ 96.051 paga R$ 3.842,04; casa de
  família de R$ 192.100 não paga, de R$ 192.101 paga R$ 7.684,04. Com faixas "naquilo que
  exceder" (como a LC 227 pede), o real a mais custaria 4 centavos.
- **Previdência:** pela leitura por faixas não há degrau (R$ 100 a mais custam no máximo R$ 16).
  Pela leitura "totalidade", um centavo a mais em R$ 4.174,58 custa R$ 83,49.
- **SP cobra menos que a União de quem ganha a partir de R$ 33 mil** (para todo salário, não só
  exemplos). No teto, R$ 7.149,38 contra R$ 7.552,71. De quem ganha pouco cobra mais: R$ 343,79
  contra R$ 248,60 em R$ 3 mil.
- Aposentado com R$ 10 mil: R$ 167,69 numa leitura do art. 9º e R$ 243,91 na outra.
- Se o Estado paga a alíquota cheia "sobre a totalidade" e o servidor por faixas, o Estado põe
  2,18 vezes o servidor em R$ 20 mil. O máximo de 2 vezes da Lei 9.717 é da soma de todos.
- **2025:** pessoal do Executivo 41,3% da receita (limite 49%, alerta 44,1%); dívida 1,24 vez a
  receita (limite 2); saúde 14,16% (mínimo 12%); educação 26,34% (mínimo 25%).
- **Art. 217-A:** saúde mais educação deram 40,50% em 2025; o piso somado é 42%. Faltaram 1,5
  ponto, uns R$ 3,3 bi.

## Nossa leitura

- O texto da Alesp tem um erro: art. 34, § 1º, item 15 diz "2% (doze por cento)". Por extenso
  vale 12%; ficou registrado no Lean como ambiguidade.
- A gasolina a 25% no art. 34 não vale desde 2022 (CTN art. 18-A) e hoje a gasolina paga valor
  fixo por litro (LC 192/2022, convênios do Confaz). A lei estadual não foi atualizada.
- O art. 8º da LC 1.012 diz duas coisas (faixas e totalidade). A Sefaz publica a tabela com
  faixas; supomos que a folha usa faixas, mas não vimos um contracheque.
- A EC 103 manda o estado com déficit não cobrar "menos que a União". **O órgão diz**
  ([Portaria MTP 1.467/2022](https://www.gov.br/previdencia/pt-br/assuntos/rpps/legislacao-dos-rpps/portarias), art. 11):
  a tabela tem de arrecadar, de todos juntos, pelo menos o que 14% arrecadariam. Em SP, quem ganha até
  R$ 13.460 paga menos de 14%, e quem ganha mais paga mais (provado). O resultado depende da folha, que
  não temos.
- O art. 217-A: lemos os 5% como adicionais aos dois mínimos, na mesma base. As bases de saúde e
  educação do Anexo 14 de 2025 coincidem (R$ 222,8 bi pelas contas do próprio anexo), por isso
  somamos os percentuais. O TCE-SP pode contar diferente (por exemplo, outras despesas).
- O ITCMD de 4% reto continua sem progressividade (seção 16 do README), e as isenções "até X"
  fazem degraus que uma tabela por faixas não teria.

## Falta (não conferido)

- A página da Sefaz-SP com a tabela de contribuição de 2026 recusou acesso automático
  (redireciona para outro site). Os R$ 4.174,58 vieram do resumo da busca, e batem com a conta da
  lei (R$ 4.174,57).
- O RICMS (decreto): isenção de energia de baixa renda, reduções de base de cálculo, o corte de
  benefícios feito por decreto em 2020/2021 com base no art. 22 da Lei 17.293 (revogado em 2023).
  Também não lemos os convênios do Confaz da gasolina e do diesel (valor por litro).
- Desconto do IPVA à vista (é de decreto, não da lei).
- O parecer do TCE-SP sobre as contas de 2025 (art. 217-A, 30% → 25%).
- Teto de gastos estadual: não procuramos.
- Pessoal dos outros Poderes (Legislativo, Judiciário, MP) e o limite global de 60%.

---

## Para colar no README

### 30. São Paulo: ICMS, IPVA, ITCMD, previdência, gasto e dívida ([Legislacao/Estados/SP.lean](Legislacao/Estados/SP.lean); detalhes em [estados/SP.md](estados/SP.md))

Lidos em 15/12/2026 na Alesp: Lei 6.374/1989 (ICMS), Lei 16.006/2015 (FECOEP), Lei 13.296/2008
(IPVA), Lei 10.705/2000 (ITCMD), LC 1.012/2007 (previdência), Constituição do Estado (EC 55/2024).
Dados de 2025 do Siconfi. 25 teoremas, sem `sorry`.

**A lei diz:**
- ICMS de 18%; cerveja 22% e fumo 32% (com 2 pontos do fundo de pobreza, que não vai para as
  cidades); vinho e destilados 25%; energia residencial até 200 kWh 12%, acima 18%.
- IPVA de 4% no carro, 1% na locadora; isento com mais de 20 anos e, desde 2026, moto de até
  180 cc. ITCMD de 4% sobre tudo, com isenções "até" certo valor.
- Servidor paga 11% a 16% por faixa; o Estado, o dobro. Aposentado, só acima do teto do INSS.
- Educação 25% (era 30% até 2024), saúde 12%, mais 5% em uma das duas.

**Provado:**
- Degraus: 1 kWh a mais (200 → 201) custa R$ 13,48 de ICMS; 1 cc a mais (180 → 181) custa
  R$ 400 de IPVA numa moto de R$ 20 mil; R$ 1 a mais numa doação de R$ 96.050 custa R$ 3.842;
  R$ 1 a mais num híbrido de R$ 250 mil custa R$ 10 mil.
- O texto da lei ainda tem gasolina a 25%, acima dos 18% que o CTN permite desde 2022.
- O servidor de SP paga menos que o da União a partir de R$ 33 mil de salário (R$ 403 a menos no
  teto) e mais que ele embaixo (R$ 344 contra R$ 249 em R$ 3 mil).
- Em 2025: pessoal 41,3% (limite 49%), dívida 1,24 vez a receita (limite 2), saúde 14,2%,
  educação 26,3%. Mas saúde mais educação deram 40,5%, abaixo dos 42% somados da Constituição
  paulista: faltou cerca de R$ 3,3 bi.

**Nossa leitura:** o art. 8º da lei da previdência diz duas coisas (faixas e "totalidade"); pela
segunda haveria degrau de R$ 83 por um centavo e o Estado pagaria mais que o dobro do servidor.
O texto da Alesp tem "2% (doze por cento)" no item dos materiais de construção.

**Falta:** o regulamento do ICMS (decretos), os convênios da gasolina e do diesel, o parecer do
TCE-SP de 2025, o teto de gastos e os outros Poderes.
