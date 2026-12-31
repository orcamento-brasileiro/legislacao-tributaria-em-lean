# Minas Gerais: notas da formalização

Módulo: [`Legislacao/Estados/MG.lean`](../Legislacao/Estados/MG.lean) (33 teoremas, sem `sorry` nem
`axiom`). Conferido com `lake env lean Legislacao/Estados/MG.lean` em 31/12/2026. Teste de sanidade:
uma cópia com dois teoremas falsos (o servidor mineiro paga menos que o da União já a partir de
R$ 35 mil; o Executivo está "dentro" do limite de pessoal) foi recusada.

Para juntar ao protótipo: `import Legislacao.Estados.MG` no `Legislacao.lean` e a seção do fim
deste arquivo no README.

## Textos lidos (15/12/2026)

Todos no site oficial. Na ALMG o texto revogado vem riscado (`<strike>`) e foi descartado; a
redação em vigor foi conferida pela anotação "(... com redação dada pelo art. X da Lei Y)".

| Texto | Onde | Para quê |
|---|---|---|
| Lei 6.763/1975, art. 12, art. 12-A e Tabela F | [ALMG](https://www.almg.gov.br/legislacao-mineira/texto/LEI/6763/1975/) | alíquotas do ICMS e adicional do FEM |
| Lei 14.937/2003 (IPVA), arts. 3º, 7º, 10, 11, 17 | [ALMG](https://www.almg.gov.br/legislacao-mineira/texto/LEI/14937/2003/) | alíquotas, isenções, metade para a cidade |
| Lei 14.941/2003 (ITCD), arts. 3º, 10, 10-A, 11 | [ALMG](https://www.almg.gov.br/legislacao-mineira/texto/LEI/14941/2003/) | 5%, isenções, desconto, doações em 3 anos |
| LC 64/2002 (previdência), arts. 28, 28-A, 28-B, 30 | [ALMG](https://www.almg.gov.br/legislacao-mineira/texto/LCP/64/2002/) | tabela de 11% a 16%, aposentado, parte do estado |
| Lei 25.282/2025 (adesão ao Propag) | [ALMG](https://www.almg.gov.br/legislacao-mineira/texto/LEI/25282/2025/) | autoriza Propag e fim do RRF |
| Ufemg 2026 = R$ 5,7899 (Res. SEF 5.969/2025); 2027 = R$ 6,0580 (Res. 6.093/2026) | [SEF/MG](https://www.fazenda.mg.gov.br/empresas/legislacao_tributaria/resolucoes/ufemg.html) | limites em reais |
| Notícia "Governo de Minas envia à União ofício de adesão ao Propag" (06/11/2025) | [SEF/MG](https://www.fazenda.mg.gov.br/noticias/2025/2025.11.06_Propag/) | "o órgão diz": opção escolhida, R$ 181 bi |
| LC 159/2017 (RRF), arts. 2º, 3º, 8º, 9º | [Planalto](https://www.planalto.gov.br/ccivil_03/leis/lcp/lcp159.htm) | vedações, teto, parcelas |
| LC 212/2025 (Propag), arts. 2º a 7º | [Planalto](https://www.planalto.gov.br/ccivil_03/leis/lcp/lcp212.htm) | juros, contrapartidas, teto de gastos |
| LC 194/2022 (CTN art. 18-A) | [Planalto](https://www.planalto.gov.br/ccivil_03/leis/lcp/lcp194.htm) | essencialidade |
| LC 101/2000 (LRF), arts. 20 e 22 | [Planalto](https://www.planalto.gov.br/ccivil_03/leis/lcp/lcp101.htm) | limites de pessoal |
| LC 227/2026, arts. 155, 156, 170 e 182 | [Planalto](https://www.planalto.gov.br/ccivil_03/leis/lcp/lcp227.htm) | ITCMD progressivo por faixas; 12% da saúde |
| Constituição: art. 152, art. 155 § 6º (EC 137), ADCT art. 82 | [Planalto](https://www.planalto.gov.br/ccivil_03/constituicao/constituicao.htm) | origem, 20 anos, fundo de pobreza |
| RGF 3º quadrimestre 2025, Anexos 1 e 2, Executivo; RREO 6º bimestre 2025, Anexo 14 | [API do Siconfi](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/) (`id_ente=31`) | pessoal, dívida, saúde, educação |

## O que foi formalizado e o que saiu

**ICMS.** Alíquota geral 18% (art. 12, I, d.1). A lei ainda escreve 30% para luz de casa (g.2),
25% para luz do comércio (Tabela F, 12), 25% para telefone (j), 31% para gasolina (h), 25% para
querosene de avião (Tabela F, 9), 30% para bebida alcoólica (g.1) e 25% para armas, perfumes,
joias, motos acima de 450 cc e lanchas (Tabela F). O FEM soma 2 pontos em bebidas, cigarros (menos
os de maço), armas, refrigerantes, perfumes e cosméticos, celulares, câmeras e mais alguns, **até
31/12/2026** (caput do art. 12-A, Lei 24.471/2023).

**IPVA.** 4% carro; 3% furgão e cabine simples; 3% barco; 2% moto; 1% ônibus, caminhão,
**avião** e carro de locadora; 0,5% caminhão de locadora grande. Isento: carro **novo, feito em
Minas**, elétrico/híbrido/gás/etanol, de até 36.000 Ufemgs (R$ 208.436,40 em 2026); coleção com 30
anos. A regra dos 20 anos (EC 137/2025) não está na lei mineira; vale pela Constituição.

**ITCD.** 5% sobre tudo, herança ou doação. Isento: doação de até 10.000 Ufemgs (R$ 57.899);
herança de imóvel residencial único de até 40.000 Ufemgs, se o monte não passar de 48.000.
Desconto (decidido pelo governo) de até 20% na herança paga em 90 dias e de até 50% na doação de
até 90.000 Ufemgs. Doações ao mesmo donatário somam por 3 anos civis.

**Previdência.** Tabela faixa por faixa de 11% a 16% (valores de 2020, que a lei manda corrigir
pelo índice do INSS). Aposentado paga sobre o que passa de 3 salários mínimos. O estado paga o
dobro do servidor e pode pôr até 22% a mais para cobrir déficit.

**Gasto e dívida (2025).** Pessoal do Executivo 48,22% da receita (limite 49%, prudencial 46,55%):
**acima do prudencial**. Dívida consolidada líquida 167% da receita (limite 200%, alerta 180%).
Saúde 12,29% (mínimo 12%) e educação 25,53% (mínimo 25%), como declarado.

**RRF e Propag.** Minas estava no Regime de Recuperação Fiscal (a Lei 25.282 autoriza pedir o
fim dele). Modelado: vedações (art. 8º), teto pelo IPCA (art. 2º, § 1º, V), retomada das parcelas
de 11,11 pontos por ano (art. 9º, § 1º). No Propag: juros conforme a entrada e as contrapartidas
(art. 5º), parcelas de 20% a 100% nos cinco primeiros anos (art. 4º, § 6º), teto de gastos do
art. 7º.

## Achados

1. **A lei ainda diz 30% na conta de luz de casa e 25% no telefone**, alíquotas que o STF derrubou
   (ADI 7116, valendo desde 2024) e que a LC 194 proíbe acima de 18%. Pelo texto, também a gasolina
   (31%), a luz do comércio (25%) e o querosene de avião (25%) ficam acima do teto. O que se cobra
   de fato está no regulamento (decreto), que não lemos. Na Bahia a lei foi corrigida em 2024.
2. **O adicional do fundo da miséria acaba em 31/12/2026**, pelo texto da ALMG. Sem lei nova, a
   cerveja cai de 32% para 30% e o refrigerante de 20% para 18% em 2027.
3. **Cigarro em maço não paga o adicional do fundo**; o de caixinha paga. Mesmo produto, 2 pontos
   de diferença.
4. **O adicional não é dividido com as cidades** (ADCT 82): numa cerveja de R$ 100 o estado
   arrecada R$ 32 e a cidade recebe R$ 7,50, não R$ 8.
5. **Degrau no IPVA do carro elétrico mineiro:** R$ 208.436,40 não paga; R$ 1 a mais paga
   R$ 8.337,50. E o mesmo elétrico de R$ 150 mil paga R$ 6 mil se vier de outro estado e nada se
   for feito em Minas. **Nossa leitura:** a CF (art. 152) proíbe tratar diferente pela procedência.
6. **Avião paga 1% de IPVA; carro, 4%.** Um jatinho de R$ 10 milhões paga R$ 100 mil.
7. **A lei do IPVA não tem a regra dos 20 anos** da EC 137: pela letra, um carro de 25 anos de
   R$ 15 mil pagaria R$ 600. Vale a Constituição (zero), mas o texto está atrasado.
8. **ITCD de 5% fixo não é progressivo**, como a Constituição (EC 132) e a LC 227 (art. 156)
   mandam: um herdeiro de R$ 4 milhões paga o mesmo que quatro de R$ 1 milhão.
9. **Degraus no ITCD:** doar R$ 57.899 não paga; R$ 57.900 paga R$ 2.895. Se o governo der o
   desconto máximo de 50%, R$ 521.091 paga R$ 13.027 e R$ 521.092 paga R$ 26.055.
10. **Servidor mineiro que ganha mais de R$ 36 mil paga menos previdência que o da União**, mesmo
    com a tabela sem correção (com ela, a diferença aumenta). A própria LC 64 (art. 28, § 2º) diz
    que o estado não pode cobrar menos que a União, mas a conta não é salário a salário. **O órgão
    diz** ([Portaria MTP 1.467/2022](https://www.gov.br/previdencia/pt-br/assuntos/rpps/legislacao-dos-rpps/portarias), art. 11):
    com déficit, a tabela tem de arrecadar, de todos juntos, pelo menos o que 14% arrecadariam. Em
    Minas, quem ganha até R$ 8.900 paga menos de 14%, e quem ganha mais paga mais (provado). O
    resultado depende da folha, que não temos.
11. **O aposentado mineiro paga a partir de 3 salários mínimos** (R$ 4.863); o da União, só acima
    de R$ 8.475,55. E o texto admite duas contas: com R$ 8 mil, R$ 492,54 ou R$ 367,81.
12. **Pessoal acima do limite prudencial em 2025** (48,22% contra 46,55%), a R$ 875 milhões do
    máximo. Acima do prudencial a LRF proíbe aumento, cargo novo e contratação.
13. **A conta do RRF não fecha:** "11,11 pontos por ano" em 9 anos dá 88,88% no último ano e
    99,99% no décimo, nunca 100% (11,11 é 1/9 arredondado). Em 9 anos o estado paga no mínimo
    44,44% do que devia; o resto volta para a dívida.
14. **Propag com juro zero não é dinheiro livre:** com R$ 144,8 bi de saldo (R$ 181 bi menos 20%),
    a parcela anual a juro zero é R$ 4,83 bi, mas no 1º ano Minas paga só 20% dela (R$ 965 milhões)
    e põe R$ 2,9 bi nas contrapartidas (1% no fundo federativo, 1% em investimentos), três vezes
    mais que na dívida.

## O que não foi conferido

- O **regulamento do ICMS** (RICMS/MG): o que se cobra de fato na luz, no telefone e nos
  combustíveis (a gasolina e o diesel pagam hoje um valor fixo por litro, pela LC 192, que não
  lemos); se o cigarro está acima de 18% pelo § 14.
- Se uma **lei de dezembro de 2026 prorrogou o FEM** e a ALMG ainda não consolidou.
- A **tabela corrigida da previdência de 2026** (o art. 28, § 5º manda corrigir as faixas).
- Se o **aditivo do Propag foi assinado** e quais ativos a União aceitou; o fim efetivo do RRF.
- A **Resolução do Senado 40/2001** (o limite de 2 vezes a receita foi tirado do próprio RGF).
- Decisões do STF sobre a isenção de IPVA só para carro feito em Minas (art. 152).
- O decreto do desconto do IPVA à vista (o art. 11, § 2º só autoriza).
- A Constituição mineira (pode ter mínimos próprios de saúde ou educação).

---

## Seção pronta para o README

### 3X. Minas Gerais ([Legislacao/Estados/MG.lean](Legislacao/Estados/MG.lean); detalhes em [estados/MG.md](estados/MG.md))

Lidos em 15/12/2026 no site da ALMG: Lei 6.763/1975 (ICMS), Lei 14.937/2003 (IPVA), Lei
14.941/2003 (ITCD), LC 64/2002 (previdência) e Lei 25.282/2025 (Propag); no Planalto, LC 159
(RRF), LC 212 (Propag), LC 194, LRF e LC 227; dados do RGF e do RREO de 2025 no Siconfi. 33
teoremas, sem `sorry`.

**A lei diz:**
- ICMS geral de 18%. O texto ainda traz 30% na luz de casa, 25% no telefone e 31% na gasolina.
  Mais 2 pontos para o fundo da miséria em bebida, cigarro de caixinha, arma, refrigerante, perfume
  e celular, até 31/12/2026.
- IPVA de 4% no carro e 1% no avião e no carro de locadora; carro elétrico novo feito em Minas de
  até R$ 208.436,40 não paga.
- Herança e doação: 5% sobre tudo.
- Servidor: 11% a 16%, faixa por faixa; aposentado paga acima de 3 salários mínimos; o estado põe o
  dobro.
- Minas estava no Regime de Recuperação Fiscal e pediu em 2025 para ir ao Propag (juro zero, com
  20% da dívida abatidos e 2% do saldo por ano em contrapartidas).

**Provado:**
- Cinco alíquotas de serviços essenciais no texto da lei passam dos 18% que a LC 194 permite; a
  gasolina a 31% "por dentro" são 44,9% sobre o preço sem imposto.
- Numa cerveja de R$ 100, o estado arrecada R$ 32 e a cidade recebe R$ 7,50: o adicional do fundo
  não é dividido.
- Degraus: R$ 1 a mais num elétrico mineiro de R$ 208.436,40 custa R$ 8.337,50 de IPVA; R$ 1 a mais
  numa doação de R$ 57.899 custa R$ 2.895 de ITCD.
- O ITCD de 5% fixo cobra o mesmo de um herdeiro de R$ 4 milhões e de quatro de R$ 1 milhão.
- Acima de R$ 36 mil de salário, o servidor mineiro paga menos previdência que o da União.
- Em 2025, o Executivo gastou 48,22% da receita com pessoal: acima do limite prudencial (46,55%),
  a R$ 875 milhões do máximo. Dívida em 167% da receita (limite 200%). Saúde 12,29% e educação
  25,53%, acima dos mínimos.
- Os 11,11 pontos por ano do RRF nunca chegam a 100%; em 9 anos o estado paga no mínimo 44,44%.
- No 1º ano do Propag, Minas põe nas contrapartidas três vezes o que paga da dívida.

**Nossa leitura:** a isenção de IPVA só para carro feito em Minas trata diferente pela procedência
(CF art. 152); o ITCD fixo não cumpre a progressividade da EC 132 e da LC 227; a previdência dos
salários altos fica abaixo do piso da União que a própria lei estadual repete. A lei do aposentado
("acima de 3 salários mínimos") admite duas contas: com R$ 8 mil, R$ 492,54 ou R$ 367,81.

**Falta:** o regulamento do ICMS (o que se cobra de fato), a prorrogação do fundo da miséria, a
tabela corrigida da previdência de 2026, se o aditivo do Propag foi assinado e a Resolução do
Senado 40/2001.
