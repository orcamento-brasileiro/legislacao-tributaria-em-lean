# Amazonas: as regras fiscais em Lean

Módulo: [Legislacao/Estados/AM.lean](../Legislacao/Estados/AM.lean). 27 teoremas, sem `sorry` nem
`axiom`. Conferido com `lake env lean Legislacao/Estados/AM.lean` em 15/12/2026. Um teorema falso
numa cópia (o Amazonas receber R$ 300 no exemplo da Zona Franca, em vez de R$ 230) foi recusado.

As leis tributárias foram lidas em 15/12/2026 no SILT, o sistema de legislação da Sefaz-AM. A
página de cada lei traz três versões (com notas, "vigente" e original); usamos a "vigente". O texto
revogado vem marcado pelas classes `v2_conteudo_revogado` e `tabela_revogada`, que saíram. A lei
da previdência veio do SAPL da Assembleia.

## Leis lidas

| Assunto | Texto | Onde |
|---|---|---|
| ICMS, IPVA, ITCMD | Código Tributário (LC 19/1997): arts. 12, 18, 113, 118, 119-A, 149, 150 | [Sefaz-AM (SILT)](https://sistemas.sefaz.am.gov.br/get/Normas.do?metodo=viewDoc&uuidDoc=ac5497ab-4fbd-4bc8-a51b-32405f61dc30) |
| Fundo de pobreza | Lei 4.454/2017, art. 1º (com a Lei 4.519/2017) | [Sefaz-AM (SILT)](https://sistemas.sefaz.am.gov.br/get/Normas.do?metodo=viewDoc&uuidDoc=e63734d2-3114-4530-a3c3-c653b1d14100) |
| IPVA até R$ 420 | Lei 4.719/2018, art. 10 (Lei 7.051/2024) | [Sefaz-AM (SILT)](https://sistemas.sefaz.am.gov.br/get/Normas.do?metodo=viewDoc&uuidDoc=d56d78b9-7343-47ec-90f0-2e6c22662b07) |
| Previdência | LC 30/2001, art. 50 (consolidado de 2012) | [Assembleia (SAPL)](https://sapl.al.am.leg.br/norma/821) |
| Previdência: 14% e 28% | LC 201/2019 e LC 262/2024 (arts. 50 e 53) | [LC 201](https://sapl.al.am.leg.br/media/sapl/public/normajuridica/2019/10713/201.pdf), [LC 262](https://sapl.al.am.leg.br/media/sapl/public/normajuridica/2024/13095/262.pdf) |
| Pessoal, dívida, saúde, educação | RGF (Anexos 1 e 2) e RREO Anexo 14 de 2024 e 2025 | [Siconfi, API do Tesouro](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf?an_exercicio=2025&in_periodicidade=Q&nr_periodo=3&co_tipo_demonstrativo=RGF&no_anexo=RGF-Anexo%2001&co_esfera=E&co_poder=E&id_ente=13) |

## O que achamos

**1. A lei ainda cobra 25% da luz e 30% do telefone.**
- **A lei diz (art. 12, I):** 25% para "gasolinas", álcool, gás natural, querosene de aviação e
  "energia elétrica" (alínea "a"); 30% para "serviços de comunicação" (alínea "e").
- **A LC 194/2022** proíbe passar da alíquota geral (20%).
- **O órgão diz:** o próprio SILT põe, debaixo da alínea "b", a nota "Vide Decreto nº 45.973/22 -
  Inclui nesta alínea", com energia, comunicação e combustíveis. Ou seja, a Sefaz aplica 20% por
  decreto. O texto da lei não mudou desde 2022.
- **Nossa leitura:** é o texto da lei dizendo uma coisa e o órgão fazendo outra. Numa conta de luz
  de R$ 300, a diferença é R$ 15; num plano de celular de R$ 100, R$ 10.

**2. Fundo de pobreza na TV por assinatura.**
- **A lei diz (Lei 4.454/2017):** 2 pontos a mais de ICMS para o Fundo de Promoção Social e
  Erradicação da Pobreza em cigarro, bebida (inclusive cerveja), arma, joia, iate e avião de
  recreio. Em carro importado, carro acima de 2.000 cc e TV por assinatura o adicional cai 0,1
  ponto por ano desde 2018: em 2026 é 1,1 ponto, e some em 2037.
- **Nossa leitura:** TV por assinatura é comunicação, que a LC 194 chama de essencial, e o ADCT
  (art. 82, § 1º) só deixa cobrar o adicional de "supérfluos". Mesmo com o decreto, ela paga 21,1%,
  acima da geral: R$ 1,10 a mais numa mensalidade de R$ 100.
- **O Judiciário:** não lemos as decisões sobre o fundo do Amazonas.

**3. A Zona Franca no ICMS.**
- **A lei diz (art. 18):** quando um produto industrializado de outro estado entra na Zona Franca
  para venda ou indústria, o comprador ganha um "crédito fiscal presumido, igual ao montante que
  teria sido pago na origem".
- **Provado:** com esse crédito, o Amazonas cobra exatamente o que cobraria se a origem tivesse
  recolhido o imposto.
- **Nossa leitura:** o crédito é do imposto que "teria sido pago", não do que foi. Um produto de São
  Paulo de R$ 1.000 (7% entre estados), revendido em Manaus por R$ 1.500: o Amazonas recebe R$ 230,
  não os R$ 300 da alíquota cheia. Os R$ 70 são crédito de um imposto que, se a origem não cobrou,
  ninguém pagou. Por que a origem não cobra está em lei federal e convênio, que não lemos.
- A regra não vale para petróleo, combustível e energia (art. 18, § 4º).

**4. IPVA: o degrau dos R$ 420.**
- **A lei diz (Lei 4.719, art. 10):** não paga quem teria até R$ 420 de imposto.
- **Em dinheiro:** um carro de 1.600 cc que vale R$ 21.000 não paga; com R$ 0,50 a mais de valor,
  paga R$ 420,01. Em 2026, toda moto ou carro até 1.000 cc de até R$ 28 mil fica de fora.

**5. IPVA caiu à metade em 2026 e tem degrau de cilindrada.** Acima de 1.000 cc, 4% em 2025 e 2% em
2026; até 1.000 cc, 3% e 1,5%. O mesmo carro de R$ 80 mil paga R$ 1.200 com 1.000 cc e R$ 1.600 com
1.001 cc. Locadora paga 0,7%; elétrico e híbrido, 1,5%.

**6. Avião não paga IPVA.** O art. 149, VII isenta "as aeronaves", todas. Desde a EC 132 os estados
podem cobrar de avião; o Amazonas abriu mão. Um jato de R$ 5 milhões paga zero; o carro de R$ 100
mil, R$ 2.000. Barco de passeio paga (só o de transporte e o "recreio" regional são isentos).

**7. ITCMD: o milhão e a "faixa de isenção".**
- **A lei diz (desde 2026):** isento o espólio de até R$ 1 milhão "valor total"; acima disso, 2% "da
  parcela ... que exceder à faixa de isenção" até R$ 2 milhões, 3% até 6 milhões e 4% acima, sobre
  o quinhão. A lei não diz qual é a "faixa de isenção" do quinhão.
- **Leitura A:** é o próprio R$ 1 milhão; não há degrau.
- **Leitura B:** a isenção é do espólio inteiro; passou de R$ 1 milhão, paga 2% desde o primeiro
  real. Aí R$ 1.000.000,01 paga R$ 20.000.
- Pela leitura A, nunca passa de 4% (provado), metade do teto do Senado.

**8. ITCMD: "1 ano" contra "ano civil".** A lei manda somar doações do mesmo doador "no prazo de 01
(um) ano", como pede a LC 227. Mas a isenção de R$ 150 mil por donatário é "por ano civil". Doar
R$ 150 mil em 31 de dezembro e R$ 150 mil em 1º de janeiro: somando, R$ 3.000 de imposto; por ano
civil, nada. R$ 1,5 milhão em dez anos não paga; de uma vez, R$ 27.000.

**9. Previdência: igual ao Acre.** Servidor paga 14%; aposentado paga só sobre o que passa do teto
do INSS (o doente, do dobro). O Estado paga 14% no fundo novo e 28% no antigo. O fundo antigo
(FFIN) fechou 2025 com R$ 1,77 bilhão de déficit e o novo (FPREV) com R$ 788 milhões positivos.
**Nossa leitura:** como no Acre, o Amazonas não usa a regra do déficit (CF, art. 149, § 1º-A) para
cobrar do aposentado que ganha menos que o teto. A LC 262/2024 repete, palavra por palavra, a
redação dos arts. 50 e 53 que a LC 201/2019 já tinha dado.

**10. Meta de resultado primário: falhou dois anos seguidos.**
- **O órgão declara (RREO):** em 2025, R$ 521,8 milhões contra uma meta de R$ 745,5 milhões (70%). Em
  2024, −R$ 37,2 milhões contra uma meta de +R$ 392,9 milhões.

## O que cumpre

- Pessoal do Executivo em 38,09% da receita (alerta em 44,1%). O Acre está em 47,99%.
- Dívida líquida de 26,4% da receita (limite 200%).
- Saúde 19,86% (mínimo 12%). Educação 25,37%, com R$ 80 a 84 milhões de folga.
- IPVA: com 16 anos de uso nenhum veículo paga, bem antes dos 20 da EC 137.
- ITCMD progressivo pelo quinhão, como pede a EC 132, e no máximo 4%.

## Comparação com os vizinhos

- Moto de 150 cc de R$ 15 mil: nada em Manaus e em Rio Branco; se o dono tem também um carro, R$ 150
  em Rio Branco e nada em Manaus.
- Carro de 2006 de R$ 15 mil: nada em Manaus, R$ 300 em Rio Branco.
- Herança de R$ 1 milhão para um filho: nada em Manaus, R$ 38.000 em Rio Branco, R$ 45.400 no
  Recife. De R$ 10 milhões: R$ 300 mil em Manaus, R$ 623 mil em Rio Branco.
- Cerveja: 32% em Manaus (com o fundo), 27% em Rio Branco. Cachaça: 32% e 33%.

## O que não conferimos

- O Decreto 45.973/2022 (que leva luz, telefone e combustível para 20%) e as decisões judiciais
  sobre o fundo de pobreza.
- O texto consolidado de 2024 da LC 30 (publicado no Diário Oficial de 18/4/2024): o SAPL só tem o
  de 2012. Lemos as leis que mudaram os arts. 50 e 53 depois (LC 201/2019 e 262/2024), mas não a
  LC 181/2017 nem a Lei 4.794/2019.
- A lei federal e os convênios que isentam a saída para a Zona Franca na origem.
- O regulamento do IPVA (o "automóvel de luxo" a 25% de ICMS é definido nele).
- Se o Amazonas aderiu ao Propag.
