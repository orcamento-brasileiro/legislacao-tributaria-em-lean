# Rondônia: as regras fiscais em Lean

Módulo: [Legislacao/Estados/RO.lean](../Legislacao/Estados/RO.lean). 26 teoremas, sem `sorry` nem
`axiom`. Conferido com `lake env lean Legislacao/Estados/RO.lean` em 15/12/2026. Um teorema falso
numa cópia (herança de R$ 1 milhão pagando R$ 30.000 em vez de R$ 40.000) foi recusado.

As leis tributárias foram lidas em 15/12/2026 no portal de legislação da Sefin, que publica o texto
consolidado (o dispositivo revogado aparece só como "REVOGADO", sem o texto antigo; avisa que "não
substitui o publicado no DOE"). A previdência veio do SAPL da Assembleia.

## Leis lidas

| Assunto | Texto | Onde |
|---|---|---|
| ICMS | Lei 688/1996, arts. 27 e 27-A (consolidada até a Lei 6.287/2025) | [Sefin](https://legislacao.sefin.ro.gov.br/normas/77) |
| ICMS: essenciais a 17,5% | Lei 5.364/2022, art. 1º | [Sefin](https://legislacao.sefin.ro.gov.br/normas/1140) |
| ICMS: geral de 19,5%, cerveja 34% | Lei 5.634/2023 (e Lei 5.629/2023) | [Sefin](https://legislacao.sefin.ro.gov.br/normas/1362), [5.629](https://legislacao.sefin.ro.gov.br/normas/1356) |
| ICMS: Fecoep sem comunicação | Lei 6.287/2025 | [Sefin](https://legislacao.sefin.ro.gov.br/normas/1770) |
| IPVA | Lei 950/2000, arts. 5º e 6º (consolidada até a Lei 5.706/2023) | [Sefin](https://legislacao.sefin.ro.gov.br/normas/544) |
| ITCD | Lei 959/2000, arts. 5º e 6º (consolidada até a Lei 6.012/2025) | [Sefin](https://legislacao.sefin.ro.gov.br/normas/541) |
| UPF de 2026: R$ 124,46 | Resolução 3/2025/GAB/CRE | [Sefin](https://legislacao.sefin.ro.gov.br/normas/1764) |
| Previdência | LC 1.100/2021, art. 57 | [Assembleia (SAPL)](https://sapl.al.ro.leg.br/media/sapl/public/normajuridica/2021/9979/lc1100.pdf) |
| IPVA na Constituição | CF, art. 155, § 6º, III | [Planalto](https://www.planalto.gov.br/ccivil_03/constituicao/constituicao.htm) |
| Pessoal, dívida, saúde, educação | RGF e RREO Anexo 14 de 2024 e 2025 | [Siconfi, API do Tesouro](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf?an_exercicio=2025&in_periodicidade=Q&nr_periodo=3&co_tipo_demonstrativo=RGF&no_anexo=RGF-Anexo%2001&co_esfera=E&co_poder=E&id_ente=11) |

## O que achamos

**1. ITCD: degraus em que quem herda mais fica com menos.**
- **A lei diz (art. 5º):** 2% "quando a base de cálculo for igual ou inferior a 1.250 UPFs"; 3% entre
  1.250 e 6.170 UPFs; 4% de 6.170 UPFs em diante. É uma alíquota só, sobre o valor inteiro.
- **Em dinheiro (UPF de 2026, R$ 124,46):** herança de R$ 155.575 paga R$ 3.111,50. Com um centavo
  a mais, tudo passa a 3%: R$ 4.667,25. Quem herda R$ 155.576 fica com R$ 1.554,78 a menos do que
  quem herda R$ 155.575. No segundo degrau (R$ 767.918,20), um centavo custa R$ 7.679,18.
- **Nossa leitura:** é progressivo, como pede a EC 132, mas do jeito que gera degrau. Os outros
  estados do lote cobram por faixas (cada alíquota só sobre a parte dentro da faixa).

**2. ITCD: sem soma de doações.** Não achamos na Lei 959 a soma das doações do mesmo doador que a
LC 227 manda fazer. A isenção vale até 62 UPFs (R$ 7.716,52) por herdeiro ou donatário, a cada
doação.

**3. Aposentado paga acima de 3 salários mínimos.**
- **A lei diz (art. 57, III):** 14% "sobre o montante de proventos que supere 3 (três) salários
  mínimos nacional, enquanto houver déficit atuarial"; sem déficit, acima do teto do INSS. E o § 1º
  diz que segregar massas ou ter plano de amortização não conta como "ausência de déficit".
- **Em dinheiro:** o aposentado de R$ 5 mil paga R$ 19,18 em Rondônia e nada no Acre e no Amazonas.
  O de R$ 10 mil paga R$ 719,18 em Rondônia e R$ 213,42 no Amazonas.
- **Nossa leitura:** a Constituição (art. 149, § 1º-A) deixa ir até o salário mínimo; Rondônia
  parou em 3. O fundo fechou 2025 com R$ 256 milhões de déficit (RREO Anexo 14).
- O art. 57, I tem as alíneas "a" e "c", sem a "b". O Estado paga 18% desde 2022.

**4. IPVA de avião de linha e barco de transporte.**
- **A Constituição diz (art. 155, § 6º, III, desde a EC 132):** o IPVA não pega "aeronaves
  agrícolas e de operador certificado para prestar serviços aéreos a terceiros" nem embarcações de
  quem tem outorga de transporte aquaviário ou pesca.
- **A lei diz (art. 5º, I, "a"):** 1% para "veículos aéreos e aquáticos utilizados no transporte
  coletivo de passageiros e de carga". A isenção de barco de pesca (art. 6º, IX) só vale para o
  pescador profissional pessoa física, até 3 toneladas.
- **Nossa leitura:** o texto ficou contra a Constituição. Num avião de R$ 20 milhões, R$ 200 mil.

**5. Avião particular paga IPVA; no Amazonas, não.** Rondônia cobra 3% de "veículo aéreo" e
"veículo aquático": um jato de R$ 5 milhões paga R$ 150 mil. O Amazonas isenta todas as aeronaves.

**6. IPVA: dois degraus.** O carro de R$ 80 mil paga R$ 1.600 com 1.000 cc e R$ 2.400 com 1.001 cc.
A moto de R$ 15 mil não paga com 170 cc e paga R$ 300 com 171 cc. O texto da isenção da moto cita
uma "Resolução do Senado Federal n° 15, de 8 de julho de 2022", que não lemos.

**7. ICMS: luz com degrau nos 220 kWh (nossa leitura).** A lei dá 17% para a casa "com consumo
mensal de até 220 kWh"; as outras classes residenciais e o comércio tiveram o item revogado em 2024 e
caem nos 19,5% gerais. Com o kWh a R$ 1, a casa de 220 kWh paga R$ 37,40 e a de 221 kWh, R$ 43,10.

**8. ICMS: o essencial ficou abaixo da geral.** A Lei 5.364/2022 fixou 17,5% para comunicação e
combustível de avião (a geral de então); a geral subiu para 19,5% em 2024 e os essenciais ficaram.
Desde a Lei 6.287/2025 o Fecoep não pega mais comunicação. A geral chegou a ir a 21% (Lei 5.629/2023)
e voltou a 19,5% (Lei 5.634/2023) antes de valer.

**9. ICMS mais alto do lote.** Cigarro e bebida pagam 37% mais 2 do Fecoep: 39%. Cerveja, 36%. Numa
cerveja de R$ 10: R$ 3,60 em Porto Velho, R$ 3,20 em Manaus, R$ 2,70 em Rio Branco.

**10. Meta de primário: "868%".** **O órgão declara (RREO):** resultado de −R$ 293,8 milhões em 2025
contra uma meta de −R$ 33,8 milhões, e escreve "868,52%" na coluna de cumprimento. **Nossa leitura:**
o déficit foi quase nove vezes o previsto; o percentual lido sozinho parece cumprimento.

## O que cumpre

- Pessoal do Executivo em 38,49% da receita (alerta em 44,1%).
- Dívida líquida negativa: o caixa passa a dívida em R$ 793 milhões.
- Saúde 14,33% (mínimo 12%). Educação 25,52%, com R$ 69 a 71 milhões de folga. Fundeb no salário dos
  professores: 87,64% (mínimo 70%).
- IPVA: com 15 anos de uso nenhum veículo paga, antes dos 20 da EC 137.
- ITCD no máximo 4%. Fecoep só sobre supérfluos. Essenciais abaixo da geral.

## Comparação com os vizinhos

| | Porto Velho | Manaus | Rio Branco |
|---|---|---|---|
| Carro de R$ 80 mil, 1.600 cc | R$ 2.400 | R$ 1.600 | R$ 1.600 |
| O mesmo com 15 anos de uso | nada | R$ 1.600 | R$ 1.600 |
| Jato de R$ 5 milhões | R$ 150 mil | nada | (não lemos) |
| Herança de R$ 1 milhão | R$ 40.000 | nada | R$ 38.000 |
| Herança de R$ 10 milhões | R$ 400 mil | R$ 300 mil | R$ 623 mil |
| Plano de celular de R$ 100 | R$ 17,50 | R$ 20 (lei: R$ 30) | R$ 19 |
| Aposentado de R$ 5 mil | R$ 19,18 | nada | nada |

## O que não conferimos

- O Diário Oficial: usamos o texto consolidado da Sefin, que avisa não substituir o publicado.
- O que as classes de luz revogadas diziam (o portal não mostra o texto revogado) e se a Sefin cobra
  19,5% da casa acima de 220 kWh sobre a conta toda.
- A Resolução do Senado 15/2022 citada na isenção da moto.
- O regulamento do ITCD, que pode tratar da soma das doações.
- A previdência dos militares (lei própria) e as alíquotas suplementares do plano de amortização.
- Se Rondônia aderiu ao Propag.
