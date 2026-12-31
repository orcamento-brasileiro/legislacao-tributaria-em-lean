# Rio Grande do Norte: as regras fiscais em Lean

Módulo: [Legislacao/Estados/RN.lean](../Legislacao/Estados/RN.lean). 30 teoremas, sem `sorry` nem
`axiom`. Conferido com `lake env lean Legislacao/Estados/RN.lean` em 31/12/2026. Um teorema falso
numa cópia (herança de R$ 1 milhão paga R$ 30.000) foi recusado.

Todos os textos vêm do site da Assembleia Legislativa, em PDF. O site da Secretaria da Fazenda
(`set.rn.gov.br`), onde ficaria o texto consolidado, não respondeu daqui. Sem consolidado, cada
artigo foi remontado lei a lei, da mais antiga que achamos para a mais nova.

## Leis lidas

| Assunto | Texto | Onde |
|---|---|---|
| ICMS: o art. 27 inteiro (2015) | Lei 9.991/2015, art. 5º | [Assembleia](https://www.al.rn.leg.br/storage/legislacao/2015/11/06/034367e841133f1e54bd652f83454581.pdf) |
| ICMS: 20% em 2023, 18% em 2024, cesta básica a 7% | Lei 11.314/2022 | [Assembleia](https://www.al.rn.leg.br/storage/legislacao/2023/b6o3mq3x0lkfwf09m4nc8wfwdhe78b.pdf) |
| ICMS: 20% desde 2025, LC 194, nova lista do FECOP | Lei 11.999/2024, arts. 1º (arts. 27 e 27-A), 3º e 4º | [Assembleia](https://www.al.rn.leg.br/storage/legislacao/2025/stqpzaxnkhj8e1efdy6wnsk815m85v.pdf) |
| FECOP | LC 776/2024 | [Assembleia](https://www.al.rn.leg.br/storage/legislacao/2025/v2jfiddtrosuqbn3u8rpctw2sd7chq.pdf) |
| IPVA: 1% para locadora | Lei 9.428/2010, art. 1º | [Assembleia](https://www.al.rn.leg.br/storage/legislacao/2019/05/16/915fa9bc1f726e446ffb6b36c800ee92.pdf) |
| IPVA: 3% | Lei 9.992/2015, art. 1º | [Assembleia](https://www.al.rn.leg.br/storage/legislacao/2015/11/06/70130df2a51712cf21c4247afa81282a.pdf) |
| IPVA: GNV, elétrico, imunidades | Lei 12.026/2024 | [Assembleia](https://www.al.rn.leg.br/storage/legislacao/2025/0v7xxbbydx15hpw1fa1bk4c2hvdtl1.pdf) |
| ITCD: alíquotas | Lei 9.993/2015, art. 2º (art. 7º da Lei 5.887) | [Assembleia](https://www.al.rn.leg.br/storage/legislacao/2015/11/23/4a8e7c2a1ccd19e4e59037b0ffa46b85.pdf) |
| ITCD: domicílio (EC 132) | Lei 12.025/2024 | [Assembleia](https://www.al.rn.leg.br/storage/legislacao/2025/hjrupzznokr2woqujb0j87lo0keek3.pdf) |
| ITCD: soma no ano, verbas até R$ 30 mil | Lei 12.963/2026, art. 7º | [Assembleia](https://www.al.rn.leg.br/storage/legislacao/2026/h2ows5ceirka1yv6d7et5m93h126bd.pdf) |
| Previdência | Lei 11.109/2022, arts. 1º e 4º | [Assembleia](https://www.al.rn.leg.br/storage/legislacao/2022/z24jcveqjbo4xq9txxyt3q1r4ehf9y.pdf) |
| Propag | Lei 12.588/2025 | [Assembleia](https://www.al.rn.leg.br/storage/legislacao/2025/wyb9opvzuk91fw6bdp98pwdy605ckb.pdf) |
| Pessoal, dívida, caixa, saúde, educação | RGF (Anexos 1 e 2) do 3º quadrimestre e RREO Anexo 14 de 2025 | [Siconfi, API do Tesouro](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf?an_exercicio=2025&in_periodicidade=Q&nr_periodo=3&co_tipo_demonstrativo=RGF&no_anexo=RGF-Anexo%2001&co_esfera=E&co_poder=E&id_ente=24) |

## O que achamos

**1. Pessoal acima do limite, e o excesso cresceu.**
- **A lei diz:** o Executivo pode gastar até 49% da receita com pessoal (LRF, art. 20). Quem estava
  acima no fim de 2021 tem de cortar pelo menos um décimo do excesso por ano desde 2023 e chegar aos
  49% em 2032 (LC 178, art. 15).
- **O órgão declara:** 54,6% em 2021; 56,4% em 2025 (R$ 11,0 bilhões de R$ 19,5 bilhões).
- **Provado:** o excesso passou de 5,57 para 7,41 pontos. Em 2025 podia ser no máximo 3,90 pontos.
  O Estado está fora da transição. Acima dos 49%, são R$ 1,44 bilhão por ano.

**2. O caixa fecha em zero exato.**
- **O órgão declara:** em dezembro de 2025, caixa bruto de R$ 1.549.181.365,36; restos a pagar de
  R$ 750.866.596,13; depósitos de R$ 798.314.769,23. Sobra R$ 0,00. Em dezembro de 2024, também
  R$ 0,00. Em abril e agosto de 2025, sobravam R$ 267 milhões e R$ 390 milhões.
- **Nossa leitura:** zero exato duas vezes não é acaso. O manual do Tesouro manda mostrar zero
  quando o caixa não cobre as contas; se for isso, o Estado fechou os dois anos devendo mais do que
  tinha em caixa, e o relatório não mostra quanto.

**3. A dívida pulou nos últimos quatro meses.**
- **O órgão declara:** a dívida consolidada foi de R$ 6,29 bilhões em agosto a R$ 9,74 bilhões em
  dezembro. Quase tudo são precatórios vencidos e não pagos, que foram de R$ 2,95 bilhões a
  R$ 5,60 bilhões.
- A dívida líquida fica em 48,6% da receita, longe do limite de 200%. O Estado aprovou a adesão ao
  Propag (Lei 12.588/2025); não lemos o contrato.

**4. ICMS: a geral subiu, desceu e subiu de novo.**
- **A lei diz:** 18% até março de 2023; 20% de abril a dezembro de 2023; 18% em 2024; 20% desde
  março de 2025. Em R$ 1.000 de compras, R$ 20 a cada troca.
- Cigarro, bebida, perfume e fogos: 27% + 2 do FECOP = 29% (igual a Pernambuco; o Piauí cobra 35%).
  Joia, arma e barco: 25% + 2. Cesta básica (arroz, feijão, café, fubá, óleo, margarina, pão,
  frango): 7%.
- **Provado (LC 194):** energia, telecomunicação e gasolina pagam a geral desde 2025.
- A geral de 20% é a menor do lote, igual à do Ceará.

**5. Dois restos de alíquota alta.**
- **TV por assinatura a 25%.** A Lei 11.999 tirou a comunicação dos 28%, mas deixou a "televisão
  por assinatura" na lista dos 25%. Numa assinatura de R$ 150, R$ 7,50 a mais pela alíquota do
  texto. **Nossa leitura:** a LC 194 trata comunicação como essencial (no máximo a geral). Não lemos
  o convênio que reduz a base da TV paga.
- **Carro importado a 25%.** "Automóveis e motos de fabricação estrangeira" pagam 25%; o nacional,
  20%. Num carro de R$ 100 mil, R$ 5.000 a mais pela alíquota do texto. **Nossa leitura:** a
  Constituição (art. 152) proíbe diferença de imposto pela procedência; não procuramos decisão.
- A cachaça não entra nos 27% nem no FECOP: R$ 10 numa garrafa de R$ 50; um uísque do mesmo preço,
  R$ 14,50.

**6. IPVA: o carro mais caro da vizinhança; a locadora paga um terço.**
- **A lei diz:** carro e barco 3%; ônibus, caminhão e locadora 1%; carro a gás (GNV) 1,5%; elétrico
  0,5% em 2025, subindo meio ponto por ano até 1,5%.
- **Em dinheiro:** um carro de R$ 100 mil paga R$ 3.000; R$ 2.500 no Piauí, no Maranhão e no Ceará;
  R$ 2.400 em Pernambuco. O mesmo carro numa locadora paga R$ 1.000.
- Um elétrico de R$ 200 mil paga R$ 1.000 em 2025, R$ 2.000 em 2026 e R$ 3.000 de 2027 em diante.
- **EC 137:** não lemos as isenções do art. 8º (o texto de 1996 não está no site da Assembleia).
  Pela Constituição, desde 2025 o carro e a moto com 20 anos ou mais não pagam, com ou sem lei
  estadual.

**7. ITCD: o mais barato da vizinhança, sem faixa isenta.**
- **A lei diz:** 3% até R$ 500 mil; 4% até R$ 1 milhão; 5% até R$ 3 milhões; 6% acima, cada faixa
  com a sua alíquota. Vale para herança e doação. Os valores estão em reais desde 2016, sem
  correção.
- **Em dinheiro:** R$ 1 milhão paga R$ 35.000; R$ 45.400 em Pernambuco, R$ 60.000 no Maranhão, uns
  R$ 71.182 no Ceará. Mas uma herança de R$ 20 mil paga R$ 600 (no Maranhão, nada).
- **A partir de 2027** (Lei 12.963): salário, aposentadoria, FGTS e PIS não recebidos em vida, até
  R$ 30 mil, ficam isentos quando o herdeiro tem justiça gratuita; e as doações do mesmo ano são
  somadas. Duas doações de R$ 300 mil no mesmo ano pagam R$ 19.000; em anos diferentes, R$ 18.000.
  A mesma lei revoga a Lei 8.371/2003, outra isenção, que não conseguimos abrir.

**8. Previdência: faixas de 11% a 18%.**
- **A lei diz:** o servidor paga 11% até R$ 3.500, 14% até R$ 6.101,06, 15% até R$ 15 mil, 16% até
  R$ 30 mil e 18% acima, cada uma na sua faixa. O aposentado paga sobre o que passa de R$ 3.500. O
  Estado paga 26% em 2025, 27% em 2026 e 28% de 2027 em diante.
- **Em dinheiro:** quem ganha R$ 3 mil paga R$ 330 (Piauí R$ 420; União e Maranhão R$ 248,60). O
  aposentado de R$ 5 mil paga R$ 210 (Piauí R$ 473,06; Ceará R$ 246,12).
- No topo, o servidor paga menos que na União (no teto, R$ 7.429,90 contra R$ 7.552,71). Para quem
  ganha R$ 3 mil, o Estado põe R$ 780, mais que o dobro dos R$ 330 do servidor.
- **O órgão diz** ([Portaria MTP 1.467/2022](https://www.gov.br/previdencia/pt-br/assuntos/rpps/legislacao-dos-rpps/portarias), art. 11):
  nenhuma dessas contas é salário a salário. Com déficit, a tabela tem de arrecadar, de todos juntos,
  pelo menos o que 14% arrecadariam; e o limite do dobro também é da soma. No RN, quem ganha até
  R$ 15.800 paga menos de 14%, e quem ganha mais paga mais (provado). O resultado depende da folha, que
  não temos.

**9. Saúde e educação em 2025.** Saúde: 12,37% (mínimo 12%), folga de uns R$ 63 a 68 milhões num
gasto de R$ 2,2 bilhões. Educação: 27,46%. Resultado primário de R$ 761 milhões, acima da meta de
R$ 112 milhões. O resultado da previdência dos servidores no ano: −R$ 2,0 bilhões.

## O que cumpre

- Energia, telecomunicação e gasolina na geral desde 2025 (LC 194).
- FECOP só em produtos que não são essenciais (ADCT, art. 82).
- ITCD progressivo (EC 132), no máximo 6%; domicílio da herança e da doação ajustado à EC 132 (Lei
  12.025).
- Saúde, educação, dívida líquida e meta primária de 2025.

## O que não conferimos

- Os textos consolidados (a Secretaria da Fazenda não respondeu). Pode faltar alguma lei que mudou
  o art. 27 entre 2016 e 2022.
- A alíquota da moto (art. 4º, II) e as isenções do IPVA (art. 8º); por isso não há conta de moto
  nem da EC 137.
- Se o ITCD é cobrado por quinhão ou sobre a herança inteira (a base está em outro artigo).
- A Lei 8.371/2003 (o link do site está quebrado).
- A tabela da previdência reajustada pelo índice do INSS (usamos os valores da lei de 2022).
- O convênio da TV por assinatura e o regulamento do ICMS.
- O contrato do Propag.
