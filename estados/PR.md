# Paraná: notas do protótipo Lean

Módulo: [Legislacao/Estados/PR.lean](../Legislacao/Estados/PR.lean) (namespace `Estados.PR`, 23
teoremas, sem `sorry` nem `axiom`; não depende de `Estados.RS`). Conferido com
`lake env lean Legislacao/Estados/PR.lean`. Teste de sanidade: numa cópia, três teoremas falsos (IPVA
de R$ 1.901, alíquota média do ITCMD de 5% e o corte da previdência em R$ 20 mil) foram recusados.

Lido em 15/12/2026. Só texto oficial; reportagem não foi usada como fonte.

## Leis e dados lidos

O portal [Legislação do Estado do Paraná](https://www.legislacao.pr.gov.br) (Casa Civil) mostra a
versão consolidada, com o texto revogado riscado; o riscado foi tirado antes da leitura. O texto
para impressão fica em `pesquisarAto.do?action=exibirImpressao&codAto=N`. Depois de umas dez buscas
seguidas, o portal respondeu "Acesso temporariamente bloqueado" (erro 403); por isso a lei nova da
previdência e a Constituição do Estado não foram lidas lá.

| Assunto | Texto | Onde |
|---|---|---|
| ICMS | Lei 11.580/1996, art. 14 (alíquotas), § 9º e art. 14-A; última mudança lida: Lei 22.962/2025 | [codAto 278020](https://www.legislacao.pr.gov.br/legislacao/pesquisarAto.do?action=exibirImpressao&codAto=278020) |
| Fundo de pobreza e ITCMD | Lei 18.573/2015 (cria o art. 14-A; ITCMD nos arts. 11 e 22), consolidada até a Lei 23.536/2026 | codAto 147385 e 147423, no mesmo portal |
| IPVA | Lei 14.260/2003, arts. 4º, 14 e 15 (1,9% pela Lei 22.645, de 23/9/2025) | [codAto 6253](https://www.legislacao.pr.gov.br/legislacao/pesquisarAto.do?action=exibirImpressao&codAto=6253) |
| IPVA | Lei 22.262/2024 (motos até 170 cc, mínimo de 1 UPF) | codAto 350792, no mesmo portal |
| ITCMD antigo | Lei 8.927/1988: toda revogada | codAto 11106, no mesmo portal |
| Previdência | Lei 12.398/1998 (a tabela de 10% e 14% do art. 78 foi revogada pela Lei 17.435/2012) | [codAto 8486](https://www.legislacao.pr.gov.br/legislacao/pesquisarAto.do?action=exibirImpressao&codAto=8486) |
| Previdência | Novas alíquotas, abril de 2020 (o órgão diz) | [Agência Estadual de Notícias](https://www.parana.pr.gov.br/Audio/Novas-aliquotas-de-contribuicao-dos-servidores-previdencia-estadual-do-Parana-entram-em-vigor) |
| Previdência | Estado adota regras federais (o órgão diz) | [Agência Estadual de Notícias](https://www.parana.pr.gov.br/aen/Noticia/Estado-adota-regras-federais-para-aliquotas-previdenciarias) |
| Números 2025 | RGF do 3º quadrimestre (Anexos 1 e 2) e RREO do 6º bimestre (Anexo 14), id_ente 41 | [API do Siconfi](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/) |

## Achados

1. **ICMS respeita a LC 194.** Energia paga 19%, gasolina 18% e comunicação 19,5% (a geral). Até
   2023 a lei cobrava 27% de energia e telefone do consumidor; o STF derrubou (ADI 7110), e a Lei
   21.308/2022 tirou o adicional do fundo de pobreza desses itens.
2. **O § 9º mais o fundo de pobreza sempre fecha com a alíquota do caput** (provado para todos os
   produtos): cerveja 27% + 2 = 29%; perfume 23% + 2 = 25%; refrigerante 18% + 2 = 20%; carro novo
   10% + 2 = 12%. O consumidor paga o mesmo; a diferença é que 2 pontos vão ao fundo e não são
   repartidos com as cidades. Em R$ 100 de cerveja, as cidades ficam com R$ 6,75, e não R$ 7,25.
3. **Vinho paga 19,5%; cerveja, 29%.** A lista das bebidas de 29% (art. 14, V) pula a posição 22.04
   (vinho), e o § 9º põe o vinho junto com a água mineral, a 17,5% + 2.
4. **Cigarro com duas alíquotas no mesmo parágrafo.** O § 9º, IV, dá 27% para fumo manufaturado
   (NCM 24.02 e 24.03); o § 9º, VIII (Lei 21.850/2023), dá 17,5% para "produtos de tabacaria (NCM
   24.01 a 24.99)", faixa que contém o cigarro. Pela regra do mais específico (nossa leitura) vale
   27% + 2; pela letra do inciso VIII, 17,5% + 2. Em R$ 10 de cigarro, R$ 0,95 de diferença.
5. **Referência a inciso que não existe mais.** O § 9º, IX, e o art. 14-A, IX (carro novo), dizem
   "sem prejuízo do disposto no inciso X"; os dois incisos X estão riscados no texto consolidado.
6. **Fundo de pobreza sobre carro novo.** O ADCT (art. 82, § 1º) só deixa cobrar o adicional sobre
   "produtos e serviços supérfluos". A lei paranaense põe o carro novo na lista. Nossa leitura: é
   difícil chamar todo carro novo de supérfluo; não conferimos se alguém questionou.
7. **Tilápia importada a 22%, nacional fresca a 12%** (Lei 22.962, de 18/12/2025). Em R$ 1.000 de
   tilápia, R$ 100 a mais só pela origem. Nossa leitura: a CF (art. 152) proíbe diferença pela
   procedência entre estados; para produto do exterior a questão é outra (acordos de comércio), e
   não conferimos.
8. **IPVA caiu de 3,5% para 1,9%** (Lei 22.645/2025). Carro de R$ 100 mil: de R$ 3.500 para
   R$ 1.900.
9. **Degrau das 170 cilindradas:** moto de R$ 15 mil com 170 cc não paga; com 171 cc, R$ 285.
10. **Degrau de 1 UPF:** veículo de ano anterior com imposto abaixo de 1 UPF não paga; quem deve
    1 UPF paga tudo (provado para qualquer valor da UPF).
11. **"Mais de vinte anos" × "20 anos ou mais":** como no RS, a lei paranaense isenta só depois dos
    20 anos; a EC 137/2025, com 20 anos. Carro de R$ 15 mil com 20 anos exatos: R$ 285 pela lei.
12. **Carro elétrico voltou a pagar:** a isenção valia só até 31/12/2023.
13. **ITCMD de 4% para tudo, sem progressão.** "A alíquota do ITCMD é de 4% para qualquer
    transmissão" (Lei 18.573, art. 22). É a mesma regra de São Paulo (provado igual a
    `Patrimonio.itcmdSP`): dividir a herança não muda nada, e R$ 100 mil e R$ 100 milhões pagam a
    mesma proporção. A EC 132/2023 e a LC 227/2026 (art. 156, § 2º) exigem progressividade; o texto
    consolidado até 25/11/2026 não mudou.
14. **ITCMD, degrau da moradia:** imóvel urbano de moradia até 2.600 UPF é isento; acima, paga 4% de
    tudo, um degrau de 104 UPF.
15. **Previdência, aposentado:** paga 14% sobre o que passa de três salários mínimos (R$ 4.863 em
    2026); na União, só acima do teto do INSS (R$ 8.475,55). Aposentado de R$ 5 mil: R$ 19,18 no
    Paraná, nada na União (no RS, R$ 379,94). Com R$ 10 mil: R$ 719,18 contra R$ 221,05.
16. **Previdência, ativo: 14% único contra a tabela da União.** A EC 103 (art. 9º, § 4º) proíbe o
    estado com déficit de cobrar do servidor "alíquota inferior" à da União. Com 14% para todos,
    quem ganha até R$ 21.245,97 paga mais que pagaria na União; quem ganha mais paga menos. No teto
    do serviço público (R$ 46.366,19), R$ 1.061,45 a menos por mês. O governo diz que seguiu a
    portaria federal (Portaria 1.348/2019), que aceitou a alíquota única. A regra de hoje diz o
    mesmo: 14% bastam ([Portaria MTP 1.467/2022](https://www.gov.br/previdencia/pt-br/assuntos/rpps/legislacao-dos-rpps/portarias), art. 11).
17. **Pessoal do Executivo em 42,46%** da receita em 2025: dentro do limite e abaixo do alerta.
18. **Dívida líquida negativa:** a dívida bruta (R$ 27,33 bilhões, 38,46% da receita) é menor que o
    caixa e haveres (R$ 30,82 bilhões).
19. **Mas a previdência futura não entra na conta:** o mesmo RGF informa passivo atuarial de
    R$ 185,86 bilhões, 2,6 vezes a receita e mais que o limite inteiro da dívida (R$ 142,12 bilhões).
20. **Mínimos de 2025:** saúde 12,21% (mínimo 12%); educação 33,54%, cerca de R$ 2,03 bilhões acima
    dos 30% que a Constituição do Estado exige (segundo o que achamos; texto não lido).
21. **Resultado primário de 2025:** a LDO prometia superávit de R$ 2,03 bilhões; o RREO mostra déficit
    de R$ 6,06 bilhões. Diferença de R$ 8,09 bilhões, coberta com caixa.

## O que não foi conferido

- **UPF/PR de 2026:** não achada em texto oficial (a página da Fazenda deu "não encontrada"); as
  contas em UPF não dependem do valor.
- **Lei da reforma da previdência de 2019 e Emenda 45/2019 à Constituição do Estado:** o portal
  bloqueou; a regra do aposentado (acima de três salários mínimos) está como o governo a publicou em
  2020. Também não sabemos se a regra depende do déficit continuar.
- **Constituição do Estado, art. 185 (30% na educação):** não lido no oficial; o número vem de
  estudos que citam a EC 21/2007.
- **Teto de gastos estadual:** não procurado.
- **Propag:** o PR tem R$ 13,14 bilhões de dívida renegociada com a União (Lei 9.496), mas não achamos
  se pediu adesão.
- **Desconto do IPVA em parcela única:** a lei deixa até 6% para ato do Executivo; o de 2026 não foi
  lido.
- **Data em que os 1,9% passaram a valer:** a Lei 22.645 é de 23/9/2025; pela anterioridade (CF, art.
  150, III, b e c), a partir de 2026 (nossa leitura).
- **Contribuição do Estado à ParanaPrevidência e dos militares** (9,5% em 2020 e 10,5% desde 2021,
  pela lei federal 13.954/2019): não modelados.
- **Valores por litro dos combustíveis** (monofásico): não lidos.

## Para o README

### 31. Paraná ([Legislacao/Estados/PR.lean](Legislacao/Estados/PR.lean), [notas](estados/PR.md))

Lidos em 15/12/2026: Lei 11.580/1996 (ICMS), Lei 18.573/2015 (fundo de pobreza e ITCMD), Lei
14.260/2003 (IPVA), Lei 12.398/1998 (previdência) e as notas do governo sobre a reforma de 2019; RGF e
RREO de 2025 no Siconfi. 23 teoremas, sem `sorry`.

**A lei diz:**
- ICMS geral de 19,5%; energia 19%, gasolina 18%; cerveja e cigarro 29%, perfume 25%, refrigerante
  20%; na venda ao consumidor, 2 desses pontos vão ao fundo de pobreza.
- IPVA de 1,9% (era 3,5%) e 1% para caminhão, ônibus, locadora e GNV. Isentos: moto até 170 cc,
  veículo "com mais de vinte anos" e imposto abaixo de 1 UPF.
- ITCMD de 4% para qualquer herança ou doação.
- O órgão diz: servidor ativo paga 14% de tudo; aposentado, 14% acima de três salários mínimos.

**Provado:**
- Nenhum produto essencial paga mais que a alíquota geral (LC 194 respeitada).
- O § 9º mais o fundo sempre dá a alíquota do caput; em R$ 100 de cerveja, as cidades ficam com
  R$ 6,75 em vez de R$ 7,25.
- Vinho paga 19,5% e cerveja 29%; o cigarro tem duas alíquotas possíveis no mesmo parágrafo
  (R$ 0,95 de diferença em R$ 10).
- Degraus: moto de 171 cc paga R$ 285 e a de 170 cc nada; o ITCMD é proporcional (dividir a herança
  não muda nada).
- Com 14% único, quem ganha mais de R$ 21.245,97 paga menos que pagaria na União.
- 2025: pessoal em 42,46%; dívida líquida negativa, mas passivo atuarial de 2,6 vezes a receita;
  resultado primário R$ 8,09 bilhões pior que a meta.

**Nossa leitura:** o ITCMD de 4% para tudo não cumpre a progressividade da EC 132 e da LC 227. A
isenção do IPVA só "com mais de vinte anos" fica atrás da EC 137 ("20 anos ou mais"). O § 9º, VIII,
abre uma segunda alíquota para o cigarro que o legislador provavelmente não quis.

**Falta:** UPF/PR de 2026; lei da previdência de 2019 e Constituição do Estado no texto oficial (o
portal bloqueou); teto de gastos; Propag; desconto do IPVA de 2026.
