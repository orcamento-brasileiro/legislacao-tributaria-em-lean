<!-- Exemplo: a análise de impacto do PL 6.155/2026 (pull request #1), feita à mão em 16/12/2026. -->

## Quem paga, quem recebe e quanto

*As contas em reais usam as funções deste pull request e foram conferidas no Lean. Este texto não diz se o projeto é bom ou ruim: ele mostra quem paga, quanto, e para onde vai o dinheiro.*

### Quanto muda para pessoas e empresas de exemplo?

**A lei diz** (contas feitas com as funções deste pull request):

| Quem | Antes | Com o projeto |
|---|---|---|
| Quem põe R$ 100 mil numa LCA nova e ganha R$ 10 mil num ano | R$ 0 de imposto | **R$ 500** (`irTituloPl6155`) |
| A mesma pessoa, com uma LCA comprada até 31/12/2026 | R$ 0 | R$ 0, até vencer (art. 38) |
| A mesma pessoa, num CDB de um ano | R$ 1.750 | R$ 1.750 (não muda) |
| Banco com R$ 1 bilhão de lucro | R$ 200 milhões de CSLL | **R$ 250 milhões** (`aliquotaCsllPl6155`) |
| Plataforma de grande porte com R$ 1 bilhão de publicidade no Brasil | R$ 0 | **R$ 50 milhões** de CIDE-Digital (`cideDigital`) |
| Compra de R$ 100 num marketplace, com R$ 15 de comissão | R$ 0 | R$ 0,75, pagos pela plataforma (`pl6155_marketplace`) |
| Plataforma pequena (menos de € 750 milhões no mundo ou de R$ 100 milhões no Brasil) | R$ 0 | R$ 0 |
| Indústria com folha de R$ 100 mil (Sesi e Senai) | paga R$ 2.500 por mês | paga os mesmos R$ 2.500 (`pl6155_sesi`) |

### Quem paga mais, no país todo?

**LCI, LCA, CRI e CRA.**
- **O relator diz** (Dep. Claudio Cajado, parecer de 9/12/2026): as isenções desses títulos beneficiam "sobretudo investidores de maior renda".
- **Os dados mostram** (declarações de imposto de renda de 2024, Receita Federal, *Grandes Números do IRPF*). A declaração junta numa só linha a poupança e esses títulos: o que mostramos abaixo é a linha inteira. A poupança continua isenta com o projeto.
  - Os 61,8% de declarantes que ganham até 5 salários mínimos por mês (R$ 7.060 em 2024) recebem **R$ 6,50 de cada R$ 100** desses rendimentos.
  - O 1,1% que ganha mais de 60 salários mínimos (R$ 84.720 por mês) recebe **R$ 51,20 de cada R$ 100**.
  - Só as 45 mil pessoas que ganham mais de 320 salários mínimos (R$ 452 mil por mês), 0,1% dos declarantes, recebem **R$ 29 de cada R$ 100**.
  - Em média, quem ganha de 3 a 5 salários mínimos recebe R$ 467 por ano dessa linha. Se tudo fosse LCI nova, pagaria no máximo **R$ 23,35 por ano** com o projeto. Quem ganha mais de 320 salários mínimos recebe em média R$ 778 mil por ano, e pagaria no máximo **R$ 38.913**.
  - O imposto só vale para títulos comprados a partir de 2027. O efeito cresce aos poucos, conforme os títulos antigos vencem.

**Bancos.** A conta é paga pelo banco. Se ela chega a quem toma empréstimo (no juro) ou fica com os donos do banco (no lucro), os dados públicos não mostram.

**Plataformas digitais.** Pagam só os grupos de grande porte. Quantos são e quanto faturam no Brasil, nem o projeto nem o parecer dizem. Se o custo chega a quem anuncia ou a quem compra, os dados públicos também não mostram.

**Sistema S.** As empresas não pagam mais. Quem perde são as oito entidades (Sesi, Senai, Sesc, Senac, Sest, Senat, Senar e Sescoop): de cada R$ 1 bilhão que a Receita arrecada para uma delas, R$ 35 milhões passam a ficar com a Receita. O último número oficial que achamos é um estudo do Senado de 2023: as entidades do Sistema S previam cerca de R$ 30 bilhões por ano.

### Quanto dinheiro, e para onde vai?

**O órgão diz:** segundo o relator, com dados do Poder Executivo, o projeto aumenta a arrecadação da União em **R$ 18 bilhões em 2027** e **R$ 76,2 bilhões de 2027 a 2030**. A conta não vem separada por medida, e é do texto de 9/12/2026, antes das emendas do Senado.

**A lei diz** para onde vai cada parte:
- **Imposto de renda das LCI e LCA:** metade fica com a União. De cada R$ 100, R$ 21,50 vão aos estados (FPE), R$ 25,50 às prefeituras (FPM) e R$ 3 aos fundos regionais (Constituição, art. 159, I; `Reparticao`).
- **CSLL dos bancos:** fica toda com a União, para a Seguridade Social: saúde, previdência e assistência (Constituição, art. 195).
- **CIDE-Digital:** fica toda com a União. Durante 5 anos, vai para proteção de crianças na internet, proteção de dados, combate a golpes, saúde mental, digitalização do SUS e jornalismo (art. 13 do projeto). Ela não é dividida com estados e cidades: a Constituição só divide a CIDE dos combustíveis (art. 159, III).
- **Sistema S:** os R$ 3,50 a mais de cada R$ 100 vão para o Fundaf, o fundo da fiscalização da Receita (Lei 11.457, art. 3º, § 4º).

### O que isso faz com a meta, o limite de gasto e a dívida?

**A lei diz** (módulos `RegraFiscal` e `Divida`):
- A meta de resultado primário (a sobra antes dos juros) tem folga de 0,25% do PIB para cada lado (LRF, art. 4º, § 5º, IV). Receita a mais ajuda a cumprir a meta.
- O limite de gasto cresce 70% do que a receita cresceu acima da inflação (50% se a meta não foi cumprida), sempre entre 0,6% e 2,5% ao ano (LC 200, art. 5º; `crescimentoReal`).
- O que sobra a mais no primário é dívida a menos, real por real (`dividaSeguinte`, nossa conta).
- Depois de um déficit primário, nenhuma lei que dê benefício tributário pode ser promulgada até haver sobra (LC 200, art. 6º-A; `podeBeneficioTributario`). Este projeto tira uma isenção em vez de dar uma, então essa trava não o alcança.

**Os dados mostram** (Banco Central e Tesouro, os mesmos números da página "Regra fiscal" do Orçamento Brasileiro):
- **Meta:** o projeto de lei de diretrizes de 2027 pede uma sobra de R$ 73,2 bilhões. Os R$ 18 bilhões estimados pelo governo são R$ 24,60 de cada R$ 100 dessa meta.
- **Limite:** no cálculo dos limites de 2025 e de 2027, a receita cresceu 5,78% e 5,36% acima da inflação, e o gasto ficou no teto de 2,5%. Enquanto a receita crescer mais de 3,57%, o limite fica no teto (conferido no Lean para qualquer receita acima de 5,36%). Ou seja: os R$ 18 bilhões não aumentam o que o governo pode gastar dentro do limite, e vão para o resultado.
- **A trava dos benefícios:** o Banco Central apurou déficit primário em 2024 (R$ 45,4 bilhões) e em 2025 (R$ 58,7 bilhões). **Nossa leitura** (não é fato): a trava do art. 6º-A está ligada, e só desliga com um ano de sobra.

### O projeto diz como cobre o custo?

Este projeto aumenta a arrecadação, então não precisa mostrar compensação (Lei de Responsabilidade Fiscal, art. 14, que vale para quem reduz imposto). O Capítulo II, que muda o tratamento dos créditos dos bancos com calotes, também tem efeito no caixa. **O autor diz** que ele "não constitui benefício fiscal". Não há conta pública do efeito dele.

### O que ficou de fora desta análise

- o Capítulo II (créditos dos bancos);
- o Capítulo IV (Imposto Seletivo de 2027, que repete a MP 1.399 e já está em `Seletivo`);
- os 5% dentro dos fundos imobiliários e do Fiagro (art. 36, parágrafo único);
- o art. 39 (créditos de PIS e Cofins das bebidas frias).

**Fontes:**
- [parecer do relator, 9/12/2026](https://www.camara.leg.br/proposicoesWeb/prop_mostrarintegra?codteor=3213713);
- [projeto original, com a justificação](https://www.camara.leg.br/proposicoesWeb/prop_mostrarintegra?codteor=3211371);
- [Grandes Números do IRPF](https://www.gov.br/receitafederal/pt-br/centrais-de-conteudo/publicacoes/estudos), ano 2024, a mesma base da análise "O sistema de impostos favorece alguma classe social?" do Orçamento Brasileiro;
- [estudo do Senado sobre o Sistema S](https://www12.senado.leg.br/orcamento/documentos/estudos/tipos-de-estudos/orcamento-em-discussao/oed-51.pdf).
