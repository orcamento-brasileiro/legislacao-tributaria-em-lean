# Goiás em Lean: notas

Módulo: [Legislacao/Estados/GO.lean](../Legislacao/Estados/GO.lean) (namespace `Estados.GO`; importa
`Estados.SC` para as comparações e a estrutura dos números da LRF), 37 teoremas, sem `sorry` nem
`axiom`. Conferido com `lake env lean Legislacao/Estados/GO.lean` em 15/12/2026. Teste de sanidade:
numa cópia, dizer que o imóvel de R$ 60.001 não paga ITCD faz o `native_decide` recusar.

## Leis lidas (15/12/2026)

| Assunto | Texto | Onde |
|---|---|---|
| ICMS, IPVA e ITCD | Código Tributário do Estado (Lei 11.651/1991), arts. 27, 78, 79, 93 e 94 | [Secretaria da Economia, texto consolidado](https://appasp.economia.go.gov.br/legislacao/arquivos/cte/CTE.htm) |
| Produtos a 25% | Anexo I do CTE | [Anexo I](https://appasp.economia.go.gov.br/legislacao/arquivos/Cte/Anexos/ANEXO_01_Aliquota_de_25.htm) |
| Adicional de 2% (Protege) | Anexo VII do CTE | [Anexo VII](https://appasp.economia.go.gov.br/legislacao/arquivos/Cte/Anexos/ANEXO_07_Adicional_dois_por_cento_operacao_interna.htm) |
| Previdência | LC 161/2020, art. 18 (compilado até a LC 214/2026) | [Casa Civil](https://legisla.casacivil.go.gov.br/api/v2/pesquisa/legislacoes/103671/pdf) |
| Recuperação Fiscal | LC 159/2017, arts. 2º, 3º e 9º (redação da LC 178/2021) | [Planalto](https://www.planalto.gov.br/ccivil_03/leis/lcp/lcp159.htm) |
| Propag | LC 212/2025, arts. 5º e 7º | [Planalto](https://www.planalto.gov.br/ccivil_03/leis/lcp/lcp212.htm) |
| Teto do Propag | Nota Técnica STN 2437/2026 | [no site de Goiás](https://goias.gov.br/economia/wp-content/uploads/sites/45/2026/06/12_Nota-Tecnica-no-2437-2026-STN-Apuracao-do-teto-de-despesas.pdf) |
| Entrada no Propag | notícias oficiais da Secretaria da Economia | [24/12/2025](https://goias.gov.br/economia/goias-passa-a-operar-sob-novas-regras-de-pagamento-da-divida-com-a-uniao/), [21/1/2026](https://goias.gov.br/goias-da-inicio-ao-pagamento-da-divida-com-uniao-pelas-regras-do-propag/), [página do Propag](https://goias.gov.br/economia/programa-de-pleno-pagamento-de-dividas-dos-estados-propag/) |
| Números de 2025 | RGF Anexos 1 e 2, RREO Anexo 14 | [API do Siconfi](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf) |

**Sobre o texto revogado:** o código de Goiás não usa risco. O texto antigo fica no mesmo arquivo,
em itálico, com as classes `TextoRevo`, `NovaRedRev`, `NotaRev` e `NotaVigência`. Tiramos essas
classes antes de ler (324 mil caracteres de texto antigo). Sem isso, o art. 27 aparece três vezes,
com 17% e com 19%. No PDF da LC 161, o texto antigo do § 2º do art. 18 vem logo depois do novo,
sem marca no texto extraído; ficamos com o que vem antes da nota "Redação dada pela LC 168".

## O que o módulo diz

### ICMS

- **A lei diz:** 19% em geral desde abril de 2024; 25% para bebida alcoólica, cerveja, fumo,
  armas e iates (Anexo I); mais 2 pontos do Protege Goiás para gasolina, bebidas, refrigerante,
  cigarro, perfume, cosméticos, joias, armas e iates (Anexo VII); 12% na cesta básica; 7% no
  insumo agropecuário; 12% para outro estado. Em 2026, por litro: gasolina R$ 1,57, diesel R$ 1,17,
  gás de cozinha R$ 1,47 por quilo.
- **Provado:** cerveja e cigarro pagam 27%, perfume 21%; Goiás cobra 2 pontos a mais que SC no geral
  e na cerveja; energia e telecom, que o texto antigo taxava a até 27%, hoje pagam a geral.
- **Nossa leitura:**
  - **o adicional da gasolina não tem onde incidir:** a lei soma 2 pontos à alíquota da gasolina,
    mas a gasolina paga R$ 1,57 por litro, qualquer que seja o preço (provado: 50 litros pagam
    R$ 78,50 a R$ 5 ou a R$ 7 o litro). Não vimos o que a Secretaria cobra;
  - o código ainda traz **13% "nas exportações"** (art. 27, VI), que a Constituição isenta desde
    2003 (art. 155, § 2º, X, a), e os 23% do etanol (art. 27, IX), que a nota da própria
    Secretaria diz valer 14,17% desde 2022. Texto morto que continua no código.

### IPVA

- **A lei diz:** 1,25% ônibus e caminhão; 3% moto e carro até 100 cv; 3,45% utilitário; 3,75% carro
  acima de 100 cv, avião e barco. Isentos: 15 anos ou mais; moto até 150 cm³ com 6 anos ou mais
  (desde 2026); carro novo no ano da compra **se comprado em loja de Goiás**; táxi, pessoa com
  deficiência, pessoa em tratamento de câncer (carro até R$ 70 mil) e outros.
- **Provado:**
  - **degrau da potência:** carro de R$ 100 mil paga R$ 3.000 com 100 cv e R$ 3.750 com 101 cv;
  - **degrau dos 15 anos:** carro de R$ 25 mil paga R$ 750 com 14 anos e nada com 15;
  - **o carro novo de fora paga:** o mesmo carro novo de R$ 100 mil paga zero comprado em Goiás e
    R$ 3.750 comprado em Brasília;
  - carro de R$ 100 mil: R$ 3.750 em Goiás, R$ 2 mil em SC, R$ 4 mil em SP; barco de R$ 500 mil:
    R$ 18.750 em Goiás, zero em SC.
- **Nossa leitura:** a isenção do carro novo só para quem compra no estado parece bater de frente
  com o art. 152 da Constituição ("diferença tributária entre bens ... em razão de sua procedência").
  Não vimos decisão sobre ela.

### ITCD

- **A lei diz:** 2% até R$ 25 mil, 4% até R$ 200 mil, 6% até R$ 600 mil e 8% acima, por faixas,
  desde 2016. Isentos: quem recebe até R$ 20 mil (somando 2 anos) e quem recebe imóvel até R$ 60 mil
  sem ter outro.
- **Provado:** Goiás é progressivo desde antes da EC 132 e nunca passa de 8%; herança de R$ 1
  milhão paga R$ 63.500 (SC R$ 65.600, SP R$ 40 mil); **degraus**: R$ 20.001 paga R$ 400,02 e
  R$ 20.000 não paga; imóvel de R$ 60.001 paga R$ 1.900,04 e o de R$ 60.000 não paga.
- **Nossa leitura:** o código só soma as doações de 2 anos para a isenção de R$ 20 mil. Não vimos
  regra que some as doações para a tabela, como a LC 227 (art. 155) pede.

### Previdência dos servidores

- **A lei diz:** 14,25% sobre o salário (quem entrou a partir de 7/7/2017 ou optou, só até o teto
  do INSS); o estado paga 28,5% pelos antigos e 14,25% pelos novos. Enquanto houver déficit,
  aposentado e pensionista pagam 14,25% sobre o que passa do maior entre R$ 3.000 e um salário
  mínimo.
- **Provado:** aposentado de R$ 6 mil paga R$ 427,50 em Goiás, R$ 159,18 em SC e nada na União;
  Goiás fica acima do piso de 14% da EC 103; contra a tabela da União, empata em R$ 23.606,64
  (abaixo disso o servidor de Goiás paga mais, acima paga menos); a parte do estado cabe na regra de
  1 a 2 vezes.
- **Nossa leitura:** o limite do aposentado é fixo em R$ 3.000, sem correção. O RRF exigia "no que
  couber" as regras de previdência da União (LC 159, art. 2º, § 1º, II); Goiás usa alíquota única,
  não a tabela por faixas da União.

### Recuperação Fiscal (2021–2025) e Propag (desde 24/12/2025)

- **A lei diz (RRF):** entra quem tem dívida maior que a receita, despesa corrente acima de 95% ou
  pessoal de pelo menos 60% da receita, e mais obrigações que caixa. No 1º ano o estado não paga a
  União; depois paga pelo menos 11,11 pontos a mais por ano; o regime dura até 9 anos.
- **Provado (RRF):**
  - **a porta do pessoal é o limite da LRF:** pelo critério do pessoal, só entra quem já está nos
    60% da LRF ou acima;
  - nos 9 anos, a regra mínima faz o estado pagar só 44,4% das parcelas; no 9º ano, 88,88%;
  - **a conta não fecha no centésimo:** 9 aumentos de 11,11 pontos dão 99,99%, não 100%.
- **A lei diz (Propag):** dívida corrigida pelo IPCA mais 0%, 1% ou 2% de juros, conforme quanto o
  estado abate com bens (20%, 10% ou nada) e quanto põe por ano num fundo de todos os estados e em
  investimento no próprio estado; quem falhar paga 4%. Teto de gastos: inflação mais 0%, 50% ou 70%
  do crescimento real da receita.
- **Provado (Propag):**
  - **o esforço só depende do abatimento:** somando juros, fundo e investimento, todo caminho custa
    2% do saldo por ano a quem abateu 20%, 3% a quem abateu 10% e 4% a quem não abateu. Os caminhos
    só mudam para onde vai o dinheiro (União, fundo ou obra no estado);
  - **degrau:** abater 19,99% em vez de 20% custa 1 ponto do saldo por ano: em R$ 20,87 bilhões,
    R$ 208,7 milhões;
  - a despesa pode crescer no máximo 70% do crescimento real da receita;
  - Goiás teve resultado primário de −R$ 4,45 bilhões em 2025: fator de 50% para o ano seguinte
    (SC, positivo, teria 70%);
  - **o ano-base é escolha do estado** (2021 a 2024, pela nota do Tesouro), e base maior dá teto
    maior para sempre.
- **O órgão diz:** Goiás entrou no RRF em 22/9/2021 e no Propag em 24/12/2025, com juros reais de
  0% e 360 meses; em 2026 pagaria R$ 1,46 bilhão de dívida, R$ 590 milhões menos que no RRF. Uma
  notícia fala em saldo de R$ 20,27 bilhões (posição de outubro de 2025) e outra em R$ 20,87
  bilhões refinanciados: os dois números são do governo.

### Gasto e dívida (2025)

- **Os dados mostram (Siconfi):** pessoal do Executivo R$ 18,12 bi de R$ 45,36 bi (40,0%); dívida
  líquida R$ 15,18 bi (33,5% da receita, contra 24,3% no fim de 2024, porque as deduções caíram de
  R$ 17,3 bi para R$ 13,2 bi); saúde 15,36%; educação 25,71%.
- **Provado:** Goiás cumpre os quatro limites em 2025; a educação passa o mínimo por 0,71 ponto.
- **O órgão diz:** o relatório de Goiás usa 48,6% como limite do Executivo, não os 49% da LRF.
  Mesmo pelo limite menor, o pessoal fica abaixo do alerta (43,7%).

## O que não foi conferido

- A emenda à Constituição de Goiás que trocou o teto do RRF pelo do Propag (o "Marco Fiscal da
  Sustentabilidade", ADCT art. 41) e a lei que divide o teto entre os Poderes: só vimos notícias.
- Qual caminho do Propag Goiás escolheu (o governo diz juros de 0%, o que pede abater 10% ou 20% ou
  pôr 2% ao ano no fundo e mais 2% em investimento).
- Por que o limite do Executivo é 48,6% e não 49%.
- O que a Secretaria cobra de adicional na gasolina; o regulamento do ICMS (decreto 4.852/1997) e os
  benefícios (Produzir, Fomentar, crédito outorgado).
- Se o Anexo I ainda inclui refrigerante a 25% (o texto mistura vigências); tratamos refrigerante
  como geral mais 2.
- Os números de 2025 são os declarados pelo estado.

---

## Para colar no README

### 30b. Goiás ([Legislacao/Estados/GO.lean](Legislacao/Estados/GO.lean); detalhes em [estados/GO.md](estados/GO.md))

Lidos em 15/12/2026: Código Tributário de Goiás (ICMS, IPVA, ITCD) no site da Secretaria da
Economia; LC 161/2020 (previdência) na Casa Civil; LC 159/2017 (Recuperação Fiscal) e LC 212/2025
(Propag) no Planalto; nota técnica do Tesouro sobre o teto do Propag; RGF e RREO de 2025 no Siconfi.
37 teoremas, sem `sorry`.

**A lei diz:**
- ICMS de 19% (SC cobra 17%); cerveja e cigarro 27% (25% mais 2 do fundo Protege); perfume e joias
  21%; cesta básica 12%. Gasolina paga R$ 1,57 por litro.
- IPVA de 3% para carro até 100 cv e 3,75% acima disso; isento com 15 anos.
- ITCD por faixas, de 2% a 8%, desde 2016.
- O servidor paga 14,25%; o aposentado paga sobre o que passa de R$ 3.000.
- Goiás esteve no Regime de Recuperação Fiscal de 2021 a 2025 e entrou no Propag em 24/12/2025.

**Provado:**
- **Degraus:** carro de 101 cv paga R$ 750 a mais que o de 100 cv (R$ 100 mil); carro de 14 anos
  paga R$ 750 e o de 15 não paga (R$ 25 mil); quem herda R$ 20.001 paga R$ 400,02; imóvel de
  R$ 60.001 paga R$ 1.900,04 e o de R$ 60.000 não paga.
- Carro novo comprado em Goiás não paga IPVA no primeiro ano; o mesmo carro comprado em Brasília
  paga R$ 3.750.
- No Propag, somando juros, aporte ao fundo e investimento, o esforço anual só depende de quanto o
  estado abateu da dívida (2%, 3% ou 4% do saldo). Abater 19,99% em vez de 20% custa R$ 208,7 milhões
  por ano na dívida de Goiás.
- Na Recuperação Fiscal, só entra pelo critério do pessoal quem já está no limite da LRF. Nos 9
  anos, o estado paga 44,4% das parcelas, e a escada de 11,11 pontos chega a 99,99%, não a 100%.
- Em 2025 Goiás cumpriu os limites: pessoal do Executivo 40% da receita, dívida líquida 33,5%,
  saúde 15,4%, educação 25,7% (0,7 ponto acima do mínimo). O resultado primário foi de −R$ 4,45
  bilhões.

**Nossa leitura:**
- O adicional de 2 pontos na gasolina não tem onde incidir: a gasolina paga valor por litro.
- A isenção do carro novo só para quem compra em Goiás parece contrariar o art. 152 da
  Constituição, que proíbe tratar diferente um bem por causa de onde ele vem.
- O código ainda cobra 13% "nas exportações", que a Constituição isenta desde 2003.

**Falta:** o texto da emenda estadual que mudou o teto de gastos; qual caminho do Propag Goiás
escolheu; por que o limite do Executivo é 48,6%.
