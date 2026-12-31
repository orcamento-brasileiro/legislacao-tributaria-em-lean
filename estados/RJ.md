# Rio de Janeiro: regras fiscais em Lean

Módulo: [Legislacao/Estados/RJ.lean](../Legislacao/Estados/RJ.lean). 25 teoremas, sem `sorry` nem
`axiom`. Importa [SP.lean](../Legislacao/Estados/SP.lean) para comparar os dois estados (rode
`lake build Legislacao.Estados.SP` antes de `lake env lean Legislacao/Estados/RJ.lean`). Feito em
15/12/2026.

## Leis lidas (texto oficial)

Base de leis da Alerj (`alerjln1.alerj.rj.gov.br/contlei.nsf`; o endereço antigo `alerj1` não
existe mais). A busca funciona sem o parâmetro `Count`. O riscado (`<s>`) foi descartado.

| Assunto | Lei | Link |
|---|---|---|
| ICMS, alíquotas | Lei 2.657/1996, art. 14 | [Alerj](http://alerjln1.alerj.rj.gov.br/contlei.nsf/c8aa0900025feef6032564ec0060dfff/01cc04eee53b3b30032564fb005c2ddf?OpenDocument) |
| ICMS geral 20% | Lei 10.253/2023 | [Alerj](http://alerjln1.alerj.rj.gov.br/contlei.nsf/c8aa0900025feef6032564ec0060dfff/5a2b93539750627e03258a92006d85c6?OpenDocument) |
| Fundo de pobreza (FECP) | LC 210/2023 e LC 217/2023 | [LC 210](http://alerjln1.alerj.rj.gov.br/contlei.nsf/a99e317a9cfec383032568620071f5d2/1769d26d18823fea03258a5300625f7f?OpenDocument), [LC 217](http://alerjln1.alerj.rj.gov.br/contlei.nsf/a99e317a9cfec383032568620071f5d2/20acc9033e1d825203258b3900795b55?OpenDocument) |
| FECP antigo (revogado) | Lei 4.056/2002 | [Alerj](http://alerjln1.alerj.rj.gov.br/contlei.nsf/c8aa0900025feef6032564ec0060dfff/554072cab7530f9683256ca00048d4dd?OpenDocument) |
| IPVA | Lei 2.877/1997, arts. 5º e 10 | [Alerj](http://alerjln1.alerj.rj.gov.br/contlei.nsf/c8aa0900025feef6032564ec0060dfff/fa1a422b516211130325657a0064293f?OpenDocument) |
| ITD (herança e doação) | Lei 7.174/2015, arts. 8º e 26 | [Alerj](http://alerjln1.alerj.rj.gov.br/contlei.nsf/c8aa0900025feef6032564ec0060dfff/38c6d405dd5c89fd83257f1f006deb65?OpenDocument) |
| Rioprevidência | Lei 3.189/1999 | [Alerj](http://alerjln1.alerj.rj.gov.br/contlei.nsf/c8aa0900025feef6032564ec0060dfff/f1051b4b5f2b485f0325680900665684?OpenDocument) |
| Contribuição 14% | LC 195/2021, arts. 10 a 12 | [Alerj](http://alerjln1.alerj.rj.gov.br/contlei.nsf/a99e317a9cfec383032568620071f5d2/8284872118cb8a690325877a0060587e?OpenDocument) |
| Educação 35% (suspenso) | Constituição do Estado, art. 314 e nota da ADI 4102 | cópia da Alerj em [ctresb/leis](https://github.com/ctresb/leis/tree/main/estaduais/RJ/constituicao/1989) |
| UFIR-RJ 2026 (R$ 4,9604) | Resolução Sefaz 849/2025 | [Sefaz-RJ](https://portal.fazenda.rj.gov.br/pagamentos/ufir-rj/) (bloqueia o nosso IP; valor visto pela busca) |
| Propag | LC 212/2025, art. 5º | [Planalto](https://www.planalto.gov.br/ccivil_03/leis/lcp/Lcp212.htm) |
| Dados de 2025 | RGF 3º quadrimestre (Anexos 1 e 2, Executivo); RREO 6º bimestre (Anexo 14) | [API do Siconfi](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf) |

Federais: CTN art. 18-A (LC 194/2022), ADCT art. 82, § 1º, EC 42/2003 art. 4º, EC 67/2010
art. 1º (Planalto; o ADCT pela cópia em ctresb/leis), LRF e Resolução do Senado 40/2001.

## A lei diz

- **ICMS:** 20% geral desde março de 2024 (antes 18%). No texto do art. 14: energia 18% até
  300 kWh, 27% até 450 kWh e 28% acima; comunicação 28%; gasolina 32%; álcool 30%; cerveja 18%;
  cachaça 17%; outras bebidas, perfume e armas 37%; cigarro 35%; diesel 12%.
- **FECP:** mais 2 pontos sobre quase tudo (fora cesta básica, remédios, material escolar, gás de
  cozinha, energia até 300 kWh, diesel, microempresa) e mais 2, até 2031, sobre energia acima de
  300 kWh e telecomunicação. Não vai para as cidades.
- **IPVA:** 4% carro, 3% utilitário, 2% moto, ônibus e carro só a álcool, 1,5% gás ou híbrido,
  1% caminhão, 0,5% elétrico e 0,5% carro de locadora com até 3 anos e frota de 20 ou mais;
  isento "com mais de 15 anos".
- **ITD:** de 4% a 8% conforme o valor, mas a alíquota vale sobre **tudo**, "considerando-se a
  totalidade dos bens e direitos transmitidos". Isentos: herança até 13 mil UFIR (R$ 64.485,20),
  doação em dinheiro até 11.250 UFIR por ano (R$ 55.804,50), imóveis residenciais herdados até
  60 mil UFIR (R$ 297.624).
- **Previdência:** 14% reto do servidor; aposentado e pensionista só acima do teto do INSS; o
  Estado paga 28% (plano financeiro) ou 22% (plano previdenciário).
- **Gasto:** a Constituição do Estado pedia 35% em educação, mas o STF suspendeu o artigo; valem
  os 25% e os 12% de saúde federais.

## Provado

- Gasolina, álcool e telecomunicação estão, no texto da lei, acima dos 20% gerais, o que o CTN
  proíbe. Com o FECP, a lei dá 34% na gasolina e 32% no telefone.
- O FECP de telefone e energia (4 pontos) passa do "até dois pontos" do ADCT. O STF decidiu que ele
  acaba em 31/12/2026 ([STF, 4/3/2026](https://noticias.stf.jus.br/postsnoticias/stf-valida-cobranca-extra-de-icms-sobre-telecomunicacao-e-energia-no-rj-e-na-pb-ate-2022/)): numa conta de telefone de R$ 100, R$ 4 em 2026 e nada em 2027.
- **Degrau da energia:** a conta de 300 kWh paga R$ 52,68 de ICMS (tarifa de exemplo de
  R$ 0,80); a de 301 kWh pagaria R$ 108,19 pelo texto da lei e R$ 67,92 com o limite do CTN. A partir
  de 2027, sem o fundo, paga R$ 60,20.
- **Degrau do IPVA:** o mesmo carro de R$ 100 mil paga R$ 4.000 numa locadora com 19 carros e
  R$ 500 numa com 20. Elétrico de R$ 200 mil: R$ 1.000 no RJ, R$ 8.000 em SP. Carro de 16 anos
  não paga no RJ; em SP paga até os 20.
- **Degraus do ITD:** R$ 1 a mais numa herança de R$ 1.984.160 custa R$ 19.841,68; em todos os
  cinco limites o real a mais custa mais de R$ 1.700. Herança de R$ 64.485,20 não paga; com
  R$ 1 a mais, paga R$ 2.579,45.
- **Quinhão:** uma herança de R$ 4 milhões paga R$ 320 mil com um herdeiro ou com quatro. Por
  faixas e por quinhão, como a CF e a LC 227 pedem, pagaria R$ 271.140,06 com um e R$ 183.451,44
  com quatro. Por faixas, a tabela do RJ nunca passa de 8% (provado para qualquer valor).
- **O servidor do RJ paga menos que o da União a partir de R$ 21.300** (para todo salário). No
  teto, R$ 6.491,27 contra R$ 7.552,71. Com R$ 3 mil paga mais: R$ 420 contra R$ 248,60. Isso não
  descumpre a EC 103: para quem tem déficit, alíquota única de 14% basta ([Portaria MTP 1.467/2022](https://www.gov.br/previdencia/pt-br/assuntos/rpps/legislacao-dos-rpps/portarias), art. 11).
- A parte do Estado (28% ou 22%) fica entre uma e duas vezes a do servidor, como a lei federal
  manda.
- **2025:** pessoal do Executivo em 45,7% da receita, em alerta (acima de 44,1%); dívida em
  2,17 vezes a receita, acima do limite de 2 do Senado em R$ 17,3 bi; saúde 14,71% e educação
  26,87%, acima dos mínimos federais. Pelo texto estadual de 35%, faltariam 8,13 pontos.
- Propag: numa dívida de R$ 200 bi, cada ponto de juro real são R$ 2 bi por ano; perder o
  desconto (de 0% para 4%) custa R$ 8 bi no primeiro ano.

## Nossa leitura

- O art. 14 da Lei 2.657 ainda mostra as alíquotas de 2016 para energia, comunicação e
  combustíveis. Pelo CTN art. 18-A elas não valem acima da geral. Lemos o limite da energia como 22%
  (20% mais o FECP geral) até 2026, ou 24% se contar os 4 pontos que o STF deixou cobrar até lá, e
  20% a partir de 2027. O que o estado cobra de
  fato está no regulamento e nas resoluções da Sefaz-RJ, que não conseguimos abrir.
- O FECP: a Constituição deixa até 2 pontos sobre supérfluos; o RJ cobra 2 sobre quase tudo
  e 4 sobre energia e telefone. A EC 42/2003 deixou valer os adicionais anteriores a ela e a
  EC 67/2010 prorrogou "o prazo de vigência do Fundo" por tempo indeterminado. O CTN (2022) diz que
  energia e telefone não são supérfluos.
- **O STF decidiu** (ADIs 7077, 7634 e 7716, 4/3/2026, por unanimidade): em energia e telefone, o
  adicional ficou inconstitucional com a LC 194/2022, mas pode ser cobrado até 31/12/2026, sem
  devolução. Lemos as notícias do STF e do MPF, não o acórdão.
- O ITD do RJ é progressivo, mas pela alíquota única sobre o monte inteiro, o que cria degraus e
  ignora o quinhão. A LC 227/2026 (art. 156) manda faixas "naquilo que exceder"; a lei do RJ
  ainda não foi adaptada.
- Dois números que não batem com o extenso: art. 26, I do ITD, "4,0% (quatro e meio por cento)";
  art. 12, II da LC 195, "22% (vinte e um por cento)". Usamos o número.
- A dívida acima de 2 vezes a receita: o RJ esteve no Regime de Recuperação Fiscal (LC 159), que
  suspende as punições; o governo federal anunciou em 2026 a troca pelo Propag. Não lemos o termo
  de adesão nem a homologação da saída.

## Falta (não conferido)

- O portal da Sefaz-RJ bloqueia o nosso endereço de rede: regulamento do ICMS, resoluções e a
  tabela de alíquotas praticada. A UFIR-RJ de 2026 veio do resumo da busca.
- O que o RJ cobra hoje na gasolina e no diesel (valor por litro, convênios do Confaz).
- Benefícios fiscais do RJ (há dezenas de regimes setoriais por lei, como atacadista e joalheria).
- Os termos do Propag (metas, investimentos, aporte) e o fim do RRF.
- Os outros Poderes e o limite global de 60%; o teto de gastos do RRF.
- A contribuição dos militares (Lei 9.537/2021, sistema próprio).

---

## Para colar no README

### 31. Rio de Janeiro: ICMS e fundo de pobreza, IPVA, ITD, previdência, gasto e dívida ([Legislacao/Estados/RJ.lean](Legislacao/Estados/RJ.lean); detalhes em [estados/RJ.md](estados/RJ.md))

Lidos em 15/12/2026 na Alerj: Lei 2.657/1996 (ICMS), LC 210/2023 (FECP), Lei 2.877/1997 (IPVA),
Lei 7.174/2015 (ITD), LC 195/2021 (Rioprevidência); LC 212/2025 (Propag) no Planalto. Dados de 2025
do Siconfi. 25 teoremas, sem `sorry`.

**A lei diz:**
- ICMS de 20% mais 2 pontos do fundo de pobreza sobre quase tudo; energia acima de 300 kWh e
  telefone levam 4 pontos de fundo. O texto ainda traz gasolina 32%, telefone 28% e energia até
  28%.
- IPVA de 4% no carro, 0,5% no elétrico e no carro de locadora com frota de 20 ou mais; isento
  com mais de 15 anos. ITD de 4% a 8%, a alíquota da faixa sobre a herança inteira.
- Servidor paga 14% reto; o Estado, 28% ou 22%. Aposentado, só acima do teto do INSS.

**Provado:**
- Gasolina, álcool e telefone, no texto da lei, acima dos 20% que o CTN permite; o fundo de 4
  pontos sobre telefone e energia passa do "até 2" da Constituição, e o STF manda parar de cobrá-lo
  depois de 31/12/2026.
- Degraus: 1 kWh a mais (300 → 301) leva o ICMS de R$ 52,68 para R$ 67,92 (ou R$ 108,19 pelo
  texto); um carro a mais na frota (19 → 20) baixa o IPVA de R$ 4.000 para R$ 500; R$ 1 a mais
  numa herança de R$ 1,98 milhão custa R$ 19.841,68.
- Herança de R$ 4 milhões paga R$ 320 mil com um ou com quatro herdeiros; por quinhão e por
  faixas, pagaria R$ 183 mil com quatro.
- O servidor do RJ paga menos que o da União a partir de R$ 21.300 (R$ 1.061 a menos no teto).
- Em 2025: pessoal 45,7% (alerta), dívida 2,17 vezes a receita (acima do limite de 2, em
  R$ 17,3 bi), saúde 14,7%, educação 26,9%.

**Nossa leitura:** a lei do RJ não foi atualizada depois da LC 194 (combustível, energia e
telefone) nem depois da EC 132 (ITD por quinhão e por faixas). A dívida acima do limite fica sem
punição enquanto vale o regime de recuperação, trocado pelo Propag em 2026. Dois números da lei
não batem com o extenso ("4,0% (quatro e meio por cento)" e "22% (vinte e um por cento)").

**Falta:** o regulamento e a tabela praticada pela Sefaz-RJ (o portal bloqueia o acesso), os
benefícios setoriais, os termos do Propag, os outros Poderes e os militares.
