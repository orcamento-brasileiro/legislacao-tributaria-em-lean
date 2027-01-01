# Legislação tributária em Lean

As regras dos impostos do Brasil, e de para onde vai o dinheiro deles, escritas em [Lean 4](https://lean-lang.org),
uma linguagem em que o computador confere cada conta e cada afirmação.

Cada regra vem da lei em vigor, lida no texto oficial (Planalto, assembleias, secretarias de
Fazenda). Sobre cada regra há teoremas: afirmações que o Lean prova para todos os valores, não só
para alguns exemplos. Alguns exemplos:

- "de cada R$ 100 de imposto de renda, a Constituição manda exatamente R$ 50 para estados,
  cidades e fundos regionais";
- "no Simples, passar de faixa nunca aumenta o imposto sobre o que já se ganhava, até R$ 3,6
  milhões";
- "a herança no RJ cobra a alíquota sobre tudo, então herdar mais pode deixar menos".

São **1.508 teoremas**, sem `sorry` nem axioma novo.

Faz parte do [Orçamento Brasileiro](https://orcamentobrasileiro.com.br), que mostra de onde vem e
para onde vai o dinheiro público. Os estudos feitos com estas regras (onde estão os degraus, quanto
imposto cada família paga) ficam no
[projeto principal](https://github.com/orcamento-brasileiro/orcamento-brasileiro).

## Projetos de lei

A pasta `Legislacao` tem só a lei que vale hoje. Cada projeto de lei em andamento é um pull request
em rascunho, que um robô acompanha na Câmara e no Senado: troca a etiqueta de situação, anota as
votações e, quando o projeto vira lei, tira os trechos vetados e junta. Como funciona:
[propostas](propostas/README.md).

## O que já está escrito

**Constituição e dinheiro público**

| Módulo | O que tem |
|---|---|
| [Reparticao](Legislacao/Reparticao.lean) | quem fica com cada imposto (arts. 157 a 159 e 212-A): FPM, FPE, Fundeb |
| [Minimos](Legislacao/Minimos.lean) | os mínimos de saúde e educação e o limite de pessoal das prefeituras |
| [Pessoal](Legislacao/Pessoal.lean) | o limite de pessoal da LRF e as leituras possíveis da lei |
| [Repasses](Legislacao/Repasses.lean) | quem pode receber transferências mesmo estando irregular |
| [Camara](Legislacao/Camara.lean) | Câmaras de Vereadores: quantos, quanto ganham e quanto gastam |
| [CidadesReforma](Legislacao/CidadesReforma.lean) | a cota das cidades no ICMS e no IBS durante a transição |
| [Royalties](Legislacao/Royalties.lean) | royalties do petróleo e da mineração |
| [Loterias](Legislacao/Loterias.lean) | para onde vai cada real apostado |

**Impostos federais**

| Módulo | O que tem |
|---|---|
| [ImpostoRenda](Legislacao/ImpostoRenda.lean), [DeclaracaoAnual](Legislacao/DeclaracaoAnual.lean) | IR das pessoas em 2026, mês a mês e na declaração |
| [Dividendos](Legislacao/Dividendos.lean) | dividendos e o imposto mínimo (Lei 15.270/2025) |
| [Investimentos](Legislacao/Investimentos.lean) | aplicações, ações e venda de bens |
| [LucroEmpresas](Legislacao/LucroEmpresas.lean) | IRPJ e CSLL: lucro presumido e real |
| [Simples](Legislacao/Simples.lean) | o Simples Nacional e o fator r |
| [Inss](Legislacao/Inss.lean), [SistemaS](Legislacao/SistemaS.lean) | INSS sobre o trabalho, Sistema S e salário-educação |
| [PisCofins](Legislacao/PisCofins.lean), [Ipi](Legislacao/Ipi.lean) | PIS, Cofins e IPI |
| [Importacao](Legislacao/Importacao.lean), [Iof](Legislacao/Iof.lean) | imposto de importação e IOF |
| [Cide](Legislacao/Cide.lean), [TaxasFederais](Legislacao/TaxasFederais.lean), [Fiscalizacao](Legislacao/Fiscalizacao.lean) | Cide, tributos pequenos e taxas de fiscalização |
| [Rpps](Legislacao/Rpps.lean) | previdência dos servidores da União |

**Reforma tributária (EC 132/2023 e LC 214/2025)**

| Módulo | O que tem |
|---|---|
| [Reforma](Legislacao/Reforma.lean) | IBS e CBS: crédito, cobrança "por fora", transição e cashback |
| [AnexosLc214](Legislacao/AnexosLc214.lean) | o que paga zero, 40% ou 70% da alíquota |
| [Seletivo](Legislacao/Seletivo.lean) | o Imposto Seletivo |
| [Cbs2027](Legislacao/Cbs2027.lean) | a CBS de 2027 (Resolução do Senado 61/2026) e a água mineral, que passa a pagar a CBS cheia |
| [Vigencia](Legislacao/Vigencia.lean) | quando cada regra começa a valer ("o primeiro dia do quarto mês depois da publicação") |
| [RegimesCombustiveisSaude](Legislacao/RegimesCombustiveisSaude.lean), [RegimesFinanceiros](Legislacao/RegimesFinanceiros.lean), [RegimesImoveis](Legislacao/RegimesImoveis.lean), [RegimesServicos](Legislacao/RegimesServicos.lean) | os regimes específicos |

**Estados e cidades**

| Módulo | O que tem |
|---|---|
| [Icms](Legislacao/Icms.lean) | ICMS entre estados, DIFAL, guerra fiscal e substituição tributária |
| [Patrimonio](Legislacao/Patrimonio.lean) | ITR, ITCMD e IPVA pela Constituição |
| [Municipais](Legislacao/Municipais.lean) | ISS, IPTU, ITBI, taxas e iluminação |
| [Estados](Legislacao/Estados) | ICMS, IPVA, herança e doação, previdência, gasto e dívida dos 26 estados e do Distrito Federal, com as [notas](estados) de cada um |

## Como ler

Cada arquivo começa com o que a lei diz e de onde veio o texto. O protótipo separa três vozes:

- **a lei diz**: o que está escrito, com o artigo;
- **o órgão diz**: o que a Receita, a Fazenda ou o tribunal interpretam;
- **nossa leitura**: quando a lei deixa duas leituras, as duas aparecem e a escolha fica explícita.

As notas `notas-*.md` e `estados/*.md` contam, em português simples, o que foi lido e o que foi
provado.

## Como rodar

Precisa do [elan](https://github.com/leanprover/elan) (o instalador do Lean). A versão do Lean está
em `lean-toolchain`. Não usa Mathlib.

```bash
lake build
```

Para ver uma conta, abra um arquivo no VS Code com a extensão do Lean, ou rode um arquivo só:

```bash
lake env lean Legislacao/Simples.lean
```

## Usar em outro projeto

Num projeto Lean com `lakefile.toml`, acrescente:

```toml
[[require]]
name = "legislacao_tributaria"
git = "https://github.com/orcamento-brasileiro/legislacao-tributaria-em-lean"
rev = "main"
```

Depois rode `lake update legislacao_tributaria` e importe o que precisar, por exemplo
`import Legislacao.Simples` ou tudo de uma vez com `import Legislacao`. É assim que as análises
do Orçamento Brasileiro usam estas regras.

## Limites

- Escrever a regra em Lean não garante que a regra foi lida certo. O Lean confere as contas; quem
  confere a leitura da lei é gente. Achou um erro? Abra uma issue com o artigo da lei.
- Valores de 2026, salvo onde o arquivo diz outra coisa. Leis mudam: cada arquivo diz quando o
  texto foi lido.
- Não é parecer jurídico nem orientação para pagar imposto.

## Licença

Copyright (C) 2026 Orçamento Brasileiro.

O código deste repositório é software livre, sob a licença GNU Affero General Public License, versão 3
(AGPL-3.0; veja [LICENSE](LICENSE)). Você pode usar, estudar, mudar e distribuir. Se distribuir o
programa, ou puser no ar uma versão modificada (um site, por exemplo), tem que oferecer o código dela
sob a mesma licença. Isso vale também para o projeto que usa estas regras como biblioteca e é publicado.

Os textos oficiais das leis e dos projetos de lei, como os da pasta `propostas/`, não têm direito
autoral (Lei 9.610/1998, art. 8º, IV) e ficam fora da licença.

As versões publicadas antes desta mudança saíram sob a licença MIT e continuam sob ela.
