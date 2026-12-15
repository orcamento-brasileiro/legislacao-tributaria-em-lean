# Projetos de lei

A pasta `Legislacao` tem só a lei que vale hoje. Um projeto de lei entra aqui como um **pull request
em rascunho**, que muda o Lean como o projeto mudaria a lei. Enquanto ele não vira lei, o pull
request fica aberto.

| No GitHub | Na lei |
|---|---|
| pull request aberto | o projeto em votação |
| etiqueta | em que pé ele está: na Câmara, no Senado, esperando o presidente, virou lei, arquivado |
| comentário do robô | cada votação, com o placar |
| juntar o pull request | o presidente assinou e a lei saiu no Diário Oficial |
| blocos tirados antes de juntar | os vetos do presidente |
| pull request fechado sem juntar | projeto rejeitado ou arquivado |

## O robô

Três vezes por dia, o robô (`.github/robo/robo.py`) olha cada pull request com a etiqueta
`proposta`:

1. pergunta à Câmara e ao Senado em que pé está o projeto e troca a etiqueta;
2. escreve no pull request cada votação nova, com o placar;
3. quando o projeto vira lei, baixa o texto publicado no Diário Oficial (pela cópia do Senado; o
   Planalto fica de reserva) e compara com o texto que foi ao presidente, dispositivo por
   dispositivo (artigo, parágrafo, inciso, alínea).

Depois da comparação, ele segue um de dois caminhos:

- **Os dispositivos de que o Lean depende estão iguais ou foram vetados.** Ele tira os blocos
  vetados, preenche a data de publicação, roda o Lean e, se tudo passar, junta o pull request.
- **Algum desses dispositivos mudou.** Ele não mexe em nada. Põe a etiqueta "precisa de revisão" e
  diz no pull request o que mudou.

Depois de juntar, ele continua olhando a lei. Se o Congresso derrubar um veto, ele abre um aviso com
o bloco que tinha saído.

O robô não usa inteligência artificial: só compara textos e tira pedaços marcados. Quem escreve o
Lean de cada projeto é uma pessoa, uma vez, lendo o texto oficial.

## O radar

São centenas de projetos sobre imposto, e a maioria nunca é votada. Por isso o robô não acompanha
todos: ele olha as votações do plenário da Câmara e o que o Senado aprovou (no plenário ou numa
comissão que decide sozinha). Quando um projeto sobre imposto aparece ali e ainda não tem pull
request, ele abre um aviso (issue) com a etiqueta `radar`, dizendo o que aconteceu e onde ver.

Quem lê o aviso decide: se valer a pena, escreve o Lean e abre o pull request do projeto; se não,
fecha o aviso. Se o projeto andar de novo, o aviso reabre com a novidade. Projetos que já estão no
Lean de outro jeito ficam em `radar-ignorar.txt`.

Todo aviso novo do radar já sai com a etiqueta `escrever`: o escritor de Lean lê o texto oficial e
abre o pull request em rascunho sozinho (veja `.github/escritor/README.md`). Num aviso antigo, basta
pôr a etiqueta à mão.

O radar escolhe pelo resumo do projeto (ementa) e pelas palavras-chave da Câmara. Às vezes avisa de
um projeto que só toca em imposto de passagem; é só fechar.

## Ligado o tempo todo

O GitHub desliga os robôs agendados de um repositório público que passa 60 dias sem mudança. Para
isso não acontecer, se a versão principal ficar 50 dias parada, o robô faz nela um commit vazio.

## Como um projeto entra

Uma pasta `propostas/<nome>/` com:

- `proposta.json`: o número do projeto na Câmara e no Senado, a ementa, o arquivo Lean e se o robô
  pode juntar sozinho (`juntarSozinho`);
- `autografo.txt`: o texto que foi à sanção, tirado do PDF oficial.

E o arquivo Lean, com três tipos de marca:

```lean
def situacao : String := "projeto: enviado à sanção em 11/12/2026" -- @situacao
def publicacao : Option Data := none -- @publicacao

-- @dispositivos art9 art9.§3
... as regras e os teoremas que dependem do art. 9º, caput e § 3º ...
-- @fim
```

Os rótulos são `art9` (o caput do artigo 9º), `art9.§3`, `art36.§u` (parágrafo único), `art2.VI`
(inciso) e `art2.VI.a` (alínea). Se o presidente vetar o § 3º, só o bloco que depende dele sai. Se
vetar o artigo 9º inteiro, saem todos os blocos que dependem dele.

As datas de início vêm da conta em `Legislacao/Vigencia.lean`: o robô só preenche o dia da
publicação.

## Limites

- Um veto dentro de um trecho que muda outra lei (o texto entre aspas) não é separado: o artigo todo
  aparece como "mudou" e, se o Lean depende dele, o robô pede revisão.
- O radar não vê projeto aprovado numa comissão da Câmara que decide sozinha; ele aparece quando
  chegar ao Senado.
- O robô acha a lei pela ementa. Se a ementa mudar muito na sanção, ele não acha e o pull request
  fica em "esperando o presidente" até alguém olhar.
