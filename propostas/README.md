# Projetos de lei

A pasta `Legislacao` tem só a lei que vale hoje. Um projeto de lei entra aqui como um **pull request
em rascunho** que muda os arquivos das leis que ele altera, como um projeto muda a lei: quem abre o
pull request vê, linha por linha, o que mudaria. Enquanto ele não vira lei, o pull request fica
aberto.

A regra de hoje não é apagada. A regra nova entra ao lado, com a data em que começaria a valer
(`Vigencia.desde`): antes dessa data vale a de hoje, depois a nova. Enquanto é projeto, a data fica
vazia e vale a de hoje. Assim a mesma função responde por qualquer dia, antes e depois da lei.

| No GitHub | Na lei |
|---|---|
| pull request aberto | o projeto em votação |
| etiqueta | em que pé ele está: na Câmara, no Senado, esperando o presidente, virou lei, arquivado |
| comentário do robô | cada votação, com o placar |
| juntar o pull request | o presidente assinou e a lei saiu no Diário Oficial |
| ajuste antes de juntar | os vetos do presidente |
| pull request fechado sem juntar | projeto rejeitado ou arquivado |

## O robô

Três vezes por dia, o robô (`.github/robo/robo.py`) olha cada pull request com a etiqueta
`proposta`:

1. pergunta à Câmara e ao Senado em que pé está o projeto e troca a etiqueta (se um dos dois não
   responder, não mexe em nada e tenta na próxima rodada);
2. escreve no pull request cada votação nova, com o placar;
3. quando o projeto vira lei, baixa o texto publicado no Diário Oficial (pela cópia do Senado; o
   Planalto fica de reserva) e compara com o texto que foi ao presidente, dispositivo por
   dispositivo (artigo, parágrafo, inciso, alínea).

Antes de comparar, ele traz a versão principal para o ramo do projeto, porque outras leis podem ter
entrado nela desde que o pull request foi aberto. Se os dois mudaram a lista de `import`, ele mesmo
resolve: ficam todos.

Depois da comparação, ele segue um de três caminhos:

- **Os dispositivos de que o Lean depende saíram iguais.** Ele preenche a data de publicação, roda
  o Lean e, se tudo passar, junta o pull request.
- **Algum desses dispositivos foi vetado ou mudou.** Ele não junta. Guarda o texto publicado em
  `publicado.txt`, põe as etiquetas "ajustar" e "precisa de revisão" e chama o escritor de Lean, que
  ajusta o Lean à lei que saiu (onde houve veto, continua a regra de hoje). Na rodada seguinte, o
  robô preenche a data e junta. Se o escritor não conseguir, o robô não pede de novo: alguém
  precisa olhar (para tentar outra vez, é só pôr a etiqueta "ajustar").
- **A versão principal mudou os mesmos trechos de uma regra.** O robô não escolhe entre duas regras:
  também põe "ajustar" e "precisa de revisão", e o escritor põe as duas mudanças juntas. Se a versão
  principal andar de novo e aparecer outro conflito, o robô pede outra vez.

Se juntou algum pull request, ele roda o Lean na versão principal, com tudo junto. Se não passar, a
rodada aparece como falha e o robô abre um aviso com o erro.

Depois de juntar, ele fecha o aviso do radar de onde o projeto veio e continua olhando a lei. Se o
Congresso derrubar um veto, o que volta sai de novo no Diário Oficial, e o Senado põe essa publicação
na ficha da lei. O robô vê a publicação e abre um aviso com o link.

O robô não usa inteligência artificial: só compara textos e preenche marcas. Quem escreve e ajusta o
Lean é o escritor (o Claude, num servidor; veja `.github/escritor/README.md`).

## O radar

São centenas de projetos sobre imposto, e a maioria nunca é votada. Por isso o robô não acompanha
todos: ele olha as votações do plenário da Câmara e o que o Senado aprovou (no plenário ou numa
comissão que decide sozinha). Quando um projeto sobre imposto aparece ali e ainda não tem pull
request, ele abre um aviso (issue) com a etiqueta `radar`, dizendo o que aconteceu e onde ver.

Ele olha também as leis publicadas nos últimos 15 dias. Assim pega o que não viu nas votações, como a
lei que nasce de um veto derrubado. O aviso leva o nome do projeto de onde a lei veio, e daí em diante
o caminho é o mesmo; como a lei já saiu, o robô compara e junta logo na rodada seguinte.

Quem lê o aviso decide: se valer a pena, escreve o Lean e abre o pull request do projeto; se não,
fecha o aviso. O escritor faz isso sozinho quando não acha conta de imposto para escrever. Se o
projeto andar de novo, o aviso reabre com a novidade e o escritor lê outra vez. Projetos que já estão no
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

Uma pasta `propostas/<nome>/` (o nome é curto, como `pl-1361-2025`) com:

- `proposta.json`: o número do projeto na Câmara e no Senado, a ementa, os arquivos Lean que ele
  muda (`modulos`) e se o robô pode juntar sozinho (`juntarSozinho`);
- `autografo.txt`: o texto que foi à sanção, tirado do PDF oficial.

E a mudança nos arquivos da lei, com três tipos de marca, todas com o nome do projeto:

```lean
def situacaoPl1361 : String := "projeto: no Senado" -- @situacao pl-1361-2025
def inicioPl1361 : Option Vigencia.Data := none -- @publicacao pl-1361-2025

-- @dispositivos pl-1361-2025: art2 art2.§1
... a regra nova e os teoremas que dependem do art. 2º, caput e § 1º ...
-- @fim

def limiteNoDia (d : Vigencia.Data) : Rat := Vigencia.desde inicioPl1361 d limiteNovo limiteDeHoje
```

Os rótulos são `art9` (o caput do artigo 9º), `art9.§3`, `art36.§u` (parágrafo único), `art2.VI`
(inciso) e `art2.VI.a` (alínea). Na lista de vetos aparece também `art12/art33-C.II`: o inciso II do
art. 33-C da lei que o art. 12 muda. As marcas ficam no arquivo depois que o projeto vira lei: mostram
de que lei veio cada regra.

Se a lei que o projeto muda ainda não está no repositório, o pull request tem dois passos: o
primeiro põe a lei como está hoje, o segundo a mudança do projeto.

As datas de início vêm da conta em `Legislacao/Vigencia.lean`: o robô só preenche o dia da
publicação.

## Limites

- Um veto dentro de um trecho que muda outra lei (o texto entre aspas) aparece na lista de vetos, mas o
  artigo todo conta como "mudou": se o Lean depende dele, o robô pede revisão.
- O radar não vê projeto aprovado numa comissão da Câmara que decide sozinha; ele aparece quando
  chegar ao Senado.
- O robô acha a lei pelo número que o Senado põe na ficha do projeto. Enquanto o Senado não põe, ele
  procura uma lei com a mesma ementa.
- Se um pull request der erro, a rodada aparece como falha no GitHub. Um site do governo fora do ar
  não conta como erro: vira só um aviso no resumo da rodada.
- O GitHub às vezes pula um horário. As três rodadas por dia são o plano, não uma garantia.
