# O escritor de Lean

O robô das propostas e o radar rodam no GitHub e não usam inteligência artificial. Escrever o Lean de
um projeto novo é outra coisa: alguém precisa ler o texto oficial e traduzir. Quem faz isso é o
Claude, rodando num servidor do mantenedor, com a assinatura dele (sem chave de API).

## Como funciona

1. O radar abre um aviso (issue) quando um projeto sobre imposto é votado no Congresso, já com a
   etiqueta `escrever`. O mantenedor também pode pôr a etiqueta à mão num aviso antigo.
2. Logo depois, o robô (ou o passo `escrever.yml`, quando a etiqueta é posta à mão) entra na rede
   privada do mantenedor (Tailscale) como um aparelho temporário, que some ao terminar, e manda ao
   servidor só o número do aviso.
3. O servidor (`escrever.sh`) confere no GitHub se a etiqueta foi posta pelo radar ou pelo
   mantenedor. Se foi, troca a etiqueta para `escrevendo` e chama o Claude com a tarefa fixa de `tarefa.md`: ler o
   texto oficial, escrever o Lean com as marcas de artigo, rodar o Lean.
4. O servidor confere o resultado sem o Claude: só os arquivos permitidos mudaram, nada de `sorry`,
   o Lean passa e os testes do robô passam. Aí abre o pull request em rascunho, com a etiqueta
   `proposta`, e o robô passa a acompanhar o projeto. Se algo falhar, a etiqueta vira `não deu` e
   o motivo vai num comentário.

No fim do texto do pull request, o Claude escreve uma análise de impacto: quanto muda para pessoas e
empresas de exemplo (contas conferidas no Lean), quem paga no país todo (com dados oficiais, como as
declarações de imposto de renda por faixa de renda, que ficam em `~/work/lean-agente/dados/` no
servidor), quanto dinheiro e para onde vai, e se o projeto diz como cobre o custo. O exemplo é
`exemplo-impacto.md`. Ela não diz se o projeto é bom ou ruim.

O projeto não ganha arquivo próprio: o Claude escreve a mudança nos arquivos das leis que ele altera
(veja `propostas/README.md`). Se a lei de hoje ainda não está no repositório, ele a escreve primeiro,
e o pull request sai em dois passos.

Quando o projeto vira lei com veto ou texto diferente em algo de que o Lean depende, ou quando a
versão principal mudou os mesmos trechos de uma regra (conflito), o robô põe a etiqueta `ajustar` no
pull request e chama o servidor de novo (`escrever.sh pr <número>`, com a tarefa
`tarefa-ajustar.md`). O servidor traz a versão principal para o ramo, o Claude ajusta o Lean à lei
que saiu e resolve o conflito, o servidor confere e envia, e o robô junta na rodada seguinte.

Uma vez por dia o servidor também confere se ficou algum aviso com `escrever` ou pull request com
`ajustar` sem resposta.

Quando o projeto não muda nenhuma conta de imposto (o radar às vezes pega projeto que só cita
imposto), o Claude diz isso no aviso e não escreve nada, e o servidor fecha o aviso. Se o que falhou
foi o trabalho (o Lean não passou, o tempo acabou), o aviso fica aberto com `não deu`.

O Lean confere as contas, mas não confere se a leitura da lei está certa. Os pull requests escritos
pelo servidor seguem a regra dos outros: juntam sozinhos quando o projeto vira lei. Quem quiser ler
antes pode tirar `juntarSozinho` do `proposta.json`.

## Segurança

- O servidor não tem nada aberto na internet: o gatilho escuta só dentro da máquina, e o
  `tailscale serve` leva até ele a porta 8787 da rede privada.
- Na rede Tailscale, os aparelhos temporários do GitHub (etiqueta `tag:escritor`) só alcançam essa porta.
- O Claude do servidor não recebe a chave do GitHub e não pode usar `git`, `gh`, `ssh` nem `sudo`.
  Quem envia o ramo e abre o pull request é o `escrever.sh`, depois de conferir.

## Arquivos

Cópias do que roda no servidor, em `~/work/lean-agente/`: `escrever.sh`, `gatilho.py`,
`tarefa.md`, `tarefa-ajustar.md`, `conferir_manifesto.py` e os serviços do systemd. Para pausar: `touch ~/work/lean-agente/PAUSADO`.
