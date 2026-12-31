# Bahia: notas da formalização

Módulo: [`Legislacao/Estados/BA.lean`](../Legislacao/Estados/BA.lean) (25 teoremas, sem `sorry` nem
`axiom`). Conferido com `lake env lean Legislacao/Estados/BA.lean` em 31/12/2026. Teste de sanidade:
uma cópia com três teoremas falsos (o imposto de um quinhão de R$ 300 mil seria R$ 17.999; herdar
até R$ 310 mil deixaria menos; o servidor baiano pagaria menos que o da União já a partir de
R$ 25 mil) foi recusada.

Para juntar ao protótipo: `import Legislacao.Estados.BA` no `Legislacao.lean` e a seção do fim
deste arquivo no README.

## Textos lidos (15/12/2026)

| Texto | Onde | Para quê |
|---|---|---|
| Lei 7.014/1996 (ICMS), arts. 15, 16 e 16-A, "com notas" (alterações até a Lei 14.971/2024) | [Sefaz-BA (PDF)](http://mbusca.sefaz.ba.gov.br/DITRI/leis/leis_estaduais/legest_1996_7014_icmscomnotas.pdf) | alíquotas, fundo de pobreza, nota do Decreto 21.796/2022 |
| Lei 6.348/1991 (IPVA), arts. 4º e 6º | [Legisla Bahia](https://www.legislabahia.ba.gov.br/documentos/lei-no-6348-de-17-de-dezembro-de-1991) | alíquotas e isenções |
| Lei 4.826/1989 (ITD), arts. 4º, 8º e 9º, na redação da Lei 14.802/2024 | [Legisla Bahia](https://www.legislabahia.ba.gov.br/documentos/lei-no-4826-de-27-de-janeiro-de-1989) | alíquotas por faixa, isenção até R$ 100 mil |
| Lei 11.357/2009 (previdência), arts. 67 a 70 | [Legisla Bahia](https://www.legislabahia.ba.gov.br/documentos/lei-no-11357-de-06-de-janeiro-de-2009) | 14%/15%, 28% do estado, aposentado |
| Lei 7.249/1998, art. 5º e Anexo I | [Legisla Bahia](https://www.legislabahia.ba.gov.br/documentos/lei-no-7249-de-07-de-janeiro-de-1998) | a tabela antiga (12%) |
| STF, ADI 6122 (manteve os 14%) | [notícia do STF](https://noticias.stf.jus.br/?p=57026) | o que o STF decidiu e por quê |
| TCE-BA, prestação de contas da Suprev 2025 | [ba.gov.br (PDF)](https://www.ba.gov.br/administracao/sites/site-saeb/files/2026-09/Presta%C3%A7%C3%A3o%20de%20Contas%20-%20SUPREV%202025.pdf) | lista das leis da previdência em vigor |
| LC 101/2000 (LRF), art. 20, § 4º, e art. 22 | [Planalto](https://www.planalto.gov.br/ccivil_03/leis/lcp/lcp101.htm) | 48,6% do Executivo por haver TCM |
| LC 227/2026, arts. 155, 156 e 182 | [Planalto](https://www.planalto.gov.br/ccivil_03/leis/lcp/lcp227.htm) | ITCMD por faixas, desde 14/01/2026 |
| LC 194/2022 (CTN art. 18-A); ADCT art. 82 | [Planalto](https://www.planalto.gov.br/ccivil_03/leis/lcp/lcp194.htm), [CF](https://www.planalto.gov.br/ccivil_03/constituicao/constituicao.htm) | essencialidade; fundo só em supérfluos |
| RGF 3º quadrimestre 2025 (Anexos 1 e 2, Executivo) e RREO 6º bimestre 2025 (Anexo 14) | [API do Siconfi](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/) (`id_ente=29`) | pessoal, dívida, saúde, educação |

O PDF da Sefaz avisa que o texto tem "caráter unicamente informativo"; a redação em vigor foi
conferida pelas notas ("A redação atual ... foi dada pela Lei ..."). No Legisla Bahia o revogado
vem marcado como `<REVOGADO>` e foi descartado.

## O que foi formalizado

**ICMS.** Geral de 20,5% desde 07/02/2024 (Lei 14.629/2023); luz e telefone foram para a geral em
2024. Na lei: gasolina 28%, diesel e etanol anidro 25%, bebida alcoólica (com cerveja) 25%, cigarro
28%, arma 38%, carro 12%, arroz e feijão 7%. Fundo de pobreza (art. 16-A): mais 2 pontos nos
incisos II, IV, V e VII do art. 16 e no etanol hidratado, cosméticos, refrigerantes, isotônicos,
energéticos e cervejas. O Decreto 21.796/2022 (por acordo no STF) manda os combustíveis pagarem a
alíquota geral.

**IPVA.** 2,5% carro (3% a diesel); 1% moto, ônibus e caminhão; 1,5% barco e avião; 1% locadora com
20 carros ou mais; elétrico isento até R$ 300 mil; terrestre com mais de 15 anos isento.

**ITD.** Herança, pelo quinhão: isento até R$ 100 mil; 4%, 6% e 8% acima de R$ 100, 200 e 300
mil, **sobre o valor inteiro**. Doação: 3%, 3,5% e 4% (R$ 200 e 300 mil). Doações somam só dentro
do mesmo ano.

**Previdência.** 14% do salário e 15% sobre o que passa de R$ 15 mil; o estado paga 28%;
aposentado paga acima de 3 salários mínimos.

**Gasto e dívida (2025).** Pessoal do Executivo 40,36% da receita (limite 48,6%); dívida
consolidada líquida 35,7% (limite 200%); saúde 15,93% (mínimo 12%); educação 25,48% (mínimo 25%).

## Achados

1. **O etanol paga mais que a alíquota geral, mesmo com o decreto.** O decreto põe os combustíveis
   na alíquota geral (20,5%), mas o adicional do fundo de pobreza continua escrito para o etanol
   hidratado: 22,5%. A Constituição (ADCT 82) só deixa o adicional em "supérfluos", e a LC 194 diz
   que combustível não é supérfluo. **Nossa leitura:** contraria as duas. Pela letra da lei, o
   diesel pagaria 27% e a gasolina 28%. Não conferimos o que a Sefaz cobra de fato.
2. **A lei cita inciso revogado:** o art. 16-A manda somar o adicional nos produtos do inciso V do
   art. 16, revogado em 2024 (era o telefone a 26%).
3. **Herdar mais pode deixar menos.** Como a alíquota da faixa vale sobre o quinhão inteiro, quem
   herda R$ 300 mil fica com R$ 282 mil, e quem herda qualquer valor até R$ 306.521,73 fica com
   menos. R$ 0,01 a mais em R$ 100 mil custa R$ 4.000; em R$ 300 mil, R$ 6.000.
4. **A Bahia cobra mais que a LC 227 permite (nossa leitura).** Desde 14/01/2026, a LC 227 (art.
   156, § 2º) manda aplicar cada alíquota só "naquilo que a exceder" a faixa anterior. Com as
   mesmas faixas, um quinhão de R$ 300 mil pagaria R$ 10 mil, não R$ 18 mil; provado que a lei
   baiana cobra mais em todo quinhão acima de R$ 100 mil. A lei baiana é de dezembro de 2024; não
   achamos lei nova que a adapte.
5. **Fatiar a doação por ano reduz o imposto:** R$ 600 mil de uma vez pagam R$ 24 mil; em três
   anos (R$ 200 mil por ano), R$ 18 mil. A LC 227 deixa o prazo para o estado; Minas soma três anos.
6. **Degrau no IPVA do elétrico:** R$ 300 mil não paga; R$ 300.000,01 paga R$ 7.500.
7. **Degrau dos 15 anos:** carro de R$ 20 mil paga R$ 500 com 15 anos e nada com 16. A isenção vale
   para todo veículo terrestre, ônibus e caminhão inclusive.
8. **Avião e lancha pagam menos IPVA que carro** (1,5% contra 2,5%).
9. **Servidor baiano que ganha mais de R$ 25.500 paga menos previdência que o da União.** Isso não
   descumpre a EC 103. **O órgão diz** ([Portaria MTP 1.467/2022](https://www.gov.br/previdencia/pt-br/assuntos/rpps/legislacao-dos-rpps/portarias), art. 11):
   com déficit, a tabela tem de arrecadar, de todos juntos, pelo menos o que 14% arrecadariam.
   Provado: a da Bahia passa, qualquer que seja a folha, porque já cobra 14% ou mais de cada um. Os
   R$ 15 mil da faixa de 15% são fixos na lei, sem correção.
10. **Duas leis, dois números:** a Lei 7.249/1998 (Anexo I, no Legisla Bahia) ainda diz 12% "a
    partir de 2004"; a Lei 11.357/2009 (art. 67) diz 14%. Vale a mais nova (e o STF confirmou os
    14%), mas a tabela antiga continua publicada sem aviso.
11. **O "0,4%" da LRF tem duas leituras.** Onde há Tribunal de Contas dos Municípios, o Executivo
    perde "0,4%": o Tesouro usa 48,6% (0,4 ponto); a outra leitura daria 48,804%. A Bahia fica
    dentro pelas duas.
12. **Detalhe de redação:** o art. 6º da lei do IPVA tem "§ 2º" e "Parágrafo único", sem § 1º.

## O que não foi conferido

- O **regulamento do ICMS** (RICMS-BA) e o texto inteiro do Decreto 21.796/2022 (só a nota da
  Sefaz); se o adicional é cobrado no etanol; o regime de valor fixo por litro dos combustíveis
  (LC 192), que não lemos.
- As alíneas "g" (joias) e "h" (perfumes) do art. 16, II: no PDF, a nota da alínea "f" revogada
  confunde onde termina a citação antiga; ficaram fora do módulo.
- Alterações de 2025 e 2026 nas leis do IPVA, do ITD e da previdência que o Legisla Bahia ainda
  não tenha consolidado.
- Se a Bahia aderiu ao Propag; não há teto de gastos estadual no módulo.
- A Resolução do Senado 40/2001 (o limite de 2 vezes a receita foi tirado do próprio RGF).
- O decreto do desconto do IPVA à vista (até 20%, pelo art. 13, § 1º).

---

## Seção pronta para o README

### 3Y. Bahia ([Legislacao/Estados/BA.lean](Legislacao/Estados/BA.lean); detalhes em [estados/BA.md](estados/BA.md))

Lidos em 15/12/2026: Lei 7.014/1996 (ICMS, texto com notas da Sefaz-BA), e no Legisla Bahia as Leis
6.348/1991 (IPVA), 4.826/1989 (ITD, redação de 2024) e 11.357/2009 (previdência); no Planalto, LRF,
LC 194 e LC 227; dados do RGF e do RREO de 2025 no Siconfi. 25 teoremas, sem `sorry`.

**A lei diz:**
- ICMS geral de 20,5%; luz e telefone na geral desde 2024. Gasolina 28%, cigarro 28%, arma 38%,
  bebida 25%, mais 2 pontos para o fundo de pobreza em bebida, cigarro, arma, refrigerante e
  etanol. Um decreto de 2022 põe os combustíveis na geral.
- IPVA de 2,5% no carro, 1,5% no avião; elétrico até R$ 300 mil e veículo com mais de 15 anos não
  pagam.
- Herança: isento até R$ 100 mil por herdeiro; 4%, 6% e 8% sobre o valor inteiro. Doação: 3% a 4%.
- Servidor: 14%, e 15% acima de R$ 15 mil; o estado paga 28%; aposentado paga acima de 3 mínimos.

**Provado:**
- Mesmo com o decreto, o etanol paga 22,5% pela letra da lei, acima da geral.
- O fundo de pobreza não é dividido com as cidades: numa bebida de R$ 100, o estado arrecada R$ 27
  e a cidade recebe R$ 6,25.
- Herdar entre R$ 300.000,01 e R$ 306.521,73 deixa o herdeiro com menos do que herdar R$ 300 mil.
- Lida por faixas, como manda a LC 227, a mesma tabela cobraria menos em todo quinhão acima de
  R$ 100 mil (R$ 10 mil em vez de R$ 18 mil em R$ 300 mil).
- Doar R$ 600 mil em três anos paga R$ 18 mil; de uma vez, R$ 24 mil.
- Degraus no IPVA: R$ 0,01 acima de R$ 300 mil num elétrico custa R$ 7.500.
- Acima de R$ 25.500 de salário, o servidor baiano paga menos previdência que o da União.
- Em 2025: pessoal do Executivo 40,36% (limite 48,6%), dívida em 35,7% da receita, saúde 15,93% e
  educação 25,48%, todos dentro.

**Nossa leitura:** o adicional do fundo no etanol contraria o ADCT 82 (só supérfluos) e a LC 194;
a tabela do ITD, aplicada sobre o valor inteiro, contraria a LC 227 desde janeiro de 2026. O
"0,4%" da LRF pode ser 0,4 ponto (48,6%, como o Tesouro usa) ou 0,4% do limite (48,804%).

**Falta:** o regulamento do ICMS e o que se cobra de fato nos combustíveis; leis de 2025 e 2026
ainda não consolidadas; se a Bahia aderiu ao Propag; a Resolução do Senado 40/2001.
