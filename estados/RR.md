# Roraima: as regras fiscais em Lean

Módulo: [Legislacao/Estados/RR.lean](../Legislacao/Estados/RR.lean). 25 teoremas, sem `sorry` nem
`axiom`. Conferido com `lake env lean Legislacao/Estados/RR.lean` em 31/12/2026. Um teorema falso
numa cópia (o servidor de R$ 5 mil pagando R$ 500 em vez de R$ 550) foi recusado.

As leis tributárias foram lidas em 15/12/2026 nos PDFs consolidados da Sefaz-RR. O PDF do Código
Tributário mostra o texto antigo em blocos "Redação anterior" e "Redação original", que não usamos.
A lei da previdência veio do SAPL da Assembleia (PDF digitalizado, lido como imagem).

## Leis lidas

| Assunto | Texto | Onde |
|---|---|---|
| ICMS, ITCD, IPVA | Lei 59/1993 (Código Tributário), arts. 32, 76, 79, 97, 98 e 100, "atualizado até maio 2025" | [Sefaz-RR](https://www.sefaz.rr.gov.br/downloads/legislacao?file=02%20-%20LEGISLACAO%20ESTADUAL%2F02%20-%20CODIGO%20TRIBUTARIO%20ESTADUAL%20-%20ATUALIZADO%20-%20LEI%20N%2059-93%2FCODIGO%20TRIBUTARIO%20ESTADUAL%20Lei%20n.%20059%20de%2028.12.93%20-%20Atualizado%20at%20MAIO%202025.pdf) |
| ICMS na prática | Regulamento (Decreto 4.335/2001), art. 46, "atualizado até outubro 2026" | [Sefaz-RR](https://www.sefaz.rr.gov.br/downloads/legislacao?file=02%20-%20LEGISLACAO%20ESTADUAL%2F03%20-%20REGULAMENTO%20DE%20ICMS%20-%20ATUALIZADO%20-%20DECRETO%204.335%202001%2FREGULAMENTO%20DE%20ICMS%20-%20DECRETO%204.335%20DE%2003.08.01%20-%20ATUALIZADO%20ATE%20OUTUBRO%202026.pdf) |
| Telecomunicação a 25% | STF, ADI 7.118 (ementa registrada pela Assembleia) | [SAPL](https://sapl.al.rr.leg.br/norma/5143) |
| IPVA na prática | Regulamento (Decreto 1.083/1995), art. 8º; tabela de 2026 e Portaria Conjunta 3/2025 | [Sefaz-RR](https://www.sefaz.rr.gov.br/downloads/legislacao?dir=09%20-%20IPVA%2FTABELA%20DO%20IPVA%202026) |
| UFERR | Tabela da Sefaz (R$ 517,49 em 2025) | [Sefaz-RR](https://www.sefaz.rr.gov.br/downloads/legislacao?file=15%20-%20UFERR%2FTABELA%20DA%20UFERR0.pdf) |
| Previdência | LC 301/2021 (arts. 127-A a 127-C da LC 54/2001) | [Assembleia (SAPL)](http://sapl.al.rr.leg.br/media/sapl/public/normajuridica/2021/1961/lei_complementar_no_301_de_23.07.2021_digitalizada.pdf) |
| Constituição | art. 155, § 1º, VI, e § 6º, III | [Planalto](https://www.planalto.gov.br/ccivil_03/constituicao/constituicao.htm) |
| Pessoal, dívida, saúde, educação | RGF e RREO Anexo 14 de 2024 e 2025 | [Siconfi, API do Tesouro](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf?an_exercicio=2025&in_periodicidade=Q&nr_periodo=3&co_tipo_demonstrativo=RGF&no_anexo=RGF-Anexo%2001&co_esfera=E&co_poder=E&id_ente=14) |

## O que achamos

**1. ITCD de 4% para todos: não é progressivo.**
- **A lei diz (art. 79):** "A alíquota do imposto é de 4% (quatro por cento), independentemente da
  natureza do ato." Isenta só o que vale menos de 50 UFERR (art. 76, VII).
- **A Constituição diz (art. 155, § 1º, VI, desde a EC 132):** o imposto "será progressivo em razão
  do valor do quinhão, do legado ou da doação".
- **Nossa leitura:** Roraima não adaptou a lei. R$ 200 mil e R$ 2 milhões pagam os mesmos 4%.
- **Degrau da isenção (UFERR de 2025):** R$ 25.874,49 não paga; R$ 25.874,50 paga R$ 1.034,98.
- Não achamos a soma das doações que a LC 227 pede.

**2. Servidor paga menos que o empregado do INSS numa faixa de salário.**
- **A lei diz (art. 127-A, LC 301/2021):** 11% até R$ 5.000, 11,5% até R$ 7.500, 12% até R$ 12.000,
  e assim por diante até 14% acima de R$ 35.000, cada alíquota só na sua faixa. Os limites são
  valores fixos em reais desde 2021.
- **Em dinheiro:** no teto do INSS (R$ 8.475,55), o servidor de Roraima paga R$ 954,57 e o empregado
  do setor privado, R$ 988,09. Entre uns R$ 6.940 e R$ 8.755 de salário, o servidor paga menos.
  Com R$ 5 mil, paga mais (R$ 550 contra R$ 501,51).
- **O órgão diz** ([Portaria MTP 1.467/2022](https://www.gov.br/previdencia/pt-br/assuntos/rpps/legislacao-dos-rpps/portarias), art. 11):
  a conta do piso da EC 103 é da soma de todos. Sem déficit atuarial, a tabela tem de arrecadar pelo
  menos o que as faixas do INSS arrecadariam; não temos a folha para conferir. Com déficit, pelo menos
  o que 14% arrecadariam, e a de Roraima não chegaria: ninguém paga 14% (provado). Com R$ 40 mil, são
  R$ 5.127,50, contra R$ 6.343,14 na União. Não sabemos se há déficit atuarial. Os dois
  fundos fecharam 2025 no positivo pelo RREO (R$ 306 milhões e R$ 256 milhões), mas esse é o resultado do ano, não o atuarial.

**3. Aposentado: a lei não diz como aplicar a tabela.** Ele paga sobre o que passa do teto do INSS
(art. 127-A, § 5º, e 127-B), "com percentual de alíquota igual" ao dos ativos. O aposentado de R$ 10
mil paga R$ 182,93 se a tabela vale sobre o provento inteiro (menos a tabela no teto) ou R$ 167,69 se
recomeça de 11% acima do teto. Em Manaus, R$ 213,42; em Porto Velho, R$ 719,18. O § 6º permite
cobrar acima do salário mínimo "quando houver déficit atuarial", mas o 127-B fixa o teto.

**4. Telecomunicação: texto morto.** O texto consolidado da Sefaz ainda traz 25% para "serviços de
telecomunicações" (art. 32, I, "a", 8). O STF declarou esse item inconstitucional na ADI 7.118, com
efeitos desde 2024, e o regulamento já cobra 17%. Num plano de R$ 100, R$ 8 de diferença entre o
texto e o que se cobra.

**5. IPVA: "alíquotas máximas".** O art. 100 diz "as alíquotas máximas do imposto são": 3% para carro
e avião, 2% para moto, caminhão e ônibus, 1% locadora, 0,5% terraplanagem. Quem fixa a alíquota de
cada veículo é a tabela da Sefaz. **O órgão declara (tabela de 2026):** 3% em 7.180 linhas de carro,
2% em 70 linhas de carro, 2% nas motos. **Nossa leitura:** a lei deixa a escolha da alíquota ao
Executivo; a Constituição (art. 150, I) pede lei para aumentar tributo.

**6. IPVA: só 10 anos.** Não incide sobre veículo "com mais de 10 (dez) anos de fabricação" (art. 97,
§ 3º). O carro de R$ 30 mil paga R$ 900 com 10 anos e nada com 11. Moto até 160 cc é isenta (o texto
remete à ADI 6.303, que não lemos): a de 160 cc de R$ 15 mil não paga, a de 161 cc paga R$ 300.

**7. Avião de táxi aéreo paga 3% (nossa leitura).** O art. 100 cobra de "aeronaves" sem a exceção que
a EC 132 pôs na Constituição para as agrícolas e as de operador certificado. Um avião de R$ 5 milhões
paga R$ 150 mil.

**8. Carro novo a 12% de ICMS.** "Veículos automotores novos" estão na lista dos 12%, ao lado de arroz e
feijão (art. 32, I, "b", 18). Num carro de R$ 100 mil, R$ 12 mil em vez dos R$ 20 mil da geral.

**9. Pessoal: alerta em 2025, prudencial em 2024.** **O órgão declara (RGF):** 44,80% da receita em
2025 (alerta em 44,1%) e 47,27% em 2024, acima do prudencial (46,55%), que proíbe aumento e
contratação.

## O que cumpre

- Dívida líquida de 9,5% da receita (limite 200%).
- Saúde 17,6% (mínimo 12%). Educação 25,68%, com R$ 56 a 57 milhões de folga. Fundeb no salário dos
  professores: 88,1%.
- Primário de 2025 de R$ 166,9 milhões, acima da meta (−R$ 45,8 milhões).
- IPVA: com 11 anos de fabricação nenhum veículo paga (cumpre a EC 137).
- ICMS: nenhuma alíquota passa de 25% (Rondônia chega a 39%); não há adicional de fundo de pobreza.

## Comparação com os vizinhos

| | Boa Vista | Manaus | Porto Velho | Rio Branco |
|---|---|---|---|---|
| Carro de R$ 80 mil | R$ 2.400 | R$ 1.600 | R$ 2.400 | R$ 1.600 |
| O mesmo com 11 anos | nada | R$ 1.600 | R$ 2.400 | R$ 1.600 |
| Herança de R$ 1 milhão | R$ 40.000 | nada | R$ 40.000 | R$ 38.000 |
| Herança de R$ 100 mil | R$ 4.000 | nada | R$ 2.000 | R$ 2.000 |
| Plano de celular de R$ 100 | R$ 17 | R$ 20 | R$ 17,50 | R$ 19 |
| Cerveja de R$ 10 | R$ 2,50 | R$ 3,20 | R$ 3,60 | R$ 2,70 |
| Aposentado de R$ 10 mil | R$ 167,69 a 182,93 | R$ 213,42 | R$ 719,18 | R$ 213,42 |

## O que não conferimos

- O Diário Oficial e as leis depois de maio de 2025 que possam ter mudado o Código Tributário (a
  busca no SAPL por "Sistema Tributário" e "ITCD" não trouxe nenhuma).
- A UFERR de 2026 (a tabela da Sefaz para em 2025).
- A íntegra das ADI 7.118 e 6.303 (lemos só a ementa da 7.118, registrada pela Assembleia).
- O texto consolidado da LC 54/2001 e o cálculo atuarial do RPPS; a previdência dos militares (LC
  258/2017).
- A tabela do IPVA de 2026 tem valores para modelos de 2014 e 2015; não conferimos se são cobrados
  com mais de 10 anos de fabricação (ano de modelo e ano de fabricação podem diferir).
- Se Roraima aderiu ao Propag.
