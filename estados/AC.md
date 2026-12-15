# Acre: as regras fiscais em Lean

Módulo: [Legislacao/Estados/AC.lean](../Legislacao/Estados/AC.lean). 35 teoremas, sem `sorry` nem
`axiom`. Conferido com `lake env lean Legislacao/Estados/AC.lean` em 15/12/2026. Um teorema falso
numa cópia (herança de R$ 1 milhão = R$ 37.000) foi recusado.

Os textos foram lidos em 15/12/2026 no Portal da Legislação do Acre, mantido pela Casa Civil
(`legis.ac.gov.br`), na versão "Compilado". O site marca o texto revogado com `<s>`; ele saiu. Um
cuidado: a mesma página traz, num bloco escondido no começo, o texto antigo e o novo juntos e sem
marca. Usamos só o bloco compilado, que vem depois.

## Leis lidas

| Assunto | Texto | Onde |
|---|---|---|
| ICMS | LC 55/1997, art. 18 (redação da LC 422/2022, desde 1º/4/2023) | [Casa Civil-AC](https://legis.ac.gov.br/detalhar/191) |
| ICMS: fim dos 25% no combustível | LC 510/2026, art. 2º (publicada em 26/1/2026) | [Casa Civil-AC](https://legis.ac.gov.br/detalhar/6712) |
| IPVA | LC 483/2024 (arts. 13, 15, 17, 21, 25, 26), com as LC 497/2025 e 524/2026 | [Casa Civil-AC](https://legis.ac.gov.br/detalhar/6246) |
| IPVA de agosto de 2026 | Lei 4.819/2026 | [Casa Civil-AC](https://legis.ac.gov.br/detalhar/6868) |
| ITCMD | LC 373/2020 (arts. 4º, 7º, 21, 29, 30) | [Casa Civil-AC](https://legis.ac.gov.br/detalhar/4164) |
| Previdência | LC 154/2005, art. 17 (LC 494/2025 e 516/2026) e art. 107 | [Casa Civil-AC](https://legis.ac.gov.br/detalhar/128) |
| Pessoal, dívida, saúde, educação | RGF (Anexos 1 e 2) do 3º quadrimestre e RREO Anexo 14 de 2024 e 2025 | [Siconfi, API do Tesouro](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf?an_exercicio=2025&in_periodicidade=Q&nr_periodo=3&co_tipo_demonstrativo=RGF&no_anexo=RGF-Anexo%2001&co_esfera=E&co_poder=E&id_ente=12) |

O site da Casa Civil manda o certificado sem a cadeia completa: o `curl` comum recusa a conexão e o
do sistema do Mac aceita. Não foi preciso desligar a verificação.

## O que achamos

**1. Pessoal acima do limite prudencial em 2025.**
- **O órgão declara (RGF):** o Executivo gastou com pessoal 47,99% da receita. O limite é 49%; o
  prudencial, 46,55%.
- **A lei diz (LRF, art. 22):** acima do prudencial, o Estado não pode dar aumento, criar cargo nem
  contratar, salvo exceções (como repor aposentado da saúde, educação e segurança).
- **Em dinheiro:** a folha subiu 14,8% em 2025 (de R$ 4,68 para R$ 5,37 bilhões); a receita, 11,9%.
- O Acre estava acima do limite em 2021 (51,44%) e está na transição da LC 178. O limite de 50,71%
  que o relatório mostra para 2025 é exatamente a conta "49% + 70% do excesso de 2021" (provado).

**2. A educação passou raspando.** 25,03% para um mínimo de 25%. Num gasto de R$ 2,57 bilhões,
sobram de R$ 2,5 a 3,6 milhões, conforme o arredondamento. Em 2024 foram 25,05%.

**3. Combustível a 25% no texto até janeiro de 2026.**
- **A lei dizia:** o item 6 do art. 18, III cobrava 25% de combustível.
- **A LC 194/2022** proíbe cobrar de combustível mais que a geral (19%).
- O item só foi revogado pela LC 510/2026, publicada em 26/1/2026: três anos e sete meses depois.
  Num tanque de R$ 300, a diferença de texto era R$ 18.
- **Não conferimos** o que a Sefaz cobrava de fato. Desde 2023 o ICMS da gasolina e do diesel é um
  valor fixo por litro (LC 192), o que deixa a alíquota em percentual sem uso para eles.

**4. A compra do exterior paga mais que a loja.** A remessa internacional paga 20% (desde maio de
2025) e a loja de Rio Branco 19%. Numa compra de R$ 200, R$ 2 a mais. Em Pernambuco é o contrário:
17% contra 20,5%.

**5. Bebida a 33%, a maior alíquota que achamos.** Bebida alcoólica (fora cerveja) paga 33%, fumo
30%, cerveja 27%. Pernambuco para em 29%. O Acre não tem fundo de pobreza (o adicional do ADCT,
art. 82): o número é a alíquota mesmo.

**6. Texto morto: exportação a 13%.** O art. 18, IV ainda põe 13% "nas operações de exportações".
**Nossa leitura:** desde a EC 42/2003 a Constituição diz que o ICMS não incide na exportação, e a
LC 87 também. O inciso não vale nada.

**7. A conta de luz tem dois degraus.** Até 100 kWh por mês não paga; de 101 a 140 kWh paga 16%;
acima, 19%. **Nossa leitura:** a alíquota vale sobre a conta inteira. Com o kWh a R$ 1 (preço só de
exemplo), 100 kWh pagam R$ 0 e 101 kWh pagam R$ 16,16 de ICMS. De 140 para 141 kWh, o ICMS vai de
R$ 22,40 para R$ 26,79. A luz nunca passa da geral (provado), como manda a LC 194.

**8. IPVA de carro velho: um ano de diferença.**
- **A lei diz (art. 13, VIII):** isento com "20 (vinte) anos de fabricação, contados a partir do ano
  subsequente". Vale para qualquer veículo, até caminhão, barco e avião.
- **A EC 137/2025:** veículo de passageiros com 20 anos ou mais não paga.
- **Nossa leitura:** "contados a partir do ano subsequente" faz a conta começar um ano depois. Um
  carro de 2006, de R$ 15 mil, não pagaria nada em 2026 pela Constituição e paga R$ 300 pela lei.
- **Também nossa leitura:** a lei trata o caso como isenção, que precisa ser pedida todo ano e
  depende de certidão negativa (art. 17). A Constituição diz que o imposto não incide; não depende
  de pedido.

**9. Degraus do IPVA.**
- Moto de até 170 cc de quem só tem esse veículo não paga. A de 171 cc, de R$ 15 mil, paga R$ 150.
- A mesma moto de 150 cc paga R$ 150 se o dono também tiver um carro.
- A isenção da pessoa com deficiência vale até R$ 120 mil, "incluindo os tributos". Um centavo a
  mais custa R$ 2.400.

**10. ITCMD: doar em vida custa quase o dobro de herdar.**
- **A lei diz:** herança para filho, pai ou cônjuge paga 0% até R$ 50 mil e depois 4%, 5%, 6% e 7%,
  faixa por faixa. Doação paga 2%, 4%, 6% e 8%, desde o primeiro real.
- **Em dinheiro:** R$ 1 milhão paga R$ 38.000 como herança e R$ 73.500 como doação. No Ceará é o
  contrário.

**11. ITCMD: o colateral paga 8% de tudo.** Irmão, sobrinho, tio e primo pagam 8% sobre a herança
inteira, sem faixas (art. 29, V). Uma herança de R$ 100 mil paga R$ 2.000 a um filho e R$ 8.000 a
um sobrinho. **Nossa leitura:** a EC 132 manda o imposto ser progressivo pelo valor do quinhão; uma
alíquota única para o colateral não é progressiva.

**12. ITCMD: quinhão ou monte?** O art. 7º, § 2º diz que cada herdeiro é um fato gerador (por
quinhão, como pede a EC 132). O art. 29, parágrafo único, manda usar, na sobrepartilha, "a alíquota
correspondente ao total do monte-mor". **Nossa leitura:** os dois não combinam. R$ 4 milhões para
quatro filhos pagam R$ 152.000 pelos quinhões e R$ 203.000 pelo monte.

**13. ITCMD: o degrau da casa única.** A casa de até R$ 250 mil, se for o único bem da herança, não
paga. Se valer R$ 250.000,01, um filho paga R$ 8.000.

**14. ITCMD: doar aos poucos.** A lei não manda somar doações seguidas (a LC 227/2026 manda somar no
prazo que o estado definir, e o Acre não definiu). R$ 250 mil de uma vez pagam R$ 13.500; em dez
doações de R$ 25 mil, R$ 5.000.

**15. Previdência.**
- **A lei diz:** servidor paga 14% sobre tudo. O Estado paga 28% (o dobro, o máximo da Lei 9.717) e
  o Executivo mais 12% de contribuição extraordinária (desde 2025): R$ 40 para cada R$ 14 do
  servidor.
- O aposentado paga 14% do que passa do teto do INSS (R$ 8.475,55). O inválido, do que passa de dois
  tetos.
- **O órgão declara (RREO):** o fundo em repartição fechou 2025 com R$ 484 milhões de déficit.
- **Nossa leitura:** com déficit, a Constituição (art. 149, § 1º-A) deixa cobrar do aposentado a
  partir do salário mínimo. O Acre não usa: o aposentado de R$ 10 mil paga R$ 213,42 no Acre e
  R$ 221,05 na União. Com a regra do déficit, o de R$ 5 mil pagaria R$ 473,06; hoje paga zero.
- Com R$ 3 mil, o servidor do Acre paga R$ 420 e o da União R$ 248,60. No teto do serviço público, o
  do Acre paga menos. A virada fica perto de R$ 21,2 mil, como em Pernambuco.
- O ex-governador com subsídio vitalício paga 11% (art. 107), menos que os 14% de qualquer
  aposentado. Com R$ 40 mil, R$ 946 a menos por mês.

## O que cumpre

- Telecomunicação, luz e (desde janeiro de 2026) combustível não passam da geral.
- Na compra de outro estado, o consumidor paga a alíquota do Acre (19%) de qualquer jeito.
- ITCMD: herança no máximo 7% e doação no máximo 8% (teto do Senado), faixa por faixa (provado para
  todo valor).
- Previdência: 14% (o piso da EC 103 para quem tem déficit), e o Estado paga o dobro.
- Dívida líquida de 13% da receita (limite 200%). Saúde 15,82% (mínimo 12%). Resultado primário de
  R$ 288,5 milhões, acima da meta de R$ 200,1 milhões.
- Pessoal abaixo de 49%, mas acima do prudencial (achado 1).

## Comparação com os vizinhos

- Carro de R$ 100 mil: R$ 2.000 em Rio Branco, R$ 2.400 no Recife (2028), R$ 3.000 em Fortaleza
  (150 cv). O Acre não tem alíquota menor para locadora.
- Herança de R$ 1 milhão para um filho: R$ 38.000 no Acre, R$ 45.400 em Pernambuco.
- A comparação com Amazonas, Rondônia e Roraima está nas notas desses estados.

## O que não conferimos

- O que a Sefaz cobrou de fato do combustível entre 2022 e 2026 e do carro de 20 anos em 2026.
- O regulamento do ICMS (a lista da cesta básica a 17% e os benefícios por decreto).
- A lei da cota do ICMS das cidades.
- Se o Acre aderiu ao Propag (LC 212/2025); não está no Regime de Recuperação Fiscal que
  conhecemos, mas não procuramos.
- A base da contribuição extraordinária de 12% (lemos "mesma base"; a lei não diz).
- Se o subsídio vitalício de ex-governador ainda é pago.
