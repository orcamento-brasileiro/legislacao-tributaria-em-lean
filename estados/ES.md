# Espírito Santo: as regras fiscais em Lean

Módulo: [Legislacao/Estados/ES.lean](../Legislacao/Estados/ES.lean). 29 teoremas, sem `sorry` nem
`axiom`. Conferido com `lake env lean Legislacao/Estados/ES.lean` em 15/12/2026. Um teorema falso
numa cópia (carro de R$ 20 mil e 15 anos paga R$ 401) foi recusado.

Os textos foram lidos em 15/12/2026 no texto compilado da Assembleia Legislativa (ALES), que marca
o revogado com `<s>` (riscado), e conferidos com o consolidado da Sefaz-ES (PDF), que deixa a
"redação anterior" no meio do texto, com a data em que deixou de valer. As duas coisas saíram.

## Leis lidas

| Assunto | Texto | Onde |
|---|---|---|
| ICMS | Lei 7.000/2001 (arts. 20 e 20-A) | [ALES](https://www3.al.es.gov.br/Arquivo/Documents/legislacao/html/LEI70002001.html), [Sefaz-ES](https://sefaz.es.gov.br/media/Legisla%C3%A7%C3%A3o/Destaques/document-send-php-7.pdf) |
| IPVA | Lei 6.999/2001 (arts. 6º e 12), com a Lei 12.321/2024 | [ALES](https://www3.al.es.gov.br/Arquivo/Documents/legislacao/html/LEI69992001.html), [Lei 12.321](https://www3.al.es.gov.br/Arquivo/Documents/legislacao/html/LEI123212024.html) |
| ITCMD | Lei 10.011/2013 (arts. 7º, 10 e 12) | [ALES](https://www3.al.es.gov.br/Arquivo/Documents/legislacao/html/LEI100112013.html), [Sefaz-ES](https://sefaz.es.gov.br/Media/Sefaz/Legisla%C3%A7%C3%A3o/Legislacao-em-Destaque/LEI%20N.%C2%B0%2010.011.pdf) |
| VRTE de 2026 (R$ 4,9383) | Aviso da Sefaz-ES | [Sefaz-ES](https://sefaz.es.gov.br/Noticia/governo-do-estado-informa-novo-valor-para-a-vrte-em-2026) |
| Previdência | LC 282/2004 (art. 40) | [ALES](https://www3.al.es.gov.br/Arquivo/Documents/legislacao/html/LEC2822004.html) |
| Pessoal, dívida, saúde, educação | RGF (Anexos 1 e 2) do 3º quadrimestre e RREO Anexo 14 de 2025 | [Siconfi, API do Tesouro](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf?an_exercicio=2025&in_periodicidade=Q&nr_periodo=3&co_tipo_demonstrativo=RGF&no_anexo=RGF-Anexo%2001&co_esfera=E&co_poder=E&id_ente=32) |

O PDF da Sefaz da lei do IPVA só lista mudanças até 2022 (falta a Lei 12.321/2024). O texto da
ALES está em dia, e as alíquotas e isenções que usamos são as mesmas nos dois.

## O que achamos

**1. A geral de 17%, e a alta que não valeu.**
- **A lei diz:** 17% no produto comum, a menor geral entre os vizinhos (Minas 18%, Rio 20%, Bahia
  20,5%).
- **A história:** a Lei 11.981, de 6/12/2023, subiu para 19,5%. Dezesseis dias depois, a Lei
  12.020 revogou a alta antes de valer. O PDF da Sefaz ainda mostra os dois números, um embaixo do
  outro ("I - 19,5%" e "I - 17%"); a ALES marca qual vale.
- **Em dinheiro:** num produto de R$ 100, R$ 17 de ICMS no ES e R$ 20,50 na Bahia.

**2. O ES escreveu a LC 194 na lei, mas guardou os números velhos.**
- **A lei diz:** o texto ainda põe energia e comunicação em 25% e o etanol em 27%. O § 7º do
  art. 20 (Lei 12.320/2024) diz que, "enquanto vigorar a LC 194", esses números ficam
  **suspensos** e vale 17%.
- **Provado:** com a LC 194, nenhum produto essencial passa de 17%.
- **Nossa leitura:** se a LC 194 cair, os 25% e 27% voltam sozinhos, sem nova votação. Numa conta
  de luz de R$ 200, de R$ 34 para R$ 50 de ICMS.

**3. O leite e a cachaça de fora pagam mais.**
- **A lei diz:** o leite paga 12%, "exceto" o longa vida feito noutro estado, que fica nos 17%. A
  cachaça e o vinho artesanais feitos no ES pagam 17% (19% com o fundo de pobreza); os outros,
  25% mais 2.
- **Em dinheiro:** numa caixa de 12 litros de R$ 60, R$ 7,20 de ICMS no leite capixaba e R$ 10,20 no
  de fora.
- **Nossa leitura:** a Constituição (art. 152) proíbe o estado de tratar diferente um produto "em
  razão de sua procedência". Não procuramos decisão do STF sobre estas regras do ES.

**4. Locadora: 1% só se emplacou primeiro no ES.**
- **A lei diz:** o carro de locadora paga 1%, "desde que tenha sido realizado o primeiro
  emplacamento" no ES.
- **Em dinheiro:** num carro de R$ 100 mil, R$ 1.000 se veio emplacado do ES e R$ 2.000 se veio de
  outro estado.
- **Nossa leitura:** é a mesma questão da procedência (art. 152).

**5. ITCMD de 4% para todos, sem progressividade.**
- **A lei diz:** "A alíquota do imposto é de quatro por cento" (art. 12). Uma só, para qualquer
  valor.
- **A Constituição diz:** desde a EC 132/2023, o imposto "será progressivo" (art. 155, § 1º, VI).
- **Nossa leitura:** o ES não cumpre. Provamos que dividir a herança entre herdeiros não muda nada
  e que R$ 10 milhões pagam a mesma proporção que R$ 100 mil.
- **O que não conferimos:** a imprensa fala de uma emenda à Constituição estadual de julho de 2026
  sobre isso; não a lemos, e a lei do ITCMD, nos dois sites, continua com 4%.

**6. Degraus do ITCMD.**
- Doação até 5.000 VRTEs (R$ 24.691,50 em 2026) é isenta. Com um centavo a mais, paga R$ 987,66
  sobre tudo.
- Herança de um imóvel só, até 20.000 VRTEs (R$ 98.766): com um centavo a mais, R$ 3.950,64.
- As doações se somam "dentro de cada ano civil". Duas doações de R$ 24 mil, uma em dezembro e
  outra em janeiro, não pagam nada; no mesmo ano, pagam R$ 1.920. A LC 227/2026 deixa o prazo para
  o estado, e o ano civil deixa a virada do ano como atalho.

**7. Aposentado paga como na União, mesmo com déficit.**
- **A lei diz:** o servidor paga 14% sobre tudo. O aposentado paga 14% só sobre o que passa do
  teto do INSS (R$ 8.475,55).
- **Em dinheiro:** o aposentado com R$ 6 mil não paga nada no ES nem na União; em Goiás, R$ 427,50;
  no DF, R$ 481,69. Com R$ 10 mil, paga R$ 213,42 no ES.
- **A Constituição** (art. 149, § 1º-A) deixaria cobrar a partir do salário mínimo, porque o ES tem
  déficit: o fundo financeiro ficou R$ 2,96 bilhões no vermelho em 2025. O ES não cobra, e o
  Estado cobre a diferença do fundo (LC 282, art. 40, § 1º).
- O Estado paga 14% pelo servidor antigo (uma vez o que ele paga) e 22% pelo novo, até o teto. As
  duas partes ficam dentro da regra de 1 a 2 vezes.

**8. Dívida líquida negativa.**
- **O órgão diz:** o RGF declara dívida consolidada líquida de −R$ 14,73 bilhões, −52,5% da
  receita. A dívida bruta é R$ 8,29 bilhões e as deduções (caixa e créditos) somam R$ 23,02 bilhões.
- **Nossa leitura:** o ES tem mais dinheiro guardado do que deve. O número negativo não é erro: é
  a conta da LRF quando o caixa passa da dívida.

## O que cumpre

- O fundo de pobreza (2 pontos) só pega bebida alcoólica e fumo, que não são essenciais.
- Energia até 50 kWh paga 12%. Acima, 17%. Um kWh a mais, na passagem de 50 para 51, custa R$ 2,67
  (tarifa de exemplo de R$ 1 por kWh).
- IPVA: carro 2%, moto, ônibus e caminhão 1%, isento acima de 15 anos. A lei vai além da EC 137, e
  provamos que as duas contas dão sempre o mesmo valor. Um carro de R$ 100 mil paga R$ 2.000 no ES,
  R$ 2.500 na Bahia e R$ 4.000 no Rio e em Minas.
- Pessoa com deficiência: isenta até R$ 100 mil. Um centavo a mais custa R$ 2.000 (degrau).
- Contas de 2025 (Siconfi):
  - Pessoal do Executivo: 35,41% da receita, bem abaixo do alerta (44,1%).
  - Saúde: 16,46% (mínimo 12%).
  - Educação: 25,28% (mínimo 25%). Folga de R$ 64 a 67 milhões num gasto de R$ 5,9 bilhões.
  - Resultado primário: −R$ 440 milhões, melhor que a meta de −R$ 1,57 bilhão.

## Comparação com os vizinhos

| | ES | Minas | Rio | Bahia |
|---|---|---|---|---|
| ICMS geral | 17% | 18% | 20% | 20,5% |
| IPVA, carro de R$ 100 mil | R$ 2.000 | R$ 4.000 | R$ 4.000 | R$ 2.500 |
| ITCMD, herança de R$ 1 milhão | R$ 40.000 | R$ 50.000 | | R$ 80.000 |
| Aposentado com R$ 6 mil | zero | | zero | |

## O que não conferimos

- A emenda à Constituição estadual de 2026 sobre o ITCMD progressivo, de que fala a imprensa.
- Se há decisão do STF sobre o leite longa vida e a cachaça artesanal.
- O regulamento do ICMS: se a faixa de 50 kWh vale para a conta inteira (nossa leitura).
- Os militares (o RREO mostra outro déficit, de R$ 1,25 bilhão, nas pensões e inativos militares).
- Propag e Regime de Recuperação Fiscal: o ES não está no RRF; não conferimos o Propag.
- O Fundo Soberano do ES e os benefícios fiscais por decreto e convênio do Confaz (Invest-ES,
  Fundap).
- O ICMS da gasolina e do diesel, que desde 2023 é um valor fixo por litro (LC 192).
