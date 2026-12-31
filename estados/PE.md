# Pernambuco: as regras fiscais em Lean

Módulo: [Legislacao/Estados/PE.lean](../Legislacao/Estados/PE.lean). 24 teoremas, sem `sorry` nem
`axiom`. Conferido com `lake env lean Legislacao/Estados/PE.lean` em 15/12/2026. Um teorema falso
numa cópia (ITCMD de R$ 800 mil = 0) foi recusado.

Os textos foram lidos em 15/12/2026, com o riscado tirado. No site da Sefaz-PE, o texto revogado
vem marcado por classes de estilo (`A154RedaoAnteriorTabela`, `msoDel`) além de `<strike>`, e as
duas coisas saíram.

## Leis lidas

| Assunto | Texto | Onde |
|---|---|---|
| ICMS | Lei 15.730/2016 (arts. 15, 16, 18, 18-A, 18-B, 40-C; Anexos 1 e 2) | [Sefaz-PE](https://www.sefaz.pe.gov.br/Legislacao/Tributaria/Documents/Legislacao/Leis_Tributarias/2016/Lei15730_2016.htm) |
| Fundo de pobreza (FECEP) | Lei 12.523/2003, art. 2º | [Sefaz-PE](https://www.sefaz.pe.gov.br/Legislacao/Tributaria/Documents/Legislacao/Leis_Tributarias/2003/Lei12523_2003.htm) |
| IPVA | Lei 10.849/1992 (arts. 2º-B, 12-A a 12-H, 13-B a 13-E, 15-A), com a Lei 19.361/2026 | [Sefaz-PE](https://www.sefaz.pe.gov.br/Legislacao/Tributaria/Documents/Legislacao/Leis_Tributarias/1992/Lei10849_92.htm) |
| ITCMD | Lei 13.974/2009, refeita pela LC 563/2025 (Anexos 2 e 3, desde 1º/1/2026) | [Lei 13.974](https://www.sefaz.pe.gov.br/Legislacao/Tributaria/Documents/Legislacao/Leis_Tributarias/2009/Lei13974_2009.htm), [LC 563](https://www.sefaz.pe.gov.br/Legislacao/Tributaria/Documents/Legislacao/Leis_Complementares_Estadual/2025/LCE563_2025.htm) |
| Previdência | LC 423/2019 (muda a LC 28/2000: arts. 70, 71, 76) | [Funape](https://www.funape.pe.gov.br/images/legislacao/leis-complementares/2019/LEI_COMPLEMENTAR_423_2019.pdf) |
| IPVA de carro velho | EC 137/2025 (art. 155, § 6º, III, "e") | [Câmara, publicação original](https://www2.camara.leg.br/legin/fed/emecon/2025/emendaconstitucional-137-9-dezembro-2025-798457-publicacaooriginal-177326-pl.html) |
| Quem é "veículo de passageiros" | Código de Trânsito, art. 96 | [Senado](https://legis.senado.leg.br/norma/551379/publicacao/15716523) |
| Pessoal, dívida, saúde, educação | RGF (Anexos 1 e 2) do 3º quadrimestre e RREO Anexo 14 de 2024 e 2025 | [Siconfi, API do Tesouro](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf?an_exercicio=2025&in_periodicidade=Q&nr_periodo=3&co_tipo_demonstrativo=RGF&no_anexo=RGF-Anexo%2001&co_esfera=E&co_poder=E&id_ente=26) |

O site da Assembleia (`legis.alepe.pe.gov.br`) não respondeu. Usamos o texto consolidado da Sefaz,
que é o que o órgão publica.

## O que achamos

**1. Fundo de pobreza em combustível.**
- **A lei diz:** a Lei 12.523 cobra 2 pontos a mais de ICMS para o FECEP sobre etanol e gasolina,
  além de cigarro, bebida e refrigerante.
- **A Constituição diz:** o ADCT (art. 82, § 1º) só deixa cobrar esse adicional "sobre os produtos e
  serviços supérfluos". A LC 194/2022 diz que combustível é essencial.
- **Nossa leitura:** a cobrança em combustível não combina com as duas. Os 15,52% do etanol já têm
  2 pontos de fundo. Num tanque de R$ 200, são R$ 4.
- **O STF:** não procuramos decisão sobre o FECEP de Pernambuco.

**2. O degrau do carro popular.** O carro 1.0 com preço até R$ 50 mil paga 20,5% de ICMS. Acima
disso, paga 22,5%. Um carro de R$ 50.000 paga R$ 10.250; com um centavo a mais, R$ 11.250. **Um
centavo custa R$ 1.000.** O limite é de 2018 e a lei não manda corrigir. Com a inflação, cada vez
menos carros cabem nele.

**3. IPVA de carro velho contra a EC 137.**
- **A emenda:** desde dezembro de 2025, veículo de passageiros com 20 anos ou mais não paga IPVA.
- **A lei de PE:** o texto da Sefaz em 15/12/2026 ainda cobra um valor fixo de R$ 120 por carro e
  R$ 72 por moto com mais de 20 anos. O carro com exatamente 20 anos cai na regra comum: um de
  R$ 15 mil pagaria R$ 360.
- **Nossa leitura:** moto também é veículo de passageiros (Código de Trânsito, art. 96). A emenda
  só deixa de fora ônibus, micro-ônibus e reboques.
- **O órgão:** não conferimos se a Sefaz já deixou de cobrar na prática.

**4. Degraus do IPVA.** O carro a gás (GNV) paga 1,5% até R$ 100 mil e 2,4% acima. Um centavo a
mais custa R$ 900. O elétrico não paga até R$ 150 mil e paga 2,4% acima, a partir de 2028. Um
centavo a mais custa R$ 3.600.

**5. Locadora paga 0,75%.** A lei reduz a base para 75% **e** põe alíquota de 1%. Ela não diz que
um benefício exclui o outro, então somam. O mesmo carro de R$ 100 mil paga R$ 2.400 de uma pessoa e
R$ 750 de uma locadora.

**6. ITCMD: doar aos poucos sai de graça.**
- **A lei diz:** a lei nova (desde 2026) é progressiva por herdeiro, como manda a EC 132. A tabela
  com "parcela a deduzir" dá exatamente a conta faixa por faixa (provado para qualquer valor).
- **O problema:** a isenção de R$ 80 mil vale "no ano civil". A LC 227/2026 (art. 155) manda somar
  as doações no prazo que o estado definir, e PE não definiu prazo nenhum.
- **Em dinheiro:** doar R$ 800 mil de uma vez paga R$ 29.400. Dez doações de R$ 80 mil, uma por
  ano, não pagam nada.

**7. Previdência: reta de 14%.** O servidor paga 14% sobre tudo. A União usa faixas de 7,5% a 22%.
- Com R$ 3 mil, o servidor de PE paga R$ 420 e o federal R$ 248,60.
- No teto do serviço público (R$ 46.366,19), PE cobra R$ 6.491,27 e a União R$ 7.552,71.
- A virada fica perto de R$ 21,2 mil.
- A EC 103 proíbe alíquota "inferior à da União" a quem tem déficit, e PE tem: o fundo antigo ficou
  R$ 4,1 bilhões no vermelho em 2025. **O órgão diz** que alíquota única de 14% basta
  ([Portaria MTP 1.467/2022](https://www.gov.br/previdencia/pt-br/assuntos/rpps/legislacao-dos-rpps/portarias), art. 11): PE cumpre.
- O Estado paga 14% no fundo novo e 28% no antigo, dentro da regra de 1 a 2 vezes.

**8. Contas de 2025 (Siconfi): PE cumpre tudo.**
- Pessoal do Executivo: 41,31% da receita (limite 49%, alerta 44,1%).
- Dívida líquida: 31,75% da receita (limite 200%).
- Saúde: 15,76% (mínimo 12%).
- Educação: 25,20% (mínimo 25%). A folga é pequena: de R$ 59 a 99 milhões num gasto de R$ 10
  bilhões. Em 2024 foram 25,87%.
- Resultado primário: −R$ 1,23 bilhão, contra uma meta de −R$ 1,70 bilhão. Em 2024 foi
  +R$ 1,21 bilhão.

## O que cumpre

- Energia e telecomunicação pagam a alíquota geral (20,5%), como mandam a LC 194 e o Tema 745 do
  STF.
- Nenhuma alíquota de ICMS passa de 29% (cigarro).
- Na compra de outro estado, o consumidor paga a alíquota de PE de qualquer jeito. A alíquota entre
  estados só divide o dinheiro (módulo `Icms`).
- ITCMD: no máximo 8% (teto do Senado), e progressivo pelo quinhão. Uma herança de R$ 2 milhões
  paga R$ 125.400 com um herdeiro e R$ 45.600 com quatro.

## O que não conferimos

- Os aposentados: a LC 28/2000 consolidada está no site da Assembleia, que não respondeu. Não
  sabemos se PE cobra a partir do salário mínimo (CF, art. 149, § 1º-A) ou do teto do INSS.
- A lei da cota do ICMS das cidades (critérios de PE).
- O PERC, o parcelamento da LC 563/2025.
- Se PE aderiu ao Propag ou ao Regime de Recuperação Fiscal, e se tem teto de gastos próprio.
- Os benefícios fiscais por decreto e convênio do Confaz (Prodepe e outros). Só olhamos a lei.
- O ICMS da gasolina e do diesel: desde 2023 ele é um valor fixo por litro, igual no país (LC 192).
  O FECEP da gasolina entra nesse valor e não foi modelado.
- O que a Sefaz cobra de fato no IPVA de carro velho em 2026.

## Para o README

### 3X. Pernambuco ([Legislacao/Estados/PE.lean](Legislacao/Estados/PE.lean), [notas](estados/PE.md))

Lidos em 15/12/2026, no site da Sefaz-PE: Lei 15.730/2016 (ICMS), Lei 12.523/2003 (FECEP), Lei
10.849/1992 (IPVA), Lei 13.974/2009 com a LC 563/2025 (ITCMD). Também a LC 423/2019 (previdência,
site da Funape), a EC 137/2025 e o Siconfi de 2024 e 2025. 24 teoremas, sem `sorry`.

**A lei diz:**
- ICMS geral de 20,5%. Cigarro paga 29% e bebida 27%, com 2 pontos do fundo de pobreza (FECEP), que
  também incide em refrigerante, etanol e gasolina. Energia e telecomunicação pagam a geral.
- IPVA: carro 2,4%, moto 2%, ônibus e caminhão 1%. Piso de R$ 120 (moto R$ 72), e esse mesmo valor
  fixo acima de 20 anos. Elétrico isento até R$ 150 mil.
- ITCMD (desde 2026): isento até R$ 80 mil por herdeiro, depois 2%, 4%, 6% e 8%, faixa por faixa.
- Servidor paga 14% sobre tudo; o Estado paga 14% ou 28%.

**Provado:**
- Energia, telecomunicação e etanol não passam da alíquota geral (LC 194).
- Um centavo acima de R$ 50 mil no carro 1.0 custa R$ 1.000 de ICMS.
- No GNV, um centavo acima de R$ 100 mil custa R$ 900 de IPVA; no elétrico, acima de R$ 150 mil,
  R$ 3.600.
- A tabela do ITCMD com parcela a deduzir fecha com a conta faixa por faixa, para todo valor.
- Doar R$ 800 mil de uma vez paga R$ 29.400; em dez anos de R$ 80 mil, nada.
- Em 2025, pessoal ficou em 41,3% da receita, dívida em 31,8% e educação em 25,2%, com R$ 59 a 99
  milhões de folga.

**Nossa leitura:**
- A lei ainda cobra R$ 120 de carro e R$ 72 de moto com mais de 20 anos, e a EC 137 proíbe. Moto é
  veículo de passageiros pelo Código de Trânsito.
- O FECEP no etanol e na gasolina não combina com o "supérfluos" do ADCT nem com a LC 194.
- A reta de 14% cobra menos que a tabela da União acima de R$ 21,2 mil, e PE tem déficit.

**Falta:** a regra dos aposentados (LC 28 consolidada, site da Assembleia fora do ar), a cota do
ICMS das cidades, os benefícios por decreto, Propag/RRF e o que a Sefaz cobra de fato do carro
velho.
