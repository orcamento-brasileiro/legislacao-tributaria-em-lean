# Ceará: as regras fiscais em Lean

Módulo: [Legislacao/Estados/CE.lean](../Legislacao/Estados/CE.lean). Ele importa `Estados.PE` para
comparar os dois estados. 33 teoremas, sem `sorry` nem `axiom`. Conferido com
`lake env lean Legislacao/Estados/CE.lean` em 31/12/2026. Dois teoremas falsos numa cópia foram
recusados: "número e extenso do ITCD dão o mesmo" e "aposentado nunca paga".

O site da Sefaz-CE tem o certificado quebrado e não abriu. Lemos então:
- o BELT, banco de leis da Assembleia, tirando o riscado;
- a coletânea oficial de leis complementares da Assembleia (INESP);
- a página do Diário Oficial anexada ao processo da Lei 18.305/2023.

**O BELT está desatualizado em vários pontos**, como mostra o achado 1.

## Leis lidas

| Assunto | Texto | Onde |
|---|---|---|
| ICMS | Lei 12.670/1996, art. 44 (alíquotas e FECOP no § 5º) | [BELT](https://belt.al.ce.gov.br/index.php/legislacao-do-ceara/organizacao-tematica/orcamento-financas-e-tributacao/item/6176-lei-n-12-670-de-30-12-96-d-o-de-30-12-96) |
| ICMS geral de 20% | Lei 18.305/2023 (DOE de 15/2/2023), que também reescreve o art. 1º da Lei 18.154/2022 | [Assembleia, processo com a página do DOE](https://www2.al.ce.gov.br/legislativo/legislacao5/leis2023/9033) |
| Cota do ICMS das cidades | Lei 12.612/1996 com a Lei 14.023/2007, art. 1º | [IPECE (cópia do DOE)](https://www.ipece.ce.gov.br/wp-content/uploads/sites/45/2016/06/LeiN14023_17_12_2007.pdf) |
| Congelamento de 2021 | Lei 17.540/2021 | [BELT](https://belt.al.ce.gov.br/index.php/legislacao-do-ceara/organizacao-tematica/orcamento-financas-e-tributacao/item/7467-lei-n-17-540-29-06-2021-d-o-30-06-21) |
| Pesos atuais (o órgão diz) | IPECE, Notas Explicativas do ICMS de 2026 | [IPECE](https://www.ipece.ce.gov.br/wp-content/uploads/sites/45/2026/09/Notas-Explicativas-ICMS-2026.pdf) |
| IPVA | Lei 12.023/1992, arts. 4º e 6º | [BELT](https://belt.al.ce.gov.br/index.php/legislacao-do-ceara/organizacao-tematica/viacao-transportes-desenvolvimento-urbano/item/1093-lei-n-12-023-de-20-11-92-d-o-de-20-11-92) |
| ITCD desde 1º/1/2027 | Lei 20.075, de 21/12/2026 (Diário Oficial de 22/12/2026), arts. 3º, 9º, 25, 26, 70 e 71 | [LegisWeb](https://www.legisweb.com.br/legislacao/?id=506852), lido em 31/12/2026 |
| ITCD até 31/12/2026 | Lei 15.812/2015, arts. 8º, 16 e 17 | [BELT](https://belt.al.ce.gov.br/index.php/legislacao-do-ceara/organizacao-tematica/orcamento-financas-e-tributacao/item/3589-lei-n-15-812-de-20-07-15-d-o-23-07-15) |
| Previdência | LC 12/1999, art. 5º, na redação da LC 167/2016 | [Assembleia, Leis Complementares vol. V (INESP)](https://www.al.ce.gov.br/publicacoes-inesp/downloads/pelo-id/28); [LC 12 no BELT](https://belt.al.ce.gov.br/index.php/legislacao-do-ceara/organizacao-tematica/seguridade-social-e-saude/item/5317-lei-complementar-n-12-de-23-06-99-do-28-06-99) |
| Aposentado acima de 2 salários mínimos | LC 210/2019, art. 3º, parágrafo único | [BELT](https://belt.al.ce.gov.br/index.php/legislacao-do-ceara/organizacao-tematica/trabalho-administracao-e-servico-publico/item/6954-lei-complementar-n-210-19-12-19-d-o-19-12-19) |
| Anistia | Lei 19.915/2026, art. 2º | [BELT](https://belt.al.ce.gov.br/index.php/legislacao-do-ceara/organizacao-tematica/viacao-transportes-desenvolvimento-urbano/item/11772-lei-n-19-915-de-28-de-outubro-de-2026-d-o-28-10-26) |
| Pessoal, dívida, saúde, educação | RGF (Anexos 1 e 2) do 3º quadrimestre e RREO Anexo 14 de 2024 e 2025 | [Siconfi, API do Tesouro](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf?an_exercicio=2025&in_periodicidade=Q&nr_periodo=3&co_tipo_demonstrativo=RGF&no_anexo=RGF-Anexo%2001&co_esfera=E&co_poder=E&id_ente=23) |

Usamos uma Ufirce de R$ 6,29872 para 2026. O valor vem da IN Sefaz 152/2025, que não abrimos porque
o site da Sefaz não abriu. Conferimos o número em um ato do TJCE.

## O que achamos

**1. A lei do ICMS no site da Assembleia mostra alíquotas que não valem mais.**
- **O BELT mostra** o art. 44 da Lei 12.670 com estas alíquotas:
  - geral de 17%;
  - energia e gasolina a 25%;
  - comunicação a 28%.
- **O que vale:** a Lei 18.305/2023 pôs a geral em 20% desde 1º/1/2024. A mesma lei reescreveu a
  Lei 18.154/2022, que põe combustível, energia e comunicação na geral.
- **Nossa leitura:** quem lê a lei principal no site oficial vê uma conta de luz a 25%. A LC 194
  proíbe isso. Numa conta de R$ 200, a diferença é de R$ 10.
- **Também desatualizada no BELT:** a LC 12/1999, que mostra o servidor pagando 11% (hoje são 14%).
- **Achado à parte:** o art. 44 nunca foi reescrito. A regra certa mora numa lei separada.

**2. ICMS educacional: o modelo funciona e a conta fecha.**
- **A Constituição diz** (art. 158, desde a EC 108/2020): 25% do ICMS é das cidades. Dessa parte,
  pelo menos 65% vai pela economia de cada cidade, e pelo menos 10 pontos pela aprendizagem.
- **O órgão diz** (IPECE, 2026), dividindo a parte das cidades:

  | Critério | Peso |
  |---|---|
  | Economia (valor adicionado) | 65% |
  | Educação: aprovação e notas do 2º e do 5º ano | 18% |
  | Saúde: mortalidade infantil | 15% |
  | Meio ambiente | 2% |

- **A lei de 2007 diz:** 75% pela economia, 18% pela educação, 5% pela saúde e 2% pelo meio
  ambiente. Os pesos novos vêm da Lei 17.320/2020, que não lemos (o IPECE a cita).
- **Provado:**
  - Os pesos somam 100% e cumprem a Constituição.
  - Se cada indicador reparte 100% entre as cidades, o índice final também reparte 100%, para
    qualquer número de cidades. Nada some no caminho.
- **Em dinheiro:** de cada R$ 100 de ICMS, R$ 25 são das cidades. Desses, R$ 4,50 se dividem pela
  nota da educação. Uma cidade com 0,5% de tudo que passa a ter 1% da parte da educação ganha
  R$ 900 mil por ano a mais, para cada R$ 1 bilhão que vai às cidades.
- **Lei 17.540/2021:** congelou o índice de educação de 2020 para o repasse de 2021, por causa da
  pandemia.

**3. ITCD: até 2026, o número e o extenso não batiam.**
- **A lei antiga dizia:** a faixa de 4% da doação ia "até 150.000 (cem mil)". A seguinte começava
  "acima de 150.000 (cinquenta mil)".
- **Em dinheiro:** numa doação de 150 mil Ufirces (R$ 944.808), a leitura pelos números dava 5.500
  Ufirces de imposto, e a leitura pelo extenso dava 6.500. A diferença é de R$ 6.298,72.
- **A lei nova diz:** "150.000 (cento e cinquenta mil)". Segue os números, como já fazíamos no módulo.

**4. ITCD: progressivo pelo total da herança, não pelo quinhão.**
- **A lei diz** (Lei 20.075/2026, art. 26, § 1º): a alíquota se define pela "soma do valor da
  totalidade dos bens". A lei antiga já dizia o mesmo.
- **A Constituição diz** (desde a EC 132): o imposto é progressivo "em razão do valor do quinhão".
- **Em dinheiro:** uma herança de R$ 2,52 milhões (400 mil Ufirces) com quatro filhos paga 30.600
  Ufirces pelo total e 26.400 pelos quinhões. São uns R$ 26 mil a mais.
- **Nossa leitura:** a lei nova, escrita três anos depois da emenda, manteve a regra do total.
  Pernambuco já usa o quinhão.
- **Doações:** a lei nova soma as doações do mesmo doador à mesma pessoa em 12 meses. Provado: dentro
  de 12 meses, fatiar não muda o imposto.

**5. ITCD: herdar custa quase o dobro de receber em vida.**
- **Em Ufirces:** os mesmos 100 mil Ufirces (R$ 629.872) pagam 3.500 como doação e 6.600 como
  herança. A herança chega a 8% em R$ 252 mil.
- **Em reais:** uma herança de R$ 1 milhão paga R$ 71.181,79 no Ceará e R$ 45.400 em Pernambuco.

**6. IPVA: degraus de potência.**
- **A lei diz:** o carro paga 2,5% até 100 cv, 3% até 180 cv e 3,5% acima.
- **Em dinheiro:** o mesmo carro de R$ 100 mil paga R$ 2.500 com 100 cv e R$ 3.000 com 101 cv. Um
  cavalo custa R$ 500 por ano.
- **Na moto:** de R$ 15 mil, paga R$ 300 com 125 cc e R$ 450 com 126 cc.
- **Outros degraus:** a locadora paga 1%. Um carro de R$ 20 mil paga R$ 500 com 15 anos e nada com
  16.

**7. IPVA: o Ceará cumpre a EC 137 com folga.** Pela lei, todo veículo de rua com mais de 15 anos
é isento. A emenda pede 20.

**8. Previdência: o aposentado paga a partir de 2 salários mínimos.**
- **A lei diz:**
  - Desde 2019 o servidor paga 14% sobre tudo. O Estado paga 28%, o dobro.
  - A LC 167/2016 cobrava do aposentado só acima do teto do INSS.
  - A LC 210/2019 passou a cobrar acima de 2 salários mínimos (R$ 3.242 em 2026), usando o
    art. 149, § 1º-A da Constituição.
- **Por que pode:** o fundo tem déficit (R$ 1,41 bilhão em 2025).
- **Em dinheiro:** um aposentado de R$ 5 mil paga R$ 246,12 por mês no Ceará. Na União, não pagaria
  nada. No teto do INSS (R$ 8.475,55), paga R$ 732,70.
- **Reta contra tabela:** a reta de 14% cobra menos que a tabela da União acima de R$ 21,2 mil. Em
  R$ 30 mil, o servidor paga R$ 4.200, contra R$ 4.443,14 na União.
- **O órgão diz:** isso não descumpre a EC 103 (art. 9º, § 4º). Para quem tem déficit, alíquota única
  de 14% basta ([Portaria MTP 1.467/2022](https://www.gov.br/previdencia/pt-br/assuntos/rpps/legislacao-dos-rpps/portarias), art. 11).
- **O STF:** julgou a LC 167 válida (ADI 5944, pelo que achamos na busca; não lemos o acórdão).

**9. Anistia: atrasar sai de graça.**
- **A lei diz:** a Lei 19.915/2026 dá 100% de desconto em multa e juros para quem paga à vista.
- **Provado:** quem atrasou paga então o mesmo que quem pagou em dia. O atraso virou empréstimo sem
  juros.
- **Contexto:** é o terceiro programa desde 2023 (Leis 18.615/2023 e 19.482/2025).

**10. Uma conta que não fecha no relatório de 2024.**
- **O relatório:** o RREO Anexo 14 de 2024 diz "−0,03" em "% em relação à meta" do resultado
  primário.
- **A conta:** R$ 22.050.879,16 divididos por −R$ 634.143.000 dão −3,48%.
- **Nossa leitura:** faltou multiplicar por 100. Em 2025 o mesmo campo veio certo (46,84).

**11. Contas de 2025 (Siconfi): o Ceará cumpre tudo.**
- Pessoal do Executivo: 40,92% da receita (limite 49%). Em 2024 foram 43,54%.
- Dívida líquida: 30,25% da receita (limite 200%). Em 2024 foram 33,06%.
- Educação: 25,17% (mínimo 25%), uma folga de R$ 57 a 62 milhões. Em 2024 foram 25,33%.
- Saúde: 16,09% (mínimo 12%).
- Resultado primário: −R$ 1,23 bilhão, contra uma meta de −R$ 2,63 bilhões.

## Comparado com Pernambuco

| | Ceará | Pernambuco |
|---|---|---|
| ICMS geral | 20% | 20,5% |
| Cigarro / bebida | 28% / 28% | 29% / 27% |
| IPVA do carro novo de R$ 100 mil (150 cv) | R$ 3.000 | R$ 2.400 (2028) |
| Carro velho isento | acima de 15 anos | lei ainda cobra R$ 120 acima de 20 |
| Herança de R$ 1 milhão, um herdeiro | R$ 71.181,79 | R$ 45.400 |
| ITCMD progressivo por quinhão (EC 132) | não (pelo total) | sim |
| Aposentado paga a partir de | 2 salários mínimos | não conferido |

## O que não conferimos

- A Lei 17.320/2020, que mudou os pesos do ICMS das cidades. Usamos os pesos que o IPECE publica.
- A LC 37/2003 (FECOP), que reparte o adicional de 2 e 3 pontos.
- A redação atual da lei do IPVA. O BELT a mostra com última mudança em 2017. A isenção do carro
  elétrico (art. 4º, IX) pode ter mudado: a imprensa fala de cobrança dos híbridos, e não achamos a
  lei.
- A IN Sefaz 152/2025 (valor da Ufirce), por causa do certificado do site da Sefaz.
- O ICMS da gasolina e do diesel: desde 2023 ele é um valor fixo por litro, igual no país (LC 192).
  O FECOP da gasolina não foi modelado.
- Os benefícios por decreto (FDI e outros) e os convênios do Confaz.
- Se o Ceará aderiu ao Propag ou ao Regime de Recuperação Fiscal, e se tem teto de gastos próprio.
- O acórdão da ADI 5944.
- O Diário Oficial com a Lei 20.075/2026: o BELT ainda não a tem, e a lemos no LegisWeb.
- A isenção da lei nova (quinhão de até 7 mil Ufirces, ou 10 mil para quem está no CadÚnico) não está
  no modelo.

## Para o README

### 3Y. Ceará ([Legislacao/Estados/CE.lean](Legislacao/Estados/CE.lean), [notas](estados/CE.md))

Lidos em 15/12/2026, no BELT, na coletânea oficial da Assembleia e no Diário Oficial: Lei
12.670/1996 com a Lei 18.305/2023 (ICMS), Lei 12.612/1996 com a Lei 14.023/2007 (cota do ICMS das
cidades), Lei 12.023/1992 (IPVA), Leis 15.812/2015 e 20.075/2026 (ITCD), LC 12/1999 com
as LC 167/2016 e 210/2019 (previdência), Lei 19.915/2026 (anistia). Também o Siconfi de 2024 e 2025. 33 teoremas, sem
`sorry`.

**A lei diz:**
- ICMS geral de 20%. Bebida, cigarro e arma pagam 28%, com 3 pontos do fundo de pobreza (FECOP).
  Combustível, energia e comunicação pagam a geral (Lei 18.154).
- Da parte das cidades no ICMS, 18% se dividem pela aprendizagem, 15% pela saúde, 2% pelo meio
  ambiente e 65% pela economia.
- IPVA de 2,5% a 3,5% conforme a potência, isento acima de 15 anos.
- ITCD de 2% a 8% em Ufirces, pela soma da herança inteira.
- Servidor paga 14%; aposentado paga a partir de 2 salários mínimos.

**Provado:**
- Os pesos do ICMS educacional somam 100%, cumprem a Constituição e repartem exatamente 100% entre
  quaisquer cidades. De cada R$ 100 de ICMS, R$ 4,50 se dividem pela nota da educação.
- Um cavalo a mais (100 → 101 cv) custa R$ 500 de IPVA num carro de R$ 100 mil.
- Nas doações, número e extenso da lei que valeu até 2026 davam R$ 6.298,72 de diferença.
- Quatro filhos pagam 30.600 Ufirces pela regra do total e 26.400 pelos quinhões.
- O aposentado de R$ 5 mil paga R$ 246,12, e o da União nada.
- Com a anistia de 2026, atrasar o imposto custa o mesmo que pagar em dia.
- Em 2025, pessoal ficou em 40,9% da receita, dívida em 30,3% e educação em 25,17%.

**Nossa leitura:**
- O ITCD progressivo pelo total, e não pelo quinhão, não segue a EC 132.
- O texto da lei do ICMS no site da Assembleia ainda mostra 17% de geral e a luz a 25%.
- O relatório de 2024 errou o percentual da meta (−0,03 em vez de −3,48).

**Falta:** a Lei 17.320/2020 (pesos novos), a LC 37 do FECOP, a lei do IPVA atualizada
(elétricos), os benefícios por decreto e Propag/RRF.
