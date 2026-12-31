# Paraíba: as regras fiscais em Lean

Módulo: [Legislacao/Estados/PB.lean](../Legislacao/Estados/PB.lean). 34 teoremas, sem `sorry` nem
`axiom`. Conferido com `lake env lean Legislacao/Estados/PB.lean` em 31/12/2026. Um teorema falso
numa cópia (herança de R$ 2 milhões = R$ 129.000 em vez de R$ 129.500) foi recusado.

Os textos foram lidos em 15/12/2026. O site da Secretaria da Fazenda (`receita.pb.gov.br`), que
publica o texto consolidado, recusou a conexão (não respondeu ao pedido seguro). Por isso lemos, no
sistema da Assembleia Legislativa (SAPL da ALPB), a lei original e cada lei que a alterou, e
montamos o texto em vigor à mão. A ALPB guarda as leis como PDF do Diário Oficial; quase todos têm
texto, mas alguns têm páginas só em imagem. Onde a leitura falhou, dizemos.

## Leis lidas

| Assunto | Texto | Onde |
|---|---|---|
| ICMS | Lei 6.379/1996, art. 11 (original) | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/1996/6112/6112_texto_integral.pdf) |
| ICMS: geral de 20% e cesta básica 18% | Lei 12.788/2023, art. 1º e art. 4º, II | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2023/16327/16327_texto_integral.pdf) |
| ICMS: comunicação 28% | Lei 7.598/2004 | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2004/7443/7443_texto_integral.pdf) |
| ICMS: gasolina 27%; revoga a gasolina do inciso IV | Lei 10.507/2015, arts. 1º e 11 | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2015/11740/11740_texto_integral.pdf) |
| ICMS: fumo sai do inciso IV | Lei 10.544/2015 | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2015/12812/12812_texto_integral.pdf) |
| ICMS: fumo 29% | Lei 10.860/2017, art. 5º | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2017/12310/12310_texto_integral.pdf) |
| ICMS: energia 25% | Lei 11.247/2018, art. 1º | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2018/13097/13097_texto_integral.pdf) |
| ICMS: gás 12% e etanol 15,33% | Lei 12.488/2022 | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2022/15897/15897_texto_integral.pdf) |
| Fundo de pobreza (FUNCEP) | Lei 7.611/2004, art. 2º, I | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2004/7459/7459_texto_integral.pdf) |
| FUNCEP: energia acima de 100 kWh | Lei 9.933/2012, art. 2º | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2012/10797/10797_texto_integral.pdf) |
| FUNCEP: armas, barcos, aviões, sauna, luminária, ginástica | Lei 11.265/2018 | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2018/13130/13130_texto_integral.pdf) |
| FUNCEP: tira carro e moto potentes | Lei 11.326/2019 | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2019/13168/13168_texto_integral.pdf) |
| IPVA | Lei 11.007/2017 (arts. 4º, 12, 13) | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2017/12852/12852_texto_integral.pdf) |
| IPVA: moto até 170 cc a 0% | Lei 12.489/2022 | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2022/15898/15898_texto_integral.pdf) |
| IPVA: elétrico isento | Lei 13.347/2024, art. 7º, II | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2024/17053/17053_texto_integral.pdf) |
| IPVA: motorista de aplicativo isento (2027) | Lei 14.747/2026 | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2026/19242/14747.pdf) |
| ITCD | Lei 5.123/1989 (original) | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/1989/4712/4712_texto_integral.pdf) |
| ITCD: faixas e soma do monte (arts. 6º, parágrafo único, e 7º) | Lei 10.507/2015 | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2015/11740/11740_texto_integral.pdf) |
| ITCD: doações no mesmo ano (art. 8º, § 10) | Lei 11.615/2019 | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2019/13564/13564_texto_integral.pdf) |
| ITCD: a tabela de hoje (art. 6º, I e II) | Lei 12.585/2023, art. 2º | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2023/16042/16042_texto_integral.pdf) |
| Previdência | Lei 7.517/2003, art. 13 | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2003/7354/7354_texto_integral.pdf) |
| Previdência: aposentados (art. 13, XV) | Lei 9.939/2012 | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2012/10630/10630_texto_integral.pdf) |
| Previdência: 14%, 28% e 22% | LC 161/2020, art. 2º | [ALPB](https://sapl.al.pb.leg.br/media/sapl/public/normajuridica/2020/13598/13598_texto_integral.pdf) |
| Pessoal, dívida, saúde, educação, resultado | RGF (Anexos 1 e 2) do 3º quadrimestre e RREO Anexo 14 de 2025 | [Siconfi, API do Tesouro](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf?an_exercicio=2025&in_periodicidade=Q&nr_periodo=3&co_tipo_demonstrativo=RGF&no_anexo=RGF-Anexo%2001&co_esfera=E&co_poder=E&id_ente=25) |

As decisões do STF (ADI 7.114 sobre o ICMS da luz e do telefone, ADI 7.716 sobre o FUNCEP) e do
Tribunal de Justiça foram lidas nas anotações que a ALPB põe em cada lei. A data em que o FUNCEP do
telefone acaba veio da notícia do STF ([STF, 4/3/2026](https://noticias.stf.jus.br/postsnoticias/stf-valida-cobranca-extra-de-icms-sobre-telecomunicacao-e-energia-no-rj-e-na-pb-ate-2022/)). Não lemos os acórdãos.

## O que achamos

**1. A lei ainda cobra 25% da luz e 28% do telefone.**
- **A lei diz:** o art. 11 da Lei 6.379 ainda tem energia a 25% (inciso VI) e comunicação a 28%
  (inciso V). O fundo de pobreza põe mais 2 pontos: 27% e 30%.
- **O STF diz** (ADI 7.114, anotada pela ALPB): os incisos V e VI são inconstitucionais a partir de
  2024. Desde então vale a geral, 20%.
- **Nossa leitura:** o texto ficou morto e não foi corrigido. Quem lê a lei no site da Assembleia
  acha uma alíquota que não se cobra mais.

**2. Fundo de pobreza em coisa essencial, e em lâmpada.**
- **A lei diz:** o FUNCEP (Lei 7.611) cobra 2 pontos a mais sobre bebida, cigarro, arma, joia,
  perfume, refrigerante, ração de bicho, luminária, aparelho de ginástica, e também sobre
  gasolina, comunicação e energia acima de 100 kWh.
- **A Constituição diz:** o adicional só pode pegar "supérfluos" (ADCT, art. 82, § 1º), e a
  LC 194/2022 diz que combustível, luz e telefone são essenciais.
- **O STF diz** (ADI 7.716, 4/3/2026, por unanimidade): a cobrança na comunicação era válida quando foi
  feita, mas ficou inconstitucional com a LC 194. Pode ser cobrada até 31/12/2026, sem devolução. Numa
  conta de telefone de R$ 100, o ICMS cai de R$ 22 para R$ 20 em 2027.
- **Nossa leitura:** o mesmo vale para a luz e para a gasolina, que continuam na lista. Uma lâmpada
  de R$ 50 paga R$ 1 a mais de imposto como "supérflua".

**3. O degrau dos 100 kWh (pela letra).** A lei põe o fundo na conta de luz "acima da faixa de
100 kWh" e não diz que é só sobre o que passar. A R$ 1 o kWh, quem gasta 100 kWh paga R$ 20 de
ICMS; quem gasta 101, R$ 22,22. **Um kWh a mais custa R$ 2,22.** Se o STF vale também para a luz
(item 2), o degrau já não existe; a lei não diz.

**4. Elétrico isento sem limite de preço.** Desde 2024 o carro "unicamente elétrico" não paga
IPVA, qualquer que seja o preço. Um elétrico de R$ 500 mil paga zero; um carro a gasolina de R$ 80
mil paga R$ 2.000. Em Pernambuco o mesmo elétrico pagaria R$ 12.000 (isento só até R$ 150 mil); na
Bahia, R$ 12.500 (até R$ 300 mil).

**5. IPVA: dois degraus.**
- **Idade:** o carro de R$ 20 mil paga R$ 500 com 15 anos e nada com 16. Como a isenção começa aos
  16 anos, para qualquer veículo, a Paraíba já cumpre com folga a EC 137 (que só exige 20 anos):
  provamos que a lei e a Constituição dão o mesmo valor em todo caso.
- **Cilindrada:** a moto de até 170 cc não paga (0% desde 2023). A de 171 cc, do mesmo preço (R$ 20
  mil), paga R$ 500.

**6. ITCD: progressivo pelo monte, não pelo quinhão.**
- **A lei diz:** a herança paga 2% até R$ 125 mil, 4% até R$ 400 mil, 6% até R$ 1 milhão e 8%
  acima, faixa por faixa. Mas o art. 7º manda achar as alíquotas pela "soma do valor da totalidade
  dos bens" transmitidos.
- **A Constituição diz** (EC 132): progressivo "em razão do valor do quinhão" de cada herdeiro.
- **Em dinheiro:** uma herança de R$ 2 milhões paga R$ 129.500, com um ou com quatro filhos. Pelo
  quinhão (R$ 500 mil cada), os quatro pagariam R$ 78.000: **R$ 51.500 a menos**.
- **Nossa leitura:** o art. 7º é de 2015 e não foi ajustado à EC 132 (2023). O Ceará tem o mesmo
  problema (seção 43).

**7. ITCD: doar sai mais barato que deixar, e doar aos poucos mais ainda.**
- A tabela da doação é mais larga (6% só acima de R$ 1 milhão, 8% acima de R$ 2 milhões).
  R$ 2 milhões doados pagam R$ 97.500; herdados, R$ 129.500.
- As doações só se somam "dentro de cada exercício civil" (art. 8º, § 10). Doar R$ 1 milhão de uma
  vez paga R$ 37.500; em oito anos, R$ 125 mil por ano, paga R$ 20.000. A LC 227/2026 manda somar
  no prazo que o estado definir; com a soma, seriam os mesmos R$ 37.500.
- Não há faixa isenta: quem herda R$ 100 mil paga R$ 2.000. Em Pernambuco, R$ 400; na Bahia, nada.

**8. Previdência: reta de 14%, aposentado só acima do teto.**
- O servidor paga 14% sobre tudo. Com R$ 3 mil, R$ 420 (na União, R$ 248,60). Acima de uns R$ 21,25
  mil, paga menos que o federal. A Paraíba tem déficit: em 2025 o fundo antigo pagou R$ 3,37
  bilhões e recebeu R$ 1,12 bilhão (mais de R$ 3 para cada R$ 1). Isso não descumpre a EC 103: para
  quem tem déficit, alíquota única de 14% basta ([Portaria MTP 1.467/2022](https://www.gov.br/previdencia/pt-br/assuntos/rpps/legislacao-dos-rpps/portarias), art. 11).
- O aposentado paga 14% só sobre o que passa do teto do INSS (R$ 8.475,55). A Constituição deixaria
  cobrar a partir do salário mínimo, por causa do déficit; a Paraíba não usa. O aposentado de R$ 10
  mil paga R$ 213,42, menos que o da União (R$ 221,05) e bem menos que o da Bahia (R$ 719,18).
- O Estado paga 28% no fundo antigo e 22% no novo, dentro da regra de 1 a 2 vezes.

**9. Contas de 2025 (Siconfi): pessoal acima do alerta e meta de resultado perdida.**
- **Pessoal do Executivo: 44,74% da receita.** Passou do alerta (44,1%) em uns R$ 134 milhões e
  ficou abaixo do prudencial (46,55%) e do limite (49%). No alerta, a LRF manda o Tribunal de Contas
  avisar; as proibições só começam no prudencial.
- **Resultado primário:** −R$ 1,70 bilhão, contra uma meta de −R$ 1,58 bilhão. O déficit ficou
  R$ 117 milhões maior que o prometido.
- **Dívida líquida:** era negativa no fim de 2024 (−R$ 449 milhões: havia mais caixa que dívida) e
  virou R$ 675 milhões (3,2% da receita). Longe do limite de 200%.
- Educação 28,13% (mínimo 25%) e saúde 16,54% (mínimo 12%).

## O que cumpre

- Nenhuma alíquota de ICMS passa de 31% (cigarro, com o fundo).
- A geral (20%) é menor que a de Pernambuco e da Bahia (20,5%): R$ 5 a menos numa compra de R$ 1.000.
- Cesta básica (arroz, feijão, café, fubá, óleo, margarina, pão, frango) a 18%.
- IPVA: a lei já é mais generosa que a EC 137. Carro de R$ 80 mil paga R$ 2.000, como na Bahia
  (R$ 1.920 em Pernambuco). Moto de 150 cc não paga (R$ 300 em Pernambuco).
- ITCD: nunca passa de 8% (provado para todo valor), e a tabela fecha com uma "parcela a deduzir"
  (a lei não traz a parcela; nós a calculamos e provamos que dá o mesmo).
- A parte do Estado na previdência fica entre uma e duas vezes a do servidor; 14% está no piso da
  EC 103.

## O que não conferimos

- O texto consolidado da Secretaria da Fazenda (site fora de alcance). Montamos o art. 11 a partir
  das leis de alteração listadas pela ALPB; uma lei de alteração que a ALPB não tenha ligado à
  Lei 6.379 ficaria de fora.
- O inciso VIII do art. 11 (álcool): na Lei 10.507/2015, a página que o traz não tem texto lido
  pela máquina. Uma cópia de terceiros (LegisWeb) diz "23%" para álcool anidro e hidratado. Não
  conferido no oficial; o módulo usa o inciso XII (etanol, 15,33%, Lei 12.488/2022), que é o mais
  novo.
- O valor da UFR-PB de 2026, para o piso do IPVA (2 UFR-PB por carro, 1,5 por moto).
- Os acórdãos das ADIs 7.114 e 7.716 (lemos só a anotação da ALPB).
- Os benefícios por decreto, o ICMS da gasolina e do diesel (valor fixo por litro desde 2023,
  LC 192) e a lei da cota das cidades (Lei 12.373/2022).
- Se a Paraíba aderiu ao Propag.
