# Piauí: as regras fiscais em Lean

Módulo: [Legislacao/Estados/PI.lean](../Legislacao/Estados/PI.lean). 28 teoremas, sem `sorry` nem
`axiom`. Conferido com `lake env lean Legislacao/Estados/PI.lean` em 15/12/2026. Um teorema falso
numa cópia (aposentado de R$ 5 mil paga zero) foi recusado.

Os textos vêm do SAPL da Assembleia Legislativa, em PDF. Não há texto consolidado aberto: o portal de
legislação da Sefaz-PI é um aplicativo que busca as leis numa API com senha, e não o usamos. As leis
de 1989 e 1992 e a Emenda 54/2019 estão digitalizadas (imagem); lemos com OCR, e os números citados
foram conferidos à mão na imagem. A cópia consolidada da OCDE (até 2012) só serviu para saber quais
leis procurar.

## Leis lidas

| Assunto | Texto | Onde |
|---|---|---|
| ICMS: o art. 23 inteiro e o FECOP | LC 269/2022, art. 2º, I (novo art. 23, §§ 11 e 12), art. 17 | [SAPL](https://sapl.al.pi.leg.br/media/sapl/public/normajuridica/2022/5431/doe_202212.08_edicao_extraordinaria.pmd.pdf) |
| ICMS: cesta básica | LC 289/2023, arts. 1º, III, e 2º, I | [SAPL](https://sapl.al.pi.leg.br/media/sapl/public/normajuridica/2023/5914/lc_289.pdf) |
| ICMS 22,5%, cesta a 12%, ITCMD e IPVA | Lei 8.558/2024, arts. 1º a 3º e 5º | [SAPL](https://sapl.al.pi.leg.br/media/sapl/public/normajuridica/2024/6418/sei_00009.028288_2024_82.pdf) |
| IPVA (texto de 1992) | Lei 4.548/1992, arts. 5º e 14 (imagem, OCR) | [SAPL](https://sapl.al.pi.leg.br/media/sapl/public/normajuridica/1992/2732/2732_texto_integral.pdf) |
| IPVA: 2,5% e 3% | Lei 6.749/2015 | [SAPL](https://sapl.al.pi.leg.br/media/sapl/public/normajuridica/2015/3866/3866_texto_integral.pdf) |
| IPVA: isenções de 2027 | Lei 8.946/2026 | [SAPL](https://sapl.al.pi.leg.br/media/sapl/public/normajuridica/2026/6957/sei_0023352100_lei_8946.pdf) |
| ITCMD: faixas | Lei 6.744/2015, art. 2º (art. 15 da Lei 4.261) | [SAPL](https://sapl.al.pi.leg.br/media/sapl/public/normajuridica/2015/3872/3872_texto_integral.pdf) |
| ITCMD: doação e "por quinhão" | LC 327/2025, art. 2º | [SAPL](https://sapl.al.pi.leg.br/media/sapl/public/normajuridica/2025/6912/sei_0021691014_lei_complementar_327.pdf) |
| Previdência: 14% e aposentados | Emenda Constitucional 54/2019, ADCT estadual art. 47 (imagem, OCR) | [SAPL](https://sapl.al.pi.leg.br/media/sapl/public/normajuridica/2019/5003/emenda_constitucional_54.pdf) |
| Previdência: parte do Estado | LC 328/2025 (art. 4º da LC 40/2004) | [SAPL](https://sapl.al.pi.leg.br/media/sapl/public/normajuridica/2025/6891/sei_0021691058_lei_complementar_328.pdf) |
| Pessoal, dívida, saúde, educação | RGF (Anexos 1 e 2) do 3º quadrimestre e RREO Anexo 14 de 2025 | [Siconfi, API do Tesouro](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf?an_exercicio=2025&in_periodicidade=Q&nr_periodo=3&co_tipo_demonstrativo=RGF&no_anexo=RGF-Anexo%2001&co_esfera=E&co_poder=E&id_ente=22) |

## O que achamos

**1. O cigarro mais caro da vizinhança.**
- **A lei diz:** cigarro, arma e fogos pagam 33%; o cigarro leva mais 2 pontos do fundo de pobreza
  (FECOP): **35%**. Bebida alcoólica, 27% + 2 = 29%. Geral de 22,5% desde abril de 2025 (21% desde
  março de 2023; 18% antes).
- Os vizinhos: cigarro a 32,5% no Maranhão, 29% em Pernambuco, 28% no Ceará.

**2. A cesta básica subiu de 7% para 12%.**
- **A lei diz:** a LC 269 pôs arroz, feijão, leite, ovos, farinha de mandioca e outros 17 itens a 7%.
  A Lei 8.558/2024 reescreveu a alínea como "e) 12%", desde abril de 2025. **Nossa leitura:** a
  lista de alimentos continua debaixo da alínea (a lei usa pontilhado), agora a 12%.
- **Em dinheiro:** numa compra de R$ 500, R$ 25 a mais pela alíquota da lei.
- A mesma lei diz que um decreto listará a "cesta básica estadual", com "tratamento tributário
  diferenciado". Não lemos o decreto; a carga de fato pode ser menor.

**3. A cachaça de fora paga mais.**
- **A lei diz:** o FECOP vale para a "aguardente de cana fabricada em outra Unidade da Federação"
  (art. 23, § 11, IV). A do Piauí não paga.
- **Em dinheiro:** a mesma garrafa de R$ 50 paga R$ 11,25 se feita no Piauí e R$ 12,25 se feita no
  Ceará.
- **Nossa leitura:** a Constituição (art. 152) proíbe diferença de imposto "em razão de sua
  procedência". Não procuramos decisão do STF.

**4. Xampu como joia.** Perfume, maquiagem, xampu e desodorante (posições 3303, 3304, 3305 e 3307;
a pasta de dente, 3306, fica de fora) pagam 27%, a mesma alíquota da joia, do avião e do barco de
recreio. Num xampu de R$ 20, R$ 0,90 a mais que um produto comum. A cerveja com 0,35% de suco de
caju, em vidro ou lata, sai da lista das bebidas a 27%; **nossa leitura:** paga só a geral e escapa
do FECOP, R$ 6,50 a menos em R$ 100.

**5. Texto vencido que continua escrito.** A LC 269 manteve a energia, na parte do consumo acima de
200 kWh, e a comunicação a 27% "até 31 de dezembro de 2023 (ADI 7127)". Em 2023, a cada R$ 200 de luz
gasta acima dos 200 kWh, R$ 12 a mais que a geral. Desde 2024 vale a geral, mas o texto continua na lei. O FECOP da gasolina está escrito e
suspenso "enquanto perdurar a eficácia" da LC 194 (§ 12).

**6. IPVA: cumpre a EC 137; moto até 160 cc não paga.**
- **A lei diz:** carro e barco de recreio 2,5% até R$ 150 mil e 3% acima; moto 2%; ônibus,
  caminhão e avião 1%. Isentos: veículo terrestre com mais de 15 anos e moto até 160 cc (desde 2023).
- **Provado:** todo veículo de rua com 16 anos ou mais não paga, moto incluída.
- **Degraus:** carro de R$ 150 mil paga R$ 3.750; com um centavo a mais, R$ 4.500 (igual ao
  Maranhão). A moto de 160 cc não paga; a de 161 cc e R$ 15 mil paga R$ 300.
- **Comparação:** a moto de 150 cc e R$ 15 mil não paga no Piauí, paga R$ 300 no Maranhão e em
  Pernambuco e R$ 450 no Ceará.
- **Achado:** o avião particular paga 1% desde 2025 (o texto de 1992 dizia 1,5%); a lancha, 3%. Um avião de R$ 1 milhão paga
  R$ 10.000 por ano; uma lancha do mesmo preço, R$ 30.000. Na compra, os dois pagam 27% de ICMS.

**7. ITCMD: progressivo pelo quinhão, mas a isenção olha o total.**
- **A lei diz:** herança 2% até 10 mil UFR, 4% até 150 mil e 6% acima, faixa por faixa (art. 15,
  § 1º), "por quinhão" (§ 2º). Doação 2% e 4% desde dezembro de 2025 (antes, 4% sobre tudo).
- **Provado (EC 132):** 400 mil UFR com um herdeiro pagam 20.800 UFR; com quatro, 15.200.
- **A isenção trocou de régua.** Em 2023 (LC 289), era isento o **quinhão** de até 5 mil UFR. Desde
  abril de 2025, é isenta a **herança inteira** de até 15 mil UFR. Quatro filhos com 4 mil UFR cada
  (16 mil no total) não pagavam nada e agora pagam 320 UFR.
- **Degrau:** a herança de 15 mil UFR não paga; com um centésimo de UFR a mais, paga 400 UFR.
- **A tabela subiu em 2025:** um quinhão de 200 mil UFR pagava 7.600 UFR e paga 8.800.
- **Doações seguidas:** isenção de 3 mil UFR "no mesmo exercício fiscal". 30 mil UFR de uma vez
  pagam 1.000 UFR; em dez anos de 3 mil, nada.
- Não achamos o valor da UFR-PI de 2026 num texto oficial; por isso as contas ficam em UFR.

**8. Previdência: o aposentado mais cobrado da vizinhança.**
- **A lei diz:** servidor paga 14% sobre tudo (ADCT estadual, art. 47). O aposentado paga 14% sobre o
  que passa do salário mínimo "enquanto houver déficit atuarial", como permite a Constituição
  (art. 149, § 1º-A). O Estado paga 28% (LC 328/2025).
- **Em dinheiro:** o aposentado de R$ 5 mil paga R$ 473,06 no Piauí, R$ 246,12 no Ceará e nada no
  Maranhão e na União.
- Reta de 14%: com R$ 3 mil, R$ 420 (União e Maranhão: R$ 248,60). Acima de uns R$ 21,2 mil, paga
  menos que na tabela da União. Isso não descumpre a EC 103: para quem tem déficit, alíquota única de
  14% basta ([Portaria MTP 1.467/2022](https://www.gov.br/previdencia/pt-br/assuntos/rpps/legislacao-dos-rpps/portarias), art. 11).
- A LC 328 é de 17/12/2025 e diz valer "com efeitos a partir de agosto de 2025": a parte do Estado
  foi fixada para trás. Não lemos a redação anterior para saber se subiu ou desceu.

**9. Contas de 2025 (Siconfi).**
- Pessoal do Executivo: 37,8% da receita (limite 49%).
- Dívida líquida: 71,3% da receita (limite 200%). É 13 vezes a do Maranhão e mais que o dobro da de
  Pernambuco. R$ 3,2 bilhões da dívida são precatórios vencidos e não pagos.
- Educação: 25,24% (mínimo 25%), folga de uns R$ 39 a 41 milhões num gasto de R$ 4,1 bilhões.
  Saúde: 14,59%.
- **A meta não foi cumprida, e o relatório diz 106,34%.** A meta era um déficit primário de
  R$ 1,176 bilhão; o déficit foi de R$ 1,251 bilhão, R$ 74,5 milhões pior. Dividir dois negativos dá
  106,34%, o que parece cumprimento.
- **O órgão declara** resultado previdenciário de +R$ 35 milhões em 2025; a projeção do mesmo anexo
  dá −R$ 677 milhões para o ano. **Nossa leitura:** a diferença deve ser dinheiro do Tesouro contado
  como receita do fundo.

## O que cumpre

- Energia, telecomunicação e gasolina pagam a geral desde 2024; o FECOP da gasolina está suspenso.
- IPVA: EC 137 cumprida com folga, também para moto.
- ITCMD: faixa por faixa, por quinhão (EC 132), no máximo 6%.
- Previdência: 14% (piso da EC 103 para quem tem déficit); Estado paga o dobro; aposentado acima do
  mínimo só com déficit, como manda a Constituição.
- Pessoal, dívida, saúde e educação dentro dos limites em 2025.

## O que não conferimos

- O texto consolidado das Leis 4.257, 4.261 e 4.548 (a Sefaz-PI não publica de forma aberta). Pode
  faltar alguma lei que mudou os artigos usados, em especial as isenções do IPVA (a do elétrico, de
  1992, não sabemos se continua).
- O decreto da "cesta básica estadual" e a carga de fato dos alimentos.
- O valor da UFR-PI de 2026.
- A Lei 5.622/2006 (FECOP) consolidada; usamos a lista do § 11 do art. 23.
- A LC 40/2004 consolidada e a alíquota do Estado antes da LC 328.
- Propag e Regime de Recuperação Fiscal.
