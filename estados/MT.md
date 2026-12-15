# Mato Grosso: as regras fiscais em Lean

Módulo: [Legislacao/Estados/MT.lean](../Legislacao/Estados/MT.lean). 27 teoremas, sem `sorry` nem
`axiom`. Conferido com `lake env lean Legislacao/Estados/MT.lean` em 15/12/2026. Um teorema falso
numa cópia (aposentado com R$ 6 mil paga R$ 379) foi recusado.

Os textos foram lidos em 15/12/2026 no consolidado da Sefaz-MT. Ele deixa a "redação original" e a
"redação anterior" no meio do texto, sempre depois da nota de quem mudou; separamos à mão o que vale.
O texto compilado da Assembleia (al.mt.gov.br) pede uma verificação de acesso ao robô; não
contornamos e ficamos com a Sefaz, que é fonte oficial.

## Leis lidas

| Assunto | Texto | Onde |
|---|---|---|
| ICMS | Lei 7.098/1998 (art. 14) | [Sefaz-MT](http://app1.sefaz.mt.gov.br/Sistema/Legislacao/legislacaotribut.nsf/07FA81BED2760C6B84256710004D3940/CC9C3B9886404BAA0325678B0043A842?OpenDocument) |
| IPVA | Lei 7.301/2000 (arts. 6º e 7º) | [Sefaz-MT](http://app1.sefaz.mt.gov.br/Sistema/Legislacao/legislacaotribut.nsf/07FA81BED2760C6B84256710004D3940/62CE5995729DDCEA03256921006ED745?OpenDocument) |
| ITCD | Lei 7.850/2002 (arts. 6º e 19) | [Sefaz-MT](http://app1.sefaz.mt.gov.br/Sistema/Legislacao/legislacaotribut.nsf/b627c5d8a24d8a5003256730004d2e96/375b8c284530106704256c9500491df8?OpenDocument) |
| UPF/MT de dezembro de 2026 (R$ 265,65) | Portaria Sefaz 234/2026 | [Sefaz-MT](http://app1.sefaz.mt.gov.br/Sistema/Legislacao/legislacaotribut.nsf/173e6c0d2202fdcb03258b1700659f1e/11641dab13d2b1ca03258ebb004c13c4?OpenDocument) |
| Previdência | LC 202/2004 (art. 2º), com as LCs 654/2020, 700/2021 e 712/2021 | [Sefaz-MT](http://app1.sefaz.mt.gov.br/sistema/legislacao/LeiComplEstadual.nsf/9733a1d3f5bb1ab384256710004d4754/d37211fb327bce6804256f82006388b2?OpenDocument) |
| Pessoal, dívida, saúde, educação | RGF (Anexos 1 e 2) do 3º quadrimestre e RREO Anexo 14 de 2025 | [Siconfi, API do Tesouro](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf?an_exercicio=2025&in_periodicidade=Q&nr_periodo=3&co_tipo_demonstrativo=RGF&no_anexo=RGF-Anexo%2001&co_esfera=E&co_poder=E&id_ente=51) |

## O que achamos

**1. A geral de 17% desde 1998, e 37% no cigarro.**
- **A lei diz:** o produto comum paga 17%, o mesmo número da lei de 1998 (Goiás cobra 19% e o DF
  20%). Arma e cigarro pagam 35%, mais 2 pontos do fundo de pobreza: 37%.
- **Em dinheiro:** num maço de R$ 10, R$ 3,70 de ICMS no MT. No DF são R$ 3,10 e no ES, R$ 2,70.

**2. O fundo de pobreza na conta do celular, até 2026.**
- **A lei diz:** o § 9º do art. 14 põe os 2 pontos do fundo também na comunicação. A comunicação
  paga 19%, acima da geral.
- **A Constituição diz:** a LC 194 trata a comunicação como essencial, que não pode passar da geral.
  O ADCT (art. 82) só deixa o adicional do fundo em produto supérfluo.
- **O órgão diz:** a nota da Sefaz no próprio § 9º registra que o STF (ADI 7.815) suspendeu os
  2 pontos da comunicação, com efeito só a partir de 1º/1/2027.
- **Em dinheiro:** numa conta de R$ 100, R$ 2 a mais por mês até dezembro de 2026. Provamos que,
  a partir de 2027, nenhum essencial passa da geral.

**3. Degraus na luz e no IPVA.**
- **Luz de casa:** até 150 kWh paga 12%; acima, 17%. Pela nossa leitura, a alíquota vale para a
  conta inteira: 150 kWh pagam R$ 18 e 151 kWh pagam R$ 25,67 (tarifa de exemplo de R$ 1). Um kWh
  a mais custa R$ 7,67. No campo, o degrau está em 1.000 kWh.
- **Moto:** paga 1% até 180 cilindradas e 2,5% acima. A de R$ 20 mil paga R$ 200 com 180 cc e
  R$ 500 com 181 cc. A moto acima de 600 cc paga 3,5%, mais que o carro.
- **Carro:** paga 2% até 1.000 cc e 3% acima. Num carro de R$ 70 mil, R$ 1.400 contra R$ 2.100.
- **Idade:** isento com mais de 18 anos. Um carro de R$ 15 mil paga R$ 450 com 18 anos e nada com
  19. A lei vai além da EC 137, e provamos que as duas contas dão sempre o mesmo valor.

**4. A locadora só tem os 1% se comprar no MT.**
- **A lei diz:** a locadora paga 1% se o carro é "registrado neste Estado" e, desde 2025, se foi
  comprado de concessionária instalada no MT.
- **Em dinheiro:** num carro de R$ 100 mil, R$ 1.000 contra R$ 3.000.
- **Nossa leitura:** esbarra no art. 152 da Constituição (procedência), como no ES.

**5. ITCD progressivo, com um degrau escondido.**
- **A lei diz:** por quinhão, de 0% a 8% em faixas de UPF, cada alíquota só sobre a sua parte.
- **Provado:** nunca passa de 8%. Uma herança de R$ 4 milhões para um herdeiro paga R$ 168.274,50;
  dividida por quatro, R$ 48.122 no total. O MT cumpre a EC 132.
- **Em dinheiro:** herança de R$ 1 milhão paga R$ 12.030,50 no MT, R$ 40 mil no DF e no ES,
  R$ 63.500 em Goiás.
- **Degrau (§ 6º):** o imposto abaixo de 1 UPF não se cobra. Até R$ 411.757,49 a herança não paga
  nada; com um centavo a mais, paga R$ 265,65 de uma vez.
- **Atalho:** as doações se somam só "no mesmo ano civil". Duas doações de R$ 132.825, uma em
  dezembro e outra em janeiro, não pagam nada; no mesmo ano, pagam R$ 2.656,50.
- As faixas são em UPF, que muda todo mês. Usamos a de dezembro de 2026.

**6. Aposentado: o degrau dos R$ 9 mil.**
- **A lei diz:** por causa do déficit, o aposentado paga 14% sobre o que passa de um salário mínimo
  (§ 5º). Mas, se ganha até R$ 9.000, paga só sobre o que passa de R$ 3.300 (§ 10).
- **Em dinheiro:** com R$ 9.000, paga R$ 798. Com R$ 9.000,01, paga R$ 1.033,06. Um centavo a mais
  na aposentadoria custa R$ 235,06 por mês.
- **Comparação:** com R$ 6 mil, o aposentado paga R$ 378 no MT, R$ 427,50 em Goiás, R$ 481,69 no
  DF e nada no ES.
- **O que não conferimos:** os R$ 3.300 e R$ 9.000 do texto são de 2021. O § 11 manda corrigir pela
  revisão geral, e não achamos o valor corrigido.

**7. O militar paga menos que o civil.**
- **A lei diz:** o militar paga 10,5% até R$ 9 mil e 14% só sobre o que passa (LC 712/2021). O
  servidor civil paga 14% sobre tudo.
- **Em dinheiro:** com R$ 12 mil, R$ 1.365 contra R$ 1.680.
- O Estado paga o mesmo que o servidor (§ 1º), dentro da regra de 1 a 2 vezes.

## O que cumpre

- O fundo de pobreza fica em produtos que não são essenciais, a partir de 2027.
- A cerveja artesanal da microcervejaria paga 20% contra 27% da outra. O critério é o tamanho de
  quem faz, não o estado de onde vem.
- Contas de 2025 (Siconfi):
  - Pessoal do Executivo: 36,28% da receita.
  - Dívida líquida negativa (−R$ 5,55 bilhões): o caixa e os créditos (R$ 9,98 bilhões) passam da
    dívida (R$ 4,43 bilhões).
  - Saúde: 16,74%.
  - Educação: 25,92%.
  - Resultado primário: −R$ 274 milhões, contra uma meta de −R$ 3,98 bilhões.
- Déficits de 2025 (RREO Anexo 14): o fundo financeiro dos servidores ficou −R$ 790 milhões e o
  dos militares, −R$ 715 milhões.

## Comparação com os vizinhos

| | MT | Goiás | DF | ES |
|---|---|---|---|---|
| ICMS geral | 17% | 19% | 20% | 17% |
| ICMS máximo | 37% (arma, cigarro) | 27% | 31% | 27% |
| IPVA, carro de R$ 100 mil | R$ 3.000 | R$ 3.750 | R$ 3.000 | R$ 2.000 |
| ITCD, herança de R$ 1 milhão | R$ 12.030,50 | R$ 63.500 | R$ 40.000 | R$ 40.000 |
| Aposentado com R$ 6 mil | R$ 378 | R$ 427,50 | R$ 481,69 | zero |

## O que não conferimos

- O texto compilado da Assembleia, que fica atrás de uma verificação de acesso; usamos só a Sefaz.
- O acórdão da ADI 7.815 no STF: usamos a nota da Sefaz.
- Os valores corrigidos dos R$ 3.300 e R$ 9.000 do aposentado.
- O regulamento: se a faixa de 150 kWh vale para a conta inteira (nossa leitura).
- Benefícios fiscais por decreto (Prodeic e outros) e o ICMS do agro, que é a maior parte da
  receita do MT.
- O ICMS por litro dos combustíveis (os 23% da gasolina e 16% do diesel foram revogados pela LC
  798/2024).
