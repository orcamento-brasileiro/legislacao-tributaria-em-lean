# Amapá: as regras fiscais em Lean

Módulo: [Legislacao/Estados/AP.lean](../Legislacao/Estados/AP.lean). 33 teoremas, sem `sorry` nem
`axiom`. Conferido com `lake env lean Legislacao/Estados/AP.lean` em 15/12/2026. Um teorema falso
numa cópia (carro de R$ 80 mil com 1001 cc pagando R$ 1.200, e não R$ 2.400) foi recusado.

Os textos foram lidos em 15/12/2026 no **eLegis da Assembleia Legislativa** (`elegis.al.ap.leg.br`),
que tem o texto como publicado e, para as leis velhas, um "texto consolidado" em que a redação
revogada aparece riscada. Usamos só o texto não riscado. O site da Secretaria da Fazenda
(`sefaz.ap.gov.br`) não respondeu a nenhum pedido.

## Leis lidas

| Assunto | Texto | Onde |
|---|---|---|
| ICMS | Lei 0400/1997 (Código Tributário), art. 37, texto consolidado | [eLegis](https://elegis.al.ap.leg.br/portal/legislacao/2012) |
| ICMS geral de 18% | Lei 1.949/2015 (alínea "i") | no consolidado acima |
| ICMS: combustíveis 18% e diesel 17% | Lei 2.740/2022 (alíneas "f" e "m") | no consolidado acima |
| ICMS: interestaduais | Lei 2.756/2022 | [eLegis](https://elegis.al.ap.leg.br/portal/proposicao/69549/texto-integral) |
| ICMS: cesta básica (12% e isenta) | Lei 2.960/2023 (alíneas "j" e "l") | [eLegis](https://elegis.al.ap.leg.br/portal/proposicao/83820/texto-integral) |
| IPVA | Lei 3.152/2024 (novo código, desde 1º/1/2025), arts. 5º, 6º, 7º e 37 | [eLegis](https://elegis.al.ap.leg.br/portal/proposicao/91330/texto-integral) |
| ITCMD | Lei 3.149/2024 (novo código, desde 1º/1/2025), arts. 2º, 7º, 8º e 13 | [eLegis](https://elegis.al.ap.leg.br/portal/proposicao/91327/texto-integral) |
| Previdência | Lei 0915/2005, arts. 7º, 88, 89 e 90, na redação da LC 134/2021 | [eLegis](https://elegis.al.ap.leg.br/portal/legislacao/1976) |
| IPVA de carro velho | EC 137/2025 e Código de Trânsito, art. 96 | lidos por outras sessões |
| Pessoal, dívida, saúde, educação, primário | RGF (Anexos 1 e 2) e RREO (Anexos 4, 6 e 14) de 2024 e 2025 | [Siconfi, API do Tesouro](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf?an_exercicio=2025&in_periodicidade=Q&nr_periodo=3&co_tipo_demonstrativo=RGF&no_anexo=RGF-Anexo%2001&co_esfera=E&co_poder=E&id_ente=16) |

Procuramos no eLegis todas as leis com "0400" na ementa de 2023 a 2026: só as Leis 2.955, 2.960 e
2.961 (2023) e as dos novos códigos de IPVA e ITCMD (2024) mexem no Código; a Lei 3.395/2025 é de
incentivos. Nenhuma mudou as alíquotas do art. 37 depois de 2023.

## O que achamos

1. **ICMS geral de 18%, o mais baixo da região.** Desde 2016 (Lei 1.949/2015). No Pará e em Goiás é
   19%, em Pernambuco 20,5%. Numa compra de R$ 100, R$ 1 a menos que no Pará. Conta de luz de
   R$ 200: R$ 36 de ICMS no Amapá, R$ 38 no Pará. *(A lei diz; provado.)*

2. **O Amapá cumpre a LC 194.** Gasolina 18%, diesel 17%; energia e comunicação não têm alínea
   própria e caem na geral. Nenhum essencial passa de 18%. *(Provado para todos os produtos do
   modelo.)*

3. **O refrigerante paga menos que a água.** A alínea "h" dá 17% ao refrigerante; a água mineral
   não tem alínea e paga 18%. Num fardo de R$ 30: R$ 5,10 de imposto no refrigerante e R$ 5,40 na
   água. No Pará, o mesmo fardo de refrigerante paga R$ 6,30 (21%). *(A lei diz; a comparação é
   nossa leitura: a Constituição pede imposto seletivo "em função da essencialidade".)*

4. **A comunicação a 29% continua escrita.** A alínea "a" (supérfluos, 29%) ainda lista os
   serviços de comunicação; o STF derrubou essa parte (ADI 7.126, 2022), e o próprio consolidado
   avisa. Numa conta de internet de R$ 100: R$ 29 pela letra, R$ 18 pelo que vale. *(Texto morto.)*

5. **Carne congelada com dois números.** A alínea "j" põe a "carne bovina congelada, NCM 0201 e
   0202" em 12%; a alínea "l" isenta as "carnes bovina e bubalina in natura e/ou resfriadas, NCM
   0201 e 0202". A NCM 0202 é a da carne congelada. Num quilo de R$ 40: R$ 4,80 por uma alínea,
   zero pela outra. *(Nossa leitura.)*

6. **IPVA: degrau das 1000 cilindradas.** O carro de passeio "com potência até 1000 cilindradas"
   paga 1,5%; acima, 3%. Um carro de R$ 80 mil paga R$ 1.200 com motor 1.0 e R$ 2.400 com 1001 cc:
   uma cilindrada custa R$ 1.200 por ano. No Pará, R$ 2.000 com qualquer motor. Moto: até 170 cc
   não paga (0%); com 171 cc, uma de R$ 15 mil paga R$ 225. *(Provado.)*

7. **IPVA: isento aos 10 anos, até jatinho.** O art. 6º, I, isenta qualquer veículo "com 10 anos ou
   mais de uso". Carro 1.6 de R$ 40 mil: R$ 1.200 com 9 anos, zero com 10. E a regra não separa
   carro de avião: um avião particular de R$ 5 milhões paga R$ 100 mil com 9 anos e nada com 10. A
   EC 137 só pede isenção para veículo de passageiros com 20 anos. *(Provado; a crítica é nossa
   leitura.)*

8. **Locadora paga a metade; elétrico sobe em escada.** Um carro 2.0 de R$ 100 mil paga R$ 3.000 de
   uma pessoa e R$ 1.500 de uma locadora. O elétrico é isento "para aquisições realizadas até 31 de
   dezembro de 2026" e depois paga 0,5% (2027), 1% (2028), 2% (2029) e 3%: um de R$ 200 mil vai de
   zero a R$ 6.000. *(Provado. O texto mistura "aquisições até 2026" com uma escada por ano do
   imposto; lemos pela escada. Quem comprou em 2026 pode alegar isenção para sempre.)*

9. **ITCMD em degrau, não em faixas.** O art. 13 diz "2% quando a base de cálculo for até 5.000
   UPF/AP; 3% quando for acima de 5.000 até 50.000..." sem dizer "sobre a parcela que exceder". Lida
   ao pé da letra, a alíquota vale para a base inteira: 50.000 UPF pagam 1.500 UPF; 50.001 UPF pagam
   2.000,04 UPF. Uma UPF a mais na herança custa 500 UPF a mais de imposto. Cobrada faixa por faixa
   (como no Pará), a mesma herança pagaria 1.450,04 UPF. Desde janeiro de 2026 a LC 227 (art. 156,
   § 2º) manda cobrar faixa por faixa; provamos que, para um herdeiro só, a lei do Amapá cobra mais
   que essa leitura em toda herança acima de 5.000 UPF. *(Nossa leitura; o regulamento, Decreto
   5.541/2025, pode dizer outra coisa e não o conferimos.)*

10. **ITCMD pelo monte, não pelo quinhão.** O § 1º do art. 13 manda achar a alíquota pela "soma do
    valor da totalidade dos bens e direitos transmitidos". A EC 132 pede alíquota progressiva "em
    razão do valor do quinhão". Um monte de 400 mil UPF entre quatro filhos (100 mil cada): pela lei
    do Amapá, 6% para cada um, 24 mil UPF; pelo quinhão, 4%, 16 mil UPF. A família paga 50% a mais.
    *(Nossa leitura de um possível conflito com a Constituição.)*

11. **A lei da previdência contradiz a si mesma.** O art. 7º, § 1º, diz que a contribuição do
    servidor não será "inferior à da contribuição dos servidores titulares de cargo efetivo da
    União". Mas o art. 88 fixa 14% para todos, e a União cobra por faixas que passam de 14% no alto:
    acima de R$ 21.245,97 o servidor do Amapá paga menos. Com R$ 30 mil, R$ 4.200 contra R$ 4.443,14
    na União. *(Provado para todo salário acima do empate; a contradição é nossa leitura.)*

12. **Previdência no azul.** O Estado paga 14% (o mínimo, igual ao servidor). **O órgão declara**
    (RREO Anexo 14) que os dois fundos fecharam 2025 com sobra: R$ 815,7 milhões no capitalizado e
    R$ 423,0 milhões no de repartição. O Pará fechou o fundo antigo com −R$ 1,57 bilhão. A projeção
    do próprio anexo mostra o fundo em repartição no vermelho em 20 anos.

13. **Contas de 2025.** Pessoal do Executivo em 38,46% da receita (limite 49%; em 2024 eram
    43,51%). A dívida líquida é negativa (−R$ 771,5 milhões): o caixa passa a dívida de R$ 4,98
    bilhões. Educação 30% e saúde 17% (o órgão declara números arredondados e põe 15% como mínimo
    da saúde; a LC 141 pede 12%). Primário sem a previdência (como a meta é medida) de +R$ 458,6 milhões, contra meta de
    −R$ 165,8 milhões.

## O que cumpre

- **LC 194:** nenhum combustível, energia ou comunicação acima de 18%.
- **EC 137:** isenta todo veículo aos 10 anos, antes dos 20 que a Constituição pede.
- **Teto do ITCMD (8%, Senado):** a herança vai até 6% e a doação até 4%; e a doação nunca tem
  alíquota maior que a herança do mesmo valor.
- **Lei 9.717:** o Estado paga 14%, igual ao servidor (o mínimo).
- **LRF:** pessoal abaixo do alerta (44,1%), dívida líquida negativa.

## O que não conferimos

- **Sefaz-AP fora do ar** para nós (`sefaz.ap.gov.br`, `www.sefaz.ap.gov.br` e
  `legislacao.sefaz.ap.gov.br` sem resposta). Por isso não temos o **valor da UPF/AP** em fonte
  oficial, e o ITCMD ficou em UPF, sem reais. A Lei 3.150/2024 tirou da UPF a correção dos atrasos,
  mas o ITCMD ainda é escrito nela.
- O **regulamento do ITCMD** (Decreto 5.541/2025) e o RICMS: só achamos cópias de terceiros.
- Fundo de pobreza: não achamos adicional na Lei 0400; não procuramos em decretos.
- Os anexos 8 e 12 do RREO (educação e saúde detalhadas) não estão na API do Siconfi para o Amapá;
  ficamos com os percentuais arredondados do Anexo 14.
- A tabela de valores do IPVA (art. 4º, V) e os atos do Secretário sobre táxi e PcD.
- RRF e Propag: não achamos adesão do Amapá; não conferimos no Tesouro.
