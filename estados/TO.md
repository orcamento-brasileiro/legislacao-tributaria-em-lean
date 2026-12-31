# Tocantins: as regras fiscais em Lean

Módulo: [Legislacao/Estados/TO.lean](../Legislacao/Estados/TO.lean). 30 teoremas, sem `sorry` nem
`axiom`. Conferido com `lake env lean Legislacao/Estados/TO.lean` em 31/12/2026. Numa cópia, dois
teoremas falsos foram recusados: a herança de R$ 100 mil pagando R$ 4.000 (`native_decide`) e "a lei
cobra mais que as faixas" a partir de R$ 20 mil, em vez de R$ 25 mil (`grind`).

Os textos foram lidos em 15/12/2026 no **site da Assembleia Legislativa** (`al.to.leg.br`). Ele
publica o Código Tributário (Lei 1.287/2001) compilado até 2026: o texto em vigor vem marcado com
asterisco e seguido das redações antigas, que descartamos. Conferimos as leis de 2023 e 2026 que
mais importam (4.141, 5.039 e 5.061) também no PDF de cada uma. Não usamos o site da Sefaz.

## Leis lidas

| Assunto | Texto | Onde |
|---|---|---|
| ICMS, IPVA e ITCD | Lei 1.287/2001 (Código Tributário), compilada: arts. 27, 55, 61, 70, 71, 77 e 78 | [AL-TO](https://www.al.to.leg.br/arquivo/68306) |
| ICMS geral de 20% | Lei 4.141/2023 (efeitos desde 1º/4/2023) | [AL-TO](https://www.al.to.leg.br/arquivo/62676) |
| IPVA: 20 anos (EC 137) | Lei 5.039/2026 (efeitos desde 1º/1/2026) | [AL-TO](https://www.al.to.leg.br/arquivo/80906) |
| IPVA: ônibus e caminhão a 1%, elétrico | Lei 5.061/2026 | [AL-TO](https://www.al.to.leg.br/arquivo/81325) |
| Previdência: regras | LC 150/2023 (art. 14, base de cálculo) | [AL-TO](https://www.al.to.leg.br/arquivo/70889) |
| Previdência: alíquotas | Lei 3.736/2020, compilada (Leis 4.505/2024 e 4.924/2025) | [3.736](https://www.al.to.leg.br/arquivo/53522), [4.924](https://www.al.to.leg.br/arquivo/78440) |
| IPVA de carro velho | EC 137/2025 e Código de Trânsito, art. 96 | lidos por outras sessões |
| Pessoal, dívida, saúde, educação, primário | RGF (Anexos 1 e 2) e RREO (Anexos 4, 6 e 14) de 2024 e 2025 | [Siconfi, API do Tesouro](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf?an_exercicio=2025&in_periodicidade=Q&nr_periodo=3&co_tipo_demonstrativo=RGF&no_anexo=RGF-Anexo%2001&co_esfera=E&co_poder=E&id_ente=17) |

## O que achamos

1. **ICMS geral de 20%, o mais alto do lote.** Desde abril de 2023 (antes, 18%). No Pará e em Goiás
   é 19%, no Amapá 18%, na Bahia 20,5%. Conta de luz de R$ 200: R$ 40 no Tocantins, R$ 38 no Pará,
   R$ 36 no Amapá. *(A lei diz; provado.)*

2. **Texto morto nos essenciais.** O art. 27 ainda põe gasolina, álcool e comunicação no inciso I
   (27%) e energia no inciso VI (25%). O STF derrubou comunicação e energia (ADI 7.113, efeitos em
   2024), e a LC 194 vale para os combustíveis; o § 14 já manda os combustíveis para o valor fixo
   por litro. *(Provado que o texto passa da geral; o que vale é a geral.)*

3. **Fundo de pobreza sobre a gasolina.** O § 11 soma 2 pontos (FECOEP) a todo o inciso I, que
   inclui gasolina, álcool e comunicação. A Constituição (ADCT, art. 82, § 1º) só deixa esse
   adicional sobre supérfluos. Pela letra, um tanque de R$ 200 pagaria R$ 58; pelo que vale, R$ 40.
   *(Nossa leitura; hoje é texto morto por causa da LC 194.)*

4. **O inciso II perdeu a exceção.** Antes dizia "18% nas operações internas, exceto as dos incisos
   I e VI"; a Lei 4.141/2023 reescreveu só "20% nas operações e prestações internas". Ao pé da
   letra, a cerveja cabe nos dois: R$ 2,90 ou R$ 2 numa lata de R$ 10. Vale a regra especial, mas o
   texto ficou contraditório. *(Nossa leitura.)*

5. **De 2016 a 2025, nenhuma isenção de IPVA por idade.** A isenção de 15 anos (art. 71, XIII) foi
   revogada pela Lei 3.019/2015; só a Lei 5.039/2026 trouxe os 20 anos da EC 137. Um carro de 25
   anos que vale R$ 12 mil pagava R$ 300; agora não paga. Com 19 anos, um carro de R$ 15 mil paga
   R$ 375, e nada no Pará, em Goiás e no Amapá. E o art. 71, § 5º, I, reescrito em 2023, ainda manda
   processar a isenção do inciso XIII, que não existe. *(Provado; o texto morto é achado.)*

6. **IPVA: degraus.** Carro de R$ 100 mil: R$ 2.500 com 100 cv, R$ 3.500 com 101 (um cavalo custa
   R$ 1.000 por ano). Moto de R$ 20 mil: R$ 500 com 180 cc, R$ 700 com 181. E o imposto de até
   R$ 200 é perdoado (art. 71, XVIII): o carro de R$ 8.000 não paga, o de R$ 8.000,04 paga R$ 200.
   *(Provado.)*

7. **Elétrico isento só se comprado no Tocantins.** Isento em 2026 e 2027 "quando sua aquisição
   ocorrer por meio de concessionária estabelecida neste Estado", com desconto até 2030. Um elétrico
   de R$ 200 mil (150 cv) comprado em Palmas: zero, zero, R$ 3.500, R$ 4.200, R$ 4.900; comprado
   em Goiânia, R$ 7.000 já em 2026. A Constituição (art. 152) proíbe imposto diferente "em razão de
   sua procedência". *(Provado; o conflito é nossa leitura. Goiás faz o mesmo com o carro novo.)*

8. **ITCD: três degraus caros.** O art. 61 dá 2% "quando a base de cálculo for superior a
   R$ 25.000,00 e até R$ 100.000,00", 4% até R$ 500 mil, 6% até R$ 2 milhões e 8% acima, sem dizer
   "sobre o que exceder". Ao pé da letra, a alíquota vale para tudo: um centavo acima de R$ 100 mil
   custa R$ 2.000; acima de R$ 500 mil, R$ 10.000; acima de R$ 2 milhões, R$ 40.000. Desde janeiro
   de 2026 a LC 227 (art. 156, § 2º) manda cobrar faixa por faixa; provamos que a lei cobra mais
   que isso em toda herança acima de R$ 25 mil (R$ 1 milhão: R$ 60 mil contra R$ 47.500).
   *(Provado; a leitura de degrau é nossa.)*

9. **ITCD pelo monte, não pelo quinhão.** O § 1º do art. 61 acha a alíquota pelo "valor total dos
   bens". Três filhos herdam R$ 1 milhão cada: 8% para cada um, R$ 240 mil; pelo quinhão, como pede
   a EC 132, 6%, R$ 180 mil. O mesmo quinhão de R$ 30 mil paga R$ 600 numa herança pequena e
   R$ 2.400 numa grande. *(Nossa leitura.)*

10. **Buraco na tabela da doação.** A doação só é isenta até R$ 1.000 (art. 55, IV), mas a tabela
    começa acima de R$ 25 mil. Uma doação de R$ 10 mil não é isenta e não tem alíquota na lei.
    *(Achado; não sabemos o que a Sefaz cobra.)*

11. **Previdência: no professor, o Estado põe mais que o dobro.** Servidor 14%; o Estado, 20,20% no plano
    capitalizado e 28% no de repartição, mais 8% para professores e servidores da Unitins (Lei
    4.924/2025). Num salário de R$ 6 mil, R$ 2.160 do Estado e R$ 840 do professor. A Lei 9.717
    limita o ente ao dobro do servidor, mas a lei chama os 8% de "suplementar", e a alíquota
    suplementar não entra nesse limite ([Portaria MTP 1.467/2022](https://www.gov.br/previdencia/pt-br/assuntos/rpps/legislacao-dos-rpps/portarias), art. 11,
    § 4º). Como no Pará e no Amapá, os 14% fixos ficam abaixo da União acima de R$ 21.245,97, o que a
    mesma portaria aceita.

12. **Contas de 2025: acima do alerta, abaixo da meta.** Pessoal do Executivo em 44,31% da receita:
    passou do limite de alerta (44,1%), abaixo do prudencial (46,55%); em 2024 eram 46,32%. Dívida
    líquida de R$ 2,52 bilhões, 16,2% da receita. Educação 25,11%: só R$ 15 a 16,5 milhões acima do
    mínimo. Saúde 17,22%. Primário sem a previdência de −R$ 141,5 milhões contra meta de
    −R$ 24,5 milhões: **não cumpriu a meta**. **O órgão declara** "−577,82%" em relação à meta; a
    conta dá +577,82%. O plano de repartição da previdência fechou com −R$ 161,7 milhões.

## O que cumpre

- **EC 137:** desde 2026, para qualquer veículo (Lei 5.039).
- **Teto do ITCD (8%, Senado):** encosta no teto, mas não passa.
- **Lei 9.717:** a parte do Estado fica entre uma e duas vezes a do servidor, fora o adicional do
  professor.
- **Mínimos:** educação e saúde acima do piso; dívida muito abaixo do limite.

## O que não conferimos

- O site da Sefaz (`sefaz.to.gov.br` manda para `www.to.gov.br/sefaz/`; `central3.to.gov.br`
  respondeu 403). Usamos só a compilação da Assembleia e as leis avulsas.
- O regulamento do ICMS e o valor por litro dos combustíveis (LC 192).
- A tabela de valores do IPVA e se a Sefaz já aplica as faixas da LC 227 ao ITCD.
- Se o Tocantins soma doações seguidas (LC 227, art. 155): não procuramos essa regra na lei.
- RRF e Propag: não achamos adesão; não conferimos no Tesouro.
