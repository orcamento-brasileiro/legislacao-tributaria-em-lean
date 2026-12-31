# Mato Grosso do Sul: as regras fiscais em Lean

Módulo: [Legislacao/Estados/MS.lean](../Legislacao/Estados/MS.lean). 29 teoremas, sem `sorry` nem
`axiom`. Conferido com `lake env lean Legislacao/Estados/MS.lean` em 31/12/2026. Um teorema falso
numa cópia (doação de R$ 150 mil paga R$ 3.000) foi recusado.

Os textos foram lidos em 15/12/2026 na base de legislação do Governo do Estado. Ela marca o
revogado com riscado (`<s>`), que tiramos. Quando um texto ainda vai valer, avisa com "OBS: Vigente
a partir de". Duas leis de poucos dias antes da leitura mudam o quadro: a 6.654, de 25/11/2026
(IPVA), e a 6.666, de 10/12/2026 (ICMS). A terceira, a 6.678, de 16/12/2026 (ITCD), saiu depois; foi
lida em 31/12/2026, no Diário Oficial.

## Leis lidas

| Assunto | Texto | Onde |
|---|---|---|
| ICMS, IPVA e ITCD | Lei 1.810/1997, Código Tributário (arts. 41, 41-A, 126, 129, 152 a 157) | [Governo de MS](https://aacpdappls.net.ms.gov.br/appls/legislacao/secoge/govato.nsf/1b758e65922af3e904256b220050342a/037448c46af3acaf04256d410048094b?OpenDocument) |
| ITCD desde 1º/4/2027 | Lei 6.678/2026 (arts. 126, 127-B e 129 novos; arts. 2º e 5º, datas) | [Diário Oficial de MS, 17/12/2026](https://assets.imprensaoficial.ms.gov.br/public/prd/Diario%20Oficial/2026/12/17/DO12364_17_12_2026.pdf), páginas 14 a 16 |
| Previdência | Lei 3.150/2005 (arts. 19-A, 19-C, 22-A e 23) | [Governo de MS](https://aacpdappls.net.ms.gov.br/appls/legislacao/secoge/govato.nsf/1b758e65922af3e904256b220050342a/1113a13db3fd2ed6042570e0006cffbd?OpenDocument) |
| Pessoal, dívida, saúde, educação | RGF (Anexos 1 e 2) do 3º quadrimestre e RREO Anexo 14 de 2025 | [Siconfi, API do Tesouro](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/rgf?an_exercicio=2025&in_periodicidade=Q&nr_periodo=3&co_tipo_demonstrativo=RGF&no_anexo=RGF-Anexo%2001&co_esfera=E&co_poder=E&id_ente=50) |

As Leis 6.654 e 6.666 foram lidas como alterações já incorporadas ao texto compilado. Não abrimos
o Diário Oficial de cada uma.

## O que achamos

**1. O pessoal passou do alerta em 2025.**
- **O órgão diz:** o RGF declara o pessoal do Executivo em 44,2% da receita corrente líquida. O
  alerta da LRF é 44,1% (90% do limite de 49%). Ficou abaixo do prudencial (46,55%) e do máximo.
- **Em dinheiro:** passou do alerta por uns R$ 22 milhões, numa folha de R$ 9,77 bilhões.
- **A lei diz:** no alerta, o Tribunal de Contas avisa o Estado (LRF, art. 59, § 1º, II). As
  proibições só começam no prudencial.

**2. A meta de primário não foi cumprida.**
- **O órgão diz:** a meta de 2025 era um superávit de R$ 366 milhões. O resultado foi um déficit de
  R$ 439 milhões, R$ 805 milhões abaixo.
- No lote, foi o único estado a ficar abaixo da meta; DF, ES e MT ficaram acima.

**3. Saúde no limite.**
- **O órgão diz:** 12,27% em saúde (mínimo 12%).
- **Em dinheiro:** a folga é de R$ 51 a 54 milhões num gasto de R$ 2,39 bilhões. Educação ficou
  folgada, com 30,9%.

**4. ICMS geral de 17% para 19% em 11/3/2027.**
- **A lei diz:** a Lei 6.666, de 10/12/2026, sobe a geral (art. 41, III) de 17% para 19%. Luz,
  comunicação e etanol estão no mesmo inciso e sobem junto.
- **Em dinheiro:** num produto de R$ 100, de R$ 17 para R$ 19. Numa conta de luz de R$ 200, de R$ 34
  para R$ 38.
- **Provado:** os essenciais ficam na geral, antes e depois (LC 194). O fundo de pobreza (2 pontos)
  só pega arma, bebida, cigarro, joia e perfume.
- **Nossa leitura:** a lei saiu em dezembro e vale 90 dias depois, já no ano seguinte. Cumpre as
  duas esperas da Constituição (art. 150, III, "b" e "c").
- **Comparação:** antes, o MS empatava com o MT (17%). Depois, fica acima do MT e de SP (18%), igual
  a Goiás (19%) e abaixo do Paraná (19,5%).
- **Texto morto:** a alínea que dividia os 28% da bebida ("27% para o Tesouro") também cai em março
  de 2027. O inciso VIII fica dizendo "sendo que deste total:" sem nada depois.

**5. O IPVA cai em 2027.**
- **A lei diz:** a Lei 6.654, de 25/11/2026, baixa o carro de 5% para 3%, o carro a diesel de 6%
  para 3% e o caminhão de 3% para 1,5%. A moto fica em 2%.
- **Em dinheiro:** o carro de R$ 100 mil pagava R$ 5.000 em 2026, mais que SP (R$ 4.000), Goiás
  (R$ 3.750) e MT (R$ 3.000). Em 2027 paga R$ 3.000, igual ao MT. A caminhonete a diesel de
  R$ 300 mil cai de R$ 18.000 para R$ 9.000.
- **O que mais diz:** isento com mais de 15 anos. Essa idade já foi 15, passou a 20 em 2016 e
  voltou a 15 em 2022; provamos que cumpre a EC 137. A pessoa com deficiência paga 40% do imposto
  (redução, não isenção).

**6. ITCD: até 31/3/2027, alíquota única, com degrau, e fatiar compensa.**
- **A lei diz:** 6% na herança e 3% na doação (art. 129), para qualquer valor.
- **Nossa leitura:** não cumpre a progressividade da EC 132; provamos que dividir a herança não muda
  o imposto.
- **Degrau:** herança de até R$ 100 mil por herdeiro é isenta. Com R$ 100.000,01, paga R$ 6.000.
- **Fatiar compensa:** a doação de até R$ 100 mil é isenta. Nas doações seguidas no mesmo ano, a que
  passa do limite paga só sobre o excesso (§ 3º). Então R$ 150 mil de uma vez pagam R$ 4.500. Em
  duas doações no mesmo ano (R$ 100 mil e R$ 50 mil), pagam R$ 1.500. Com a segunda no ano
  seguinte, nada. A LC 227 quer o contrário: que fatiar não mude o imposto.
- **Comparação:** herança de R$ 1 milhão para um herdeiro paga R$ 60.000 no MS (R$ 57.000 desde
  1º/4/2027), R$ 12.030,50 no MT e R$ 63.500 em Goiás.

**7. ITCD: desde 1º/4/2027, por faixas (Lei 6.678/2026).**
- **A lei diz:** na herança, 2% até R$ 50 mil, 4% de R$ 50 mil a R$ 100 mil e 6% acima. Na doação, 1%,
  2% e 3%. Cada alíquota vale só no seu pedaço, e conta o que cada herdeiro recebe.
- **Em dinheiro:** acima de R$ 100 mil, toda herança paga R$ 3.000 a menos e toda doação R$ 1.500 a
  menos, seja qual for o tamanho (provado). R$ 1 milhão para um herdeiro paga R$ 57.000; para quatro,
  R$ 48.000.
- **Degrau:** a isenção até R$ 100 mil continua, e quem passa dela paga desde o primeiro real. Com
  R$ 100.000,01, a herança paga R$ 3.000 e a doação, R$ 1.500: metade do degrau de antes. Na herança,
  pagar desde o primeiro real é nossa leitura; na doação a lei diz (art. 126, § 2º).
- **Fatiar:** as doações do mesmo doador à mesma pessoa em 12 meses são somadas. Provado: dentro de 12
  meses, fatiar não muda o imposto. Com mais de 12 meses entre uma e outra, cada doação de até
  R$ 100 mil continua isenta. As doações feitas antes de 1º/4/2027 não entram na soma (art. 2º).
- **A data:** o Diário Oficial diz 1º/4/2027 (art. 5º, II). O texto compilado do Governo anota
  1º/1/2027. Seguimos o Diário Oficial.

**8. O aposentado do MS é o que mais paga no lote.**
- **A lei diz:** "enquanto perdurar a situação de déficit atuarial", o aposentado paga 14% sobre o
  que passa de um salário mínimo. Com doença grave, sobre o que passa de 3 salários mínimos.
- **Em dinheiro:** com R$ 6 mil, R$ 613,06 no MS, R$ 481,69 no DF, R$ 427,50 em Goiás, R$ 378 no MT
  e zero no ES. Com doença grave, R$ 159,18.
- **Lado do Estado:** paga 28% desde fevereiro de 2025, o dobro do servidor. É o máximo que a Lei
  9.717 deixa.
- **O órgão diz:** o RREO mostra déficit de R$ 958 milhões no RPPS civil e de R$ 646 milhões no
  militar, em 2025.

## O que cumpre

- O fundo de pobreza (FECOMP) fica só em supérfluos.
- Os essenciais ficam na geral.
- A lei do IPVA cumpre a EC 137.
- O ITCD não passa de 8%.
- Dívida líquida em 24,96% da receita (limite 200%).
- Educação: 30,9%.
- Saúde: 12,27%, justa.

## Comparação com os vizinhos

| | MS | MT | Goiás | SP |
|---|---|---|---|---|
| ICMS geral | 17%, 19% desde 11/3/2027 | 17% | 19% | 18% |
| IPVA, carro de R$ 100 mil | R$ 5.000 (2026), R$ 3.000 (2027) | R$ 3.000 | R$ 3.750 | R$ 4.000 |
| ITCD, herança de R$ 1 milhão | R$ 60.000, R$ 57.000 desde 1º/4/2027 | R$ 12.030,50 | R$ 63.500 | |
| Aposentado com R$ 6 mil | R$ 613,06 | R$ 378 | R$ 427,50 | |

## O que não conferimos

- O Diário Oficial das Leis 6.654 e 6.666; usamos o texto compilado do Governo.
- Se há ação no STF contra a alta do ICMS ou contra o ITCD de alíquota única.
- As outras mudanças da Lei 6.678 (bens em outro estado, imunidades, fim do usufruto) não entraram no
  modelo.
- Decretos de redução de base (a luz e o etanol podem ter carga menor por decreto: art. 41, § 1º-A,
  e art. 43).
- O desconto de 15% do IPVA de 2027 para quem paga até 28/12/2026: está na lei, mas não entrou no
  modelo.
- Os militares e as pensões, que têm regras próprias (art. 19-D).
