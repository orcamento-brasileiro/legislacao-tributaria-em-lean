# Rio Grande do Sul: notas do protótipo Lean

Módulo: [Legislacao/Estados/RS.lean](../Legislacao/Estados/RS.lean) (namespace `Estados.RS`, 32
teoremas, sem `sorry` nem `axiom`). Conferido com `lake env lean Legislacao/Estados/RS.lean`. Teste
de sanidade: numa cópia, um valor de IPVA trocado e uma desigualdade invertida foram recusados.

Lido em 15/12/2026. Só texto oficial; reportagem não foi usada como fonte.

## Leis e dados lidos

| Assunto | Texto | Onde |
|---|---|---|
| ICMS | Lei 8.820/1989, arts. 12, 13 e 13-A (atualizada até a Lei 16.496/2026) | [Sefaz-RS, legislação](https://legislacao.sefaz.rs.gov.br/Site/Document.aspx?inpKey=109360) |
| ICMS | Regulamento do ICMS (Decreto 37.699/1997), Livro I, arts. 26 a 29 e notas | [Sefaz-RS](https://legislacao.sefaz.rs.gov.br/Site/Document.aspx?inpKey=109362) |
| IPVA | Lei 8.115/1985, arts. 4º, 9º e 12 (atualizada até a Lei 16.307/2025) | [Sefaz-RS](https://legislacao.sefaz.rs.gov.br/Site/Document.aspx?inpKey=109693) |
| IPVA | Regulamento (Decreto 32.144/1985), arts. 12 e 14; descontos de 2026 | [Sefaz-RS](https://legislacao.sefaz.rs.gov.br/Site/Document.aspx?inpKey=109694) |
| ITCD | Lei 8.821/1989, arts. 3º, 7º, 8º, 18 e 19 (atualizada até a Lei 16.244/2024) | [Sefaz-RS](https://legislacao.sefaz.rs.gov.br/Site/Document.aspx?inpKey=109695) |
| ITCD | Nota da Receita Estadual de 24/08/2026 ("a Lei 8.821 permanece em vigor") | [Receita-RS](https://atendimento.receita.rs.gov.br/24-08-2026-receita-estadual-esclarece-sobre-procedimentos-relativos-ao-itcd) |
| UPF-RS 2026 | R$ 28,3264 (IN RE 111/25) | [Receita-RS](https://atendimento.receita.rs.gov.br/upf-rs) |
| Previdência | LC 15.429/2019 (muda a LC 13.758/2011, art. 10-A, e a LC 15.142/2018, art. 16) | [Assembleia (PDF)](https://ww3.al.rs.gov.br/filerepository/repLegis/arquivos/15.429.pdf) |
| Gasto | Constituição do Estado, arts. 202, 236 e 244 (até a EC 86/2026) | [Assembleia](https://www2.al.rs.gov.br/dal/LinkClick.aspx?fileticket=AixRs5bbgtw%3D&tabid=3683&mid=5359) |
| Dívida | LC 206/2024 (enchentes) | [Planalto](https://www.planalto.gov.br/ccivil_03/leis/lcp/lcp206.htm) |
| Dívida | LC 212/2025 (Propag), arts. 5º e 7º | Planalto (cópia lida por outra sessão) |
| Herança | LC 227/2026, arts. 155 a 157 | Planalto (cópia lida por outra sessão) |
| IPVA | EC 137/2025 (CF, art. 155, § 6º, III, e) | Planalto (cópia lida por outra sessão) |
| Teto RRF 2025 | Nota do governo, 03/12/2026 (o órgão diz) | [estado.rs.gov.br](https://estado.rs.gov.br/leite-apresenta-ao-ministerio-da-fazenda-propostas-para-avancar-na-adesao-do-rs-ao-propag-e-esclarece-situacao-do-teto-de-gastos) |
| Propag | Pedido de adesão (o órgão diz) | [estado.rs.gov.br](https://estado.rs.gov.br/governo-do-estado-encaminha-a-uniao-pedido-de-adesao-ao-propag) |
| Números 2025 | RGF do 3º quadrimestre (Anexos 1 e 2) e RREO do 6º bimestre (Anexo 14), id_ente 43 | [API do Siconfi](https://apidatalake.tesouro.gov.br/ords/siconfi/tt/) |

O portal da Sefaz-RS abre o texto num quadro; para baixar, é preciso abrir `Document.aspx` antes e
depois pedir `DocumentView.aspx?inpKey=…&inpCodDispositive=0` com o mesmo cookie. O texto revogado
vem riscado (`<strike>` ou CSS `line-through`) e foi tirado antes da leitura.

## Achados

1. **A lei do ICMS ainda diz 25% para conta de luz, gasolina e telefone.** A Lei 8.820 (art. 12,
   I) não foi mudada depois da LC 194/2022. Quem baixa a alíquota para 17% é o Regulamento, que
   "suspende a eficácia" da lei citando a CF, art. 24, § 4º (lei federal geral suspende lei
   estadual contrária). Na prática se cobra 17%, mas o texto da lei diz outra coisa. Em R$ 100 de
   conta de luz, R$ 25 pela lei e R$ 17 pelo regulamento.
2. **O Ampara (fundo de pobreza) da TV por assinatura também está suspenso** pelo regulamento;
   continua para bebida alcoólica, cerveja sem álcool, cigarro e perfume (+2 pontos). Esses 2 pontos
   ficam todos com o Estado: as cidades não recebem 25% deles.
3. **Cerveja:** a lei ainda tem a alínea de 18% para cerveja (condicionada a um termo de acordo de
   1997); o regulamento não tem mais essa alíquota, e a cerveja paga 25% + 2.
4. **Cesta básica a 7%** de verdade, mas por três reduções de base de cálculo sobre 17%, 18% e 12%
   (provado: as três dão 7%).
5. **IPVA, degrau do mínimo:** imposto abaixo de 4 UPF (R$ 113,31) não é cobrado. Um carro de
   R$ 3.776 não paga; um de R$ 3.777 paga R$ 113,31.
6. **IPVA, "mais de 20 anos" × "20 anos ou mais":** a lei gaúcha isenta só depois dos 20 anos; a
   EC 137/2025 diz "20 anos ou mais". Carro de R$ 15 mil com 20 anos exatos: R$ 450 pela lei,
   nada pela Constituição.
7. **IPVA, pessoa com deficiência:** isenção até 5.094 UPF de valor. Um centavo acima e se paga o
   imposto inteiro (R$ 4.328,85 num carro de R$ 144.295).
8. **IPVA, art. 12 com texto morto:** a lei ainda manda 50% do IPVA para o DAER, regra que o STF
   julgou inconstitucional em 1986.
9. **ITCD com degraus:** a herança paga 0%, 3%, 4%, 5% ou 6% **sobre o valor inteiro**, conforme a
   faixa. R$ 1 a mais de herança em 2.000 UPF (R$ 56.652,80) custa R$ 1.699,61; em 10.000 UPF, mais
   R$ 2.832,68. A LC 227/2026 (art. 156, § 2º, em vigor desde 14/01/2026) manda cobrar cada
   alíquota só "naquilo que a exceder", sem degrau. A lei gaúcha não foi mudada, e a Receita disse em
   24/08/2026 que ela "permanece em vigor". Provado: com as mesmas alíquotas, a lei sempre cobra
   pelo menos o que a LC 227 cobraria. Herança de R$ 1 milhão: R$ 50.000 pela lei e R$ 36.969,86
   faixa a faixa.
10. **ITCD, quem paga a doação:** a lei gaúcha põe o doador (art. 8º); a LC 227 (art. 157) põe o
    donatário. Não modelado.
11. **Previdência:** a tabela do servidor ativo é a da União (mesmas alíquotas e mesmos limites de
    2019 reajustados pelo índice do INSS). O aposentado com déficit paga sobre o que passa do
    **salário mínimo** (na União, só acima do teto do INSS): com R$ 5 mil, R$ 379,94 por mês contra
    nada na União; com R$ 10 mil, R$ 1.087,56 contra R$ 221,05.
12. **Pessoal do Executivo em alerta:** 44,16% da receita em 2025, acima do alerta de 44,1%.
13. **Dívida:** líquida de 1,74 vez a receita (limite 2, alerta 1,8). A bruta já passa de 2 vezes
    (2,06).
14. **Educação abaixo da Constituição do Estado:** o RS aplicou 29,58% (acima dos 25% federais),
    mas a Constituição gaúcha (art. 202) manda 35%. Faltaram cerca de R$ 2,95 bilhões em 2025. A
    mesma Constituição (art. 244, § 3º) manda 10% da receita tributária líquida para a saúde, abaixo
    dos 12% federais, que prevalecem.
15. **Teto de gastos do RRF em 2025** (o órgão diz): o Tesouro Nacional apontou R$ 218 milhões acima
    do teto; o Estado diz que R$ 531 milhões de acordos judiciais com o Ministério Público (para
    cumprir os mínimos de saúde e educação) não entram. Se não entrarem, sobra folga de R$ 313
    milhões. A disputa está no STF (ACO 3774).
16. **Resultado primário de 2025:** meta de −R$ 362 milhões, apurado −R$ 1,99 bilhão (RREO).
17. **Propag:** em todas as oito combinações da LC 212, o Estado continua pondo 4 pontos do saldo
    por ano (juros + fundo + investimento), menos 1 ponto para cada 10% amortizados na entrada.

## O que não foi conferido

- Lei 11.400/1999 (Bom Motorista, desconto do IPVA): não lida.
- Valores em reais por litro da gasolina e do diesel (Convênio ICMS 15/2023, monofásico): não lidos.
- A tabela de 2026 da previdência publicada pelo próprio Estado (usamos a da União, que a lei
  manda seguir pelo reajuste); e se a cobrança do aposentado acima do salário mínimo está ativa
  hoje na folha (a lei diz "enquanto perdurar" o déficit; não achamos fonte oficial recente).
- Quanto o Estado paga ao fundo (2 vezes no regime antigo e 1 vez no FUNDOPREV): só a lei.
- O saldo exato da dívida com a União e o valor que a LC 206 deixou de cobrar.
- A base exata da educação (o "falta" usa a base que o próprio percentual implica).
- A ACO 3774 no STF: não lida.
- Os incisos III e V do art. 3º da Lei 8.821 (isenções do ITCD) foram julgados inconstitucionais
  (ADI 6825); não modelados.

## Para o README

### 30. Rio Grande do Sul ([Legislacao/Estados/RS.lean](Legislacao/Estados/RS.lean), [notas](estados/RS.md))

Lidos em 15/12/2026: Lei 8.820/1989 e Regulamento do ICMS; Lei 8.115/1985 (IPVA) e regulamento; Lei
8.821/1989 (ITCD); LC 15.429/2019 (previdência); Constituição do Estado (arts. 202 e 244); LC
206/2024 e LC 212/2025; RGF e RREO de 2025 no Siconfi. 32 teoremas, sem `sorry`.

**A lei diz:**
- ICMS geral de 17%. A lei ainda diz 25% para energia, gasolina e comunicação; o regulamento
  suspende e cobra 17%. Bebida, cigarro e perfume pagam 25% mais 2 pontos do fundo de pobreza.
- IPVA de 3% (carro), 2% (moto) e 1% (caminhão e locadora). Isentos: elétrico, imposto abaixo de 4
  UPF e veículo "há mais de 20 anos".
- Herança de 0% a 6% e doação de 3% ou 4%, cada alíquota sobre o valor inteiro.
- Servidor ativo com a mesma tabela da União; aposentado, com déficit, paga acima do salário mínimo.
- Constituição do Estado: 35% da receita de impostos na educação.

**Provado:**
- Depois do regulamento, nenhum produto essencial paga mais que 17% (LC 194 respeitada).
- Degraus: carro de R$ 3.777 paga R$ 113,31 e um de R$ 3.776 nada; R$ 1 a mais de herança em
  R$ 56.652,80 custa R$ 1.699,61.
- A lei do ITCD sempre cobra pelo menos o que a LC 227 cobraria faixa a faixa; herança de R$ 1
  milhão: R$ 50.000 contra R$ 36.969,86.
- Aposentado de R$ 5 mil paga R$ 379,94 por mês (na União, nada).
- 2025: pessoal do Executivo em 44,16% (alerta); dívida líquida de 1,74 vez a receita; educação
  29,58%, cerca de R$ 2,95 bilhões abaixo dos 35% do Estado.
- Propag: em toda opção, o esforço anual continua sendo 4 pontos do saldo, menos 1 por 10%
  amortizados.

**Nossa leitura:** a LC 227 (art. 156, § 2º) já vale e manda cobrar a herança faixa a faixa; a lei
gaúcha não foi mudada e a Receita diz que ela segue em vigor. A EC 137 isenta o carro com "20 anos
ou mais"; a lei gaúcha, só com "mais de 20". Nos dois casos a lei estadual cobra mais que a regra
nacional.

**Falta:** Bom Motorista; valores por litro dos combustíveis; tabela 2026 da previdência publicada
pelo Estado e se a cobrança acima do salário mínimo está ativa; saldo da dívida com a União; a ACO
3774 (teto do RRF).
