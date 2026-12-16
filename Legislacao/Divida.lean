/-!
# A dívida da União: como ela cresce, a "regra de ouro" e o Banco Central

Constituição, arts. 52, VI, 164 e 167, III, e LC 200/2023, art. 2º. Textos lidos no Planalto em
16/12/2026 (Constituição compilada e www.planalto.gov.br/ccivil_03/leis/lcp/lcp200.htm), sem o
texto riscado.

Valores em reais (ou em bilhões, como cada teorema diz). A ligação com os impostos: o que entra de
imposto menos o que sai de gasto, sem os juros, é o resultado primário (ver `RegraFiscal`). Se ele
não cobre os juros da dívida, o Tesouro pega emprestado a diferença, e a dívida cresce.
-/

namespace Divida

/-! ## Como a dívida cresce de um ano para o outro

A lei não escreve esta conta: é a conta de caixa por trás dela. **Nossa leitura** (não é fato) e
simplificada: ficam de fora a variação do dólar sobre a dívida externa, as privatizações, o
reconhecimento de dívidas antigas e as operações do Banco Central. -/

/-- A dívida no fim do ano: a do começo, mais os juros, menos a sobra do resultado primário (um
déficit primário entra como sobra negativa e aumenta a dívida). -/
def dividaSeguinte (divida juros primario : Rat) : Rat := divida + juros - primario

/-- Com dívida de R$ 10.000 bilhões e R$ 900 bilhões de juros: uma sobra de R$ 100 bilhões deixa a
dívida em R$ 10.800 bilhões; um déficit de R$ 50 bilhões, em R$ 10.950 bilhões. -/
theorem divida_exemplos :
    dividaSeguinte 10000 900 100 = 10800 ∧ dividaSeguinte 10000 900 (-50) = 10950 := by
  native_decide

/-- A dívida só não cresce se a sobra primária pagar todos os juros. -/
theorem nao_cresce_sse (d j p : Rat) : dividaSeguinte d j p ≤ d ↔ j ≤ p := by
  unfold dividaSeguinte; constructor <;> intro h <;> grind

/-! ## O que segura a dívida em relação ao tamanho do país

LC 200, art. 2º, § 1º: as metas são compatíveis com a dívida "até a estabilização da relação entre
a Dívida Bruta do Governo Geral (DBGG) e o Produto Interno Bruto (PIB)". § 4º: "A apuração do
resultado primário e da relação entre a DBGG e o PIB será realizada pelo Banco Central do Brasil".

Se a dívida rende juro `i` ao ano e a economia (o PIB em reais) cresce `g` ao ano, a dívida fica do
mesmo tamanho em relação ao PIB quando a sobra primária é `dívida × (i − g)`. -/

/-- A sobra primária que deixa a dívida do mesmo tamanho em relação ao PIB (taxas em fração: 0,12
é 12%). -/
def primarioQueEstabiliza (divida i g : Rat) : Rat := divida * (i - g)

/-- Com essa sobra, a dívida cresce exatamente o mesmo que o PIB. -/
theorem estabiliza (d i g : Rat) :
    dividaSeguinte d (d * i) (primarioQueEstabiliza d i g) = d * (1 + g) := by
  unfold dividaSeguinte primarioQueEstabiliza; grind

/-- Dívida de R$ 10.000 bilhões, juro de 12% e economia crescendo 8% em reais: é preciso sobrar
R$ 400 bilhões para a dívida não subir em relação ao PIB. Se a economia crescer 12%, basta zero. Se
o juro cair para 10%, bastam R$ 200 bilhões. -/
theorem estabiliza_exemplos :
    primarioQueEstabiliza 10000 (12 / 100) (8 / 100) = 400 ∧
    primarioQueEstabiliza 10000 (12 / 100) (12 / 100) = 0 ∧
    primarioQueEstabiliza 10000 (10 / 100) (8 / 100) = 200 := by native_decide

/-! ## O Banco Central e os juros (Constituição, art. 164)

Art. 164: "A competência da União para emitir moeda será exercida exclusivamente pelo banco
central. § 1º É vedado ao banco central conceder, direta ou indiretamente, empréstimos ao Tesouro
Nacional [...]. § 2º O banco central poderá comprar e vender títulos de emissão do Tesouro Nacional,
com o objetivo de regular a oferta de moeda ou a taxa de juros. § 3º As disponibilidades de caixa da
União serão depositadas no banco central".

Ou seja: o Tesouro não pode cobrir a falta pedindo dinheiro ao Banco Central; tem de vender títulos
a quem quiser comprar. E o juro desses títulos acompanha a Selic, que o Banco Central decide para
controlar a inflação. -/

/-- Quanto os juros de um ano mudam, em reais, quando a Selic muda `pontos` pontos percentuais e uma
parte `parteSelic` (fração) da dívida paga juro atrelado a ela. **Nossa leitura** (não é fato):
simplificação para um ano inteiro com a taxa nova. -/
def jurosAMais (divida parteSelic pontos : Rat) : Rat := divida * parteSelic * (pontos / 100)

/-- Exemplo com números inventados: se metade de uma dívida de R$ 10.000 bilhões segue a Selic, um
ponto a mais de Selic custa R$ 50 bilhões num ano, e esse dinheiro vira dívida se não houver sobra
para pagá-lo. -/
theorem selic_exemplo :
    jurosAMais 10000 (1 / 2) 1 = 50 ∧
    dividaSeguinte 10000 (900 + jurosAMais 10000 (1 / 2) 1) 0 = 10950 := by native_decide

/-! ## A "regra de ouro" (Constituição, art. 167, III)

É proibida "a realização de operações de créditos que excedam o montante das despesas de capital,
ressalvadas as autorizadas mediante créditos suplementares ou especiais com finalidade precisa,
aprovados pelo Poder Legislativo por maioria absoluta". Em palavras simples: o governo só pode pegar
emprestado para investir (obras, compra de equipamentos, empréstimos que vão voltar, pagamento da
própria dívida), não para pagar salário ou conta do dia a dia, a não ser que o Congresso autorize
por maioria absoluta. -/

/-- A regra de ouro foi cumprida no ano: os empréstimos (`operacoesCredito`), tirados os que o
Congresso autorizou por maioria absoluta (`autorizados`), não passam das despesas de capital. -/
def regraDeOuro (operacoesCredito despesasCapital autorizados : Rat) : Bool :=
  decide (operacoesCredito - autorizados ≤ despesasCapital)

/-- R$ 1.500 bilhões de empréstimos e R$ 1.300 bilhões de despesas de capital: a regra só é
cumprida se o Congresso autorizar pelo menos R$ 200 bilhões. -/
theorem regra_de_ouro_exemplos :
    regraDeOuro 1500 1300 0 = false ∧ regraDeOuro 1500 1300 199 = false ∧
    regraDeOuro 1500 1300 200 = true := by native_decide

/-! ## Limite da dívida (Constituição, art. 52, VI)

Compete ao Senado "fixar, por proposta do Presidente da República, limites globais para o montante
da dívida consolidada da União, dos Estados, do Distrito Federal e dos Municípios". Os limites dos
estados estão nos módulos `Estados`. -/

end Divida
