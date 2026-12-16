import Legislacao.Cide

/-!
# Sistema S, Incra e salário-educação: as contribuições "de terceiros" sobre a folha

Além do INSS (seção 20), a empresa paga sobre a folha contribuições que a Receita cobra e repassa
a outras entidades ("terceiros"). Textos lidos no Planalto em 15/12/2026:

* Sesi: DL 9.403/1946, art. 3º, § 1º (2%); **Lei 8.036/1990, art. 30: reduzida para 1,5%**.
* Sesc: DL 9.853/1946, art. 3º, § 1º (2%); a mesma Lei 8.036, art. 30, reduz para 1,5%.
* Senai: DL 6.246/1944, art. 1º (1%). Senac: DL 8.621/1946, art. 4º (1%).
* Sebrae, Apex e ABDI: Lei 8.029/1990, art. 8º, § 3º ("adicional às alíquotas" das contribuições
  do DL 2.318: 0,3% desde 1993) e § 4º (a divisão).
* Incra: DL 1.146/1970, art. 3º (adicional de 0,4%) e art. 1º (metade ao Incra, metade ao
  Funrural, que acabou): 0,2%.
* Salário-educação: Lei 9.424/1996, art. 15 (2,5%; 1% de taxa ao INSS; 90% pela arrecadação de
  cada estado, 1/3 federal e 2/3 estadual e municipal); Lei 9.766/1998, art. 2º (estado e cidades
  dividem pelos alunos).
* Teto de 20 salários mínimos: Lei 6.950/1981, art. 4º, parágrafo único; DL 2.318/1986, arts. 1º
  e 3º (texto da Câmara: o Planalto não abriu).
* Senar 2,5% (Lei 8.315/1991, art. 3º, I) e Sescoop 2,5% (MP 2.168-40, art. 10, I): anotados, sem
  conta.
* Sest/Senat: Lei 8.706/1993, arts. 7º e 8º, e Decreto 1.007/1993, art. 1º.

**O órgão diz** (tabela de terceiros da Receita, códigos FPAS): indústria e comércio pagam 5,8%:
2,5 salário-educação + 0,2 Incra + 1 Senai/Senac + 1,5 Sesi/Sesc + 0,6 Sebrae.
-/

namespace SistemaS

/-! ## As alíquotas, lei por lei -/

/-- Sesi e Sesc: 2% no decreto-lei de 1946, 1,5% desde a Lei 8.036/1990. -/
def sesiOriginal : Rat := 2
def sesi : Rat := 3/2
def senai : Rat := 1
/-- Adicional do Sebrae (Lei 8.029, art. 8º, § 3º, c): três décimos por cento. -/
def adicionalSebrae : Rat := 3/10
/-- Incra: metade do adicional de 0,4% do DL 1.146. -/
def incra : Rat := 4/10 / 2
def salarioEducacao : Rat := 5/2

/-- "Adicional às alíquotas" (no plural): a lei não diz se o 0,3% entra uma vez ou em cada
alíquota. Somado a cada uma das duas (Sesi e Senai, ou Sesc e Senac), dá 0,6%. -/
def sebraeUmaVez : Rat := adicionalSebrae
def sebraeEmCada : Rat := adicionalSebrae * 2

/-- Total de terceiros de uma indústria (ou comércio: mesmas alíquotas). -/
def terceiros (sebrae : Rat) : Rat := salarioEducacao + incra + senai + sesi + sebrae

/-- **O órgão diz 5,8%.** Esse número só sai se o adicional do Sebrae for contado em cada uma das
duas alíquotas (0,6%); contado uma vez, seriam 5,5%. Incra: 0,4% ÷ 2 = 0,2%. -/
theorem fpas_5_8 :
    incra = 1/5 ∧ terceiros sebraeEmCada = 29/5 ∧ terceiros sebraeUmaVez = 11/2 := by
  native_decide

/-- Pelos decretos de 1946, sem a redução de 1990, seriam 6,3%. -/
theorem sem_a_lei_de_1990 :
    salarioEducacao + incra + senai + sesiOriginal + sebraeEmCada = 63/10 := by native_decide

/-- Num salário de R$ 3.000, a empresa paga R$ 174 por mês aos terceiros. Desse valor, R$ 75 vão
para a educação pública (salário-educação) e R$ 75 para Sesi e Senai. -/
theorem salario_tres_mil :
    3000 * terceiros sebraeEmCada / 100 = 174 ∧
    3000 * salarioEducacao / 100 = 75 ∧ 3000 * (sesi + senai) / 100 = 75 := by native_decide

/-! ## Simples Nacional: não paga

LC 123/2006, art. 13, § 3º: as optantes ficam dispensadas das contribuições às entidades do
art. 240 da Constituição e "demais entidades de serviço social autônomo". -/

def terceirosDaEmpresa (simples : Bool) (folha : Rat) : Rat :=
  if simples then 0 else folha * terceiros sebraeEmCada / 100

/-- A mesma folha de R$ 100 mil: R$ 5.800 por mês fora do Simples, zero dentro. -/
theorem simples_nao_paga :
    terceirosDaEmpresa false 100000 = 5800 ∧ terceirosDaEmpresa true 100000 = 0 := by
  native_decide

/-! ## Sest e Senat: o transporte (Lei 8.706/1993)

Art. 7º, I: as empresas de transporte rodoviário continuam pagando o que pagavam ao Sesi e ao Senai,
mas o dinheiro vai para o Sest e o Senat. Art. 7º, II: o caminhoneiro autônomo paga 1,5% (Sest) e
1% (Senat) do salário de contribuição. Art. 8º: das receitas, 10% ficam com a CNT (a confederação
das empresas de transporte) como "taxa de administração superior". O Decreto 1.007, art. 2º, § 1º
(redação do Decreto 1.092/1994), estende a regra às locadoras de veículos, às transportadoras de
valores e às distribuidoras de petróleo. -/

def sest : Rat := 3/2
def senat : Rat := 1

/-- A empresa de transporte paga o mesmo total que uma indústria; só muda quem recebe. -/
theorem transporte_paga_igual :
    sest = sesi ∧ senat = senai ∧
    salarioEducacao + incra + senat + sest + sebraeEmCada = terceiros sebraeEmCada := by
  native_decide

/-- Parte da CNT: 10% do que Sest e Senat recebem. -/
def parteCnt (receita : Rat) : Rat := receita * (10/100)

/-- Uma transportadora com folha de R$ 100 mil paga R$ 2.500 por mês a Sest e Senat; R$ 250 ficam
com a CNT. -/
theorem transportadora_cem_mil :
    100000 * (sest + senat) / 100 = 2500 ∧ parteCnt 2500 = 250 := by native_decide

/-- **Nossa leitura** da base do caminhoneiro: o Decreto 3.048 (art. 201, § 4º) manda a empresa
que contrata calcular sobre 20% do frete; o § 19 do art. 214, que dizia o mesmo para o salário de
contribuição do autônomo, aparece revogado no Planalto. Com 20%, um frete de R$ 10.000 rende R$ 50
a Sest e Senat: 0,5% do frete. -/
def baseCaminhoneiro (frete : Rat) : Rat := frete * (20/100)

theorem caminhoneiro_frete_dez_mil :
    baseCaminhoneiro 10000 * (sest + senat) / 100 = 50 := by native_decide

/-! ## O teto de 20 salários mínimos

A Lei 6.950/1981 limitou a base a 20 salários mínimos, também nas contribuições "arrecadadas por
conta de terceiros". O DL 2.318/1986 tirou esse limite da contribuição da empresa à Previdência
(art. 3º) e do Sesi/Senai/Sesc/Senac (art. 1º). **O órgão diz** (STJ, Tema 1.079, 2024): não há
teto para o Sistema S; segundo a imprensa, o Tema 1.390 (fev/2026) estendeu isso a
salário-educação, Incra e outros. -/

/-- Base com teto: o salário, até 20 salários mínimos. -/
def baseComTeto (sm s : Rat) : Rat := min s (20 * sm)

/-- Com o teto, quem ganha acima de 20 mínimos gera a mesma contribuição; sem ele, a diferença é
a alíquota sobre o que passa de 20 mínimos. Geral, para qualquer salário mínimo e alíquota. -/
theorem o_que_o_teto_mudaria (sm s a : Rat) (h : 20 * sm ≤ s) :
    baseComTeto sm s * a = 20 * sm * a ∧
    s * a - baseComTeto sm s * a = (s - 20 * sm) * a := by
  unfold baseComTeto
  have : min s (20 * sm) = 20 * sm := by grind
  rw [this]; constructor <;> grind

/-- Abaixo do teto, nada muda. -/
theorem abaixo_do_teto (sm s : Rat) (h : s ≤ 20 * sm) : baseComTeto sm s = s := by
  unfold baseComTeto; grind

/-! ## A divisão do adicional do Sebrae

Lei 8.029, art. 8º, § 4º. A redação da Lei 11.080/2004 dava 85,75% ao Sebrae, 12,25% à Apex e
2% à ABDI. A MP 907/2019 trocou para 70% Sebrae, 12,25% Apex, 2% ABDI e 15,75% Embratur. **A lei de
conversão (Lei 14.002/2020) não repetiu essa mudança**: o art. 15 da MP falava das "contribuições
sociais a que se refere o § 4º do art. 8º da Lei 8.029" como receita da Embratur, e o art. 14 da
lei não fala. No Planalto, o texto da MP na Lei 8.029 está riscado (por estilo de página, não pela
marca `<strike>`, que nossa primeira leitura procurava) e a redação em vigor é a de 2004. Vale a
divisão de 2004; a da MP fica aqui só para comparar. -/

structure DivisaoSebrae where
  sebrae : Rat
  apex : Rat
  abdi : Rat
  embratur : Rat

def DivisaoSebrae.soma (d : DivisaoSebrae) : Rat := d.sebrae + d.apex + d.abdi + d.embratur

def lei2004 : DivisaoSebrae := ⟨8575/100, 1225/100, 2, 0⟩
def mp907 : DivisaoSebrae := ⟨70, 1225/100, 2, 1575/100⟩

/-- As duas fecham 100%. A Embratur leva o que sai do Sebrae: Apex e ABDI não mudam. -/
theorem divisoes_fecham :
    lei2004.soma = 100 ∧ mp907.soma = 100 ∧
    lei2004.sebrae - mp907.sebrae = mp907.embratur ∧
    lei2004.apex = mp907.apex ∧ lei2004.abdi = mp907.abdi := by native_decide

/-- Para uma folha de R$ 100 mil: adicional de R$ 600; pela MP, R$ 94,50 iriam à Embratur. -/
theorem embratur_folha_cem_mil :
    100000 * sebraeEmCada / 100 = 600 ∧ 600 * mp907.embratur / 100 = 189/2 := by native_decide

/-! ## Para onde vai o salário-educação

Lei 9.424, art. 15, § 1º: tira-se 1% (taxa do INSS, hoje da Receita); 90% do resto se divide pelo
que cada estado arrecadou (1/3 cota federal, 2/3 cota estadual e municipal); os outros 10% ficam
com o FNDE. -/

/-- De cada R$ 100 arrecadados: taxa, FNDE (cota federal mais os 10%) e estados e cidades. -/
def taxa (r : Rat) : Rat := r * (1/100)
/-- Depois da taxa (99%), o FNDE fica com os 10% mais 1/3 dos 90%: 40%. -/
def fnde (r : Rat) : Rat := r * (99/100) * (40/100)
/-- E estados e cidades com 2/3 dos 90%: 60%. -/
def estadosECidades (r : Rat) : Rat := r * (99/100) * (60/100)

theorem as_fatias : (10/100 : Rat) + 90/100 / 3 = 40/100 ∧ (90/100 : Rat) * 2 / 3 = 60/100 := by
  native_decide

theorem salario_educacao_fecha (r : Rat) : taxa r + fnde r + estadosECidades r = r := by
  unfold taxa fnde estadosECidades; grind

/-- R$ 1 de taxa, R$ 39,60 ao FNDE e R$ 59,40 a estados e cidades. -/
theorem de_cada_cem :
    taxa 100 = 1 ∧ fnde 100 = 198/5 ∧ estadosECidades 100 = 297/5 := by native_decide

/-! ### A cota dos estados: pela arrecadação ou pelos alunos

A lei manda dividir pelo que cada estado arrecadou. **O órgão diz** (STF, ADPF 188, 15/06/2022):
inconstitucional; a cota estadual e municipal deve seguir só o número de matrículas, no país
inteiro. -/

/-- Cota de um estado: pela arrecadação (lei) ou pelos alunos (STF). `parteArrec` e `parteAlunos`
são a fração do país. -/
def cotaPelaLei (total parteArrec : Rat) : Rat := total * parteArrec
def cotaPeloStf (total parteAlunos : Rat) : Rat := total * parteAlunos

/-- Um estado com 30% da arrecadação e 20% dos alunos (perto de São Paulo; números de exemplo):
de R$ 59,40 por R$ 100 que vão a estados e cidades, recebia R$ 17,82 e passa a R$ 11,88. Um com 2%
da arrecadação e 6% dos alunos passa de R$ 1,188 a R$ 3,564. -/
theorem adpf_188_exemplo :
    cotaPelaLei (297/5) (30/100) = 891/50 ∧ cotaPeloStf (297/5) (20/100) = 297/25 ∧
    cotaPelaLei (297/5) (2/100) = 297/250 ∧ cotaPeloStf (297/5) (6/100) = 891/250 := by
  native_decide

/-- Geral: o estado ganha com a decisão do STF exatamente quando tem mais parte dos alunos que da
arrecadação. -/
theorem quem_ganha (total pa pm : Rat) (ht : 0 < total) :
    cotaPelaLei total pa < cotaPeloStf total pm ↔ pa < pm := by
  unfold cotaPelaLei cotaPeloStf
  constructor
  · intro h
    apply Classical.byContradiction; intro hn
    have : total * pm ≤ total * pa :=
      Rat.mul_le_mul_of_nonneg_left (by grind) (by grind)
    grind
  · intro h
    exact Rat.mul_lt_mul_of_pos_left h ht

/-- Dentro do estado, rede estadual e redes das cidades dividem pelos alunos (Lei 9.766, art. 2º):
as partes somam a cota inteira. -/
theorem dentro_do_estado (cota ae am : Rat) (h : 0 < ae + am) :
    cota * ae / (ae + am) + cota * am / (ae + am) = cota := by
  have : ae + am ≠ 0 := by grind
  simp only [Rat.div_def]
  rw [← Rat.add_mul, ← Rat.mul_add, Rat.mul_assoc, Rat.mul_inv_cancel _ this, Rat.mul_one]

/-! ## Quanto a Receita fica por cobrar para os outros

Lei 11.457/2007, art. 3º, lido no Planalto em 16/12/2026
(https://www.planalto.gov.br/ccivil_03/_ato2007-2010/2007/lei/l11457.htm): a Receita cobra as
contribuições "devidas a terceiros" e, § 1º, a retribuição por esse serviço "será de 3,5% (três
inteiros e cinco décimos por cento) do montante arrecadado, salvo percentual diverso estabelecido em
lei específica". § 4º: esse dinheiro vai para o Fundaf (o fundo da fiscalização da Receita).
O salário-educação tem percentual próprio: 1% (Lei 9.424, art. 15, § 1º, a `taxa` acima). -/

/-- Quem recebe a contribuição. -/
inductive Entidade
  | sesi | senai | sesc | senac | sest | senat | senar | sescoop
  | sebrae | incra | salarioEducacao
  deriving DecidableEq

/-- Retribuição da Receita, em % do que ela arrecada para a entidade (Lei 11.457, art. 3º, § 1º;
salário-educação: Lei 9.424, art. 15, § 1º). -/
def retribuicao : Entidade → Rat
  | .salarioEducacao => 1
  | _ => 7/2

/-- O que chega à entidade de cada `arrecadado`, depois da retribuição da Receita. -/
def repasse (r : Entidade → Rat) (e : Entidade) (arrecadado : Rat) : Rat :=
  arrecadado - arrecadado * r e / 100

/-- De cada R$ 100 arrecadados para o Sesi, R$ 3,50 ficam com a Receita e R$ 96,50 vão ao Sesi.
Numa indústria com folha de R$ 100 mil, Sesi e Senai (2,5%) somam R$ 2.500 por mês: R$ 87,50 ficam
com a Receita. -/
theorem retribuicao_sesi :
    repasse retribuicao .sesi 100 = 193/2 ∧
    100000 * (sesi + senai) / 100 = 2500 ∧ 2500 * retribuicao .sesi / 100 = 175/2 := by
  native_decide

/-! ## PL 6.155/2026: a Receita fica com 7% do que cobra para o Sistema S

Mudança feita pelo PL 6.155/2026, art. 35, que põe o § 1º-A no art. 3º da Lei 11.457/2007. Texto
lido em 16/12/2026: o autógrafo enviado à sanção pela Câmara em 11/12/2026
(https://www.camara.leg.br/proposicoesWeb/prop_mostrarintegra?codteor=3214855). O que muda: "A
partir do exercício de 2027, a retribuição de que trata o § 1º, será de sete por cento, no caso dos
seguintes beneficiários": Sesi, Senai, Sesc, Senac, Sest, Senat, Senar e Sescoop. Sebrae, Incra e
salário-educação ficam como estavam. A contribuição que a empresa paga não muda: muda a parte que
chega às entidades. Começa em 1º/1/2027 (art. 40, IV): `Cide.inicioCapituloVPl6155`. -/

-- @dispositivos pl-6155-2026: art35
/-- As oito entidades do § 1º-A. -/
def sistemaSPl6155 : Entidade → Bool
  | .sesi | .senai | .sesc | .senac | .sest | .senat | .senar | .sescoop => true
  | _ => false

/-- Retribuição da Receita, em %, com o § 1º-A do PL 6.155/2026: 7% para as oito entidades; as
outras como em `retribuicao`. -/
def retribuicaoPl6155 (e : Entidade) : Rat :=
  if sistemaSPl6155 e then 7 else retribuicao e

/-- De cada R$ 100 arrecadados para o Sesi, a Receita passa a ficar com R$ 7 (eram R$ 3,50) e o Sesi
recebe R$ 93. Na indústria com folha de R$ 100 mil, a Receita fica com R$ 175 por mês dos R$ 2.500
de Sesi e Senai (eram R$ 87,50); a empresa continua pagando os mesmos R$ 2.500. -/
theorem pl6155_sesi :
    retribuicaoPl6155 .sesi = 2 * retribuicao .sesi ∧
    repasse retribuicaoPl6155 .sesi 100 = 93 ∧
    2500 * retribuicaoPl6155 .sesi / 100 = 175 := by native_decide

/-- Sebrae, Incra e salário-educação não mudam. -/
theorem pl6155_fora_do_sistema_s :
    retribuicaoPl6155 .sebrae = 7/2 ∧ retribuicaoPl6155 .incra = 7/2 ∧
    retribuicaoPl6155 .salarioEducacao = 1 := by native_decide
-- @fim

/-- **A retribuição da Receita no dia `d`:** a da Lei 11.457, art. 3º, § 1º (`retribuicao`), até o
início da mudança do PL 6.155/2026; dali em diante, a do § 1º-A. -/
def retribuicaoNoDia (d : Vigencia.Data) (e : Entidade) : Rat :=
  Vigencia.desde Cide.inicioCapituloVPl6155 d (retribuicaoPl6155 e) (retribuicao e)

/-- Antes do início da mudança, vale a regra anterior (3,5%). -/
theorem pl6155_retribuicao_antes (d : Vigencia.Data) (e : Entidade)
    (h : Vigencia.antesDe Cide.inicioCapituloVPl6155 d = true) :
    retribuicaoNoDia d e = retribuicao e :=
  Vigencia.desde_antesDe _ _ _ _ h

end SistemaS
