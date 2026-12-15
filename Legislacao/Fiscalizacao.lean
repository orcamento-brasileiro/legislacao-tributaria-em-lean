/-!
# Taxas de fiscalização federais

R$ 6,3 bi em 2025 (Portal da Transparência), por órgão: Fazenda R$ 2,8 bi (CVM, Susep e outras),
Minas e Energia R$ 0,9 bi (Aneel, ANP), Indústria R$ 0,6 bi (Inmetro), Justiça R$ 0,6 bi (Cade,
Polícia Federal), Saúde R$ 0,6 bi (Anvisa, ANS), Itamaraty R$ 0,5 bi (consulados). Leis lidas no
Planalto em 15/12/2026:

* CVM: Lei 7.940/1989, arts. 3º e 4º e Anexos I e IV (redação da Lei 14.317/2022).
* Aneel: Lei 9.427/1996, art. 12 (0,4% do "benefício econômico anual").
* ANS: Lei 9.961/2000, art. 20 e Anexos II e III.
* Cade: Lei 12.529/2011, art. 23 (redação da Lei 13.196/2015).
* Anatel (Fistel): Lei 5.070/1966, arts. 6º e 8º e Anexo I.

* Anvisa: Lei 9.782/1999, art. 23 e Anexo II (redação da MP 2.190-34/2001), nota 1 (descontos).
* Susep: Lei 12.249/2010, arts. 48 a 53 e Anexo I (redação da LC 213/2025 no art. 52).
* Inmetro: Lei 9.933/1999, art. 11, e tabela no Anexo II da Lei 12.249/2010.
* Polícia Federal (armas): Lei 10.826/2003, Anexo (redação da Lei 11.706/2008).

* Consulados: Lei 13.445/2017 (Lei de Migração), art. 113 e Anexo (Tabela de Taxas e Emolumentos
  Consulares), em "reais-ouro".
* Passaporte tirado no Brasil: **o órgão diz** (página da Polícia Federal) R$ 257,25, ou R$ 514,50
  em casos como perda, pela Portaria MJ 927/2015. Não lemos a portaria nem achamos a lei que fixa
  o valor.

Ficou de fora: ANP (não achamos taxa de fiscalização própria; os R$ 0,9 bi de Minas e Energia
devem ser quase todos da Aneel, mas não conferimos).
-/

namespace Fiscalizacao

/-! ## CVM: valor fixo por faixa de patrimônio (Lei 7.940, Anexo I) -/

/-- Companhias abertas (faixa 1): por ano. -/
def cvmCompanhia (pl : Rat) : Rat :=
  if pl ≤ 4000000 then 1571561/100
  else if pl ≤ 450000000 then 1928331/100
  else if pl ≤ 2000000000 then 2392748/100
  else if pl ≤ 80000000000 then 8486681/100
  else 55981488/100

/-- Fundos de investimento (faixa 5): por ano, por classe de cota. -/
def cvmFundo (pl : Rat) : Rat :=
  if pl ≤ 503148920/100 then 316229/100
  else if pl ≤ 1006297840/100 then 474342/100
  else if pl ≤ 2012595680/100 then 711515/100
  else if pl ≤ 4025191360/100 then 948688/100
  else if pl ≤ 8050382720/100 then 1264914/100
  else if pl ≤ 16100765440/100 then 2023866/100
  else if pl ≤ 32201530880/100 then 3035796/100
  else if pl ≤ 64403061760/100 then 4047729/100
  else if pl ≤ 128806121520/100 then 5059662/100
  else 5692121/100

/-- **Degrau:** uma companhia com patrimônio de R$ 80 bilhões paga R$ 84.866,81; com R$ 0,01 a
mais, R$ 559.814,88, 6,6 vezes mais. -/
theorem degrau_oitenta_bilhoes :
    cvmCompanhia 80000000000 = 8486681/100 ∧
    cvmCompanhia (80000000000 + 1/100) = 55981488/100 := by native_decide

/-- **A taxa pesa mais no fundo pequeno.** Um fundo de R$ 5 milhões paga R$ 3.162,29 (0,063% do
patrimônio); um de R$ 10 bilhões paga R$ 56.921,21 (0,00057%): 111 vezes menos, por real. -/
theorem fundo_pequeno_paga_mais_por_real :
    cvmFundo 5000000 / 5000000 = 316229/500000000 ∧
    cvmFundo 10000000000 / 10000000000 = 5692121/1000000000000 ∧
    cvmFundo 5000000 / 5000000 > 111 * (cvmFundo 10000000000 / 10000000000) := by
  native_decide

/-- Oferta pública (Anexo IV): 0,03% do valor, no mínimo R$ 809,16. -/
def cvmOferta (v : Rat) : Rat := max (v * (3/10000)) (80916/100)

theorem oferta_exemplos :
    cvmOferta 1000000000 = 300000 ∧ cvmOferta 1000000 = 80916/100 := by native_decide

/-! ## Aneel: 0,4% do benefício econômico (Lei 9.427, art. 12)

A lei chama de "benefício econômico anual" o que a empresa ganha com a concessão e manda calcular
por fórmulas (potência × valor unitário, na geração e na transmissão). -/

def tfsee (beneficio : Rat) : Rat := beneficio * (4/1000)

theorem aneel_um_bilhao : tfsee 1000000000 = 4000000 := by native_decide

/-! ## ANS: R$ 2 por usuário do plano, por ano (Lei 9.961, art. 20)

§ 1º: maiores de 60 anos não contam. Descontos (Anexo II): pela área do plano (nacional 5% até
municipal 25%) e pela cobertura (ambulatorial 20%, só odontológico 32%...). O inciso I fala em
"percentual total de descontos"; lemos que os dois se somam. -/

inductive Area where
  | nacional | grupoEstados | estadual | grupoMunicipios | municipal

def descontoArea : Area → Rat
  | .nacional => 5 | .grupoEstados => 10 | .estadual => 15 | .grupoMunicipios => 20
  | .municipal => 25

inductive Cobertura where
  | ambulatorial | ambHospitalar | ambHospOdonto | ambHospObstetricia | completa
  | ambOdonto | hospitalar | hospOdonto | hospObstetricia | hospObstOdonto | odonto

def descontoCobertura : Cobertura → Rat
  | .ambulatorial => 20 | .ambHospitalar => 6 | .ambHospOdonto => 4 | .ambHospObstetricia => 4
  | .completa => 2 | .ambOdonto => 14 | .hospitalar => 16 | .hospOdonto => 14
  | .hospObstetricia => 14 | .hospObstOdonto => 12 | .odonto => 32

def taxaAns (ate60 : Nat) (a : Area) (c : Cobertura) : Rat :=
  2 * ate60 * (1 - (descontoArea a + descontoCobertura c) / 100)

/-- Um plano nacional completo com 100 mil usuários até 60 anos paga R$ 186 mil por ano, R$ 1,86
por pessoa; um plano odontológico de uma cidade só, R$ 0,86 por pessoa. Os idosos do plano não
entram na conta. -/
theorem ans_exemplos :
    taxaAns 100000 .nacional .completa = 186000 ∧
    taxaAns 100000 .municipal .odonto = 86000 := by native_decide

/-! ## Cade: taxa por processo (Lei 12.529, art. 23)

R$ 85.000 para notificar uma fusão ou compra (art. 88) e R$ 15.000 por consulta. Valor fixo:
uma compra de R$ 100 milhões e outra de R$ 100 bilhões pagam o mesmo. -/

def taxaCade (fusao : Bool) : Rat := if fusao then 85000 else 15000

theorem cade_valor_fixo :
    taxaCade true / 100000000 = 17/20000 ∧ taxaCade true / 100000000000 = 17/20000000 := by
  native_decide

/-! ## Anatel: o celular (Lei 5.070, arts. 6º e 8º e Anexo I)

Taxa de Fiscalização de Instalação: R$ 26,83 por celular ("estação móvel") quando é habilitado.
Taxa de Fiscalização de Funcionamento: 33% disso, todo ano. -/

def tfiCelular : Rat := 2683/100
def tffCelular : Rat := tfiCelular * (33/100)

/-- R$ 8,85 por celular por ano (R$ 8,8539). Em 2025 o Portal registra só R$ 0,1 bi dessas taxas;
não investigamos onde está o resto. -/
theorem celular_por_ano : tffCelular = 88539/10000 := by native_decide

/-! ## Anvisa (Lei 9.782, Anexo II)

Valores fixos por ato. Registro de medicamento por cinco anos: novo R$ 80.000, similar R$ 21.000,
genérico R$ 6.000. Nota 1: desconto pelo faturamento anual da empresa: 15% (de R$ 20 a 50 mi),
30% (de R$ 6 a 20 mi), 60% (até R$ 6 mi), 90% (pequena empresa), 95% (microempresa; 90% nos itens
3.1). As faixas de pequena e micro seguem a Lei 9.841 (até R$ 1,2 milhão e R$ 244 mil). Não
conferimos se os valores foram atualizados por ato do Executivo. -/

def descontoAnvisa (faturamento : Rat) : Rat :=
  if faturamento ≤ 244000 then 95
  else if faturamento ≤ 1200000 then 90
  else if faturamento ≤ 6000000 then 60
  else if faturamento ≤ 20000000 then 30
  else if faturamento ≤ 50000000 then 15
  else 0

def taxaAnvisa (valor faturamento : Rat) : Rat := valor * (1 - descontoAnvisa faturamento / 100)

/-- **Degrau:** registrar um remédio novo custa R$ 32.000 a quem fatura R$ 6 milhões e R$ 56.000
a quem fatura R$ 0,01 a mais. Um centavo de faturamento custa R$ 24.000. -/
theorem anvisa_degrau_seis_milhoes :
    taxaAnvisa 80000 6000000 = 32000 ∧ taxaAnvisa 80000 (6000000 + 1/100) = 56000 := by
  native_decide

/-- O remédio novo paga 13 vezes o genérico. -/
theorem novo_e_generico : (80000 : Rat) / 6000 = 40/3 := by native_decide

/-! ## Susep: seguradoras (Lei 12.249, arts. 48 a 53 e Anexo I)

Valor fixo por trimestre, pela faixa da margem de solvência (a "base de cálculo" do art. 52: em
geral, o maior entre 20% dos prêmios retidos e 33% da média dos sinistros). -/

def susepDanos (margem : Rat) : Rat :=
  if margem < 4143500 then 1624252/100
  else if margem ≤ 16574000 then 3248504/100
  else if margem ≤ 82700000 then 6497008/100
  else if margem ≤ 248610000 then 12994016/100
  else if margem ≤ 745830000 then 15314376/100
  else 17634736/100

def susepPessoas (margem : Rat) : Rat :=
  if margem < 4143500 then 1055764/100
  else if margem ≤ 16574000 then 2273953/100
  else if margem ≤ 82700000 then 4872756/100
  else if margem ≤ 248610000 then 10395213/100
  else if margem ≤ 745830000 then 15314376/100
  else 17634736/100

def susepTodos (margem : Rat) : Rat :=
  if margem < 4143500 then 3248504/100
  else if margem ≤ 16574000 then 6497008/100
  else if margem ≤ 82700000 then 12994016/100
  else if margem ≤ 248610000 then 25888032/100
  else if margem ≤ 745830000 then 30628752/100
  else 35269472/100

/-- **Degrau:** uma seguradora de danos com margem de R$ 82,7 milhões paga R$ 64.970,08 por
trimestre; com R$ 0,01 a mais, o dobro. Por ano, R$ 259.880,32 a mais. -/
theorem susep_degrau :
    susepDanos 82700000 = 6497008/100 ∧ susepDanos (82700000 + 1/100) = 12994016/100 ∧
    4 * (susepDanos (82700000 + 1/100) - susepDanos 82700000) = 25988032/100 := by native_decide

/-- Na mesma faixa, a seguradora "de todos os ramos" paga mais do que uma de pessoas e outra de
danos somadas: R$ 258.880,32 contra R$ 233.892,29 na faixa de R$ 82,7 a 248,6 milhões. -/
theorem todos_os_ramos_paga_mais :
    susepTodos 100000000 = 25888032/100 ∧
    susepPessoas 100000000 + susepDanos 100000000 = 23389229/100 := by native_decide

/-! ## Inmetro: a bomba do posto (Lei 9.933, art. 11; tabela da Lei 12.249, Anexo II)

Verificação de bomba de combustível de 20 a 100 litros por minuto: R$ 132,50 na verificação
periódica (subsequente) e R$ 42,50 na inicial. Taxímetro: R$ 37,50. -/

def bombaPeriodica : Rat := 13250/100

/-- Um posto com 8 bombas paga R$ 1.060 a cada verificação. -/
theorem posto_oito_bombas : 8 * bombaPeriodica = 1060 := by native_decide

/-! ## Polícia Federal: armas (Lei 10.826, Anexo)

Registro de arma R$ 60 (e R$ 60 a cada renovação); porte R$ 1.000 (e R$ 1.000 a cada renovação).
O porte custa quase 17 vezes o registro. -/

def registroArma : Rat := 60
def porteArma : Rat := 1000

theorem porte_e_registro : porteArma / registroArma = 50/3 := by native_decide

/-! ## Passaporte e consulados

**A lei diz** (Lei 13.445, art. 113 e Anexo): no consulado, o passaporte comum custa 80 reais-ouro,
e 160 sem apresentar o anterior; diplomático, oficial e de emergência são gratuitos; registro de
nascimento e de óbito, gratuitos; certidão adicional, 5; reconhecimento de assinatura, 20; visto
de visita, 80 (160 para americanos, por reciprocidade). § 1º: o Executivo pode ajustar os valores
"para preservar o interesse nacional ou assegurar a reciprocidade"; § 3º: grupos vulneráveis e
pobres não pagam por vistos e documentos de regularização. O valor do real-ouro em cada moeda é
fixado pelo Itamaraty; não lemos o ato.

**O órgão diz** (Polícia Federal): no Brasil, R$ 257,25; R$ 514,50 em casos como perda. -/

/-- Tabela consular, em reais-ouro. -/
def consulado (ato : String) : Rat :=
  match ato with
  | "passaporte" => 80
  | "passaporte sem o anterior" => 160
  | "visto de visita" => 80
  | "visto de visita (Estados Unidos)" => 160
  | "visto temporario" => 100
  | "reconhecimento de assinatura" => 20
  | "certidao adicional" => 5
  | "certificado de vida" => 5
  | _ => 0

def passaporteBrasil (semAnterior : Bool) : Rat := if semAnterior then 51450/100 else 25725/100

/-- Nas duas pontas a regra é a mesma: sem o passaporte anterior (perda, roubo), paga o dobro. -/
theorem perder_custa_o_dobro :
    consulado "passaporte sem o anterior" = 2 * consulado "passaporte" ∧
    passaporteBrasil true = 2 * passaporteBrasil false := by native_decide

/-- O americano paga o dobro do visto de visita, por reciprocidade; nascimento e óbito no
consulado não custam nada. -/
theorem reciprocidade_e_gratuidade :
    consulado "visto de visita (Estados Unidos)" = 2 * consulado "visto de visita" ∧
    consulado "registro de nascimento" = 0 := by native_decide

end Fiscalizacao
