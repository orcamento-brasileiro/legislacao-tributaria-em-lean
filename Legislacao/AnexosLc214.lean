import Legislacao.Reforma
import Legislacao.Vigencia

/-!
# Os anexos da LC 214/2025: o que paga menos IBS e CBS

Texto lido no Planalto em 15/12/2026 (texto compilado, já com a LC 227/2026): arts. 125 a 149
(regimes com redução), 371 (piso do IBS dos entes) e Anexos I a XVII.

**A lei diz** (o que cada anexo faz):

* Redução a **zero**: Anexo I (cesta básica nacional, art. 125), Anexo XV (hortícolas, frutas e
  ovos, art. 148), Anexos XII e XIII (dispositivos médicos e de acessibilidade, arts. 144 e 145),
  produtos menstruais (art. 147), automóvel de taxista e de pessoa com deficiência (art. 149).
* Redução de **60%**: Anexos II (educação), III (saúde), IV e V (dispositivos), VI (nutrição
  especial), VII (alimentos), VIII (higiene e limpeza), IX (insumos agro), X (cultura), XI
  (soberania e segurança), além dos produtos agro *in natura* (art. 137) e dos medicamentos em
  geral (art. 128, V).
* Redução de **30%**: 18 profissões regulamentadas (art. 127), sem anexo.
* **Medicamentos:** o Anexo XIV (a lista de remédios com alíquota zero) foi **revogado pela LC
  227/2026**. O novo art. 146 dá zero aos remédios para doenças raras, negligenciadas, câncer,
  diabetes, HIV/IST, doenças do coração e Farmácia Popular; a lista sai por ato conjunto da Fazenda
  e do Comitê Gestor "a cada 120 dias" (§ 3º). Os demais remédios ficam com 60%.
* Anexo XVI: o piso das alíquotas do IBS que estados e cidades podem fixar, de 2029 a 2077.
* Anexo XVII: o que paga o Imposto Seletivo (o módulo `Seletivo` trata das alíquotas).

A alíquota de referência de 2033 ainda não existe. Os exemplos usam 28%, o mesmo número
ilustrativo do módulo `Reforma`; os teoremas gerais valem para qualquer alíquota.
-/

namespace AnexosLc214

/-! ## Os regimes -/

inductive Regime where
  | zero
  | reducao60
  | reducao30
  | cheio
  deriving DecidableEq, Repr

/-- Quanto da alíquota padrão sobra em cada regime (art. 126, § 4º: a redução é sobre a
alíquota-padrão de cada ente). -/
def fator : Regime → Rat
  | .zero => 0
  | .reducao60 => 4/10
  | .reducao30 => 7/10
  | .cheio => 1

def aliquota (t : Rat) (r : Regime) : Rat := t * fator r

/-- Imposto "por fora" sobre um preço antes do imposto. -/
def imposto (t : Rat) (r : Regime) (preco : Rat) : Rat := preco * aliquota t r

/-- Com 28%: 0, 11,2%, 19,6% e 28%. -/
theorem quatro_aliquotas :
    aliquota (28/100) .zero = 0 ∧ aliquota (28/100) .reducao60 = 112/1000 ∧
    aliquota (28/100) .reducao30 = 196/1000 ∧ aliquota (28/100) .cheio = 28/100 := by
  native_decide

/-- Geral: para qualquer alíquota padrão não negativa, a ordem dos regimes nunca se inverte. -/
theorem ordem_dos_regimes (t : Rat) (h : 0 ≤ t) :
    aliquota t .zero ≤ aliquota t .reducao60 ∧
    aliquota t .reducao60 ≤ aliquota t .reducao30 ∧
    aliquota t .reducao30 ≤ aliquota t .cheio := by
  simp only [aliquota, fator]
  refine ⟨?_, ?_, ?_⟩ <;> grind

/-! ## Uma amostra dos anexos

Cada item com a classificação que a lei cita (NCM para mercadorias, NBS para serviços) e de onde
vem o regime. `seletivo` marca o que também paga Imposto Seletivo (Anexo XVII). -/

structure Item where
  nome : String
  codigo : String
  origem : String
  regime : Regime
  seletivo : Bool := false

def itens : List Item := [
  -- Anexo I: cesta básica, zero
  ⟨"arroz", "1006.30", "Anexo I, 1", .zero, false⟩,
  ⟨"feijão", "0713.33.19", "Anexo I, 7", .zero, false⟩,
  ⟨"café", "09.01", "Anexo I, 8", .zero, false⟩,
  ⟨"leite", "0401.10.10", "Anexo I, 2", .zero, false⟩,
  ⟨"pão francês", "1905.90.90", "Anexo I, 16", .zero, false⟩,
  ⟨"macarrão seco", "1902.1", "Anexo I, 15", .zero, false⟩,
  ⟨"açúcar", "1701.99.00", "Anexo I, 14", .zero, false⟩,
  ⟨"carne bovina", "02.01", "Anexo I, 19", .zero, false⟩,
  ⟨"frango", "02.07", "Anexo I, 19", .zero, false⟩,
  ⟨"tilápia fresca", "03.02", "Anexo I, 20", .zero, false⟩,
  ⟨"queijo mozarela", "0406.10.10", "Anexo I, 21", .zero, false⟩,
  ⟨"óleo de babaçu", "1513.21.20", "Anexo I, 9", .zero, false⟩,
  ⟨"manteiga", "0405.10.00", "Anexo I, 5", .zero, false⟩,
  -- Anexo XV: hortícolas, frutas e ovos, zero
  ⟨"tomate", "07.02", "Anexo XV, 2", .zero, false⟩,
  ⟨"banana", "08.03", "Anexo XV, 3", .zero, false⟩,
  ⟨"ovos", "0407.2", "Anexo XV, 1", .zero, false⟩,
  ⟨"mandioca", "07.14", "Anexo XV, 5", .zero, false⟩,
  -- produtos menstruais, zero (art. 147)
  ⟨"absorvente", "9619.00.00", "art. 147, II", .zero, false⟩,
  -- Anexo VII: alimentos, 60%
  ⟨"pão de forma", "1905.90.10", "Anexo VII, 12", .reducao60, false⟩,
  ⟨"macarrão recheado", "1902.20.00", "Anexo VII, 9", .reducao60, false⟩,
  ⟨"iogurte", "0403.20.00", "Anexo VII, 2", .reducao60, false⟩,
  ⟨"bebida láctea", "2202.99.00", "Anexo VII, 2", .reducao60, false⟩,
  ⟨"óleo de soja", "1507.90", "Anexo VII, 8", .reducao60, false⟩,
  ⟨"camarão", "0306.17", "Anexo VII, 1", .reducao60, false⟩,
  ⟨"mel", "0409.00.00", "Anexo VII, 3", .reducao60, false⟩,
  ⟨"cogumelo", "0709.5", "Anexo VII, 14 (fora do XV)", .reducao60, false⟩,
  ⟨"castanha-do-pará", "0801.2", "Anexo VII, 14 (casca rija regional)", .reducao60, false⟩,
  -- Anexo VIII: higiene e limpeza, 60%
  ⟨"papel higiênico", "4818.10.00", "Anexo VIII, 4", .reducao60, false⟩,
  ⟨"pasta de dente", "3306.10.00", "Anexo VIII, 2", .reducao60, false⟩,
  ⟨"fralda", "9619.00.00", "Anexo VIII, 7", .reducao60, false⟩,
  -- serviços, 60% (Anexos II e III)
  ⟨"escola", "1.2201.20.00", "Anexo II, 2", .reducao60, false⟩,
  ⟨"faculdade", "1.2204", "Anexo II, 6", .reducao60, false⟩,
  ⟨"consulta médica", "1.2301.21.00", "Anexo III, 7", .reducao60, false⟩,
  ⟨"dentista", "1.2301.23.00", "Anexo III, 9", .reducao60, false⟩,
  ⟨"funeral", "1.2603.00.00", "Anexo III, 30", .reducao60, false⟩,
  -- remédio comum, 60% (art. 128, V); insulina, zero (art. 146, IV)
  ⟨"dipirona", "3004.90", "art. 128, V", .reducao60, false⟩,
  ⟨"insulina", "3004.31", "art. 146, IV (diabetes)", .zero, false⟩,
  -- profissões, 30% (art. 127)
  ⟨"advogado", "-", "art. 127, II", .reducao30, false⟩,
  ⟨"contador", "-", "art. 127, VII", .reducao30, false⟩,
  ⟨"engenheiro", "-", "art. 127, XI", .reducao30, false⟩,
  -- excluídos dos anexos, mas in natura: 60% pelo art. 137 (nossa leitura)
  ⟨"salmão inteiro fresco", "0302.1", "art. 137 (in natura; excluído do Anexo I)", .reducao60, false⟩,
  ⟨"lagosta congelada", "0306.11", "art. 137 (in natura; excluída do Anexo VII)", .reducao60, false⟩,
  ⟨"amêndoa crua", "0802.1", "art. 137 (in natura; excluída do Anexo VII, 14)", .reducao60, false⟩,
  -- fora de todos os anexos e já processados: cheio
  ⟨"filé de salmão", "0304.41", "fora (filetar não está no art. 137, § 1º)", .cheio, false⟩,
  ⟨"bacalhau salgado seco", "0305.62", "fora (salgar não está no art. 137, § 1º)", .cheio, false⟩,
  ⟨"queijo gorgonzola", "0406.40", "fora (não está na lista do Anexo I, 21)", .cheio, false⟩,
  ⟨"azeite", "15.09", "fora (o Anexo VII, 8 não cita a posição 15.09)", .cheio, false⟩,
  ⟨"amêndoa torrada", "2008.19", "fora (o Anexo VII, 17 só pega a casca rija regional)", .cheio, false⟩,
  ⟨"chocolate", "18.06", "fora", .cheio, false⟩,
  ⟨"cabeleireiro", "-", "fora", .cheio, false⟩,
  -- Anexo XVII: também pagam Seletivo
  ⟨"refrigerante", "2202.10.00", "Anexo XVII", .cheio, true⟩,
  ⟨"cerveja", "2203", "Anexo XVII", .cheio, true⟩,
  ⟨"cigarro", "2402", "Anexo XVII", .cheio, true⟩,
  ⟨"carro", "87.03", "Anexo XVII", .cheio, true⟩,
  ⟨"carro de taxista", "87.03", "art. 149, I", .zero, false⟩
]

def regimeDe (nome : String) : Regime :=
  match itens.find? (·.nome == nome) with
  | some i => i.regime
  | none => .cheio

def seletivoDe (nome : String) : Bool :=
  match itens.find? (·.nome == nome) with
  | some i => i.seletivo
  | none => false

def codigoDe (nome : String) : String :=
  match itens.find? (·.nome == nome) with
  | some i => i.codigo
  | none => ""

/-! ## Fronteiras: produtos quase iguais em regimes diferentes -/

/-- **Pão:** o francês (1905.90.90) é zero; o de forma (1905.90.10) paga 60% da alíquota. A
diferença está no oitavo dígito da NCM e na descrição de quatro linhas do Anexo I, item 16
("formato cilíndrico e alongado, com miolo branco creme e macio, e casca dourada e crocante"). Em
R$ 10 de pão, com 28%: R$ 0 contra R$ 1,12. -/
theorem pao_frances_e_de_forma :
    regimeDe "pão francês" = .zero ∧ regimeDe "pão de forma" = .reducao60 ∧
    imposto (28/100) (regimeDe "pão francês") 10 = 0 ∧
    imposto (28/100) (regimeDe "pão de forma") 10 = 112/100 := by native_decide

/-- **Mesmo código, regimes diferentes:** absorvente e fralda são os dois 9619.00.00; o absorvente
é zero (art. 147) e a fralda paga 60% (Anexo VIII). Quem decide é a descrição, não o código. -/
theorem absorvente_e_fralda :
    codigoDe "absorvente" = codigoDe "fralda" ∧
    regimeDe "absorvente" = .zero ∧ regimeDe "fralda" = .reducao60 := by native_decide

/-- **Mesma posição 22.02:** o refrigerante (2202.10.00) paga tudo e ainda o Seletivo; a bebida
láctea (2202.99.00) paga 60% e não tem Seletivo. -/
theorem refrigerante_e_bebida_lactea :
    regimeDe "refrigerante" = .cheio ∧ seletivoDe "refrigerante" = true ∧
    regimeDe "bebida láctea" = .reducao60 ∧ seletivoDe "bebida láctea" = false := by
  native_decide

/-- **Peixe:** R$ 50 de tilápia pagam R$ 0; de camarão, R$ 5,60. Salmão, atum, bacalhau e lagosta
estão fora dos Anexos I e VII, mas **sair do anexo não é pagar tudo**: o peixe inteiro, fresco ou
congelado, é produto pesqueiro *in natura* e cai nos 60% do art. 137 (R$ 5,60). Só o que foi
filetado ou salgado sai do *in natura* e paga tudo (R$ 14). Nossa leitura do art. 137, § 1º; o
regulamento pode dizer outra coisa. -/
theorem peixes :
    imposto (28/100) (regimeDe "tilápia fresca") 50 = 0 ∧
    imposto (28/100) (regimeDe "camarão") 50 = 28/5 ∧
    imposto (28/100) (regimeDe "salmão inteiro fresco") 50 = 28/5 ∧
    imposto (28/100) (regimeDe "filé de salmão") 50 = 14 ∧
    imposto (28/100) (regimeDe "bacalhau salgado seco") 50 = 14 ∧
    regimeDe "lagosta congelada" = .reducao60 := by native_decide

/-- **Óleo:** o de babaçu é zero (cesta básica), o de soja paga 60%, e o azeite de oliva paga
tudo: o Anexo VII lista as posições 1507.90, 15.08 e 15.11 a 15.15 e pula a 15.09. -/
theorem tres_oleos :
    regimeDe "óleo de babaçu" = .zero ∧ regimeDe "óleo de soja" = .reducao60 ∧
    regimeDe "azeite" = .cheio := by native_decide

/-- **Na feira:** tomate e banana zero; cogumelo 60% (excluído do Anexo XV); castanha-do-pará 60%.
A amêndoa ("casca rija não regional") sai do Anexo VII, mas a crua volta aos 60% pelo art. 137
(*in natura*); a torrada paga tudo, porque o Anexo VII, item 17, só dá 60% à torrada regional. -/
theorem feira :
    regimeDe "tomate" = .zero ∧ regimeDe "banana" = .zero ∧ regimeDe "cogumelo" = .reducao60 ∧
    regimeDe "castanha-do-pará" = .reducao60 ∧ regimeDe "amêndoa crua" = .reducao60 ∧
    regimeDe "amêndoa torrada" = .cheio := by native_decide

/-- **Queijo:** mozarela, minas, prato, coalho, ricota, requeijão, provolone, parmesão e do reino
estão na cesta; gorgonzola e brie, não. -/
theorem queijos :
    regimeDe "queijo mozarela" = .zero ∧ regimeDe "queijo gorgonzola" = .cheio := by
  native_decide

/-- **Remédio:** depois da LC 227, a insulina (diabetes) é zero e a dipirona paga 60%. -/
theorem remedios :
    regimeDe "insulina" = .zero ∧ regimeDe "dipirona" = .reducao60 ∧
    imposto (28/100) (regimeDe "dipirona") 20 = 224/100 := by native_decide

/-- **Carro:** o mesmo carro é zero para o taxista (art. 149) e paga tudo e o Seletivo para os
demais. -/
theorem carro :
    regimeDe "carro de taxista" = .zero ∧ seletivoDe "carro de taxista" = false ∧
    regimeDe "carro" = .cheio ∧ seletivoDe "carro" = true := by native_decide

/-- **Serviços:** R$ 1.000 de advogado pagam R$ 196; de consulta médica ou dentista, R$ 112; de
cabeleireiro, R$ 280 (com 28%). -/
theorem servicos :
    imposto (28/100) (regimeDe "advogado") 1000 = 196 ∧
    imposto (28/100) (regimeDe "consulta médica") 1000 = 112 ∧
    imposto (28/100) (regimeDe "dentista") 1000 = 112 ∧
    imposto (28/100) (regimeDe "cabeleireiro") 1000 = 280 := by native_decide

/-- Na amostra, nada que paga Seletivo tem redução: o Anexo XVII e as listas de redução não se
cruzam. -/
theorem seletivo_sem_reducao :
    itens.all (fun i => !i.seletivo || i.regime == .cheio) = true := by native_decide

/-! ## Um carrinho de supermercado -/

/-- Preços antes do imposto (exemplo nosso). -/
def carrinho : List (String × Rat) :=
  [("arroz", 25), ("feijão", 10), ("café", 20), ("carne bovina", 60), ("tomate", 8),
   ("pão de forma", 10), ("iogurte", 8), ("papel higiênico", 15), ("azeite", 40),
   ("refrigerante", 10), ("chocolate", 14)]

def total (c : List (String × Rat)) : Rat := (c.map Prod.snd).foldl (· + ·) 0
def impostoCarrinho (t : Rat) (c : List (String × Rat)) : Rat :=
  (c.map fun (n, p) => imposto t (regimeDe n) p).foldl (· + ·) 0

/-- R$ 220 de compras pagam R$ 21,62 de IBS e CBS com 28% (sem o Seletivo do refrigerante): uma
carga de 9,8%, um terço da alíquota cheia. Só o azeite responde por R$ 11,20, mais da metade. -/
theorem carrinho_vinte_e_oito :
    total carrinho = 220 ∧
    impostoCarrinho (28/100) carrinho = 2702/125 ∧
    impostoCarrinho (28/100) carrinho / total carrinho = 1351/13750 ∧
    imposto (28/100) (regimeDe "azeite") 40 = 56/5 := by native_decide

/-- O que a cesta (Anexo I) e o Anexo XV deixam de cobrar no carrinho: arroz, feijão, café, carne
e tomate somam R$ 123, que com 28% pagariam R$ 34,44. -/
theorem o_que_a_cesta_deixa_de_cobrar :
    imposto (28/100) .cheio (25 + 10 + 20 + 60 + 8) = 3444/100 := by native_decide

/-! ## Anexo XVI: o piso do IBS de estados e cidades (art. 371)

De 2029 a 2077 estados e cidades não podem fixar o IBS abaixo de um percentual da alíquota de
referência, para garantir a parte retida para a divisão pela receita antiga (ADCT arts. 131 e
132). Se fixarem abaixo, vale o piso (§ 2º). -/

def piso (ano : Nat) : Rat :=
  if ano < 2029 then 0
  else if ano ≤ 2032 then 81/100
  else if ano ≤ 2077 then (905 - 19 * ((ano - 2033 : Nat) : Rat)) / 1000
  else 0

/-- Os valores do anexo: 81% até 2032, 90,5% em 2033, e daí cai 1,9 ponto por ano até 6,9% em
2077 (conferido contra a tabela em todos os anos, pela fórmula). -/
theorem piso_tabela :
    piso 2029 = 81/100 ∧ piso 2032 = 81/100 ∧ piso 2033 = 905/1000 ∧ piso 2034 = 886/1000 ∧
    piso 2038 = 81/100 ∧ piso 2050 = 582/1000 ∧ piso 2077 = 69/1000 := by native_decide

/-- **Degrau:** em 2033 o piso sobe 9,5 pontos de uma vez, como a parte retida no ADCT (de 80% para
90%). -/
theorem piso_sobe_em_2033 : piso 2033 - piso 2032 = 95/1000 := by native_decide

/-- **Nossa leitura:** o piso cobre sempre a parte retida do módulo `Reforma` (ADCT, art. 131),
com uma folga que cresce de 1 ponto em 2029 para 4,9 pontos em 2077. -/
theorem piso_cobre_o_retido :
    (List.range 49).all (fun k => Reforma.retido (2029 + k) ≤ piso (2029 + k)) = true ∧
    piso 2029 - Reforma.retido 2029 = 1/100 ∧
    piso 2077 - Reforma.retido 2077 = 49/1000 := by native_decide

/-! ## Os anexos lidos inteiros

Quantos itens cada anexo tem (contados no texto compilado do Planalto, 15/12/2026):

| Anexo | O quê | Itens | Regime |
|---|---|---|---|
| I | cesta básica | 26 | zero |
| II | educação | 9 | 60% |
| III | saúde | 30 | 60% |
| IV | dispositivos médicos | 105 | 60%; zero se o comprador é público ou Cebas (art. 144, II) |
| V | acessibilidade | 26 (em 3 grupos) | 60%; zero se o comprador é público ou Cebas (art. 145, II) |
| VI | nutrição enteral, parenteral e erros inatos | 81 | 60%; zero se o comprador é público ou Cebas (art. 146, § 2º) |
| VII | alimentos | 17 | 60% |
| VIII | higiene e limpeza | 7 | 60% |
| IX | insumos agropecuários | 35 | 60%, com imposto adiado na cadeia (art. 138, § 2º) |
| X | cultura, eventos, jornalismo | 57 | 60%, só produção nacional (art. 139) |
| XI | soberania e segurança | 10 serviços (4 vetados) e 30 bens | 60%, só para o governo ou segurança cibernética de empresa com sócio brasileiro de 20% (art. 142) |
| XII | dispositivos médicos | 17 | zero |
| XIII | acessibilidade | 6 | zero |
| XIV | remédios | revogado pela LC 227 | — |
| XV | hortícolas, frutas, ovos | 6 | zero |
-/

/-! ### Dispositivos médicos e de acessibilidade (Anexos IV, V, XII, XIII)

Os dos Anexos XII e XIII têm zero para qualquer comprador. Os dos Anexos IV e V têm 60% de
redução e zero quando quem compra é o governo ou um hospital filantrópico com Cebas que atende o
SUS. -/

inductive Comprador where
  | publicoOuCebas
  | outro
  deriving DecidableEq

structure Dispositivo where
  nome : String
  ncm : String
  anexo : String
  /-- Está nos anexos de zero (XII ou XIII)? -/
  anexoZero : Bool

def regimeDispositivo (d : Dispositivo) (c : Comprador) : Regime :=
  if d.anexoZero then .zero
  else if c = .publicoOuCebas then .zero
  else .reducao60

def dispositivos : List Dispositivo := [
  ⟨"marcapasso", "9021.50.00", "IV, 26", false⟩,
  ⟨"stent", "9021.90.12", "IV, 40", false⟩,
  ⟨"seringa", "9018.31", "IV, 59", false⟩,
  ⟨"luva cirúrgica", "4015.1", "IV, 58", false⟩,
  ⟨"preservativo", "4014.10.00", "IV, 91", false⟩,
  ⟨"DIU", "9018.90.99", "IV, 92", false⟩,
  ⟨"implante dentário", "9021.29.00", "IV, 42", false⟩,
  ⟨"válvula para hidrocefalia", "9021.90.19", "IV, 37", false⟩,
  ⟨"aparelho de anestesia com monitor", "9018.90.99", "IV, 72", false⟩,
  ⟨"cama hospitalar", "9402.90", "IV, 69", false⟩,
  ⟨"monitor multiparâmetros", "9018.19.80", "XII, 14", true⟩,
  ⟨"ressonância magnética", "9018.13.00", "XII, 16", true⟩,
  ⟨"ultrassom", "9018.12", "XII, 17", true⟩,
  ⟨"tomógrafo", "9022.12.00", "XII, 6", true⟩,
  ⟨"respirador", "9019.20.40", "XII, 13", true⟩,
  ⟨"prótese de quadril", "9021.31", "XII, 5", true⟩,
  ⟨"termômetro", "90.25", "XII, 12", true⟩,
  ⟨"termômetro falante (para cego)", "9025.19.90", "V, 2.3", false⟩,
  ⟨"bengala", "6602.00.00", "V, 2.1", false⟩,
  ⟨"relógio em braille", "9102.11.10", "V, 2.2", false⟩,
  ⟨"freio manual para carro", "8708.99.10", "V, 1.2", false⟩,
  ⟨"impressora braille", "8443.32.22", "V, 2.9", false⟩,
  ⟨"cadeira de rodas", "8713.10.00", "XIII, 2.1", true⟩,
  ⟨"aparelho auditivo", "9021.40.00", "XIII, 4", true⟩,
  ⟨"implante coclear", "9021.90.19", "XIII, 6", true⟩,
  ⟨"barra de apoio", "8302.41.00", "XIII, 1", true⟩
]

def dispositivo (nome : String) : Dispositivo :=
  (dispositivos.find? (·.nome == nome)).getD ⟨nome, "", "", false⟩

/-- **Mesmo código 9021.90.19:** a válvula para hidrocefalia paga 60% da alíquota e o implante
coclear é zero, para o mesmo hospital particular. -/
theorem hidrocefalia_e_coclear :
    (dispositivo "válvula para hidrocefalia").ncm = (dispositivo "implante coclear").ncm ∧
    regimeDispositivo (dispositivo "válvula para hidrocefalia") .outro = .reducao60 ∧
    regimeDispositivo (dispositivo "implante coclear") .outro = .zero := by native_decide

/-- **O monitor sozinho é zero; dentro do aparelho de anestesia, 60%.** Uma prótese de quadril é
zero; um implante dentário, 60% (o Anexo XII exclui as próteses dentárias). -/
theorem monitor_e_protese :
    regimeDispositivo (dispositivo "monitor multiparâmetros") .outro = .zero ∧
    regimeDispositivo (dispositivo "aparelho de anestesia com monitor") .outro = .reducao60 ∧
    regimeDispositivo (dispositivo "prótese de quadril") .outro = .zero ∧
    regimeDispositivo (dispositivo "implante dentário") .outro = .reducao60 := by native_decide

/-- **Quem compra decide.** Um marcapasso de R$ 20 mil paga R$ 2.240 (com 28%) quando o hospital é
particular e R$ 0 quando é público ou filantrópico do SUS. O tomógrafo é zero para os dois. -/
theorem marcapasso_quem_compra :
    imposto (28/100) (regimeDispositivo (dispositivo "marcapasso") .outro) 20000 = 2240 ∧
    imposto (28/100) (regimeDispositivo (dispositivo "marcapasso") .publicoOuCebas) 20000 = 0 ∧
    regimeDispositivo (dispositivo "tomógrafo") .outro = .zero := by native_decide

/-- **Bengala e cadeira de rodas:** quem compra a bengala numa loja paga 60% da alíquota; a cadeira
de rodas é zero. Comprada pelo SUS, as duas são zero. -/
theorem bengala_e_cadeira :
    regimeDispositivo (dispositivo "bengala") .outro = .reducao60 ∧
    regimeDispositivo (dispositivo "cadeira de rodas") .outro = .zero ∧
    regimeDispositivo (dispositivo "bengala") .publicoOuCebas = .zero := by native_decide

/-- **O termômetro está em dois anexos.** O Anexo XII dá zero a toda a posição 90.25 (termômetros
de qualquer tipo); o Anexo V lista o "termômetro digital com sistema de voz", código 9025.19.90,
que está dentro da 90.25, com 60%. Lido ao pé da letra, o termômetro comum é zero e o termômetro
falante para cegos, que a lei quis ajudar, só tem 60%. Nossa leitura: o zero do Anexo XII deveria
valer para os dois; a lei não diz qual anexo vence. -/
theorem termometro_em_dois_anexos :
    ((dispositivo "termômetro falante (para cego)").ncm.startsWith "9025") = true ∧
    (dispositivo "termômetro").ncm = "90.25" ∧
    regimeDispositivo (dispositivo "termômetro") .outro = .zero ∧
    regimeDispositivo (dispositivo "termômetro falante (para cego)") .outro = .reducao60 := by
  native_decide

/-- Geral: para o governo e para os filantrópicos do SUS, todo dispositivo dos quatro anexos é
zero. -/
theorem publico_sempre_zero (d : Dispositivo) : regimeDispositivo d .publicoOuCebas = .zero := by
  unfold regimeDispositivo; split <;> simp

/-! ### Anexo VI: nutrição enteral e parenteral e erros inatos do metabolismo (81 itens)

60% de redução (art. 133, § 1º); zero quando o comprador é público ou Cebas (art. 146, § 2º). -/

structure Insumo where
  nome : String
  ncm : String
  origem : String
  regime : Regime

def nutricao : List Insumo := [
  ⟨"cloreto de sódio (nutrição)", "2501.00.90", "Anexo VI, 30", .reducao60⟩,
  ⟨"sal de cozinha", "2501.00.90", "Anexo I, 22", .zero⟩,
  ⟨"fórmula sem fenilalanina (Anexo VI)", "2106.90.90", "Anexo VI, 39", .reducao60⟩,
  ⟨"fórmula dietoterápica para erros inatos (Anexo I)", "2106.90.90", "Anexo I, 26", .zero⟩,
  ⟨"água para injeção", "2002.10.00", "Anexo VI, 15", .reducao60⟩,
  ⟨"tomate cozido sem sal", "2002.10.00", "Anexo VII, 16", .reducao60⟩,
  ⟨"glicose", "1702.30.11", "Anexo VI, 58", .reducao60⟩,
  ⟨"açúcar", "1701.99.00", "Anexo I, 14", .zero⟩
]

def insumoDe (l : List Insumo) (nome : String) : Insumo :=
  (l.find? (·.nome == nome)).getD ⟨nome, "", "", .cheio⟩

/-- **Mesmo código, regimes diferentes:** o sal de cozinha (Anexo I) é zero; o mesmo cloreto de
sódio para nutrição de hospital (Anexo VI), 60%. -/
theorem sal_e_cloreto :
    (insumoDe nutricao "sal de cozinha").ncm = (insumoDe nutricao "cloreto de sódio (nutrição)").ncm ∧
    (insumoDe nutricao "sal de cozinha").regime = .zero ∧
    (insumoDe nutricao "cloreto de sódio (nutrição)").regime = .reducao60 := by native_decide

/-- **Fórmulas para erros inatos do metabolismo aparecem em dois anexos**, com o mesmo código
2106.90.90: no Anexo I, item 26, com zero; no Anexo VI, itens 39 a 46, com 60%. -/
theorem formulas_em_dois_anexos :
    (insumoDe nutricao "fórmula sem fenilalanina (Anexo VI)").ncm =
      (insumoDe nutricao "fórmula dietoterápica para erros inatos (Anexo I)").ncm ∧
    (insumoDe nutricao "fórmula sem fenilalanina (Anexo VI)").regime = .reducao60 ∧
    (insumoDe nutricao "fórmula dietoterápica para erros inatos (Anexo I)").regime = .zero := by
  native_decide

/-- **A "água para injeção" do Anexo VI tem o código do tomate** (2002.10.00 são tomates inteiros
ou em pedaços, conservados), o mesmo que o Anexo VII usa para hortícolas cozidos. -/
theorem agua_com_codigo_de_tomate :
    (insumoDe nutricao "água para injeção").ncm = (insumoDe nutricao "tomate cozido sem sal").ncm := by
  native_decide

/-! ### Anexo IX: insumos agropecuários (35 itens, 60%)

Inclui adubos, defensivos agrícolas (posição 38.08), sementes, rações, vacinas e serviços
veterinários e agronômicos. Ração, vacina e remédio veterinário só com redução se não forem para
animais domésticos (itens 12, 18 a 21); serviço veterinário só "para produção animal" (item 24). -/

def agro : List Insumo := [
  ⟨"adubo", "Capítulo 31", "Anexo IX, 2", .reducao60⟩,
  ⟨"agrotóxico", "38.08", "Anexo IX, 6", .reducao60⟩,
  ⟨"semente certificada", "Capítulos 7, 10 e 12", "Anexo IX, 10", .reducao60⟩,
  ⟨"ração para gado", "2309.90", "Anexo IX, 18", .reducao60⟩,
  ⟨"ração para cachorro", "2309.10", "fora (animal doméstico)", .cheio⟩,
  ⟨"vacina para gado", "3002.42", "Anexo IX, 12", .reducao60⟩,
  ⟨"vacina para gato", "3002.42", "fora (animal doméstico)", .cheio⟩,
  ⟨"veterinário de fazenda", "1.1405.21.00", "Anexo IX, 24", .reducao60⟩,
  ⟨"veterinário de pet", "-", "fora", .cheio⟩,
  ⟨"pintinho de um dia", "0105.1", "Anexo IX, 13", .reducao60⟩,
  ⟨"muda de árvore nativa", "06.02", "Anexo IX, 11", .reducao60⟩,
  ⟨"rosa (flor)", "Capítulo 6", "Anexo XV, 4", .zero⟩
]

/-- **Agrotóxico paga 60% da alíquota**, como o adubo. Ração e vacina de gado têm redução; as do
cachorro e do gato, não, mesmo com o mesmo código da vacina. R$ 1.000 de vacina: R$ 112 para o boi,
R$ 280 para o gato (com 28%). -/
theorem gado_e_pet :
    (insumoDe agro "agrotóxico").regime = .reducao60 ∧
    (insumoDe agro "ração para gado").regime = .reducao60 ∧
    (insumoDe agro "ração para cachorro").regime = .cheio ∧
    (insumoDe agro "vacina para gado").ncm = (insumoDe agro "vacina para gato").ncm ∧
    imposto (28/100) (insumoDe agro "vacina para gado").regime 1000 = 112 ∧
    imposto (28/100) (insumoDe agro "vacina para gato").regime 1000 = 280 := by native_decide

/-- **Flor é zero, muda de árvore é 60%.** O Anexo XV dá zero a todo o Capítulo 6 da NCM
(plantas de floricultura "para fins alimentares, ornamentais ou medicinais"); o Anexo IX dá 60% às
mudas das posições 06.01 e 06.02, que estão no mesmo capítulo. -/
theorem flor_e_muda :
    (insumoDe agro "rosa (flor)").regime = .zero ∧
    (insumoDe agro "muda de árvore nativa").regime = .reducao60 := by native_decide

/-- **Vacina de gente é zero, de boi é 60%, de gato paga tudo.** O novo art. 146, § 1º, III, dá
zero a soros e vacinas registrados na Anvisa; vacina de uso veterinário fica no Anexo IX (60%), e a
de animal doméstico fica fora dele. R$ 100 de vacina com 28%: R$ 0, R$ 11,20 e R$ 28. Nossa
leitura para a do gato: ela não é remédio registrado na Anvisa (art. 133), então paga tudo. -/
theorem tres_vacinas :
    imposto (28/100) .zero 100 = 0 ∧
    imposto (28/100) (insumoDe agro "vacina para gado").regime 100 = 56/5 ∧
    imposto (28/100) (insumoDe agro "vacina para gato").regime 100 = 28 := by native_decide

/-! ### Agro *in natura* (art. 137, 60%, sem anexo)

Produto agropecuário, aquícola, pesqueiro, florestal ou extrativista vegetal "tal como se encontra
na natureza". Não perde a condição se só foi seco, limpo, debulhado, descaroçado, congelado,
resfriado ou acondicionado para transporte, estoque ou exposição (§ 1º). Perde se passou por
industrialização ou veio em "embalagem de apresentação". -/

inductive Processo where
  | secagem | limpeza | debulha | descarocamento | congelamento | resfriamento
  | corte | salga | torra | cozimento | embalagemDeApresentacao
  deriving DecidableEq

def permitido : Processo → Bool
  | .secagem | .limpeza | .debulha | .descarocamento | .congelamento | .resfriamento => true
  | _ => false

def inNatura (ps : List Processo) : Bool := ps.all permitido

/-- Regime pelo art. 137 de um produto que não está em nenhum anexo. -/
def regimeArt137 (ps : List Processo) : Regime := if inNatura ps then .reducao60 else .cheio

/-- Tora de eucalipto (só cortada da árvore e seca) e soja debulhada: 60%. A tábua serrada e a
amêndoa torrada saem do *in natura* (o amendoim torrado sem sal também sai, mas volta aos 60% pelo
Anexo VII, item 17). O mesmo salmão: inteiro e
resfriado, 60%; em filé, paga tudo. -/
theorem in_natura :
    regimeArt137 [.secagem] = .reducao60 ∧
    regimeArt137 [.debulha, .secagem] = .reducao60 ∧
    regimeArt137 [.corte] = .cheio ∧
    regimeArt137 [.torra] = .cheio ∧
    regimeArt137 [.resfriamento] = .reducao60 ∧
    regimeArt137 [.resfriamento, .corte] = .cheio ∧
    regimeArt137 [.limpeza, .embalagemDeApresentacao] = .cheio := by native_decide

/-- Geral: acrescentar um processo que não está no § 1º tira o produto do *in natura*, seja qual
for o resto. -/
theorem um_processo_basta (ps : List Processo) (p : Processo) (h : permitido p = false) :
    regimeArt137 (p :: ps) = .cheio := by
  simp [regimeArt137, inNatura, List.all_cons, h]

/-! ### Anexo X: cultura, eventos e jornalismo (57 itens, 60%)

Art. 139, §§ 1º a 3º: shows, teatro, circo, dança, carnaval e audiovisual só com redução se forem
produção feita no país, com maioria de obras ou artistas brasileiros; obra de arte, só de artista
brasileiro. -/

def regimeCultura (nacional : Bool) : Regime := if nacional then .reducao60 else .cheio

/-- Um ingresso de R$ 200 para show de banda brasileira paga R$ 22,40; de banda estrangeira, R$ 56.
Um quadro de R$ 10 mil de pintor brasileiro paga R$ 1.120; de pintor estrangeiro, R$ 2.800. -/
theorem show_e_quadro :
    imposto (28/100) (regimeCultura true) 200 = 112/5 ∧
    imposto (28/100) (regimeCultura false) 200 = 56 ∧
    imposto (28/100) (regimeCultura true) 10000 = 1120 ∧
    imposto (28/100) (regimeCultura false) 10000 = 2800 := by native_decide

/-! ### Anexo XI: soberania e segurança (60%)

Art. 142 (redação da LC 227): I — bens e serviços do anexo vendidos ao governo; II — serviços de
segurança da informação e cibernética de empresa com sócio brasileiro de pelo menos 20%. Vendido a
uma empresa particular, um bem do anexo (firewall, radar, blindado) paga tudo. -/

def regimeSoberania (paraGoverno servicoCiber socioBr20 : Bool) : Regime :=
  if paraGoverno then .reducao60
  else if servicoCiber && socioBr20 then .reducao60
  else .cheio

/-- O mesmo firewall: 60% de redução vendido ao Exército, nenhuma vendido a um banco. O serviço de
segurança cibernética tem redução para o banco se a empresa tiver sócio brasileiro com 20%. -/
theorem firewall :
    regimeSoberania true false false = .reducao60 ∧
    regimeSoberania false false false = .cheio ∧
    regimeSoberania false true true = .reducao60 ∧
    regimeSoberania false true false = .cheio := by native_decide

/-! ## PLP 342/2026: o imposto da venda do agro *in natura* pode ficar para a etapa seguinte

Mudança feita pelo PLP 342/2026 no art. 138 da LC 214/2025, que ganha os §§ 11, 12 e 13. Texto
lido em 18/12/2026: o projeto do Senador Jayme Campos, no Senado
(https://legis.senado.leg.br/sdleg-getter/dadosabertos/documento/a3b131d5-b9ae-46a0-b284-b9777791e815),
e a LC 214 compilada do Planalto (arts. 49, 51, 137 e 138).

**A regra anterior** (LC 214, art. 138, § 2º): o recolhimento fica "diferido" (adiado para a
etapa seguinte) só nas vendas dos insumos do Anexo IX. Quem vende produto *in natura* do art. 137
recolhe o imposto (com 60% de redução) e quem compra credita esse valor.

**A mudança feita pelo PLP 342/2026** (art. 2º):
- § 11: "Por opção do fornecedor, aplica-se o diferimento de que trata o § 2º deste artigo às
  operações com os produtos agropecuários, aquícolas, pesqueiros, florestais e extrativistas
  vegetais in natura de que trata o art. 137 desta Lei Complementar realizadas entre contribuintes
  sujeitos ao regime regular do IBS e da CBS, observado, no que couber, o disposto nos §§ 5º a 8º";
- § 12: o diferimento "não acarreta estorno nem anulação dos créditos" do fornecedor;
- § 13: a opção "poderá ser exercida a cada operação e será indicada no documento fiscal
  eletrônico".

Começa na data da publicação (art. 3º): `inicioPlp342`.

O que já estava na LC 214 e entra na conta: quem compra com diferimento não credita (art. 49); o
imposto adiado é recolhido por quem faz a operação que encerra o diferimento (art. 138, § 6º);
se essa operação é tributada, segue a regra da operação tributada (§ 7º); se é sem imposto mas
mantém os créditos, como a exportação (art. 51, § 2º, I) e a alíquota zero (art. 52), fica
dispensado o recolhimento (§ 8º). -/

def situacaoPlp342 : String := "projeto: aprovado no Senado em 17/12/2026, vai à Câmara" -- @situacao plp-342-2026
/-- Art. 3º: vale na data da publicação. -/
def inicioPlp342 : Option Vigencia.Data := none -- @publicacao plp-342-2026

/-- O que o comprador faz com o produto depois. -/
inductive SaidaComprador where
  /-- Vende com imposto; `imposto` é o IBS + CBS da nota dessa venda. -/
  | tributada (imposto : Rat)
  /-- Exporta, ou vende com alíquota zero: não cobra imposto e mantém os créditos. -/
  | exportacaoOuZero
  deriving Repr

def debitoSaida : SaidaComprador → Rat
  | .tributada x => x
  | .exportacaoOuZero => 0

/-- Uma venda de produto agro do produtor para outra empresa. -/
structure VendaAgro where
  /-- O que o produto passou desde a colheita (art. 137, § 1º). -/
  processos : List Processo
  /-- O preço sem imposto. -/
  preco : Rat
  /-- O IBS + CBS que o produtor pagou nas compras ligadas a essa venda (os créditos dele). -/
  creditosProdutor : Rat
  /-- O produtor está no regime regular do IBS e da CBS. -/
  produtorRegular : Bool
  /-- O comprador está no regime regular. -/
  compradorRegular : Bool
  /-- O produtor marcou o diferimento na nota (§ 13). -/
  opcao : Bool
  saida : SaidaComprador

/-- O IBS + CBS da nota do produtor: 60% de redução se o produto é *in natura* (art. 137). -/
def impostoNota (t : Rat) (v : VendaAgro) : Rat := imposto t (regimeArt137 v.processos) v.preco

/-! ### A regra anterior: o produtor recolhe, o comprador credita

Valores negativos são crédito que sobra e volta ao contribuinte (compensação ou ressarcimento;
LC 214, art. 39). -/

/-- O produtor recolhe o imposto da nota menos os créditos dele. -/
def recolheProdutor (t : Rat) (v : VendaAgro) : Rat := impostoNota t v - v.creditosProdutor

/-- O comprador recolhe o imposto da sua venda menos o crédito da nota do produtor. -/
def recolheComprador (t : Rat) (v : VendaAgro) : Rat := debitoSaida v.saida - impostoNota t v

-- @dispositivos plp-342-2026: art2
/-- § 11: o diferimento vale se o produto é *in natura*, os dois estão no regime regular e o
produtor optou nessa nota (§ 13). O produtor rural não contribuinte fica fora. -/
def cabeDiferimentoPlp342 (v : VendaAgro) : Bool :=
  inNatura v.processos && v.produtorRegular && v.compradorRegular && v.opcao

/-- § 12: com o diferimento, o produtor não recolhe nada e fica com os créditos dele. -/
def recolheProdutorDiferido (_t : Rat) (v : VendaAgro) : Rat := -v.creditosProdutor

/-- **Nossa leitura** (não é fato) dos §§ 6º a 8º aplicados pelo § 11, a mesma do relator (Sen.
Wellington Fagundes, Parecer 318/2026-PLEN): quem compra não credita a nota diferida (art. 49) e
recolhe o imposto inteiro da sua venda; na exportação e na alíquota zero, o imposto adiado é
dispensado (§ 8º). -/
def recolheCompradorDiferido (_t : Rat) (v : VendaAgro) : Rat := debitoSaida v.saida
-- @fim

-- @dispositivos plp-342-2026: art2 art3
/-- A venda tem o imposto adiado no dia `d`: antes do início da mudança do PLP 342/2026, nunca
(a regra anterior só adia os insumos do Anexo IX); dali em diante, pelo § 11. -/
def diferidoNoDia (d : Vigencia.Data) (v : VendaAgro) : Bool :=
  Vigencia.desde inicioPlp342 d (cabeDiferimentoPlp342 v) false

/-- **O que o produtor recolhe no dia `d`.** -/
def recolheProdutorNoDia (t : Rat) (d : Vigencia.Data) (v : VendaAgro) : Rat :=
  if diferidoNoDia d v then recolheProdutorDiferido t v else recolheProdutor t v

/-- **O que o comprador recolhe no dia `d`.** -/
def recolheCompradorNoDia (t : Rat) (d : Vigencia.Data) (v : VendaAgro) : Rat :=
  if diferidoNoDia d v then recolheCompradorDiferido t v else recolheComprador t v
-- @fim

/-- Antes do início da mudança do PLP 342/2026, vale a regra anterior: o produtor recolhe e o
comprador credita. -/
theorem plp342_antes_regra_anterior (t : Rat) (d : Vigencia.Data) (v : VendaAgro)
    (h : Vigencia.antesDe inicioPlp342 d = true) :
    recolheProdutorNoDia t d v = recolheProdutor t v ∧
      recolheCompradorNoDia t d v = recolheComprador t v := by
  have : diferidoNoDia d v = false := Vigencia.desde_antesDe inicioPlp342 d _ false h
  simp [recolheProdutorNoDia, recolheCompradorNoDia, this]

/-- **O total não muda.** Com ou sem diferimento, o produtor e o comprador juntos recolhem o mesmo:
o imposto da venda do comprador menos os créditos do produtor. Muda só quem recolhe e quando. -/
theorem plp342_mesmo_total (t : Rat) (v : VendaAgro) :
    recolheProdutorDiferido t v + recolheCompradorDiferido t v =
      recolheProdutor t v + recolheComprador t v := by
  simp only [recolheProdutorDiferido, recolheCompradorDiferido, recolheProdutor,
    recolheComprador]
  grind

/-- **Tora de eucalipto para uma fábrica de móveis** (alíquota ilustrativa de 28%). O produtor
vende R$ 1.000 de tora (só cortada e seca), com R$ 30 de créditos das compras dele; a fábrica vende
os móveis por R$ 3.000 (R$ 840 de imposto). Pela regra anterior, o produtor recolhe R$ 82 (R$ 112 da
nota menos R$ 30) e a fábrica R$ 728 (R$ 840 menos R$ 112). Com o diferimento, o produtor fica com
R$ 30 de crédito a receber e a fábrica recolhe R$ 840. Nos dois casos, R$ 810. -/
def toraParaMoveis (opcao : Bool) : VendaAgro :=
  ⟨[.secagem], 1000, 30, true, true, opcao, .tributada 840⟩

theorem plp342_tora_para_moveis :
    recolheProdutor (28/100) (toraParaMoveis true) = 82 ∧
    recolheComprador (28/100) (toraParaMoveis true) = 728 ∧
    recolheProdutorDiferido (28/100) (toraParaMoveis true) = -30 ∧
    recolheCompradorDiferido (28/100) (toraParaMoveis true) = 840 := by native_decide

/-- **Soja para exportar.** O produtor vende R$ 1.000 de soja debulhada e seca a uma exportadora,
com R$ 30 de créditos. Pela regra anterior, o produtor recolhe R$ 82 e a exportadora fica com
R$ 112 de crédito para receber de volta (até 180 dias, art. 39). Com o diferimento, o produtor fica
com R$ 30 de crédito e a exportadora não recolhe nem tem nada a receber (§ 8º). Nos dois casos o
governo, no fim, devolve R$ 30. -/
def sojaExportada (opcao : Bool) : VendaAgro :=
  ⟨[.debulha, .secagem], 1000, 30, true, true, opcao, .exportacaoOuZero⟩

theorem plp342_soja_exportada :
    recolheProdutor (28/100) (sojaExportada true) = 82 ∧
    recolheComprador (28/100) (sojaExportada true) = -112 ∧
    recolheProdutorDiferido (28/100) (sojaExportada true) = -30 ∧
    recolheCompradorDiferido (28/100) (sojaExportada true) = 0 := by native_decide

/-- **De cada R$ 100 de produto *in natura* vendido para exportar**, o governo deixa de receber
R$ 11,20 do produtor (28% com 60% de redução) e de devolver os mesmos R$ 11,20 à exportadora. -/
theorem plp342_de_cada_100 :
    impostoNota (28/100) ⟨[.secagem], 100, 0, true, true, true, .exportacaoOuZero⟩ = 56/5 ∧
    recolheComprador (28/100) ⟨[.secagem], 100, 0, true, true, true, .exportacaoOuZero⟩ = -56/5 ∧
    recolheCompradorDiferido (28/100) ⟨[.secagem], 100, 0, true, true, true, .exportacaoOuZero⟩ = 0 := by
  native_decide

/-- **Quem fica fora do § 11:** produto que deixou de ser *in natura* (filé de peixe), venda de
produtor rural fora do regime regular, e nota em que o produtor não optou. -/
theorem plp342_fora :
    cabeDiferimentoPlp342 ⟨[.resfriamento, .corte], 1000, 0, true, true, true, .tributada 0⟩ = false ∧
    cabeDiferimentoPlp342 ⟨[.secagem], 1000, 0, false, true, true, .tributada 0⟩ = false ∧
    cabeDiferimentoPlp342 (sojaExportada false) = false ∧
    cabeDiferimentoPlp342 (sojaExportada true) = true := by native_decide

end AnexosLc214
