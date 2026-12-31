import Legislacao.Vigencia

/-!
# A reforma tributária: IBS e CBS

Textos lidos na Constituição compilada (cópia de 14/12/2026):

- art. 156-A, § 1º, VIII: o IBS "será não cumulativo, compensando-se o imposto devido pelo
  contribuinte com o montante cobrado sobre todas as operações nas quais seja adquirente";
- art. 156-A, § 1º, IX: "não integrará sua própria base de cálculo" (cobrado "por fora");
- art. 146, § 3º: quem fica no Simples não toma crédito (I); quem compra dele toma crédito
  "em montante equivalente ao cobrado por meio do regime único" (II);
- ADCT arts. 125 a 131: a transição de 2026 a 2033 e a divisão do IBS entre os entes até 2077.

A CBS (art. 195, V) segue as mesmas regras de crédito; aqui "o imposto" vale para os dois.
-/

namespace Reforma

/-! ## A cadeia: do primeiro vendedor ao consumidor -/

/-- Como cada empresa da cadeia paga. -/
inductive Regime where
  /-- Regime normal: cobra a alíquota cheia e toma crédito do que pagou nas compras. -/
  | normal
  /-- Simples Nacional: cobra a parte do IBS/CBS que está no Simples (fração `s` do preço) e não
  toma crédito (art. 146, § 3º, I). -/
  | simples (s : Rat)
  /-- Isenção ou imunidade: não cobra nada, quem compra não credita (LC 214, art. 49) e ela perde
  os créditos das compras (art. 51). -/
  | semImposto
  /-- Alíquota zero: não cobra nada, quem compra não credita (art. 49), mas ela mantém os créditos
  das compras (art. 52) e recebe de volta o que pagou nelas. -/
  | zero
  /-- Alíquota reduzida em `r` (60% é `6/10`, 30% é `3/10`; LC 214, arts. 127 a 142): cobra a
  alíquota vezes `(1 − r)` e credita normalmente. -/
  | reduzida (r : Rat)
  deriving Repr

/-- Uma venda da cadeia: quem vende e o preço sem o imposto (o imposto é "por fora"). -/
structure Etapa where
  regime : Regime
  preco : Rat

/-- O imposto que aparece na nota dessa venda, e que o comprador pode creditar. -/
def cobrado (t : Rat) (e : Etapa) : Rat :=
  match e.regime with
  | .normal => t * e.preco
  | .simples s => s * e.preco
  | .semImposto => 0
  | .zero => 0
  | .reduzida r => t * (1 - r) * e.preco

def tomaCredito : Regime → Bool
  | .normal => true
  | .zero => true
  | .reduzida _ => true
  | _ => false

/-- O que cada empresa recolhe: o imposto da sua venda menos o crédito do que veio na compra. -/
def pago (t anterior : Rat) (e : Etapa) : Rat :=
  cobrado t e - (if tomaCredito e.regime then anterior else 0)

/-- Tudo o que o governo arrecada na cadeia. `anterior` é o imposto da nota da compra. -/
def arrecadado (t : Rat) : Rat → List Etapa → Rat
  | _, [] => 0
  | a, e :: es => pago t a e + arrecadado t (cobrado t e) es

def normais (ps : List Rat) : List Etapa := ps.map fun p => ⟨.normal, p⟩

/-- **Sem cascata.** Numa cadeia só de empresas no regime normal, de qualquer tamanho e com
quaisquer preços, o que o governo arrecada é a alíquota vezes o preço da última venda. O que se
pagou no meio da cadeia sempre volta como crédito. -/
theorem sem_cascata (t a p : Rat) (ps : List Rat) :
    arrecadado t a (normais (ps ++ [p])) = t * p - a := by
  induction ps generalizing a with
  | nil => simp [normais, arrecadado, pago, cobrado, tomaCredito]; grind
  | cons q qs ih =>
    simp only [normais, List.cons_append, List.map_cons] at *
    simp only [arrecadado, pago, cobrado, tomaCredito, ite_true]
    rw [ih]
    grind

theorem sem_cascata_desde_o_inicio (t p : Rat) (ps : List Rat) :
    arrecadado t 0 (normais (ps ++ [p])) = t * p := by
  rw [sem_cascata]; grind

/-- **Onde a cascata volta: uma empresa sem imposto no meio.** Ela não cobra e não credita, e o
imposto que veio antes dela fica preso no preço. O governo arrecada mais, não menos: a alíquota
sobre a venda final e mais o imposto da primeira etapa. -/
theorem isento_no_meio (t p1 p2 p3 : Rat) :
    arrecadado t 0 [⟨.normal, p1⟩, ⟨.semImposto, p2⟩, ⟨.normal, p3⟩] = t * p3 + t * p1 := by
  simp [arrecadado, pago, cobrado, tomaCredito]; grind

/-- **Uma empresa do Simples no meio.** Quem compra dela credita o que ela cobrou (art. 146,
§ 3º, II), então a parte do Simples não pesa. Mas ela não credita o que pagou na compra
(§ 3º, I): esse imposto fica preso, igual ao caso anterior. -/
theorem simples_no_meio (t s p1 p2 p3 : Rat) :
    arrecadado t 0 [⟨.normal, p1⟩, ⟨.simples s, p2⟩, ⟨.normal, p3⟩] = t * p3 + t * p1 := by
  simp [arrecadado, pago, cobrado, tomaCredito]; grind

/-- **Uma empresa do Simples vendendo ao consumidor.** Aqui não há cascata a mais, há imposto a
menos: o governo fica com a parte do Simples na última venda e com o que as etapas de antes
pagaram e ela não creditou. -/
theorem simples_no_fim (t s p1 p2 : Rat) :
    arrecadado t 0 [⟨.normal, p1⟩, ⟨.simples s, p2⟩] = t * p1 + s * p2 := by
  simp [arrecadado, pago, cobrado, tomaCredito]; grind

/-- Com números: alíquota de 28%, fornecedor vende por R$ 100, a indústria por R$ 300 e a loja
ao consumidor por R$ 500. Tudo no regime normal: R$ 140 (28% de R$ 500). Com a indústria sem
imposto: R$ 168. -/
theorem exemplo_cadeia :
    arrecadado (28/100) 0 (normais [100, 300, 500]) = 140 ∧
      arrecadado (28/100) 0 [⟨.normal, 100⟩, ⟨.semImposto, 300⟩, ⟨.normal, 500⟩] = 168 := by
  native_decide

/-! ## "Por dentro" e "por fora"

O ICMS é cobrado "por dentro": a alíquota incide sobre o preço que já contém o imposto. O IBS e
a CBS são "por fora" (art. 156-A, § 1º, IX): a alíquota incide sobre o preço sem o imposto. -/

/-- O imposto "por dentro" à alíquota `d` sobre um produto de preço `b` sem imposto: é o `x`
que resolve x = d × (b + x). -/
def porDentro (d b : Rat) : Rat := d / (1 - d) * b

theorem porDentro_resolve (d b : Rat) (h : d < 1) :
    porDentro d b = d * (b + porDentro d b) := by
  unfold porDentro
  have : (1 - d) ≠ 0 := by grind
  grind

/-- Uma alíquota "por dentro" `d` é igual a `d / (1 − d)` "por fora". -/
def equivalentePorFora (d : Rat) : Rat := d / (1 - d)

/-- 18% de ICMS "por dentro" são 21,95% "por fora"; os 28% de IBS+CBS "por fora" seriam 21,9%
"por dentro". A alíquota da reforma parece maior do que é quando comparada com a do ICMS. -/
theorem exemplos_por_dentro :
    equivalentePorFora (18/100) = 18/82 ∧ (18/82 : Rat) > 2195/10000 ∧ (18/82 : Rat) < 2196/10000 ∧
      (28/100) / (1 + 28/100) = (7/32 : Rat) := by
  native_decide

/-! ## A transição -/

/-- A parte do ICMS e do ISS que ainda é cobrada em cada ano (ADCT arts. 128 e 129). -/
def parteIcms (ano : Nat) : Rat :=
  if ano ≤ 2028 then 1
  else if ano = 2029 then 9/10
  else if ano = 2030 then 8/10
  else if ano = 2031 then 7/10
  else if ano = 2032 then 6/10
  else 0

/-- O último passo não é de um décimo: de 2032 para 2033 caem os seis décimos que sobravam. -/
theorem ultimo_degrau : parteIcms 2032 - parteIcms 2033 = 6/10 ∧
    parteIcms 2028 - parteIcms 2029 = 1/10 := by
  native_decide

/-- O multiplicador da Receita-Base dos entes (ADCT art. 130, § 3º, V) em cada ano. -/
def multiplicador (ano : Nat) : Rat :=
  if ano = 2029 then 10 else if ano = 2030 then 5 else if ano = 2031 then 10/3
  else if ano = 2032 then 10/4 else 1

/-- Os multiplicadores do art. 130 são exatamente o inverso da parte do ICMS que já foi trocada
pelo IBS: multiplicar a receita do IBS por eles dá o tamanho que ela teria com a troca inteira.
A redação está coerente com o art. 128. -/
theorem multiplicador_inverso :
    [2029, 2030, 2031, 2032, 2033].all (fun a => multiplicador a * (1 - parteIcms a) == 1) = true := by
  native_decide

/-- A parte do IBS dos estados e cidades repartida pela receita antiga (ADCT art. 131, § 1º):
80% de 2029 a 2032, 90% em 2033 e depois 90% reduzido de 1/45 por ano até 2077. -/
def retido (ano : Nat) : Rat :=
  if ano < 2029 then 0
  else if ano ≤ 2032 then 80/100
  else if ano ≤ 2077 then 90/100 * (1 - ((ano - 2033 : Nat) : Rat) / 45)
  else 0

/-- Em 2077 ainda sobram 2%; o artigo acaba ali e em 2078 seria zero de qualquer modo (45 passos
de 1/45). E a retenção sobe de 80% para 90% em 2033, antes de começar a cair. -/
theorem retido_fim : retido 2077 = 2/100 ∧ retido 2033 = 90/100 ∧ retido 2032 = 80/100 ∧
    retido 2055 = 46/100 := by
  native_decide

/-- O teste de 2026 (ADCT art. 125) e de 2027–2028 (art. 127): em 2026, 0,1% de IBS e 0,9% de
CBS; em 2027 e 2028, IBS de 0,05% + 0,05% e a CBS com 0,1 ponto a menos. Em 2026 o total é 1%,
compensado com PIS e Cofins (§ 1º). -/
theorem teste_2026 : (1/1000 + 9/1000 : Rat) = 1/100 := by native_decide

/-! ## Isenção, alíquota zero e alíquota reduzida (LC 214, arts. 49 a 52)

A LC 214 trata diferente a isenção e a alíquota zero. Nas duas, quem compra não credita
(art. 49). Mas a empresa isenta perde os créditos do que comprou (art. 51), e a de alíquota zero
os mantém (art. 52). -/

/-- **Alíquota zero na venda ao consumidor: o produto sai mesmo sem imposto.** O governo devolve
à última empresa tudo o que veio nas compras: a arrecadação da cadeia inteira é zero. -/
theorem zero_no_fim (t p1 p2 p3 : Rat) :
    arrecadado t 0 [⟨.normal, p1⟩, ⟨.normal, p2⟩, ⟨.zero, p3⟩] = 0 := by
  simp [arrecadado, pago, cobrado, tomaCredito]; grind

/-- **Isenção na venda ao consumidor: o imposto de antes fica no preço.** A cadeia arrecada o
imposto da penúltima venda, que a empresa isenta não credita e repassa no preço. -/
theorem isento_no_fim (t p1 p2 p3 : Rat) :
    arrecadado t 0 [⟨.normal, p1⟩, ⟨.normal, p2⟩, ⟨.semImposto, p3⟩] = t * p2 := by
  simp [arrecadado, pago, cobrado, tomaCredito]; grind

/-- Alíquota zero no meio não cria cascata: ela recebe de volta o que pagou, e a etapa seguinte
cobra a alíquota cheia sem crédito. A cadeia arrecada a alíquota sobre a venda final, como se a
alíquota zero não existisse. -/
theorem zero_no_meio (t p1 p2 p3 : Rat) :
    arrecadado t 0 [⟨.normal, p1⟩, ⟨.zero, p2⟩, ⟨.normal, p3⟩] = t * p3 := by
  simp [arrecadado, pago, cobrado, tomaCredito]; grind

/-- **Redução no meio da cadeia não muda nada no fim.** Com qualquer redução `r` na etapa do
meio, a cadeia arrecada a alíquota cheia sobre a venda final: a etapa seguinte credita menos e
paga a diferença. -/
theorem reduzida_no_meio (t r p1 p2 p3 : Rat) :
    arrecadado t 0 [⟨.normal, p1⟩, ⟨.reduzida r, p2⟩, ⟨.normal, p3⟩] = t * p3 := by
  simp [arrecadado, pago, cobrado, tomaCredito]; grind

/-- **Só a redução na venda final chega ao consumidor**, e chega inteira, seja qual for a cadeia
antes. -/
theorem reduzida_no_fim (t r p1 p2 p3 : Rat) :
    arrecadado t 0 [⟨.normal, p1⟩, ⟨.normal, p2⟩, ⟨.reduzida r, p3⟩] = t * (1 - r) * p3 := by
  simp [arrecadado, pago, cobrado, tomaCredito]; grind

/-! ## Toda exceção sobe a alíquota de todo o resto

A alíquota de referência é fixada para manter a arrecadação (ADCT art. 130), considerando "os
efeitos sobre a arrecadação dos regimes específicos, diferenciados ou favorecidos" (§ 2º). Se uma
parte `f` do consumo tem redução `r`, a alíquota padrão `t` tem que cumprir
`t × (1 − f) + t × (1 − r) × f = t₀`, onde `t₀` é a alíquota que bastaria sem exceção. -/

def padrao (t0 f r : Rat) : Rat := t0 / (1 - f * r)

theorem padrao_mantem_arrecadacao (t0 f r : Rat) (h : f * r ≠ 1) :
    padrao t0 f r * (1 - f) + padrao t0 f r * (1 - r) * f = t0 := by
  unfold padrao
  have : (1 - f * r) ≠ 0 := by grind
  grind

/-- Exemplo de leitura (números ilustrativos, não oficiais): se bastariam 20% sem exceção e um
quarto do consumo tem redução de 60%, a padrão sobe para 23,53%; com metade do consumo, para
28,57%. -/
theorem exemplos_padrao :
    padrao (20/100) (1/4) (6/10) = 4/17 ∧ padrao (20/100) (1/2) (6/10) = 2/7 := by
  native_decide

/-- Art. 475, § 11: se a soma das alíquotas de referência estimadas para 2033 passar de 26,5%, o
Executivo "deverá encaminhar" um projeto de lei complementar para reduzir. Não é teto: a lei manda
propor, não manda baixar. -/
def deveProporReducao (cbs ibs : Rat) : Bool := decide (cbs + ibs > 265/1000)

/-! ## O cashback (LC 214, arts. 112 a 118)

Para famílias do CadÚnico com renda até meio salário mínimo por pessoa, volta uma parte do
imposto das compras com nota no CPF: 100% da CBS e 20% do IBS no botijão de gás, na luz, na
água, no esgoto, no gás encanado e na telefonia; 20% dos dois no resto (art. 118). Estados,
cidades e União podem dar mais por lei própria (§ 1º), menos não. -/

inductive Compra where
  | servicoBasico  -- botijão até 13 kg, energia, água, esgoto, gás canalizado, telecomunicações
  | outra
  deriving DecidableEq

/-- O que volta para a família, dado o que ela pagou de CBS e de IBS na compra. -/
def devolvido (c : Compra) (cbs ibs : Rat) : Rat :=
  match c with
  | .servicoBasico => cbs + 20/100 * ibs
  | .outra => 20/100 * (cbs + ibs)

/-- Na conta de luz, a família fica só com 80% do IBS: a CBS volta inteira. -/
theorem luz_sem_cbs (cbs ibs : Rat) : cbs + ibs - devolvido .servicoBasico cbs ibs = 80/100 * ibs := by
  simp [devolvido]; grind

/-- No resto, ela paga 80% do imposto. Com 28% de IBS+CBS, o imposto efetivo é 22,4%. -/
theorem resto_oitenta (cbs ibs : Rat) : cbs + ibs - devolvido .outra cbs ibs = 80/100 * (cbs + ibs) := by
  simp [devolvido]; grind

/-! ## Quem perde os créditos das compras (LC 214, art. 51)

LC 214/2025, art. 51, na redação original, lido no Planalto em 17/12/2026
(www.planalto.gov.br/ccivil_03/leis/lcp/lcp214.htm): "A imunidade e a isenção acarretarão a
anulação dos créditos relativos às operações anteriores" (caput). § 1º: a anulação "será
proporcional ao valor das operações imunes e isentas sobre o valor de todas as operações do
fornecedor". § 2º: isso "não se aplica às: I - exportações; e II - operações de que tratam os
incisos IV e VI do caput do art. 9º" (livros, jornais, periódicos e o papel para imprimi-los;
rádio e TV abertos).

Quem é imune está no art. 9º: o governo (I); "entidades religiosas e templos de qualquer culto,
inclusive suas organizações assistenciais e beneficentes" (II); "partidos políticos, inclusive seus
institutos e fundações, entidades sindicais dos trabalhadores e instituições de educação e de
assistência social, sem fins lucrativos" (III); e alguns produtos (IV a VII). O § 4º diz que a
imunidade do governo e dessas entidades não vale nas compras delas: o IBS e a CBS das compras são
pagos, e o art. 51 decide se elas recuperam esse imposto. -/

/-- Que tipo de venda imune ou isenta o fornecedor faz. -/
inductive Imune where
  | exportacao
  /-- Livros, jornais, periódicos e papel de imprensa (art. 9º, IV); rádio e TV abertos (VI). -/
  | livrosOuRadiodifusao
  /-- Entidade religiosa ou templo de qualquer culto (art. 9º, II, e § 2º, I). -/
  | templo
  /-- Organização assistencial e beneficente "vinculada e mantida por entidade religiosa e templo
  de qualquer culto" (art. 9º, II, e § 2º, II). -/
  | assistencialReligiosa
  /-- Instituição de educação ou de assistência social sem fins lucrativos que cumpre o art. 14 do
  CTN (art. 9º, III, e § 3º). **Nossa leitura** (não é fato): os hospitais filantrópicos entram aqui. -/
  | educacaoAssistencia
  /-- Partido político, seus institutos e fundações, e sindicato de trabalhadores (art. 9º, III). -/
  | partidoOuSindicato
  /-- União, estados, Distrito Federal e cidades (art. 9º, I). -/
  | governo
  /-- Outra imunidade (fonogramas, ouro como ativo financeiro) ou uma isenção. -/
  | outra
  deriving DecidableEq, Repr

/-- O tipo de venda está no § 2º do art. 51: não perde os créditos. -/
def mantemCreditos : Imune → Bool
  | .exportacao => true
  | .livrosOuRadiodifusao => true
  | _ => false

/-- **Quanto do crédito das compras o fornecedor perde**, com a lista de exceções `mantem`
(art. 51, caput e § 1º). `credito`: o IBS e a CBS das notas de compra; `imunes`: o valor das vendas
imunes ou isentas; `total`: o valor de todas as vendas do fornecedor. -/
def anuladoCom (mantem : Imune → Bool) (tipo : Imune) (credito imunes total : Rat) : Rat :=
  if mantem tipo then 0 else credito * (imunes / total)

/-- O crédito perdido pela regra do art. 51 na redação original da LC 214. -/
def anulado (tipo : Imune) (credito imunes total : Rat) : Rat :=
  anuladoCom mantemCreditos tipo credito imunes total

/-- **Quanto uma compra custa de fato ao fornecedor:** o preço sem imposto (`preco`), mais o IBS e a
CBS da nota (alíquota `t`), menos o crédito que ele recupera. Sobra o preço mais o crédito perdido. -/
def custoCompraCom (mantem : Imune → Bool) (tipo : Imune) (t preco imunes total : Rat) : Rat :=
  preco + t * preco - (t * preco - anuladoCom mantem tipo (t * preco) imunes total)

def custoCompra (tipo : Imune) (t preco imunes total : Rat) : Rat :=
  custoCompraCom mantemCreditos tipo t preco imunes total

/-- Com IBS e CBS de 28% (número de exemplo), numa compra de R$ 100: uma escola filantrópica que só
tem vendas imunes perde os R$ 28 de crédito, e a compra lhe custa R$ 128. Uma editora que só vende
livros recupera os R$ 28, e a compra lhe custa R$ 100. Um exportador também. -/
theorem art51_exemplos :
    anulado .educacaoAssistencia 28 1000 1000 = 28 ∧
    custoCompra .educacaoAssistencia (28/100) 100 1000 1000 = 128 ∧
    custoCompra .livrosOuRadiodifusao (28/100) 100 1000 1000 = 100 ∧
    custoCompra .exportacao (28/100) 100 1000 1000 = 100 := by
  native_decide

/-- A anulação é proporcional (§ 1º): quem vende R$ 800 isentos e R$ 200 tributados, de R$ 1.000 no
total, perde R$ 80 de cada R$ 100 de crédito. -/
theorem art51_proporcional : anulado .outra 100 800 1000 = 80 := by native_decide

/-- Quem só faz vendas imunes ou isentas, fora do § 2º, perde todo o crédito das compras. -/
theorem art51_tudo_imune (tipo : Imune) (credito v : Rat) (hv : v ≠ 0)
    (h : mantemCreditos tipo = false) : anulado tipo credito v v = credito := by
  simp only [anulado, anuladoCom, h, Bool.false_eq_true, ite_false]
  have : v / v = 1 := by grind
  rw [this]; grind

/-! ## PLP 45/2026: as entidades beneficentes mantêm os créditos das compras

Mudança feita pelo PLP 45/2026 na LC 214/2025, art. 51, § 2º, que ganha o inciso III. Texto lido em
17/12/2026: o art. 1º na forma da subemenda do Parecer nº 301/2026-PLEN/SF, com que o Plenário do
Senado aprovou o PLP em 16/12/2026, e o art. 2º do texto apresentado
(legis.senado.leg.br/sdleg-getter/dadosabertos/documento/3ae7ecb8-99cb-4f8a-bae3-1ad54854b51a).

O que muda (art. 1º): a anulação do caput e do § 1º também não se aplica às "III – operações
realizadas por: a) organizações assistenciais e beneficentes de que trata o inciso II do § 2º do
art. 9º desta Lei Complementar; e b) instituições de educação, de saúde e de assistência social, sem
fins lucrativos, que atendam ao disposto no § 3º do art. 9º desta Lei Complementar". Os templos e as
entidades religiosas, os partidos e os sindicatos continuam perdendo os créditos.

Começa na data da publicação (art. 2º): `inicioPlp45`. -/

def situacaoPlp45 : String := "projeto: aprovado no Senado em 16/12/2026; vai à Câmara" -- @situacao plp-45-2026
/-- Art. 2º: vale na data da publicação. -/
def inicioPlp45 : Option Vigencia.Data := none -- @publicacao plp-45-2026

-- @dispositivos plp-45-2026: art1
/-- O § 2º do art. 51 com o inciso III da mudança feita pelo PLP 45/2026: além das exportações e
dos livros, rádio e TV abertos, as organizações assistenciais religiosas (alínea a) e as
instituições sem fins lucrativos do art. 9º, III e § 3º (alínea b) mantêm os créditos.
**Nossa leitura** (não é fato): a alínea b, ao citar o § 3º do art. 9º, alcança as mesmas
instituições de educação e de assistência social do art. 9º, III, contando entre elas as de saúde;
os partidos e sindicatos, que também estão no inciso III do art. 9º, não entram, porque a alínea
não os nomeia. -/
def mantemCreditosPlp45 : Imune → Bool
  | .exportacao => true
  | .livrosOuRadiodifusao => true
  | .assistencialReligiosa => true
  | .educacaoAssistencia => true
  | _ => false

/-- O crédito perdido pela regra do art. 51 com a mudança feita pelo PLP 45/2026. -/
def anuladoPlp45 (tipo : Imune) (credito imunes total : Rat) : Rat :=
  anuladoCom mantemCreditosPlp45 tipo credito imunes total

def custoCompraPlp45 (tipo : Imune) (t preco imunes total : Rat) : Rat :=
  custoCompraCom mantemCreditosPlp45 tipo t preco imunes total

/-- Com IBS e CBS de 28% (número de exemplo), numa compra de R$ 100 por uma escola ou um hospital
filantrópico que só tem vendas imunes: pela regra anterior, perde os R$ 28 de crédito e a compra
custa R$ 128; com a mudança, recupera os R$ 28 e a compra custa R$ 100. Para a creche mantida por
uma igreja (organização assistencial religiosa), a mesma coisa. -/
theorem plp45_filantropica :
    custoCompra .educacaoAssistencia (28/100) 100 1000 1000 = 128 ∧
    custoCompraPlp45 .educacaoAssistencia (28/100) 100 1000 1000 = 100 ∧
    custoCompra .assistencialReligiosa (28/100) 100 1000 1000 = 128 ∧
    custoCompraPlp45 .assistencialReligiosa (28/100) 100 1000 1000 = 100 := by
  native_decide

/-- Para o templo, o partido, o sindicato e o governo, nada muda: a compra de R$ 100 continua
custando R$ 128. -/
theorem plp45_fora :
    custoCompraPlp45 .templo (28/100) 100 1000 1000 = 128 ∧
    custoCompraPlp45 .partidoOuSindicato (28/100) 100 1000 1000 = 128 ∧
    custoCompraPlp45 .governo (28/100) 100 1000 1000 = 128 := by
  native_decide

/-- A instituição sem fins lucrativos não perde nenhum crédito, qualquer que seja a parte imune
das vendas. -/
theorem plp45_nada_anulado (credito imunes total : Rat) :
    anuladoPlp45 .educacaoAssistencia credito imunes total = 0 ∧
    anuladoPlp45 .assistencialReligiosa credito imunes total = 0 := by
  simp [anuladoPlp45, anuladoCom, mantemCreditosPlp45]

/-- A mudança só acrescenta exceções: quem já mantinha os créditos pela regra anterior continua
mantendo. -/
theorem plp45_so_acrescenta (tipo : Imune) (h : mantemCreditos tipo = true) :
    mantemCreditosPlp45 tipo = true := by
  cases tipo <;> simp_all [mantemCreditos, mantemCreditosPlp45]
-- @fim

/-- **O crédito perdido no dia `d`:** a regra anterior (`anulado`, art. 51 na redação original da
LC 214) até o início da mudança feita pelo PLP 45/2026; dali em diante, a do PLP. -/
def anuladoNoDia (d : Vigencia.Data) (tipo : Imune) (credito imunes total : Rat) : Rat :=
  Vigencia.desde inicioPlp45 d (anuladoPlp45 tipo credito imunes total) (anulado tipo credito imunes total)

/-- Antes do início da mudança feita pelo PLP 45/2026, vale a regra anterior. -/
theorem plp45_antes (d : Vigencia.Data) (tipo : Imune) (credito imunes total : Rat)
    (h : Vigencia.antesDe inicioPlp45 d = true) :
    anuladoNoDia d tipo credito imunes total = anulado tipo credito imunes total :=
  Vigencia.desde_antesDe _ _ _ _ h

end Reforma
