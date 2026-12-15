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

end Reforma
