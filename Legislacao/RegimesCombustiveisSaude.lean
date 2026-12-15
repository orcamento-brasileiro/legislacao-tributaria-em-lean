import Legislacao.Reforma
import Legislacao.Loterias
import Legislacao.AnexosLc214
import Legislacao.Seletivo

/-!
# Regimes específicos do IBS e da CBS: combustíveis, planos de saúde e loterias

Texto lido em 15/12/2026 na LC 214/2025 compilada do Planalto (já com a LC 227/2026 e a
LC 235/2026), Livro I, Título V:

- Capítulo I, **combustíveis**: arts. 172 a 180;
- Capítulo III, **planos de assistência à saúde**: arts. 234 a 243;
- Capítulo IV, **concursos de prognósticos** (loterias e apostas): arts. 244 a 250;
- Capítulo X, disposições comuns: arts. 300 a 307.

Lidos também, porque esses artigos mandam para eles: art. 47 (crédito; §§ 4º, 5º e 9º), art. 57
(uso ou consumo pessoal; § 1º, II e § 3º, IV, f), art. 127 (profissões com 30%), art. 130
(serviços de saúde), art. 343, 344, 347 e 348 (os anos de teste, 2026 a 2028), art. 473 (compras
do governo) e art. 501 (o novo art. 31-A da Lei Kandir, a queda do ICMS de 2029 a 2032).

Três vozes, sempre separadas:

- **A lei diz**: o texto da LC 214.
- **O órgão diz**: atos do Executivo. Decreto 13.133, de 9/10/2026 (lido em resumo da página do
  Senado); Portaria MF 3.074, de 9/10/2026, e Portaria MF 3.543, de 30/11/2026, com as alíquotas
  da CBS sobre combustíveis (lidas em **cópia de terceiros** do Diário Oficial; não conferidas no
  DOU). MP 1.394, de 25/9/2026, que proibiu as bets (lida em resumo da página do Planalto).
- **Nossa leitura**: interpretação nossa, marcada como tal.

A alíquota de referência ainda não existe. Os exemplos usam 28%, o mesmo número ilustrativo dos
módulos `Reforma` e `AnexosLc214`; os teoremas gerais valem para qualquer alíquota.
-/

namespace RegimesCombustiveisSaude

/-! # Parte 1. Combustíveis (arts. 172 a 180)

**A lei diz:** o IBS e a CBS sobre combustíveis são cobrados **uma vez só** (art. 172), por
**quantidade**, não por preço (art. 173): litros vezes reais por litro. A alíquota é a mesma no
país inteiro e diferente por produto (art. 174, I). Quem paga é quem produz ou importa: refinaria,
usina de etanol e biodiesel, central petroquímica, unidade de gás, formulador e importador
(art. 176). Distribuidora e posto não pagam e não creditam (art. 180). -/

/-- O imposto de uma venda de combustível: quantidade vezes a alíquota por unidade (art. 173,
§ 2º). -/
def imposto (q aliq : Rat) : Rat := q * aliq

/-- Os oito combustíveis que já têm alíquota da CBS publicada (art. 172, I a VIII). Gás natural,
biometano e GNV (IX a XI) ficaram de fora: o § 3º do art. 172 deixa o Comitê Gestor e a União
adiarem esses três. -/
inductive Combustivel where
  | gasolina | etanolAnidro | diesel | biodiesel | glp | etanolHidratado | querosene
  | oleoCombustivel
  deriving DecidableEq, Repr

/-- **O órgão diz:** CBS em reais por litro (por quilo no GLP e no óleo combustível), Portaria MF
3.074, de 9/10/2026, com efeitos a partir de 8/1/2027. Biodiesel sem o da agricultura familiar
(art. 175, § 6º); GLP sem o botijão doméstico de até 13 kg (a portaria não diz por quê). Lida
em cópia de terceiros, não conferida no DOU. -/
def cbsJaneiro2027 : Combustivel → Rat
  | .gasolina => 7925 / 10000
  | .etanolAnidro => 1922 / 10000
  | .diesel => 3515 / 10000
  | .biodiesel => 1480 / 10000
  | .glp => 1677 / 10000
  | .etanolHidratado => 1922 / 10000
  | .querosene => 712 / 10000
  | .oleoCombustivel => 3403 / 10000

/-- **O órgão diz:** a tabela que substituiu a anterior, Portaria MF 3.543, de 30/11/2026, com
efeitos a partir de 1º/3/2027. Lida em cópia de terceiros, não conferida no DOU. -/
def cbsMarco2027 : Combustivel → Rat
  | .gasolina => 8404 / 10000
  | .etanolAnidro => 2097 / 10000
  | .diesel => 3771 / 10000
  | .biodiesel => 1480 / 10000
  | .glp => 1840 / 10000
  | .etanolHidratado => 2097 / 10000
  | .querosene => 826 / 10000
  | .oleoCombustivel => 3590 / 10000

/-- Em março de 2027 a CBS sobe R$ 0,0479 no litro da gasolina e R$ 0,0256 no do diesel; o
biodiesel é o único que não muda. Um tanque de 50 litros de gasolina pura (gasolina A) passa de
R$ 39,63 para R$ 42,02 de CBS. -/
theorem marco_sobe :
    cbsMarco2027 .gasolina - cbsJaneiro2027 .gasolina = 479 / 10000 ∧
    cbsMarco2027 .diesel - cbsJaneiro2027 .diesel = 256 / 10000 ∧
    cbsMarco2027 .biodiesel = cbsJaneiro2027 .biodiesel ∧
    imposto 50 (cbsJaneiro2027 .gasolina) = 39625 / 1000 ∧
    imposto 50 (cbsMarco2027 .gasolina) = 4202 / 100 := by
  native_decide

/-! ## 1.1 O mesmo imposto por litro, a qualquer preço

**Nossa leitura:** como o imposto é por litro, o posto que cobra mais caro não paga mais imposto.
Em proporção do preço, o imposto pesa mais na gasolina barata do que na cara. -/

/-- O peso do imposto no preço: `a` reais de imposto num litro que custa `p`. -/
def pesoNoPreco (a p : Rat) : Rat := a / p

/-- **Geral:** com o mesmo imposto por litro, quanto mais caro o litro, menor o peso do imposto no
preço. -/
theorem mais_caro_pesa_menos (a p1 p2 : Rat) (ha : 0 < a) (h1 : 0 < p1) (h12 : p1 < p2) :
    pesoNoPreco a p2 < pesoNoPreco a p1 := by
  unfold pesoNoPreco
  have h2 : 0 < p2 := by grind
  have hpos : 0 < a / p1 := (Rat.lt_div_iff h1).mpr (by grind)
  have hcanc : a / p1 * p1 = a := Rat.div_mul_cancel (by grind)
  have hlt : a / p1 * p1 < a / p1 * p2 := by
    have := Rat.mul_lt_mul_of_pos_left h12 hpos
    exact this
  exact (Rat.div_lt_iff h2).mpr (by grind)

/-! ## 1.2 A cadeia: só o produtor recolhe

**A lei diz:** quem compra combustível para distribuir, vender ou revender não toma crédito
(art. 180, caput), e também não debita (o imposto incide uma vez só, art. 172). -/

/-- Os elos da cadeia do combustível. -/
inductive Elo where
  | produtor      -- refinaria, usina, importador (art. 176)
  | distribuidora
  | posto
  deriving DecidableEq

/-- O que cada elo recolhe, dada a quantidade `q` e a alíquota `a`. O preço que cada um cobra não
entra na conta. -/
def recolhe (q a : Rat) : Elo → Rat
  | .produtor => q * a
  | _ => 0

/-- Tudo o que o governo arrecada numa cadeia produtor → distribuidora → posto. Os preços `p1`,
`p2` e `p3` são os de cada venda; a função os recebe só para mostrar que não pesam. -/
def arrecadadoMonofasico (q a _p1 _p2 _p3 : Rat) : Rat :=
  recolhe q a .produtor + recolhe q a .distribuidora + recolhe q a .posto

/-- **A margem da distribuidora e do posto não paga imposto.** No regime monofásico, o governo
arrecada a mesma coisa seja qual for o preço na bomba; no regime normal (módulo `Reforma`), cada
real a mais no preço final paga a alíquota. -/
theorem margem_nao_paga (q a t p1 p2 p3 p3' : Rat) :
    arrecadadoMonofasico q a p1 p2 p3 = q * a ∧
    arrecadadoMonofasico q a p1 p2 p3' = arrecadadoMonofasico q a p1 p2 p3 ∧
    Reforma.arrecadado t 0 (Reforma.normais ([p1, p2] ++ [p3'])) -
      Reforma.arrecadado t 0 (Reforma.normais ([p1, p2] ++ [p3])) = t * (p3' - p3) := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [arrecadadoMonofasico, recolhe]; grind
  · simp only [arrecadadoMonofasico, recolhe]
  · rw [Reforma.sem_cascata_desde_o_inicio, Reforma.sem_cascata_desde_o_inicio]; grind

/-! ## 1.3 Quem pode descontar o imposto do combustível

**A lei diz:** a empresa do regime regular que usa o combustível (a transportadora, a fábrica)
credita o imposto que está na nota, sem precisar provar que o produtor pagou (art. 180, § 1º;
art. 47, §§ 4º e 5º). O exportador também credita (art. 180, § 2º). A empresa do Simples não
credita (art. 47, § 9º, I). Combustível do carro que a empresa dá a sócio ou empregado é "uso ou
consumo pessoal" e não credita (art. 57, § 1º, II). -/

inductive Comprador where
  | consumidor
  | empresaRegular
  | empresaSimples
  | usoPessoal
  deriving DecidableEq

def credito (q a : Rat) : Comprador → Rat
  | .empresaRegular => q * a
  | _ => 0

/-- O imposto que fica com quem compra. -/
def custoImposto (c : Comprador) (q a : Rat) : Rat := imposto q a - credito q a c

/-- **Quem paga o imposto do combustível é quem não pode creditar**: consumidor, empresa do
Simples e o carro de uso pessoal pagam tudo; a empresa do regime regular, nada. -/
theorem quem_paga (q a : Rat) :
    custoImposto .empresaRegular q a = 0 ∧
    custoImposto .consumidor q a = q * a ∧
    custoImposto .empresaSimples q a = q * a ∧
    custoImposto .usoPessoal q a = q * a := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [custoImposto, imposto, credito] <;> grind

/-! ## 1.4 O etanol anidro misturado na gasolina (arts. 178 e 179)

A gasolina do posto (gasolina C) é gasolina pura (gasolina A) com etanol anidro. **A lei diz:**
a refinaria (ou importador, formulador, central petroquímica) retém e paga o imposto do etanol
anidro "relativamente ao percentual de biocombustível utilizado na mistura" (art. 178). Se a
distribuidora mistura mais que o obrigatório, paga o imposto do etanol a mais; se mistura menos,
recebe de volta (art. 179, II). -/

/-- O que a refinaria retém por litro de gasolina C: o etanol da mistura obrigatória `m`. -/
def retidoRefinaria (e m : Rat) : Rat := m * e

/-- O acerto da distribuidora que mistura `mr` em vez de `m`: positivo ela paga, negativo ela
recebe (art. 179, II, a e b). -/
def ajusteDistribuidora (e m mr : Rat) : Rat := (mr - m) * e

/-- O imposto num litro de gasolina C: a parte de gasolina A paga a alíquota `gA`; o etanol
anidro, `e`. -/
def impostoGasolinaC (gA e m mr : Rat) : Rat :=
  (1 - mr) * gA + retidoRefinaria e m + ajusteDistribuidora e m mr

/-- **O percentual obrigatório não muda o imposto; só a mistura real conta.** O acerto da
distribuidora fecha a conta: o litro paga a gasolina A que tem e o etanol que tem. -/
theorem so_a_mistura_real_conta (gA e m mr : Rat) :
    impostoGasolinaC gA e m mr = (1 - mr) * gA + mr * e := by
  simp only [impostoGasolinaC, retidoRefinaria, ajusteDistribuidora]; grind

/-- **Mais etanol, menos imposto por litro**, sempre que o etanol anidro pagar menos por litro
que a gasolina A (o que a lei exige: art. 175). -/
theorem mais_etanol_menos_imposto (gA e m m1 m2 : Rat) (he : e < gA) (hm : m1 < m2) :
    impostoGasolinaC gA e m m2 < impostoGasolinaC gA e m m1 := by
  rw [so_a_mistura_real_conta, so_a_mistura_real_conta]
  have h := Rat.mul_lt_mul_of_pos_left he (show 0 < m2 - m1 by grind)
  grind

/-- Mistura de 30% de etanol (a obrigatória hoje, pela Lei 14.993/2024 e o CNPE: **não
conferido**). Com as alíquotas de março de 2027: R$ 0,65119 de CBS por litro de gasolina C,
R$ 32,56 num tanque de 50 litros. O etanol hidratado puro paga R$ 0,2097, menos de um terço. -/
def gasolinaCMarco : Rat :=
  impostoGasolinaC (cbsMarco2027 .gasolina) (cbsMarco2027 .etanolAnidro) (3/10) (3/10)

theorem exemplo_gasolina_c :
    gasolinaCMarco = 65119 / 100000 ∧
    imposto 50 gasolinaCMarco = 325595 / 10000 ∧
    cbsMarco2027 .etanolHidratado * 3 < gasolinaCMarco := by
  native_decide

/-- Com R$ 0,65119 por litro, o imposto é mais de 10,8% do preço num posto que vende a R$ 6 e
menos de 9,4% num que vende a R$ 7 (preços ilustrativos). -/
theorem peso_seis_e_sete :
    pesoNoPreco gasolinaCMarco 6 > 108 / 1000 ∧ pesoNoPreco gasolinaCMarco 7 < 94 / 1000 := by
  native_decide

/-! ## 1.5 O piso e o teto dos biocombustíveis (art. 175)

**A lei diz:** biocombustível paga menos que o fóssil (caput); a alíquota dele fica entre 40% e
90% "das alíquotas incidentes sobre os respectivos combustíveis fósseis comparados" (§ 1º),
considerando "a equivalência energética, os preços de mercado e as unidades de medida" (§ 2º, I).
A lei não diz se a comparação dos 40% a 90% é por litro ou por energia. -/

/-- A faixa do § 1º, comparando alíquota com alíquota. -/
def naFaixa (bio fossil : Rat) : Bool := decide (4/10 * fossil ≤ bio ∧ bio ≤ 9/10 * fossil)

/-- **Por litro, a tabela de março fica abaixo do piso de 40%:** o etanol paga 25% da gasolina A
e o biodiesel 39,2% do diesel. Em janeiro o biodiesel estava dentro (42,1%); a revisão subiu o
diesel e não mexeu no biodiesel. -/
theorem por_litro_abaixo_do_piso :
    naFaixa (cbsJaneiro2027 .biodiesel) (cbsJaneiro2027 .diesel) = true ∧
    naFaixa (cbsMarco2027 .biodiesel) (cbsMarco2027 .diesel) = false ∧
    naFaixa (cbsMarco2027 .etanolHidratado) (cbsMarco2027 .gasolina) = false ∧
    naFaixa (cbsJaneiro2027 .etanolHidratado) (cbsJaneiro2027 .gasolina) = false ∧
    naFaixa (cbsMarco2027 .etanolHidratado) gasolinaCMarco = false := by
  native_decide

/-- A faixa por energia: `k` é quanto um litro do biocombustível vale, em energia, de um litro do
fóssil. A alíquota do bio por "litro equivalente" é `bio / k`. -/
def naFaixaEnergia (k bio fossil : Rat) : Bool := naFaixa (bio / k) fossil

/-- **Nossa leitura: a tabela de março só cumpre o piso se a comparação for por energia, e com
estes limites.** O etanol hidratado cumpre contra a gasolina A só se um litro dele valer no máximo
62% de um litro de gasolina A; contra a gasolina C, no máximo 80%. O biodiesel cumpre só se um
litro valer no máximo 98% de um de diesel. Não conferimos os fatores de energia que a metodologia
(Portaria Conjunta MF/CGIBS 14/2026, não lida) usou. -/
theorem piso_por_energia :
    naFaixaEnergia (62/100) (cbsMarco2027 .etanolHidratado) (cbsMarco2027 .gasolina) = true ∧
    naFaixaEnergia (63/100) (cbsMarco2027 .etanolHidratado) (cbsMarco2027 .gasolina) = false ∧
    naFaixaEnergia (80/100) (cbsMarco2027 .etanolHidratado) gasolinaCMarco = true ∧
    naFaixaEnergia (81/100) (cbsMarco2027 .etanolHidratado) gasolinaCMarco = false ∧
    naFaixaEnergia (98/100) (cbsMarco2027 .biodiesel) (cbsMarco2027 .diesel) = true ∧
    naFaixaEnergia (99/100) (cbsMarco2027 .biodiesel) (cbsMarco2027 .diesel) = false := by
  native_decide

/-- **Nossa leitura: o teto de 90% por litro não garante que o bio pague menos.** Se o bio paga
uma fração `p` da alíquota do fóssil por litro, e um litro dele rende só `k` de um litro do
fóssil, com `k < p` ele paga mais imposto pela mesma energia (pelo mesmo quilômetro) que o
fóssil. Só o caput (e o § 2º, I) impedem isso; o § 1º sozinho não. -/
theorem teto_por_litro_nao_basta (f p k : Rat) (hf : 0 < f) (hk0 : 0 < k) (hkp : k < p) :
    f < p * f / k := by
  apply (Rat.lt_div_iff hk0).mpr
  have := Rat.mul_lt_mul_of_pos_left hkp hf
  grind

/-! ## 1.6 A transição: o IBS entra na medida em que o ICMS sai

**A lei diz:** o IBS por litro não pode passar de 10% da carga do ICMS em 2029, 20% em 2030, 30%
em 2031, 40% em 2032 e 100% a partir de 2033 (art. 174, § 4º). O ICMS, inclusive o monofásico
dos combustíveis, cai 10%, 20%, 30% e 40% nesses anos (art. 31-A da Lei Kandir, posto pelo
art. 501 da LC 214). -/

def tetoIbs (ano : Nat) : Rat :=
  if ano < 2029 then 0
  else if ano = 2029 then 1/10
  else if ano = 2030 then 2/10
  else if ano = 2031 then 3/10
  else if ano = 2032 then 4/10
  else 1

/-- **A soma fecha em todos os anos:** a parte do ICMS que sobra (do módulo `Reforma`) mais o teto
do IBS dá 100% da carga antiga. -/
theorem icms_mais_ibs_fecha :
    [2027, 2028, 2029, 2030, 2031, 2032, 2033, 2040].all
      (fun a => Reforma.parteIcms a + tetoIbs a == 1) = true := by
  native_decide

/-- **2027 e 2028: o IBS de teste não pesa no combustível.** A lei cobra 0,1% de IBS sobre o
**valor** (não sobre o litro) do combustível (art. 344, parágrafo único, III) e deixa descontar
esse valor da CBS (art. 347, § 2º). A soma fica igual à CBS por litro, a qualquer preço; só muda
quanto vai para a União e quanto para o IBS. -/
def ibsTeste (valor : Rat) : Rat := valor * (1/1000)

def cbsAPagar (q aCbs valor : Rat) : Rat := imposto q aCbs - ibsTeste valor

theorem teste_nao_soma (q aCbs valor : Rat) :
    ibsTeste valor + cbsAPagar q aCbs valor = imposto q aCbs := by
  simp only [cbsAPagar]; grind

/-- **Quem compra direto do produtor responde pelo imposto que ele não pagou** (art. 177), só
até o que faltou (§ 1º, II), e não responde se pagou com o imposto separado na hora
(split payment, § 1º, I). -/
def responsavelComprador (splitPayment : Bool) (naoPago : Rat) : Rat :=
  if splitPayment then 0 else naoPago

theorem split_livra_o_comprador (n : Rat) :
    responsavelComprador true n = 0 ∧ responsavelComprador false n = n := by
  simp [responsavelComprador]

/-! # Parte 2. Planos de saúde (arts. 234 a 243)

**A lei diz:** a operadora paga sobre a diferença entre o que recebe e o que paga de assistência
(art. 235): entram as mensalidades recebidas e os rendimentos das reservas; saem as indenizações
(consultas, exames, internações e reembolsos pagos), os cancelamentos, a corretagem e o que vai a
administradoras e outras operadoras. A alíquota é a de referência com redução de 60% (art. 237).
Plano funerário segue as mesmas regras (art. 236). Plano para cachorro e gato: redução de 30%
(art. 243). Quem compra o plano não credita (art. 238), salvo a empresa no caso do parágrafo
único. A apuração é mensal (art. 300). -/

/-- Um mês da operadora (art. 235). -/
structure Mes where
  /-- Mensalidades recebidas (I, a), pelo caixa. -/
  premios : Rat
  /-- Rendimentos das reservas técnicas, quando resgatados (I, b; § 4º). -/
  receitasFinanceiras : Rat
  /-- Assistência paga: rede e reembolsos (II, a; § 1º); corresponsabilidade cedida (§ 2º). -/
  indenizacoes : Rat
  /-- Cancelamentos e devoluções (II, b). -/
  cancelamentos : Rat
  /-- Corretagem (II, c). -/
  intermediacao : Rat
  /-- Taxa de administradora e repasses a outras operadoras (II, d). -/
  administradoras : Rat

def base (m : Mes) : Rat :=
  m.premios + m.receitasFinanceiras - m.indenizacoes - m.cancelamentos - m.intermediacao -
    m.administradoras

/-- Plano de saúde (e funerário): referência menos 60% (art. 237). -/
def aliquotaPlano (t : Rat) : Rat := AnexosLc214.aliquota t .reducao60
/-- Plano de animal doméstico: referência menos 30% (art. 243). -/
def aliquotaPet (t : Rat) : Rat := AnexosLc214.aliquota t .reducao30
/-- Loterias e apostas: a referência cheia (art. 246). -/
def aliquotaAposta (t : Rat) : Rat := AnexosLc214.aliquota t .cheio

/-- **Geral:** com qualquer alíquota de referência positiva, o plano de gente paga menos que o de
cachorro, que paga menos que a loteria. Com 28%: 11,2%, 19,6% e 28%. -/
theorem tres_aliquotas (t : Rat) (ht : 0 < t) :
    aliquotaPlano t < aliquotaPet t ∧ aliquotaPet t < aliquotaAposta t := by
  simp only [aliquotaPlano, aliquotaPet, aliquotaAposta, AnexosLc214.aliquota, AnexosLc214.fator]
  constructor <;> grind

theorem tres_aliquotas_28 :
    aliquotaPlano (28/100) = 112/1000 ∧ aliquotaPet (28/100) = 196/1000 ∧
    aliquotaAposta (28/100) = 28/100 := by
  native_decide

/-- Exemplo (números ilustrativos): R$ 100 de mensalidades e R$ 1 de rendimento; R$ 82 pagos à
rede e R$ 3 de corretagem. A base é R$ 16 e o imposto da operadora, R$ 1,79: 1,8% da
mensalidade. Uma consulta particular de R$ 100 paga R$ 11,20 (Anexo III, art. 130). -/
def mesExemplo : Mes := ⟨100, 1, 82, 0, 3, 0⟩

theorem exemplo_operadora :
    base mesExemplo = 16 ∧ aliquotaPlano (28/100) * base mesExemplo = 1792/1000 ∧
    AnexosLc214.imposto (28/100) .reducao60 100 = 112/10 := by
  native_decide

/-! ## 2.1 A cadeia hospital → operadora

O hospital paga o imposto dele (alíquota `th`) sobre o serviço `h` e cobra da operadora
`h × (1 + th)`. A operadora deduz esse valor inteiro, imposto do hospital incluído (art. 235,
II, a), e não credita nada dele (art. 303). -/

/-- O que o governo arrecada com o hospital e a operadora, para mensalidades `P`. -/
def governoNaCadeia (th tp P h : Rat) : Rat := th * h + tp * (P - h * (1 + th))

/-- **Geral:** a cadeia arrecada a alíquota do plano sobre a mensalidade, mais a diferença das
alíquotas sobre o serviço, menos um "imposto sobre imposto". -/
theorem cadeia_saude (th tp P h : Rat) :
    governoNaCadeia th tp P h = tp * P + (th - tp) * h - tp * th * h := by
  simp only [governoNaCadeia]; grind

/-- **Nossa leitura: com a mesma alíquota no hospital e no plano, a cadeia arrecada um pouco menos
que a alíquota sobre a mensalidade.** A operadora desconta da base o imposto do hospital junto com
o serviço, e o governo deixa de cobrar `t × t × h`. -/
theorem mesma_aliquota (t P h : Rat) : governoNaCadeia t t P h = t * P - t * t * h := by
  rw [cadeia_saude]; grind

/-- Com 11,2% nos dois, mensalidade de R$ 100 e R$ 72 de serviço (R$ 80,06 com o imposto do
hospital): o hospital paga R$ 8,06, a operadora R$ 2,23, juntos R$ 10,30 em vez de R$ 11,20.
**A maior parte do imposto de um plano é o do hospital, não o da operadora.** -/
theorem exemplo_cadeia :
    (112/1000 : Rat) * 72 = 8064/1000 ∧
    (112/1000 : Rat) * (100 - 72 * (1 + 112/1000)) = 2232832/1000000 ∧
    governoNaCadeia (112/1000) (112/1000) 100 72 = 10296832/1000000 := by
  native_decide

/-! ## 2.2 O crédito da empresa que paga o plano dos empregados

**A lei diz:** a empresa do regime regular credita o plano dos empregados e dependentes só se ele
vier de **acordo ou convenção coletiva** (art. 57, § 3º, IV, f). O crédito é o imposto que a
operadora pagou no mês vezes a parte da empresa nas mensalidades da operadora; não vale para a
parte paga pelos empregados (art. 238, parágrafo único). Sem acordo ou convenção, o plano é "uso
ou consumo pessoal" (art. 57, II, c) e não dá crédito. -/

def creditoEmpresa (convencao : Bool) (debitosOperadora premiosEmpresa premiosTotal
    repassado : Rat) : Rat :=
  if convencao then debitosOperadora * ((premiosEmpresa - repassado) / premiosTotal) else 0

/-- **Degrau:** o mesmo plano, ao mesmo preço, dá crédito com convenção coletiva e zero sem ela. -/
theorem sem_convencao_zero (d pe pt r : Rat) : creditoEmpresa false d pe pt r = 0 := by
  simp [creditoEmpresa]

/-- Exemplo: a operadora tem R$ 100 mil de mensalidades e base de R$ 16 mil (o mês do exemplo, mil
vezes); paga R$ 1.792. A empresa paga R$ 1.000 dessas mensalidades e credita **R$ 17,92**. Se os
empregados pagam R$ 200 dos R$ 1.000, credita R$ 14,34. Mas o imposto embutido nos R$ 1.000 é
perto de R$ 103 (a cadeia do exemplo anterior, dez vezes): **a empresa recupera menos de um
quinto**, porque o imposto do hospital não volta. -/
theorem exemplo_credito_empresa :
    creditoEmpresa true 1792 1000 100000 0 = 1792/100 ∧
    creditoEmpresa true 1792 1000 100000 200 = 14336/1000 ∧
    10 * governoNaCadeia (112/1000) (112/1000) 100 72 > 102 ∧
    creditoEmpresa true 1792 1000 100000 0 * 5 < 10 * governoNaCadeia (112/1000) (112/1000) 100 72 := by
  native_decide

/-! ## 2.3 Mês negativo (art. 301)

**A lei diz:** se a base do mês der negativa (mais assistência paga que mensalidade recebida), o
valor negativo é descontado das bases positivas dos meses seguintes, "sem qualquer atualização",
por até 5 anos. Vale para planos, serviços financeiros e loterias. -/

/-- Aplica a compensação mês a mês: `c` é o negativo que vem de antes. Devolve o total tributado
e o negativo que sobrou. Não modela o limite de 5 anos. -/
def compensar : Rat → List Rat → Rat × Rat
  | c, [] => (0, c)
  | c, b :: bs =>
    if c ≤ b then
      let r := compensar 0 bs
      (b - c + r.1, r.2)
    else compensar (c - b) bs

def soma (l : List Rat) : Rat := l.foldr (· + ·) 0

/-- **Geral: o negativo não se perde nem conta duas vezes.** O que foi tributado menos o negativo
que sobrou é a soma das bases dos meses (menos o negativo que veio antes). -/
theorem compensar_fecha (c : Rat) (bs : List Rat) :
    (compensar c bs).1 - (compensar c bs).2 = soma bs - c := by
  induction bs generalizing c with
  | nil => simp [compensar, soma]
  | cons b bs ih =>
    simp only [compensar, soma, List.foldr_cons]
    have h0 := ih 0
    have hc := ih (c - b)
    simp only [soma] at h0 hc
    split <;> grind

/-- **Geral: nenhum mês paga imposto negativo**, e o negativo guardado nunca fica abaixo de zero. -/
theorem compensar_nao_negativo (c : Rat) (hc : 0 ≤ c) (bs : List Rat) :
    0 ≤ (compensar c bs).1 ∧ 0 ≤ (compensar c bs).2 := by
  induction bs generalizing c with
  | nil => simp [compensar]; exact hc
  | cons b bs ih =>
    simp only [compensar]
    split
    · have := ih 0 (by grind); grind
    · exact ih (c - b) (by grind)

/-! # Parte 3. Loterias e apostas (arts. 244 a 250)

**A lei diz:** paga toda loteria, física ou virtual, incluídas as apostas de quota fixa (bets),
sweepstakes, turfe e fantasy sport (art. 244). A base é a receita própria de quem opera: o que se
arrecada menos os prêmios pagos e menos o que a lei manda dar a fundos e entidades (art. 245).
O prêmio não paga IBS e CBS (parágrafo único). A alíquota é a de referência cheia, sem redução
(art. 246). O apostador não credita (art. 247). -/

/-- A base sobre R$ 100 apostados, com a divisão da Lei 13.756/2018 (módulo `Loterias`). -/
def baseLoteria (d : Loterias.Divisao) : Rat :=
  Loterias.soma d - Loterias.parte d "premios" - Loterias.publico d

/-- **A base é a parte da Caixa (ou do operador da raspadinha):** R$ 19,13 de cada R$ 100 na
Mega-Sena e na Loteca, R$ 17,39 na Federal, R$ 18,30 na raspadinha. -/
theorem base_e_a_parte_do_operador :
    baseLoteria Loterias.numerosMp1407 = 1913/100 ∧
    baseLoteria Loterias.loteca = 1913/100 ∧
    baseLoteria Loterias.federal = 1739/100 ∧
    baseLoteria Loterias.lotex = 183/10 := by
  native_decide

/-- **Nossa leitura: a divisão da Mega-Sena fecha em R$ 100 sem linha para o IBS e a CBS.** Com
28%, o imposto seria R$ 5,36 de cada R$ 100 apostados, mais R$ 0,10 de Imposto Seletivo (0,5% da
receita própria, módulo `Seletivo`). Se sair da parte da Caixa, ela cai de R$ 19,13 para
R$ 13,68. A LC 214 não diz de que linha sai. -/
theorem mega_sem_linha_para_o_imposto :
    Loterias.soma Loterias.numerosMp1407 = 100 ∧
    aliquotaAposta (28/100) * baseLoteria Loterias.numerosMp1407 = 53564/10000 ∧
    Seletivo.apostaPct / 100 * baseLoteria Loterias.numerosMp1407 = 9565/100000 ∧
    baseLoteria Loterias.numerosMp1407 - 53564/10000 - 9565/100000 = 1367795/100000 := by
  native_decide

/-- **Nossa leitura: a loteria paga antes o prêmio que ainda vai pagar.** O prêmio só sai da base
quando é pago. Num mês sem ganhador (prêmio acumula), a base é tudo menos os fundos; no mês do
ganhador, fica negativa e espera os meses seguintes (art. 301), sem correção. Três meses da
Mega-Sena com R$ 100 apostados por mês: no 1º o prêmio acumula, no 2º sai o de dois meses
(R$ 83,36), no 3º sai o do mês. No 1º mês tributa R$ 60,81, três vezes mais que os R$ 19,13 do mês "normal"; no fim, R$ 3,42 ainda
esperam desconto. -/
theorem mega_acumulada :
    compensar 0 [100 - 0 - 3919/100, 100 - 8336/100 - 3919/100, 100 - 4168/100 - 3919/100] =
      (6081/100, 342/100) ∧
    soma [100 - 0 - 3919/100, 100 - 8336/100 - 3919/100, 100 - 4168/100 - 3919/100] =
      3 * (1913/100) := by
  native_decide

/-! ## 3.1 As bets

**A lei diz** (LC 214): as bets estão no regime (art. 244). **O órgão diz:** a MP 1.394, de
25/9/2026, proibiu as apostas de quota fixa e revogou a maior parte da Lei 14.790/2023 (art. 29
da MP). O art. 244 continua no texto, sem nada a tributar enquanto a MP valer; se ela cair, a
regra volta a ter objeto. -/

/-- Base da bet: o que se aposta menos os prêmios, menos a fração `d` desse resultado que a lei
mandava a fundos (a "destinação" da Lei 14.790, revogada pela MP 1.394; valor não conferido). -/
def baseBet (apostado premios d : Rat) : Rat := (apostado - premios) * (1 - d)

/-- Exemplo (números ilustrativos): de R$ 100 apostados voltam R$ 90 em prêmio; com 12% de
destinação, a base é R$ 8,80 e o imposto a 28%, R$ 2,46. -/
theorem exemplo_bet :
    baseBet 100 90 (12/100) = 88/10 ∧ aliquotaAposta (28/100) * baseBet 100 90 (12/100) = 2464/1000 := by
  native_decide

/-! ## 3.2 Aposta de estrangeiro (art. 250)

**A lei diz:** a aposta virtual de quem mora fora é exportação e não paga (caput). Mas não é
exportação a aposta feita por quem mora fora "na presença, no território nacional" (§ 2º). -/

def exportado (virtual residenteExterior presenteNoBrasil : Bool) : Bool :=
  virtual && residenteExterior && !presenteNoBrasil

/-- **Degrau:** a mesma pessoa, que mora fora, não paga apostando de casa e paga apostando de
dentro do Brasil. -/
theorem estrangeiro_de_casa_e_daqui :
    exportado true true false = true ∧ exportado true true true = false ∧
    exportado false true false = false := by
  decide

end RegimesCombustiveisSaude
