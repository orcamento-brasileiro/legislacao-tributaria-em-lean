import Legislacao.Vigencia

/-!
# Imposto de importação: o empilhamento e as compras pela internet

Textos lidos em 15/12/2026:

- Decreto-Lei 37/1966, art. 2º, II (Planalto): a base do imposto de importação (II) com alíquota
  "ad valorem" é "o valor aduaneiro apurado segundo as normas do art. 7º do GATT".
- Regulamento Aduaneiro (Decreto 6.759/2009, Planalto): art. 75 (a mesma base); art. 77 (entram no
  valor aduaneiro o frete e o seguro até o porto ou aeroporto de chegada); art. 239 (a base do IPI
  na importação é o valor aduaneiro "acrescido do montante desse imposto", o II).
- Lei 10.865/2004 (Planalto): art. 7º, I (PIS/Cofins-Importação sobre o valor aduaneiro); art. 8º,
  I (2,1% e 9,65%); § 21-A (o adicional de Cofins de alguns produtos é 0,6% em 2026); art. 9º, II,
  "b" e "c" (remessas para pessoa física e o regime simplificado não pagam PIS/Cofins).
- Lei Complementar 87/1996 (Lei Kandir), art. 13, V (a base do ICMS na importação soma mercadoria,
  II, IPI, IOF e "quaisquer outros impostos, taxas, contribuições e despesas aduaneiras") e § 1º, I
  (o próprio ICMS entra na base). Constituição, art. 155, § 2º, XII, "i": o imposto integra a base
  "também na importação".
- Decreto-Lei 1.804/1980, compilado (Planalto), com a Lei 14.902/2024, a Lei 15.071/2024 e a
  Lei 15.502/2026 (conversão da MP 1.357/2026): o regime de tributação simplificada (RTS) das
  remessas até US$ 3.000; § 1º (isenção de IPI); § 2º-A (tabela da lei: 20% até US$ 50; 60% menos
  US$ 20 acima); § 2º-B, II (o ministro da Fazenda pode baixar para zero até US$ 50 e para 30% até
  US$ 3.000); § 2º-F (pode limitar quantidade e combater o fracionamento).
- Portaria MF 156/1999, com a redação da Portaria MF 1.342, de 12/05/2026 (texto multivigente na
  base de normas da Receita Federal): art. 1º (fora do programa: 60% sem desconto), art. 1º, § 4º
  (frete e seguro contam para a faixa), art. 1º-B, § 2º (no Programa Remessa Conforme, para pessoa
  física: zero até US$ 50; 60% menos US$ 30 de US$ 50,01 a US$ 3.000), art. 2º (base: preço mais
  frete e seguro).
- Convênio ICMS 81/2023 (CONFAZ), com o Convênio 135/2024: nas remessas do RTS, os estados podem
  cobrar ICMS com carga "equivalente a 17% ... ou a 20%".
- Constituição, art. 150, § 1º, e art. 153, § 1º.

**O governo muda a alíquota do II por decreto ou portaria.** A Constituição deixa o Poder
Executivo alterar a alíquota do imposto de importação "atendidas as condições e os limites
estabelecidos em lei" (art. 153, § 1º), e o II não precisa esperar o ano seguinte nem 90 dias
(art. 150, § 1º: as duas esperas "não se aplicam" ao art. 153, I). Foi o que aconteceu em
12/05/2026: uma portaria publicada à noite valeu no mesmo dia.

Valores das remessas em dólar (`u`), já com frete e seguro, porque a portaria calcula o II em
dólar. O ICMS é proporcional, então as contas em dólar valem para qualquer câmbio.
Valores da importação comum em reais (`v`, o valor aduaneiro).
-/

namespace Importacao

/-! ## 1. O ICMS "por dentro" -/

/-- ICMS por dentro: sobre um valor `x` ainda sem ICMS, o imposto é `t × x / (1 − t)`, porque a
alíquota `t` vale sobre o preço que já contém o próprio ICMS. -/
def icmsPorDentro (t x : Rat) : Rat := t * x / (1 - t)

/-- O preço com o ICMS dentro. -/
def precoComIcms (t x : Rat) : Rat := x / (1 - t)

theorem preco_e_valor_mais_icms (t x : Rat) (h : t < 1) :
    x + icmsPorDentro t x = precoComIcms t x := by
  simp only [icmsPorDentro, precoComIcms]; grind

/-- A alíquota "nominal" `t` é a parte do preço final que vai para o ICMS. -/
theorem icms_e_t_do_preco_final (t x : Rat) :
    icmsPorDentro t x = t * precoComIcms t x := by
  simp only [icmsPorDentro, precoComIcms]; grind

/-- **O ICMS por dentro pesa mais do que a alíquota escrita.** Sobre o valor sem ICMS, o imposto é
sempre maior que `t × x` (para qualquer alíquota entre 0 e 100% e valor positivo). -/
theorem por_dentro_pesa_mais (t x : Rat) (h0 : 0 < t) (h1 : t < 1) (hx : 0 < x) :
    t * x < icmsPorDentro t x := by
  have hb : 0 < precoComIcms t x := by
    simp only [precoComIcms, Rat.div_def]
    exact Rat.mul_pos hx (Rat.inv_pos.mpr (by grind))
  have hsoma := preco_e_valor_mais_icms t x h1
  have heq := icms_e_t_do_preco_final t x
  have : 0 < t * (t * precoComIcms t x) := Rat.mul_pos h0 (Rat.mul_pos h0 hb)
  rw [heq]
  generalize precoComIcms t x = P at *
  have hx' : x = P - t * P := by grind
  subst hx'; grind

/-- Quanto vira cada alíquota: 17% por dentro são 20,48% sobre o valor sem ICMS (17/83); 18% são
21,95% (9/41); 20% são exatamente 25%. -/
theorem aliquotas_efetivas :
    icmsPorDentro (17/100) 100 = 1700/83 ∧ icmsPorDentro (18/100) 100 = 900/41 ∧
      icmsPorDentro (20/100) 100 = 25 := by
  native_decide

/-! ## 2. Importação comum: um imposto em cima do outro -/

/-- Alíquotas de uma importação comum (em fração: 20% é `20/100`). -/
structure Aliquotas where
  ii : Rat
  ipi : Rat
  pis : Rat
  cofins : Rat
  icms : Rat

/-- Lei 10.865, art. 8º, I: as alíquotas gerais. -/
def pisGeral : Rat := 21/1000
def cofinsGeral : Rat := 965/10000
/-- Lei 10.865, art. 8º, § 21-A, II: o adicional de Cofins de 2026, só para os produtos da lista
do § 21 (roupas, calçados, couro, carnes e outros). -/
def cofinsAdicional2026 : Rat := 6/1000

/-- DL 37, art. 2º, II: II sobre o valor aduaneiro `v`. -/
def ii (a : Aliquotas) (v : Rat) : Rat := a.ii * v
/-- RA, art. 239: IPI sobre o valor aduaneiro mais o II. -/
def ipi (a : Aliquotas) (v : Rat) : Rat := a.ipi * (v + ii a v)
/-- Lei 10.865, art. 7º, I: PIS e Cofins sobre o valor aduaneiro (sem ICMS nem as próprias). -/
def pis (a : Aliquotas) (v : Rat) : Rat := a.pis * v
def cofins (a : Aliquotas) (v : Rat) : Rat := a.cofins * v

/-- LC 87, art. 13, V: tudo o que entra na base do ICMS antes do próprio ICMS. `d` são as
"despesas aduaneiras" (taxa do Siscomex, AFRMM do frete por navio etc.). -/
def antesDoIcms (a : Aliquotas) (v d : Rat) : Rat :=
  v + ii a v + ipi a v + pis a v + cofins a v + d

def icms (a : Aliquotas) (v d : Rat) : Rat := icmsPorDentro a.icms (antesDoIcms a v d)

def tributos (a : Aliquotas) (v d : Rat) : Rat :=
  ii a v + ipi a v + pis a v + cofins a v + icms a v d

/-- O custo de pôr a mercadoria no país: valor, despesas e tributos. -/
def custoFinal (a : Aliquotas) (v d : Rat) : Rat := v + d + tributos a v d

/-- **O custo final é exatamente a base do ICMS**: tudo, dividido por (1 − ICMS). -/
theorem custo_e_a_base_do_icms (a : Aliquotas) (v d : Rat) (h : a.icms < 1) :
    custoFinal a v d = precoComIcms a.icms (antesDoIcms a v d) := by
  simp only [custoFinal, tributos, icms, icmsPorDentro, precoComIcms, antesDoIcms]; grind

/-- **Imposto sobre imposto (IPI).** O IPI da importação é o IPI sobre o valor mais o IPI sobre o
II: `ipi × ii × v` é IPI cobrado sobre imposto. -/
theorem ipi_sobre_ii (a : Aliquotas) (v : Rat) :
    ipi a v = a.ipi * v + a.ipi * (a.ii * v) := by
  simp only [ipi, ii]; grind

/-- Exemplo de alíquotas (só para a conta; o II e o IPI de verdade dependem do produto na TEC e
na TIPI): II 20%, IPI 10%, PIS e Cofins gerais, ICMS 18%. -/
def exemplo : Aliquotas :=
  { ii := 20/100, ipi := 10/100, pis := pisGeral, cofins := cofinsGeral, icms := 18/100 }

/-- **Quanto R$ 100 viram.** Com o exemplo, um produto de R$ 100 (já com frete e seguro) chega a
R$ 175,30: II R$ 20, IPI R$ 12, PIS R$ 2,10, Cofins R$ 9,65 e ICMS R$ 31,55 (o ICMS é o maior
de todos). Os tributos somam R$ 75,30, que são 43% do custo final. -/
theorem quanto_100_viram :
    ii exemplo 100 = 20 ∧ ipi exemplo 100 = 12 ∧ pis exemplo 100 = 21/10 ∧
      cofins exemplo 100 = 193/20 ∧ icms exemplo 100 0 = 5175/164 ∧
      custoFinal exemplo 100 0 = 14375/82 ∧ tributos exemplo 100 0 = 6175/82 := by
  native_decide

/-- A soma das alíquotas escritas (20 + 10 + 2,1 + 9,65 + 18 = 59,75%) dá R$ 59,75, mas a carga
de verdade é R$ 75,30: R$ 15,55 a mais, por causa do IPI sobre o II e do ICMS sobre tudo. -/
theorem soma_das_aliquotas_engana :
    tributos exemplo 100 0 - (20 + 10 + 21/10 + 965/100 + 18) = 6175/82 - 5975/100 ∧
      (15 : Rat) < tributos exemplo 100 0 - 5975/100 := by
  native_decide

/-! ## 3. Compras pela internet: o regime de tributação simplificada (RTS) -/

/-- Teto do regime: US$ 3.000 por remessa (DL 1.804, § 2º; Portaria 156, art. 1º). -/
def limiteRts : Rat := 3000

/-- **Regra atual** (Portaria 156, art. 1º-B, § 2º, redação de 12/05/2026), para pessoa física que
compra de empresa do Programa Remessa Conforme: zero até US$ 50; de US$ 50,01 a US$ 3.000, 60%
menos US$ 30. `u` é o valor com frete e seguro (art. 1º, § 4º). -/
def iiConforme (u : Rat) : Rat := if u ≤ 50 then 0 else 60/100 * u - 30

/-- Regra anterior (Portaria 1.086/2024, a mesma tabela do § 2º-A do DL 1.804): 20% até US$ 50;
60% menos US$ 20 acima. Valeu até 11/05/2026. -/
def iiConforme2024 (u : Rat) : Rat := if u ≤ 50 then 20/100 * u else 60/100 * u - 20

/-- Fora do programa (Portaria 156, art. 1º, caput): 60% "sem direito a parcela a reduzir". -/
def iiForaDoPrograma (u : Rat) : Rat := 60/100 * u

/-- O que a pessoa paga por uma remessa: valor, II e ICMS por dentro sobre os dois. Sem IPI
(DL 1.804, art. 1º, § 1º) e sem PIS/Cofins (Lei 10.865, art. 9º, II, "b" e "c"). -/
def totalRemessa (t : Rat) (regra : Rat → Rat) (u : Rat) : Rat := precoComIcms t (u + regra u)

/-- **A tabela é uma alíquota marginal.** "60% menos US$ 30" é o mesmo que 60% só sobre o que
passa de US$ 50. -/
theorem ii_e_60_do_que_passa_de_50 (u : Rat) : iiConforme u = 60/100 * max 0 (u - 50) := by
  simp only [iiConforme]; split <;> grind

/-- **Não há degrau em US$ 50.** Um dólar a mais nunca custa mais de 60 centavos de II, e o II
nunca cai quando o valor sobe. -/
theorem sem_degrau_em_50 (u w : Rat) (h : u ≤ w) :
    iiConforme u ≤ iiConforme w ∧ iiConforme w - iiConforme u ≤ 60/100 * (w - u) := by
  simp only [iiConforme]; repeat' split
  all_goals grind

/-- A regra de 2024 também não tinha degrau: 20% de US$ 50 são US$ 10, e 60% de US$ 50 menos
US$ 20 também. -/
theorem regra2024_sem_degrau (u w : Rat) (h : u ≤ w) :
    iiConforme2024 u ≤ iiConforme2024 w ∧ iiConforme2024 w - iiConforme2024 u ≤ 60/100 * (w - u) := by
  simp only [iiConforme2024]; repeat' split
  all_goals grind

/-- Nem o preço final tem degrau: com ICMS de 17%, cada dólar a mais custa no máximo
US$ 1,93 no total (1,6 / 0,83). -/
theorem total_sem_degrau_17 (u w : Rat) (h : u ≤ w) :
    totalRemessa (17/100) iiConforme w - totalRemessa (17/100) iiConforme u ≤
      160/83 * (w - u) := by
  have := (sem_degrau_em_50 u w h).2
  simp only [totalRemessa, precoComIcms]; grind

/-- **A mudança de maio de 2026 só baixou o imposto:** tirou 20% até US$ 50 e US$ 10 acima. -/
theorem nova_regra_mais_barata (u : Rat) :
    iiConforme2024 u - iiConforme u = (if u ≤ 50 then 20/100 * u else 10) := by
  simp only [iiConforme2024, iiConforme]; split <;> grind

/-- A alíquota efetiva sobe com o valor e nunca chega a 60%: em US$ 100 é 30%; em US$ 3.000,
59%. -/
theorem efetiva_abaixo_de_60 (u : Rat) (h : 0 < u) : iiConforme u < 60/100 * u := by
  simp only [iiConforme]; split <;> grind

theorem efetiva_exemplos : iiConforme 100 = 30 ∧ iiConforme 3000 = 59/100 * 3000 := by
  native_decide

/-- **Quanto US$ 100 viram**, com ICMS de 17% e de 20% (os dois do Convênio 81):
- até US$ 50 no programa: US$ 50 viram US$ 60,24 (17%) ou US$ 62,50 (20%); só ICMS;
- US$ 100 no programa: US$ 156,63 (17%) ou US$ 162,50 (20%);
- US$ 100 fora do programa: US$ 192,77 (17%) ou US$ 200 (20%). -/
theorem quanto_viram :
    totalRemessa (17/100) iiConforme 50 = 5000/83 ∧ totalRemessa (20/100) iiConforme 50 = 125/2 ∧
      totalRemessa (17/100) iiConforme 100 = 13000/83 ∧
      totalRemessa (20/100) iiConforme 100 = 325/2 ∧
      totalRemessa (17/100) iiForaDoPrograma 100 = 16000/83 ∧
      totalRemessa (20/100) iiForaDoPrograma 100 = 200 := by
  native_decide

/-- O degrau que existe é outro: estar ou não no programa. Até US$ 50, quem compra fora paga 60% de
II e quem compra dentro, zero. Acima, a diferença é sempre US$ 30. -/
theorem degrau_do_programa (u : Rat) :
    iiForaDoPrograma u - iiConforme u = (if u ≤ 50 then 60/100 * u else 30) := by
  simp only [iiForaDoPrograma, iiConforme]; split <;> grind

/-- O frete conta para a faixa (art. 1º, § 4º): um produto de US$ 45 com US$ 6 de frete passa de
US$ 50 e paga US$ 0,60 de II. Sem degrau, o efeito é pequeno. -/
theorem frete_conta : iiConforme (45 + 6) = 6/10 := by native_decide

/-- **Por que a lei proíbe dividir a compra.** Uma compra entre US$ 50 e US$ 100 paga
`60% × u − 30` de II; dividida em duas metades, cada uma até US$ 50, não paga nada. O DL 37,
art. 105, XVI, manda aplicar a pena de perdimento a remessa "fracionada ... visando a elidir" os
tributos, e o DL 1.804, § 2º-F, deixa o governo criar limites contra isso. -/
theorem fracionar_tira_o_ii (u : Rat) (h1 : 50 < u) (h2 : u ≤ 100) :
    iiConforme (u / 2) + iiConforme (u / 2) = 0 ∧ 0 < iiConforme u := by
  simp only [iiConforme]; repeat' split
  all_goals grind

/-- O ICMS por dentro também pesa nas remessas: até US$ 50, a carga é 20,48% ou 25% do preço do
produto, não 17% ou 20%. -/
theorem remessa_ate_50_so_icms (u : Rat) (h : u ≤ 50) :
    totalRemessa (20/100) iiConforme u = u + 25/100 * u := by
  simp only [totalRemessa, iiConforme, precoComIcms]; split <;> grind

/-! ## PL 5.742/2026: importação para a Copa do Mundo Feminina da FIFA 2027

Mudança feita pelo PL 5.742/2026 (medidas tributárias e aduaneiras da Copa do Mundo Feminina da
FIFA 2027). Texto lido em 16/12/2026: o autógrafo da Câmara, enviado ao Senado em 15/12/2026
(https://www.camara.leg.br/proposicoesWeb/prop_mostrarintegra?codteor=3216428). O que muda:

- art. 4º, caput: "isenção dos tributos federais incidentes sobre a importação" de "alimentos,
  suprimentos médicos, inclusive produtos farmacêuticos, combustíveis e materiais de escritório"
  (I), "troféus, medalhas, placas" e outros objetos comemorativos (II), "materiais promocionais"
  (III), bens "em quantidades normalmente consumidos em atividades esportivas da mesma magnitude"
  (IV) e "outros bens não duráveis", de vida útil "de até 1 (um) ano" (V), "destinados à
  organização ou à realização dos eventos oficiais";
- art. 4º, § 1º: a isenção abrange IPI, II, PIS/Pasep-Importação, Cofins-Importação, as taxas do
  Siscomex e do Mercante, o AFRMM e a CIDE dos combustíveis;
- art. 4º, § 2º: vale para as importações da FIFA e suas subsidiárias, da entidade de entrega, das
  confederações, das associações-membros da FIFA, da associação anfitriã (a CBF), da emissora fonte,
  dos prestadores de serviços e das contratadas da FIFA;
- art. 4º, § 4º: vale também para bens duráveis de valor unitário "igual ou inferior a US$
  2.200,00";
- art. 24: os incentivos "produzirão efeitos" até 30/6/2028 para confederações e associações-membros
  (I); até 31/12/2028 para a emissora fonte, os prestadores de serviços e as contratadas (II); até
  31/12/2029 para a FIFA, a entidade de entrega, as subsidiárias e a CBF (III).

O ICMS é estadual e o PL 5.742/2026 não trata dele. Os bens duráveis de valor maior entram em
admissão temporária, com os tributos suspensos (art. 5º), o que fica fora desta conta.
Começa na data da publicação (art. 30): `inicioPl5742`. -/

def situacaoPl5742 : String := "Lei nº 15.621 de 29/12/2026, publicada em 30/12/2026" -- @situacao pl-5742-2026
/-- Art. 30: vale na data da publicação. -/
def inicioPl5742 : Option Vigencia.Data := some ⟨2026, 12, 30⟩ -- @publicacao pl-5742-2026

-- @dispositivos pl-5742-2026: art4 art4.§1 art4.§2 art4.§4 art24 art24.I art24.II art24.III
/-- Quem importa, na lista do art. 4º, § 2º, agrupado pelos prazos do art. 24. -/
inductive ImportadorCopa where
  /-- Art. 24, III: a FIFA, a entidade de entrega, as subsidiárias da FIFA e a associação anfitriã. -/
  | fifaOuCbf
  /-- Art. 24, II: a emissora fonte, os prestadores de serviços e as contratadas da FIFA. -/
  | emissoraPrestadorOuContratada
  /-- Art. 24, I: as confederações e as associações-membros da FIFA (as seleções estrangeiras). -/
  | confederacaoOuSelecao
  deriving DecidableEq, Repr

/-- Art. 24: o último dia em que a isenção produz efeitos, para cada importador. -/
def fimPl5742 : ImportadorCopa → Vigencia.Data
  | .fifaOuCbf => ⟨2029, 12, 31⟩
  | .emissoraPrestadorOuContratada => ⟨2028, 12, 31⟩
  | .confederacaoOuSelecao => ⟨2028, 6, 30⟩

/-- **Nossa leitura** (não é fato) do art. 4º com o art. 24: a importação no dia `d` é isenta
quando quem importa está na lista do § 2º (`some i`), o bem é de um dos tipos do art. 4º (I a V, ou
durável até US$ 2.200, § 4º) e vai para os eventos oficiais (`bemDaCopa`), e o dia não passou do
prazo do art. 24 para aquele importador. -/
def isentaPl5742 (imp : Option ImportadorCopa) (bemDaCopa : Bool) (d : Vigencia.Data) : Bool :=
  match imp with
  | none => false
  | some i => bemDaCopa && Vigencia.ateh d (fimPl5742 i)

/-- Art. 4º, § 1º, I a IV: II, IPI, PIS e Cofins da importação ficam zero. O ICMS fica como está. -/
def aliquotasPl5742 (a : Aliquotas) : Aliquotas := { a with ii := 0, ipi := 0, pis := 0, cofins := 0 }

/-- Os tributos da importação com a mudança feita pelo PL 5.742/2026. As taxas do Siscomex e do
Mercante e o AFRMM também ficam isentos (§ 1º, V a VII): numa importação isenta, `desp` deve ter só
as outras despesas aduaneiras. -/
def tributosPl5742 (imp : Option ImportadorCopa) (bemDaCopa : Bool) (d : Vigencia.Data)
    (a : Aliquotas) (v desp : Rat) : Rat :=
  if isentaPl5742 imp bemDaCopa d then tributos (aliquotasPl5742 a) v desp else tributos a v desp

/-- **De cada R$ 100 importados para a Copa**, com as alíquotas do exemplo (II 20%, IPI 10%, ICMS
18%): pela regra anterior, R$ 75,30 de tributos; com a isenção, só o ICMS, R$ 21,95 (18% por
dentro sobre R$ 100). -/
theorem pl5742_de_cada_100 :
    tributos exemplo 100 0 = 6175 / 82 ∧
      tributosPl5742 (some .fifaOuCbf) true ⟨2027, 7, 1⟩ exemplo 100 0 = 900 / 41 := by
  native_decide

/-- Os prazos do art. 24: uma seleção estrangeira importa com isenção até 30/6/2028, não em
1º/7/2028; uma contratada da FIFA, até 31/12/2028; a FIFA e a CBF, até 31/12/2029, não em
1º/1/2030. -/
theorem pl5742_prazos :
    isentaPl5742 (some .confederacaoOuSelecao) true ⟨2028, 6, 30⟩ = true ∧
      isentaPl5742 (some .confederacaoOuSelecao) true ⟨2028, 7, 1⟩ = false ∧
      isentaPl5742 (some .emissoraPrestadorOuContratada) true ⟨2028, 12, 31⟩ = true ∧
      isentaPl5742 (some .emissoraPrestadorOuContratada) true ⟨2029, 1, 1⟩ = false ∧
      isentaPl5742 (some .fifaOuCbf) true ⟨2029, 12, 31⟩ = true ∧
      isentaPl5742 (some .fifaOuCbf) true ⟨2030, 1, 1⟩ = false := by
  native_decide

/-- Quem não está na lista do § 2º, ou um bem fora dos tipos do art. 4º, paga como antes. -/
theorem pl5742_fora_da_lista (b : Bool) (d : Vigencia.Data) (i : ImportadorCopa) (a : Aliquotas)
    (v desp : Rat) :
    tributosPl5742 none b d a v desp = tributos a v desp ∧
      tributosPl5742 (some i) false d a v desp = tributos a v desp := by
  simp [tributosPl5742, isentaPl5742]

/-- Na importação isenta, sobra só o ICMS, calculado sobre o valor e as despesas. -/
theorem pl5742_so_icms (a : Aliquotas) (v desp : Rat) :
    tributos (aliquotasPl5742 a) v desp = icmsPorDentro a.icms (v + desp) := by
  simp [tributos, icms, antesDoIcms, ii, ipi, pis, cofins, aliquotasPl5742, Rat.zero_add,
    Rat.add_zero]
-- @fim

/-- **Os tributos federais e o ICMS de uma importação no dia `d`:** a regra anterior (`tributos`)
até o início da mudança feita pelo PL 5.742/2026; dali em diante, a do PL (`tributosPl5742`). -/
def tributosNoDia (imp : Option ImportadorCopa) (bemDaCopa : Bool) (d : Vigencia.Data)
    (a : Aliquotas) (v desp : Rat) : Rat :=
  Vigencia.desde inicioPl5742 d (tributosPl5742 imp bemDaCopa d a v desp) (tributos a v desp)

/-- Antes do início da mudança feita pelo PL 5.742/2026, vale a regra anterior, para qualquer
importador. -/
theorem pl5742_antes (imp : Option ImportadorCopa) (b : Bool) (d : Vigencia.Data) (a : Aliquotas)
    (v desp : Rat) (h : Vigencia.antesDe inicioPl5742 d = true) :
    tributosNoDia imp b d a v desp = tributos a v desp :=
  Vigencia.desde_antesDe _ _ _ _ h

end Importacao
