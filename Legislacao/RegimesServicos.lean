import Legislacao.Reforma
import Legislacao.Reparticao

/-!
# Regimes específicos do IBS e da CBS: cooperativas, bares, hotéis, transporte, turismo, SAF e missões

Textos lidos em 15/12/2026 (texto compilado do Planalto, sem o que está riscado):

- **LC 214/2025, com as mudanças da LC 227/2026**, Livro I, Título V:
  - Capítulo VI, arts. 271 e 272 (sociedades cooperativas);
  - Capítulo VII, arts. 273 a 291 (bares e restaurantes; hotelaria, parques de diversão e
    temáticos; transporte coletivo de passageiros; agências de turismo);
  - Capítulo VIII, arts. 292 a 296 (Sociedade Anônima do Futebol, SAF);
  - Capítulo IX, arts. 297 a 299 (missões diplomáticas e tratados);
  - Capítulo X, arts. 300 a 307 (disposições comuns aos regimes específicos).
  - Para comparar: arts. 49, 51, 52 e 55 (créditos), 138 (insumos agropecuários), 157 (ônibus e
    metrô urbanos), 253, 260 e 261 (aluguel), 542, LXVII, e 544 (revogação do TEF antigo).
  - No art. 293, § 4º, a cópia "achatada" do texto ainda trazia a redação riscada (1,5% de CBS e
    3% de IBS). Conferido no HTML do Planalto: está riscada; valem 1% e 1% (LC 227/2026).
- **Decreto 12.955/2026 (Regulamento da CBS)**, arts. 391 a 431, no Planalto, com as mudanças do
  Decreto 13.194/2026 que aparecem no texto compilado. É "o órgão diz" (o Executivo). O regulamento
  do IBS (Resolução CGIBS 6/2026) **não foi lido**.
- **Lei 14.193/2021 (Lei da SAF)**, arts. 31 e 32, no Planalto: o TEF antigo (5% nos cinco
  primeiros anos, 4% depois), que a LC 214 revoga a partir de 1º/1/2027 (art. 542, LXVII).

A alíquota de referência do IBS + CBS ainda não existe. Nos exemplos usamos 26,5%, o número do
art. 475, § 11 da LC 214 (gatilho para propor redução), **só como ilustração**.

Três vozes: **a lei diz** (texto da LC), **o órgão diz** (o decreto da CBS), **nossa leitura**
(o que concluímos e pode ser lido de outro jeito).
-/

namespace RegimesServicos

open Reforma (arrecadado)

/-- Alíquota de IBS + CBS só para os exemplos: 26,5% (ilustrativa, não oficial). -/
def tIl : Rat := 265 / 1000

/-! ## 1. Cooperativas (arts. 271 e 272)

**A lei diz:** a cooperativa pode optar por um regime em que é zero a alíquota quando o associado
vende para ela (art. 271, I) e quando ela vende para associado do regime normal (II). O associado
pode passar para a cooperativa os créditos do que comprou (art. 272), o que a regra geral proíbe
(art. 55). A cooperativa agropecuária também vende a zero um bem para o associado pequeno, fora do
regime normal, se anular os créditos dela sobre esse bem (art. 271, § 1º, II). -/

/-- Uma rodada da cooperativa: o associado compra insumo, entrega a produção, a cooperativa vende. -/
structure Rodada where
  /-- O que o associado pagou pelos insumos, sem imposto. -/
  insumo : Rat
  /-- O que a cooperativa paga ao associado pela produção (alíquota zero). -/
  entrega : Rat
  /-- O que a cooperativa vende ao mercado (alíquota cheia). -/
  venda : Rat

/-- O fornecedor do insumo recolhe o imposto normal. -/
def recolheFornecedor (t : Rat) (r : Rodada) : Rat := t * r.insumo

/-- O associado não cobra nada na entrega (alíquota zero) e passa o crédito adiante (art. 272):
não recolhe nem recebe. -/
def recolheAssociado (_t : Rat) (_r : Rodada) : Rat := 0

/-- A cooperativa cobra na venda e desconta o crédito que recebeu do associado. -/
def recolheCooperativa (t : Rat) (r : Rodada) : Rat := t * r.venda - t * r.insumo

/-- **O regime da cooperativa não reduz imposto: muda quem recolhe.** Somando todos, o governo
recebe a alíquota sobre a venda final, como numa cadeia comum. O preço pago ao associado nem
aparece. -/
theorem cooperativa_neutra (t : Rat) (r : Rodada) :
    recolheFornecedor t r + recolheAssociado t r + recolheCooperativa t r = t * r.venda := by
  simp only [recolheFornecedor, recolheAssociado, recolheCooperativa]; grind

/-- O mesmo resultado no modelo de cadeia da reforma: alíquota zero no meio (o associado fica com
o crédito e o recebe de volta, art. 52) também dá a alíquota sobre a venda final. -/
theorem cooperativa_neutra_na_cadeia (t pInsumo pEntrega pVenda : Rat) :
    arrecadado t 0 [⟨.normal, pInsumo⟩, ⟨.zero, pEntrega⟩, ⟨.normal, pVenda⟩] = t * pVenda :=
  Reforma.zero_no_meio t pInsumo pEntrega pVenda

/-- **Cooperativa agropecuária vendendo ao associado pequeno** (art. 271, § 1º, II): alíquota zero
com anulação dos créditos é, na prática, uma isenção. O associado carrega o imposto do que a
cooperativa comprou, mas não o da margem dela. -/
theorem coop_agro_associado_pequeno (t pCompra pVenda : Rat) :
    arrecadado t 0 [⟨.normal, pCompra⟩, ⟨.semImposto, pVenda⟩] = t * pCompra ∧
      arrecadado t 0 [⟨.normal, pCompra⟩, ⟨.normal, pVenda⟩] = t * pVenda := by
  constructor <;> simp [arrecadado, Reforma.pago, Reforma.cobrado, Reforma.tomaCredito] <;> grind

/-- Com números (alíquota ilustrativa de 26,5%): a cooperativa compra uma bomba d'água por
R$ 1.000 e repassa por R$ 1.200 ao pequeno produtor associado. No regime da cooperativa ficam
R$ 265 de imposto no preço; sem ele, R$ 318. -/
theorem exemplo_bomba :
    arrecadado tIl 0 [⟨.normal, 1000⟩, ⟨.semImposto, 1200⟩] = 265 ∧
      arrecadado tIl 0 [⟨.normal, 1000⟩, ⟨.normal, 1200⟩] = 318 := by
  native_decide

/-! ## 2. Bares e restaurantes (arts. 273 a 276)

**A lei diz:** comida e bebida não alcoólica preparadas no local pagam IBS e CBS com 40% de
redução (art. 275). Ficam fora (pagam a alíquota cheia): bebida alcoólica, mesmo preparada no
local; produto comprado pronto e não preparado ali; refeição por contrato para empresa (art. 273,
§ 2º). Saem da base a gorjeta repassada inteira ao empregado, "desde que" não passe de 15% do valor
da comida e bebida, e o que fica com o aplicativo de entrega (art. 274, parágrafo único). Quem
compra a refeição não toma crédito (art. 276). -/

/-- Uma conta de bar ou restaurante. -/
structure Conta where
  /-- Comida e bebida não alcoólica preparadas no local: entram no regime (40% a menos). -/
  noRegime : Rat
  /-- Cerveja, vinho, lata de refrigerante, água comprada pronta: regra geral. -/
  foraDoRegime : Rat
  /-- Gorjeta repassada ao empregado. -/
  gorjeta : Rat
  /-- O que o aplicativo de entrega fica para si e não repassa ao restaurante. -/
  plataforma : Rat

/-- Teto da gorjeta fora da base: 15% de toda a comida e bebida. -/
def tetoGorjeta (c : Conta) : Rat := 15 / 100 * (c.noRegime + c.foraDoRegime)

/-- **Leitura literal** do art. 274, parágrafo único, I, b: a gorjeta só sai da base "desde que"
não passe de 15%. Se passar, ela inteira volta para a base. -/
def baseLiteral (c : Conta) : Rat :=
  c.noRegime + (if c.gorjeta ≤ tetoGorjeta c then 0 else c.gorjeta)

/-- **Outra leitura:** só o pedaço da gorjeta acima de 15% entra na base. -/
def baseSoExcesso (c : Conta) : Rat :=
  c.noRegime + (if c.gorjeta ≤ tetoGorjeta c then 0 else c.gorjeta - tetoGorjeta c)

/-- O IBS + CBS da conta: 60% da alíquota sobre a base do regime, alíquota cheia sobre o resto. O
valor do aplicativo não aparece: não é base do restaurante. -/
def impostoConta (t : Rat) (c : Conta) : Rat :=
  t * (6 / 10) * baseLiteral c + t * c.foraDoRegime

/-- **Uma conta de R$ 100 de comida**: R$ 15,90 de imposto no regime, em vez de R$ 26,50. Se
R$ 20 dos R$ 100 forem cerveja, o imposto sobe para R$ 18,02. -/
theorem conta_de_100 :
    impostoConta tIl ⟨100, 0, 0, 0⟩ = 159 / 10 ∧ tIl * 100 = 265 / 10 ∧
      impostoConta tIl ⟨80, 20, 0, 0⟩ = 1802 / 100 := by
  native_decide

/-- **Degrau na gorjeta (leitura literal).** Numa conta de R$ 100, gorjeta de R$ 15 não paga
nada; gorjeta de R$ 15,01 faz o restaurante pagar imposto sobre os R$ 15,01 inteiros: R$ 2,39 a
mais por um centavo de gorjeta. -/
theorem degrau_da_gorjeta :
    impostoConta tIl ⟨100, 0, 15, 0⟩ = 159 / 10 ∧
      impostoConta tIl ⟨100, 0, 1501 / 100, 0⟩ = 1828659 / 100000 := by
  native_decide

/-- O degrau em geral: com a gorjeta exatamente no teto, qualquer acréscimo `e > 0` põe na base a
gorjeta inteira, não só o acréscimo. -/
theorem degrau_literal_geral (a f p e : Rat) (he : 0 < e) :
    baseLiteral ⟨a, f, 15 / 100 * (a + f) + e, p⟩ - baseLiteral ⟨a, f, 15 / 100 * (a + f), p⟩
      = 15 / 100 * (a + f) + e := by
  simp only [baseLiteral, tetoGorjeta]
  repeat' split
  all_goals grind

/-- Na outra leitura não há degrau: R$ 1 a mais de gorjeta põe no máximo R$ 1 a mais na base. -/
theorem sem_degrau_so_excesso (a f g p h : Rat) (hh : 0 ≤ h) :
    0 ≤ baseSoExcesso ⟨a, f, g + h, p⟩ - baseSoExcesso ⟨a, f, g, p⟩ ∧
      baseSoExcesso ⟨a, f, g + h, p⟩ - baseSoExcesso ⟨a, f, g, p⟩ ≤ h := by
  simp only [baseSoExcesso, tetoGorjeta]
  repeat' split
  all_goals grind

/-- **Entrega por aplicativo:** o cliente paga R$ 100, o aplicativo fica com R$ 27. O restaurante
paga imposto só sobre os R$ 73 que recebe. -/
theorem entrega_por_aplicativo :
    impostoConta tIl ⟨73, 0, 0, 27⟩ = 11607 / 1000 ∧ baseLiteral ⟨73, 0, 0, 27⟩ = 73 := by
  native_decide

/-- O que o aplicativo fica não muda a base do restaurante, qualquer que seja o valor. -/
theorem plataforma_fora_da_base (a f g p q : Rat) :
    baseLiteral ⟨a, f, g, p⟩ = baseLiteral ⟨a, f, g, q⟩ := rfl

/-- **Nossa leitura:** a seção não proíbe o restaurante de creditar o que compra; pelo art. 307
vale a regra geral, e ele credita. Então, venda ao consumidor, a redução chega inteira ao preço,
qualquer que seja a cadeia antes. -/
theorem restaurante_ao_consumidor (t p1 p2 p3 : Rat) :
    arrecadado t 0 [⟨.normal, p1⟩, ⟨.normal, p2⟩, ⟨.reduzida (4 / 10), p3⟩] = t * (6 / 10) * p3 := by
  rw [Reforma.reduzida_no_fim]; grind

/-! ## 3. Hotel, parques e aluguel por temporada (arts. 277 a 283 e 253)

**A lei diz:** hotel, pousada, imóvel mobiliado para hospedagem (art. 278), parque de diversão e
parque temático (art. 279) pagam com 40% de redução (art. 281). O hotel credita o que compra
(art. 282); quem paga a hospedagem não credita (art. 283). A comida do hotel segue a regra dos
restaurantes (art. 280, parágrafo único, LC 227).

O aluguel de imóvel residencial por até 90 dias, por quem é contribuinte, segue as regras do hotel
(art. 253). Por mais tempo, é aluguel comum: 70% de redução (art. 261, parágrafo único) e um
"redutor social" de R$ 600 por mês por imóvel tirado da base (art. 260, corrigido pelo IPCA desde a
publicação; aqui o valor nominal). -/

/-- IBS + CBS de um mês de aluguel residencial de valor `v`, conforme a duração do contrato.
**Nossa leitura:** o aluguel curto, tratado "de acordo com as mesmas regras" do hotel, não tem o
redutor social, que está na seção do aluguel. -/
def impostoMensalAluguel (t : Rat) (dias : Nat) (v : Rat) : Rat :=
  if dias ≤ 90 then t * (6 / 10) * v
  else t * (3 / 10) * (if v ≤ 600 then 0 else v - 600)

/-- **Degrau dos 90 dias.** O mesmo apartamento de R$ 3.000 por mês: alugado por 90 dias paga
R$ 477 por mês; por 91 dias, R$ 190,80. Mais que o dobro por um dia de contrato. -/
theorem degrau_90_dias :
    impostoMensalAluguel tIl 90 3000 = 477 ∧ impostoMensalAluguel tIl 91 3000 = 1908 / 10 := by
  native_decide

/-- Em geral: acima de R$ 600 por mês, o aluguel curto sempre paga pelo menos o dobro do longo. -/
theorem curto_paga_mais_do_dobro (t v : Rat) (ht : 0 < t) (hv : 600 < v) :
    2 * impostoMensalAluguel t 91 v < impostoMensalAluguel t 90 v := by
  simp only [impostoMensalAluguel]
  have h1 : ¬ ((91 : Nat) ≤ 90) := by decide
  have h2 : ((90 : Nat) ≤ 90) := by decide
  simp only [h1, h2, ite_true, ite_false]
  have : ¬ v ≤ 600 := by grind
  simp only [this, ite_false]
  have : 0 < t * 600 := Rat.mul_pos ht (by decide)
  grind

/-! ## 4. Quem compra pode descontar? Uma viagem de trabalho

**A lei diz:** a empresa que paga não credita o imposto da refeição (art. 276) nem da hospedagem
(art. 283), mas credita o da passagem intermunicipal e da aérea regional (art. 284, § 2º) e o da
comissão da agência (art. 290). Todos têm a mesma redução de 40%. -/

/-- Uma compra da empresa: valor, redução da alíquota e se ela pode creditar. -/
structure Compra where
  valor : Rat
  reducao : Rat
  credita : Bool

def impostoCompra (t : Rat) (c : Compra) : Rat := t * (1 - c.reducao) * c.valor

/-- O imposto que fica como custo da empresa: o que ela não pode descontar. -/
def ficaComoCusto (t : Rat) (c : Compra) : Rat := if c.credita then 0 else impostoCompra t c

def somaCusto (t : Rat) : List Compra → Rat
  | [] => 0
  | c :: cs => ficaComoCusto t c + somaCusto t cs

/-- Hotel R$ 1.000, refeições R$ 300, ônibus intermunicipal R$ 200, voo regional R$ 800, comissão
da agência R$ 100. -/
def viagem : List Compra :=
  [⟨1000, 4 / 10, false⟩, ⟨300, 4 / 10, false⟩, ⟨200, 4 / 10, true⟩, ⟨800, 4 / 10, true⟩,
    ⟨100, 4 / 10, true⟩]

/-- **Mesma redução, tratamento oposto.** Dos R$ 381,60 de imposto da viagem, a empresa recupera
os R$ 174,90 do transporte e da agência e fica com os R$ 206,70 do hotel e das refeições. -/
theorem viagem_de_trabalho :
    somaCusto tIl viagem = 20670 / 100 ∧
      (viagem.map (impostoCompra tIl)).foldr (· + ·) 0 = 38160 / 100 := by
  native_decide

/-! ## 5. Transporte coletivo (arts. 284 a 287, e 157 para comparar)

**A lei diz:** trem e barca urbanos e metropolitanos têm redução de 100%, mas sem crédito para a
empresa nem para quem compra (art. 285). Ônibus e metrô urbanos são isentos (art. 157), e a isenção
anula os créditos (art. 51). Ônibus, trem e barca intermunicipais e interestaduais e avião regional
(passageiro ou carga) pagam com 40% de redução e creditam (arts. 286 e 287). O resto (avião entre
capitais grandes, fretamento) segue a regra geral. O regime dos incisos I a III vale só para
transporte público, "sob regime de autorização, permissão ou concessão" (art. 284, § 4º). -/

inductive Transporte where
  | onibusUrbano       -- art. 157: isento
  | metroUrbano        -- art. 157: isento (metroviário inclui trens urbanos, VLT e monotrilho)
  | tremOuBarcaUrbano  -- arts. 284, III, e 285: redução de 100%, sem crédito
  | intermunicipal     -- art. 286: 40%
  | aereoRegional      -- art. 287: 40%
  | aereoOutro         -- regra geral
  | fretamento         -- fora do regime (art. 284, § 4º; nossa leitura): regra geral

/-- Como cada transporte entra na cadeia. "Redução de 100% sem crédito" (art. 285) se comporta
como isenção (`semImposto`), não como alíquota zero. -/
def regimeDe : Transporte → Reforma.Regime
  | .onibusUrbano => .semImposto
  | .metroUrbano => .semImposto
  | .tremOuBarcaUrbano => .semImposto
  | .intermunicipal => .reduzida (4 / 10)
  | .aereoRegional => .reduzida (4 / 10)
  | .aereoOutro => .normal
  | .fretamento => .normal

/-- **"Redução de 100%" não é passagem sem imposto.** No trem urbano, o imposto pago pela empresa
nas compras (energia, peças, manutenção) fica preso na tarifa. Se fosse alíquota zero de verdade
(art. 52), a cadeia inteira arrecadaria zero. -/
theorem trem_urbano_nao_e_aliquota_zero (t pCompras pTarifa : Rat) :
    arrecadado t 0 [⟨.normal, pCompras⟩, ⟨regimeDe .tremOuBarcaUrbano, pTarifa⟩] = t * pCompras ∧
      arrecadado t 0 [⟨.normal, pCompras⟩, ⟨.zero, pTarifa⟩] = 0 := by
  constructor <;> simp [regimeDe, arrecadado, Reforma.pago, Reforma.cobrado, Reforma.tomaCredito] <;> grind

/-- Com números: numa tarifa de R$ 5, se R$ 1,50 são compras tributadas, ficam R$ 0,40 de imposto
na passagem (R$ 0,3975). -/
theorem tarifa_de_5 :
    arrecadado tIl 0 [⟨.normal, 3 / 2⟩, ⟨regimeDe .tremOuBarcaUrbano, 5⟩] = 3975 / 10000 := by
  native_decide

/-- **Nossa leitura:** o trem urbano aparece em dois lugares (art. 157, "metroviário" inclui "trens
urbanos"; art. 284, III, "ferroviário de caráter urbano"), com o mesmo resultado. -/
theorem trem_nos_dois_artigos : regimeDe .metroUrbano = regimeDe .tremOuBarcaUrbano := rfl

/-- Passagem ao consumidor: a intermunicipal e a aérea regional saem com 60% da alíquota; o voo
comum, com a alíquota cheia. -/
theorem passagens (t p1 p2 : Rat) :
    arrecadado t 0 [⟨.normal, p1⟩, ⟨regimeDe .intermunicipal, p2⟩] = t * (6 / 10) * p2 ∧
      arrecadado t 0 [⟨.normal, p1⟩, ⟨regimeDe .aereoOutro, p2⟩] = t * p2 := by
  constructor <;> simp [regimeDe, arrecadado, Reforma.pago, Reforma.cobrado, Reforma.tomaCredito] <;> grind

/-! ## 6. Agências de turismo (arts. 288 a 291)

**A lei diz:** na intermediação, a base é o total cobrado do cliente menos o que a agência repassa
aos fornecedores (hotel, companhia aérea), mais comissões e incentivos que terceiros pagam a ela
(art. 289, I e §§ 1º e 2º). A alíquota é a do hotel: 40% de redução (II). Quem compra credita o
imposto da intermediação (art. 290); a agência credita o que compra, menos o que deduziu da base
(art. 291; também art. 303). -/

structure Pacote where
  /-- Total cobrado do cliente. -/
  cobrado : Rat
  /-- O que vai para hotel, companhia aérea, parque. -/
  repasses : Rat
  /-- Comissões e incentivos pagos por terceiros à agência. -/
  incentivos : Rat

def baseAgencia (p : Pacote) : Rat := p.cobrado - p.repasses + p.incentivos

def impostoAgencia (t : Rat) (p : Pacote) : Rat := t * (6 / 10) * baseAgencia p

/-- Pacote de R$ 5.000, com R$ 4.200 repassados e R$ 150 de incentivo do hotel: a agência paga
sobre R$ 950, R$ 151,05. Sobre o pacote inteiro seriam R$ 795. -/
theorem exemplo_pacote :
    baseAgencia ⟨5000, 4200, 150⟩ = 950 ∧ impostoAgencia tIl ⟨5000, 4200, 150⟩ = 15105 / 100 ∧
      tIl * (6 / 10) * 5000 = 795 := by
  native_decide

/-- **Sem cobrança dupla.** Num pacote só de hotel (repasse `h`, margem `m`), hotel e agência
juntos pagam 60% da alíquota sobre o pacote inteiro, como se o cliente fosse direto ao hotel e
pagasse também a margem. -/
theorem agencia_sem_dupla_cobranca (t h m : Rat) :
    t * (6 / 10) * h + impostoAgencia t ⟨h + m, h, 0⟩ = t * (6 / 10) * (h + m) := by
  simp only [impostoAgencia, baseAgencia]; grind

/-- **Por que a lei proíbe o crédito do que foi deduzido (arts. 291 e 303).** Se a agência também
creditasse o imposto do hotel, a cadeia arrecadaria só a parte da margem menos a do hotel: o
hotel seria descontado duas vezes. -/
theorem credito_em_dobro_apagaria_o_hotel (t h m : Rat) :
    t * (6 / 10) * h + (impostoAgencia t ⟨h + m, h, 0⟩ - t * (6 / 10) * h) = t * (6 / 10) * m := by
  simp only [impostoAgencia, baseAgencia]; grind

/-! ## 7. Sociedade Anônima do Futebol: o TEF (arts. 292 a 296)

**A lei diz:** a SAF paga todo mês, sobre todas as receitas recebidas (inclusive venda de atleta,
direito de imagem, prêmios, sócio-torcedor), um pagamento único: 4% pelos tributos federais (IRPJ,
CSLL e contribuições ao INSS da empresa), 1% de CBS e 1% de IBS, este metade estadual e metade
municipal (art. 293, § 4º, na redação da LC 227/2026; o texto original tinha 1,5% e 3%). De 2027 a
2032 vale a tabela do art. 294. A SAF só credita na compra de direitos de atleta (§ 5º); quem
compra da SAF só credita nessa mesma operação (§ 6º). Venda de atleta para o exterior é
exportação: sai a parte do IBS e da CBS (art. 296). -/

/-- Os 4% federais (art. 293, § 4º, I; art. 294, I). -/
def federais : Rat := 4 / 100

/-- CBS do TEF: 1%, com 0,1 ponto a menos em 2027 e 2028 (art. 294, II). -/
def cbsTEF (ano : Nat) : Rat := if ano ≤ 2028 then 9 / 1000 else 1 / 100

/-- IBS do TEF (art. 294, III): 0,1% em 2027 e 2028, 0,3% em 2029, 0,6% em 2030, 0,9% em 2031,
1,2% em 2032 e "o percentual integral da alíquota", 1%, de 2033 em diante. -/
def ibsTEF (ano : Nat) : Rat :=
  if ano ≤ 2028 then 1 / 1000
  else if ano = 2029 then 3 / 1000
  else if ano = 2030 then 6 / 1000
  else if ano = 2031 then 9 / 1000
  else if ano = 2032 then 12 / 1000
  else 1 / 100

theorem cbs_2033 : cbsTEF 2033 = 1 / 100 := by native_decide
theorem ibs_2033 : ibsTEF 2033 = 1 / 100 := by native_decide

/-- A alíquota total do TEF sobre a receita, a partir de 2027. -/
def tef (ano : Nat) : Rat := federais + cbsTEF ano + ibsTEF ano

/-- As alíquotas do texto original da LC 214, antes da LC 227. -/
def cbsOriginal : Rat := 15 / 1000
def ibsOriginal : Rat := 3 / 100

/-- De 2033 em diante: 6% da receita. No texto original eram 8,5%. Em 2027 e 2028, 5%. -/
theorem tef_total : tef 2033 = 6 / 100 ∧ federais + cbsOriginal + ibsOriginal = 85 / 1000 ∧
    tef 2027 = 5 / 100 ∧ tef 2028 = 5 / 100 := by
  native_decide

/-- **A transição passa do ponto.** Em 2032 o IBS da SAF é 1,2%, mais que o 1% "integral" de
2033; o TEF total é 6,2% em 2032 e cai para 6% em 2033. -/
theorem transicao_passa_do_ponto :
    ibsTEF 2032 > ibsTEF 2033 ∧ tef 2032 = 62 / 1000 ∧ tef 2032 > tef 2033 ∧ tef 2031 = 59 / 1000 := by
  native_decide

/-- **Por quê: a tabela de 2029 a 2032 é a do IBS antigo de 3%.** Os degraus do art. 294 são
exatamente a parte do ICMS que já virou IBS em cada ano (ADCT art. 128) vezes 3%, a alíquota que a
LC 227 trocou por 1%. O art. 294 não foi mudado. -/
theorem degraus_feitos_para_tres_por_cento :
    [2029, 2030, 2031, 2032].all
      (fun a => ibsTEF a == (1 - Reforma.parteIcms a) * ibsOriginal) = true := by
  native_decide

/-- Se a tabela seguisse a mesma proporção com o 1% novo, seriam 0,1%, 0,2%, 0,3% e 0,4%. A soma
do que a SAF paga a mais de 2029 a 2032 é de 2 pontos percentuais da receita de um ano: numa SAF
que recebe R$ 100 milhões por ano, R$ 2 milhões nos quatro anos. -/
theorem excesso_2029_2032 :
    ([2029, 2030, 2031, 2032].map
        (fun a => ibsTEF a - (1 - Reforma.parteIcms a) * (1 / 100))).foldr (· + ·) 0 = 2 / 100 ∧
      (2 / 100 : Rat) * 100000000 = 2000000 := by
  native_decide

/-- Repartição dos 4% federais (art. 293, § 7º): 43,5% IRPJ, 18,6% CSLL, 37,9% INSS. -/
def parteIrpj : Rat := 435 / 1000
def parteCsll : Rat := 186 / 1000
def parteInss : Rat := 379 / 1000

/-- **Leitura literal do § 7º:** ele manda repartir "o valor recolhido na forma do pagamento
mensal unificado de que trata o § 4º", que inclui CBS e IBS. Os três percentuais somam 100%; lidos
assim, não sobraria nada para a CBS e o IBS. **O órgão diz** (Decreto 12.955, art. 425, § 1º):
repartir só o que foi pago pelo inciso I, os 4%. -/
theorem paragrafo_7_soma_cem :
    parteIrpj + parteCsll + parteInss = 1 ∧
      tef 2033 - (parteIrpj + parteCsll + parteInss) * tef 2033 = 0 := by
  native_decide

/-- **De cada R$ 100 que a SAF recebe (de 2033 em diante):** R$ 1,74 de IRPJ, R$ 0,744 de CSLL,
R$ 1,516 de INSS, R$ 1 de CBS, R$ 0,50 de IBS do estado e R$ 0,50 da cidade. O IRPJ entra no FPM e
no FPE (Constituição, art. 159, I): as cidades ficam com R$ 0,44 do IRPJ, que somados ao IBS
municipal dão R$ 0,94; os estados, R$ 0,37 do FPE mais R$ 0,50 de IBS. -/
theorem saf_de_cada_100 :
    parteIrpj * federais * 100 = 174 / 100 ∧ parteCsll * federais * 100 = 744 / 1000 ∧
      parteInss * federais * 100 = 1516 / 1000 ∧
      Reparticao.fpm ⟨174 / 100, 0, 0, 0⟩ + 1 / 2 = 9437 / 10000 ∧
      Reparticao.fpe ⟨174 / 100, 0, 0, 0⟩ + 1 / 2 = 8741 / 10000 := by
  native_decide

/-- Venda de atleta, a partir de 2033. No país, a SAF que vende paga 6%, e a que compra credita os
2% de CBS e IBS (art. 293, §§ 5º e 6º). Para o exterior, paga 4% (art. 296). -/
def pagaVendendoNoPais (v : Rat) : Rat := tef 2033 * v
def creditaQuemCompra (v : Rat) : Rat := (cbsTEF 2033 + ibsTEF 2033) * v
def pagaVendendoParaFora (v : Rat) : Rat := federais * v

/-- **Contando o crédito de quem compra, vender um atleta no país ou para fora dá no mesmo: 4%.**
Num atleta de R$ 10 milhões: R$ 600 mil pagos e R$ 200 mil creditados, contra R$ 400 mil. -/
theorem atleta_no_pais_igual_exterior (v : Rat) :
    pagaVendendoNoPais v - creditaQuemCompra v = pagaVendendoParaFora v := by
  simp only [pagaVendendoNoPais, creditaQuemCompra, pagaVendendoParaFora, tef, cbs_2033,
    ibs_2033, federais]
  grind

theorem atleta_de_10_milhoes :
    pagaVendendoNoPais 10000000 = 600000 ∧ creditaQuemCompra 10000000 = 200000 ∧
      pagaVendendoParaFora 10000000 = 400000 := by
  native_decide

/-- **SAF contra empresa comum, vendendo ao torcedor (nossa leitura, alíquota ilustrativa).** A SAF
paga 2% da receita `R` de IBS e CBS, e o imposto de suas compras `C` fica preso (ela só credita
atleta). Numa empresa comum, a cadeia inteira paga 26,5% de `R`. Enquanto as compras tributadas
forem até 90% da receita, a SAF paga menos. -/
theorem saf_ao_torcedor_paga_menos (R C : Rat) (hR : 0 < R) (hC : C ≤ 9 / 10 * R) :
    (cbsTEF 2033 + ibsTEF 2033) * R + tIl * C < tIl * R := by
  simp only [cbs_2033, ibs_2033, tIl]
  grind

/-- **Vendendo a empresas (TV, patrocinador), a conta vira (nossa leitura).** Numa empresa comum,
a emissora credita o imposto e nada fica no caminho. A emissora que compra da SAF não credita
(art. 293, § 6º): os 2% e o imposto das compras da SAF viram custo dela, que vai para o preço. -/
def ficaNoCaminhoSAF (R C : Rat) : Rat := (cbsTEF 2033 + ibsTEF 2033) * R + tIl * C
def ficaNoCaminhoComum (_R _C : Rat) : Rat := 0

theorem saf_a_empresas_fica_imposto (R C : Rat) (hR : 0 < R) (hC : 0 ≤ C) :
    ficaNoCaminhoComum R C < ficaNoCaminhoSAF R C := by
  simp only [ficaNoCaminhoSAF, ficaNoCaminhoComum, cbs_2033, ibs_2033, tIl]
  grind

/-- **Os 4% cobrem também o INSS da empresa (nossa leitura).** Uma empresa comum paga ao menos 20%
da folha ao INSS (Lei 8.212, art. 22, I; ver `Inss.patronal`). Se a folha passa de um quinto da
receita, os 4% sobre a receita, que ainda incluem IRPJ e CSLL, saem mais baratos que só os 20%. -/
theorem quatro_por_cento_e_folha (R F : Rat) (h : R / 5 < F) : federais * R < 20 / 100 * F := by
  simp only [federais]; grind

/-! ## 8. Missões diplomáticas (arts. 297 a 299)

**A lei diz:** o IBS e a CBS pagos em compras para embaixadas, consulados de caráter permanente e
seus funcionários "poderão ser reembolsados", com aprovação do Itamaraty depois de ver como o
outro país trata as representações brasileiras (art. 298). Os tratados são regulamentados por ato
conjunto da Fazenda e do Comitê Gestor (art. 299). **O órgão diz** (Decreto 12.955, art. 431): o
Itamaraty mantém a lista dos países com reciprocidade e o pedido tem prazo de cinco anos. -/

def reembolso (reciprocidade : Bool) (pago : Rat) : Rat := if reciprocidade then pago else 0

/-- Sem reciprocidade, nada volta; com ela, pode voltar tudo. -/
theorem reembolso_depende_do_outro_pais (pago : Rat) :
    reembolso false pago = 0 ∧ reembolso true pago = pago := by
  simp [reembolso]

/-! ## 9. Disposições comuns (arts. 300 a 307)

**A lei diz:** nos regimes de serviços financeiros, planos de saúde e loterias, a apuração é
mensal (art. 300). Base negativa num mês pode ser descontada das bases positivas dos meses
seguintes, "sem qualquer atualização", por até cinco anos (art. 301). Não se credita o que foi
deduzido da base, nem se deduz duas vezes (art. 303). No que o regime não disser, vale a regra
geral (arts. 304 e 307). -/

/-- Desconta um saldo negativo `s` das bases positivas seguintes, na ordem: devolve a base que
sobra para tributar em cada mês. -/
def compensa : Rat → List Rat → List Rat
  | _, [] => []
  | s, b :: bs => if b ≤ s then 0 :: compensa (s - b) bs else (b - s) :: compensa 0 bs

def soma : List Rat → Rat
  | [] => 0
  | x :: xs => x + soma xs

/-- O desconto nunca passa do saldo negativo, e nunca deixa a base de um mês negativa. -/
theorem compensa_limites (s : Rat) (bs : List Rat) (hs : 0 ≤ s) (hb : ∀ b ∈ bs, 0 ≤ b) :
    soma bs - s ≤ soma (compensa s bs) ∧ soma (compensa s bs) ≤ soma bs := by
  induction bs generalizing s with
  | nil => simp [compensa, soma]; grind
  | cons b bs ih =>
    have hb0 : 0 ≤ b := hb b (by simp)
    have hbs : ∀ x ∈ bs, 0 ≤ x := fun x hx => hb x (by simp [hx])
    simp only [compensa]
    split
    · have := ih (s - b) (by grind) hbs
      simp only [soma]; grind
    · have := ih 0 (by grind) hbs
      simp only [soma]; grind

/-- **Sem correção, o desconto encolhe.** R$ 100 de base negativa usados só no fim dos cinco
anos, com inflação de 4,5% ao ano, valem entre R$ 80 e R$ 81 de hoje. -/
theorem sem_correcao_perde_valor :
    (80 : Rat) < 100 / (1045 / 1000) ^ 5 ∧ (100 : Rat) / (1045 / 1000) ^ 5 < 81 := by
  native_decide

end RegimesServicos
