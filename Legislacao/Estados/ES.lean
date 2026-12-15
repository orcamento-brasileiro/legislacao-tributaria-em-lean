import Legislacao.Icms
import Legislacao.Patrimonio
import Legislacao.Rpps
import Legislacao.Estados.MG
import Legislacao.Estados.RJ
import Legislacao.Estados.BA
import Legislacao.Estados.GO

/-!
# Espírito Santo: ICMS, IPVA, ITCMD, previdência dos servidores, pessoal e dívida

Textos lidos em 15/12/2026, no texto compilado da Assembleia Legislativa (ALES), conferido com o
consolidado da Sefaz-ES (detalhes e links em `estados/ES.md`). A ALES marca o revogado com `<s>`;
a Sefaz deixa a "redação anterior" no meio do texto com a data de fim. As duas coisas saíram.

- **ICMS:** Lei 7.000/2001, arts. 20 e 20-A (com as Leis 12.020/2023 e 12.320/2024).
- **IPVA:** Lei 6.999/2001, arts. 6º e 12 (com a Lei 12.321/2024).
- **ITCMD:** Lei 10.011/2013, arts. 7º, 10 e 12. VRTE de 2026: R$ 4,9383 (Sefaz-ES).
- **Previdência:** LC 282/2004, art. 40 (LC 931/2019, LC 945/2020).
- **Dados:** Siconfi (Tesouro), RGF do 3º quadrimestre e RREO Anexo 14 de 2025.

Valores em reais, salvo quando dito.
-/

namespace Estados.ES

/-! ## 1. ICMS (Lei 7.000/2001, art. 20) -/

/-- Art. 20, I: 17%. A Lei 11.981, de 6/12/2023, subiu para 19,5%; a Lei 12.020, de 22/12/2023,
revogou a subida antes de valer. O próprio art. 20, § 7º, chama os 17% de "alíquota modal". -/
def geral : Rat := 17/100
def geralQueNaoValeu : Rat := 195/1000

inductive Produto where
  | outro
  | bebidaAlcoolica | fumo                 -- art. 20, IV, "d" e "e": 25%, mais 2 do fundo (art. 20-A)
  | arma | barco | joia | perfume          -- art. 20, IV: 25%
  | energia | comunicacao                  -- art. 20, III e IV: 25% no texto
  | etanol                                 -- art. 20, VI, "b": 27% no texto
  | luzAte50kWh                            -- art. 20, II, "d": 12%
  | gnv                                    -- art. 20, II, "r": 12% (desde 2025)
  | leiteCapixaba | leiteUHTdeFora         -- art. 20, II, "o": 12%, exceto o longa vida de fora
  | cachacaArtesanalCapixaba               -- art. 20, I, "e": 17%, se feita no ES
  deriving DecidableEq, Repr

/-- Art. 20-A: 2 pontos a mais para o Fundo Estadual de Combate à Pobreza, só nas bebidas
alcoólicas e no fumo. **Nossa leitura:** o artigo fala dos "produtos" das alíneas "d" e "e" do
inciso IV, então a cachaça artesanal também leva os 2 pontos. -/
def fundo : Produto → Rat
  | .bebidaAlcoolica | .fumo | .cachacaArtesanalCapixaba => 2/100
  | _ => 0

/-- Essencial pela LC 194/2022 (CTN, art. 18-A). -/
def essencial : Produto → Bool
  | .energia | .comunicacao | .etanol | .luzAte50kWh | .gnv => true
  | _ => false

/-- O número escrito no art. 20, com o fundo somado. -/
def aliquotaTexto : Produto → Rat
  | .bebidaAlcoolica | .fumo => 25/100 + fundo .fumo
  | .arma | .barco | .joia | .perfume | .energia | .comunicacao => 25/100
  | .etanol => 27/100
  | .luzAte50kWh | .gnv | .leiteCapixaba => 12/100
  | .cachacaArtesanalCapixaba => geral + fundo .cachacaArtesanalCapixaba
  | .leiteUHTdeFora | .outro => geral

/-- Art. 20, § 7º (Lei 12.320/2024): "enquanto vigorar a LC 194", os números do texto para
combustível, energia e comunicação ficam **suspensos** e vale 17%. -/
def aliquota (lc194 : Bool) (p : Produto) : Rat :=
  if lc194 ∧ essencial p ∧ aliquotaTexto p > geral then geral else aliquotaTexto p

/-- **Provado: o ES cumpre a LC 194**, e escreveu isso na lei: com ela, nenhum essencial passa
de 17%. -/
theorem essencial_na_geral : ∀ p : Produto, essencial p = true → aliquota true p ≤ geral := by
  intro p h; cases p <;> simp_all [essencial] <;> native_decide

/-- **Achado: a lei guardou os números velhos.** Se a LC 194 cair, a luz e a comunicação voltam a
25% e o etanol a 27%, sem nova votação. Numa conta de luz de R$ 200, de R$ 34 para R$ 50. -/
theorem numeros_guardados :
    aliquota false .energia = 25/100 ∧ aliquota false .etanol = 27/100 ∧
    aliquota true .energia * 200 = 34 ∧ aliquota false .energia * 200 = 50 := by native_decide

/-- **Provado:** o fundo de pobreza só pega bebida e fumo, que não são essenciais (ADCT, art. 82). -/
theorem fundo_so_em_superfluo : ∀ p : Produto, 0 < fundo p → essencial p = false := by
  intro p h; cases p <;> simp_all [fundo, essencial] <;> native_decide

/-- Cerveja e cigarro pagam 27%; nenhuma alíquota passa disso. -/
theorem maior_aliquota : aliquota true .bebidaAlcoolica = 27/100 ∧
    ∀ p : Produto, aliquota true p ≤ 27/100 := by
  refine ⟨by native_decide, ?_⟩
  intro p; cases p <;> native_decide

/-- **Achado (nossa leitura): o leite de fora paga mais.** O leite longa vida feito no ES paga 12%;
o mesmo leite feito noutro estado, 17%. Numa caixa de 12 litros de R$ 60, R$ 7,20 contra R$ 10,20.
A cachaça artesanal feita no ES paga 19%; a de fora, 27%. A Constituição (art. 152) proíbe o
estado de tratar diferente um produto "em razão de sua procedência". -/
theorem procedencia :
    aliquota true .leiteCapixaba * 60 = 72/10 ∧ aliquota true .leiteUHTdeFora * 60 = 102/10 ∧
    aliquota true .cachacaArtesanalCapixaba = 19/100 ∧ aliquota true .bebidaAlcoolica = 27/100 := by
  native_decide

/-- A alta para 19,5% que não valeu: num produto de R$ 100, seriam R$ 2,50 a mais. -/
theorem alta_revogada : (geralQueNaoValeu - geral) * 100 = 5/2 := by native_decide

/-! ### A luz: degrau dos 50 kWh -/

/-- Art. 20, II, "d": até 50 kWh, 12%. Acima, o texto diz 25% (inciso III, derrubado pela ADI
7.125) e o § 7º manda 17%. **Nossa leitura:** a alíquota vale para a conta inteira. -/
def icmsLuz (kwh : Nat) : Rat :=
  (if kwh ≤ 50 then 12/100 else aliquota true .energia) * kwh   -- tarifa de exemplo: R$ 1/kWh

/-- **Degrau:** 50 kWh pagam R$ 6; 51 kWh, R$ 8,67. Um kWh a mais (R$ 1) custa R$ 2,67. -/
theorem degrau_50_kwh : icmsLuz 50 = 6 ∧ icmsLuz 51 = 867/100 := by native_decide

/-- O ES cobra menos que os vizinhos no produto comum: 17% contra 18% em Minas, 20% no Rio e
20,5% na Bahia. Num produto de R$ 100, R$ 3,50 a menos que na Bahia. -/
theorem menos_que_os_vizinhos :
    geral < MG.geral ∧ geral < RJ.geral ∧ (BA.geral - geral) * 100 = 7/2 := by native_decide

theorem consumidor_paga_a_do_es (i p1 p2 : Rat) :
    Icms.origem i p1 + Icms.destino i geral p1 p2 = geral * p2 :=
  Icms.total_e_do_destino i geral p1 p2

/-! ## 2. IPVA (Lei 6.999/2001) -/

inductive Veiculo where
  | carro        -- art. 12, I: 2% (também avião e barco)
  | moto         -- art. 12, II, "a": 1% (também ônibus e caminhão)
  | carga
  deriving DecidableEq, Repr

def dePassageiros : Veiculo → Bool
  | .carga => false
  | _ => true

/-- Art. 12, II, "b" (Lei 11.153/2020): locadora paga 1%, "desde que tenha sido realizado o
primeiro emplacamento" no ES. -/
def aliquotaIpva (locadoraEmplacadaNoES : Bool) : Veiculo → Rat
  | .carro => if locadoraEmplacadaNoES then 1/100 else 2/100
  | .moto | .carga => 1/100

/-- Art. 6º, I, "e": terrestre "com mais de 15 anos de fabricação", isento. Art. 6º, II, "a":
pessoa com deficiência, isenta se o veículo vale até R$ 100 mil. -/
def ipvaLei (v : Veiculo) (locadoraES pcd : Bool) (idade : Nat) (valor : Rat) : Rat :=
  if idade > 15 then 0
  else if pcd ∧ valor ≤ 100000 then 0
  else aliquotaIpva locadoraES v * valor

/-- Com a EC 137/2025: veículo de passageiros com 20 anos ou mais não paga. -/
def ipvaCF (v : Veiculo) (l pcd : Bool) (idade : Nat) (valor : Rat) : Rat :=
  if idade ≥ 20 ∧ dePassageiros v then 0 else ipvaLei v l pcd idade valor

/-- **Provado:** a lei do ES vai além da EC 137 (isenta a partir de 16 anos), então as duas contas
dão sempre o mesmo. -/
theorem lei_cumpre_ec137 (v : Veiculo) (l p : Bool) (idade : Nat) (x : Rat) :
    ipvaCF v l p idade x = ipvaLei v l p idade x := by
  simp only [ipvaCF, ipvaLei]
  by_cases h : idade ≥ 20
  · have : idade > 15 := by omega
    simp [this]
  · simp [h]

/-- **Degrau dos 15 anos:** um carro de R$ 20 mil paga R$ 400 com 15 anos e nada com 16. -/
theorem degrau_15_anos : ipvaLei .carro false false 15 20000 = 400 ∧
    ipvaLei .carro false false 16 20000 = 0 := by native_decide

/-- **Degrau da pessoa com deficiência:** o carro de R$ 100.000 não paga; o de R$ 100.000,01 paga
R$ 2.000. A isenção é tudo ou nada. -/
theorem degrau_pcd : ipvaLei .carro false true 3 100000 = 0 ∧
    ipvaLei .carro false true 3 (10000001/100) > 2000 := by native_decide

/-- **Locadora emplacada no ES:** o carro de R$ 100 mil paga R$ 1.000; se o primeiro emplacamento
foi noutro estado, R$ 2.000. **Nossa leitura:** de novo a procedência (CF, art. 152). -/
theorem locadora : ipvaLei .carro true false 1 100000 = 1000 ∧
    ipvaLei .carro false false 1 100000 = 2000 := by native_decide

/-- O carro de R$ 100 mil e 3 anos: R$ 2.000 no ES, R$ 2.500 na Bahia, R$ 4.000 no Rio e em Minas.
A moto de R$ 20 mil: R$ 200 no ES (1%). -/
theorem comparacao :
    ipvaLei .carro false false 3 100000 = 2000 ∧ BA.ipva .carro 100000 3 = 2500 ∧
    RJ.ipva .passeio false 0 3 100000 = 4000 ∧ MG.ipva ⟨.carro, 100000, 3, false⟩ = 4000 ∧
    ipvaLei .moto false false 3 20000 = 200 := by native_decide

/-! ## 3. ITCMD (Lei 10.011/2013) -/

/-- VRTE de 2026: R$ 4,9383. -/
def vrte : Rat := 49383 / 10000

/-- Art. 12: "A alíquota do imposto é de quatro por cento." Uma só, sobre tudo. -/
def itcmd (b : Rat) : Rat := 4/100 * b

/-- **Achado (nossa leitura): o ES não cumpre a progressividade da EC 132** (CF, art. 155, § 1º,
VI: o imposto "será progressivo"). Com uma alíquota só, dividir a herança não muda nada, e quem
herda R$ 10 milhões paga a mesma proporção de quem herda R$ 100 mil. -/
theorem nao_progressivo (b : Rat) (n : Nat) (hn : 0 < n) : n * itcmd (b / n) = itcmd b := by
  simp only [itcmd]
  have : (n : Rat) ≠ 0 := by exact_mod_cast Nat.pos_iff_ne_zero.mp hn
  grind

theorem mesma_proporcao : itcmd 10000000 / 10000000 = itcmd 100000 / 100000 := by native_decide

theorem cabe_no_teto (b : Rat) (h : 0 ≤ b) : itcmd b ≤ 8/100 * b := by simp only [itcmd]; grind

/-- Art. 7º, II, "d": doação de até 5.000 VRTEs (R$ 24.691,50 em 2026) é isenta. Não tem a regra
do § 1º (pagar só o excesso), que vale só para a herança de moradia e de dinheiro no banco. -/
def isencaoDoacao : Rat := 5000 * vrte

def doacao (b : Rat) : Rat := if b ≤ isencaoDoacao then 0 else itcmd b

/-- **Degrau da doação:** R$ 24.691,50 não pagam; com um centavo a mais, R$ 987,66. -/
theorem degrau_doacao : isencaoDoacao = 2469150/100 ∧ doacao isencaoDoacao = 0 ∧
    doacao (2469151/100) > 987 := by native_decide

/-- Art. 10, § 6º: as doações do mesmo doador ao mesmo donatário se somam **dentro de cada ano
civil**. Duas doações de R$ 24 mil em dezembro e em janeiro (anos diferentes) não pagam; no mesmo
ano, pagam R$ 1.920. **Nossa leitura:** a LC 227 deixa o prazo para o estado; o ano civil deixa
a virada do ano como atalho. -/
theorem virada_do_ano :
    (Patrimonio.pagamentos doacao 0 [24000, 24000]).sum = 1920 ∧ doacao 24000 + doacao 24000 = 0 := by
  native_decide

/-- Art. 7º, I, "b": herança de um imóvel só, de até 20.000 VRTEs (R$ 98.766), isenta. Degrau:
com um centavo a mais, R$ 3.950,64. -/
def isencaoImovel : Rat := 20000 * vrte

theorem degrau_imovel : isencaoImovel = 98766 ∧ itcmd (9876601/100) > 3950 := by native_decide

/-- Herança de R$ 1 milhão: R$ 40 mil no ES, R$ 50 mil em Minas, R$ 80 mil na Bahia, R$ 63.500 em
Goiás. -/
theorem um_milhao :
    itcmd 1000000 = 40000 ∧ MG.itcd 1000000 = 50000 ∧ BA.heranca 1000000 = 80000 ∧
    GO.itcd false 1000000 = 63500 := by native_decide

/-! ## 4. Previdência dos servidores (LC 282/2004, art. 40) -/

/-- Art. 40, I: 14% sobre tudo; § 4º: quem entrou depois da previdência complementar, 14% até o
teto do INSS. -/
def ativo (s : Rat) : Rat := 14/100 * s
def ativoNovo (s : Rat) : Rat := 14/100 * Inss.ateTeto s

/-- Art. 40, II: aposentado e pensionista pagam 14% só sobre o que passa do teto do INSS. -/
def aposentado (s : Rat) : Rat := if s ≤ Inss.teto then 0 else 14/100 * (s - Inss.teto)

/-- Art. 40, III: o Estado paga 14% pelo servidor antigo (uma vez o que ele paga); § 5º: 22% pelo
novo, até o teto do INSS (1,57 vez). E cobre a falta do fundo (§ 1º). -/
def patronalAntigo (s : Rat) : Rat := 14/100 * s
def patronalNovo (s : Rat) : Rat := 22/100 * Inss.ateTeto s

theorem patronal_valido (s : Rat) (h : 0 ≤ s) :
    Rpps.parteDoEnteValida (ativo s) (patronalAntigo s) ∧
    Rpps.parteDoEnteValida (ativoNovo s) (patronalNovo s) := by
  simp only [Rpps.parteDoEnteValida, ativo, patronalAntigo, ativoNovo, patronalNovo, Inss.ateTeto,
    Inss.teto]
  by_cases hs : s ≤ 847555 / 100
  · simp only [hs, ↓reduceIte]; grind
  · simp only [hs, ↓reduceIte]; grind

/-- **O aposentado do ES paga como o da União.** Com R$ 6 mil: zero no ES e na União, R$ 427,50 em
Goiás. Com R$ 10 mil: R$ 213,42 no ES. O ES tem déficit (R$ 2,96 bilhões no fundo financeiro em
2025, RREO Anexo 14) e poderia cobrar a partir do salário mínimo (CF, art. 149, § 1º-A); não
cobra. -/
theorem aposentado_como_uniao :
    aposentado 6000 = 0 ∧ Rpps.aposentado 6000 = 0 ∧ GO.aposentado 6000 = 855/2 ∧
    aposentado 10000 = 213423/1000 := by native_decide

theorem no_piso_da_ec103 : (14/100 : Rat) ≥ Rpps.pisoDoEnte true := by native_decide

/-- Reta × tabela da União: R$ 420 contra uns R$ 249 com R$ 3 mil; no teto do serviço público, o ES
cobra menos. -/
theorem reta_contra_tabela :
    ativo 3000 = 420 ∧ Rpps.faixas 3000 < 249 ∧
    ativo Rpps.tetoConstitucional < Rpps.faixas Rpps.tetoConstitucional := by native_decide

/-! ## 5. Pessoal, dívida, saúde e educação em 2025 (Siconfi) -/

def ano2025 : SC.Ano where
  rcl := 28054497469.34
  pessoalExecutivo := 9932700147.95
  rclDivida := 28056831874.16
  dcl := -14728876229.25
  saudePct := 16.46
  educacaoPct := 25.28
  primario := -440471938

/-- **O ES cumpre tudo em 2025**, com o menor pessoal do lote: 35,41% da receita (alerta 44,1%). -/
theorem cumpre_2025 : SC.cumpre ano2025 ∧
    ano2025.pessoalExecutivo < 36/100 * ano2025.rcl := by native_decide

/-- **O órgão declara dívida líquida negativa:** −R$ 14,7 bilhões, −52,5% da receita. A dívida bruta
é R$ 8,29 bilhões e as deduções (caixa e créditos) R$ 23,02 bilhões: o ES tem mais dinheiro guardado
do que deve. -/
def dividaBruta : Rat := 8291329777.21
def deducoes : Rat := 23020206006.46

theorem divida_negativa :
    ano2025.dcl = dividaBruta - deducoes ∧ ano2025.dcl < 0 ∧
    ano2025.dcl < -52/100 * ano2025.rclDivida := by native_decide

/-- **Educação com pouca folga:** 25,28% (mínimo 25%). Com o arredondamento (25,275% a 25,285%), a
folga fica entre R$ 64 e 67 milhões num gasto de R$ 5,9 bilhões. -/
def educacao2025 : Rat := 5901276907.56
def folga (gasto pct : Rat) : Rat := gasto - 25 / pct * gasto

theorem folga_educacao :
    folga educacao2025 25.275 > 64000000 ∧ folga educacao2025 25.285 < 67000000 := by native_decide

/-- Resultado primário: −R$ 440 milhões, melhor que a meta de −R$ 1,57 bilhão. -/
theorem primario_melhor_que_a_meta : (-1570711000 : Rat) < ano2025.primario := by native_decide

end Estados.ES
