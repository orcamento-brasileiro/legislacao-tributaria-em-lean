import Legislacao.Vigencia

/-!
# Os tributos federais pequenos

Dentro dos "outros federais" da página /impostos/ (R$ 88 bi em 2025), fora salário-educação, ITR e
Cide-combustíveis, que já estão em outros módulos. Valores de 2025 pelo Portal da Transparência
(arquivo `pipeline/referencia/receitas-uniao.json` do site):

| Tributo | 2025 | Lei lida (Planalto, 15/12/2026) |
|---|---|---|
| Cide sobre remessas ao exterior | R$ 18,0 bi | Lei 10.168/2000, arts. 2º e 4º |
| Adicional ao frete (AFRMM) | R$ 3,3 bi | Lei 10.893/2004, arts. 6º e 17; Lei 9.432/1997, art. 17 |
| Condecine | R$ 1,2 bi | MP 2.228-1/2001, arts. 32, 33 e 39 |
| Taxa do Siscomex | R$ 0,7 bi | Lei 9.716/1998, art. 3º |
| Taxa ambiental (TCFA) | R$ 0,6 bi | Lei 6.938/1981, art. 17-D e Anexo IX |
| Fust e Funttel | R$ 0,4 a 0,6 bi | Lei 9.998/2000, art. 6º; Lei 10.052/2000, art. 4º |

Fora daqui: as apostas de quota fixa (bets). A MP 1.394, de 25/09/2026, proibiu as bets no país e
revogou a parte da Lei 14.790 que as tributava; a MP ainda não foi votada. Taxas de fiscalização
da Anatel, da CVM e outras (R$ 6,3 bi somadas) e as loterias ficam para depois.
-/

namespace TaxasFederais

/-! ## Cide sobre remessas ao exterior (Lei 10.168/2000)

Art. 2º: devida por quem paga ao exterior royalties, licença de marca ou patente, assistência
técnica e serviços técnicos e administrativos. § 4º: 10% do valor remetido. § 1º-A: licença de
programa de computador não paga, salvo se transferir a tecnologia. Art. 4º: vai para o FNDCT
(ciência e tecnologia). -/

inductive Remessa where
  | royalties
  | assistenciaTecnica
  | servicoAdministrativo
  | licencaSoftware
  | softwareComTecnologia
  deriving DecidableEq

def cideRemessa : Remessa → Rat → Rat
  | .licencaSoftware, _ => 0
  | _, v => v * (10/100)

/-- R$ 1 milhão remetido: R$ 100 mil de Cide em royalties ou serviço; zero na licença de software,
a menos que a tecnologia venha junto. A Cide é sobre o valor pago, não sobre o lucro. -/
theorem cide_um_milhao :
    cideRemessa .royalties 1000000 = 100000 ∧
    cideRemessa .servicoAdministrativo 1000000 = 100000 ∧
    cideRemessa .licencaSoftware 1000000 = 0 ∧
    cideRemessa .softwareComTecnologia 1000000 = 100000 := by native_decide

/-! ## Adicional ao frete para a renovação da Marinha Mercante (Lei 10.893/2004)

Art. 6º (redação da Lei 14.301/2022): 8% do frete no longo curso, na cabotagem e no transporte de
rio e lago; 40% no transporte de granéis líquidos por rios e lagos no Norte e no Nordeste. Art. 17:
o destino depende de quem transportou. -/

inductive Navegacao where
  | longoCurso
  | cabotagem
  | fluvialGraneisLiquidosNorteNordeste
  | fluvialOutrasNorteNordeste
  deriving DecidableEq

def aliquotaAfrmm : Navegacao → Rat
  | .fluvialGraneisLiquidosNorteNordeste => 40
  | _ => 8

def afrmm (n : Navegacao) (frete : Rat) : Rat := frete * aliquotaAfrmm n / 100

/-- Para onde vai o adicional: Fundo da Marinha Mercante, a própria empresa brasileira de navegação
(numa conta vinculada, para usar com navios) e uma conta especial. -/
structure DestinoAfrmm where
  fundo : Rat
  empresa : Rat
  contaEspecial : Rat

def DestinoAfrmm.soma (d : DestinoAfrmm) : Rat := d.fundo + d.empresa + d.contaEspecial

/-- Art. 17: empresa estrangeira, tudo ao fundo; brasileira no longo curso fora do REB, 41/50/9;
dentro do REB, 8/83/9; brasileira na cabotagem e nos rios, tudo para a empresa. -/
def estrangeira : DestinoAfrmm := ⟨100, 0, 0⟩
def longoCursoForaReb : DestinoAfrmm := ⟨41, 50, 9⟩
def longoCursoReb : DestinoAfrmm := ⟨8, 83, 9⟩
def cabotagemBrasileira : DestinoAfrmm := ⟨0, 100, 0⟩

theorem destinos_fecham :
    estrangeira.soma = 100 ∧ longoCursoForaReb.soma = 100 ∧
    longoCursoReb.soma = 100 ∧ cabotagemBrasileira.soma = 100 := by native_decide

/-- **O dono da carga paga; a empresa de navegação brasileira recebe.** Num frete de cabotagem de
R$ 10.000 num navio brasileiro, o adicional é de R$ 800, e os R$ 800 vão para a conta vinculada
da própria transportadora. Num frete de R$ 10.000 de diesel por rio no Norte, o adicional é de
R$ 4.000: cinco vezes o da carga seca no mesmo rio. -/
theorem afrmm_exemplos :
    afrmm .cabotagem 10000 = 800 ∧
    afrmm .cabotagem 10000 * cabotagemBrasileira.empresa / 100 = 800 ∧
    afrmm .fluvialGraneisLiquidosNorteNordeste 10000 = 4000 ∧
    afrmm .fluvialGraneisLiquidosNorteNordeste 10000 =
      5 * afrmm .fluvialOutrasNorteNordeste 10000 := by native_decide

/-! ### A carga que sai de um porto do Norte ou do Nordeste, ou chega a ele

Textos lidos no Planalto em 31/12/2026:
- Lei 9.432/1997, art. 17: "Por um prazo de dez anos, contado a partir da data da vigência desta
  Lei, não incidirá o [AFRMM] sobre as mercadorias cuja origem ou cujo destino final seja porto
  localizado na Região Norte ou Nordeste do País." A lei saiu em 9/1/1997: o prazo ia até 8/1/2007,
  em qualquer navegação.
- Lei 11.482/2007, art. 11, na redação da Lei 13.458/2017: o prazo "fica prorrogado até 8 de janeiro
  de 2022, nas navegações de cabotagem, interior fluvial e lacustre". O longo curso (a viagem entre
  um porto do Brasil e um de fora) ficou de fora desde 9/1/2007.
- Lei 14.301/2022, art. 24, na redação original: o prazo "fica prorrogado até 8 de janeiro de 2027,
  nas navegações de cabotagem, interior fluvial e lacustre, desde que a origem ou destino seja porto
  localizado na Região Norte ou Nordeste do País."

O dia `d` é o dia do descarregamento do navio, quando nasce o adicional (Lei 10.893/2004, art. 4º).
Simplificações: as prorrogações seguidas contam como um prazo só, sem intervalos; a navegação de lago
conta como a de rio; `afrmm` continua dando o adicional sem esta regra. -/

/-- **Nossa leitura** (não é fato) da regra anterior, das três leis acima: o adicional não incide se
a carga sai de um porto do Norte ou do Nordeste ou chega a ele (`portoNorteNordeste`); até 8/1/2007 em
qualquer navegação, e até 8/1/2027 fora do longo curso. -/
def naoIncideNorteNordeste (d : Vigencia.Data) (n : Navegacao) (portoNorteNordeste : Bool) : Bool :=
  portoNorteNordeste && Vigencia.ateh ⟨1997, 1, 9⟩ d &&
    (Vigencia.ateh d ⟨2007, 1, 8⟩ || (n != .longoCurso && Vigencia.ateh d ⟨2027, 1, 8⟩))

/-- O adicional, com ou sem a não incidência. -/
def afrmmSe (naoIncide : Bool) (n : Navegacao) (frete : Rat) : Rat :=
  if naoIncide then 0 else afrmm n frete

/-- Um frete de cabotagem de R$ 10.000 de Santos a Manaus, descarregado em 1º/6/2026: sem adicional.
O mesmo frete de Santos a Rio Grande (porto do Sul): R$ 800. Um navio que traz carga de Roterdã a
Belém (longo curso) paga os R$ 800 desde 2007. Descarregado em 1º/2/2027, depois do prazo, o frete
de cabotagem para Manaus também paga R$ 800. -/
theorem norte_nordeste_exemplos :
    afrmmSe (naoIncideNorteNordeste ⟨2026, 6, 1⟩ .cabotagem true) .cabotagem 10000 = 0 ∧
    afrmmSe (naoIncideNorteNordeste ⟨2026, 6, 1⟩ .cabotagem false) .cabotagem 10000 = 800 ∧
    afrmmSe (naoIncideNorteNordeste ⟨2026, 6, 1⟩ .longoCurso true) .longoCurso 10000 = 800 ∧
    afrmmSe (naoIncideNorteNordeste ⟨2006, 6, 1⟩ .longoCurso true) .longoCurso 10000 = 0 ∧
    afrmmSe (naoIncideNorteNordeste ⟨2027, 2, 1⟩ .cabotagem true) .cabotagem 10000 = 800 := by
  native_decide

/-! O adicional no dia `d` (`afrmmNoDia`) fica no fim do arquivo, junto com a mudança feita pelo
PL 1.765/2019 (Lei 15.599/2026). -/

/-! ## Fust e Funttel: telefone e internet (Leis 9.998 e 10.052, de 2000)

Fust: 1% da receita operacional bruta das teles. Funttel: 0,5% da receita bruta. Nos dois, a base
exclui ICMS, PIS e Cofins. -/

def baseTeles (conta icms pisCofins : Rat) : Rat := conta - icms - pisCofins
def fust (base : Rat) : Rat := base * (1/100)
def funttel (base : Rat) : Rat := base * (5/1000)

/-- Numa conta de R$ 100 com R$ 20 de ICMS e R$ 3,65 de PIS/Cofins (valores de exemplo), a base é
R$ 76,35; Fust e Funttel somam R$ 1,15 (R$ 1,14525), cerca de 1,1% da conta. -/
theorem conta_de_cem :
    baseTeles 100 20 (365/100) = 7635/100 ∧
    fust (7635/100) + funttel (7635/100) = 4581/4000 := by native_decide

/-- Geral: juntos, os dois são 1,5% da base. -/
theorem fust_funttel_juntos (b : Rat) : fust b + funttel b = b * (15/1000) := by
  unfold fust funttel; grind

/-! ## Taxa de Controle e Fiscalização Ambiental (Lei 6.938/1981, art. 17-D e Anexo IX)

Valor fixo por estabelecimento, por trimestre, pelo potencial de poluição e pelo porte. Porte
(art. 17-D, § 1º): médio acima de R$ 1,2 milhão de receita bruta anual, grande acima de
R$ 12 milhões; abaixo, as definições da Lei 9.841/1999 (micro até R$ 244 mil). Não conferi se os
valores foram atualizados depois de 2000. -/

inductive Potencial where
  | pequeno | medio | alto
  deriving DecidableEq

/-- Porte pela receita bruta anual (micro e pequena pela Lei 9.841: até R$ 244 mil e até
R$ 1,2 milhão). -/
inductive Porte where
  | micro | pequena | media | grande
  deriving DecidableEq

def porte (receita : Rat) : Porte :=
  if receita ≤ 244000 then .micro
  else if receita ≤ 1200000 then .pequena
  else if receita ≤ 12000000 then .media
  else .grande

/-- Anexo IX, por trimestre. Pessoa física não paga; micro só paga com potencial alto. -/
def tcfaTrimestre : Potencial → Porte → Rat
  | .pequeno, .micro => 0 | .pequeno, .pequena => 225/2 | .pequeno, .media => 225 | .pequeno, .grande => 450
  | .medio, .micro => 0 | .medio, .pequena => 180 | .medio, .media => 360 | .medio, .grande => 900
  | .alto, .micro => 50 | .alto, .pequena => 225 | .alto, .media => 450 | .alto, .grande => 2250

def tcfaAno (p : Potencial) (receita : Rat) : Rat := 4 * tcfaTrimestre p (porte receita)

/-- **Degrau:** uma fábrica de alto potencial que fatura R$ 12 milhões paga R$ 1.800 por ano; com
R$ 0,01 a mais de faturamento, R$ 9.000. Um centavo a mais custa R$ 7.200 por ano. -/
theorem degrau_doze_milhoes :
    tcfaAno .alto 12000000 = 1800 ∧ tcfaAno .alto (12000000 + 1/100) = 9000 := by native_decide

/-- A taxa não cresce com o faturamento dentro do porte: R$ 13 milhões e R$ 13 bilhões pagam o
mesmo. -/
theorem grande_paga_igual :
    tcfaAno .alto 13000000 = tcfaAno .alto 13000000000 := by native_decide

/-! ## Taxa do Siscomex (Lei 9.716/1998, art. 3º)

R$ 30 por declaração de importação e R$ 10 por adição (cada grupo de mercadorias). § 2º: o
ministro pode reajustar "conforme a variação dos custos de operação e dos investimentos". **O órgão
diz:** a Portaria MF 257/2011 subiu para R$ 185 e R$ 29,50; o STF julgou o aumento por portaria
inconstitucional (Tema 1.085), e desde 2021 vale outra portaria, cujos valores não conferi. -/

def siscomex (porDi porAdicao : Rat) (adicoes : Nat) : Rat := porDi + porAdicao * adicoes

/-- Uma importação com 5 adições: R$ 80 pela lei, R$ 332,50 pela portaria de 2011 (4,2 vezes). -/
theorem siscomex_cinco_adicoes :
    siscomex 30 10 5 = 80 ∧ siscomex 185 (59/2) 5 = 665/2 := by native_decide

/-! ## Condecine (MP 2.228-1/2001)

Art. 33: valores fixos por título de obra e por segmento (Anexo I), devidos uma vez a cada cinco
anos para obras e todo ano para os serviços de TV paga e telecomunicações. § 2º: 11% sobre o que
se paga ao exterior pela exploração de filmes e vídeos. Art. 39: isentos, entre outros, os
festivais, o jornalismo e o esporte. -/

def condecineRemessa (v : Rat) : Rat := v * (11/100)

/-- R$ 1 milhão pago a um estúdio de fora por um filme: R$ 110 mil de Condecine. -/
theorem condecine_um_milhao : condecineRemessa 1000000 = 110000 := by native_decide

/-! ## PL 1.765/2019 (Lei 15.599/2026): o longo curso do Norte e do Nordeste também fica sem adicional até 8/1/2027

Mudança feita pelo PL 1.765/2019 na Lei 11.482/2007, art. 11, e na Lei 14.301/2022, art. 24. Texto
lido em 31/12/2026: o autógrafo da Câmara de 15/7/2025
(https://www.camara.leg.br/proposicoesWeb/prop_mostrarintegra?codteor=2958792), vetado por inteiro
em 6/8/2025 (Mensagem 1.091) e promulgado pelo presidente do Senado como Lei 15.599, de 28/12/2026,
depois de o Congresso derrubar o veto, com o mesmo texto (Planalto, DOU de 29/12/2026). O que muda:
- art. 2º: o art. 11 da Lei 11.482 passa a dizer que o prazo do art. 17 da Lei 9.432 "fica prorrogado
  até 8 de janeiro de 2027 nas navegações de cabotagem, interior fluvial, longo curso e lacustre,
  desde que a origem ou o destino final seja porto localizado na Região Norte ou Nordeste do País";
- art. 3º: "Fica revogado o art. 24 da Lei nº 14.301", que dava o mesmo prazo sem o longo curso.

Para a cabotagem e os rios, a data continua 8/1/2027; a novidade é o longo curso. Começa na data da
publicação (art. 4º): `inicioPl1765`.

Fora daqui: a LC 243/2026 (DOU de 31/12/2026) deu nova redação ao art. 24 da Lei 14.301, levando a
não incidência da cabotagem, dos rios e dos lagos a 8/1/2032. Essa lei não está neste módulo: para
descarregamentos depois de 8/1/2027, as contas abaixo não a consideram. -/

def situacaoPl1765 : String := "Lei nº 15.599 de 28/12/2026, publicada em 29/12/2026" -- @situacao pl-1765-2019
/-- Art. 4º: vale na data da publicação. -/
def inicioPl1765 : Option Vigencia.Data := some ⟨2026, 12, 29⟩ -- @publicacao pl-1765-2019

-- @dispositivos pl-1765-2019: art2 art3
/-- **Nossa leitura** (não é fato) do art. 11 da Lei 11.482 na redação da Lei 15.599/2026: o
adicional não incide sobre a carga que sai de um porto do Norte ou do Nordeste ou chega a ele, em
qualquer navegação (longo curso inclusive), até 8/1/2027. -/
def naoIncideNorteNordestePl1765 (d : Vigencia.Data) (_n : Navegacao) (portoNorteNordeste : Bool) :
    Bool :=
  portoNorteNordeste && Vigencia.ateh ⟨1997, 1, 9⟩ d && Vigencia.ateh d ⟨2027, 1, 8⟩

/-- Um navio que traz de Roterdã a Belém carga com R$ 100.000 de frete, descarregado em 5/1/2027:
pela regra anterior, R$ 8.000 de adicional (8%); pela mudança da Lei 15.599, nada. De cada R$ 100 de
frete, R$ 8 deixam de ser cobrados. Descarregado em 9/1/2027, depois do prazo, paga os R$ 8.000 nas
duas regras. Um navio de Roterdã a Santos paga sempre. -/
theorem pl1765_longo_curso :
    afrmmSe (naoIncideNorteNordeste ⟨2027, 1, 5⟩ .longoCurso true) .longoCurso 100000 = 8000 ∧
    afrmmSe (naoIncideNorteNordestePl1765 ⟨2027, 1, 5⟩ .longoCurso true) .longoCurso 100000 = 0 ∧
    afrmmSe (naoIncideNorteNordestePl1765 ⟨2027, 1, 9⟩ .longoCurso true) .longoCurso 100000 = 8000 ∧
    afrmmSe (naoIncideNorteNordestePl1765 ⟨2027, 1, 5⟩ .longoCurso false) .longoCurso 100000 = 8000 := by
  native_decide

/-- Fora do longo curso, nada muda: a cabotagem e os rios já não pagavam até 8/1/2027 pela Lei
14.301, e continuam sem pagar até a mesma data pela Lei 11.482 na nova redação. -/
theorem pl1765_cabotagem_igual (d : Vigencia.Data) (n : Navegacao) (p : Bool)
    (h : n ≠ .longoCurso) :
    naoIncideNorteNordestePl1765 d n p = naoIncideNorteNordeste d n p := by
  have h07 : Vigencia.ateh d ⟨2007, 1, 8⟩ = true → Vigencia.ateh d ⟨2027, 1, 8⟩ = true := by
    simp only [Vigencia.ateh, decide_eq_true_eq]; omega
  unfold naoIncideNorteNordestePl1765 naoIncideNorteNordeste
  cases n <;> simp at h ⊢ <;>
    cases h1 : Vigencia.ateh d ⟨2007, 1, 8⟩ <;> cases h2 : Vigencia.ateh d ⟨2027, 1, 8⟩ <;> simp_all
-- @fim

/-- **Se o adicional não incide no dia `d`:** a regra anterior (`naoIncideNorteNordeste`, das Leis
9.432, 11.482 e 14.301) até o início da mudança da Lei 15.599/2026; dali em diante, a dela. -/
def naoIncideNorteNordesteNoDia (d : Vigencia.Data) (n : Navegacao) (portoNorteNordeste : Bool) :
    Bool :=
  Vigencia.desde inicioPl1765 d (naoIncideNorteNordestePl1765 d n portoNorteNordeste)
    (naoIncideNorteNordeste d n portoNorteNordeste)

/-- **O adicional no dia `d`**, com a não incidência do Norte e do Nordeste. -/
def afrmmNoDia (d : Vigencia.Data) (n : Navegacao) (portoNorteNordeste : Bool) (frete : Rat) : Rat :=
  afrmmSe (naoIncideNorteNordesteNoDia d n portoNorteNordeste) n frete

/-- Antes do início da mudança da Lei 15.599/2026, vale a regra anterior. -/
theorem pl1765_antes_vale_a_anterior (d : Vigencia.Data) (n : Navegacao) (p : Bool) (frete : Rat)
    (h : Vigencia.antesDe inicioPl1765 d = true) :
    afrmmNoDia d n p frete = afrmmSe (naoIncideNorteNordeste d n p) n frete := by
  unfold afrmmNoDia naoIncideNorteNordesteNoDia
  rw [Vigencia.desde_antesDe _ _ _ _ h]

/-- Do início em diante, vale a regra da Lei 15.599/2026. -/
theorem pl1765_depois_vale_a_nova (i d : Vigencia.Data) (n : Navegacao) (p : Bool) (frete : Rat)
    (hi : inicioPl1765 = some i) (h : Vigencia.ateh i d = true) :
    afrmmNoDia d n p frete = afrmmSe (naoIncideNorteNordestePl1765 d n p) n frete := by
  unfold afrmmNoDia naoIncideNorteNordesteNoDia
  rw [hi, Vigencia.desde_depois _ _ _ _ h]

/-- Diesel por rio até Manaus, frete de R$ 10.000: sem adicional em 1º/6/2026; descarregado em
1º/2/2027, depois do prazo, R$ 4.000 (40%). Os dois dias dão o mesmo valor nas duas regras. -/
theorem afrmm_no_dia_diesel :
    afrmmNoDia ⟨2026, 6, 1⟩ .fluvialGraneisLiquidosNorteNordeste true 10000 = 0 ∧
    afrmmNoDia ⟨2027, 2, 1⟩ .fluvialGraneisLiquidosNorteNordeste true 10000 = 4000 := by
  native_decide

end TaxasFederais
