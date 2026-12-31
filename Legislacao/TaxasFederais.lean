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

/-! ## PL 2.331/2022 (Lei 15.616/2026): Condecine sobre streaming

Mudança feita pelo PL 2.331/2022 na MP 2.228-1/2001 (art. 12 do PL: arts. 32, IV; 33, IV e § 3º,
III; 33-B; 33-C; 35, VI; 36, VIII; 40, V; e Anexo I). Texto lido em 31/12/2026: a lei publicada no
Diário Oficial de 29/12/2026 (edição extra 244-C), em
https://legis.senado.leg.br/norma/44774540/publicacao/44776615.

Vetos no art. 12 (Mensagem 1.023/2026, em
https://legis.senado.leg.br/norma/44775452/publicacao/44775464): art. 33-C, II, e art. 33-D,
parágrafo único. As contas daqui não dependem deles: o limite de 60% está no caput do art. 33-C.

O que muda:
- art. 32, IV: novo fato gerador, "a prestação, ao mercado brasileiro, de serviço de vídeo sob
  demanda, de plataforma de compartilhamento de conteúdo audiovisual e de televisão por aplicação de
  internet", "não constituindo hipótese adicional de incidência da Condecine o pagamento, o crédito,
  o emprego, a remessa ou a entrega, aos produtores, distribuidores ou intermediários no exterior";
- art. 33-B: a base é "a receita bruta anual decorrente da prestação dos serviços", "incluídas as
  receitas advindas da comercialização de publicidade", sem "os tributos indiretos sobre ela
  incidentes", com as "alíquotas progressivas" do Anexo I;
- Anexo I: vídeo sob demanda e televisão por aplicação de internet pagam 0% abaixo do teto do
  Simples (LC 123/2006, art. 3º, II: R$ 4,8 milhões), 1,5% menos R$ 60 mil até 20 vezes esse teto
  (R$ 96 milhões) e 3% menos R$ 1,2 milhão daí para cima; plataformas de compartilhamento pagam de
  0,1% a 0,8%, em seis faixas;
- art. 33-C: vídeo sob demanda e televisão por aplicação podem deduzir "até o limite de 60%" da
  contribuição o que gastaram no ano anterior em direitos de "conteúdos brasileiros independentes"
  (inciso I);
- art. 40, V: a Condecine fica reduzida a "50%" quando o catálogo tem "mais de 50% (cinquenta por
  cento) de conteúdo classificado como audiovisual brasileiro";
- art. 33, § 3º, III, e art. 36, VIII: devida a cada ano, paga até 31 de março do ano seguinte.

Ficam de fora da lei (art. 3º), entre outros: vídeo acessório a outro serviço, canais de TV aberta
e paga transmitidos ao mesmo tempo, jornalismo, jogos, aulas, esporte e conteúdo religioso.

Começa "após decorrido 1 (um) ano de sua publicação oficial" (art. 18): `inicioVigenciaPl2331`. -/

def situacaoPl2331 : String := "Lei nº 15.616 de 29/12/2026, publicada em 29/12/2026" -- @situacao pl-2331-2022
/-- Dia da publicação no Diário Oficial. -/
def inicioPl2331 : Option Vigencia.Data := some ⟨2026, 12, 29⟩ -- @publicacao pl-2331-2022

-- @dispositivos pl-2331-2022: art18
/-- Art. 18: vale no dia seguinte ao fim do prazo de um ano (`Vigencia.umAnoApos`). -/
def inicioVigenciaPl2331 : Option Vigencia.Data := inicioPl2331.map Vigencia.umAnoApos
-- @fim

-- @dispositivos pl-2331-2022: art12
/-- Os três serviços do novo art. 32, IV, da MP 2.228-1. -/
inductive ServicoInternet where
  | videoSobDemanda
  | tvPorAplicacao
  | compartilhamento
  deriving DecidableEq

/-- O teto da receita bruta da empresa de pequeno porte (LC 123/2006, art. 3º, II), que o Anexo I
usa como régua. -/
def tetoSimples : Rat := 4800000

/-- **Anexo I, "Tabela Progressiva Anual":** a Condecine do ano sobre a receita bruta `r` do serviço
(art. 33-B), já sem os tributos indiretos. Alíquota vezes a receita, menos a parcela a deduzir. -/
def condecineInternetTabela : ServicoInternet → Rat → Rat
  | .compartilhamento, r =>
    if r ≤ 4800000 then 0
    else if r ≤ 24000000 then r * (1/1000) - 4800
    else if r ≤ 100000000 then r * (2/1000) - 28800
    else if r ≤ 250000000 then r * (4/1000) - 228800
    else if r ≤ 350000000 then r * (6/1000) - 728800
    else r * (8/1000) - 1428800
  | _, r =>
    if r < tetoSimples then 0
    else if r < 20 * tetoSimples then r * (15/1000) - 60000
    else r * (3/100) - 1200000

/-- **Art. 40, V:** reduzida a 50% quando mais da metade do catálogo é conteúdo brasileiro (cada
capítulo ou episódio conta como uma obra). -/
def reducaoCatalogoBrasileiro (maisDaMetadeBrasileiro : Bool) (v : Rat) : Rat :=
  if maisDaMetadeBrasileiro then v * (50/100) else v

/-- **Art. 33-C, caput e I:** vídeo sob demanda e televisão por aplicação deduzem as despesas do ano
anterior com conteúdo brasileiro independente, até 60% da contribuição devida. Plataformas de
compartilhamento não deduzem. -/
def deducaoPl2331 (s : ServicoInternet) (devida despesas : Rat) : Rat :=
  if s = .compartilhamento then 0 else min despesas (devida * (60/100))

/-- **Nossa leitura** (não é fato) do art. 33-B, do art. 33-C, do art. 40, V, e do Anexo I: a
Condecine que o serviço `s` paga no ano sobre a receita bruta `r`, com `despesas` dedutíveis do ano
anterior. Lemos que a redução do art. 40 vem antes e que a dedução de 60% é sobre o valor já
reduzido; o texto não diz a ordem. -/
def condecineInternet (s : ServicoInternet) (r despesas : Rat) (maisDaMetadeBrasileiro : Bool) :
    Rat :=
  let devida := reducaoCatalogoBrasileiro maisDaMetadeBrasileiro (condecineInternetTabela s r)
  devida - deducaoPl2331 s devida despesas

/-- **Nossa leitura** (não é fato) do art. 32, IV, parte final: o que o serviço paga ao exterior por
filmes e séries que oferece deixa de pagar os 11% do parágrafo único do art. 32; o resto continua. -/
def condecineRemessaPl2331 (doServicoInternet : Bool) (v : Rat) : Rat :=
  if doServicoInternet then 0 else condecineRemessa v

/-- **Abaixo do teto do Simples, zero:** um serviço de vídeo que fatura R$ 4 milhões por ano não paga. -/
theorem pl2331_pequeno_nao_paga :
    condecineInternet .videoSobDemanda 4000000 0 false = 0 ∧
      condecineInternet .compartilhamento 4800000 0 false = 0 := by native_decide

/-- **R$ 10 milhões de receita no ano:** 1,5% dá R$ 150 mil, menos R$ 60 mil: R$ 90 mil (R$ 0,90 de
cada R$ 100). Com mais da metade do catálogo brasileiro, a metade: R$ 45 mil. -/
theorem pl2331_dez_milhoes :
    condecineInternet .videoSobDemanda 10000000 0 false = 90000 ∧
      condecineInternet .videoSobDemanda 10000000 0 true = 45000 := by native_decide

/-- **R$ 1 bilhão de receita no ano:** 3% dá R$ 30 milhões, menos R$ 1,2 milhão: R$ 28,8 milhões
(R$ 2,88 de cada R$ 100). Se a empresa gastou R$ 20 milhões no ano anterior com produções
brasileiras independentes, deduz só 60% de R$ 28,8 milhões (R$ 17,28 milhões) e paga R$ 11,52
milhões. -/
theorem pl2331_um_bilhao :
    condecineInternet .videoSobDemanda 1000000000 0 false = 28800000 ∧
      condecineInternet .videoSobDemanda 1000000000 20000000 false = 11520000 ∧
      condecineInternet .tvPorAplicacao 1000000000 0 false = 28800000 := by native_decide

/-- **Plataforma de compartilhamento (vídeos de usuários):** R$ 50 milhões pagam 0,2% menos
R$ 28,8 mil = R$ 71,2 mil; R$ 1 bilhão paga 0,8% menos R$ 1.428.800 = R$ 6.571.200 (R$ 0,66 de cada
R$ 100). Gastos com produção brasileira não abatem nada. -/
theorem pl2331_compartilhamento :
    condecineInternet .compartilhamento 50000000 0 false = 71200 ∧
      condecineInternet .compartilhamento 1000000000 0 false = 6571200 ∧
      condecineInternet .compartilhamento 1000000000 20000000 false = 6571200 := by native_decide

/-- **Na tabela das plataformas de compartilhamento não há degrau:** nas trocas de faixa, as duas
contas dão o mesmo valor (em R$ 24 milhões, R$ 19.200 pelas duas). -/
theorem pl2331_compartilhamento_sem_degrau :
    (24000000 : Rat) * (1/1000) - 4800 = 24000000 * (2/1000) - 28800 ∧
      (100000000 : Rat) * (2/1000) - 28800 = 100000000 * (4/1000) - 228800 ∧
      (250000000 : Rat) * (4/1000) - 228800 = 250000000 * (6/1000) - 728800 ∧
      (350000000 : Rat) * (6/1000) - 728800 = 350000000 * (8/1000) - 1428800 := by native_decide

/-- **Na tabela do vídeo sob demanda há degraus:** com R$ 4,8 milhões, R$ 12 mil (abaixo, zero); com
R$ 95 milhões, R$ 1.365.000; com R$ 96 milhões (20 vezes o teto do Simples), R$ 1.680.000. -/
theorem pl2331_degraus_video :
    condecineInternet .videoSobDemanda 4800000 0 false = 12000 ∧
      condecineInternet .videoSobDemanda 95000000 0 false = 1365000 ∧
      condecineInternet .videoSobDemanda 96000000 0 false = 1680000 := by native_decide

/-- **A dedução nunca passa de 60%:** no vídeo sob demanda e na televisão por aplicação, quem deduz
paga pelo menos 40% da contribuição devida. -/
theorem pl2331_paga_pelo_menos_40 (s : ServicoInternet) (r despesas : Rat) (b : Bool)
    (hs : s ≠ .compartilhamento) :
    condecineInternet s r despesas b ≥
      reducaoCatalogoBrasileiro b (condecineInternetTabela s r) * (40/100) := by
  unfold condecineInternet deducaoPl2331
  generalize reducaoCatalogoBrasileiro b (condecineInternetTabela s r) = x
  simp only [hs, ite_false, ge_iff_le, Rat.min_def]
  split <;> grind

/-- R$ 1 milhão pago a um estúdio de fora por uma série oferecida no streaming: deixa de pagar os
R$ 110 mil do art. 32, parágrafo único; um filme comprado para o cinema continua pagando. -/
theorem pl2331_remessa :
    condecineRemessaPl2331 true 1000000 = 0 ∧ condecineRemessaPl2331 false 1000000 = 110000 := by
  native_decide
-- @fim

/-- **A Condecine do serviço de internet no dia `d`:** antes do início da mudança feita pelo
PL 2.331/2022, a MP 2.228-1 não tinha fato gerador para essa receita (zero); dali em diante, a
tabela do Anexo I (`condecineInternet`). -/
def condecineInternetNoDia (d : Vigencia.Data) (s : ServicoInternet) (r despesas : Rat)
    (maisDaMetadeBrasileiro : Bool) : Rat :=
  Vigencia.desde inicioVigenciaPl2331 d (condecineInternet s r despesas maisDaMetadeBrasileiro) 0

/-- **A Condecine sobre pagamentos ao exterior no dia `d`:** a regra anterior (11% sobre tudo,
`condecineRemessa`) até o início da mudança feita pelo PL 2.331/2022; dali em diante, sem os
pagamentos ligados aos serviços de internet (`condecineRemessaPl2331`). -/
def condecineRemessaNoDia (d : Vigencia.Data) (doServicoInternet : Bool) (v : Rat) : Rat :=
  Vigencia.desde inicioVigenciaPl2331 d (condecineRemessaPl2331 doServicoInternet v)
    (condecineRemessa v)

/-- Antes do início da mudança feita pelo PL 2.331/2022, vale a regra anterior: nada sobre a
receita do streaming, e 11% sobre o que se paga ao exterior. -/
theorem pl2331_antes (d : Vigencia.Data) (s : ServicoInternet) (r despesas v : Rat) (b c : Bool)
    (h : Vigencia.antesDe inicioVigenciaPl2331 d = true) :
    condecineInternetNoDia d s r despesas b = 0 ∧
      condecineRemessaNoDia d c v = condecineRemessa v :=
  ⟨Vigencia.desde_antesDe _ _ _ _ h, Vigencia.desde_antesDe _ _ _ _ h⟩

end TaxasFederais
