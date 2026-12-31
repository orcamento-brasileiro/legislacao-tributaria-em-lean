import Legislacao.Estados.RO

/-!
# Roraima: ICMS, IPVA, ITCD, previdência e LRF

Textos lidos em 15/12/2026 (detalhes e links em `estados/RR.md`):

- **Código Tributário de Roraima** (Lei 59/1993), PDF consolidado da Sefaz-RR "atualizado até maio
  2025" (o PDF mostra o texto antigo em blocos "Redação anterior" e "Redação original", que não
  usamos): ICMS art. 32, ITCD arts. 76 e 79, IPVA arts. 97, 98 e 100.
- **Regulamento do ICMS** (Decreto 4.335/2001), PDF da Sefaz "atualizado até outubro 2026", art. 46;
  **regulamento do IPVA** (Decreto 1.083/1995, até dezembro de 2025), art. 8º; tabela do IPVA de 2026
  (planilha da Sefaz) e Portaria Conjunta 3/2025 (calendário).
- **UFERR:** tabela da Sefaz (última linha: R$ 517,49 em 2025).
- **Previdência:** LC 301/2021 (arts. 127-A a 127-C da LC 54/2001), PDF assinado no SAPL da
  Assembleia (imagem; lido página a página).
- **STF, ADI 7.118:** ementa registrada no SAPL da Assembleia (telecomunicação a 25%).
- **Dados:** Siconfi, RGF do 3º quadrimestre e RREO do 6º bimestre de 2024 e 2025.
-/

namespace Estados.RR

/-! ## 1. ICMS (Lei 59/1993, art. 32, e Regulamento, art. 46) -/

/-- Art. 32, I, "d": 20% "para as demais mercadorias e serviços", desde 30/3/2023 (Lei 1.767/2022). -/
def geral : Rat := 20 / 100

inductive Produto where
  | geral
  | superfluo     -- "a", 1 a 7: armas, fogos, iates, joias, bebida alcoólica, perfume, fumo: 25%
  | cestaBasica   -- "b": 12% (arroz, feijão, farinha, leite, ovos, peixe, frango, carne...)
  | carroNovo     -- "b", 18: "veículos automotores novos", 12%
  | glp           -- "b", 20: 12%
  | telecom       -- "a", 8: 25% no texto da lei; 17% no regulamento (art. 46, III, "a")
  deriving DecidableEq, Repr

/-- O texto da lei. -/
def aliquotaLei : Produto → Rat
  | .geral => geral
  | .superfluo | .telecom => 25 / 100
  | .cestaBasica | .carroNovo | .glp => 12 / 100

/-- O que a Sefaz aplica: o regulamento põe a telecomunicação a 17% (Decreto 32.806/2022). -/
def aliquotaSefaz : Produto → Rat
  | .telecom => 17 / 100
  | p => aliquotaLei p

/-- **Provado:** nenhuma alíquota passa de 25%: o teto mais baixo do lote (Rondônia chega a 39%). Não
há adicional de fundo de pobreza na lei. -/
theorem maior_aliquota : ∀ p : Produto, aliquotaLei p ≤ 25 / 100 := by
  intro p; cases p <;> native_decide

theorem rondonia_cobra_mais : RO.aliquota .cigarro - aliquotaLei .superfluo = 14 / 100 := by
  native_decide

/-- **Achado: texto morto.** O item 8 da alínea "a" (telecomunicação a 25%) segue no texto
consolidado da Sefaz, mas o STF o declarou inconstitucional na ADI 7.118 (efeitos desde 2024), e o
regulamento já cobra 17%. Num plano de R$ 100: R$ 25 pelo texto, R$ 17 pelo regulamento. -/
theorem telecom_lei_e_sefaz :
    aliquotaLei .telecom > geral ∧ aliquotaSefaz .telecom < geral ∧
    (aliquotaLei .telecom - aliquotaSefaz .telecom) * 100 = 8 := by native_decide

/-- **Vizinhos: o telefone.** Plano de R$ 100: R$ 17 em Boa Vista, R$ 17,50 em Porto Velho, R$ 20 em
Manaus (o que a Sefaz-AM aplica), R$ 19 em Rio Branco. -/
theorem telefone_vizinhos :
    aliquotaSefaz .telecom * 100 = 17 ∧ RO.aliquota .comunicacao * 100 = 35 / 2 ∧
    AM.aliquotaSefaz 2026 .telecom * 100 = 20 ∧ AC.aliquota .telecom * 100 = 19 := by native_decide

/-- **Vizinhos: a cerveja.** Numa compra de R$ 10: R$ 2,50 em Boa Vista, R$ 3,20 em Manaus, R$ 3,60
em Porto Velho, R$ 2,70 em Rio Branco. -/
theorem cerveja_vizinhos :
    aliquotaLei .superfluo * 10 = 5 / 2 ∧ AM.aliquotaSefaz 2026 .fumoBebida * 10 = 32 / 10 ∧
    RO.aliquota .cerveja * 10 = 36 / 10 ∧ AC.aliquota .cerveja * 10 = 27 / 10 := by native_decide

/-- **Achado: carro novo na lista do arroz.** "Veículos automotores novos" pagam 12%, como arroz e
feijão, e menos que a roupa ou o remédio (20%). Num carro de R$ 100 mil, R$ 12 mil em vez de
R$ 20 mil. -/
theorem carro_novo_12 :
    aliquotaLei .carroNovo = aliquotaLei .cestaBasica ∧
    (geral - aliquotaLei .carroNovo) * 100000 = 8000 := by native_decide

/-! ## 2. IPVA (Lei 59/1993, arts. 97, 98 e 100) -/

inductive Veiculo where
  | carro                  -- I: 3% ("veículos de passeio, esporte ou corridas")
  | moto (cc : Nat)        -- II: 2%; art. 98, VIII: isenta até 160 cc
  | caminhao | onibus      -- II: 2%
  | locadora               -- IV: 1%
  | aviao                  -- I: 3% ("aeronaves")
  | terraplanagem          -- III: 0,5%
  deriving DecidableEq, Repr

/-- Art. 100: "as alíquotas **máximas**"; a Sefaz aplica as máximas na tabela de 2026. -/
def aliquotaIpva : Veiculo → Rat
  | .carro | .aviao => 3 / 100
  | .moto cc => if cc ≤ 160 then 0 else 2 / 100
  | .caminhao | .onibus => 2 / 100
  | .locadora => 1 / 100
  | .terraplanagem => 5 / 1000

/-- Art. 97, § 3º: não incide sobre veículos "com mais de 10 (dez) anos de fabricação". -/
def ipva (t : Veiculo) (v : Rat) (anos : Nat) : Rat :=
  if anos > 10 then 0 else aliquotaIpva t * v

/-- **Provado:** cumpre a EC 137 com folga: com 11 anos de fabricação, nenhum veículo paga. -/
theorem cumpre_ec137 (t : Veiculo) (v : Rat) (anos : Nat) (h : anos ≥ 11) : ipva t v anos = 0 := by
  simp only [ipva]; split
  · rfl
  · omega

/-- **Degrau dos 10 anos:** o carro de R$ 30 mil paga R$ 900 com 10 anos de fabricação e nada com 11. -/
theorem degrau_10_anos : ipva .carro 30000 10 = 900 ∧ ipva .carro 30000 11 = 0 := by native_decide

/-- **Degrau da moto:** a de 160 cc de R$ 15 mil não paga; a de 161 cc, R$ 300. -/
theorem degrau_160cc : ipva (.moto 160) 15000 1 = 0 ∧ ipva (.moto 161) 15000 1 = 300 := by
  native_decide

/-- **Achado (nossa leitura): avião de táxi aéreo paga 3%.** O art. 100, I cobra 3% de "aeronaves",
sem a exceção que a Constituição (art. 155, § 6º, III, "a", desde a EC 132) faz para as agrícolas e
as de operador certificado para serviço a terceiros; a isenção do art. 98, I só pega veículo que
"apenas transite dentro dos limites das propriedades agrícolas". Avião de R$ 5 milhões: R$ 150 mil. -/
theorem aviao_paga : ipva .aviao 5000000 1 = 150000 := by native_decide

/-- **Vizinhos: o carro.** O de R$ 80 mil paga R$ 2.400 em Boa Vista e em Porto Velho e R$ 1.600 em
Manaus e em Rio Branco. Com 11 anos: nada em Boa Vista, R$ 2.400 em Porto Velho (lá a linha é 15
anos), R$ 1.600 em Manaus. -/
theorem carro_vizinhos :
    ipva .carro 80000 1 = 2400 ∧ RO.ipva (.carro 1600) 80000 1 = 2400 ∧
    AM.ipva 2026 (.carro 1600) 80000 1 = 1600 ∧ AC.ipvaLei false .carro 80000 1 = 1600 ∧
    ipva .carro 80000 11 = 0 ∧ RO.ipva (.carro 1600) 80000 11 = 2400 ∧
    AM.ipva 2026 (.carro 1600) 80000 11 = 1600 := by native_decide

/-! ## 3. ITCD (Lei 59/1993, arts. 76 e 79) -/

/-- UFERR de 2025 (tabela da Sefaz; a de 2026 não estava publicada lá). -/
def uferr : Rat := 51749 / 100

/-- Art. 79: "A alíquota do imposto é de 4% (quatro por cento), independentemente da natureza do
ato." Art. 76, VII: isenta a herança ou doação "cujo valor seja inferior a 50 UFERRS". -/
def itcd (b : Rat) : Rat := if b < 50 * uferr then 0 else 4 / 100 * b

/-- **Achado: não é progressivo.** A Constituição (art. 155, § 1º, VI, desde a EC 132) diz que o
ITCMD "será progressivo em razão do valor do quinhão". Em Roraima, R$ 200 mil e R$ 2 milhões pagam
os mesmos 4%. -/
theorem nao_progressivo : itcd 2000000 / 2000000 = itcd 200000 / 200000 := by native_decide

/-- **Degrau da isenção:** R$ 25.874,49 não paga; R$ 25.874,50 paga R$ 1.034,98. -/
theorem degrau_isencao :
    50 * uferr = 2587450 / 100 ∧ itcd (2587449 / 100) = 0 ∧ itcd (2587450 / 100) = 103498 / 100 := by
  native_decide

theorem itcd_ate_4 (b : Rat) (hb : 0 ≤ b) : itcd b ≤ 4 / 100 * b := by
  simp only [itcd]; split <;> grind

/-- **Vizinhos:** herança de R$ 1 milhão: R$ 40.000 em Boa Vista e em Porto Velho, R$ 38.000 em Rio
Branco, nada em Manaus. De R$ 100 mil: R$ 4.000 em Boa Vista, R$ 2.000 em Porto Velho. -/
theorem heranca_vizinhos :
    itcd 1000000 = 40000 ∧ RO.itcd 1000000 = 40000 ∧ AC.heranca 1000000 = 38000 ∧
    AM.herancaA 1000000 = 0 ∧ itcd 100000 = 4000 ∧ RO.itcd 100000 = 2000 := by native_decide

/-! ## 4. Previdência dos servidores (LC 54/2001, arts. 127-A a 127-C, pela LC 301/2021) -/

def faixasRpps : List (Rat × Rat) :=
  [(5000, 11/100), (7500, 115/1000), (12000, 12/100), (16000, 125/1000), (19000, 13/100),
   (35000, 135/1000)]

/-- Art. 127-A: 11% até R$ 5.000, subindo meio ponto por faixa até 14% acima de R$ 35.000, "cada
alíquota sobre a faixa de valores compreendida nos respectivos limites" (§ 4º). Os limites são
valores fixos em reais, sem correção. -/
def servidor (s : Rat) : Rat := Patrimonio.porFaixas 0 faixasRpps (14 / 100) s

/-- Art. 127-C: o Estado paga 14,5%. -/
def estado (s : Rat) : Rat := 145 / 1000 * s

theorem servidor_ate_14 (s : Rat) : servidor s ≤ 14 / 100 * max 0 s := by
  have := Patrimonio.respeita_teto (14/100) faixasRpps 0 (14/100) s
    (by simp only [Patrimonio.Valida, faixasRpps]; native_decide) (by grind) (by grind)
  simp only [servidor]; rwa [show s - 0 = s by grind] at this

theorem estado_paga_mais (s : Rat) (h : 0 ≤ s) : servidor s ≤ estado s := by
  have := servidor_ate_14 s; simp only [estado]; grind

/-- **Entre R$ 6.940 e R$ 8.755, o servidor paga menos que o empregado do setor privado.**
No teto do INSS (R$ 8.475,55): R$ 954,57 do servidor de Roraima, R$ 988,09 do empregado no INSS.
Com R$ 5 mil, o servidor paga mais (R$ 550 contra R$ 501,51). A EC 103 (art. 9º, § 4º) diz que a
alíquota do Estado não pode ficar abaixo da do INSS nem quando não há déficit, mas a conta é da soma
de todos, não de cada salário (Portaria MTP 1.467/2022, art. 11, § 1º, II, "b"); não temos a folha
para fazê-la. -/
theorem abaixo_do_inss :
    servidor Inss.teto < Inss.empregado Inss.teto ∧
    Inss.empregado Inss.teto - servidor Inss.teto > 3352 / 100 ∧
    servidor 5000 = 550 ∧ servidor 5000 > Inss.empregado 5000 ∧
    servidor 6940 < Inss.empregado 6940 ∧ servidor 8755 > Inss.empregado 8755 := by native_decide

/-- **E abaixo da União nos salários altos:** com R$ 40 mil, R$ 5.127,50 em Roraima contra a tabela
da União (`Rpps.faixas`), que sobe até 22%. Com déficit atuarial, a tabela de Roraima não passaria
pela Portaria 1.467 (art. 11, § 1º, II, "a"), que pede uma arrecadação de pelo menos 14%: aqui ninguém
chega a pagar 14% (`ninguem_chega_a_14`). Não sabemos se há déficit atuarial. -/
theorem abaixo_da_uniao : servidor 40000 = 512750 / 100 ∧ servidor 40000 < Rpps.faixas 40000 := by
  native_decide

theorem ninguem_chega_a_14 (s : Rat) (h : 0 < s) : servidor s < 14 / 100 * s := by
  simp only [servidor, faixasRpps, Patrimonio.porFaixas]
  grind

/-- Aposentado e pensionista (art. 127-A, § 5º, e 127-B): pagam sobre o que passa do teto do INSS,
com a alíquota "igual" à dos ativos. **Duas leituras:** (A) a tabela sobre o provento inteiro, menos
a tabela no teto; (B) a tabela só sobre a parte acima do teto, começando de 11%. -/
def aposentadoA (s : Rat) : Rat := if s ≤ Inss.teto then 0 else servidor s - servidor Inss.teto
def aposentadoB (s : Rat) : Rat := if s ≤ Inss.teto then 0 else servidor (s - Inss.teto)

/-- Aposentado de R$ 10 mil: R$ 182,93 (A) ou R$ 167,69 (B) em Boa Vista; R$ 213,42 em Manaus;
R$ 719,18 em Porto Velho. -/
theorem aposentado_vizinhos :
    aposentadoA 10000 > 18293 / 100 ∧ aposentadoA 10000 < 18294 / 100 ∧
    aposentadoB 10000 > 16768 / 100 ∧ aposentadoB 10000 < 16769 / 100 ∧
    AM.aposentado false 10000 = 213423 / 1000 ∧ RO.aposentado true 10000 = 71918 / 100 := by
  native_decide

/-! ## 5. Pessoal, dívida, saúde e educação: os números de 2025 (Siconfi) -/

def dtp2025 : Rat := 384326432603 / 100
def rcl2025 : Rat := 857960671509 / 100
def dtp2024 : Rat := 366238557150 / 100
def rcl2024 : Rat := 774699600726 / 100

/-- **Achado (o órgão declara): pessoal acima do alerta em 2025 e do prudencial em 2024.** 44,80% em
2025 (alerta em 44,1%); 47,27% em 2024 (prudencial em 46,55%, que proíbe aumento e contratação). -/
theorem pessoal :
    dtp2025 > 90 / 100 * (49 / 100 * rcl2025) ∧ dtp2025 < 95 / 100 * (49 / 100 * rcl2025) ∧
    dtp2024 > 95 / 100 * (49 / 100 * rcl2024) ∧ dtp2024 < 49 / 100 * rcl2024 := by native_decide

def dcl2025 : Rat := 81678315593 / 100
def rclDivida2025 : Rat := 858788565263 / 100

theorem divida_2025 : dcl2025 < 2 * rclDivida2025 ∧ dcl2025 < 96 / 1000 * rclDivida2025 := by
  native_decide

/-- Primário de 2025: R$ 166,9 milhões, acima da meta de −R$ 45,8 milhões. -/
theorem primario_2025 : (16692474816 / 100 : Rat) > -45830432 := by native_decide

/-- Educação 25,68% (gasto declarado R$ 2.141.942.476,49): folga entre R$ 56 e R$ 57,2 milhões. -/
def educacao2025 : Rat := 214194247649 / 100

theorem folga_educacao :
    PE.folga educacao2025 (25675 / 1000) > 56000000 ∧
    PE.folga educacao2025 (25685 / 1000) < 57200000 := by native_decide

end Estados.RR
