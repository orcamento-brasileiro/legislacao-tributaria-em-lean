/-!
# Quem pode receber o quê, mesmo estando irregular

Textos lidos em 15/12/2026 (Planalto e Constituição compilada):

- LRF (LC 101/2000), art. 25: transferência voluntária é a que "não decorra de determinação
  constitucional, legal ou os destinados ao Sistema Único de Saúde"; o § 1º, IV pede adimplência,
  mínimos de saúde e educação e limites (dívida, pessoal); o § 3º tira das sanções de suspensão
  da própria LRF "ações de educação, saúde e assistência social".
- LRF, art. 23, § 3º, I e LC 178/2021, art. 15: quem passa do limite de pessoal fica sem
  transferências voluntárias.
- LRF, art. 65, § 1º, "d" e § 2º: calamidade reconhecida pelo Congresso dispensa a exigência,
  só para os atos ligados à calamidade.
- Constituição, art. 166, § 16: a transferência das emendas individuais e de bancada
  "independerá da adimplência do ente".
- ADCT, art. 116, § 7º (EC 136/2025): o município excluído do parcelamento com a Previdência
  "ficará impedido de receber transferências voluntárias da União, inclusive de emendas
  parlamentares".
- Lei 9.504/1997, art. 73, VI, "a": nos três meses antes da eleição, nada de transferência
  voluntária, salvo obra ou serviço já em andamento com cronograma, e emergência ou calamidade.
- Lei 11.578/2007, art. 1º e Decreto 11.855/2023, art. 1º, § 1º: o PAC é transferência
  obrigatória e não depende de adimplência.
- Lei 12.340/2010, art. 4º: os repasses de defesa civil são obrigatórios.

O modelo escolhe uma leitura onde o texto deixa dúvida, e diz qual. As provas valem para o
modelo, não para a interpretação jurídica.
-/

namespace Repasses

/-- De onde vem o dinheiro. -/
inductive Origem where
  | constitucional  -- FPM, cotas: determinação constitucional
  | sus             -- fundo a fundo da saúde
  | pac             -- Lei 11.578/2007
  | defesaCivil     -- Lei 12.340/2010
  | emenda          -- individual, de bancada ou "Pix" (art. 166, §§ 11, 12 e 166-A)
  | voluntaria      -- convênio, contrato de repasse: o resto
  deriving DecidableEq, Repr

inductive Area where
  | saude | educacao | assistencia | outra
  deriving DecidableEq, Repr

structure Repasse where
  origem : Origem
  area : Area
  ligadoCalamidade : Bool := false
  obraEmAndamento : Bool := false  -- com cronograma, antes do período eleitoral
  deriving Repr

/-- A situação da prefeitura. -/
structure Situacao where
  pessoalAcima : Bool := false          -- LRF art. 23, § 3º; LC 178
  inadimplente : Bool := false          -- LRF art. 25, § 1º, IV, "a"
  minimosDescumpridos : Bool := false   -- LRF art. 25, § 1º, IV, "b"
  excluidoParcelamento : Bool := false  -- ADCT art. 116, § 7º
  periodoEleitoral : Bool := false      -- Lei 9.504, art. 73, VI, "a"
  calamidadeCongresso : Bool := false   -- LRF art. 65, § 1º
  emergencia : Bool := false            -- Lei 9.504, art. 73, VI, "a", parte final
  deriving Repr

/-- Onde dois textos brigam: a emenda a quem foi excluído do parcelamento. O art. 166, § 16 diz
que ela não depende de adimplência; o ADCT, art. 116, § 7º (mais novo e mais específico) diz que
o município fica impedido "inclusive de emendas parlamentares". -/
inductive Leitura where
  | adctPrevalece   -- a regra nova e específica vence
  | par16Prevalece  -- a emenda continua livre
  deriving DecidableEq, Repr

/-- Transferência voluntária no sentido da LRF, art. 25: não vem da Constituição nem da lei e não
é do SUS. Leitura do modelo: dinheiro voluntário para a saúde conta como do SUS. -/
def ehVoluntaria (r : Repasse) : Bool :=
  r.origem == .voluntaria && r.area != .saude

/-- LRF, art. 25, § 3º: educação, saúde e assistência social escapam das sanções da LRF. -/
def protegidaLrf (r : Repasse) : Bool :=
  r.area == .saude || r.area == .educacao || r.area == .assistencia

/-- Sanções da própria LRF: pessoal, adimplência e mínimos. A calamidade reconhecida pelo
Congresso dispensa, só para o que é ligado a ela (art. 65, §§ 1º e 2º). -/
def bloqueioLrf (r : Repasse) (s : Situacao) : Bool :=
  ehVoluntaria r && !protegidaLrf r
    && (s.pessoalAcima || s.inadimplente || s.minimosDescumpridos)
    && !(s.calamidadeCongresso && r.ligadoCalamidade)

/-- ADCT, art. 116, § 7º. Vale para as voluntárias e, na leitura `adctPrevalece`, para as
emendas fora da saúde (a emenda da saúde vai fundo a fundo, pelo SUS). O § 3º do art. 25 da LRF
não protege aqui: ele só fala das sanções "constantes desta Lei Complementar". -/
def bloqueioParcelamento (l : Leitura) (r : Repasse) (s : Situacao) : Bool :=
  s.excluidoParcelamento
    && (ehVoluntaria r || (l == .adctPrevalece && r.origem == .emenda && r.area != .saude))

/-- Lei 9.504, art. 73, VI, "a". Leitura do modelo: a emenda, que o art. 166, § 16 chama de
transferência obrigatória, fica de fora. -/
def bloqueioEleitoral (r : Repasse) (s : Situacao) : Bool :=
  s.periodoEleitoral && ehVoluntaria r && !r.obraEmAndamento
    && !(s.emergencia || r.ligadoCalamidade)

/-- A regra inteira: a prefeitura pode receber? -/
def podeReceber (l : Leitura) (r : Repasse) (s : Situacao) : Bool :=
  !(bloqueioLrf r s || bloqueioParcelamento l r s || bloqueioEleitoral r s)

/-! ## O que a regra garante -/

/-- O dinheiro que vem da Constituição, do SUS, do PAC e da defesa civil chega sempre, seja qual
for a situação da prefeitura. -/
theorem obrigatorias_sempre (l : Leitura) (r : Repasse) (s : Situacao)
    (h : r.origem = .constitucional ∨ r.origem = .sus ∨ r.origem = .pac
      ∨ r.origem = .defesaCivil) :
    podeReceber l r s = true := by
  rcases h with h | h | h | h <;>
    simp [podeReceber, bloqueioLrf, bloqueioParcelamento, bloqueioEleitoral, ehVoluntaria, h]

/-- Nada para a saúde é barrado, em nenhuma leitura. -/
theorem saude_sempre (l : Leitura) (r : Repasse) (s : Situacao) (h : r.area = .saude) :
    podeReceber l r s = true := by
  simp [podeReceber, bloqueioLrf, bloqueioParcelamento, bloqueioEleitoral, ehVoluntaria, h]

/-- A emenda nunca é barrada por pessoal, inadimplência, mínimos ou eleição. -/
theorem emenda_so_parcelamento (l : Leitura) (r : Repasse) (s : Situacao)
    (h : r.origem = .emenda) (hp : s.excluidoParcelamento = false) :
    podeReceber l r s = true := by
  simp [podeReceber, bloqueioLrf, bloqueioParcelamento, bloqueioEleitoral, ehVoluntaria, h, hp]

/-- Prefeitura que está em dia com tudo e fora do período eleitoral recebe qualquer coisa. -/
theorem regular_recebe_tudo (l : Leitura) (r : Repasse) :
    podeReceber l r {} = true := by
  simp [podeReceber, bloqueioLrf, bloqueioParcelamento, bloqueioEleitoral]

/-- Passar do limite de pessoal só barra o convênio comum fora de saúde, educação e
assistência: é exatamente o que o cruzamento com o Portal deve contar. -/
theorem pessoal_so_barra_voluntaria_comum (l : Leitura) (r : Repasse) :
    podeReceber l r { pessoalAcima := true } = false ↔
      (r.origem = .voluntaria ∧ r.area = .outra) := by
  rcases r with ⟨o, a, c, ob⟩
  cases o <;> cases a <;>
    simp [podeReceber, bloqueioLrf, bloqueioParcelamento, bloqueioEleitoral, ehVoluntaria,
      protegidaLrf]

/-- Para o cruzamento, inadimplência (CAUC, itens 1 e 2) e mínimo descumprido (CAUC, itens 5.1 e
5.2) barram exatamente o mesmo que o limite de pessoal. Por isso a mesma tabela serve aos três. -/
theorem mesma_tabela (l : Leitura) (r : Repasse) :
    podeReceber l r { inadimplente := true } = podeReceber l r { pessoalAcima := true } ∧
      podeReceber l r { minimosDescumpridos := true } = podeReceber l r { pessoalAcima := true } := by
  simp [podeReceber, bloqueioLrf, bloqueioParcelamento, bloqueioEleitoral]

/-! ## Onde os textos brigam ou surpreendem -/

/-- O conflito: uma emenda de obra a um município excluído do parcelamento. As duas leituras dão
respostas opostas, e o modelo não consegue escolher sem decidir qual texto vence. -/
theorem conflito_emenda_parcelamento :
    let r : Repasse := { origem := .emenda, area := .outra }
    let s : Situacao := { excluidoParcelamento := true }
    podeReceber .adctPrevalece r s = false ∧ podeReceber .par16Prevalece r s = true := by
  decide

/-- O § 3º do art. 25 da LRF não protege a educação de tudo: um convênio de educação a um
município excluído do parcelamento, ou no período eleitoral, é barrado. -/
theorem educacao_nem_sempre :
    let r : Repasse := { origem := .voluntaria, area := .educacao }
    let irregular : Situacao :=
      { pessoalAcima := true, inadimplente := true, minimosDescumpridos := true }
    podeReceber .par16Prevalece r { excluidoParcelamento := true } = false ∧
      podeReceber .par16Prevalece r { periodoEleitoral := true } = false ∧
      podeReceber .par16Prevalece r irregular = true := by
  decide

/-- A calamidade reconhecida só pela Assembleia não libera nada; a do Congresso libera só o que
é ligado a ela. -/
theorem calamidade_so_ligada :
    let s : Situacao := { pessoalAcima := true, calamidadeCongresso := true }
    podeReceber .adctPrevalece { origem := .voluntaria, area := .outra, ligadoCalamidade := true } s
        = true ∧
      podeReceber .adctPrevalece { origem := .voluntaria, area := .outra } s = false := by
  decide

/-! ## A tabela para o cruzamento

Para cada origem e área, se pode receber quem passou do limite de pessoal. O `voluntarias.py`
lê esta tabela (gerada por `lake env lean --run tabela_repasses.lean`). -/

def origens : List Origem := [.constitucional, .sus, .pac, .defesaCivil, .emenda, .voluntaria]
def areas : List Area := [.saude, .educacao, .assistencia, .outra]

def nomeOrigem : Origem → String
  | .constitucional => "constitucional" | .sus => "sus" | .pac => "pac"
  | .defesaCivil => "defesaCivil" | .emenda => "emenda" | .voluntaria => "voluntaria"

def nomeArea : Area → String
  | .saude => "saude" | .educacao => "educacao" | .assistencia => "assistencia" | .outra => "outra"

/-- JSON: {"origem/area": true se pode receber}, para a prefeitura acima do limite de pessoal. -/
def tabelaPessoal : String :=
  let acima : Situacao := { pessoalAcima := true }
  let itens := origens.flatMap fun o => areas.map fun a =>
    let pode := podeReceber .adctPrevalece (Repasse.mk o a false false) acima
    s!"\"{nomeOrigem o}/{nomeArea a}\": {pode}"
  "{" ++ ", ".intercalate itens ++ "}"

end Repasses
