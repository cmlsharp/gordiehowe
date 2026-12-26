-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Std
public import GordieHoweNative.Language.FirstRound
public import GordieHoweNative.Language.ProofForms

/-!
# GordieHowe: the records of a plan's proof format

The records a plan carries for the parts of its proof format other than the published one
(`lib/gordiehowe/compiler/v2_record.h`, `v2_export.h`): the evaluation opening test
(`EvalTest`), the single-hand GKR (`SingleHandGkr`), the product-free commitment with the
Frobenius response (`ProductFree`), a batch's linear terminal (`LinearTerminal`), the seal
(`SealRecord`) and the per-round target (`RoundTarget`), with the shared transcript records
(`ChallengePoint`, `SentMessage`, `Move`) and round charges (`RoundCharge`).

Each part is a tagged alternative whose first constructor is the published form
(`OpeningTestKind.v1`, `GkrForm.twoHand`, `CommitmentForm.products`, `BatchTerminal.products`,
`Seal.none`); the plan's fields default to it (`GordieHowe.Language.Export`).
-/

@[expose] public section

namespace GordieHowe.RealizedProgram.Export

/-! ## Challenge points, messages and round charges -/

/-- **The kind of a challenge point**: `field n` draws `n` field elements, each uniform in `K`;
`outside e` draws one element uniform in `K` outside the elements `e` (the natural `m` names the
field element `m · 1`); `columns t N` draws `t` distinct naturals below `N`; `outsideEach n e`
draws `n` elements, each as `outside e` in turn. -/
inductive ChallengeKind where
  | field (elements : Nat)
  | outside (excluded : List Nat)
  | columns (t N : Nat)
  | outsideEach (elements : Nat) (excluded : List Nat)
  deriving Repr, DecidableEq

/-- **A challenge point** of the Fiat–Shamir transcript: its name, its kind, the number of
points of this form (above one only for the rounds of a single-hand layer or a batch, each after
its round's message), the bytes of one element draw, the point's byte budget, and its grind
bits. A **ground point** (grind bits `w ≥ 1`; `0`: not ground; lib/gordiehowe/v2_record.h:42-58,
printed by compiler/v2_export.h:682) follows the prover's nonce, of nonce width `nonceBytes`
bytes, in the transcript; its first `⌈w / 8⌉` stream bytes are its grind test, which passes iff
their first `w` bits (most significant bit of the first byte first) are zero, and its draws read
the stream after them. The byte budget counts the test's bytes. -/
structure ChallengePoint where
  /-- The name. -/
  name : String
  /-- The kind. -/
  kind : ChallengeKind
  /-- The points of this form. -/
  count : Nat := 1
  /-- The bytes of one element draw. -/
  elementBytes : Nat
  /-- The point's byte budget. -/
  streamBytes : Nat
  /-- The grind bits `w` (`0`: not a ground point; v2_record.h:57). -/
  grind : Nat := 0
  /-- The nonce width in bytes of a ground point (v2_record.h:58). -/
  nonceBytes : Nat := 0
  deriving Repr, DecidableEq

/-- **A sent message**: its name, its field elements and the number of messages of this form
(above one only for the rounds of a batch, each before its round's point). -/
structure SentMessage where
  /-- The name. -/
  name : String
  /-- The field elements. -/
  elements : Nat
  /-- The messages of this form. -/
  count : Nat := 1
  deriving Repr, DecidableEq

/-- **A move of a protocol's transcript**: a challenge point or a sent message. -/
inductive Move where
  | challenge (point : ChallengePoint)
  | message (message : SentMessage)
  deriving Repr, DecidableEq

/-- **The error of a round**: `field num nonzero` is `num / |K| + nonzero / (|K| − 1)`,
`fieldPower num power` is `num / |K| ^ power`, `ratio num den` is `num / den`. -/
inductive RoundError where
  | field (num nonzero : Nat)
  | fieldPower (num power : Nat)
  | ratio (num den : Nat)
  deriving Repr, DecidableEq

/-- **A round charge**: its name, the rounds it counts, each round's error and its grind bits. A
ground point's round (grind bits `w ≥ 1`; `0`: none; lib/gordiehowe/v2_record.h:73-82, printed by
compiler/v2_export.h:701) has each round's error times `2 ^ -w`. -/
structure RoundCharge where
  /-- The name. -/
  name : String
  /-- The rounds. -/
  count : Nat := 1
  /-- Each round's error. -/
  error : RoundError
  /-- The grind bits `w` of a ground point's round (`0`: none; v2_record.h:82). -/
  grind : Nat := 0
  deriving Repr, DecidableEq

/-! ## The evaluation opening test -/

/-- **The leaf of a column**: the salt bytes, the rows hashed, the bytes of an entry, the first
row whose entries the proof holds, the rows it holds and the bytes of an entry in the
subfield. -/
structure LeafLayout where
  /-- The salt bytes. -/
  saltBytes : Nat
  /-- The rows hashed. -/
  rows : Nat
  /-- The bytes of an entry. -/
  elementBytes : Nat
  /-- The first row whose entries the proof holds. -/
  firstSentRow : Nat
  /-- The rows whose entries the proof holds. -/
  sentRows : Nat
  /-- The bytes of an entry in the subfield. -/
  subfieldBytes : Nat
  deriving Repr, DecidableEq

/-- **The evaluation opening test** of a domain (`ligero/ligero_param.h`): the code's positions
`N`, row dimension `k`, batching degree `s`, cutoff `a`, opened columns `t`, blinding cells per
row, cube positions `kappa` and variables `nu`, the first round's challenge, the rows and their
roles, the committed cells, whether the domain has subfield rows, the product and linear
constraints, the leaf, the transcript and the round charges. -/
structure EvalTest where
  /-- The code's positions. -/
  N : Nat
  /-- The row dimension. -/
  k : Nat
  /-- The batching degree. -/
  s : Nat
  /-- The cutoff. -/
  a : Nat
  /-- The opened columns. -/
  t : Nat
  /-- The blinding cells per row. -/
  blinding : Nat
  /-- The cube positions. -/
  kappa : Nat
  /-- The cube variables. -/
  nu : Nat
  /-- The first round's challenge. -/
  firstRound : GordieHowe.FirstRound
  /-- The committed rows. -/
  rows : Nat
  /-- The row of `f*`. -/
  fstar : Nat
  /-- The row of `R`. -/
  maskR : Nat
  /-- The row of `R'`. -/
  maskRPrime : Nat
  /-- The first witness row. -/
  firstWitness : Nat
  /-- The witness rows. -/
  witnessRows : Nat
  /-- The leading witness rows of subfield cells. -/
  prefixRows : Nat
  /-- The committed witness cells. -/
  witnessCells : Nat
  /-- The leading committed cells in the subfield. -/
  prefixCells : Nat
  /-- The mask cells among the prefix cells. -/
  prefixMasks : Nat
  /-- The domain has subfield rows: the evaluation test's column round counts the prefix-row
  term. -/
  subfieldRows : Bool
  /-- The product constraints. -/
  nq : Nat
  /-- The linear constraints. -/
  linearRows : Nat
  /-- The leaf. -/
  leaf : LeafLayout
  /-- The transcript. -/
  transcript : List Move
  /-- The round charges. -/
  rounds : List RoundCharge
  deriving Repr, DecidableEq

/-- **A domain's opening test**: the published one (`v1`) or the evaluation test (`eval`). -/
inductive OpeningTestKind where
  | v1
  | eval (test : EvalTest)
  deriving Repr, DecidableEq

/-! ## The single-hand GKR -/

/-- **A layer of the single-hand GKR**, from the outputs: its rounds `logw`, wires, outputs,
terms, assertion terms, gates with an assertion term, the most assertion terms on one gate, its
index in the certificate (from the inputs) and its challenge points. -/
structure SingleHandLayer where
  /-- The rounds. -/
  logw : Nat
  /-- The wires. -/
  wires : Nat
  /-- The outputs. -/
  outputs : Nat
  /-- The terms. -/
  terms : Nat
  /-- The assertion terms. -/
  assertions : Nat
  /-- The gates with an assertion term. -/
  assertionGates : Nat
  /-- The most assertion terms on one gate. -/
  maxGateAssertions : Nat
  /-- The layer's index in the certificate. -/
  certLayer : Nat
  /-- The challenge points: the weights, the rounds, the terminal. -/
  points : List ChallengePoint
  deriving Repr, DecidableEq

/-- **The single-hand GKR of a domain**: the circuit's outputs, the committed pads and the
committed index of the first, the sent elements, the layers from the outputs and the last
`alpha`. -/
structure SingleHandGkr where
  /-- The circuit's outputs. -/
  outputs : Nat
  /-- The committed pads. -/
  pads : Nat
  /-- The committed index of the first pad. -/
  padStart : Nat
  /-- The sent elements. -/
  messages : Nat
  /-- The layers, from the outputs. -/
  layers : List SingleHandLayer
  /-- The last `alpha`. -/
  lastAlpha : ChallengePoint
  deriving Repr, DecidableEq

/-- **A domain's GKR form**: the published two-hand form (`twoHand`) or the single hand. -/
inductive GkrForm where
  | twoHand
  | singleHand (gkr : SingleHandGkr)
  deriving Repr, DecidableEq

/-! ## The product-free commitment -/

/-- **The Frobenius response** of a domain: its squaring relations, its point, its sent
elements, its committed cells, the squaring-chain stages whose relations it checks and their
base degree. -/
structure FrobeniusRecord where
  /-- The squaring relations. -/
  relations : Nat
  /-- The point. -/
  point : ChallengePoint
  /-- The sent elements. -/
  messageElements : Nat
  /-- The committed cells. -/
  cells : Nat
  /-- The squaring-chain stages whose relations it checks. -/
  stages : Nat := 1
  /-- The base degree of those stages. -/
  baseDegree : Nat := 1
  deriving Repr, DecidableEq

/-- **The product-free commitment** of a domain: its Frobenius response, if it has squaring
chains. -/
structure ProductFree where
  /-- The Frobenius response. -/
  frobenius : Option FrobeniusRecord := none
  deriving Repr, DecidableEq

/-- **A domain's commitment form**: product constraints (`products`) or none (`productFree`). -/
inductive CommitmentForm where
  | products
  | productFree (record : ProductFree)
  deriving Repr, DecidableEq

/-! ## The round target -/

/-- **The exact per-round target**: the half-bit rung (`halfBit`) or the rational
`num / den` (`ratio`). -/
inductive TargetExact where
  | halfBit
  | ratio (num den : Nat)
  deriving Repr, DecidableEq

/-- **The per-round target of a domain**: the half-bit rung `2 ^ -(halfBits / 2)`, the largest
numerators of a round over `|K|` and over `|K| − 1`, the policy (the least skip width), and the
exact target. -/
structure RoundTarget where
  /-- The half-bit rung. -/
  halfBits : Nat
  /-- The largest numerator of a round over `|K|`. -/
  numerator : Nat
  /-- The policy: the least skip width. -/
  minSkipWidth : Nat
  /-- The largest numerator of a round over `|K| − 1`. -/
  nonzeroNumerator : Nat := 0
  /-- The exact target. -/
  exact : TargetExact := .halfBit
  deriving Repr, DecidableEq

/-! ## A batch's terminal and zerocheck point -/

/-- **The linear terminal of a batch**: its operands, degree and merged relations, the first
circuit input and the first committed index of its pad block, and the places of its pads in the
block (skip pads, round pads, the operand pads `p_j`, `p_D`, the top cells and the bit-phase
pads). -/
structure LinearTerminal where
  /-- The operands. -/
  operands : Nat
  /-- The degree. -/
  degree : Nat
  /-- The merged relations. -/
  parts : Nat
  /-- The first circuit input of the pad block. -/
  padInput : Nat
  /-- The committed index of the pad block's first cell. -/
  padStart : Nat
  /-- The skip pads, from offset 0. -/
  skipPads : Nat
  /-- The round pads, after the skip pads. -/
  roundPads : Nat
  /-- The offset of `p_1`. -/
  operandPads : Nat
  /-- The offset of `p_D`. -/
  pD : Nat
  /-- The offset of the first top cell. -/
  pTop : Nat
  /-- The top cells. -/
  topCells : Nat
  /-- The bit-phase pads, after the top cells. -/
  bitPads : Nat
  deriving Repr, DecidableEq

/-- **A batch's terminal**: product cells (`products`) or the linear terminal. -/
inductive BatchTerminal where
  | products
  | linear (terminal : LinearTerminal)
  deriving Repr, DecidableEq

/-! ## The seal -/

/-- **The seal of a plan**: the digest bytes, the version, the labels of the joins and of the
seal, and the domains joined, in order. -/
structure SealRecord where
  /-- The digest bytes. -/
  digestBytes : Nat
  /-- The version. -/
  version : Nat
  /-- The label of a join. -/
  joinLabel : String
  /-- The label of the seal. -/
  sealLabel : String
  /-- The domains joined, in order. -/
  joins : List String
  deriving Repr, DecidableEq

/-- **A plan's seal**: none (`none`) or the seal record. -/
inductive Seal where
  | none
  | sealed (record : SealRecord)
  deriving Repr, DecidableEq

/-! ## The link -/

/-- **A link's step on its odd domain** (C++ `V2DomainRecord::Link`): its transcript after the
GKR sumcheck (the point `eta`, the message `mu`, and the rescalings' point `alpha` when the link
is rescaled) and the masked quotients' bytes. -/
structure LinkRecord where
  /-- The moves in order. -/
  transcript : List Move
  /-- The masked quotients' bytes. -/
  adviceBytes : Nat
  deriving Repr, DecidableEq

/-- **A domain's link circuit** (C++ `V2DomainRecord::link_single`): none (`none`) or the
single-hand GKR of the link circuit on its binary domain. -/
inductive LinkCircuit where
  | none
  | singleHand (gkr : SingleHandGkr)
  deriving Repr, DecidableEq

end GordieHowe.RealizedProgram.Export
