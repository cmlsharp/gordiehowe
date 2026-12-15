-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.Export

/-!
# GordieHowe: Boolean checks of a plan's proof-format records

Syntactic conditions the reader imposes on a plan's proof-format records
(`GordieHoweNative.Language.ExportRecords`), as Boolean functions: relations between their
numbers for the evaluation test (`EvalTest.validB`), the single-hand GKR
(`SingleHandGkr.validB`), a batch (`Batch.linearValidB`), the Frobenius record
(`FrobeniusRecord.validB`) and the charges (`Domain.chargesAgreeB`), and the refusal of record
forms the formalization does not read (`Domain.modeledB`, `Plan.modeledB`). `Plan.formatValidB`
is their conjunction over a plan. Each docstring lists what is checked and what is not; none
states a property of the proof system a plan describes.
-/

@[expose] public section

namespace GordieHowe.RealizedProgram.Export

/-- **Every excluded element is `0` or `1`.** -/
def excludedValidB (e : List Nat) : Bool := e.all fun m => m == 0 || m == 1

/-- **A natural is a power of two.** -/
def isPowTwoB (n : Nat) : Bool := n != 0 && n &&& (n - 1) == 0

/-- **The challenge kind's excluded elements are `0` or `1`.** -/
def ChallengeKind.validB : ChallengeKind → Bool
  | .outside e => excludedValidB e
  | .outsideEach _ e => excludedValidB e
  | _ => true

/-- **The excluded elements of every challenge point of a transcript are `0` or `1`.** -/
def movesValidB (ms : List Move) : Bool :=
  ms.all fun
    | .challenge p => p.kind.validB
    | .message _ => true

/-- **The evaluation test's records satisfy the reader's relations** that the per-export check
of the numbers (`Export.Domain.statesEvalB`) does not state: no product constraint, the prefix
rows within the witness rows, and the transcript's excluded elements `0` or `1`. The check is a
syntactic condition of the reader; it states no property of the opening test. -/
def EvalTest.validB (e : EvalTest) : Bool :=
  e.nq == 0 && e.prefixRows ≤ e.witnessRows && movesValidB e.transcript

/-- **The round points of a single-hand layer**: `logw` rounds in one record, none when
`logw = 0`. -/
def SingleHandLayer.roundsValidB (l : SingleHandLayer) : Bool :=
  let r := l.points.filter (·.name == "gkr.round")
  if l.logw == 0 then r.isEmpty else r.map (·.count) == [l.logw]

/-- **The single-hand GKR's numbers satisfy the reader's relations**: the pads the sum of
`2 logw + 4` and the sent elements the sum of `2 logw + 3` over the layers, each layer's round
points (`SingleHandLayer.roundsValidB`), at most one assertion term per gate, `assertionGates ≤
assertions`, and the excluded elements `0` or `1`. Not checked: `padStart`, `outputs`, the
layers' counts against the certificate, the points' names other than `gkr.round`, kinds and byte
budgets. The check is a syntactic condition of the reader; it states no property of the
protocol. -/
def SingleHandGkr.validB (g : SingleHandGkr) : Bool :=
  g.pads == (g.layers.map fun l => 2 * l.logw + 4).sum &&
    g.messages == (g.layers.map fun l => 2 * l.logw + 3).sum &&
    g.layers.all (fun l => l.roundsValidB && l.maxGateAssertions ≤ 1 &&
      l.assertionGates ≤ l.assertions && l.points.all (·.kind.validB)) &&
    g.lastAlpha.kind.validB

/-- **The sent elements of a transcript**: `elements · count` over its messages. -/
def sentElements (ms : List Move) : Nat :=
  (ms.map fun
    | .message m => m.elements * m.count
    | .challenge _ => 0).sum

/-- **The name of a batch's zerocheck point in the form `pt`**: `batch.point` for the point in
one move, `batch.coordinate` for one coordinate per move. -/
def pointName : BatchPoint → String
  | .oneMessage => "batch.point"
  | .coordinates => "batch.coordinate"

/-- **The field elements of one draw of a zerocheck point of `n` coordinates in the form `pt`**:
`n` for the point in one move, one for each coordinate. -/
def pointElements (n : Nat) : BatchPoint → Nat
  | .oneMessage => n
  | .coordinates => 1

/-- **The draws of a zerocheck point of `n` coordinates in the form `pt`**: one for the point in
one move, `n` for the coordinates. -/
def pointDraws (n : Nat) : BatchPoint → Nat
  | .oneMessage => 1
  | .coordinates => n

/-- **A batch names the zerocheck point in the form `pt`**: some challenge of its transcript or
some charge has the point's name (`pointName pt`). -/
def Batch.namesPointB (b : Batch) (pt : BatchPoint) : Bool :=
  b.transcript.any (fun
      | .challenge p => p.name == pointName pt
      | .message _ => false) ||
    b.charges.any (·.name == pointName pt)

/-- **A batch's zerocheck point is recorded in its form** (`point`), with `n = rounds`: no
challenge and no charge has the other form's name (`Batch.namesPointB`); when `n = 0`, none has
the point's name either; otherwise the transcript's first move is the challenge of that name, of
kind `.field (pointElements n)` and count `pointDraws n`, and the first charge has that name,
count `pointDraws n` and error `.field (pointElements n) 0`. Not checked: the point's byte
budgets. The check is a syntactic condition of the reader; it states no property of the
protocol. -/
def Batch.pointValidB (b : Batch) : Bool :=
  [BatchPoint.oneMessage, .coordinates].all (fun pt => pt == b.point || !b.namesPointB pt) &&
    (if b.rounds == 0 then
      !b.namesPointB b.point
    else
      (match b.transcript.head? with
        | some (.challenge p) =>
          p.name == pointName b.point && p.kind == .field (pointElements b.rounds b.point) &&
            p.count == pointDraws b.rounds b.point
        | _ => false) &&
      (match b.charges.head? with
        | some c =>
          c.name == pointName b.point && c.count == pointDraws b.rounds b.point &&
            c.error == .field (pointElements b.rounds b.point) 0
        | none => false))

/-- **A batch under the linear terminal is consistent**: a degree `D ≥ 2` that is the batch's
degree, one relation, the selector-free claim, the operands the arity, and the pads' places
`skipPads = (D − 1)(w − 1)`, `roundPads = D · rounds`, `operandPads = skipPads + roundPads`,
`pD = operandPads + operands`, `pTop = pD + (D − 1)` (the `D − 1` masks), `topCells = parts`,
`bitPads = 2 · bitPhaseRounds`, `pads = pTop + topCells + bitPads`, the sent elements
`pads − topCells`, the challenge kinds' excluded elements `0` or `1`, and the zerocheck point
recorded in the batch's form (`Batch.pointValidB`). Not checked: the transcript's other names, its
order after the point and its byte budgets, the charges after the point's, and `padStart` (its
relations to the domain's other records are `Domain.padBlocksB`). A batch with product cells
passes exactly when its claim is not selector-free. The check is a syntactic condition of the
reader; it states no property of the protocol. -/
def Batch.linearValidB (b : Batch) : Bool :=
  match b.terminal with
  | .products => !b.selectorFree
  | .linear t =>
    b.selectorFree && 2 ≤ t.degree && t.degree == b.degree && t.parts == 1 &&
      t.operands == b.arity &&
      t.skipPads == (t.degree - 1) * (b.width - 1) && t.roundPads == t.degree * b.rounds &&
      t.operandPads == t.skipPads + t.roundPads && t.pD == t.operandPads + t.operands &&
      t.pTop == t.pD + (t.degree - 1) && t.topCells == t.parts && t.bitPads == 2 * b.bitPhaseRounds &&
      b.pads == t.pTop + t.topCells + t.bitPads &&
      sentElements b.transcript == b.pads - t.topCells && movesValidB b.transcript &&
      b.pointValidB

/-- **The Frobenius record is of the read form**: one squaring-chain stage of base degree one,
one sent element, two committed cells, and a point of one field element per relation. Not
checked: the point's name and byte budget, and the relations' cells. The check is a syntactic
condition of the reader; it states no property of the protocol. -/
def FrobeniusRecord.validB (f : FrobeniusRecord) : Bool :=
  f.stages == 1 && f.baseDegree == 1 && f.messageElements == 1 && f.cells == 2 &&
    f.point.kind == .field f.relations

/-- **The rounds of a kind over a domain's batches**: the sum of the counts of the batches'
charges with the name and the error. -/
def batchChargeCount (d : Domain) (name : String) (e : RoundError) : Nat :=
  (d.batches.map fun b =>
    ((b.charges.filter fun c => c.name == name && c.error == e).map (·.count)).sum).sum

/-- **The grouped batch charges agree with the batches' charges**: every entry of `ownRounds`
whose name begins `batch.` counts the batches' charges of its name and error, and every batch
charge has an entry of its name and error. Not checked: the charges' values against the
protocol or the target. The check is a syntactic condition of the reader; it states no property of
the proof system the plan describes. -/
def Domain.chargesAgreeB (d : Domain) : Bool :=
  (d.ownRounds.filter (·.name.startsWith "batch.")).all
      (fun c => c.count == batchChargeCount d c.name c.error) &&
    d.batches.all fun b => b.charges.all fun c =>
      d.ownRounds.any fun o => o.name == c.name && o.error == c.error

/-- **A domain's batch pad blocks lie in its committed cells as stated**: under the evaluation
test each linear batch's block `[padStart, padStart + pads)` starts at or past the prefix cells,
and under the single hand it is disjoint from the GKR pad block. Not checked: the blocks against
the layout rule, or against each other. The check is a syntactic condition of the reader; it
states no property of the proof system the plan describes. -/
def Domain.padBlocksB (d : Domain) : Bool :=
  d.batches.all fun b =>
    match b.terminal with
    | .products => true
    | .linear t =>
      (match d.openingTest with
        | .eval e => e.prefixCells ≤ t.padStart
        | .v1 => true) &&
      (match d.gkrForm with
        | .singleHand g => t.padStart + b.pads ≤ g.padStart || g.padStart + g.pads ≤ t.padStart
        | .twoHand => true)

/-- **A product-free domain states no product row**: under `commitment := .productFree`, no
quadratic triple (`quadTriples = 0`), no predicate group placed as quadratic triples
(`PlacementTarget.quadratic`), every batch under the linear terminal (a batch with product cells
is refused), and under the evaluation test no product constraint (`nq = 0`, also in
`EvalTest.validB`). A domain with product constraints passes. Not checked: the program's
predicates, which the plan does not list. The check is a syntactic condition of the reader; it
states no property of the proof system the plan describes. -/
def Domain.productFreeB (d : Domain) : Bool :=
  match d.commitment with
  | .products => true
  | .productFree _ =>
    d.quadTriples == 0 && d.placements.all (·.target != .quadratic) &&
      d.batches.all (fun b => match b.terminal with
        | .linear _ => true
        | .products => false) &&
      (match d.openingTest with
        | .eval e => e.nq == 0
        | .v1 => true)

/-- **The point `eta` of a link's step**: named `link.eta`, one draw outside `{0}`. -/
def linkEtaB (p : ChallengePoint) : Bool :=
  p.name == "link.eta" && p.kind == .outside [0] && p.count == 1

/-- **The message `mu` of a link's step**: named `link.mu`, one message of one element. -/
def linkMuB (m : SentMessage) : Bool := m.name == "link.mu" && m.elements == 1 && m.count == 1

/-- **The rescalings' point `alpha` of a link's step**: named `link.alpha`, one draw of two
elements, each outside `{0}`. -/
def linkAlphaB (p : ChallengePoint) : Bool :=
  p.name == "link.alpha" && p.kind == .outsideEach 2 [0] && p.count == 1

/-- **A link's step is of the read form** (C++ `V2DomainRecord::Link`): the point `eta`
(`linkEtaB`), the message `mu` (`linkMuB`), and in the rescaled case the rescalings' point
`alpha` (`linkAlphaB`), in that order, then at least one byte of masked quotients. Not checked:
the byte budgets, whether the link is rescaled, and the quotients' bytes against the link's
shape (`⌈T q / 8⌉`), which the plan does not state. The check is a syntactic condition of the
reader; it states no property of the protocol. -/
def LinkRecord.validB (r : LinkRecord) : Bool :=
  0 < r.adviceBytes &&
    match r.transcript with
    | [.challenge e, .message m] => linkEtaB e && linkMuB m
    | [.challenge e, .message m, .challenge a] => linkEtaB e && linkMuB m && linkAlphaB a
    | _ => false

/-- **A domain's records satisfy the reader's relations**: `EvalTest.validB`,
`SingleHandGkr.validB` (of the domain's GKR and of its link circuit's), `Batch.linearValidB`,
`FrobeniusRecord.validB`, `LinkRecord.validB`, `Domain.chargesAgreeB`, `Domain.padBlocksB` and
`Domain.productFreeB`, with the polynomial tableau exactly under the evaluation test. Not
checked: the transcripts' names, order and byte budgets, the charges'
values, the round target, the published fields. The check is a syntactic condition of the
reader; it states no property of the proof system the plan describes. -/
def Domain.formatValidB (d : Domain) : Bool :=
  (match d.openingTest with
    | .v1 => d.ligero.masking != .polynomial
    | .eval e => d.ligero.masking == .polynomial && e.validB) &&
    (match d.gkrForm with
      | .twoHand => true
      | .singleHand g => g.validB) &&
    (match d.commitment with
      | .productFree { frobenius := some f } => f.validB
      | _ => true) &&
    (match d.link with
      | some r => r.validB
      | none => true) &&
    (match d.linkCircuit with
      | .singleHand g => g.validB
      | .none => true) &&
    d.batches.all (·.linearValidB) && d.chargesAgreeB && d.padBlocksB && d.productFreeB

/-- **The names of the rounds the formalization does not model**: the merging challenge `γ` of a
merged batch. -/
def unmodeledRounds : List String := ["batch.gamma"]

/-- **A batch has only record forms the reader accepts**: no charge named `batch.gamma`; under
the linear terminal one relation (`parts = 1`, no merge group) and the selector-free claim, the
zerocheck point in either form (`point`); with product cells the prefixed claim and the point in
one move (`point = .oneMessage`), with no challenge or charge named for the coordinates
(`Batch.namesPointB`). Not checked: anything else of the batch (`Batch.linearValidB` checks its
numbers). The check is a syntactic condition of the reader; it states no property of the proof
system the plan describes. -/
def Batch.modeledB (b : Batch) : Bool :=
  b.charges.all (fun c => !unmodeledRounds.contains c.name) &&
    (match b.terminal with
      | .linear t => t.parts == 1 && b.mergeGroup.isNone && b.selectorFree
      | .products => b.point == .oneMessage && !b.selectorFree && !b.namesPointB .coordinates)

/-- **A domain has only record forms the reader accepts**: every batch's (`Batch.modeledB`), and
no charge named `batch.gamma` in `ownRounds`. Not checked: anything else of the domain
(`Domain.formatValidB` checks the records' numbers). The check is a syntactic condition of the
reader; it states no property of the proof system the plan describes. -/
def Domain.modeledB (d : Domain) : Bool :=
  d.batches.all (·.modeledB) && d.ownRounds.all fun c => !unmodeledRounds.contains c.name

/-- **A plan has only record forms the reader accepts**: `Domain.modeledB` in every domain. Not
checked: the plan's other fields. The modular MAC tail, second draws and independent MAC keys
have no record, so a plan's text cannot state them; the link in the exponent has its records
(`Domain.link`, `Domain.linkCircuit`), checked by `Domain.formatValidB`. The check is a
syntactic condition of the reader; it states no property of the proof system the plan
describes. -/
def Plan.modeledB (P : Plan) : Bool := P.domains.all (·.modeledB)

/-- **A plan's proof-format records pass the reader's checks**: `Plan.modeledB` and
`Domain.formatValidB` in every domain; what each does not check, this does not. It states no
property of the proof system the plan describes. -/
def Plan.formatValidB (P : Plan) : Bool := P.modeledB && P.domains.all (·.formatValidB)

end GordieHowe.RealizedProgram.Export
