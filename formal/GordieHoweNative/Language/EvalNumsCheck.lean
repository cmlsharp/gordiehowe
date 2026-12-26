-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.Export
public import GordieHoweNative.Language.ProofParams

/-!
# GordieHowe: the plan's evaluation records against the evaluation numbers

`Export.Domain.statesEvalB`: a plan domain's Ligero record and evaluation test hold the four
numbers of an `EvalNums` and every number the plan derives from them is the definition's value;
`Export.Plan.statesEvalB`: so at every evaluation opening of the parameters. One kernel decision
per exported program.
-/

@[expose] public section

namespace GordieHowe.RealizedProgram

/-- **The name and size of a move**: a challenge point's name and its field elements, excluded
elements, opened columns or, for points drawn outside one by one, their elements; a message's
name and its field elements. -/
def Export.Move.sizeB : Export.Move → String × Nat
  | .challenge p => (p.name, match p.kind with
    | .field n => n
    | .outside e => e.length
    | .columns t _ => t
    | .outsideEach n _ => n)
  | .message m => (m.name, m.elements)

/-- **The names and sizes of the evaluation test's moves** at `nW` witness rows, `nL` linear rows
and the numbers `n`: the batching challenge `(nW + 2)(s + 1)`, `H1` `k + s`, `(γ, α)` `nW + nL`,
`σ` one, `ρ` one, `nu` rounds of two coefficients and a challenge, `E` `k`, `t` columns. -/
def _root_.GordieHowe.EvalNums.movesB (n : EvalNums) (nW nL : Nat) : List (String × Nat) :=
  [("ligero.batch", (nW + 2) * (n.s + 1)), ("ligero.h1", n.k + n.s),
    ("ligero.eval.gamma", nW + nL), ("ligero.eval.sigma", 1), ("ligero.eval.rho", 1)] ++
  ((List.range n.nu).flatMap fun i =>
    [("ligero.eval.coefficients", 2),
      (if i = 0 then "ligero.eval.round1" else "ligero.eval.round", 1)]) ++
  [("ligero.eval.e", n.k), ("ligero.columns", n.t)]

/-- **The ground points of an evaluation transcript at the numbers `n`**: the last move, the
column point, is ground at `n`'s grind bits `w` with `n`'s nonce width `nb`; no other challenge
point is ground (`lib/ligero/ligero_verifier.h:521-524` at v2-grind f34e391a7). -/
def _root_.GordieHowe.EvalNums.groundB (n : EvalNums) (ms : List Export.Move) : Bool :=
  (match ms.getLast? with
    | some (.challenge p) => p.grind == n.w && p.nonceBytes == n.nb
    | _ => false) &&
  ms.dropLast.all fun
    | .challenge p => p.grind == 0
    | .message _ => true

/-- **The round charges of an evaluation test at the numbers `n`**: the column round's grind
bits are `n`'s, every other round's `0`. -/
def _root_.GordieHowe.EvalNums.roundsGroundB (n : EvalNums) (rs : List Export.RoundCharge) :
    Bool :=
  rs.all fun r => r.grind == if r.name == "ligero.columns" then n.w else 0

/-- **Two first rounds are the same**: both the field, or both outside the same list. -/
def _root_.GordieHowe.FirstRound.sameB : FirstRound → FirstRound → Bool
  | .field, .field => true
  | .outside x, .outside y => x == y
  | .field, .outside _ => false
  | .outside _, .field => false

/-- **The plan's evaluation records state the numbers `n`**: the plan's Ligero record and
evaluation test hold `n`'s four numbers, and each number the plan derives is the definition's
value at `n`: the encoded block, the rate, the cutoff, the blinding cells, the cube's positions
and variables, the first round, the rows and their roles, the subfield rows' flag, and the names
and sizes of the transcript's moves, and the column point's grind bits and nonce width
(`EvalNums.groundB`, `EvalNums.roundsGroundB`). False at the published opening test. -/
def Export.Domain.statesEvalB (d : Export.Domain) (n : EvalNums) : Bool :=
  match d.openingTest with
  | .v1 => false
  | .eval e =>
    e.N == n.N && e.k == n.k && e.s == n.s && e.t == n.t &&
    d.ligero.N == n.N && d.ligero.k == n.k && d.ligero.t == n.t && d.ligero.r == n.t &&
    d.ligero.blockEnc == n.blockEnc && d.ligero.rate == n.N / n.k &&
    e.a == n.a && e.blinding == n.t && e.kappa == n.kappa && e.nu == n.nu &&
    FirstRound.sameB e.firstRound n.first &&
    e.witnessRows == n.witnessRows e.witnessCells &&
    e.rows == e.witnessRows + 3 && d.ligero.nrow == e.rows && e.leaf.rows == e.rows &&
    e.fstar == 0 && e.maskR == 1 && e.maskRPrime == 2 && e.firstWitness == 3 &&
    e.subfieldRows == (e.prefixCells != 0) &&
    e.transcript.map Export.Move.sizeB == n.movesB e.witnessRows e.linearRows &&
    n.groundB e.transcript && n.roundsGroundB e.rounds

/-- **The plan's evaluation records state the parameters' numbers** at every evaluation
opening of the parameters, domain by domain. -/
def Export.Plan.statesEvalB (P : Export.Plan) (prm : ProofParams) : Bool :=
  (List.zip P.domains prm.domains).all fun (d, p) =>
    match p.opening with
    | .eval n => d.statesEvalB n
    | .library _ => true
    | .johnson _ => true

end GordieHowe.RealizedProgram
