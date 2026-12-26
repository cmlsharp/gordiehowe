-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.OpeningMatch
public import GordieHoweNative.Language.EvalNums
public import GordieHoweNative.Model.IOP.PartCharges
public import GordieHoweNative.ProofSystem.PolyTest.EvalCharges

/-!
# GordieHowe: a domain's opening test as numbers for the figures

The figures' check reads a domain's opening test through its numbers (`FigCheck.OpeningFig`): a
Ligero tableau's (`TableauNums`) or the evaluation test's (`EvalNums`), from the domain's opening
parameters (`OpeningParams.fig`). Here are its leaves and queried leaves, its commit rounds'
fraction and its proof phase's fractions (`IOP.Frac`), each a match on the two kinds:

* Ligero: commit `exceptions^nrep / (q − 1)^nrep`; proof phase `1/q` and the column fraction
  `((agree − 1)_t + (2 block − 1)_t + [np ≠ 0] (block − 1)_t) / (N)_t` with the mask test
  (`DomainFig.partFracs` of `FiguresCheck.lean` reads these);
* the evaluation test: commit `C(N, k + 2s + 1) / q^(s+1)` (`PolyTest.Commit.commitError`);
  proof phase `2/q`, `1/q`, `2/q₁` at the first round and `2/q` at the `ν − 1` later ones, and
  the column fraction (`PolyTest.Eval.proofFracs`), `q₁` the first round's challenges
  (`firstCard`).

Ligero's proof-phase fractions are those of the mask test; `split` says the numbers are.

The transcript's numbers that do not read the tableau's rows: the proof phase's rounds
(`nProof`), the codecs' bytes (`writeBytes`, `commitWriteBytes`) and the grants (`commitGrant`,
`proofGrant`), and the load of the evaluation test's first-round reader (`firstLoad`, none at
Ligero). Both tests have two commit rounds. The sizes at bounds on the rows: the witness rows
(`witnessRows`, at the row width `w`), the elements read (`loadElems`) and a leaf's bytes
(`leafBytesWithin`, under `leafOk`).

The value lemmas are in `GordieHowe/ProofSystem/Program/FiguresCheck.lean`.
-/

@[expose] public section

namespace GordieHowe.RealizedProgram.FigCheck

open GordieHowe.IOP

/-- The falling factorial `n (n − 1) ⋯ (n − k + 1)` (`Nat.descFactorial`). -/
def descFac (n : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => (n - k) * descFac n k

/-- The factorial `k!` (`Nat.factorial`). -/
def factN : Nat → Nat
  | 0 => 1
  | k + 1 => (k + 1) * factN k

/-- The binomial coefficient `C(n, k)` (`Nat.choose`), as `(n)_k / k!`. -/
def chooseN (n k : Nat) : Nat := descFac n k / factN k

/-- **A domain's opening test as numbers**: a Ligero tableau's or the evaluation test's. -/
inductive OpeningFig where
  /-- Ligero at the tableau's numbers. -/
  | ligero (t : TableauNums)
  /-- The evaluation test at its numbers. -/
  | eval (n : EvalNums)
  deriving Repr, DecidableEq

/-- **The opening test's numbers of a domain's parameters**: the tableau's numbers of a Ligero
opening (`OpeningParams.tableau?`), the evaluation test's numbers. -/
def _root_.GordieHowe.OpeningParams.fig : OpeningParams → OpeningFig
  | .eval n => .eval n
  | o => .ligero ((o.tableau?.map (·.nums)).getD default)

/-- **The challenges of the evaluation test's first round** on a field of `q` elements: all of
them, or all but the excluded values. -/
def firstCard (q : Nat) : FirstRound → Nat
  | .field => q
  | .outside e => q - e.length

namespace OpeningFig

/-- **Ligero's numbers are at the mask test**, at whose masking Ligero's proof-phase fractions
(`proofFracs`) are stated; true at the evaluation test. -/
def split : OpeningFig → Bool
  | .ligero t => t.split
  | .eval _ => true

/-- **The column point's numbers**: the evaluation numbers when their column point is ground
(`0 < w`), none at Ligero (`OpeningCert.columnGrind`, `lib/gordiehowe/domain.h:758-763`). -/
def columnGrind : OpeningFig → Option EvalNums
  | .ligero _ => none
  | .eval n => if 0 < n.w then some n else none

/-- **The leaves**: the code length. -/
def leaves : OpeningFig → Nat
  | .ligero t => t.N
  | .eval n => n.N

/-- **The queried leaves**: the opened columns. -/
def queries : OpeningFig → Nat
  | .ligero t => t.nreq
  | .eval n => n.t

/-- **The load of the first round's reader** at the field reader's load `L` (draws, bytes of an
attempt): none at Ligero, which has no such round; at the evaluation test the field reader's load,
with one more draw and one more byte when the round avoids listed elements
(`PolyTest.Eval.FirstRound.avoid_load`). -/
def firstLoad (L : Nat × Nat) : OpeningFig → Nat × Nat
  | .ligero _ => (0, 0)
  | .eval n =>
    match n.first with
    | .field => L
    | .outside _ => (L.1 + 1, L.2 + 1)

/-- **The proof phase's rounds**: Ligero's three, the evaluation test's `2 ν + 5`
(`PolyTest.Eval.proofRounds`). Both tests have two commit rounds. -/
def nProof : OpeningFig → Nat
  | .ligero _ => 3
  | .eval n => PolyTest.Eval.proofRounds n.nu

/-- **The bytes the proof phase's codecs need** at field width `fb`: Ligero's masked responses,
`9 + N · fb` twice or `9 + (2 · block − 1) · fb` twice; the evaluation test's one or two field
elements or `9 + k · fb`. -/
def writeBytes (fb : Nat) : OpeningFig → Nat
  | .ligero t =>
    max ((9 + t.N * fb) + (9 + t.N * fb)) ((9 + (2 * t.block - 1) * fb) +
      (9 + (2 * t.block - 1) * fb))
  | .eval n => max (1 + fb) (max (2 * (1 + fb)) (9 + n.k * fb))

/-- **The bytes the commit rounds' codecs need** at field width `fb`: Ligero's
`9 + nrep · block · fb`, the evaluation test's `9 + (k + s) · fb`. -/
def commitWriteBytes (fb : Nat) : OpeningFig → Nat
  | .ligero t => 9 + t.nrep * t.block * fb
  | .eval n => 9 + (n.k + n.s) * fb

/-- **The commit rounds' grant** at `nW` witness rows and field width `fb`: none at Ligero, the
batching point's `(nW + 2)(s + 1)` field elements at the evaluation test. -/
def commitGrant (nW fb : Nat) : OpeningFig → Nat
  | .ligero _ => 0
  | .eval n => FieldProof.OpeningTest.elemsGrant ((nW + 2) * (n.s + 1)) fb

/-- **The proof phase's grant** at `nW` witness rows, `nL` linear rows and field width `fb`: none
at Ligero, the `(γ, α)` challenge's `nW + nL` field elements at the evaluation test. -/
def proofGrant (nW nL fb : Nat) : OpeningFig → Nat
  | .ligero _ => 0
  | .eval _ => FieldProof.OpeningTest.elemsGrant (nW + nL) fb

/-- **The witness positions per row**: Ligero's `block − r`, the evaluation test's `kappa`. -/
def w : OpeningFig → Nat
  | .ligero t => t.block - t.r
  | .eval n => n.kappa

/-- **The witness rows** of `np` prefix cells and `nPos` further positions: the prefix in whole
rows of `w` positions, then the further positions, all in rows of `w` positions. -/
def witnessRows (np nPos : Nat) (f : OpeningFig) : Nat :=
  ((np + f.w - 1) / f.w * f.w + nPos + f.w - 1) / f.w

/-- **A bound on the elements the opening test reads** (its commit and test elements) at `nW`
witness rows, `nP` prepared rows and `nQ` products: Ligero's `nrep` copies of its data rows (the
witness rows, three product groups of `w` products and at most six piece rows of the mask test)
and the prepared rows and product groups; the evaluation test's `(nW + 2)(s + 1)` batched
elements and the `nW + nP` elements of its test. -/
def loadElems (nW nP nQ : Nat) : OpeningFig → Nat
  | .ligero t =>
    t.nrep * (nW + 3 * ((nQ + (t.block - t.r) - 1) / (t.block - t.r)) + 6) +
      (nP + (nQ + (t.block - t.r) - 1) / (t.block - t.r))
  | .eval n => (nW + 2) * (n.s + 1) + (nW + nP)

/-- **A bound on a leaf's bytes** at field width `fb` when the opening test reads at most `m`
elements: Ligero's `(9 + (nrep + m) · fb) + 2 (1 + fb)`, the evaluation test's
`(1 + fb) + (9 + m · fb)`. -/
def leafBytesWithin (fb m : Nat) : OpeningFig → Nat
  | .ligero t => (9 + (t.nrep + m) * fb) + ((1 + fb) + (1 + fb))
  | .eval _ => (1 + fb) + (9 + m * fb)

/-- **The condition of `leafBytesWithin`**: a low-degree repetition at Ligero; none at the
evaluation test. -/
def leafOk : OpeningFig → Bool
  | .ligero t => decide (0 < t.nrep)
  | .eval _ => true

/-- **The commit rounds' fraction** on a field of `q` elements. -/
def commitFrac (q : Nat) : OpeningFig → Frac
  | .ligero t => ⟨t.exceptions ^ t.nrep, (q - 1) ^ t.nrep⟩
  | .eval n => ⟨chooseN n.N n.a, q ^ (n.s + 1)⟩

/-- **Ligero's column fraction** with the mask test and `np` prefix cells. -/
def ligeroColumn (t : TableauNums) (np : Nat) : Frac :=
  ⟨descFac (t.agree - 1) t.nreq + descFac (2 * t.block - 1) t.nreq +
      (if np = 0 then 0 else descFac (t.block - 1) t.nreq),
    descFac t.N t.nreq⟩

/-- **The evaluation test's column fraction**
`((a − 1)_t + [np ≠ 0] (k − 1 + s)_t) / ((N)_t · 2^w)` (`PolyTest.columnErrorOf`). -/
def evalColumn (n : EvalNums) (np : Nat) : Frac :=
  ⟨descFac (n.a - 1) n.t + (if np = 0 then 0 else descFac (n.k - 1 + n.s) n.t),
    descFac n.N n.t * 2 ^ n.w⟩

/-- **The proof phase's fractions** on a field of `q` elements with `np` prefix cells. -/
def proofFracs (q np : Nat) : OpeningFig → PartCharges Frac
  | .ligero t => .diag [⟨1, q⟩, ligeroColumn t np]
  | .eval n => PolyTest.Eval.proofFracs q (firstCard q n.first) n.nu (evalColumn n np)

end OpeningFig

end GordieHowe.RealizedProgram.FigCheck
