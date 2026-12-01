-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.FieldProof.CommitProve
public import GordieHowe.ProofSystem.Ligero.MaskRow.Basic
public import GordieHowe.Model.IOP.PartCharges
public import GordieHoweNative.ProofSystem.FieldProof.OpeningNums

@[expose] public section

/-!
# Opening tests

What a domain proof needs from the commitment system that opens its committed cells:

* **the opening test** (`OpeningTest`): the prefix cells and a commit-and-prove system
  (`FieldProof.CommitProve`) for the rows `rows`, both computable;
* **its soundness** (`OpeningTest.Sound`): soundness on the prefix condition
  (`CommitProve.SoundOn` with `Ligero.MaskRow.PrefixCells.In`) with one commit error per commit
  challenge and the errors of the proof phase, and the round charges of the commit rounds and of
  the proof phase with the errors within them (`IOP.PartCharges.Bounds`).

The simulator and the honest prover are those of the system (`CommitProve.Sim`,
`CommitProve.Honest`). Generic from these: the system with its extracted cells confined to the
prefix condition (`confined`, `in_extract_confined`), its soundness (`Sound.soundConfined`), and
the confined simulator and honest prover (`simConfined`, `honestConfined`).
-/

namespace GordieHowe.FieldProof

open IOP
open scoped NNReal

/-- **An opening test** for cells `ι → K` with the product layout `products`, affine rows indexed
by `Lin` chosen from the context by `rows`, and `np` prefix cells: the prefix cells (`pre`) and a
commit-and-prove system (`commitProve`). -/
structure OpeningTest (K ι : Type) [Field K] [Fintype ι] {Q : Type} [Fintype Q]
    (products : Ligero.Routing.ProductLayout ι Q) (Lin : Type) [Fintype Lin] (np : ℕ)
    (Ctx : Type) (rows : Ctx → Lin → AffineForm K ι) where
  /-- The prefix cells. -/
  pre : Ligero.MaskRow.PrefixCells K ι np
  /-- The commit-and-prove system. -/
  commitProve : CommitProve K ι products Ctx rows

namespace OpeningTest

variable {K ι : Type} [Field K] [Fintype ι] {Q : Type} [Fintype Q]
  {products : Ligero.Routing.ProductLayout ι Q} {Lin : Type} [Fintype Lin] {np : ℕ}
  {Ctx : Type} {rows : Ctx → Lin → AffineForm K ι}
  (O : OpeningTest K ι products Lin np Ctx rows)

/-- **The soundness of an opening test**: its system sound on the prefix condition with the
commit error `commitError` per commit challenge and the proof-phase errors `error`, the charges
of the commit rounds and of the proof phase, and the errors within them. -/
structure Sound where
  /-- The error of each commit challenge. -/
  commitError : ℝ≥0
  /-- The errors of the proof phase. -/
  error : O.commitProve.spec.ChallengeIdx → ℝ≥0
  /-- Soundness on the prefix condition. -/
  sound : O.commitProve.SoundOn O.pre.In (fun _ => commitError) error
  /-- The charges of the commit rounds. -/
  commitCharges : IOP.PartCharges ℝ≥0
  /-- The commit errors are within them. -/
  commitBounds :
    commitCharges.Bounds fun _ : O.commitProve.commitRounds.ChallengeIdx => commitError
  /-- The charges of the proof phase. -/
  charges : IOP.PartCharges ℝ≥0
  /-- The proof-phase errors are within them. -/
  bounds : charges.Bounds error

/-- **Every prefix cell lies in the prefix subfield.** -/
abbrev PrefixIn (x : ι → K) : Prop := O.pre.In x

variable {O}

/-- **The sum of the proof-phase errors.** -/
noncomputable def Sound.errorSum (Hc : O.Sound) : ℝ≥0 := ∑ j, Hc.error j

variable (O) [DecidableEq ι]

/-- **The system with its extracted cells confined to the prefix condition**: every extracted
prefix cell outside the subfield replaced by `0` (`PrefixCells.confineMap`). -/
def confined : CommitProve K ι products Ctx rows :=
  O.commitProve.confine O.pre.confineMap

/-- **The confined extracted cells satisfy the prefix condition.** -/
theorem in_extract_confined (Om : O.confined.Com) (r : O.confined.Rounds) :
    O.PrefixIn (O.confined.extract Om r) :=
  O.pre.confines.good _

variable {O}

/-- **Soundness of the confined system** (`CommitProve.SoundOn.confine`): the commit event, and
the proof phase round-by-round sound relative to "the commit phase was bad or the rows hold on the
confined extracted cells", with the errors of `sound`. -/
noncomputable def Sound.soundConfined (Hc : O.Sound) :
    O.confined.Sound (fun _ => Hc.commitError) Hc.error :=
  Hc.sound.confine O.pre.confines

/-- **The simulator of the confined system**: the simulator's views, confined.

Running time: one run of the simulator `Sm`. This running time is argued here, not proved in
Lean. -/
def simConfined (Sm : O.commitProve.Sim) : O.confined.Sim where
  SimCoins := Sm.SimCoins
  sim c chc ch s := O.commitProve.viewConfine O.pre.confineMap (Sm.sim c chc ch s)

/-- **The honest prover of the confined system**: the honest prover `H`, simulated by
`simConfined`. -/
noncomputable def honestConfined {Sm : O.commitProve.Sim} (H : O.commitProve.Honest Sm) :
    O.confined.Honest (simConfined Sm) where
  Coins := H.Coins
  commit := H.commit
  commitRounds := H.commitRounds
  prove := H.prove
  Admissible := H.Admissible
  complete := H.complete
  hides c x hx chc ch :=
    (H.hides c x hx chc ch).comp (O.commitProve.viewConfine O.pre.confineMap)

end OpeningTest

end GordieHowe.FieldProof
