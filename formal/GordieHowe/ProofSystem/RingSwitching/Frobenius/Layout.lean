-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.RingSwitching.Frobenius.Tail
public import GordieHowe.ProofSystem.RingSwitching.TreeLayoutDomain
public import GordieHowe.ProofSystem.RingSwitching.TreeFork

@[expose] public section

/-!
# The product-free domain on the C++ tree layout

A member of the class of packing trees on the tree layout (`TreeSpec` on
`Ligero.MaskRow.TreeLayout.Coord`) whose residual condition the Frobenius response's squaring
relations give (`hR`) is a closed domain over its run followed by the response
(`TreeSpec.layoutFrob`, `RingSwitching.Tree.closedFrob`): the opening test at the numbers of
either test on the layout (`OpeningNumbers`: Ligero with the prefix-row test, or the evaluation test
at a product-free closed reduction), on the products and rows of that closed reduction, exactly as
for the tree domain (`TreeSpec.layoutDomain`), whose test reads the closed tree's. The prefix
condition and the squaring relations give every stage's
mask condition (`TreeSpec.masks_prefixCells`).
-/

namespace GordieHowe

open IOP IOP.ProtocolSpec PackingStage RelativePacking Ligero.MaskRow
open scoped NNReal

namespace TreeSpec

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : ℕ} [ExpChar K p] {np nw : ℕ}
  {Full : Type} [Fintype Full] [DecidableEq Full] [Encodable Full] {S0 : Subfield K} [DecidablePred
      (· ∈ S0)]
  {V Pub : Type} {nc n : ℕ} {R : (TreeLayout.Coord np nw Full → K) → Prop}
  (T : TreeSpec K p (TreeLayout.Coord np nw Full) S0 (TreeLayout.IsPrefix np nw Full) R V nc)
  (N : OpeningNumbers K S0)
  (maskedReduction : FieldProof.MaskedReduction K (TreeLayout.Coord np nw Full) Pub
    (TreeLayout.Coord np nw Full → K) id V nc)
  (C : Frobenius.FrobCells (TreeLayout.Coord np nw Full) n)
  (hR : ∀ x, C.ChainsAt x → R x)
  (hQ : N.NeedsProductFree → IsEmpty (T.path.closeFrob maskedReduction C).Q)

/-- **The product-free domain on the C++ tree layout** (`Tree.closedFrob`): the run followed by the
Frobenius response, the opening test at the numbers `N` on the layout (`OpeningNumbers.test`, the
evaluation test at a product-free closed reduction, `hQ`) with its transcript data
(`OpeningNumbers.data`), and the condition "the squaring relations imply every stage's mask
condition", which the prefix condition gives when the squaring relations give the residual
condition (`hR`). -/
def layoutFrob : RingSwitching.ClosedDomain K (TreeLayout.Coord np nw Full) Pub
    (T.path.closeFrob maskedReduction C) :=
  T.path.closedFrob maskedReduction C np
    (N.test np nw Full (T.path.closeFrob maskedReduction C).products
      (T.path.closeFrob maskedReduction C).Lin (T.path.closeFrob maskedReduction C).rowsAt hQ)
    (N.data np nw Full _ _ _ hQ)
    fun x hx hc => T.masks_prefixCells _ (by rw [OpeningNumbers.pre_test]; rfl)
      (fun _ h => by rw [OpeningNumbers.pre_test]; exact h) hx (hR x hc)

/-- **The soundness of the product-free domain's opening test** on the tree layout at the numbers
`N` (`OpeningNumbers.sound`). -/
noncomputable abbrev frobSound : (T.layoutFrob N maskedReduction C hR hQ).cp.Sound :=
  N.sound np nw Full _ _ _ hQ

/-- **The product-free domain's opening test's weighted errors are within its charges with
grinding** (`OpeningNumbers.bounds_groundCharges`), as `numbersSound_groundBounds`. -/
theorem frobSound_groundBounds
    {w : (T.layoutFrob N maskedReduction C hR hQ).cp.commitProve.spec.ChallengeIdx → ℝ≥0}
    (hw : ∀ j, w j ≤ 1)
    (hlast : ∀ j, (j.1 : ℕ) + 1 = (T.layoutFrob N maskedReduction C hR hQ).cp.commitProve.n →
      (T.layoutFrob N maskedReduction C hR hQ).cp.commitProve.spec.AfterProver j.1 →
        w j ≤ (2 ^ N.columnBits)⁻¹) :
    (N.groundCharges np).Bounds fun j =>
      (T.frobSound N maskedReduction C hR hQ).error j * w j :=
  OpeningNumbers.bounds_groundCharges hQ hw hlast

/-- **The simulator of the product-free domain's opening test** on the tree layout at the numbers
`N` (`OpeningNumbers.sim`).

Running time: one run of the test's simulator (`OpeningNumbers.sim`'s docstring). This running
time is argued here, not proved in Lean. -/
abbrev frobSim : (T.layoutFrob N maskedReduction C hR hQ).cp.commitProve.Sim :=
  N.sim np nw Full _ _ _ hQ

/-- **The honest prover of the product-free domain's opening test** on the tree layout at the
numbers `N` (`OpeningNumbers.honest`), simulated by `frobSim`. -/
noncomputable abbrev frobHonest :
    (T.layoutFrob N maskedReduction C hR hQ).cp.commitProve.Honest
      (T.frobSim N maskedReduction C hR hQ) :=
  N.honest np nw Full _ _ _ hQ

omit [DecidableEq Full] in
/-- **Cells whose prefix lies in `S0` are admissible** for the product-free domain's opening test
(`OpeningNumbers.admissible`). -/
theorem admissible_frob {x : TreeLayout.Coord np nw Full → K}
    (hx : ∀ j, x (TreeLayout.prefixCell np nw Full j) ∈ S0) :
    (T.frobHonest N maskedReduction C hR hQ).Admissible x :=
  N.admissible hQ hx

/-- **The product-free domain on the tree layout as a fork's join** (`RingSwitching.ForkJoin`): its
tree, the masked reduction, the run followed by the Frobenius response (`Tree.closeFrob`) and the
closed domain `layoutFrob`. -/
def frobJoin : RingSwitching.ForkJoin K p (TreeLayout.Coord np nw Full) V Pub nc where
  path := T.path
  maskedReduction := maskedReduction
  closed := T.path.closeFrob maskedReduction C
  domain := T.layoutFrob N maskedReduction C hR hQ

/-- **The closing of the product-free join** in characteristic `2`: the run's errors then `1/|K|`
at the response's point, and its soundness (`Tree.soundCloseFrob`). -/
noncomputable def frobClosing [CharP K 2] (routes : T.path.Routes maskedReduction) :
    (T.frobJoin N maskedReduction C hR hQ).Closing where
  error ε := appendError (T.path.runError maskedReduction ε) (Frobenius.error K n)
  sound H := T.path.soundCloseFrob C H routes

end TreeSpec

end GordieHowe
