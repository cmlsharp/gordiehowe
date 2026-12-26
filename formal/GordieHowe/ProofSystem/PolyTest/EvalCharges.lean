-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.PartCharges
public import GordieHowe.ProofSystem.PolyTest.EvalLayout
public import GordieHoweNative.ProofSystem.PolyTest.EvalCharges

@[expose] public section

/-!
# The round charges of the evaluation test's proof phase

The errors of the evaluation test's proof phase are within the diagonal charges `proofCharges`
(`Setup.bounds_error`, `GordieHowe/ProofSystem/PolyTest/EvalOpening.lean`), on the tree layout at
the closed column error (`LayoutNumbers.bounds_error_setup`). As fractions on a field of `q`
elements with `q₁` first-round challenges (`proofFracs`, defined in
`GordieHoweNative/ProofSystem/PolyTest/EvalCharges.lean`), with values the charges
(`map_proofFracs`). The proof phase has `2 ν + 5` moves (`proofRounds_eq`; `proofRounds` and the
test's transcript numbers `EvalNums.openingNums` are defined in the native module).
-/

namespace GordieHowe.PolyTest.Eval

open IOP IOP.ProtocolSpec IOP.PartCharges HashCircuit.Skip
open FieldProof (outsideSet)
open scoped NNReal

/-! ### The fractions and the moves -/

/-- **The proof phase's fractions have the charges as values.** -/
theorem map_proofFracs (K Ch₁ : Type) [Fintype K] [Fintype Ch₁] {q q₁ : ℕ}
    (hq : Fintype.card K = q) (hq₁ : Fintype.card Ch₁ = q₁) (ν : ℕ) (col : Frac) :
    (proofFracs q q₁ ν col).map Frac.val = proofCharges K Ch₁ ν (Frac.val col) := by
  subst hq hq₁
  cases ν <;> simp [proofFracs, proofCharges, map_diag, roundsFracs, roundsCharges, Frac.val,
    List.map_replicate]

/-- The proof phase's protocol (`proofSpec`) has `proofRounds ν` moves. -/
theorem proofRounds_eq (ν : ℕ) : proofLength ν = proofRounds ν := by
  simp only [proofLength, roundLength_eq, proofRounds]
  omega

/-! ### On the tree layout -/

namespace LayoutNumbers

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {E : Subfield K} [DecidablePred (· ∈ E)]
  (L : LayoutNumbers K E) (np nw : ℕ) (Full : Type) [Fintype Full] [Encodable Full]
  {Q : Type} [Fintype Q] [IsEmpty Q] (products : Ligero.Routing.ProductLayout
    (Ligero.MaskRow.TreeLayout.Coord np nw Full) Q) (Lin : Type) [Fintype Lin] [Encodable Lin]

/-- **The errors of the evaluation test's proof phase on the tree layout are within its
charges**, the column error `((a − 1)_t + [np ≠ 0] (k − 1 + s)_t) / (N)_t` at the numbers. -/
theorem bounds_error_setup :
    (proofCharges K (FirstChallenge K L.n.first) L.n.nu
      (columnErrorOf L.n.N L.n.k L.n.s L.n.a L.n.t 0 np)).Bounds
      (L.setup np nw Full products Lin).error :=
  L.n.shape_N ▸ Setup.bounds_error (L.setup np nw Full products Lin)

/-- **The first round's challenges number the field's elements less the excluded ones.** -/
theorem card_firstChallenge (n : EvalNums) :
    Fintype.card (FirstChallenge K n.first) = Fintype.card K - excludedCount n.first := by
  by_cases h : n.kappa = 2 ^ n.nu
  · rw [EvalNums.first, if_pos h]
    rfl
  · rw [EvalNums.first, if_neg h]
    change Fintype.card {x : K // x ∉ outsideSet K [1]} = Fintype.card K - 1
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    simp [outsideSet]

end LayoutNumbers

end GordieHowe.PolyTest.Eval
