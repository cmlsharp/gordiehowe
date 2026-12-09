-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatSemantics

@[expose] public section

/-!
# Sampled equations on full committed flat tables

At any stage, the typed exact-size query selects columns from the tree
committed before that query. The stock sparse verifier view preserves the
entire selected column, so its folded value and Reed--Solomon equation are
identical to those evaluated against the full fixed Merkle table.
-/

namespace GordieHowe.Folding.SwitchFlatColumnTransport

open GordieHowe.IOP Polynomial RSCode ConstrainedSwitch SwitchLink
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule
open GordieHowe.Folding.SwitchFlatView
open GordieHowe.Folding.SwitchFlatSemantics

variable {K : Type} [Field K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d)

abbrev Full := FullTr (fun _ : PUnit => spec state d sh) term

/-- The sampled entry of the actual parent oracle is the same as that of
the full committed oracle. Public metadata is fixed by `parentTemplate`. -/
theorem parentOracle_mask_on_query
    (f : Full state d sh) (s : Fin d)
    (j : Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩))
    (hj : j ∈ (queryVal state d sh f.challenges s).val)
    (row : Fin 16) :
    (parentOracle state d sh (maskFull state d sh f) s).table row
      (Fin.cast (parentOracle_n state d sh (maskFull state d sh f) s).symm j) =
    (parentOracle state d sh f s).table row
      (Fin.cast (parentOracle_n state d sh f s).symm j) := by
  rw [parentOracle_table_cast state d sh, parentOracle_table_cast state d sh]
  exact congrFun (parentColumn_mask_on_query state d sh f s j hj) row

theorem received_mask_on_query
    (f : Full state d sh) (s : Fin d)
    (r : Fin 4 → K)
    (j : Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩))
    (hj : j ∈ (queryVal state d sh f.challenges s).val) :
    received (parentTable state d sh (SwitchFlatView.maskFull state d sh f) s) r j =
      received (parentTable state d sh f s) r j := by
  have hcol := parentTable_mask_on_query state d sh f s j hj
  exact congrArg (fun word => PolyTest.Fold.mle word r) hcol

/-- The actual opened-column query check at every stage can be evaluated
against the full previously committed tree, with no assumption on its
unopened columns. -/
theorem queriesPass_mask_iff
    (f : Full state d sh) (s : Fin d)
    (C : RSCode K (sh.nodeN state.O.n ⟨s.val, by omega⟩))
    (r : Fin 4 → K) (p : K[X]) :
    queriesPass C (parentTable state d sh (SwitchFlatView.maskFull state d sh f) s)
      r p (queryVal state d sh f.challenges s).val ↔
    queriesPass C (parentTable state d sh f s)
      r p (queryVal state d sh f.challenges s).val := by
  constructor <;> intro h j hj
  · rw [← received_mask_on_query state d sh f s r j hj]
    exact h j hj
  · rw [received_mask_on_query state d sh f s r j hj]
    exact h j hj

/-- Every carried child claim computed from an opened column is unchanged
when the sparse verifier table is replaced by the fixed full commitment.
This includes the sumcheck endpoint, which does not read a column. -/
theorem childClaims_mask_eq
    (f : Full state d sh) (s : Fin d)
    (C : RSCode K (sh.nodeN state.O.n ⟨s.val, by omega⟩))
    (nodes : Fin C.k → K) {w : ℕ}
    (I : Placement C.k w 16) (W : Message K C.k 16)
    (target : K)
    (msg : Fin 4 → K × K) (r : Fin 4 → K)
    (j : Option {a // a ∈ (queryVal state d sh f.challenges s).val}) :
    childClaims C nodes I
      (parentTable state d sh (SwitchFlatView.maskFull state d sh f) s)
      W target msg r (queryVal state d sh f.challenges s).val j =
    childClaims C nodes I (parentTable state d sh f s)
      W target msg r (queryVal state d sh f.challenges s).val j := by
  cases j with
  | none => rfl
  | some j =>
    have hr := received_mask_on_query state d sh f s r j.val j.property
    simp only [childClaims, hr]

end GordieHowe.Folding.SwitchFlatColumnTransport
