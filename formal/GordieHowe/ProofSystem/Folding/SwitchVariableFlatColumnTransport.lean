-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatColumnRead
public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatSemantics

@[expose] public section

/-! # Authenticated sparse-to-full columns for public variable-q queries -/

namespace GordieHowe.Folding.SwitchVariableFlatColumnTransport

open GordieHowe.IOP Polynomial RSCode ConstrainedSwitch SwitchLink
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain term)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchVariableFlatSemantics

variable {K : Type} [Field K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

abbrev Full := SwitchVariableFlatSemantics.Full state d sh q

theorem parentTable_view (f : Full state d sh q) (s : Fin d)
    (j : Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩)) :
    (fun row => parentTable state d sh q f s row j) =
      SwitchVariableFlatView.parentColumn state d sh q f s j := by
  funext row
  exact congrFun (SwitchVariableFlatColumnRead.parent state d sh q f s j).symm row

/-- Each selected column has the same sixteen values in the sparse
verifier view and the complete Merkle commitment. -/
theorem parentTable_mask_on_query (f : Full state d sh q) (s : Fin d)
    (j : Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩))
    (hj : j ∈ (queryVal state d sh q f.challenges s).val) :
    (fun row => parentTable state d sh q
      (SwitchVariableFlatView.maskFull state d sh q f) s row j) =
      (fun row => parentTable state d sh q f s row j) := by
  rw [parentTable_view state d sh q,
    parentTable_view state d sh q]
  exact SwitchVariableFlatView.parentColumn_mask_on_query state d sh q f s j hj

theorem parentOracle_mask_on_query (f : Full state d sh q) (s : Fin d)
    (j : Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩))
    (hj : j ∈ (queryVal state d sh q f.challenges s).val)
    (row : Fin 16) :
    (parentOracle state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s).table row
      (Fin.cast (parentOracle_n state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s).symm j) =
    (parentOracle state d sh q f s).table row
      (Fin.cast (parentOracle_n state d sh q f s).symm j) := by
  change parentTable state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s row j =
    parentTable state d sh q f s row j
  exact congrFun (parentTable_mask_on_query state d sh q f s j hj) row

theorem received_mask_on_query (f : Full state d sh q) (s : Fin d)
    (r : Fin 4 → K)
    (j : Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩))
    (hj : j ∈ (queryVal state d sh q f.challenges s).val) :
    received (parentTable state d sh q
      (SwitchVariableFlatView.maskFull state d sh q f) s) r j =
      received (parentTable state d sh q f s) r j := by
  exact congrArg (fun word => PolyTest.Fold.mle word r)
    (parentTable_mask_on_query state d sh q f s j hj)

theorem queriesPass_mask_iff (f : Full state d sh q) (s : Fin d)
    (C : RSCode K (sh.nodeN state.O.n ⟨s.val, by omega⟩))
    (r : Fin 4 → K) (p : K[X]) :
    queriesPass C (parentTable state d sh q
      (SwitchVariableFlatView.maskFull state d sh q f) s)
      r p (queryVal state d sh q f.challenges s).val ↔
    queriesPass C (parentTable state d sh q f s)
      r p (queryVal state d sh q f.challenges s).val := by
  constructor <;> intro h j hj
  · rw [← received_mask_on_query state d sh q f s r j hj]
    exact h j hj
  · rw [received_mask_on_query state d sh q f s r j hj]
    exact h j hj

end GordieHowe.Folding.SwitchVariableFlatColumnTransport
