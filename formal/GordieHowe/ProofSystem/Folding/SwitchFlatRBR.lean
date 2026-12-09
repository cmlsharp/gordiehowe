-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatRecursive
public import GordieHowe.ProofSystem.Folding.SwitchTerminalRBR

@[expose] public section

/-!
# Scalar bad-event counts for every committed flat stage

The parent table at stage `s` is the one tagged Merkle tree fixed before
that stage's four scalar challenges. These counts apply to that complete
table, not to its challenge-dependent sparse verifier view.
-/

namespace GordieHowe.Folding.SwitchFlatRBR

open Finset GordieHowe.IOP RSCode GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule
open GordieHowe.Folding.SwitchFlatSemantics
open GordieHowe.Folding.SwitchTerminalRBR
open scoped Classical

variable {K : Type} [Field K] [Fintype K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d)

abbrev Full := FullTr (fun _ : PUnit => spec state d sh) term

/-- Stage-local agreement is computed on the full committed parent table. -/
def stageTable (f : Full state d sh) (s : Fin d) :
    Matrix K (2^4) (parentOracle state d sh f s).n :=
  (parentOracle state d sh f s).table

theorem stage_flip₀_count (f : Full state d sh) (s : Fin d)
    (hbad : ¬ Good (parentOracle state d sh f s).code
      (table₀ (stageTable state d sh f s))) :
    (univ.filter fun r₀ : K => Good (parentOracle state d sh f s).code
      (table₁ (stageTable state d sh f s) r₀)).card ≤
      8 * (parentOracle state d sh f s).n :=
  flip₀_count _ _ hbad

theorem stage_flip₁_count (f : Full state d sh) (s : Fin d) (r₀ : K)
    (hbad : ¬ Good (parentOracle state d sh f s).code
      (table₁ (stageTable state d sh f s) r₀)) :
    (univ.filter fun r₁ : K => Good (parentOracle state d sh f s).code
      (table₂ (stageTable state d sh f s) r₀ r₁)).card ≤
      4 * (parentOracle state d sh f s).n :=
  flip₁_count _ _ r₀ hbad

theorem stage_flip₂_count (f : Full state d sh) (s : Fin d) (r₀ r₁ : K)
    (hbad : ¬ Good (parentOracle state d sh f s).code
      (table₂ (stageTable state d sh f s) r₀ r₁)) :
    (univ.filter fun r₂ : K => Good (parentOracle state d sh f s).code
      (table₃ (stageTable state d sh f s) r₀ r₁ r₂)).card ≤
      2 * (parentOracle state d sh f s).n :=
  flip₂_count _ _ r₀ r₁ hbad

theorem stage_flip₃_count (f : Full state d sh) (s : Fin d) (r₀ r₁ r₂ : K)
    (hbad : ¬ Good (parentOracle state d sh f s).code
      (table₃ (stageTable state d sh f s) r₀ r₁ r₂)) :
    (univ.filter fun r₃ : K => Good (parentOracle state d sh f s).code
      (table₄ (stageTable state d sh f s) r₀ r₁ r₂ r₃)).card ≤
      (parentOracle state d sh f s).n :=
  flip₃_count _ _ r₀ r₁ r₂ hbad

/-- At an actual recursive stage, a fold error forces one of the four
prefix-local agreement transitions on its current state table. Identifying
that table with the shared tagged commitment is a separate chain invariant. -/
theorem stage_fold_error_forces_flip
    (f : Full state d sh) (s : Fin d) (current : State K)
    (hnum : current.num = claimCount state d sh s)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hk : current.O.code.k = sh.nodeK s.castSucc)
    (hfold : (stageStep state d sh f s current hnum hN hk).FoldError) :
    let S := stageStep state d sh f s current hnum hN hk
    let U := current.O.table
    let C := current.O.code
    let r₀ := S.point 0
    let r₁ := S.point 1
    let r₂ := S.point 2
    let r₃ := S.point 3
    (¬ Good C (table₀ U) ∧ Good C (table₁ U r₀)) ∨
    (¬ Good C (table₁ U r₀) ∧ Good C (table₂ U r₀ r₁)) ∨
    (¬ Good C (table₂ U r₀ r₁) ∧ Good C (table₃ U r₀ r₁ r₂)) ∨
    (¬ Good C (table₃ U r₀ r₁ r₂) ∧ Good C (table₄ U r₀ r₁ r₂ r₃)) :=
  fold_error_forces_scalar_flip _ hfold

end GordieHowe.Folding.SwitchFlatRBR
