-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatStageTransport
public import GordieHowe.ProofSystem.Folding.SwitchFlatRBR

@[expose] public section

/-!
# Stage-indexed bad events in the physical flat transcript

The claim array entering a stage is reconstructed by the exact sequence
of earlier sampled column sets. This gives a fixed, public stage address
for every full-table bad event of the recursive chain.
-/

namespace GordieHowe.Folding.SwitchFlatBadEvents

open GordieHowe.IOP
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule
open GordieHowe.Folding.SwitchFlatStageTransport
open GordieHowe.Folding.SwitchFlatSemantics
open GordieHowe.Folding.SwitchTerminalRBR

variable {K : Type} [Field K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d)

abbrev Full := FullTr (fun _ : PUnit => spec state d sh) term

/-- The claims entering a stage are fixed by the earlier flat transcript.
The recursion decreases the public stage number. -/
noncomputable def claimsOf (f : Full state d sh) (s : Fin d) :
    ClaimsAt state d sh s := by
  by_cases hz : s.val = 0
  · have hpos : 0 < d := by have := s.isLt; omega
    have heq : s = ⟨0, hpos⟩ := Fin.ext hz
    exact heq.symm ▸ rootClaims state d sh hpos
  · let prev : Fin d := ⟨s.val - 1, by omega⟩
    have hnext : prev.val + 1 < d := by dsimp [prev]; omega
    have heq : (⟨prev.val + 1, hnext⟩ : Fin d) = s :=
      Fin.ext (by dsimp [prev]; omega)
    exact heq ▸ nextClaims state d sh f prev hnext (claimsOf f prev)
termination_by s.val

theorem claimsOf_zero (f : Full state d sh) (hpos : 0 < d) :
    claimsOf state d sh f ⟨0, hpos⟩ = rootClaims state d sh hpos := by
  simp [claimsOf]

theorem claimsOf_next (f : Full state d sh) (s : Fin d)
    (hnext : s.val + 1 < d) :
    claimsOf state d sh f ⟨s.val + 1, hnext⟩ =
      nextClaims state d sh f s hnext (claimsOf state d sh f s) := by
  conv_lhs => rw [claimsOf]
  simp

theorem claimsOf_mask (f : Full state d sh) (s : Fin d) :
    claimsOf state d sh (SwitchFlatView.maskFull state d sh f) s =
      claimsOf state d sh f s := by
  cases d with
  | zero => exact s.elim0
  | succ n =>
    induction s using Fin.induction with
    | zero =>
      have hpos : 0 < n + 1 := Nat.zero_lt_succ n
      exact (claimsOf_zero state (n+1) sh
        (SwitchFlatView.maskFull state (n+1) sh f) hpos).trans
        (claimsOf_zero state (n+1) sh f hpos).symm
    | succ s ih =>
      have hnext : s.castSucc.val + 1 < n + 1 := by
        simpa only [Fin.val_castSucc] using Nat.succ_lt_succ s.isLt
      have heq : s.succ = ⟨s.castSucc.val + 1, hnext⟩ := rfl
      rw [heq, claimsOf_next, claimsOf_next,
        nextClaims_mask, ih]

def stageBad (f : Full state d sh) (s : Fin d) : Prop :=
  (stepAt state d sh f s (claimsOf state d sh f s)).Bad

/-- A full-table fold error at a concrete stage is witnessed by one of
four first agreement transitions on that stage's fixed parent tree. -/
theorem stage_fold_error_has_flip [Fintype K]
    (f : Full state d sh) (s : Fin d)
    (hfold : (stepAt state d sh f s (claimsOf state d sh f s)).FoldError) :
    let O := parentOracle state d sh f s
    let S := stepAt state d sh f s (claimsOf state d sh f s)
    let U := O.table
    let r₀ := S.point 0
    let r₁ := S.point 1
    let r₂ := S.point 2
    let r₃ := S.point 3
    (¬ Good O.code (table₀ U) ∧ Good O.code (table₁ U r₀)) ∨
    (¬ Good O.code (table₁ U r₀) ∧ Good O.code (table₂ U r₀ r₁)) ∨
    (¬ Good O.code (table₂ U r₀ r₁) ∧ Good O.code (table₃ U r₀ r₁ r₂)) ∨
    (¬ Good O.code (table₃ U r₀ r₁ r₂) ∧ Good O.code (table₄ U r₀ r₁ r₂ r₃)) :=
  SwitchTerminalRBR.fold_error_forces_scalar_flip _ hfold

private theorem tail_badEvent_congr_state
    (f : Full state d sh) (s : Fin d) (remaining : ℕ)
    (hrem : s.val + remaining = d)
    {a b : State K} (heq : a = b)
    (hnumA : a.num = claimCount state d sh s)
    (hNA : a.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hkA : a.O.code.k = sh.nodeK s.castSucc)
    (hnumB : b.num = claimCount state d sh s)
    (hNB : b.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hkB : b.O.code.k = sh.nodeK s.castSucc) :
    (SwitchFlatRecursive.tailChain state d sh f s remaining hrem
      a hnumA hNA hkA).badEvent ↔
    (SwitchFlatRecursive.tailChain state d sh f s remaining hrem
      b hnumB hNB hkB).badEvent := by
  cases heq
  rfl

private theorem tail_bad_step_next
    (f : Full state d sh) (s : Fin d) (hnext : s.val + 1 < d)
    (r : ℕ) (hrem : (s.val + 1) + r = d)
    (claims : ClaimsAt state d sh s) :
    (SwitchFlatRecursive.tailChain state d sh f ⟨s.val + 1, hnext⟩ r hrem
      (stepAt state d sh f s claims).out
      (stageStep_next_num state d sh f s hnext
        (stateAt state d sh f s claims)
        (stateAt_num state d sh f s claims)
        (stateAt_n state d sh f s claims)
        (stateAt_k state d sh f s claims))
      (stageStep_next_n state d sh f s hnext
        (stateAt state d sh f s claims)
        (stateAt_num state d sh f s claims)
        (stateAt_n state d sh f s claims)
        (stateAt_k state d sh f s claims))
      (stageStep_next_k state d sh f s hnext
        (stateAt state d sh f s claims)
        (stateAt_num state d sh f s claims)
        (stateAt_n state d sh f s claims)
        (stateAt_k state d sh f s claims))).badEvent ↔
    (SwitchFlatRecursive.tailChain state d sh f ⟨s.val + 1, hnext⟩ r hrem
      (stateAt state d sh f ⟨s.val + 1, hnext⟩
        (nextClaims state d sh f s hnext claims))
      (stateAt_num state d sh f ⟨s.val + 1, hnext⟩
        (nextClaims state d sh f s hnext claims))
      (stateAt_n state d sh f ⟨s.val + 1, hnext⟩
        (nextClaims state d sh f s hnext claims))
      (stateAt_k state d sh f ⟨s.val + 1, hnext⟩
        (nextClaims state d sh f s hnext claims))).badEvent :=
  tail_badEvent_congr_state state d sh f ⟨s.val + 1, hnext⟩ r hrem
    (stepAt_out_eq_stateAt_next state d sh f s hnext claims) _ _ _ _ _ _

/-- Every bad event of the full recursive chain has a concrete stage
number and is evaluated on that stage's previously committed full table. -/
theorem tail_badEvent_has_stage (f : Full state d sh)
    (s : Fin d) (remaining : ℕ) (hrem : s.val + remaining = d)
    (hbad : (SwitchFlatRecursive.tailChain state d sh f s remaining hrem
      (stateAt state d sh f s (claimsOf state d sh f s))
      (stateAt_num state d sh f s _)
      (stateAt_n state d sh f s _)
      (stateAt_k state d sh f s _)).badEvent) :
    ∃ t : Fin d, s.val ≤ t.val ∧ stageBad state d sh f t := by
  induction remaining generalizing s with
  | zero =>
    have : False := by have hs := s.isLt; omega
    exact this.elim
  | succ r ih =>
    by_cases hlast : r = 0
    · subst r
      simp [SwitchFlatRecursive.tailChain, Chain.badEvent, stageBad] at hbad
      exact ⟨s, le_rfl, hbad⟩
    · have hnext : s.val + 1 < d := by omega
      let next : Fin d := ⟨s.val + 1, hnext⟩
      have hrem' : next.val + r = d := by dsimp [next]; omega
      simp [SwitchFlatRecursive.tailChain, hlast, Chain.badEvent] at hbad
      rcases hbad with hhere | hrest
      · exact ⟨s, le_rfl, hhere⟩
      · have hn := (tail_bad_step_next state d sh f s hnext r hrem'
          (claimsOf state d sh f s)).mp hrest
        rw [← claimsOf_next state d sh f s hnext] at hn
        obtain ⟨t, ht, hb⟩ := ih next hrem' hn
        exact ⟨t, by have := ht; dsimp [next] at this; omega, hb⟩

theorem chain_badEvent_has_stage (f : Full state d sh) (hpos : 0 < d)
    (hbad : (SwitchFlatRecursive.chain state d sh f hpos).badEvent) :
    ∃ s : Fin d, stageBad state d sh f s := by
  let first : Fin d := ⟨0, hpos⟩
  have hroot : claimsOf state d sh f first = rootClaims state d sh hpos :=
    claimsOf_zero state d sh f hpos
  have hbad' : (SwitchFlatRecursive.tailChain state d sh f first d
      (by simp [first])
      (stateAt state d sh f first (claimsOf state d sh f first))
      (stateAt_num state d sh f first _)
      (stateAt_n state d sh f first _)
      (stateAt_k state d sh f first _)).badEvent := by
    rw [hroot]
    exact hbad
  obtain ⟨s, _, hs⟩ := tail_badEvent_has_stage state d sh f first d
    (by simp [first]) hbad'
  exact ⟨s, hs⟩

/-- The physical acceptance and causal extractor-failure event has a
concrete offending stage in the fixed full-table transcript. -/
theorem physical_failure_has_bad_stage [DecidableEq K]
    (f : Full state d sh) (hpos : 0 < d)
    (hv : (SwitchFlatRecursive.physicalModel state d sh hpos).V PUnit.unit f = true)
    (c : ChIdx (fun _ : PUnit => spec state d sh) term)
    (hfail : (PUnit.unit,
      SwitchFlatCausal.extractor state d sh c PUnit.unit (f.past c)) ∉
        SwitchFlatCausal.publicRel state) :
    ∃ s : Fin d, stageBad state d sh f s :=
  chain_badEvent_has_stage state d sh f hpos
    (physical_accept_extractor_failure_implies_bad state d sh f hpos hv c hfail)

end GordieHowe.Folding.SwitchFlatBadEvents
