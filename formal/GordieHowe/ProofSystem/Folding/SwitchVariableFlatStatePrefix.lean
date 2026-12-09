-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatEventAddress
public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatPrefix

@[expose] public section

/-! # Causal locality of q-dependent recursive entering states -/

namespace GordieHowe.Folding.SwitchVariableFlatStatePrefix

open GordieHowe.IOP
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain parentRound parentRound_zero term)
open GordieHowe.Folding.SwitchFlatRead (stageRound)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchVariableFlatRead
open GordieHowe.Folding.SwitchVariableFlatStageTransport
open GordieHowe.Folding.SwitchVariableFlatBadEvents
open GordieHowe.Folding.SwitchVariableFlatSemantics
open GordieHowe.Folding.SwitchVariableFlatPrefix

variable {K : Type} [Field K] [Fintype K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

abbrev Full := SwitchVariableFlatSemantics.Full state d sh q

private theorem state_ext_heq {a b : State K}
    (hO : a.O = b.O) (hn : a.num = b.num)
    (hc : HEq a.claim b.claim) : a = b := by
  cases a with
  | mk Oa na ca =>
    cases b with
    | mk Ob nb cb =>
      cases hO
      cases hn
      cases hc
      rfl

private theorem out_eq_of_step_heq {a b : State K} (hab : a = b)
    {A : Step a} {B : Step b} (h : HEq A B) : A.out = B.out := by
  cases hab
  have heq : A = B := eq_of_heq h
  cases heq
  rfl

theorem root_state_eq_of_prefix (hpos : 0 < d) (f g : Full state d sh q)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh q f g k)
    (hk : 0 < k.val) :
    stateAt state d sh q f ⟨0, hpos⟩
      (claimsOf state d sh q f ⟨0, hpos⟩) =
    stateAt state d sh q g ⟨0, hpos⟩
      (claimsOf state d sh q g ⟨0, hpos⟩) := by
  rw [claimsOf_zero, claimsOf_zero]
  have hp : (parentRound d ⟨0,hpos⟩).val < k.val := by
    simpa [parentRound_zero] using hk
  have he := parentOracle_eq_of_prefix state d sh q f g ⟨0,hpos⟩ k h hp
  apply state_ext_heq
    (a := stateAt state d sh q f ⟨0,hpos⟩ (rootClaims state d sh q hpos))
    (b := stateAt state d sh q g ⟨0,hpos⟩ (rootClaims state d sh q hpos)) he rfl
  change HEq (rootClaims state d sh q hpos) (rootClaims state d sh q hpos)
  rfl


theorem stepAt_out_eq_of_prefix (f g : Full state d sh q)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh q f g k)
    (s : Fin d) (hs : (stageRound d s 10).val < k.val)
    (cf cg : ClaimsAt state d sh q s)
    (hstate : stateAt state d sh q f s cf = stateAt state d sh q g s cg) :
    (stepAt state d sh q f s cf).out =
      (stepAt state d sh q g s cg).out := by
  apply out_eq_of_step_heq hstate
  exact stageStep_heq_of_prefix state d sh q f g k h s hs
    (stateAt state d sh q f s cf) (stateAt state d sh q g s cg) hstate
    (stateAt_num state d sh q f s cf)
    (stateAt_n state d sh q f s cf)
    (stateAt_k state d sh q f s cf)
    (stateAt_num state d sh q g s cg)
    (stateAt_n state d sh q g s cg)
    (stateAt_k state d sh q g s cg)

/-- Prefix locality of an incoming state advances to the next stage after
the previous query has been sampled. The intermediate child is the same
shared commitment used as that next parent. -/
theorem next_state_eq_of_prefix (f g : Full state d sh q)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh q f g k)
    (s : Fin d) (hnext : s.val + 1 < d)
    (hs : (stageRound d s 10).val < k.val)
    (hstate : stateAt state d sh q f s (claimsOf state d sh q f s) =
      stateAt state d sh q g s (claimsOf state d sh q g s)) :
    stateAt state d sh q f ⟨s.val+1,hnext⟩
      (claimsOf state d sh q f ⟨s.val+1,hnext⟩) =
    stateAt state d sh q g ⟨s.val+1,hnext⟩
      (claimsOf state d sh q g ⟨s.val+1,hnext⟩) := by
  rw [claimsOf_next, claimsOf_next]
  exact (stepAt_out_eq_stateAt_next state d sh q f s hnext
      (claimsOf state d sh q f s)).symm.trans
    ((stepAt_out_eq_of_prefix state d sh q f g k h s hs
      (claimsOf state d sh q f s) (claimsOf state d sh q g s) hstate).trans
      (stepAt_out_eq_stateAt_next state d sh q g s hnext
        (claimsOf state d sh q g s)))

/-- The entering state at every stage depends only on the previously
received flat prefix. In particular all earlier exact-size query subsets
and their ordered child claims are fixed before this stage's batch draw. -/
theorem stateAt_eq_of_prefix (f g : Full state d sh q)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh q f g k)
    (s : Fin d) (hs : (stageRound d s 0).val ≤ k.val) :
    stateAt state d sh q f s (claimsOf state d sh q f s) =
      stateAt state d sh q g s (claimsOf state d sh q g s) := by
  cases d with
  | zero => exact s.elim0
  | succ n =>
    induction s using Fin.induction with
    | zero =>
      apply root_state_eq_of_prefix state (n+1) sh q (Nat.zero_lt_succ n) f g k h
      change 11*0+1+0 ≤ k.val at hs
      omega
    | succ s ih =>
      let prev : Fin (n+1) := s.castSucc
      have hnext : prev.val+1<n+1 := by
        simpa [prev] using Nat.succ_lt_succ s.isLt
      have hp : (stageRound (n+1) prev 0).val ≤ k.val := by
        change 11*prev.val+1+0 ≤ k.val
        change 11*s.succ.val+1+0 ≤ k.val at hs
        simp only [prev, Fin.val_castSucc, Fin.val_succ] at *
        omega
      have hq : (stageRound (n+1) prev 10).val < k.val := by
        change 11*prev.val+1+10 < k.val
        change 11*s.succ.val+1+0 ≤ k.val at hs
        simp only [prev, Fin.val_castSucc, Fin.val_succ] at *
        omega
      have heq : (⟨prev.val+1,hnext⟩ : Fin (n+1)) = s.succ :=
        Fin.ext (by simp [prev])
      have hr := next_state_eq_of_prefix state (n+1) sh q f g k h
        prev hnext hq (ih hp)
      rw [heq] at hr
      exact hr

end GordieHowe.Folding.SwitchVariableFlatStatePrefix
