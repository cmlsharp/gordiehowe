-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatStageTransport
public import GordieHowe.ProofSystem.Folding.SwitchFlatBadEvents

@[expose] public section

/-! # Full-table recursive bad events for variable stage queries -/

namespace GordieHowe.Folding.SwitchVariableFlatBadEvents

open GordieHowe.IOP
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain term)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchVariableFlatStageTransport
open GordieHowe.Folding.SwitchVariableFlatSemantics
open GordieHowe.Folding.SwitchTerminalRBR

variable {K : Type} [Field K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

abbrev Full := SwitchVariableFlatSemantics.Full state d sh q

noncomputable def claimsOf (f : Full state d sh q) (s : Fin d) :
    ClaimsAt state d sh q s := by
  by_cases hz : s.val = 0
  · have hpos : 0 < d := by have := s.isLt; omega
    have heq : s = ⟨0, hpos⟩ := Fin.ext hz
    exact heq.symm ▸ rootClaims state d sh q hpos
  · let prev : Fin d := ⟨s.val - 1, by omega⟩
    have hnext : prev.val + 1 < d := by dsimp [prev]; omega
    have heq : (⟨prev.val + 1, hnext⟩ : Fin d) = s :=
      Fin.ext (by dsimp [prev]; omega)
    exact heq ▸ nextClaims state d sh q f prev hnext (claimsOf f prev)
termination_by s.val

theorem claimsOf_zero (f : Full state d sh q) (hpos : 0 < d) :
    claimsOf state d sh q f ⟨0, hpos⟩ = rootClaims state d sh q hpos := by
  simp [claimsOf]

theorem claimsOf_next (f : Full state d sh q) (s : Fin d)
    (hnext : s.val + 1 < d) :
    claimsOf state d sh q f ⟨s.val + 1, hnext⟩ =
      nextClaims state d sh q f s hnext (claimsOf state d sh q f s) := by
  conv_lhs => rw [claimsOf]
  simp

def stageBad (f : Full state d sh q) (s : Fin d) : Prop :=
  (stepAt state d sh q f s (claimsOf state d sh q f s)).Bad

private theorem tail_badEvent_congr_state
    (f : Full state d sh q) (s : Fin d) (remaining : ℕ)
    (hrem : s.val + remaining = d)
    {a b : State K} (heq : a = b)
    (hnumA : a.num = claimCount state d q s)
    (hNA : a.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hkA : a.O.code.k = sh.nodeK s.castSucc)
    (hnumB : b.num = claimCount state d q s)
    (hNB : b.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hkB : b.O.code.k = sh.nodeK s.castSucc) :
    (SwitchVariableFlatRecursive.tailChain state d sh q f s remaining hrem
      a hnumA hNA hkA).badEvent ↔
    (SwitchVariableFlatRecursive.tailChain state d sh q f s remaining hrem
      b hnumB hNB hkB).badEvent := by
  cases heq
  rfl

private theorem tail_bad_step_next
    (f : Full state d sh q) (s : Fin d) (hnext : s.val + 1 < d)
    (r : ℕ) (hrem : (s.val + 1) + r = d)
    (claims : ClaimsAt state d sh q s) :
    (SwitchVariableFlatRecursive.tailChain state d sh q f ⟨s.val + 1, hnext⟩ r hrem
      (stepAt state d sh q f s claims).out
      (stageStep_next_num state d sh q f s hnext
        (stateAt state d sh q f s claims)
        (stateAt_num state d sh q f s claims)
        (stateAt_n state d sh q f s claims)
        (stateAt_k state d sh q f s claims))
      (stageStep_next_n state d sh q f s hnext
        (stateAt state d sh q f s claims)
        (stateAt_num state d sh q f s claims)
        (stateAt_n state d sh q f s claims)
        (stateAt_k state d sh q f s claims))
      (stageStep_next_k state d sh q f s hnext
        (stateAt state d sh q f s claims)
        (stateAt_num state d sh q f s claims)
        (stateAt_n state d sh q f s claims)
        (stateAt_k state d sh q f s claims))).badEvent ↔
    (SwitchVariableFlatRecursive.tailChain state d sh q f ⟨s.val + 1, hnext⟩ r hrem
      (stateAt state d sh q f ⟨s.val + 1, hnext⟩
        (nextClaims state d sh q f s hnext claims))
      (stateAt_num state d sh q f ⟨s.val + 1, hnext⟩
        (nextClaims state d sh q f s hnext claims))
      (stateAt_n state d sh q f ⟨s.val + 1, hnext⟩
        (nextClaims state d sh q f s hnext claims))
      (stateAt_k state d sh q f ⟨s.val + 1, hnext⟩
        (nextClaims state d sh q f s hnext claims))).badEvent :=
  tail_badEvent_congr_state state d sh q f ⟨s.val + 1, hnext⟩ r hrem
    (stepAt_out_eq_stateAt_next state d sh q f s hnext claims) _ _ _ _ _ _

/-- Every bad event of the full recursive chain has a concrete stage
number and is evaluated on that stage's previously committed full table. -/
theorem tail_badEvent_has_stage (f : Full state d sh q)
    (s : Fin d) (remaining : ℕ) (hrem : s.val + remaining = d)
    (hbad : (SwitchVariableFlatRecursive.tailChain state d sh q f s remaining hrem
      (stateAt state d sh q f s (claimsOf state d sh q f s))
      (stateAt_num state d sh q f s _)
      (stateAt_n state d sh q f s _)
      (stateAt_k state d sh q f s _)).badEvent) :
    ∃ t : Fin d, s.val ≤ t.val ∧ stageBad state d sh q f t := by
  induction remaining generalizing s with
  | zero =>
    have : False := by have hs := s.isLt; omega
    exact this.elim
  | succ r ih =>
    by_cases hlast : r = 0
    · subst r
      simp [SwitchVariableFlatRecursive.tailChain, Chain.badEvent, stageBad] at hbad
      exact ⟨s, le_rfl, hbad⟩
    · have hnext : s.val + 1 < d := by omega
      let next : Fin d := ⟨s.val + 1, hnext⟩
      have hrem' : next.val + r = d := by dsimp [next]; omega
      simp [SwitchVariableFlatRecursive.tailChain, hlast, Chain.badEvent] at hbad
      rcases hbad with hhere | hrest
      · exact ⟨s, le_rfl, hhere⟩
      · have hn := (tail_bad_step_next state d sh q f s hnext r hrem'
          (claimsOf state d sh q f s)).mp hrest
        rw [← claimsOf_next state d sh q f s hnext] at hn
        obtain ⟨t, ht, hb⟩ := ih next hrem' hn
        exact ⟨t, by have := ht; dsimp [next] at this; omega, hb⟩

theorem chain_badEvent_has_stage (f : Full state d sh q) (hpos : 0 < d)
    (hbad : (SwitchVariableFlatRecursive.chain state d sh q f hpos).badEvent) :
    ∃ s : Fin d, stageBad state d sh q f s := by
  let first : Fin d := ⟨0, hpos⟩
  have hroot : claimsOf state d sh q f first = rootClaims state d sh q hpos :=
    claimsOf_zero state d sh q f hpos
  have hbad' : (SwitchVariableFlatRecursive.tailChain state d sh q f first d
      (by simp [first])
      (stateAt state d sh q f first (claimsOf state d sh q f first))
      (stateAt_num state d sh q f first _)
      (stateAt_n state d sh q f first _)
      (stateAt_k state d sh q f first _)).badEvent := by
    rw [hroot]
    exact hbad
  obtain ⟨s, _, hs⟩ := tail_badEvent_has_stage state d sh q f first d
    (by simp [first]) hbad'
  exact ⟨s, hs⟩

end GordieHowe.Folding.SwitchVariableFlatBadEvents
