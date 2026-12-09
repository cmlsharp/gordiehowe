-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatSemantics

@[expose] public section

/-! # Prefix locality of the public variable-query committed tables -/

namespace GordieHowe.Folding.SwitchVariableFlatPrefix

open GordieHowe.IOP
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchVariableFlatSemantics

variable {K : Type} [Field K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

abbrev Full := SwitchVariableFlatSemantics.Full state d sh q

def SamePrefix (f g : Full state d sh q) (k : Fin (11*d+2)) : Prop :=
  (f (.here PUnit.unit)).take k (Fin.le_last _) =
    (g (.here PUnit.unit)).take k (Fin.le_last _)

theorem witness_before (i : (spec state d sh q).ChallengeIdx)
    (tr : (spec state d sh q).Transcript i.1.castSucc)
    (ch : (spec state d sh q).Challenge i)
    (f : Full state d sh q)
    (heq : (f (.here PUnit.unit)).take i.1.succ (Fin.le_last _) =
      (spec state d sh q).concat tr ch) :
    (f (.here PUnit.unit)).take i.1.castSucc (Fin.le_last _) = tr := by
  have ht := congrArg (fun t : (spec state d sh q).Transcript i.1.succ =>
      t.take i.1.castSucc (Fin.castSucc_le_succ i.1)) heq
  exact ht.trans ((spec state d sh q).take_concat tr ch i.1.castSucc le_rfl)

theorem witness_challenge (i : (spec state d sh q).ChallengeIdx)
    (tr : (spec state d sh q).Transcript i.1.castSucc)
    (ch : (spec state d sh q).Challenge i)
    (f : Full state d sh q)
    (heq : (f (.here PUnit.unit)).take i.1.succ (Fin.le_last _) =
      (spec state d sh q).concat tr ch) :
    f (.here PUnit.unit) i.1 = ch := by
  have he := congrFun heq ⟨i.1.val, by simp⟩
  simp only [GordieHowe.IOP.ProtocolSpec.Transcript.take,
    (spec state d sh q).concat_apply_last] at he
  convert he using 1 <;> rfl

theorem round_eq_of_prefix (f g : Full state d sh q)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh q f g k)
    (i : Fin (11*d+1)) (hi : i.val < k.val) :
    f (.here PUnit.unit) i = g (.here PUnit.unit) i := by
  have he := congrFun h ⟨i.val, hi⟩
  exact he

/-- The entire round-zero commitment is fixed before any first-stage
challenge, for every choice of public q. -/
theorem root_parentOracle_eq_of_prefix
    (f g : Full state d sh q) (hpos : 0 < d)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh q f g k)
    (hk : 0 < k.val) :
    parentOracle state d sh q f ⟨0, hpos⟩ =
      parentOracle state d sh q g ⟨0, hpos⟩ := by
  have hroot := round_eq_of_prefix state d sh q f g k h 0 hk
  simp [parentOracle, parentTable,
    SwitchVariableFlatRead.parentColumns,
    SwitchVariableFlatRead.initialColumns, hroot]

/-- Every intermediate parent is the child commitment of the immediately
preceding stage, and hence is fixed before its own batch or query. -/
theorem intermediate_parentOracle_eq_of_prefix
    (f g : Full state d sh q) (s : Fin d) (hs0 : s.val ≠ 0)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh q f g k)
    (hbefore : (parentRound d s).val < k.val) :
    parentOracle state d sh q f s = parentOracle state d sh q g s := by
  let prev : Fin d := ⟨s.val-1, by omega⟩
  have hprev : prev.val+1<d := by dsimp [prev]; omega
  have hround : parentRound d s = SwitchFlatRead.stageRound d prev 9 := by
    apply Fin.ext
    simp [parentRound, SwitchFlatRead.stageRound, hs0, prev]
    omega
  have he := round_eq_of_prefix state d sh q f g k h
    (SwitchFlatRead.stageRound d prev 9) (hround ▸ hbefore)
  have he' : f (.here PUnit.unit)
      (SwitchFlatRead.stageRound d ⟨s.val-1, by omega⟩ 9) =
      g (.here PUnit.unit)
      (SwitchFlatRead.stageRound d ⟨s.val-1, by omega⟩ 9) := by
    simpa only [prev] using he
  simp [parentOracle, parentTable,
    SwitchVariableFlatRead.parentColumns,
    SwitchVariableFlatRead.childColumns, hs0, he']

theorem parentOracle_eq_of_prefix
    (f g : Full state d sh q) (s : Fin d)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh q f g k)
    (hbefore : (parentRound d s).val < k.val) :
    parentOracle state d sh q f s = parentOracle state d sh q g s := by
  by_cases hs0 : s.val = 0
  · have hs : s = ⟨0, by omega⟩ := Fin.ext hs0
    rw [hs] at hbefore ⊢
    exact root_parentOracle_eq_of_prefix state d sh q f g _ k h
      (by simpa [parentRound] using hbefore)
  · exact intermediate_parentOracle_eq_of_prefix state d sh q f g s hs0 k h hbefore

/-- The child oracle, including terminal disclosure, is fixed by the
transcript prefix ending before the query draw. -/
theorem childOracle_eq_of_prefix
    (f g : Full state d sh q) (s : Fin d)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh q f g k)
    (hbefore : (SwitchFlatRead.stageRound d s 9).val < k.val) :
    childOracle state d sh q f s = childOracle state d sh q g s := by
  by_cases hnext : s.val + 1 < d
  · rw [childOracle_eq_parentOracle_next state d sh q f s hnext,
      childOracle_eq_parentOracle_next state d sh q g s hnext]
    exact parentOracle_eq_of_prefix state d sh q f g _ k h (by
      change (11*s.val+1+9) < k.val
      exact hbefore)
  · have he := round_eq_of_prefix state d sh q f g k h
      (SwitchFlatRead.stageRound d s 9) hbefore
    simp [childOracle, hnext, SwitchVariableFlatRead.finalMessage, he]

theorem weights_eq_of_prefix (f g : Full state d sh q)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh q f g k)
    (s : Fin d)
    (hs : (SwitchFlatRead.stageRound d s 0).val < k.val) :
    SwitchVariableFlatRead.weights state d sh q (f (.here PUnit.unit)) s =
      SwitchVariableFlatRead.weights state d sh q (g (.here PUnit.unit)) s := by
  unfold SwitchVariableFlatRead.weights
  rw [round_eq_of_prefix state d sh q f g k h
    (SwitchFlatRead.stageRound d s 0) hs]

theorem roundMsg_eq_of_prefix (f g : Full state d sh q)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh q f g k)
    (s : Fin d) (j : Fin 4)
    (hs : (SwitchFlatRead.stageRound d s ⟨2*j.val+1, by omega⟩).val < k.val) :
    SwitchVariableFlatRead.roundMsg state d sh q (f (.here PUnit.unit)) s j =
      SwitchVariableFlatRead.roundMsg state d sh q (g (.here PUnit.unit)) s j := by
  unfold SwitchVariableFlatRead.roundMsg
  rw [round_eq_of_prefix state d sh q f g k h
    (SwitchFlatRead.stageRound d s ⟨2*j.val+1, by omega⟩) hs]

theorem point_eq_of_prefix (f g : Full state d sh q)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh q f g k)
    (s : Fin d) (j : Fin 4)
    (hs : (SwitchFlatRead.stageRound d s ⟨2*j.val+2, by omega⟩).val < k.val) :
    SwitchVariableFlatRead.point state d sh q (f (.here PUnit.unit)) s j =
      SwitchVariableFlatRead.point state d sh q (g (.here PUnit.unit)) s j := by
  unfold SwitchVariableFlatRead.point
  rw [round_eq_of_prefix state d sh q f g k h
    (SwitchFlatRead.stageRound d s ⟨2*j.val+2, by omega⟩) hs]

private theorem step_ext_heq {current : State K} (A B : Step current)
    (hw : A.weights = B.weights)
    (hr : A.roundMsg = B.roundMsg)
    (hp : A.point = B.point)
    (hc : A.child = B.child)
    (hl : HEq A.place B.place)
    (hq : A.queries = B.queries) : A = B := by
  cases A with
  | mk wa ra pa ca la qa =>
    cases B with
    | mk wb rb pb cb lb qb =>
      cases hw
      cases hr
      cases hp
      cases hc
      cases hq
      exact congrArg (fun l => Step.mk wa ra pa ca l qa) (eq_of_heq hl)

/-- All stage fields except Q are fixed by the prefix ending just after
the child commitment or terminal disclosure. This is the causal freezing
fact needed by the variable-size query local count. -/
theorem stageStep_query_update_eq_of_prefix
    (f g : Full state d sh q)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh q f g k)
    (s : Fin d) (hs : (SwitchFlatRead.stageRound d s 9).val < k.val)
    (current : State K)
    (hnum : current.num = claimCount state d q s)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hk : current.O.code.k = sh.nodeK s.castSucc)
    (Q : Finset (Fin current.O.n)) :
    {stageStep state d sh q f s current hnum hN hk with queries := Q} =
      {stageStep state d sh q g s current hnum hN hk with queries := Q} := by
  have hb := weights_eq_of_prefix state d sh q f g k h s (by
    change 11*s.val+1+9 < k.val at hs
    change 11*s.val+1+0 < k.val
    omega)
  have hr : ∀ j : Fin 4,
      SwitchVariableFlatRead.roundMsg state d sh q (f (.here PUnit.unit)) s j =
        SwitchVariableFlatRead.roundMsg state d sh q (g (.here PUnit.unit)) s j := by
    intro j
    apply roundMsg_eq_of_prefix state d sh q f g k h s j
    change 11*s.val+1+(2*j.val+1) < k.val
    change 11*s.val+1+9 < k.val at hs
    omega
  have hp : ∀ j : Fin 4,
      SwitchVariableFlatRead.point state d sh q (f (.here PUnit.unit)) s j =
        SwitchVariableFlatRead.point state d sh q (g (.here PUnit.unit)) s j := by
    intro j
    apply point_eq_of_prefix state d sh q f g k h s j
    change 11*s.val+1+(2*j.val+2) < k.val
    change 11*s.val+1+9 < k.val at hs
    omega
  have hc := childOracle_eq_of_prefix state d sh q f g s k h hs
  apply step_ext_heq
  · simp only [stageStep]
    rw [hb]
  · simpa only [stageStep] using funext hr
  · simpa only [stageStep] using funext hp
  · simpa only [stageStep] using hc
  · rfl
  · rfl

theorem queryVal_eq_of_prefix
    (f g : Full state d sh q)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh q f g k)
    (s : Fin d) (hs : 11*s.val+11 < k.val) :
    queryVal state d sh q f.challenges s =
      queryVal state d sh q g.challenges s := by
  unfold SwitchVariableFlatSchedule.queryVal
  have he := round_eq_of_prefix state d sh q f g k h
    ⟨11*s.val+11, by omega⟩ hs
  exact congrArg (fun ch => (query_type state d sh q s) ▸ ch) he

theorem stageStep_eq_of_prefix
    (f g : Full state d sh q)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh q f g k)
    (s : Fin d) (hs : (SwitchFlatRead.stageRound d s 10).val < k.val)
    (current : State K)
    (hnum : current.num = claimCount state d q s)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hk : current.O.code.k = sh.nodeK s.castSucc) :
    stageStep state d sh q f s current hnum hN hk =
      stageStep state d sh q g s current hnum hN hk := by
  have hq := queryVal_eq_of_prefix state d sh q f g k h s (by
    change 11*s.val+11 < k.val at hs
    exact hs)
  calc
    stageStep state d sh q f s current hnum hN hk =
        {stageStep state d sh q f s current hnum hN hk with
          queries := (stageStep state d sh q g s current hnum hN hk).queries} := by
            simp only [stageStep, hq]
    _ = stageStep state d sh q g s current hnum hN hk := by
      rw [stageStep_query_update_eq_of_prefix state d sh q f g k h s (by
        change 11*s.val+1+9 < k.val
        change 11*s.val+1+10 < k.val at hs
        omega) current hnum hN hk]

theorem stageStep_heq_of_prefix
    (f g : Full state d sh q)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh q f g k)
    (s : Fin d) (hs : (SwitchFlatRead.stageRound d s 10).val < k.val)
    (a b : State K) (hab : a = b)
    (hna : a.num = claimCount state d q s)
    (hNa : a.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hka : a.O.code.k = sh.nodeK s.castSucc)
    (hnb : b.num = claimCount state d q s)
    (hNb : b.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hkb : b.O.code.k = sh.nodeK s.castSucc) :
    HEq (stageStep state d sh q f s a hna hNa hka)
      (stageStep state d sh q g s b hnb hNb hkb) := by
  cases hab
  exact heq_of_eq (stageStep_eq_of_prefix state d sh q f g k h s hs a hna hNa hka)

theorem stageStep_query_update_heq_of_prefix
    (f g : Full state d sh q)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh q f g k)
    (s : Fin d) (hs : (SwitchFlatRead.stageRound d s 9).val < k.val)
    (a b : State K) (hab : a = b)
    (hna : a.num = claimCount state d q s)
    (hNa : a.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hka : a.O.code.k = sh.nodeK s.castSucc)
    (hnb : b.num = claimCount state d q s)
    (hNb : b.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hkb : b.O.code.k = sh.nodeK s.castSucc)
    (Q : Finset (Fin a.O.n)) :
    HEq ({stageStep state d sh q f s a hna hNa hka with queries := Q} : Step a)
      ({stageStep state d sh q g s b hnb hNb hkb with
        queries := hab ▸ Q} : Step b) := by
  cases hab
  exact heq_of_eq (stageStep_query_update_eq_of_prefix
    state d sh q f g k h s hs a hna hNa hka Q)

end GordieHowe.Folding.SwitchVariableFlatPrefix
