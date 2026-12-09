-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatEventAddress

@[expose] public section

/-!
# Prefix locality of committed flat switch tables

Two complete transcripts with the same typed prefix have the same full
previously committed parent table at every stage whose commitment round
lies inside that prefix.
-/

namespace GordieHowe.Folding.SwitchFlatPrefix

open GordieHowe.IOP
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule
open GordieHowe.Folding.SwitchFlatSemantics
open GordieHowe.Folding.SwitchFlatView
open GordieHowe.Folding.SwitchFlatRead

variable {K : Type} [Field K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d)

abbrev Full := FullTr (fun _ : PUnit => spec state d sh) term

def SamePrefix (f g : Full state d sh) (k : Fin (11*d+2)) : Prop :=
  (f (.here PUnit.unit)).take k (Fin.le_last _) =
    (g (.here PUnit.unit)).take k (Fin.le_last _)

theorem witness_before (i : (spec state d sh).ChallengeIdx)
    (tr : (spec state d sh).Transcript i.1.castSucc)
    (ch : (spec state d sh).Challenge i)
    (f : Full state d sh)
    (heq : (f (.here PUnit.unit)).take i.1.succ (Fin.le_last _) =
      (spec state d sh).concat tr ch) :
    (f (.here PUnit.unit)).take i.1.castSucc (Fin.le_last _) = tr := by
  have ht := congrArg (fun t : (spec state d sh).Transcript i.1.succ =>
      t.take i.1.castSucc (Fin.castSucc_le_succ i.1)) heq
  exact ht.trans ((spec state d sh).take_concat tr ch i.1.castSucc le_rfl)

theorem witness_challenge (i : (spec state d sh).ChallengeIdx)
    (tr : (spec state d sh).Transcript i.1.castSucc)
    (ch : (spec state d sh).Challenge i)
    (f : Full state d sh)
    (heq : (f (.here PUnit.unit)).take i.1.succ (Fin.le_last _) =
      (spec state d sh).concat tr ch) :
    f (.here PUnit.unit) i.1 = ch := by
  have he := congrFun heq ⟨i.1.val, by simp⟩
  simp only [GordieHowe.IOP.ProtocolSpec.Transcript.take,
    (spec state d sh).concat_apply_last] at he
  convert he using 1 <;> rfl

theorem round_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh f g k)
    (i : Fin (11*d+1)) (hi : i.val < k.val) :
    f (.here PUnit.unit) i = g (.here PUnit.unit) i := by
  have he := congrFun h ⟨i.val, hi⟩
  exact he

theorem parentColumn_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh f g k)
    (s : Fin d) (hs : (parentRound d s).val < k.val)
    (j : Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩)) :
    parentColumn state d sh f s j = parentColumn state d sh g s j := by
  simp only [parentColumn, parentMessage]
  rw [round_eq_of_prefix state d sh f g k h (parentRound d s) hs]

theorem parentTable_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh f g k)
    (s : Fin d) (hs : (parentRound d s).val < k.val) :
    parentTable state d sh f s = parentTable state d sh g s := by
  funext row j
  exact congrFun (parentColumn_eq_of_prefix state d sh f g k h s hs j) row

theorem parentOracle_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh f g k)
    (s : Fin d) (hs : (parentRound d s).val < k.val) :
    parentOracle state d sh f s = parentOracle state d sh g s := by
  unfold parentOracle
  rw [parentTable_eq_of_prefix state d sh f g k h s hs]

theorem weights_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh f g k)
    (s : Fin d) (hs : (stageRound d s 0).val < k.val) :
    weights state d sh (f (.here PUnit.unit)) s =
      weights state d sh (g (.here PUnit.unit)) s := by
  unfold weights
  rw [round_eq_of_prefix state d sh f g k h (stageRound d s 0) hs]

theorem roundMsg_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh f g k)
    (s : Fin d) (j : Fin 4)
    (hs : (stageRound d s ⟨2*j.val+1, by omega⟩).val < k.val) :
    roundMsg state d sh (f (.here PUnit.unit)) s j =
      roundMsg state d sh (g (.here PUnit.unit)) s j := by
  unfold roundMsg
  rw [round_eq_of_prefix state d sh f g k h
    (stageRound d s ⟨2*j.val+1, by omega⟩) hs]

theorem point_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh f g k)
    (s : Fin d) (j : Fin 4)
    (hs : (stageRound d s ⟨2*j.val+2, by omega⟩).val < k.val) :
    point state d sh (f (.here PUnit.unit)) s j =
      point state d sh (g (.here PUnit.unit)) s j := by
  unfold point
  rw [round_eq_of_prefix state d sh f g k h
    (stageRound d s ⟨2*j.val+2, by omega⟩) hs]

theorem queryVal_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh f g k)
    (s : Fin d) (hs : 11*s.val+11 < k.val) :
    queryVal state d sh f.challenges s =
      queryVal state d sh g.challenges s := by
  unfold queryVal
  have he := round_eq_of_prefix state d sh f g k h
    ⟨11*s.val+11, by omega⟩ hs
  exact congrArg (fun ch => (query_type state d sh s) ▸ ch) he

theorem finalMessage_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh f g k)
    (s : Fin d) (hlast : s.val+1=d)
    (hs : (stageRound d s 9).val < k.val) :
    finalMessage state d sh (f (.here PUnit.unit)) s hlast =
      finalMessage state d sh (g (.here PUnit.unit)) s hlast := by
  unfold finalMessage
  rw [round_eq_of_prefix state d sh f g k h (stageRound d s 9) hs]

theorem childOracle_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh f g k)
    (s : Fin d) (hs : (stageRound d s 9).val < k.val) :
    childOracle state d sh f s = childOracle state d sh g s := by
  by_cases hnext : s.val+1<d
  · have hp : parentRound d ⟨s.val+1, hnext⟩ = stageRound d s 9 := by
      apply Fin.ext
      simp [parentRound_next, stageRound]
    have he := parentTable_eq_of_prefix state d sh f g k h
      ⟨s.val+1, hnext⟩ (hp.symm ▸ hs)
    simp only [childOracle, dif_pos hnext]
    rw [he]
  · have hlast : s.val+1=d := by omega
    have he := finalMessage_eq_of_prefix state d sh f g k h s hlast hs
    simp only [childOracle, dif_neg hnext]
    rw [he]

/-- The batch event cannot inspect later sumcheck messages, the child
commitment, or the query. -/
theorem batchError_congr {current : State K} (A B : Step current)
    (hw : A.weights = B.weights) : A.BatchError ↔ B.BatchError := by
  simp only [Step.BatchError, Step.merged, hw]

theorem batchError_congr_heq {a b : State K} (A : Step a) (B : Step b)
    (ha : a = b) (hw : HEq A.weights B.weights) :
    A.BatchError ↔ B.BatchError := by
  cases ha
  exact batchError_congr A B (eq_of_heq hw)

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

theorem stageStep_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh f g k)
    (s : Fin d) (hs : (stageRound d s 10).val < k.val)
    (current : State K)
    (hnum : current.num = claimCount state d sh s)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hk : current.O.code.k = sh.nodeK s.castSucc) :
    stageStep state d sh f s current hnum hN hk =
      stageStep state d sh g s current hnum hN hk := by
  have hb := weights_eq_of_prefix state d sh f g k h s (by
    change 11*s.val+1+10 < k.val at hs
    change 11*s.val+1+0 < k.val
    omega)
  have hr : ∀ j : Fin 4,
      roundMsg state d sh (f (.here PUnit.unit)) s j =
        roundMsg state d sh (g (.here PUnit.unit)) s j := by
    intro j
    apply roundMsg_eq_of_prefix state d sh f g k h s j
    change 11*s.val+1+(2*j.val+1) < k.val
    change 11*s.val+1+10 < k.val at hs
    omega
  have hp : ∀ j : Fin 4,
      point state d sh (f (.here PUnit.unit)) s j =
        point state d sh (g (.here PUnit.unit)) s j := by
    intro j
    apply point_eq_of_prefix state d sh f g k h s j
    change 11*s.val+1+(2*j.val+2) < k.val
    change 11*s.val+1+10 < k.val at hs
    omega
  have hc := childOracle_eq_of_prefix state d sh f g k h s (by
    change 11*s.val+1+9 < k.val
    change 11*s.val+1+10 < k.val at hs
    omega)
  have hq := queryVal_eq_of_prefix state d sh f g k h s (by
    change 11*s.val+11 < k.val at hs
    exact hs)
  apply step_ext_heq
  · simp only [stageStep, hb]
  · simpa only [stageStep] using funext hr
  · simpa only [stageStep] using funext hp
  · simpa only [stageStep] using hc
  · rfl
  · simp only [stageStep, hq]

/-- Before the query challenge, all fields of a stage step except its
query subset are fixed, including the complete child table. -/
theorem stageStep_query_update_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh f g k)
    (s : Fin d) (hs : (stageRound d s 9).val < k.val)
    (current : State K)
    (hnum : current.num = claimCount state d sh s)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hk : current.O.code.k = sh.nodeK s.castSucc)
    (Q : Finset (Fin current.O.n)) :
    {stageStep state d sh f s current hnum hN hk with queries := Q} =
      {stageStep state d sh g s current hnum hN hk with queries := Q} := by
  have hb := weights_eq_of_prefix state d sh f g k h s (by
    change 11*s.val+1+9 < k.val at hs
    change 11*s.val+1+0 < k.val
    omega)
  have hr : ∀ j : Fin 4,
      roundMsg state d sh (f (.here PUnit.unit)) s j =
        roundMsg state d sh (g (.here PUnit.unit)) s j := by
    intro j
    apply roundMsg_eq_of_prefix state d sh f g k h s j
    change 11*s.val+1+(2*j.val+1) < k.val
    change 11*s.val+1+9 < k.val at hs
    omega
  have hp : ∀ j : Fin 4,
      point state d sh (f (.here PUnit.unit)) s j =
        point state d sh (g (.here PUnit.unit)) s j := by
    intro j
    apply point_eq_of_prefix state d sh f g k h s j
    change 11*s.val+1+(2*j.val+2) < k.val
    change 11*s.val+1+9 < k.val at hs
    omega
  have hc := childOracle_eq_of_prefix state d sh f g k h s hs
  apply step_ext_heq
  · simp only [stageStep, hb]
  · simpa only [stageStep] using funext hr
  · simpa only [stageStep] using funext hp
  · simpa only [stageStep] using hc
  · rfl
  · rfl

/-- Transport the fixed-state stage equality across equal incoming states.
The public shape proof fields are proposition-valued and hence unique. -/
theorem stageStep_heq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh f g k)
    (s : Fin d) (hs : (stageRound d s 10).val < k.val)
    (a b : State K) (hab : a = b)
    (hna : a.num = claimCount state d sh s)
    (hNa : a.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hka : a.O.code.k = sh.nodeK s.castSucc)
    (hnb : b.num = claimCount state d sh s)
    (hNb : b.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hkb : b.O.code.k = sh.nodeK s.castSucc) :
    HEq (stageStep state d sh f s a hna hNa hka)
      (stageStep state d sh g s b hnb hNb hkb) := by
  cases hab
  exact heq_of_eq (stageStep_eq_of_prefix state d sh f g k h s hs a hna hNa hka)

theorem out_eq_of_step_heq {a b : State K} (hab : a = b)
    {A : Step a} {B : Step b} (h : HEq A B) : A.out = B.out := by
  cases hab
  have heq : A = B := eq_of_heq h
  cases heq
  rfl

theorem queryError_iff_of_step_heq {a b : State K} (hab : a = b)
    {A : Step a} {B : Step b} (h : HEq A B) :
    A.QueryError ↔ B.QueryError := by
  cases hab
  have heq : A = B := eq_of_heq h
  cases heq
  rfl

theorem stageStep_query_update_heq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh f g k)
    (s : Fin d) (hs : (stageRound d s 9).val < k.val)
    (a b : State K) (hab : a = b)
    (hna : a.num = claimCount state d sh s)
    (hNa : a.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hka : a.O.code.k = sh.nodeK s.castSucc)
    (hnb : b.num = claimCount state d sh s)
    (hNb : b.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hkb : b.O.code.k = sh.nodeK s.castSucc)
    (Q : Finset (Fin a.O.n)) :
    HEq ({stageStep state d sh f s a hna hNa hka with queries := Q} : Step a)
      ({stageStep state d sh g s b hnb hNb hkb with
        queries := hab ▸ Q} : Step b) := by
  cases hab
  exact heq_of_eq (stageStep_query_update_eq_of_prefix
    state d sh f g k h s hs a hna hNa hka Q)

end GordieHowe.Folding.SwitchFlatPrefix
