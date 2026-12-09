-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatHonest
public import GordieHowe.ProofSystem.Folding.SwitchFlatColumnRead

@[expose] public section

/-!
# Acceptance of the flat honest run

The authenticated column at every stage address is exactly the raw typed
column in the flat transcript.
-/

namespace GordieHowe.Folding.SwitchFlatHonestAcceptance

open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule
open GordieHowe.Folding.SwitchFlatHonest
open GordieHowe.Folding.SwitchFlatSemantics
open GordieHowe.Folding.SwitchFlatStageTransport
open GordieHowe.Folding.SwitchFlatBadEvents

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  (state : State K) (d : ℕ) (sh : ShapeChain K state.O.code.k d)

abbrev Full := SwitchFlatHonest.Full state d sh

def ReadsRaw (f : Full state d sh) : Prop :=
  ∀ (s : Fin d) (j : Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩)),
    SwitchFlatView.parentColumn state d sh f s j =
      SwitchFlatRead.parentColumns state d sh (f (.here PUnit.unit)) s j

theorem readsRaw (f : Full state d sh) : ReadsRaw state d sh f := by
  intro s j
  exact SwitchFlatColumnRead.parent state d sh f s j

theorem parentTable_raw (f : Full state d sh) (hread : ReadsRaw state d sh f)
    (s : Fin d) :
    SwitchFlatView.parentTable state d sh f s =
      (fun row j => (SwitchFlatRead.parentColumns state d sh
        (f (.here PUnit.unit)) s) j row) := by
  funext row j
  exact congrFun (hread s j) row

theorem childOracle_eq_encoded (M : SwitchLink.Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges)
    (s : Fin d) :
    childOracle state d sh (fun _ => (family state d sh M).transcript c) s =
      (shapeOracle state d sh s).encode
        (stageChildMessage state d sh
          (fun _ => (family state d sh M).transcript c) s) := by
  let f : Full state d sh := fun _ => (family state d sh M).transcript c
  have hread := readsRaw state d sh f
  have hr := parentTable_raw state d sh f hread
  by_cases hnext : s.val + 1 < d
  · unfold childOracle Oracle.encode shapeOracle
    simp only [dif_pos hnext]
    congr 1
    funext row j
    change SwitchFlatView.parentTable state d sh f ⟨s.val + 1, hnext⟩ row
      (Fin.cast (by
        change (sh.childShape s).n =
          sh.nodeN state.O.n ⟨s.val + 1, by omega⟩
        exact ShapeChain.childShape_n state.O.n sh s) j) = _
    rw [hr ⟨s.val + 1, hnext⟩]
    rw [SwitchFlatRead.parentColumns_next]
    change SwitchFlatRead.childColumns state d sh
      ((family state d sh M).transcript c) s hnext (Fin.cast _ j) row = _
    rw [family_childColumns state d sh M c s hnext]
    simp [stageChildColumns, Oracle.polys]
    rfl
  · unfold childOracle Oracle.encode shapeOracle
    simp only [dif_neg hnext]
    congr 1
    funext row j
    have hlast : s.val + 1 = d := by have := s.isLt; omega
    simp [family_finalMessage, Oracle.polys, hlast]

private theorem step_ext {a : State K} (A B : Step a)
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

theorem stepAt_eq_honestStep (M : SwitchLink.Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges)
    (s : Fin d) :
    let f : Full state d sh := fun _ => (family state d sh M).transcript c
    stepAt state d sh f s (claimsOf state d sh f s) =
      stageHonestStep state d sh f s := by
  intro f
  apply step_ext
  · rfl
  · funext j
    exact family_roundMsg_eq_coeffs state d sh M c s j
  · rfl
  · exact childOracle_eq_encoded state d sh M c s
  · rfl
  · rfl

private theorem base_transport {a b : State K} (h : a = b)
    {M : SwitchLink.Message K a.O.code.k 16}
    (hb : baseAccepts a M) :
    ∃ N : SwitchLink.Message K b.O.code.k 16, baseAccepts b N := by
  cases h
  exact ⟨M, hb⟩

private theorem step_base_transport {a : State K} {A B : Step a} (h : A = B)
    {M : SwitchLink.Message K B.out.O.code.k 16}
    (hb : baseAccepts B.out M) :
    ∃ N : SwitchLink.Message K A.out.O.code.k 16, baseAccepts A.out N := by
  cases h
  exact ⟨M, hb⟩

theorem stageBase_next (M : SwitchLink.Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges)
    (s : Fin d) (hnext : s.val + 1 < d)
    (hbase : let f : Full state d sh := fun _ => (family state d sh M).transcript c
      baseAccepts (stageState state d sh f s) (stageMessage state d sh f s)) :
    let f : Full state d sh := fun _ => (family state d sh M).transcript c
    baseAccepts (stageState state d sh f ⟨s.val + 1, hnext⟩)
      (stageMessage state d sh f ⟨s.val + 1, hnext⟩) := by
  intro f
  have hstep := stepAt_eq_honestStep state d sh M c s
  have hchild := stageHonestStep_complete state d sh f s hbase
  obtain ⟨C, hC⟩ := step_base_transport hstep hchild
  have hout : (stepAt state d sh f s (claimsOf state d sh f s)).out =
      stageState state d sh f ⟨s.val + 1, hnext⟩ := by
    rw [stepAt_out_eq_stateAt_next state d sh f s hnext
      (claimsOf state d sh f s)]
    simp only [stageState, claimsOf_next]
  obtain ⟨N, hN⟩ := base_transport hout hC
  have hdec := decodeMessage_of_baseAccepts _ N hN
  have hmsg : stageMessage state d sh f ⟨s.val + 1, hnext⟩ = N := by
    simp [stageMessage, hdec]
  rwa [hmsg]

theorem stageBase_first (M : SwitchLink.Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges) (hpos : 0 < d)
    (hclaims : ∀ j, (state.claim j).Holds M) :
    let f : Full state d sh := fun _ => (family state d sh M).transcript c
    baseAccepts (stageState state d sh f ⟨0, hpos⟩)
      (stageMessage state d sh f ⟨0, hpos⟩) := by
  intro f
  have hroot := family_root_baseAccepts state d sh M c hclaims
  have hstate : stageState state d sh f ⟨0, hpos⟩ =
      SwitchFlatCausal.rootState state d sh f := by
    simpa [stageState, claimsOf_zero] using
      stateAt_root state d sh f hpos
  obtain ⟨N, hN⟩ := base_transport hstate.symm hroot
  have hdec := decodeMessage_of_baseAccepts _ N hN
  have hmsg : stageMessage state d sh f ⟨0, hpos⟩ = N := by
    simp [stageMessage, hdec]
  rwa [hmsg]

theorem stageBase_all (M : SwitchLink.Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges) (hpos : 0 < d)
    (hclaims : ∀ j, (state.claim j).Holds M) :
    ∀ s : Fin d,
      let f : Full state d sh := fun _ => (family state d sh M).transcript c
      baseAccepts (stageState state d sh f s) (stageMessage state d sh f s) := by
  cases d with
  | zero => omega
  | succ n =>
    intro s
    induction s using Fin.induction with
    | zero => exact stageBase_first state (n+1) sh M c hpos hclaims
    | succ s ih =>
      let prior : Fin (n+1) := s.castSucc
      have hnext : prior.val + 1 < n+1 := by
        simpa [prior] using Nat.succ_lt_succ s.isLt
      have heq : s.succ = ⟨prior.val + 1, hnext⟩ := rfl
      rw [heq]
      exact stageBase_next state (n+1) sh M c prior hnext ih

theorem terminal_disclosure_eq (M : SwitchLink.Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges)
    (s : Fin d) (hlast : s.val + 1 = d) :
    let f : Full state d sh := fun _ => (family state d sh M).transcript c
    (fun q row => (SwitchFlatRead.finalMessage state d sh (f (.here PUnit.unit)) s hlast)
      (Fin.cast (ShapeChain.last_child_k sh s hlast) q) row) =
      stageChildMessage state d sh f s := by
  intro f
  rw [family_finalMessage state d sh M c s hlast]
  funext q row
  simp
  rfl

theorem stageHonestStep_decode (M : SwitchLink.Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges) (s : Fin d) :
    let f : Full state d sh := fun _ => (family state d sh M).transcript c
    ((stageHonestStep state d sh f s).child.decodeMessage.getD (fun _ _ => 0)) =
      stageChildMessage state d sh f s := by
  intro f
  change ((shapeOracle state d sh s).encode (stageChildMessage state d sh f s)).decodeMessage.getD
    (fun _ _ => 0) = _
  have hd := decodeMessage_encode (shapeOracle state d sh s)
    (show SwitchLink.Message K (shapeOracle state d sh s).code.k 16 from
      stageChildMessage state d sh f s)
  simp only [hd]
  rfl

private theorem step_base_decoded {a : State K} {A B : Step a}
    (h : A = B)
    (hb : baseAccepts B.out (B.child.decodeMessage.getD (fun _ _ => 0))) :
    baseAccepts A.out (A.child.decodeMessage.getD (fun _ _ => 0)) := by
  cases h
  exact hb

private theorem step_decode_congr {a : State K} {A B : Step a}
    (h : A = B) :
    HEq (A.child.decodeMessage.getD (fun _ _ => 0))
      (B.child.decodeMessage.getD (fun _ _ => 0)) := by
  cases h
  rfl

theorem terminal_step_base (M : SwitchLink.Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges)
    (s : Fin d) (hlast : s.val + 1 = d)
    (hbase : let f : Full state d sh := fun _ => (family state d sh M).transcript c
      baseAccepts (stageState state d sh f s) (stageMessage state d sh f s)) :
    let f : Full state d sh := fun _ => (family state d sh M).transcript c
    baseAccepts (stepAt state d sh f s (claimsOf state d sh f s)).out
      (fun q row => (SwitchFlatRead.finalMessage state d sh (f (.here PUnit.unit)) s hlast)
        (Fin.cast (ShapeChain.last_child_k sh s hlast) q) row) := by
  intro f
  have hchild := stageHonestStep_complete state d sh f s hbase
  have hdec : baseAccepts (stageHonestStep state d sh f s).out
      ((stageHonestStep state d sh f s).child.decodeMessage.getD (fun _ _ => 0)) := by
    rwa [stageHonestStep_decode state d sh M c s]
  have hstep := stepAt_eq_honestStep state d sh M c s
  have hA := step_base_decoded hstep hdec
  have hchildDecode :
      ((stepAt state d sh f s (claimsOf state d sh f s)).child.decodeMessage.getD
        (fun _ _ => 0)) = stageChildMessage state d sh f s := by
    exact eq_of_heq ((step_decode_congr hstep).trans
      (heq_of_eq (stageHonestStep_decode state d sh M c s)))
  change baseAccepts (stepAt state d sh f s (claimsOf state d sh f s)).out
    ((stepAt state d sh f s (claimsOf state d sh f s)).child.decodeMessage.getD
      (fun _ _ => 0)) at hA
  rw [hchildDecode] at hA
  have hM : (fun q row => (SwitchFlatRead.finalMessage state d sh
      (f (.here PUnit.unit)) s hlast)
      (Fin.cast (ShapeChain.last_child_k sh s hlast) q) row) =
      stageChildMessage state d sh f s :=
    terminal_disclosure_eq state d sh M c s hlast
  exact hM.symm ▸ hA

theorem terminal_tail_accepts (M : SwitchLink.Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges)
    (hpos : 0 < d) (hclaims : ∀ j, (state.claim j).Holds M)
    (s : Fin d) (hlast : s.val + 1 = d) :
    let f : Full state d sh := fun _ => (family state d sh M).transcript c
    (SwitchFlatRecursive.tailChain state d sh f s 1 hlast
      (stateAt state d sh f s (claimsOf state d sh f s))
      (stateAt_num state d sh f s (claimsOf state d sh f s))
      (stateAt_n state d sh f s (claimsOf state d sh f s))
      (stateAt_k state d sh f s (claimsOf state d sh f s))).accepts := by
  intro f
  rw [SwitchFlatRecursive.tailChain.eq_def]
  simp only [Chain.accepts]
  exact terminal_step_base state d sh M c s hlast
    (stageBase_all state d sh M c hpos hclaims s)

private theorem tail_accepts_congr_state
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
      a hnumA hNA hkA).accepts ↔
    (SwitchFlatRecursive.tailChain state d sh f s remaining hrem
      b hnumB hNB hkB).accepts := by
  cases heq
  rfl

theorem tail_accepts (M : SwitchLink.Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges)
    (hpos : 0 < d) (hclaims : ∀ j, (state.claim j).Holds M) :
    ∀ (s : Fin d) (remaining : ℕ) (hrem : s.val + remaining = d),
    let f : Full state d sh := fun _ => (family state d sh M).transcript c
    (SwitchFlatRecursive.tailChain state d sh f s remaining hrem
      (stateAt state d sh f s (claimsOf state d sh f s))
      (stateAt_num state d sh f s (claimsOf state d sh f s))
      (stateAt_n state d sh f s (claimsOf state d sh f s))
      (stateAt_k state d sh f s (claimsOf state d sh f s))).accepts := by
  intro s remaining
  induction remaining generalizing s with
  | zero => intro hrem; have := s.isLt; omega
  | succ r ih =>
    intro hrem f
    by_cases hlast : r = 0
    · subst r
      exact terminal_tail_accepts state d sh M c hpos hclaims s hrem
    · have hnext : s.val + 1 < d := by omega
      let next : Fin d := ⟨s.val + 1, hnext⟩
      have hrem' : next.val + r = d := by dsimp [next]; omega
      let A := stepAt state d sh f s (claimsOf state d sh f s)
      have hout : A.out = stateAt state d sh f next (claimsOf state d sh f next) := by
        change (stepAt state d sh f s (claimsOf state d sh f s)).out = _
        rw [stepAt_out_eq_stateAt_next state d sh f s hnext
          (claimsOf state d sh f s)]
        rw [claimsOf_next]
      have htail := (tail_accepts_congr_state state d sh f next r hrem' hout
        (SwitchFlatSemantics.stageStep_next_num state d sh f s hnext
          (stateAt state d sh f s (claimsOf state d sh f s))
          (stateAt_num state d sh f s (claimsOf state d sh f s))
          (stateAt_n state d sh f s (claimsOf state d sh f s))
          (stateAt_k state d sh f s (claimsOf state d sh f s)))
        (SwitchFlatSemantics.stageStep_next_n state d sh f s hnext
          (stateAt state d sh f s (claimsOf state d sh f s))
          (stateAt_num state d sh f s (claimsOf state d sh f s))
          (stateAt_n state d sh f s (claimsOf state d sh f s))
          (stateAt_k state d sh f s (claimsOf state d sh f s)))
        (SwitchFlatSemantics.stageStep_next_k state d sh f s hnext
          (stateAt state d sh f s (claimsOf state d sh f s))
          (stateAt_num state d sh f s (claimsOf state d sh f s))
          (stateAt_n state d sh f s (claimsOf state d sh f s))
          (stateAt_k state d sh f s (claimsOf state d sh f s)))
        (stateAt_num state d sh f next (claimsOf state d sh f next))
        (stateAt_n state d sh f next (claimsOf state d sh f next))
        (stateAt_k state d sh f next (claimsOf state d sh f next))).mpr
          (ih next hrem')
      rw [SwitchFlatRecursive.tailChain.eq_def]
      simp only [dif_neg hlast, Chain.accepts]
      exact htail

theorem chain_accepts (M : SwitchLink.Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges)
    (hpos : 0 < d) (hclaims : ∀ j, (state.claim j).Holds M) :
    (SwitchFlatRecursive.chain state d sh
      (fun _ => (family state d sh M).transcript c) hpos).accepts := by
  let first : Fin d := ⟨0, hpos⟩
  let f : Full state d sh := fun _ => (family state d sh M).transcript c
  let root := SwitchFlatCausal.rootState state d sh f
  have hstate : stateAt state d sh f first (claimsOf state d sh f first) = root := by
    simpa [first, root, claimsOf_zero] using stateAt_root state d sh f hpos
  have hnum : root.num = claimCount state d sh first := by
    simp [root, SwitchFlatCausal.rootState, first, claimCount]
  have hN : root.O.n = sh.nodeN state.O.n ⟨first.val, by omega⟩ := by
    simp [root, SwitchFlatCausal.rootState, SwitchFlatCausal.rootOracle,
      first, ShapeChain.nodeN_zero]
  have hk : root.O.code.k = sh.nodeK first.castSucc := by
    simp [root, SwitchFlatCausal.rootState, SwitchFlatCausal.rootOracle,
      first, ShapeChain.nodeK_zero]
  have ht := tail_accepts state d sh M c hpos hclaims first d (by simp [first])
  have hroot := (tail_accepts_congr_state state d sh f first d (by simp [first]) hstate
    (stateAt_num state d sh f first (claimsOf state d sh f first))
    (stateAt_n state d sh f first (claimsOf state d sh f first))
    (stateAt_k state d sh f first (claimsOf state d sh f first))
    hnum hN hk).mp ht
  simpa [SwitchFlatRecursive.chain, f, first, root] using hroot

theorem physical_accepts (M : SwitchLink.Message K state.O.code.k 16)
    (c : (spec state d sh).Challenges)
    (hpos : 0 < d) (hclaims : ∀ j, (state.claim j).Holds M) :
    (SwitchFlatRecursive.physicalModel state d sh hpos).V PUnit.unit
      (fun _ => (family state d sh M).transcript c) = true := by
  classical
  let f : Full state d sh := fun _ => (family state d sh M).transcript c
  change decide ((SwitchFlatRecursive.chain state d sh
    (SwitchFlatView.maskFull state d sh f) hpos).accepts) = true
  apply decide_eq_true
  exact (SwitchFlatStageTransport.chain_accepts_mask_iff state d sh f hpos).mpr
    (chain_accepts state d sh M c hpos hclaims)

end GordieHowe.Folding.SwitchFlatHonestAcceptance
