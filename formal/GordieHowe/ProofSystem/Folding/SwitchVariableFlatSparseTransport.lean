-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatStageTransport
public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatColumnTransport

@[expose] public section

/-! # Sparse-to-full acceptance for the variable-query physical verifier -/

namespace GordieHowe.Folding.SwitchVariableFlatStageTransport

open GordieHowe.IOP
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain term)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchVariableFlatSemantics
open GordieHowe.Folding.SwitchFlatSemantics (parentTemplate parentTemplate_n)

variable {K : Type} [Field K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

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

theorem stepAt_queries_mask (f : Full state d sh q) (s : Fin d)
    (claims : ClaimsAt state d sh q s) :
    (stepAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims).queries =
      (stepAt state d sh q f s claims).queries := by
  simp [stepAt, stageStep, SwitchVariableFlatView.maskFull_challenges]
  congr 1

theorem stepAt_weights_mask (f : Full state d sh q) (s : Fin d)
    (claims : ClaimsAt state d sh q s) :
    (stepAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims).weights =
      (stepAt state d sh q f s claims).weights := by
  simp [stepAt, stageStep, SwitchVariableFlatRead.weights_mask]
  congr 1

theorem stepAt_roundMsg_mask (f : Full state d sh q) (s : Fin d)
    (claims : ClaimsAt state d sh q s) :
    (stepAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims).roundMsg =
      (stepAt state d sh q f s claims).roundMsg := by
  funext j
  simp [stepAt, stageStep, SwitchVariableFlatRead.roundMsg_mask]

theorem stepAt_point_mask (f : Full state d sh q) (s : Fin d)
    (claims : ClaimsAt state d sh q s) :
    (stepAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims).point =
      (stepAt state d sh q f s claims).point := by
  funext j
  simp [stepAt, stageStep, SwitchVariableFlatRead.point_mask]

theorem stepAt_parent_on_query (f : Full state d sh q) (s : Fin d)
    (claims : ClaimsAt state d sh q s)
    (j : Fin (parentTemplate state d sh s).n)
    (hj : j ∈ (stepAt state d sh q f s claims).queries)
    (row : Fin 16) :
    (stateAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims).O.table row j =
      (stateAt state d sh q f s claims).O.table row j := by
  classical
  change j ∈ (queryVal state d sh q f.challenges s).val.map
    (Fin.castOrderIso (parentTemplate_n state d sh s).symm).toEmbedding at hj
  obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
  have h := SwitchVariableFlatColumnTransport.parentOracle_mask_on_query
    state d sh q f s a ha row
  convert h using 1 <;> congr 1

theorem stepAt_merged_mask (f : Full state d sh q) (s : Fin d)
    (claims : ClaimsAt state d sh q s) :
    (stepAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims).merged =
      (stepAt state d sh q f s claims).merged := by
  unfold Step.merged
  rw [stepAt_weights_mask state d sh q f s claims]
  rfl

theorem stepAt_place_mask (f : Full state d sh q) (s : Fin d)
    (claims : ClaimsAt state d sh q s) :
    (stepAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims).place =
      (stepAt state d sh q f s claims).place := by
  simp [stepAt, stageStep]
  congr 1

def castQuery {n : ℕ} {Q R : Finset (Fin n)} (h : Q = R) :
    Option {j // j ∈ R} → Option {j // j ∈ Q} :=
  Option.map fun j => ⟨j.val, h.symm ▸ j.property⟩

private def carryArray {n : ℕ} {α : Type} (Q : Finset (Fin n))
    (carry : Option {j // j ∈ Q} → α) : Fin (Q.card + 1) → α :=
  Fin.cases (carry none) (fun j => carry (some (Q.orderIsoOfFin rfl j)))

private theorem carryArray_congr {n : ℕ} {α : Type} {Q R : Finset (Fin n)}
    (h : Q = R) (ca : Option {j // j ∈ Q} → α)
    (cb : Option {j // j ∈ R} → α)
    (hc : ∀ q, ca (castQuery h q) = cb q)
    (j : Fin (R.card + 1)) :
    carryArray Q ca (Fin.cast ((congrArg (fun qset => qset.card + 1) h).symm) j) =
      carryArray R cb j := by
  cases h
  cases j using Fin.cases with
  | zero => exact hc none
  | succ j => exact hc (some (Q.orderIsoOfFin rfl j))

theorem stepAt_carry_mask (f : Full state d sh q) (s : Fin d)
    (claims : ClaimsAt state d sh q s)
    (query : Option {j // j ∈ (stepAt state d sh q f s claims).queries}) :
    (stepAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims).carry
      (castQuery (stepAt_queries_mask state d sh q f s claims) query) =
    (stepAt state d sh q f s claims).carry query := by
  let A := stepAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims
  let B := stepAt state d sh q f s claims
  have hm : A.merged = B.merged := stepAt_merged_mask state d sh q f s claims
  have hr : A.roundMsg = B.roundMsg := stepAt_roundMsg_mask state d sh q f s claims
  have hp : A.point = B.point := stepAt_point_mask state d sh q f s claims
  have hi : A.place = B.place := stepAt_place_mask state d sh q f s claims
  cases query with
  | none =>
    change A.carry none = B.carry none
    unfold Step.carry
    rw [hm, hr, hp, hi]
    rfl
  | some query =>
    have hq : query.val ∈ B.queries := query.property
    have hcol : ∀ row,
        (stateAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims).O.table row query.val =
        (stateAt state d sh q f s claims).O.table row query.val := by
      intro row
      exact stepAt_parent_on_query state d sh q f s claims query.val hq row
    have hrecv : ConstrainedSwitch.received
        (stateAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims).O.table
        A.point query.val =
        ConstrainedSwitch.received (stateAt state d sh q f s claims).O.table
        B.point query.val := by
      rw [hp]
      exact congrArg (fun word => PolyTest.Fold.mle word B.point)
        (funext fun row => hcol row)
    have hrecv' : ConstrainedSwitch.received
        (stateAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims).O.table
        B.point query.val =
        ConstrainedSwitch.received (stateAt state d sh q f s claims).O.table
        B.point query.val := by
      simpa only [hp] using hrecv
    change A.carry (some ⟨query.val, by
      rw [stepAt_queries_mask state d sh q f s claims]; exact query.property⟩) =
      B.carry (some query)
    unfold Step.carry
    rw [hm, hr, hp, hi]
    simp [SwitchLink.childClaims, hrecv']
    rfl

theorem stepAt_out_claim_mask (f : Full state d sh q) (s : Fin d)
    (claims : ClaimsAt state d sh q s) :
    let A := stepAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims
    let B := stepAt state d sh q f s claims
    ∀ j : Fin B.out.num,
      A.out.claim (Fin.cast ((by
        change A.queries.card + 1 = B.queries.card + 1
        rw [stepAt_queries_mask state d sh q f s claims]
        rfl) : A.out.num = B.out.num).symm j) =
      B.out.claim j := by
  intro A B j
  convert carryArray_congr
    (stepAt_queries_mask state d sh q f s claims)
    A.carry B.carry (stepAt_carry_mask state d sh q f s claims) j using 1 <;> rfl

theorem stepAt_out_claim_heq (f : Full state d sh q) (s : Fin d)
    (claims : ClaimsAt state d sh q s) :
    HEq
      (stepAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims).out.claim
      (stepAt state d sh q f s claims).out.claim := by
  let A := stepAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims
  let B := stepAt state d sh q f s claims
  have hnum : A.out.num = B.out.num := by
    change A.queries.card + 1 = B.queries.card + 1
    rw [stepAt_queries_mask state d sh q f s claims]
    rfl
  have hRaw : HEq A.out.claim B.out.claim := by
    apply (Fin.heq_fun_iff hnum).2
    intro j
    have h := stepAt_out_claim_mask state d sh q f s claims
      (Fin.cast hnum j)
    change A.out.claim (Fin.cast hnum.symm (Fin.cast hnum j)) =
      B.out.claim (Fin.cast hnum j) at h
    have hja : Fin.cast hnum.symm (Fin.cast hnum j) = j := Fin.ext rfl
    have hjb : Fin.cast hnum j = ⟨j.val, hnum ▸ j.isLt⟩ := Fin.ext rfl
    rw [hja, hjb] at h
    exact h
  exact hRaw

theorem nextClaims_mask (f : Full state d sh q) (s : Fin d)
    (hnext : s.val + 1 < d) (claims : ClaimsAt state d sh q s) :
    nextClaims state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s hnext claims =
      nextClaims state d sh q f s hnext claims := by
  let A := stepAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims
  let B := stepAt state d sh q f s claims
  have hRaw := stepAt_out_claim_heq state d sh q f s claims
  have hA : HEq A.out.claim
      (nextClaims state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s hnext claims) :=
    (cast_heq _ _).symm
  have hB : HEq B.out.claim (nextClaims state d sh q f s hnext claims) :=
    (cast_heq _ _).symm
  exact eq_of_heq (hA.symm.trans (hRaw.trans hB))

theorem stepAt_out_mask_final (f : Full state d sh q) (s : Fin d)
    (hlast : s.val + 1 = d) (claims : ClaimsAt state d sh q s) :
    (stepAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims).out =
      (stepAt state d sh q f s claims).out := by
  let A := stepAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims
  let B := stepAt state d sh q f s claims
  have hO : A.out.O = B.out.O :=
    childOracle_mask_final state d sh q f s hlast
  have hn : A.out.num = B.out.num := by
    change A.queries.card + 1 = B.queries.card + 1
    rw [stepAt_queries_mask state d sh q f s claims]
    rfl
  exact state_ext_heq hO hn (stepAt_out_claim_heq state d sh q f s claims)

private theorem baseAccepts_congr {a b : State K} (hs : a = b)
    {M : SwitchLink.Message K a.O.code.k 16}
    {N : SwitchLink.Message K b.O.code.k 16}
    (hM : HEq M N) : baseAccepts a M ↔ baseAccepts b N := by
  cases hs
  rw [eq_of_heq hM]

private theorem tail_accepts_congr_state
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
      a hnumA hNA hkA).accepts ↔
    (SwitchVariableFlatRecursive.tailChain state d sh q f s remaining hrem
      b hnumB hNB hkB).accepts := by
  cases heq
  rfl

theorem terminal_tail_accepts_mask_iff (f : Full state d sh q) (s : Fin d)
    (hlast : s.val + 1 = d) (claims : ClaimsAt state d sh q s) :
    (SwitchVariableFlatRecursive.tailChain state d sh q
      (SwitchVariableFlatView.maskFull state d sh q f) s 1 hlast
      (stateAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims)
      (stateAt_num state d sh q _ s claims)
      (stateAt_n state d sh q _ s claims)
      (stateAt_k state d sh q _ s claims)).accepts ↔
    (SwitchVariableFlatRecursive.tailChain state d sh q f s 1 hlast
      (stateAt state d sh q f s claims)
      (stateAt_num state d sh q f s claims)
      (stateAt_n state d sh q f s claims)
      (stateAt_k state d sh q f s claims)).accepts := by
  simp [SwitchVariableFlatRecursive.tailChain, Chain.accepts,
    SwitchVariableFlatRead.finalMessage_mask state d sh q f s hlast]
  change baseAccepts
    (stepAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims).out _ ↔
    baseAccepts (stepAt state d sh q f s claims).out _
  apply baseAccepts_congr (stepAt_out_mask_final state d sh q f s hlast claims)
  rfl

private theorem tail_accepts_step_next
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
        (stateAt_k state d sh q f s claims))).accepts ↔
    (SwitchVariableFlatRecursive.tailChain state d sh q f ⟨s.val + 1, hnext⟩ r hrem
      (stateAt state d sh q f ⟨s.val + 1, hnext⟩
        (nextClaims state d sh q f s hnext claims))
      (stateAt_num state d sh q f ⟨s.val + 1, hnext⟩
        (nextClaims state d sh q f s hnext claims))
      (stateAt_n state d sh q f ⟨s.val + 1, hnext⟩
        (nextClaims state d sh q f s hnext claims))
      (stateAt_k state d sh q f ⟨s.val + 1, hnext⟩
        (nextClaims state d sh q f s hnext claims))).accepts :=
  tail_accepts_congr_state state d sh q f ⟨s.val + 1, hnext⟩ r hrem
    (stepAt_out_eq_stateAt_next state d sh q f s hnext claims) _ _ _ _ _ _

theorem tail_accepts_mask_iff (f : Full state d sh q)
    (s : Fin d) (remaining : ℕ) (hrem : s.val + remaining = d)
    (claims : ClaimsAt state d sh q s) :
    (SwitchVariableFlatRecursive.tailChain state d sh q
      (SwitchVariableFlatView.maskFull state d sh q f) s remaining hrem
      (stateAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s claims)
      (stateAt_num state d sh q _ s claims)
      (stateAt_n state d sh q _ s claims)
      (stateAt_k state d sh q _ s claims)).accepts ↔
    (SwitchVariableFlatRecursive.tailChain state d sh q f s remaining hrem
      (stateAt state d sh q f s claims)
      (stateAt_num state d sh q f s claims)
      (stateAt_n state d sh q f s claims)
      (stateAt_k state d sh q f s claims)).accepts := by
  induction remaining generalizing s claims with
  | zero =>
    have : False := by have hs := s.isLt; omega
    exact this.elim
  | succ r ih =>
    by_cases hlast : r = 0
    · subst r
      exact terminal_tail_accepts_mask_iff state d sh q f s (by omega) claims
    · have hnext : s.val + 1 < d := by omega
      let next : Fin d := ⟨s.val + 1, hnext⟩
      have hrem' : next.val + r = d := by dsimp [next]; omega
      simp [SwitchVariableFlatRecursive.tailChain, hlast, Chain.accepts]
      calc
        _ ↔ (SwitchVariableFlatRecursive.tailChain state d sh q
          (SwitchVariableFlatView.maskFull state d sh q f) next r hrem'
          (stateAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) next
            (nextClaims state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s hnext claims))
          (stateAt_num state d sh q _ next _)
          (stateAt_n state d sh q _ next _)
          (stateAt_k state d sh q _ next _)).accepts :=
            tail_accepts_step_next state d sh q
              (SwitchVariableFlatView.maskFull state d sh q f) s hnext r hrem' claims
        _ ↔ (SwitchVariableFlatRecursive.tailChain state d sh q f next r hrem'
          (stateAt state d sh q f next (nextClaims state d sh q f s hnext claims))
          (stateAt_num state d sh q f next _)
          (stateAt_n state d sh q f next _)
          (stateAt_k state d sh q f next _)).accepts := by
            rw [nextClaims_mask state d sh q f s hnext claims]
            exact ih next hrem' (nextClaims state d sh q f s hnext claims)
        _ ↔ _ :=
          (tail_accepts_step_next state d sh q f s hnext r hrem' claims).symm

/-- The physical verifier's sparse reconstruction accepts exactly when the
same recursive chain accepts on the complete previously committed tables.
Every stage is covered by the induction above; the final disclosure is
unchanged and each carried claim reads only authenticated parent columns. -/
theorem chain_accepts_mask_iff (f : Full state d sh q) (hpos : 0 < d) :
    (SwitchVariableFlatRecursive.chain state d sh q
      (SwitchVariableFlatView.maskFull state d sh q f) hpos).accepts ↔
    (SwitchVariableFlatRecursive.chain state d sh q f hpos).accepts := by
  let first : Fin d := ⟨0, hpos⟩
  change (SwitchVariableFlatRecursive.tailChain state d sh q
    (SwitchVariableFlatView.maskFull state d sh q f) first d (by simp [first])
    (stateAt state d sh q (SwitchVariableFlatView.maskFull state d sh q f) first
      (rootClaims state d sh q hpos))
    (stateAt_num state d sh q _ first _)
    (stateAt_n state d sh q _ first _)
    (stateAt_k state d sh q _ first _)).accepts ↔
    (SwitchVariableFlatRecursive.tailChain state d sh q f first d (by simp [first])
      (stateAt state d sh q f first (rootClaims state d sh q hpos))
      (stateAt_num state d sh q f first _)
      (stateAt_n state d sh q f first _)
      (stateAt_k state d sh q f first _)).accepts
  exact tail_accepts_mask_iff state d sh q f first d (by simp [first])
    (rootClaims state d sh q hpos)

/-- Acceptance of the actual arbitrary-depth SPIOP verifier transports to
the recursive ideal chain on complete committed tables. -/
theorem accepted_full_chain (f : Full state d sh q) (hpos : 0 < d)
    (hv : (SwitchVariableFlatRecursive.physicalModel state d sh q hpos).V PUnit.unit f = true) :
    (SwitchVariableFlatRecursive.chain state d sh q f hpos).accepts := by
  rw [SwitchVariableFlatRecursive.physicalModel_verifier] at hv
  exact (chain_accepts_mask_iff state d sh q f hpos).mp
    (SwitchVariableFlatRecursive.accepted_sparse state d sh q hpos f hv)

/-- The physical verifier's accepted transcript has either a valid
initial root witness for every public claim, or a `SwitchChain.Bad` event
on one of the complete fixed stage oracles. -/
theorem physical_accept_implies_valid_or_bad
    (f : Full state d sh q) (hpos : 0 < d)
    (hv : (SwitchVariableFlatRecursive.physicalModel state d sh q hpos).V PUnit.unit f = true) :
    (SwitchVariableFlatCausal.rootState state d sh q f).Valid ∨
      (SwitchVariableFlatRecursive.chain state d sh q f hpos).badEvent := by
  classical
  by_cases hb : (SwitchVariableFlatRecursive.chain state d sh q f hpos).badEvent
  · exact Or.inr hb
  · exact Or.inl ((SwitchVariableFlatRecursive.chain state d sh q f hpos).extract
      (accepted_full_chain state d sh q f hpos hv) hb)

/-- If the causal root decoder fails the public relation at even one
challenge, physical acceptance forces a full-table stage-local bad event.
This is the deterministic implication needed by a causal RBR state. -/
theorem physical_accept_extractor_failure_implies_bad
    [DecidableEq K] (f : Full state d sh q) (hpos : 0 < d)
    (hv : (SwitchVariableFlatRecursive.physicalModel state d sh q hpos).V PUnit.unit f = true)
    (c : ChIdx (fun _ : PUnit => spec state d sh q) term)
    (hfail : (PUnit.unit,
      SwitchVariableFlatCausal.extractor state d sh q c PUnit.unit (f.past c)) ∉
        SwitchVariableFlatCausal.publicRel state) :
    (SwitchVariableFlatRecursive.chain state d sh q f hpos).badEvent := by
  rcases physical_accept_implies_valid_or_bad state d sh q f hpos hv with hvalid | hbad
  · exact (hfail (SwitchVariableFlatCausal.extractor_rel_of_root_valid
      state d sh q f hvalid c)).elim
  · exact hbad

end GordieHowe.Folding.SwitchVariableFlatStageTransport
