-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatPrefix

@[expose] public section

/-!
# Prefix-local counts for committed flat switch stages

The initial batch is evaluated on the root table already present in the
typed prefix. The same construction will be propagated through the
query-dependent claim arrays at later stages.
-/

namespace GordieHowe.Folding.SwitchFlatLocalCounts

open GordieHowe.IOP
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule
open GordieHowe.Folding.SwitchFlatRead
open GordieHowe.Folding.SwitchFlatStageTransport
open GordieHowe.Folding.SwitchFlatBadEvents
open GordieHowe.Folding.SwitchFlatPrefix
open GordieHowe.Folding.SwitchFlatSemantics
open GordieHowe.Folding.SwitchFlatEventDecomp
open GordieHowe.Folding.SwitchFlatEventAddress
open GordieHowe.Folding.SwitchFlatCausalEvents
open GordieHowe.Folding.SwitchTerminalRBR
open Finset
open scoped NNReal

variable {K : Type} [Field K] [Fintype K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (hpos : 0 < d)

abbrev Full := FullTr (fun _ : PUnit => spec state d sh) term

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

theorem root_state_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh f g k)
    (hk : 0 < k.val) :
    stateAt state d sh f ⟨0, hpos⟩
      (claimsOf state d sh f ⟨0, hpos⟩) =
    stateAt state d sh g ⟨0, hpos⟩
      (claimsOf state d sh g ⟨0, hpos⟩) := by
  rw [claimsOf_zero, claimsOf_zero]
  have hp : (parentRound d ⟨0,hpos⟩).val < k.val := by
    simpa [parentRound_zero] using hk
  have he := parentOracle_eq_of_prefix state d sh f g k h ⟨0,hpos⟩ hp
  apply state_ext_heq
    (a := stateAt state d sh f ⟨0,hpos⟩ (rootClaims state d sh hpos))
    (b := stateAt state d sh g ⟨0,hpos⟩ (rootClaims state d sh hpos)) he rfl
  change HEq (rootClaims state d sh hpos) (rootClaims state d sh hpos)
  rfl

/-- Uniform batch counting for any typed challenge isomorphic to the
coefficient vector, once its event is pinned to one fixed parent state.
The count is the actual `Step.batch_error_count` finite theorem. -/
theorem batch_probability_of_fixed_step {C : Type} [Fintype C] [Nonempty C]
    {current : State K} (S : Step current)
    (e : C ≃ (Fin current.num → K))
    (E : C → Prop) [DecidablePred E]
    (hfreeze : ∀ ch, E ch → ({S with weights := e ch} : Step current).BatchError) :
    Pr[ch ← C : E ch] ≤ (1 / Fintype.card K : ℝ≥0) := by
  classical
  calc
    Pr[ch ← C : E ch] =
        Pr[w ← (Fin current.num → K) : E (e.symm w)] := by
          simpa only [Equiv.symm_apply_apply] using
            (GordieHowe.QROM.probUniform_equiv e (fun w => E (e.symm w)))
    _ ≤ Pr[w ← (Fin current.num → K) :
          ({S with weights := w} : Step current).BatchError] := by
          apply GordieHowe.QROM.probUniform_mono
          intro w hw
          simpa only [Equiv.apply_symm_apply] using hfreeze (e.symm w) hw
    _ ≤ (1 / Fintype.card K : ℝ≥0) := by
          apply (card_le_iff_probUniform_le _ _ _).mp
          rw [div_mul_eq_mul_div,
            le_div_iff₀ (by exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K))]
          have hc := S.batch_error_count
          rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
          simpa only [one_mul] using (show
            ((univ.filter fun u : Fin current.num → K =>
              ({S with weights := u} : Step current).BatchError).card : ℝ≥0) *
              Fintype.card K ≤ Fintype.card K ^ current.num from by
                exact_mod_cast hc)

/-- The first batch challenge is counted on the full root table fixed in
round zero, for every adversarial typed prefix. -/
theorem root_batch_local_count
    (tr : (spec state d sh).Transcript
      (batchIndex state d sh ⟨0,hpos⟩).1.castSucc) :
    Pr[ch ← (spec state d sh).Challenge (batchIndex state d sh ⟨0,hpos⟩) :
      localEvent state d sh (batchIndex state d sh ⟨0,hpos⟩)
        PUnit.unit tr ch] ≤ (1 / Fintype.card K : ℝ≥0) := by
  classical
  let s : Fin d := ⟨0,hpos⟩
  let i := batchIndex state d sh s
  let E : (spec state d sh).Challenge i → Prop :=
    fun ch => localEvent state d sh i PUnit.unit tr ch
  by_cases hsome : ∃ ch, E ch
  · obtain ⟨ch₀, f₀, hf₀, _⟩ := hsome
    let A := stepAt state d sh f₀ s (claimsOf state d sh f₀ s)
    let e : (spec state d sh).Challenge i ≃
        (Fin (stateAt state d sh f₀ s (claimsOf state d sh f₀ s)).num → K) :=
      Equiv.cast (batch_type state d sh s)
    apply batch_probability_of_fixed_step A e E
    intro ch hE
    obtain ⟨f, hf, he⟩ := hE
    have hb : (stepAt state d sh f s (claimsOf state d sh f s)).BatchError :=
      (eventAt_batch_iff state d sh f s).mp he
    have hbefore₀ := witness_before state d sh i tr ch₀ f₀ hf₀
    have hbefore := witness_before state d sh i tr ch f hf
    have hpref : SamePrefix state d sh f f₀ i.1.castSucc :=
      hbefore.trans hbefore₀.symm
    have hs : stateAt state d sh f s (claimsOf state d sh f s) =
      stateAt state d sh f₀ s (claimsOf state d sh f₀ s) := by
      apply root_state_eq_of_prefix state d sh hpos f f₀ i.1.castSucc hpref
      simp [i, s, batchIndex, stageRound]
    have hw : HEq (stepAt state d sh f s (claimsOf state d sh f s)).weights
        ({A with weights := e ch} : Step _).weights := by
      have hch := witness_challenge state d sh i tr ch f hf
      apply heq_of_eq
      change weights state d sh (f (.here PUnit.unit)) s = e ch
      unfold weights e
      change f (.here PUnit.unit) (stageRound d s 0) = ch at hch
      rw [hch]
      rfl
    exact (batchError_congr_heq _ _ hs hw).mp hb
  · have hnone : ∀ ch, ¬ E ch := by
      intro ch hc
      exact hsome ⟨ch,hc⟩
    have hempty : (univ.filter E) = ∅ := by
      ext ch
      simp [hnone ch]
    simp only [probUniform_eq_card_div]
    rw [hempty]
    simp

/-- At any stage, a prefix-local incoming state suffices for the same
unconditional finite batch count. The `hstate` obligation is solely the
recursive transport of earlier query-derived claims. -/
theorem stage_batch_local_count (s : Fin d)
    (hstate : ∀ f g : Full state d sh,
      SamePrefix state d sh f g (batchIndex state d sh s).1.castSucc →
      stateAt state d sh f s (claimsOf state d sh f s) =
        stateAt state d sh g s (claimsOf state d sh g s))
    (tr : (spec state d sh).Transcript
      (batchIndex state d sh s).1.castSucc) :
    Pr[ch ← (spec state d sh).Challenge (batchIndex state d sh s) :
      localEvent state d sh (batchIndex state d sh s)
        PUnit.unit tr ch] ≤ (1 / Fintype.card K : ℝ≥0) := by
  classical
  let i := batchIndex state d sh s
  let E : (spec state d sh).Challenge i → Prop :=
    fun ch => localEvent state d sh i PUnit.unit tr ch
  by_cases hsome : ∃ ch, E ch
  · obtain ⟨ch₀, f₀, hf₀, _⟩ := hsome
    let A := stepAt state d sh f₀ s (claimsOf state d sh f₀ s)
    let e : (spec state d sh).Challenge i ≃
        (Fin (stateAt state d sh f₀ s (claimsOf state d sh f₀ s)).num → K) :=
      Equiv.cast (batch_type state d sh s)
    apply batch_probability_of_fixed_step A e E
    intro ch hE
    obtain ⟨f, hf, he⟩ := hE
    have hb : (stepAt state d sh f s (claimsOf state d sh f s)).BatchError :=
      (eventAt_batch_iff state d sh f s).mp he
    have hbefore₀ := witness_before state d sh i tr ch₀ f₀ hf₀
    have hbefore := witness_before state d sh i tr ch f hf
    have hpref : SamePrefix state d sh f f₀ i.1.castSucc :=
      hbefore.trans hbefore₀.symm
    have hs := hstate f f₀ hpref
    have hw : HEq (stepAt state d sh f s (claimsOf state d sh f s)).weights
        ({A with weights := e ch} : Step _).weights := by
      have hch := witness_challenge state d sh i tr ch f hf
      apply heq_of_eq
      change weights state d sh (f (.here PUnit.unit)) s = e ch
      unfold weights e
      change f (.here PUnit.unit) (stageRound d s 0) = ch at hch
      rw [hch]
      rfl
    exact (batchError_congr_heq _ _ hs hw).mp hb
  · have hnone : ∀ ch, ¬ E ch := by
      intro ch hc
      exact hsome ⟨ch,hc⟩
    have hempty : (univ.filter E) = ∅ := by
      ext ch
      simp [hnone ch]
    simp only [probUniform_eq_card_div]
    rw [hempty]
    simp

/-- Exact hypergeometric bound on a fixed full child table, for any
typed query challenge isomorphic to the protocol's exact-size subset.
The child table must be pinned before invoking this theorem. -/
theorem query_probability_of_fixed_step {C : Type} [Fintype C] [Nonempty C]
    {current : State K} (S : Step current)
    (e : C ≃ AdaptiveSwitchProtocol.Query current.O.n)
    (E : C → Prop) [DecidablePred E]
    (hfreeze : ∀ ch, E ch →
      ({S with queries := (e ch).val} : Step current).QueryError) :
    Pr[ch ← C : E ch] ≤
      ((current.O.n - current.O.code.e - 1).choose
        (min 178 current.O.n) : ℝ≥0) /
        current.O.n.choose (min 178 current.O.n) := by
  classical
  calc
    Pr[ch ← C : E ch] =
        Pr[Q ← AdaptiveSwitchProtocol.Query current.O.n : E (e.symm Q)] := by
          simpa only [Equiv.symm_apply_apply] using
            (GordieHowe.QROM.probUniform_equiv e (fun Q => E (e.symm Q)))
    _ ≤ Pr[Q ← AdaptiveSwitchProtocol.Query current.O.n :
          ({S with queries := Q.val} : Step current).QueryError] := by
          apply GordieHowe.QROM.probUniform_mono
          intro Q hQ
          simpa only [Equiv.apply_symm_apply] using hfreeze (e.symm Q) hQ
    _ ≤ _ := typed_query_error_probability S

private theorem castQuery_val {a b : ℕ} (h : a = b)
    (Q : AdaptiveSwitchProtocol.Query a) :
    ((Equiv.cast (congrArg AdaptiveSwitchProtocol.Query h)) Q).val =
      Q.val.map (Fin.castOrderIso h).toEmbedding := by
  cases h
  simp

/-- The typed verifier query, transported to the exact parent width, is
the subset used by `stageStep` with the same order-preserving address cast. -/
def queryEquiv (s : Fin d) (current : State K)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩) :
    (spec state d sh).Challenge (queryIndex state d sh s) ≃
      AdaptiveSwitchProtocol.Query current.O.n :=
  (Equiv.cast (query_type state d sh s)).trans
    (Equiv.cast (congrArg AdaptiveSwitchProtocol.Query hN.symm))

theorem queryEquiv_val (s : Fin d) (current : State K)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (ch : (spec state d sh).Challenge (queryIndex state d sh s)) :
    ((queryEquiv state d sh s current hN) ch).val =
      ((Equiv.cast (query_type state d sh s) ch) :
        AdaptiveSwitchProtocol.Query (sh.nodeN state.O.n ⟨s.val, by omega⟩)).val.map
          (Fin.castOrderIso hN.symm).toEmbedding := by
  exact castQuery_val hN.symm _

theorem stageStep_queries_eq_of_challenge
    (f : Full state d sh) (s : Fin d) (current : State K)
    (hnum : current.num = claimCount state d sh s)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hk : current.O.code.k = sh.nodeK s.castSucc)
    (ch : (spec state d sh).Challenge (queryIndex state d sh s))
    (hch : f (.here PUnit.unit) (queryIndex state d sh s).1 = ch) :
    (stageStep state d sh f s current hnum hN hk).queries =
      ((queryEquiv state d sh s current hN) ch).val := by
  rw [queryEquiv_val]
  simp only [stageStep, queryVal, FullTr.challenges, Chs.at]
  have hidx : 11*s.val+11 < 11*d+1 := by
    have := s.isLt
    omega
  change f (.here PUnit.unit) ⟨11*s.val+11, hidx⟩ = ch at hch
  rw [hch]
  rfl

theorem queryEquiv_val_transport (s : Fin d) (a b : State K)
    (hab : a = b)
    (hNa : a.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hNb : b.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (ch : (spec state d sh).Challenge (queryIndex state d sh s)) :
    hab ▸ ((queryEquiv state d sh s a hNa) ch).val =
      ((queryEquiv state d sh s b hNb) ch).val := by
  cases hab
  rfl

/-- Equality of incoming states propagates through a completed stage,
including the ordered array of query-derived child claims. -/
theorem stepAt_out_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh f g k)
    (s : Fin d) (hs : (stageRound d s 10).val < k.val)
    (cf cg : ClaimsAt state d sh s)
    (hstate : stateAt state d sh f s cf = stateAt state d sh g s cg) :
    (stepAt state d sh f s cf).out =
      (stepAt state d sh g s cg).out := by
  apply out_eq_of_step_heq hstate
  exact stageStep_heq_of_prefix state d sh f g k h s hs
    (stateAt state d sh f s cf) (stateAt state d sh g s cg) hstate
    (stateAt_num state d sh f s cf)
    (stateAt_n state d sh f s cf)
    (stateAt_k state d sh f s cf)
    (stateAt_num state d sh g s cg)
    (stateAt_n state d sh g s cg)
    (stateAt_k state d sh g s cg)

/-- Prefix locality of an incoming state advances to the next stage after
the previous query has been sampled. The intermediate child is the same
shared commitment used as that next parent. -/
theorem next_state_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh f g k)
    (s : Fin d) (hnext : s.val + 1 < d)
    (hs : (stageRound d s 10).val < k.val)
    (hstate : stateAt state d sh f s (claimsOf state d sh f s) =
      stateAt state d sh g s (claimsOf state d sh g s)) :
    stateAt state d sh f ⟨s.val+1,hnext⟩
      (claimsOf state d sh f ⟨s.val+1,hnext⟩) =
    stateAt state d sh g ⟨s.val+1,hnext⟩
      (claimsOf state d sh g ⟨s.val+1,hnext⟩) := by
  rw [claimsOf_next, claimsOf_next]
  exact (stepAt_out_eq_stateAt_next state d sh f s hnext
      (claimsOf state d sh f s)).symm.trans
    ((stepAt_out_eq_of_prefix state d sh f g k h s hs
      (claimsOf state d sh f s) (claimsOf state d sh g s) hstate).trans
      (stepAt_out_eq_stateAt_next state d sh g s hnext
        (claimsOf state d sh g s)))

/-- The entering state at every stage depends only on the previously
received flat prefix. In particular all earlier exact-size query subsets
and their ordered child claims are fixed before this stage's batch draw. -/
theorem stateAt_eq_of_prefix (f g : Full state d sh)
    (k : Fin (11*d+2)) (h : SamePrefix state d sh f g k)
    (s : Fin d) (hs : (stageRound d s 0).val ≤ k.val) :
    stateAt state d sh f s (claimsOf state d sh f s) =
      stateAt state d sh g s (claimsOf state d sh g s) := by
  cases d with
  | zero => exact s.elim0
  | succ n =>
    induction s using Fin.induction with
    | zero =>
      apply root_state_eq_of_prefix state (n+1) sh (Nat.zero_lt_succ n) f g k h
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
      have hr := next_state_eq_of_prefix state (n+1) sh f g k h
        prev hnext hq (ih hp)
      rw [heq] at hr
      exact hr

/-- Every batch-vector challenge in the arbitrary-depth flat protocol has
the one-equation error bound against its full previously committed tree. -/
theorem all_batch_local_count (s : Fin d)
    (tr : (spec state d sh).Transcript
      (batchIndex state d sh s).1.castSucc) :
    Pr[ch ← (spec state d sh).Challenge (batchIndex state d sh s) :
      localEvent state d sh (batchIndex state d sh s)
        PUnit.unit tr ch] ≤ (1 / Fintype.card K : ℝ≥0) := by
  apply stage_batch_local_count state d sh s
  · intro f g h
    apply stateAt_eq_of_prefix state d sh f g
      (batchIndex state d sh s).1.castSucc h s
    change (stageRound d s 0).val ≤ (stageRound d s 0).val
    exact le_rfl

/-- Every exact-size query challenge is counted against the full child
table fixed by the physical transcript before that query. -/
theorem all_query_local_count (s : Fin d)
    (tr : (spec state d sh).Transcript
      (queryIndex state d sh s).1.castSucc) :
    Pr[ch ← (spec state d sh).Challenge (queryIndex state d sh s) :
      localEvent state d sh (queryIndex state d sh s)
        PUnit.unit tr ch] ≤
      ((sh.nodeN state.O.n ⟨s.val, by omega⟩ -
        (SwitchFlatSemantics.parentTemplate state d sh s).code.e - 1).choose
          (min 178 (sh.nodeN state.O.n ⟨s.val, by omega⟩)) : ℝ≥0) /
        (sh.nodeN state.O.n ⟨s.val, by omega⟩).choose
          (min 178 (sh.nodeN state.O.n ⟨s.val, by omega⟩)) := by
  classical
  let i := queryIndex state d sh s
  let E : (spec state d sh).Challenge i → Prop :=
    fun ch => localEvent state d sh i PUnit.unit tr ch
  by_cases hsome : ∃ ch, E ch
  · obtain ⟨ch₀, f₀, hf₀, _⟩ := hsome
    let b := stateAt state d sh f₀ s (claimsOf state d sh f₀ s)
    let A := stepAt state d sh f₀ s (claimsOf state d sh f₀ s)
    let e := queryEquiv state d sh s b (stateAt_n state d sh f₀ s _)
    have hbound := query_probability_of_fixed_step A e E (by
      intro ch hE
      obtain ⟨f, hf, he⟩ := hE
      let a := stateAt state d sh f s (claimsOf state d sh f s)
      let Sf := stepAt state d sh f s (claimsOf state d sh f s)
      have hb : Sf.QueryError :=
        (eventAt_query_iff state d sh f s).mp he
      have hbefore₀ := witness_before state d sh i tr ch₀ f₀ hf₀
      have hbefore := witness_before state d sh i tr ch f hf
      have hpref : SamePrefix state d sh f f₀ i.1.castSucc :=
        hbefore.trans hbefore₀.symm
      have hstate : a = b := by
        apply stateAt_eq_of_prefix state d sh f f₀ i.1.castSucc hpref s
        change 11*s.val+1+0 ≤ 11*s.val+11
        omega
      have hch := witness_challenge state d sh i tr ch f hf
      have hQ : Sf.queries = ((queryEquiv state d sh s a
          (stateAt_n state d sh f s _)) ch).val :=
        stageStep_queries_eq_of_challenge state d sh f s a
          (stateAt_num state d sh f s _)
          (stateAt_n state d sh f s _)
          (stateAt_k state d sh f s _) ch hch
      have hQb : hstate ▸ Sf.queries = (e ch).val := by
        rw [hQ]
        exact queryEquiv_val_transport state d sh s a b hstate
          (stateAt_n state d sh f s _)
          (stateAt_n state d sh f₀ s _) ch
      have hstep : HEq ({Sf with queries := Sf.queries} : Step a)
          ({A with queries := hstate ▸ Sf.queries} : Step b) := by
        apply stageStep_query_update_heq_of_prefix state d sh f f₀
          i.1.castSucc hpref s
        · change 11*s.val+1+9 < 11*s.val+11
          omega
        · exact stateAt_num state d sh f s _
        · exact stateAt_n state d sh f s _
        · exact stateAt_k state d sh f s _
      have hqerr := (queryError_iff_of_step_heq hstate hstep).mp (by
        simpa only [Sf] using hb)
      simpa only [hQb] using hqerr)
    simpa only [b, stateAt, parentOracle, parentTemplate_n] using hbound
  · have hnone : ∀ ch, ¬ E ch := by
      intro ch hc
      exact hsome ⟨ch,hc⟩
    have hempty : (univ.filter E) = ∅ := by
      ext ch
      simp [hnone ch]
    simp only [probUniform_eq_card_div]
    rw [hempty]
    simp

end GordieHowe.Folding.SwitchFlatLocalCounts
