-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatStatePrefix
public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatLocalCounts

@[expose] public section

/-! # Prefix-local query count on the actual variable-q full-table event -/

namespace GordieHowe.Folding.SwitchVariableFlatQueryLocal

open GordieHowe.IOP
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain term)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchVariableFlatRead
open GordieHowe.Folding.SwitchVariableFlatSemantics
open GordieHowe.Folding.SwitchVariableFlatStageTransport
open GordieHowe.Folding.SwitchVariableFlatBadEvents
open GordieHowe.Folding.SwitchVariableFlatEventDecomp
open GordieHowe.Folding.SwitchVariableFlatEventAddress
open GordieHowe.Folding.SwitchVariableFlatPrefix
open GordieHowe.Folding.SwitchVariableFlatStatePrefix
open GordieHowe.Folding.SwitchVariableFlatLocalCounts
open Finset
open scoped NNReal Classical

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

abbrev Full := SwitchVariableFlatSemantics.Full state d sh q

private theorem queryError_of_step_heq {a b : State K} (hab : a = b)
    {A : Step a} {B : Step b} (h : HEq A B) :
    A.QueryError → B.QueryError := by
  cases hab
  have heq : A = B := eq_of_heq h
  cases heq
  exact id

/-- An adversarial prefix plus a fresh q-subset can witness a query bad
event only if a full continuation agreeing through that challenge does. -/
def queryEvent (s : Fin d)
    (tr : (spec state d sh q).Transcript
      (queryIndex state d sh q s).1.castSucc)
    (ch : (spec state d sh q).Challenge (queryIndex state d sh q s)) : Prop :=
  ∃ f : Full state d sh q,
    (f (.here PUnit.unit)).take (queryIndex state d sh q s).1.succ
      (Fin.le_last _) = (spec state d sh q).concat tr ch ∧
    eventAt state d sh q f (queryIndex state d sh q s)

/-- The same exact hypergeometric fraction counts the *actual* full-table
query event at every stage of the physical variable-q stream. -/
theorem query_local_count (s : Fin d)
    [Fintype ((spec state d sh q).Challenge
      ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩)]
    [Nonempty ((spec state d sh q).Challenge
      ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩)]
    (hq : q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (tr : (spec state d sh q).Transcript
      (⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩ :
        (spec state d sh q).ChallengeIdx).1.castSucc) :
    Pr[ch ← (spec state d sh q).Challenge
      ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩ :
      queryEvent state d sh q s tr ch] ≤
      ((sh.nodeN state.O.n ⟨s.val, by omega⟩ -
        (SwitchFlatSemantics.parentTemplate state d sh s).code.e - 1).choose
        (q s) : ℝ≥0) /
      (sh.nodeN state.O.n ⟨s.val, by omega⟩).choose (q s) := by
  classical
  let i := queryIndex state d sh q s
  let E : (spec state d sh q).Challenge i → Prop :=
    fun ch => queryEvent state d sh q s tr ch
  letI : DecidablePred E := Classical.decPred E
  by_cases hsome : ∃ ch, E ch
  · obtain ⟨ch₀, f₀, hf₀, _⟩ := hsome
    let b := stateAt state d sh q f₀ s (claimsOf state d sh q f₀ s)
    let A := stepAt state d sh q f₀ s (claimsOf state d sh q f₀ s)
    let e := queryEquiv state d sh q s b
      (stateAt_n state d sh q f₀ s _)
    have hqb : q s ≤ b.O.n := by
      rw [stateAt_n]
      exact hq
    haveI : Nonempty (SwitchQuerySampler.SubsetOf b.O.n (q s)) := by
      apply Fintype.card_pos_iff.mp
      rw [SwitchVariableQuery.query_card]
      exact Nat.choose_pos hqb
    have hbound := @query_probability_of_fixed_step K _ _ _ _ _ b A (q s) _
      e E (Classical.decPred E) (by
        intro ch hE
        obtain ⟨f, hf, he⟩ := hE
        let a := stateAt state d sh q f s (claimsOf state d sh q f s)
        let Sf := stepAt state d sh q f s (claimsOf state d sh q f s)
        have hb : Sf.QueryError :=
          (eventAt_query_iff state d sh q f s).mp he
        have hbefore₀ := witness_before state d sh q i tr ch₀ f₀ hf₀
        have hbefore := witness_before state d sh q i tr ch f hf
        have hpref : SamePrefix state d sh q f f₀ i.1.castSucc :=
          hbefore.trans hbefore₀.symm
        have hstate : a = b := by
          apply stateAt_eq_of_prefix state d sh q f f₀ i.1.castSucc hpref s
          change 11*s.val+1+0 ≤ 11*s.val+11
          omega
        have hch := witness_challenge state d sh q i tr ch f hf
        have hQ : Sf.queries = (queryEquiv state d sh q s a
            (stateAt_n state d sh q f s _) ch).val :=
          stageStep_queries_eq_of_challenge state d sh q f s a
            (stateAt_num state d sh q f s _)
            (stateAt_n state d sh q f s _)
            (stateAt_k state d sh q f s _) ch hch
        have hQb : hstate ▸ Sf.queries = (e ch).val := by
          rw [hQ]
          exact queryEquiv_val_transport state d sh q s a b hstate
            (stateAt_n state d sh q f s _)
            (stateAt_n state d sh q f₀ s _) ch
        have hstep : HEq ({Sf with queries := Sf.queries} : Step a)
            ({A with queries := hstate ▸ Sf.queries} : Step b) := by
          apply stageStep_query_update_heq_of_prefix state d sh q f f₀
            i.1.castSucc hpref s
          · change 11*s.val+1+9 < 11*s.val+11
            omega
          · exact stateAt_num state d sh q f s _
          · exact stateAt_n state d sh q f s _
          · exact stateAt_k state d sh q f s _
        have hqerr : ({A with queries := hstate ▸ Sf.queries} : Step b).QueryError := by
          exact queryError_of_step_heq hstate hstep (by simpa only [Sf] using hb)
        simpa only [hQb] using hqerr)
    simpa only [i, E, b, stateAt, SwitchVariableFlatSemantics.parentOracle,
      SwitchFlatSemantics.parentTemplate_n] using hbound
  · have hnone : ∀ ch, ¬ E ch := by
      intro ch hc
      exact hsome ⟨ch, hc⟩
    have hzero : ∀ ch : (spec state d sh q).Challenge
        ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩,
        ¬ queryEvent state d sh q s tr ch := by
      intro ch hc
      exact hsome ⟨ch, hc⟩
    exact (GordieHowe.QROM.probUniform_eq_zero hzero).le.trans bot_le

/-- A native integer rate certificate bounds the local physical query
event by the common 178-draw target at every adversarial prefix. -/
theorem certified_query_local_count (s : Fin d)
    [Fintype ((spec state d sh q).Challenge
      ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩)]
    [Nonempty ((spec state d sh q).Challenge
      ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩)]
    (hc : SwitchVariableQuery.RateCertificate
      (sh.nodeN state.O.n ⟨s.val, by omega⟩)
      (SwitchFlatSemantics.parentTemplate state d sh s).code.e (q s))
    (tr : (spec state d sh q).Transcript
      (⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩ :
        (spec state d sh q).ChallengeIdx).1.castSucc) :
    Pr[ch ← (spec state d sh q).Challenge
      ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩ :
      queryEvent state d sh q s tr ch] ≤ (3 / 5 : ℝ≥0) ^ 178 := by
  have h := query_local_count state d sh q s hc.1 tr
  have hr := SwitchVariableQuery.certificate_ratio hc
  have hd : ((sh.nodeN state.O.n ⟨s.val, by omega⟩).choose (q s) : ℝ≥0) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hc.1).ne'
  exact h.trans (by
    have he := ENNReal.coe_le_coe.mpr hr
    rwa [ENNReal.coe_div hd, ENNReal.coe_pow] at he)

end GordieHowe.Folding.SwitchVariableFlatQueryLocal
