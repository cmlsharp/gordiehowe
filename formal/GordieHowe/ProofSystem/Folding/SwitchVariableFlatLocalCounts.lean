-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatReaders
public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatSemantics
public import GordieHowe.ProofSystem.Folding.SwitchFlatLocalCounts

@[expose] public section

/-!
# Exact variable-size query count for a committed switch stage

This is the finite counting component of the physical causal query proof.
The event must be frozen on the complete child table before the verifier
draws its exact-size subset. The typed flat challenge is isomorphic to that
subset, even when the public size differs at every stage.
-/

namespace GordieHowe.Folding.SwitchVariableFlatLocalCounts

open GordieHowe.IOP GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchVariableFlatReaders
open GordieHowe.Folding.SwitchVariableFlatSemantics
open GordieHowe.Folding.SwitchFlatSchedule
open GordieHowe.Folding.SwitchVariableQuery
open scoped NNReal Classical

variable {K : Type} [Field K] [Fintype K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

/-- Transport a physical query challenge to the exact parent width. -/
def queryEquiv (s : Fin d) (current : State K)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩) :
    (spec state d sh q).Challenge
      ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩ ≃
      SwitchQuerySampler.SubsetOf current.O.n (q s) :=
  (Equiv.cast (query_type state d sh q s)).trans
    (Equiv.cast (congrArg (fun n => SwitchQuerySampler.SubsetOf n (q s)) hN.symm))

private theorem castSubset_val {a b size : ℕ} (h : a = b)
    (Q : SwitchQuerySampler.SubsetOf a size) :
    ((Equiv.cast (congrArg (fun n => SwitchQuerySampler.SubsetOf n size) h)) Q).val =
      Q.val.map (Fin.castOrderIso h).toEmbedding := by
  cases h
  simp

/-- The equivalence changes only the parent-width index type; the chosen
physical addresses remain the same after the order-preserving cast. -/
theorem queryEquiv_val (s : Fin d) (current : State K)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (ch : (spec state d sh q).Challenge
      ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩) :
    (queryEquiv state d sh q s current hN ch).val =
      ((Equiv.cast (query_type state d sh q s) ch) :
        SwitchQuerySampler.SubsetOf
          (sh.nodeN state.O.n ⟨s.val, by omega⟩) (q s)).val.map
            (Fin.castOrderIso hN.symm).toEmbedding := by
  exact castSubset_val hN.symm _

/-- The query stored by the real flat transcript is the very subset
sampled at its verifier round, with the only conversion being the public
parent-width cast. -/
theorem stageStep_queries_eq_of_challenge
    (f : SwitchVariableFlatSemantics.Full state d sh q)
    (s : Fin d) (current : State K)
    (hnum : current.num = claimCount state d q s)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hk : current.O.code.k = sh.nodeK s.castSucc)
    (ch : (spec state d sh q).Challenge
      ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩)
    (hch : f (.here PUnit.unit)
      (SwitchFlatRead.stageRound d s 10) = ch) :
    (stageStep state d sh q f s current hnum hN hk).queries =
      (queryEquiv state d sh q s current hN ch).val := by
  rw [queryEquiv_val]
  simp only [stageStep, SwitchVariableFlatSchedule.queryVal,
    FullTr.challenges, Chs.at]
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
    (ch : (spec state d sh q).Challenge
      ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩) :
    hab ▸ (queryEquiv state d sh q s a hNa ch).val =
      (queryEquiv state d sh q s b hNb ch).val := by
  cases hab
  rfl

/-- A count of all possible bad exact-size subsets of a fixed full table.
The error event may have further conditions, but must imply the actual
`Step.QueryError` for the table fixed before this challenge. -/
theorem query_probability_of_fixed_step {C : Type} [Fintype C] [Nonempty C]
    {current : State K} (S : Step current) (size : ℕ)
    [Nonempty (SwitchQuerySampler.SubsetOf current.O.n size)]
    (e : C ≃ SwitchQuerySampler.SubsetOf current.O.n size)
    (E : C → Prop) [DecidablePred E]
    (hfreeze : ∀ ch, E ch →
      ({S with queries := (e ch).val} : Step current).QueryError) :
    Pr[ch ← C : E ch] ≤
      ((current.O.n - current.O.code.e - 1).choose size : ℝ≥0) /
        current.O.n.choose size := by
  classical
  calc
    Pr[ch ← C : E ch] =
        Pr[Q ← SwitchQuerySampler.SubsetOf current.O.n size :
          E (e.symm Q)] := by
            simpa only [Equiv.symm_apply_apply] using
              (GordieHowe.QROM.probUniform_equiv e (fun Q => E (e.symm Q)))
    _ ≤ Pr[Q ← SwitchQuerySampler.SubsetOf current.O.n size :
          ({S with queries := Q.val} : Step current).QueryError] := by
            apply GordieHowe.QROM.probUniform_mono
            intro Q hQ
            simpa only [Equiv.apply_symm_apply] using hfreeze (e.symm Q) hQ
    _ ≤ _ := SwitchVariableQuery.query_error_probability S size

/-- The concrete query round has the same finite bound. The caller's
`hfreeze` is the physical prefix-locality obligation: it identifies one
full committed child table for every possible verifier query. -/
theorem query_round_local_count [DecidableEq K]
    (s : Fin d) (current : State K)
    [Fintype ((spec state d sh q).Challenge
      ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩)]
    [Nonempty ((spec state d sh q).Challenge
      ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩)]
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hq : q s ≤ current.O.n)
    (S : Step current)
    (E : (spec state d sh q).Challenge
      ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩ → Prop)
    [DecidablePred E]
    (hfreeze : ∀ ch, E ch →
      ({S with queries := (queryEquiv state d sh q s current hN ch).val} :
        Step current).QueryError) :
    Pr[ch ← (spec state d sh q).Challenge
      ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩ : E ch] ≤
      ((current.O.n - current.O.code.e - 1).choose (q s) : ℝ≥0) /
        current.O.n.choose (q s) := by
  classical
  haveI : Nonempty (SwitchQuerySampler.SubsetOf current.O.n (q s)) := by
    apply Fintype.card_pos_iff.mp
    rw [SwitchVariableQuery.query_card]
    exact Nat.choose_pos hq
  haveI : Nonempty ((spec state d sh q).Challenge
      ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩) :=
    ⟨(queryEquiv state d sh q s current hN).symm
      (Classical.choice (inferInstance : Nonempty (SwitchQuerySampler.SubsetOf current.O.n (q s))))⟩
  exact query_probability_of_fixed_step (K := K) S (q s)
    (queryEquiv state d sh q s current hN) E hfreeze

/-- A public native rate certificate turns the same actual flat query
round into the common 178-draw target, independently at every stage. -/
theorem certified_query_round_local_count [DecidableEq K]
    (s : Fin d) (current : State K)
    [Fintype ((spec state d sh q).Challenge
      ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩)]
    [Nonempty ((spec state d sh q).Challenge
      ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩)]
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hc : RateCertificate current.O.n current.O.code.e (q s))
    (S : Step current)
    (E : (spec state d sh q).Challenge
      ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩ → Prop)
    [DecidablePred E]
    (hfreeze : ∀ ch, E ch →
      ({S with queries := (queryEquiv state d sh q s current hN ch).val} :
        Step current).QueryError) :
    Pr[ch ← (spec state d sh q).Challenge
      ⟨⟨11*s.val+11, by omega⟩, query_dir state d sh q s⟩ : E ch] ≤
      (3 / 5 : ℝ≥0) ^ 178 := by
  have h := query_round_local_count state d sh q s current hN hc.1 S E hfreeze
  have hc' := SwitchVariableQuery.certificate_ratio hc
  have hd : (current.O.n.choose (q s) : ℝ≥0) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos hc.1).ne'
  exact h.trans (by
    have he := ENNReal.coe_le_coe.mpr hc'
    rwa [ENNReal.coe_div hd, ENNReal.coe_pow] at he)

end GordieHowe.Folding.SwitchVariableFlatLocalCounts
