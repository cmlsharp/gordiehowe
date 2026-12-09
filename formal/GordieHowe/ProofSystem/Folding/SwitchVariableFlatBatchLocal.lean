-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatQueryLocal
public import GordieHowe.ProofSystem.Folding.SwitchFlatLocalCounts

@[expose] public section

/-! # Causal batch-vector count for variable-query entering states -/

namespace GordieHowe.Folding.SwitchVariableFlatBatchLocal

open GordieHowe.IOP GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain term)
open GordieHowe.Folding.SwitchFlatRead (stageRound)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchVariableFlatRead
open GordieHowe.Folding.SwitchVariableFlatSemantics
open GordieHowe.Folding.SwitchVariableFlatStageTransport
open GordieHowe.Folding.SwitchVariableFlatBadEvents
open GordieHowe.Folding.SwitchVariableFlatEventDecomp
open GordieHowe.Folding.SwitchVariableFlatEventAddress
open GordieHowe.Folding.SwitchVariableFlatPrefix
open GordieHowe.Folding.SwitchVariableFlatStatePrefix
open Finset
open scoped NNReal Classical

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

abbrev Full := SwitchVariableFlatSemantics.Full state d sh q

def batchEvent (s : Fin d)
    (tr : (spec state d sh q).Transcript
      (batchIndex state d sh q s).1.castSucc)
    (ch : (spec state d sh q).Challenge (batchIndex state d sh q s)) : Prop :=
  ∃ f : Full state d sh q,
    (f (.here PUnit.unit)).take (batchIndex state d sh q s).1.succ
      (Fin.le_last _) = (spec state d sh q).concat tr ch ∧
    eventAt state d sh q f (batchIndex state d sh q s)

theorem batch_local_count (s : Fin d)
    [Fintype ((spec state d sh q).Challenge (batchIndex state d sh q s))]
    [Nonempty ((spec state d sh q).Challenge (batchIndex state d sh q s))]
    (tr : (spec state d sh q).Transcript
      (batchIndex state d sh q s).1.castSucc) :
    Pr[ch ← (spec state d sh q).Challenge (batchIndex state d sh q s) :
      batchEvent state d sh q s tr ch] ≤ (1 / Fintype.card K : ℝ≥0) := by
  classical
  let i := batchIndex state d sh q s
  let E : (spec state d sh q).Challenge i → Prop :=
    fun ch => batchEvent state d sh q s tr ch
  by_cases hsome : ∃ ch, E ch
  · obtain ⟨ch₀, f₀, hf₀, _⟩ := hsome
    let A := stepAt state d sh q f₀ s (claimsOf state d sh q f₀ s)
    let e : (spec state d sh q).Challenge i ≃
        (Fin (stateAt state d sh q f₀ s (claimsOf state d sh q f₀ s)).num → K) :=
      Equiv.cast (batch_type state d sh q s)
    apply GordieHowe.Folding.SwitchFlatLocalCounts.batch_probability_of_fixed_step A e E
    intro ch hE
    obtain ⟨f, hf, he⟩ := hE
    have hb : (stepAt state d sh q f s (claimsOf state d sh q f s)).BatchError :=
      (eventAt_batch_iff state d sh q f s).mp he
    have hbefore₀ := witness_before state d sh q i tr ch₀ f₀ hf₀
    have hbefore := witness_before state d sh q i tr ch f hf
    have hpref : SamePrefix state d sh q f f₀ i.1.castSucc :=
      hbefore.trans hbefore₀.symm
    have hs := stateAt_eq_of_prefix state d sh q f f₀ i.1.castSucc hpref s (by
      change (stageRound d s 0).val ≤ (stageRound d s 0).val
      exact le_rfl)
    have hw : HEq (stepAt state d sh q f s (claimsOf state d sh q f s)).weights
        ({A with weights := e ch} : Step _).weights := by
      have hch := witness_challenge state d sh q i tr ch f hf
      apply heq_of_eq
      change SwitchVariableFlatRead.weights state d sh q (f (.here PUnit.unit)) s = e ch
      unfold weights e
      change f (.here PUnit.unit) (stageRound d s 0) = ch at hch
      rw [hch]
      rfl
    exact (SwitchFlatPrefix.batchError_congr_heq _ _ hs hw).mp hb
  · have hnone : ∀ ch, ¬ E ch := by
      intro ch hc
      exact hsome ⟨ch,hc⟩
    have hempty : (univ.filter E) = ∅ := by
      ext ch
      simp [hnone ch]
    simp only [probUniform_eq_card_div]
    rw [hempty]
    simp

end GordieHowe.Folding.SwitchVariableFlatBatchLocal
