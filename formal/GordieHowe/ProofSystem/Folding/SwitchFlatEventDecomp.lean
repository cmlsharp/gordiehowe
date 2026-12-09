-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatBadEvents

@[expose] public section

/-!
# Assigning every full-table bad event to its challenge round

The batch exception is charged to the batch vector, each sumcheck line
exception to its scalar, the far-to-near fold to its first scalar agreement
flip, and the final column exception to the exact-size query. All tables
in these predicates are the fixed full commitments.
-/

namespace GordieHowe.Folding.SwitchFlatEventDecomp

open GordieHowe.IOP Polynomial RSCode
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule
open GordieHowe.Folding.SwitchFlatRead
open GordieHowe.Folding.SwitchFlatStageTransport
open GordieHowe.Folding.SwitchFlatBadEvents
open GordieHowe.Folding.SwitchFlatSemantics
open GordieHowe.Folding.SwitchTerminalRBR

variable {K : Type} [Field K] [Fintype K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d)

abbrev Full := FullTr (fun _ : PUnit => spec state d sh) term

def queryIndex (s : Fin d) : (spec state d sh).ChallengeIdx :=
  ⟨⟨11 * s.val + 11, by omega⟩, query_dir state d sh s⟩

def roundBad {current : State K} (S : Step current) (j : Fin 4) : Prop :=
  ∃ fs, Nearby current.O.code current.O.table fs ∧
    PolyTest.Fold.RoundBad S.merged.weights (current.O.message fs)
      S.merged.target S.roundMsg S.point j

theorem sumcheckError_has_round {current : State K} (S : Step current)
    (h : S.SumcheckError) : ∃ j : Fin 4, roundBad S j := by
  obtain ⟨fs, hnear, j, hj⟩ := h
  exact ⟨j, fs, hnear, hj⟩

def flipAt (f : Full state d sh) (s : Fin d) : Fin 4 → Prop :=
  let O := parentOracle state d sh f s
  let U := O.table
  let S := stepAt state d sh f s (claimsOf state d sh f s)
  let r₀ := S.point 0
  let r₁ := S.point 1
  let r₂ := S.point 2
  let r₃ := S.point 3
  Fin.cases (¬ Good O.code (table₀ U) ∧ Good O.code (table₁ U r₀))
    (Fin.cases (¬ Good O.code (table₁ U r₀) ∧ Good O.code (table₂ U r₀ r₁))
      (Fin.cases (¬ Good O.code (table₂ U r₀ r₁) ∧ Good O.code (table₃ U r₀ r₁ r₂))
        (Fin.cases (¬ Good O.code (table₃ U r₀ r₁ r₂) ∧
          Good O.code (table₄ U r₀ r₁ r₂ r₃)) (fun j => j.elim0))))

theorem foldError_has_flip (f : Full state d sh) (s : Fin d)
    (h : (stepAt state d sh f s (claimsOf state d sh f s)).FoldError) :
    ∃ j : Fin 4, flipAt state d sh f s j := by
  rcases stage_fold_error_has_flip state d sh f s h with h₀ | h₁ | h₂ | h₃
  · exact ⟨0, h₀⟩
  · exact ⟨1, h₁⟩
  · exact ⟨2, h₂⟩
  · exact ⟨3, h₃⟩

/-- The event has exactly one of the protocol's verifier round addresses.
Several event classes may share a scalar address; their probability
bounds add at that scalar. -/
def eventAt (f : Full state d sh)
    (i : (spec state d sh).ChallengeIdx) : Prop :=
  (∃ s : Fin d, i = batchIndex state d sh s ∧
    (stepAt state d sh f s (claimsOf state d sh f s)).BatchError) ∨
  (∃ s : Fin d, ∃ j : Fin 4, i = pointIndex state d sh s j ∧
    roundBad (stepAt state d sh f s (claimsOf state d sh f s)) j) ∨
  (∃ s : Fin d, ∃ j : Fin 4, i = pointIndex state d sh s j ∧
    flipAt state d sh f s j) ∨
  (∃ s : Fin d, i = queryIndex state d sh s ∧
    (stepAt state d sh f s (claimsOf state d sh f s)).QueryError)

theorem stageBad_has_event (f : Full state d sh) (s : Fin d)
    (h : stageBad state d sh f s) :
    ∃ i : (spec state d sh).ChallengeIdx, eventAt state d sh f i := by
  rcases h with hb | hs | hf | hq
  · exact ⟨batchIndex state d sh s, Or.inl ⟨s, rfl, hb⟩⟩
  · obtain ⟨j, hj⟩ := sumcheckError_has_round _ hs
    exact ⟨pointIndex state d sh s j, Or.inr (Or.inl ⟨s, j, rfl, hj⟩)⟩
  · obtain ⟨j, hj⟩ := foldError_has_flip state d sh f s hf
    exact ⟨pointIndex state d sh s j, Or.inr (Or.inr (Or.inl ⟨s, j, rfl, hj⟩))⟩
  · exact ⟨queryIndex state d sh s, Or.inr (Or.inr (Or.inr ⟨s, rfl, hq⟩))⟩

theorem physical_failure_has_challenge_event [DecidableEq K]
    (f : Full state d sh) (hpos : 0 < d)
    (hv : (SwitchFlatRecursive.physicalModel state d sh hpos).V PUnit.unit f = true)
    (c : ChIdx (fun _ : PUnit => spec state d sh) term)
    (hfail : (PUnit.unit,
      SwitchFlatCausal.extractor state d sh c PUnit.unit (f.past c)) ∉
        SwitchFlatCausal.publicRel state) :
    ∃ i : (spec state d sh).ChallengeIdx, eventAt state d sh f i := by
  obtain ⟨s, hs⟩ := physical_failure_has_bad_stage state d sh f hpos hv c hfail
  exact stageBad_has_event state d sh f s hs

end GordieHowe.Folding.SwitchFlatEventDecomp
