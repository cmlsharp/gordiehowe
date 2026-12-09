-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatBadEvents
public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatSparseTransport
public import GordieHowe.ProofSystem.Folding.SwitchFlatEventDecomp

@[expose] public section

/-! # Assigning full-table variable-q bad events to typed challenges -/

namespace GordieHowe.Folding.SwitchVariableFlatEventDecomp

open GordieHowe.IOP Polynomial RSCode
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain term)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchVariableFlatStageTransport
open GordieHowe.Folding.SwitchVariableFlatBadEvents
open GordieHowe.Folding.SwitchVariableFlatSemantics
open GordieHowe.Folding.SwitchTerminalRBR

variable {K : Type} [Field K] [Fintype K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

abbrev Full := SwitchVariableFlatSemantics.Full state d sh q

def queryIndex (s : Fin d) : (spec state d sh q).ChallengeIdx :=
  ⟨⟨11 * s.val + 11, by omega⟩, query_dir state d sh q s⟩

def roundBad {current : State K} (S : Step current) (j : Fin 4) : Prop :=
  ∃ fs, Nearby current.O.code current.O.table fs ∧
    PolyTest.Fold.RoundBad S.merged.weights (current.O.message fs)
      S.merged.target S.roundMsg S.point j

theorem sumcheckError_has_round {current : State K} (S : Step current)
    (h : S.SumcheckError) : ∃ j : Fin 4, roundBad S j := by
  obtain ⟨fs, hnear, j, hj⟩ := h
  exact ⟨j, fs, hnear, hj⟩

def flipAt (f : Full state d sh q) (s : Fin d) : Fin 4 → Prop :=
  let O := parentOracle state d sh q f s
  let U := O.table
  let S := stepAt state d sh q f s (claimsOf state d sh q f s)
  let r₀ := S.point 0
  let r₁ := S.point 1
  let r₂ := S.point 2
  let r₃ := S.point 3
  Fin.cases (¬ Good O.code (table₀ U) ∧ Good O.code (table₁ U r₀))
    (Fin.cases (¬ Good O.code (table₁ U r₀) ∧ Good O.code (table₂ U r₀ r₁))
      (Fin.cases (¬ Good O.code (table₂ U r₀ r₁) ∧ Good O.code (table₃ U r₀ r₁ r₂))
        (Fin.cases (¬ Good O.code (table₃ U r₀ r₁ r₂) ∧
          Good O.code (table₄ U r₀ r₁ r₂ r₃)) (fun j => j.elim0))))

theorem foldError_has_flip (f : Full state d sh q) (s : Fin d)
    (h : (stepAt state d sh q f s (claimsOf state d sh q f s)).FoldError) :
    ∃ j : Fin 4, flipAt state d sh q f s j := by
  rcases SwitchTerminalRBR.fold_error_forces_scalar_flip _ h with h₀ | h₁ | h₂ | h₃
  · exact ⟨0, h₀⟩
  · exact ⟨1, h₁⟩
  · exact ⟨2, h₂⟩
  · exact ⟨3, h₃⟩

/-- The event has exactly one of the protocol's verifier round addresses.
Several event classes may share a scalar address; their probability
bounds add at that scalar. -/
def eventAt (f : Full state d sh q)
    (i : (spec state d sh q).ChallengeIdx) : Prop :=
  (∃ s : Fin d, i = SwitchVariableFlatRead.batchIndex state d sh q s ∧
    (stepAt state d sh q f s (claimsOf state d sh q f s)).BatchError) ∨
  (∃ s : Fin d, ∃ j : Fin 4, i = SwitchVariableFlatRead.pointIndex state d sh q s j ∧
    roundBad (stepAt state d sh q f s (claimsOf state d sh q f s)) j) ∨
  (∃ s : Fin d, ∃ j : Fin 4, i = SwitchVariableFlatRead.pointIndex state d sh q s j ∧
    flipAt state d sh q f s j) ∨
  (∃ s : Fin d, i = queryIndex state d sh q s ∧
    (stepAt state d sh q f s (claimsOf state d sh q f s)).QueryError)

theorem stageBad_has_event (f : Full state d sh q) (s : Fin d)
    (h : stageBad state d sh q f s) :
    ∃ i : (spec state d sh q).ChallengeIdx, eventAt state d sh q f i := by
  rcases h with hb | hs | hf | hq
  · exact ⟨SwitchVariableFlatRead.batchIndex state d sh q s, Or.inl ⟨s, rfl, hb⟩⟩
  · obtain ⟨j, hj⟩ := sumcheckError_has_round _ hs
    exact ⟨SwitchVariableFlatRead.pointIndex state d sh q s j, Or.inr (Or.inl ⟨s, j, rfl, hj⟩)⟩
  · obtain ⟨j, hj⟩ := foldError_has_flip state d sh q f s hf
    exact ⟨SwitchVariableFlatRead.pointIndex state d sh q s j, Or.inr (Or.inr (Or.inl ⟨s, j, rfl, hj⟩))⟩
  · exact ⟨queryIndex state d sh q s, Or.inr (Or.inr (Or.inr ⟨s, rfl, hq⟩))⟩

theorem physical_failure_has_challenge_event [DecidableEq K]
    (f : Full state d sh q) (hpos : 0 < d)
    (hv : (SwitchVariableFlatRecursive.physicalModel state d sh q hpos).V PUnit.unit f = true)
    (c : ChIdx (fun _ : PUnit => spec state d sh q) term)
    (hfail : (PUnit.unit,
      SwitchVariableFlatCausal.extractor state d sh q c PUnit.unit (f.past c)) ∉
        SwitchVariableFlatCausal.publicRel state) :
    ∃ i : (spec state d sh q).ChallengeIdx, eventAt state d sh q f i := by
  have hbad := SwitchVariableFlatStageTransport.physical_accept_extractor_failure_implies_bad
    state d sh q f hpos hv c hfail
  obtain ⟨s, hs⟩ := SwitchVariableFlatBadEvents.chain_badEvent_has_stage
    state d sh q f hpos hbad
  exact stageBad_has_event state d sh q f s hs

end GordieHowe.Folding.SwitchVariableFlatEventDecomp
