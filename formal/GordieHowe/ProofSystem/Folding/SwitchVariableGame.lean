-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableQuery
public import GordieHowe.ProofSystem.Folding.SwitchGame

@[expose] public section

/-!
# Arbitrary-depth adaptive switches with public stage-specific query counts

Each node fixes its own query count before the final subset draw. The
continuation sees that draw and may choose every later stage adaptively.
The fixed-profile compiled SPBCS byte setting remains a separate interface.
-/

namespace GordieHowe.Folding.SwitchVariableGame

open SwitchChain SwitchVariableQuery IOP
open scoped Classical ENNReal NNReal

variable {K : Type} [Field K] [Fintype K]

inductive Game : State K → List ℝ≥0 → Type where
  | disclose {s : State K} (M : SwitchLink.Message K s.O.code.k 16) : Game s []
  | next {s : State K} {b : ℝ≥0} {bs : List ℝ≥0} {q : ℕ}
      (A : AdaptiveSwitch.Strategy s)
      (cert : RateCertificate s.O.n s.O.code.e q)
      (cost : error s q ≤ b)
      (rest : (c : Coins s q) → Game (stepQ A c).out bs) : Game s (b :: bs)

noncomputable def verdict {s : State K} {bs : List ℝ≥0} : Game s bs → PMF Bool
  | .disclose M => PMF.pure (decide (baseAccepts _ M))
  | .next _ cert _ rest =>
      letI := certified_query_nonempty cert
      (PMF.uniformOfFintype (Coins _ _)).bind (fun c => verdict (rest c))

/-- The recursive ideal verifier accepts a false committed parent with at
most the sum of its public, stage-specific charges. -/
theorem invalid_probability {s : State K} {bs : List ℝ≥0} (G : Game s bs)
    (h : ¬s.Valid) : verdict G true ≤ (bs.sum : ℝ≥0∞) := by
  induction G with
  | disclose M =>
    have hn : ¬baseAccepts _ M := fun hp => h (valid_of_base _ _ hp)
    simp [verdict, hn, PMF.pure_apply]
  | @next s b bs q A cert cost rest ih =>
    letI := certified_query_nonempty cert
    change ((PMF.uniformOfFintype (Coins s q)).bind fun c => verdict (rest c)) true ≤ _
    have ht (c : Coins s q) (hc : ¬(stepQ A c).Bad) : ¬(stepQ A c).out.Valid :=
      fun hv => h (((stepQ A c).backwards hv).resolve_right hc)
    refine (SwitchGame.bind_accept_le (fun c => (stepQ A c).Bad)
      (fun c => verdict (rest c)) bs.sum
      (fun c hc => ih c (ht c hc))).trans ?_
    have hb : Pr[c ← Coins s q : (stepQ A c).Bad] ≤ (b : ℝ≥0∞) :=
      (bad_probability A q).trans (ENNReal.coe_le_coe.mpr cost)
    simpa only [List.sum_cons, ENNReal.coe_add, add_comm] using
      add_le_add_right hb (bs.sum : ℝ≥0∞)

theorem extraction_probability [DecidableEq K] {s : State K} {bs : List ℝ≥0}
    (G : Game s bs)
    (h : ¬ ∃ M, s.O.decodeMessage = some M ∧ ∀ j, (s.claim j).Holds M) :
    verdict G true ≤ (bs.sum : ℝ≥0∞) :=
  invalid_probability G (fun hv => h (State.decode_satisfies hv))

end GordieHowe.Folding.SwitchVariableGame
