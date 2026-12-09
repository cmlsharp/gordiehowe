-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchInteraction

@[expose] public section

/-!
# Arbitrarily many adaptive code switches

After each full query the next prover can use the whole transcript to choose
its behavior. Every node draws fresh coins from its own finite challenge
space. A public list of numerical ceilings specifies the error budget at each
depth. The final verifier checks every remaining claim on the disclosed
message. The root decoder is fixed before the first verifier challenge.
-/

namespace GordieHowe.Folding.SwitchGame

open SwitchChain SwitchInteraction IOP
open scoped Classical ENNReal NNReal

variable {K : Type} [Field K] [Fintype K]

/-- A strategy tree includes the public numerical bound at each stage.
The continuation may see the current queries and all preceding messages.
Its input oracle and claims are the ones produced by this exact step. -/
inductive Game : State K → List ℝ≥0 → Type where
  | disclose {s : State K} (M : SwitchLink.Message K s.O.code.k 16) : Game s []
  | next {s : State K} {b : ℝ≥0} {bs : List ℝ≥0} (A : AdaptiveSwitch.Strategy s)
      (cost : error s ≤ b) (rest : (c : Coins s) → Game (step A c).out bs) : Game s (b :: bs)

/-- The distribution of the ideal verifier's decision. Query spaces may
have different cardinalities after different earlier messages. -/
noncomputable def verdict {s : State K} {bs : List ℝ≥0} : Game s bs → PMF Bool
  | .disclose M => PMF.pure (decide (baseAccepts _ M))
  | .next _ _ rest => (PMF.uniformOfFintype (Coins _)).bind (fun c => verdict (rest c))

/-- Split at a public coin draw and the subsequent verifier decision. -/
theorem bind_accept_le {C : Type} [Fintype C] [Nonempty C] (p : C → Prop)
    (f : C → PMF Bool) (b : ℝ≥0∞) (hb : ∀ c, ¬p c → f c true ≤ b) :
    ((PMF.uniformOfFintype C).bind f) true ≤ b + Pr[c ← C : p c] := by
  classical
  let μ := PMF.uniformOfFintype C
  rw [PMF.bind_apply, probUniform, PMF.toOuterMeasure_apply]
  calc
    _ ≤ ∑' c, (μ c * b + {c | p c}.indicator μ c) := by
      apply ENNReal.tsum_le_tsum
      intro c
      by_cases hp : p c
      · rw [Set.indicator_of_mem (show c ∈ {c | p c} from hp)]
        exact (mul_le_of_le_one_right' ((f c).coe_le_one true)).trans le_add_self
      · rw [Set.indicator_of_notMem (show c ∉ {c | p c} from hp), add_zero]
        gcongr
        exact hb c hp
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- Interactive soundness at any depth against a prover whose committed
initial table has no nearby message satisfying the public claims. -/
theorem invalid_probability {s : State K} {bs : List ℝ≥0} (G : Game s bs)
    (h : ¬s.Valid) : verdict G true ≤ (bs.sum : ℝ≥0∞) := by
  induction G with
  | disclose M =>
    have hn : ¬baseAccepts _ M := fun hp => h (valid_of_base _ _ hp)
    simp [verdict, hn, PMF.pure_apply]
  | @next s b bs A cost rest ih =>
    change ((PMF.uniformOfFintype (Coins s)).bind fun c => verdict (rest c)) true ≤ _
    have ht (c : Coins s) (hc : ¬(step A c).Bad) : ¬(step A c).out.Valid :=
      fun hv => h (((step A c).backwards hv).resolve_right hc)
    refine (bind_accept_le (fun c => (step A c).Bad) (fun c => verdict (rest c)) bs.sum
      (fun c hc => ih c (ht c hc))).trans ?_
    have hb : Pr[c ← Coins s : (step A c).Bad] ≤ (b : ℝ≥0∞) :=
      (bad_probability A).trans (ENNReal.coe_le_coe.mpr cost)
    simpa only [List.sum_cons, ENNReal.coe_add, add_comm] using
      add_le_add_right hb (bs.sum : ℝ≥0∞)

/-- If the fixed polynomial-time Berlekamp–Welch decoder fails to return a
public witness, the probability of an accepting adaptive run is bounded by
the sum of the stage budgets. -/
theorem extraction_probability [DecidableEq K] {s : State K} {bs : List ℝ≥0}
    (G : Game s bs) (h : ¬ ∃ M, s.O.decodeMessage = some M ∧ ∀ j, (s.claim j).Holds M) :
    verdict G true ≤ (bs.sum : ℝ≥0∞) :=
  invalid_probability G (fun hv => h (State.decode_satisfies hv))

end GordieHowe.Folding.SwitchGame
