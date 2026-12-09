-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchGame
public import GordieHowe.ProofSystem.Folding.UnmaskedGKR

@[expose] public section

/-!
# GKR on the decoded input of an adaptive switch chain

First bind the root oracle. Run the GH source circuit's ordinary interactive
GKR reduction, disclose its product factors, and prove its terminal claims
with the recursive switch. Each phase has independent fresh public coins.
The final theorem bounds acceptance when the actual root decoder fails to
supply an input satisfying the original non-linear source circuit.
-/

namespace GordieHowe.Folding.SwitchCircuitGame

open IOP GKR GKRClaims UnmaskedGKR SwitchChain SwitchGame
open scoped Classical NNReal ENNReal

/-- A reduction on a fixed false context has a true output with at most the
sum of its proved per-round errors against any adaptive prover. -/
theorem false_output_probability {n : ℕ} {P : ProtocolSpec n} {C : Type}
    [∀ i, Fintype (P.Challenge i)] [∀ i, Nonempty (P.Challenge i)]
    {ε : P.ChallengeIdx → ℝ≥0} (R : ClaimReduction P C ε)
    (c : C) (prv : Prover P Unit) (hn : ¬R.claim c) :
    Pr[ch ← P.Challenges : R.claimOut c (prv.run () ch)] ≤ (∑ i, ε i : ℝ≥0) := by
  classical
  let V : Verifier P Unit := fun _ tr => decide (R.claimOut c tr)
  let S : KnowledgeStateFunction V :=
    { toFun := fun m _ tr => R.S m c tr
      toFun_empty := fun _ tr => R.start c tr hn
      toFun_next := fun m hm _ => R.next m hm c
      toFun_full := fun _ tr h => R.full c tr (of_decide_eq_true h) }
  let E : Extractor P Unit Unit := ⟨fun _ _ _ => ()⟩
  have hr : RBRKnowledgeSound (∅ : Set (Unit × Unit)) V E S ε := by
    apply rbrKnowledgeSound_iff_count.mpr
    intro x i tr
    simpa [S] using R.rbr c i tr
  have h := knowledgeSound_of_rbr hr () prv
  simpa [V] using h

variable {K Pub : Type} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
  (O : Oracle K) (S : LayeredCircuit K d) (nodes : Sumcheck.Nodes K)
  (I : SourceInput.InputForms K (Coordinate O.code.k) Pub d)
  (pad : S.PadIdx → Coordinate O.code.k) (p : Pub)

abbrev Challenges := (S.interaction nodes).spec.Challenges
abbrev Transcript := (S.interaction nodes).spec.Transcript (Fin.last (S.interaction nodes).n)

/-- The state at the first switch can be valid only on a GKR transcript
that proves its output on the commitment's unique nearby message. The root
is fixed before GKR. Product disclosures may use the whole GKR transcript. -/
theorem initial_probability (prv : Prover (S.interaction nodes).spec Unit)
    (ab : Transcript S nodes → Factors S)
    (hn : ¬∃ M, O.decodeMessage = some M ∧ S.Satisfied (I.input p (assignment M))) :
    Pr[ch ← Challenges S nodes :
      (initial O S nodes I pad p (prv.run () ch) (ab (prv.run () ch))).Valid] ≤
        (∑ i, S.error nodes i : ℝ≥0) := by
  classical
  by_cases hnear : ∃ fs, RSCode.Nearby O.code O.table fs
  · obtain ⟨fs, hf⟩ := hnear
    let R := (sourceSound S nodes I pad).reduction
    have hn' : ¬R.claim (p, O.message fs) :=
      fun h => hn ⟨_, O.decodeMessage_of_nearby hf,
        ((sourceSound S nodes I pad).claim_iff p (O.message fs)).mp h⟩
    apply (QROM.probUniform_mono (E' := fun ch => R.claimOut (p, O.message fs) (prv.run () ch)) ?_).trans
      (false_output_probability R _ prv hn')
    intro ch hv
    obtain ⟨gs, hg, hout⟩ := valid_output O S nodes I pad p _ _ hv
    exact RSCode.nearby_unique hg hf ▸ hout
  · refine (QROM.probUniform_eq_zero ?_).le.trans bot_le
    rintro ch ⟨fs, hf, _⟩
    exact hnear ⟨fs, hf⟩

/-- Interactive knowledge error for the entire GKR and switch experiment.
The extractor evaluates the Berlekamp–Welch decoder on the first commitment.
It reads no later challenge or response. The bound includes all GKR rounds,
all independent switch batches, all four-coordinate folds and all queries. -/
theorem extraction_probability (prv : Prover (S.interaction nodes).spec Unit)
    (ab : Transcript S nodes → Factors S) (bs : List ℝ≥0)
    (G : (tr : Transcript S nodes) → Game (initial O S nodes I pad p tr (ab tr)) bs)
    (hn : ¬∃ M, O.decodeMessage = some M ∧ S.Satisfied (I.input p (assignment M))) :
    ((PMF.uniformOfFintype (Challenges S nodes)).bind
      (fun ch => verdict (G (prv.run () ch)))) true ≤
        ((bs.sum + ∑ i, S.error nodes i : ℝ≥0) : ℝ≥0∞) := by
  refine (bind_accept_le (fun ch => (initial O S nodes I pad p (prv.run () ch)
    (ab (prv.run () ch))).Valid) _ bs.sum
    (fun ch h => invalid_probability (G (prv.run () ch)) h)).trans ?_
  simpa only [ENNReal.coe_add] using add_le_add_right
    (initial_probability O S nodes I pad p prv ab hn) (bs.sum : ℝ≥0∞)

end GordieHowe.Folding.SwitchCircuitGame
