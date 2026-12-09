-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.ProjectedQuadratics
public import GordieHowe.ProofSystem.Folding.SwitchHonest
public import GordieHowe.ProofSystem.GKR.OrdinaryCompleteness

@[expose] public section

/-!
# Honest GKR and recursive switching on one encoded source

The generator encodes the input and pad cells once, uses ordinary GH's
honest GKR transcript, and discloses the two committed product factors of
each layer. Every terminal form and product coordinate holds on the same
message. The honest switch algorithm therefore accepts at every finite
schedule and every choice of its challenges.
-/

namespace GordieHowe.Folding.SwitchCircuitComplete

open GKR GKRClaims SwitchChain SwitchLink UnmaskedGKR

variable {K Pub : Type} [Field K] [Fintype K] [DecidableEq K] {d : ℕ}
  (O : Oracle K) (S : LayeredCircuit K d) (nodes : Sumcheck.Nodes K)
  (I : SourceInput.InputForms K (Coordinate O.code.k) Pub d)
  (pad : S.PadIdx → Coordinate O.code.k) (p : Pub) (M : Message K O.code.k 16)
  (π : PadTranslation.FreePads S.circuit)

noncomputable def transcript (ch : SwitchCircuitGame.Challenges S nodes) :
    SwitchCircuitGame.Transcript S nodes :=
  (S.family nodes I pad p (assignment M) π).transcript ch

noncomputable def root (ch : SwitchCircuitGame.Challenges S nodes) : State K :=
  initial (O.encode M) S nodes I pad p (transcript O S nodes I pad p M π ch)
    (honestFactors S pad M)

theorem honest_initial (hp : assignment M ∘ pad = S.padValues π)
    (hs : S.Satisfied (I.input p (assignment M))) (ch : SwitchCircuitGame.Challenges S nodes) :
    baseAccepts (root O S nodes I pad p M π ch) M := by
  let tr := transcript O S nodes I pad p M π ch
  have hout : (S.soundIP nodes I pad).reduction.claimOut (p,assignment M) tr :=
    S.claimOut nodes I pad p (assignment M) π hp hs ch
  obtain ⟨hfin,hin⟩ := ((S.soundIP nodes I pad).claimOut_iff p (assignment M) tr).mp hout
  have hproducts : productPads S pad M := fun l => (hfin l).1
  have hlinear : ∀ j, (terminalClaims S nodes I pad p tr j).Holds M := by
    apply (terminalClaims_iff S nodes I pad p tr M).mpr
    constructor
    · rw [← AffineForm.eval_toMvPolynomial, SourceInput.toMvPolynomial_inputForm,
        SourceInput.inputPolynomial_eval]
      exact sub_eq_zero.mpr hin
    · intro l
      exact (GKR.Transcript.finalExpr_eval_iff _ _ _ _ l (hproducts l)).mpr (hfin l).2
  refine ⟨fun _ _ => rfl, ?_⟩
  intro j
  induction j using Fin.addCases with
  | left j => simpa only [root, initial, Oracle.encode, Nat.reducePow, Fin.addCases_left, tr] using hlinear j
  | right j => simpa only [root, initial, Oracle.encode, Nat.reducePow, Fin.addCases_right] using
      honest_openings S pad M hproducts j

/-- The honest source and the complete switch prover accept on all coins. -/
theorem complete (hp : assignment M ∘ pad = S.padValues π)
    (hs : S.Satisfied (I.input p (assignment M))) (ch : SwitchCircuitGame.Challenges S nodes)
    (schedule : Schedule K O.code.k O.n (root O S nodes I pad p M π ch).num) :
    (schedule.prove (root O S nodes I pad p M π ch) M rfl rfl rfl).accepts :=
  schedule.complete _ _ rfl rfl rfl (honest_initial O S nodes I pad p M π hp hs ch)

theorem complete_with_claims {a : ℕ} (extra : Fin a → Claim K O.code.k 16)
    (he : ∀ j, (extra j).Holds M) (hp : assignment M ∘ pad = S.padValues π)
    (hs : S.Satisfied (I.input p (assignment M))) (ch : SwitchCircuitGame.Challenges S nodes)
    (schedule : Schedule K O.code.k O.n ((root O S nodes I pad p M π ch).num + a)) :
    (schedule.prove (SwitchExtraClaims.append (root O S nodes I pad p M π ch) extra)
      M rfl rfl rfl).accepts :=
  schedule.complete _ _ rfl rfl rfl (SwitchExtraClaims.base_accepts _ _ _
    (honest_initial O S nodes I pad p M π hp hs ch) he)

end GordieHowe.Folding.SwitchCircuitComplete
