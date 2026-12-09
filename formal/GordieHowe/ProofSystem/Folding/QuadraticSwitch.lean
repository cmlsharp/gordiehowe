-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.QuadraticLayer
public import GordieHowe.ProofSystem.Folding.SwitchCircuitGame

@[expose] public section

/-!
# Interactive aggregation of finite verifier equations

The public source forms specify which coordinates of the committed message
each variable reads. They can also insert statement-dependent constants and
linear combinations. The constant-one wire for homogenizing linear terms
always comes from the verifier. The straight-line decoder returns the
message used for every equation in the entire quadratic system.
-/

namespace GordieHowe.Folding.QuadraticSwitch

open GKR GKRClaims SwitchChain SwitchGame UnmaskedGKR IOP
open scoped Classical ENNReal NNReal

variable {K ι Cell Pub : Type} [Field K] [Fintype ι]

noncomputable def forms (f : Pub → ι → AffineForm K Cell) :
    SourceInput.InputForms K Cell Pub (QuadraticLayer.width (Option ι)) where
  form p := Function.extend (QuadraticLayer.slot (Option ι))
    (fun o => o.elim (AffineForm.ofConst 1) (f p)) 0

/-- Both public padding and the public one agree with the sparse circuit's
integer-addressed inputs on all assignments, including malformed ones. -/
theorem input_eq (f : Pub → ι → AffineForm K Cell) (p : Pub) (a : Cell → K) :
    (forms f).input p a = QuadraticLayer.input (fun i => (f p i).eval a) := by
  classical
  funext j
  by_cases h : ∃ o, QuadraticLayer.slot (Option ι) o = j
  · obtain ⟨o, rfl⟩ := h
    simp only [SourceInput.InputForms.input, forms, Function.Injective.extend_apply
      (QuadraticLayer.slot (Option ι)).injective, QuadraticLayer.input_at]
    cases o <;> simp
  · simp only [SourceInput.InputForms.input, forms, QuadraticLayer.input,
      Function.extend_apply' _ _ _ h, Pi.zero_apply, AffineForm.eval_zero]

variable [Fintype K] [DecidableEq K]
  (O : Oracle K) (S : QuadraticSystem K ι)
  (nodes : Sumcheck.Nodes K) (f : Pub → ι → AffineForm K (Coordinate O.code.k))
  (pad : (QuadraticLayer.source S).PadIdx → Coordinate O.code.k) (p : Pub)

/-- The accept-and-fail probability for a fixed root commitment, GKR and
the entire adaptive switch chain. The public relation consists of the
original multivariate equations, evaluated on the decoded source wires. -/
theorem extraction_probability
    (prv : Prover ((QuadraticLayer.source S).interaction nodes).spec Unit)
    (ab : SwitchCircuitGame.Transcript (QuadraticLayer.source S) nodes →
      Factors (QuadraticLayer.source S)) (bs : List ℝ≥0)
    (G : (tr : SwitchCircuitGame.Transcript (QuadraticLayer.source S) nodes) →
      Game (initial O (QuadraticLayer.source S) nodes (forms f) pad p tr (ab tr)) bs)
    (reject : ¬∃ M, O.decodeMessage = some M ∧
      S.Holds (fun i => (f p i).eval (assignment M))) :
    ((PMF.uniformOfFintype (SwitchCircuitGame.Challenges (QuadraticLayer.source S) nodes)).bind
      (fun ch => verdict (G (prv.run () ch)))) true ≤
        ((bs.sum + ∑ i, (QuadraticLayer.source S).error nodes i : ℝ≥0) : ℝ≥0∞) := by
  apply SwitchCircuitGame.extraction_probability
  rintro ⟨M, hm, hs⟩
  rw [input_eq] at hs
  exact reject ⟨M, hm, (QuadraticLayer.satisfied_iff S _).mp hs⟩

end GordieHowe.Folding.QuadraticSwitch
