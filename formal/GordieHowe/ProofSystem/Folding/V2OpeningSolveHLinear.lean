-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2OpeningSolvePart
public import GordieHowe.ProofSystem.Folding.V2OpeningHLinear

@[expose] public section

/-!
# Feed the omitted-row circuit from physical H coordinates

The H query port is synthesized by a fixed affine form. The remaining ports
come from the E projection, parsed sent columns, native batch and row weights.
`BaseBound` contains no H-at-query value or witness. The source circuit
still checks the two exact quadratic reconstruction equations per query.
-/

namespace GordieHowe.Folding.V2OpeningSolveHLinear

open GordieHowe V2OpeningSolvePart V2OpeningHLinear V2OpeningEquations
  V2ResponseReplay V2EvaluationTranscript GordieHowe.PolyTest

variable {K : Type} [Field K]
  {block s nk g l kS κ n q : ℕ}

noncomputable def linearized (G : Grid K block s n)
    (r : Responses K block s nk) (low : Fin n → K)
    (ix : Fin q ↪ Fin (n-block)) (v : Port g q → K) : Port g q → K
  | .h j => (form G (G.leaf (ix j))).eval (assignment G r low)
  | p => v p

def BaseBound (v : Port g q → K) (G : Grid K block s n)
    (ch : Challenges K g l nk kS) (b : Batch K g s)
    (A : Fin g → Fin κ → K) (sent : Entries K g q)
    (ix : Fin q ↪ Fin (n-block)) (eExt : Fin n → K) : Prop :=
  v .linear = Fold.linear ch.point ∧
  (∀ w, v (.rowWeight w) = rowWeight ch A w) ∧
  (∀ j, v (.e j) = eExt (G.leaf (ix j))) ∧
  (∀ j, v (.rPrime j) = sent.rPrime j) ∧
  (∀ j w, v (.witness j w) = sent.witness w j) ∧
  (∀ j, v (.batchR j) = batchRow b.r (G.y (G.leaf (ix j)))) ∧
  (∀ j, v (.batchRPrime j) = batchRow b.rPrime (G.y (G.leaf (ix j)))) ∧
  (∀ j w, v (.batchW j w) = batchRow (b.witness w) (G.y (G.leaf (ix j))))

theorem bound_iff (G : Grid K block s n)
    (r : Responses K block s nk) (ch : Challenges K g l nk kS)
    (b : Batch K g s) (A : Fin g → Fin κ → K)
    (sent : Entries K g q) (ix : Fin q ↪ Fin (n-block))
    (eExt hExt : Fin n → K) (v : Port g q → K) :
    V2OpeningSolvePart.Bound (linearized G r hExt ix v)
      G r ch b A sent ix eExt hExt ↔ BaseBound v G ch b A sent ix eExt := by
  simp only [V2OpeningSolvePart.Bound, BaseBound, linearized]
  simp [form_eval, value_eq_hAt]

/-- The native quadratic source constrains R and f-star without an
independent H-at-query input. -/
theorem source_sound (G : Grid K block s n)
    (r : Responses K block s nk) (ch : Challenges K g l nk kS)
    (b : Batch K g s) (A : Fin g → Fin κ → K)
    (sent : Entries K g q) (ix : Fin q ↪ Fin (n-block))
    (eExt hExt : Fin n → K) (v : Port g q → K)
    (hb : BaseBound v G ch b A sent ix eExt)
    (hv : (QuadraticLayer.source (V2OpeningSolvePart.circuit (K := K) (g := g) (q := q))).Satisfied
      (QuadraticLayer.input (linearized G r hExt ix v))) :
    ∀ j, (v (.r j), v (.fstar j)) =
      reconstruct G r ch b A sent ix eExt hExt j := by
  have h := V2OpeningSolvePart.source_sound G r ch b A sent ix eExt hExt
    (linearized G r hExt ix v) ((bound_iff G r ch b A sent ix eExt hExt v).mpr hb) hv
  simpa [linearized] using h

end GordieHowe.Folding.V2OpeningSolveHLinear
