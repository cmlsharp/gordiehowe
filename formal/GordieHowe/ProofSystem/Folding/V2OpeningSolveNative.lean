-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2OpeningSolveHLinear
public import GordieHowe.ProofSystem.Folding.V2OpeningBatchHorner

@[expose] public section

/-!
# Native emitted-weight form of both omitted rows

Batch coefficients are the single row-major field array emitted by the
main transcript. This theorem states both omitted values using the native
coefficient-first Horner evaluations, the physical sent columns, and the
fixed H correction form. It is the explicit arithmetic interface for
connecting the transcript's emitted coefficient bytes to the leaf circuit.
-/

namespace GordieHowe.Folding.V2OpeningSolveNative

open GordieHowe V2OpeningSolveHLinear V2OpeningSolvePart V2OpeningHLinear
  V2OpeningBatchHorner V2OpeningEquations V2SignedOpeningPair
  V2ResponseReplay V2EvaluationTranscript GordieHowe.PolyTest

variable {K : Type} [Field K]
  {block s nk g l kS κ n q : ℕ}

theorem emitted_solution (G : Grid K block s n)
    (r : Responses K block s nk) (ch : Challenges K g l nk kS)
    (u : Fin ((2+g)*(s+1)) → K) (A : Fin g → Fin κ → K)
    (sent : Entries K g q) (ix : Fin q ↪ Fin (n-block))
    (eExt hExt : Fin n → K) (v : Port g q → K)
    (hb : BaseBound v G ch (batchOf u) A sent ix eExt)
    (hv : (QuadraticLayer.source (circuit (K := K) (g := g) (q := q))).Satisfied
      (QuadraticLayer.input (linearized G r hExt ix v))) :
    ∀ j : Fin q,
      let pos := G.leaf (ix j)
      let y := G.y pos
      v (.r j) = eExt pos - sentSum ch A sent.rPrime sent.witness j ∧
      v (.fstar j) = (form G pos).eval (assignment G r hExt) -
        (horner (s+1) (fun k => u (rowIndex (g := g) 0 k)) y * v (.r j) +
          horner (s+1) (fun k => u (rowIndex (g := g) ⟨1, by omega⟩ k)) y * sent.rPrime j +
          ∑ w : Fin g,
            horner (s+1) (fun k => u (rowIndex (Fin.natAdd 2 w) k)) y *
              sent.witness w j) := by
  intro j
  have hs := source_sound G r ch (batchOf u) A sent ix eExt hExt v hb hv j
  have hr : v (.r j) = eExt (G.leaf (ix j)) -
      sentSum ch A sent.rPrime sent.witness j := by
    have h := congrArg Prod.fst hs
    simpa [reconstruct] using h
  refine ⟨hr, ?_⟩
  have hf := congrArg Prod.snd hs
  rw [hr]
  simpa [reconstruct, batchSum, batchOf, horner_eq_batchRow,
    form_eval, value_eq_hAt] using hf

end GordieHowe.Folding.V2OpeningSolveNative
