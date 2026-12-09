-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2OpeningEquations

@[expose] public section

/-!
# Mixed binary leaf from public placeholder columns

At a fixed query, the native reconstruction is affine in each sent row.
The placeholder can therefore be evaluated publicly; the local witness only
supplies the differences in the hidden sent entries.
-/

namespace GordieHowe.Folding.V2OpeningMixedDelta

open V2OpeningEquations
open GordieHowe.PolyTest

variable {K : Type} [Field K]
variable {block s nk g l kS q n κ : ℕ}

/-- Pointwise addition of a public placeholder and its hidden correction. -/
def addEntries (x d : Entries K g q) : Entries K g q where
  rPrime j := x.rPrime j + d.rPrime j
  witness w j := x.witness w j + d.witness w j

theorem sentSum_add (ch : V2EvaluationTranscript.Challenges K g l nk kS)
    (A : Fin g → Fin κ → K) (x d : Entries K g q) (j : Fin q) :
    sentSum ch A (addEntries x d).rPrime (addEntries x d).witness j =
      sentSum ch A x.rPrime x.witness j +
        sentSum ch A d.rPrime d.witness j := by
  simp only [sentSum, addEntries, mul_add, Finset.sum_add_distrib]
  ring

theorem batchSum_add (y : K) (b : Batch K g s)
    (R R0 : K) (x d : Entries K g q) (j : Fin q) :
    batchSum y b.r b.rPrime b.witness R
        ((addEntries x d).rPrime j)
        (fun i => (addEntries x d).witness i j) =
      batchSum y b.r b.rPrime b.witness R0 (x.rPrime j)
        (fun i => x.witness i j) +
      batchRow b.r y * (R - R0) +
      batchRow b.rPrime y * d.rPrime j +
      ∑ i, batchRow (b.witness i) y * d.witness i j := by
  simp only [batchSum, addEntries, mul_add, Finset.sum_add_distrib]
  ring

/-- The two omitted rows differ from the public placeholder reconstruction
by precisely the native Horner and row-weighted hidden sent-column deltas. -/
theorem reconstruct_delta
    (G : Grid K block s n) (r : V2ResponseReplay.Responses K block s nk)
    (ch : V2EvaluationTranscript.Challenges K g l nk kS)
    (b : Batch K g s) (A : Fin g → Fin κ → K)
    (placeholder delta : Entries K g q)
    (ix : Fin q ↪ Fin (n - block))
    (eExt hExt : Fin n → K) (j : Fin q) :
    let base := reconstruct G r ch b A placeholder ix eExt hExt j
    let real := reconstruct G r ch b A (addEntries placeholder delta)
      ix eExt hExt j
    real.1 = base.1 -
      (Fold.linear ch.point * delta.rPrime j +
        ∑ w, rowWeight ch A w * delta.witness w j) ∧
    real.2 = base.2 -
      (batchRow b.r (G.y (G.leaf (ix j))) * (real.1 - base.1) +
        batchRow b.rPrime (G.y (G.leaf (ix j))) * delta.rPrime j +
        ∑ w, batchRow (b.witness w) (G.y (G.leaf (ix j))) *
          delta.witness w j) := by
  dsimp only [reconstruct, Prod.fst, Prod.snd]
  rw [sentSum_add]
  constructor
  · simp only [sentSum]
    ring
  · rw [batchSum_add]
    simp only [batchSum, mul_sub, Finset.sum_add_distrib]
    ring

end GordieHowe.Folding.V2OpeningMixedDelta
