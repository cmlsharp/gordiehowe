-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedBatchDigest
public import GordieHowe.ProofSystem.Folding.V2OpeningSolveNative
public import GordieHowe.ProofSystem.Folding.V2SignedHLinear

@[expose] public section

/-!
# Digest-derived signed omitted-column weights

An actual successful public digest draw returns the same row-major batch
coefficients consumed by the native opening circuit. These two theorems
spell out R and f-star from the emitted A/H coefficient arrays, without a
separate H-at-query or coefficient witness.
-/

namespace GordieHowe.Folding.V2SignedBatchSolve

open GordieHowe.Folding.V2SignedBatchDigest
open GordieHowe.Folding.V2OpeningSolveNative
open GordieHowe.Folding.V2OpeningSolveHLinear
open GordieHowe.Folding.V2OpeningSolvePart
open GordieHowe.Folding.V2OpeningHLinear
open GordieHowe.Folding.V2OpeningEquations
open GordieHowe.Folding.V2SignedOpeningPair
open GordieHowe.Folding.V2ResponseReplay
open GordieHowe.Folding.V2EvaluationTranscript

theorem a_emitted (seed : GordieHowe.QROM.FiatShamirSalt 32)
    (digest : GordieHowe.QROM.Digest 32) (u : Fin 558 → GoldilocksExt2)
    (hraw : aRaw seed digest = some u)
    (b : Batch GoldilocksExt2 29 17)
    (hbatch : aBatch seed digest = some b)
    (r : Responses GoldilocksExt2 512 17 9)
    (ch : Challenges GoldilocksExt2 29 3 9 32)
    (A : Fin 29 → Fin 463 → GoldilocksExt2)
    (sent : Entries GoldilocksExt2 29 49)
    (ix : Fin 49 ↪ Fin (3584-512))
    (eExt hExt : Fin 3584 → GoldilocksExt2)
    (v : V2SignedSolvePart.APort → GoldilocksExt2)
    (hb : BaseBound v V2WalletGrids.aGrid ch b A sent ix eExt)
    (hv : V2SignedSolvePart.aSource.Satisfied (QuadraticLayer.input
      (linearized V2WalletGrids.aGrid r hExt ix v))) :
    ∀ j : Fin 49,
      let pos := V2WalletGrids.aGrid.leaf (ix j)
      let y := V2WalletGrids.aGrid.y pos
      v (.r j) = eExt pos - sentSum ch A sent.rPrime sent.witness j ∧
      v (.fstar j) = (form V2WalletGrids.aGrid pos).eval
          (assignment V2WalletGrids.aGrid r hExt) -
        (V2OpeningBatchHorner.horner 18 (fun k => u (rowIndex (g := 29) 0 k)) y * v (.r j) +
          V2OpeningBatchHorner.horner 18 (fun k => u (rowIndex (g := 29) ⟨1, by decide⟩ k)) y *
            sent.rPrime j +
          ∑ w : Fin 29, V2OpeningBatchHorner.horner 18
            (fun k => u (rowIndex (Fin.natAdd 2 w) k)) y * sent.witness w j) := by
  have hmatch : b = batchOf u := Option.some.inj
    (hbatch.symm.trans (aBatch_of_raw seed digest u hraw))
  subst b
  exact emitted_solution V2WalletGrids.aGrid r ch u A sent ix eExt hExt v hb hv

theorem h_emitted (seed : GordieHowe.QROM.FiatShamirSalt 32)
    (digest : GordieHowe.QROM.Digest 32) (u : Fin 1650 → GF2_128)
    (hraw : hRaw seed digest = some u)
    (b : Batch GF2_128 53 29)
    (hbatch : hBatch seed digest = some b)
    (r : Responses GF2_128 653 29 10)
    (ch : Challenges GF2_128 53 11 10 32)
    (A : Fin 53 → Fin 619 → GF2_128)
    (sent : Entries GF2_128 53 34)
    (ix : Fin 34 ↪ Fin (9795-653))
    (eExt hExt : Fin 9795 → GF2_128)
    (v : V2SignedSolvePart.HPort → GF2_128)
    (hb : BaseBound v V2WalletGrids.hGrid ch b A sent ix eExt)
    (hv : V2SignedSolvePart.hSource.Satisfied (QuadraticLayer.input
      (linearized V2WalletGrids.hGrid r hExt ix v))) :
    ∀ j : Fin 34,
      let pos := V2WalletGrids.hGrid.leaf (ix j)
      let y := V2WalletGrids.hGrid.y pos
      v (.r j) = eExt pos - sentSum ch A sent.rPrime sent.witness j ∧
      v (.fstar j) = (form V2WalletGrids.hGrid pos).eval
          (assignment V2WalletGrids.hGrid r hExt) -
        (V2OpeningBatchHorner.horner 30 (fun k => u (rowIndex (g := 53) 0 k)) y * v (.r j) +
          V2OpeningBatchHorner.horner 30 (fun k => u (rowIndex (g := 53) ⟨1, by decide⟩ k)) y *
            sent.rPrime j +
          ∑ w : Fin 53, V2OpeningBatchHorner.horner 30
            (fun k => u (rowIndex (Fin.natAdd 2 w) k)) y * sent.witness w j) := by
  have hmatch : b = batchOf u := Option.some.inj
    (hbatch.symm.trans (hBatch_of_raw seed digest u hraw))
  subst b
  exact emitted_solution V2WalletGrids.hGrid r ch u A sent ix eExt hExt v hb hv

end GordieHowe.Folding.V2SignedBatchSolve
