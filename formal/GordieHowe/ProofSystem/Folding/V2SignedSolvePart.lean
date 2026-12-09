-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2OpeningSolvePart
public import GordieHowe.ProofSystem.Folding.V2SignedOpeningPair

@[expose] public section

/-!
# Signed-payment omitted-column circuits

A has 49 requested columns and 29 sent witness rows; H has 34 requested
columns and 53 witness rows. The source circuit binds 98 and 68 equations,
respectively. Its `Bound` inputs use the exact native response grids, alpha
accumulator and batch coefficients, and the two projected E/H outputs.
-/

namespace GordieHowe.Folding.V2SignedSolvePart

open GordieHowe.SPBCS
open GordieHowe.Folding.V2OpeningSolvePart
open GordieHowe.Folding.V2OpeningEquations
open GordieHowe.Folding.V2ResponseReplay
open GordieHowe.Folding.V2EvaluationTranscript

abbrev APort := Port 29 49
abbrev HPort := Port 53 34

noncomputable abbrev aCircuit : QuadraticSystem GoldilocksExt2 APort :=
  circuit (K := GoldilocksExt2) (g := 29) (q := 49)

noncomputable abbrev hCircuit : QuadraticSystem GF2_128 HPort :=
  circuit (K := GF2_128) (g := 53) (q := 34)

theorem a_equation_count : Fintype.card aCircuit.Eq = 98 := by
  simpa using (equation_count (K := GoldilocksExt2) (g := 29) (q := 49))

theorem h_equation_count : Fintype.card hCircuit.Eq = 68 := by
  simpa using (equation_count (K := GF2_128) (g := 53) (q := 34))

noncomputable abbrev aSource := QuadraticLayer.source aCircuit
noncomputable abbrev hSource := QuadraticLayer.source hCircuit

theorem a_sound (r : Responses GoldilocksExt2 512 17 9)
    (ch : Challenges GoldilocksExt2 29 3 9 32)
    (b : Batch GoldilocksExt2 29 17)
    (A : Fin 29 → Fin 463 → GoldilocksExt2)
    (sent : Entries GoldilocksExt2 29 49)
    (ix : Fin 49 ↪ Fin (3584-512))
    (eExt hExt : Fin 3584 → GoldilocksExt2)
    (v : APort → GoldilocksExt2)
    (hb : Bound v V2WalletGrids.aGrid r ch b A sent ix eExt hExt)
    (hv : aSource.Satisfied (QuadraticLayer.input v)) :
    ∀ j, (v (.r j), v (.fstar j)) =
      reconstruct V2WalletGrids.aGrid r ch b A sent ix eExt hExt j :=
  source_sound V2WalletGrids.aGrid r ch b A sent ix eExt hExt v hb hv

theorem h_sound (r : Responses GF2_128 653 29 10)
    (ch : Challenges GF2_128 53 11 10 32)
    (b : Batch GF2_128 53 29)
    (A : Fin 53 → Fin 619 → GF2_128)
    (sent : Entries GF2_128 53 34)
    (ix : Fin 34 ↪ Fin (9795-653))
    (eExt hExt : Fin 9795 → GF2_128)
    (v : HPort → GF2_128)
    (hb : Bound v V2WalletGrids.hGrid r ch b A sent ix eExt hExt)
    (hv : hSource.Satisfied (QuadraticLayer.input v)) :
    ∀ j, (v (.r j), v (.fstar j)) =
      reconstruct V2WalletGrids.hGrid r ch b A sent ix eExt hExt j :=
  source_sound V2WalletGrids.hGrid r ch b A sent ix eExt hExt v hb hv

/-- The entire A column in the native leaf hash is determined, including
both omitted rows and all sent rows in their specified order. -/
theorem a_column (r : Responses GoldilocksExt2 512 17 9)
    (ch : Challenges GoldilocksExt2 29 3 9 32)
    (b : Batch GoldilocksExt2 29 17)
    (A : Fin 29 → Fin 463 → GoldilocksExt2)
    (sent : Entries GoldilocksExt2 29 49)
    (ix : Fin 49 ↪ Fin (3584-512))
    (eExt hExt : Fin 3584 → GoldilocksExt2)
    (v : APort → GoldilocksExt2)
    (hb : Bound v V2WalletGrids.aGrid r ch b A sent ix eExt hExt)
    (hv : aSource.Satisfied (QuadraticLayer.input v)) (j : Fin 49) :
    column (v (.r j), v (.fstar j)) sent j =
      column (reconstruct V2WalletGrids.aGrid r ch b A sent ix eExt hExt j) sent j := by
  rw [a_sound r ch b A sent ix eExt hExt v hb hv j]

theorem h_column (r : Responses GF2_128 653 29 10)
    (ch : Challenges GF2_128 53 11 10 32)
    (b : Batch GF2_128 53 29)
    (A : Fin 53 → Fin 619 → GF2_128)
    (sent : Entries GF2_128 53 34)
    (ix : Fin 34 ↪ Fin (9795-653))
    (eExt hExt : Fin 9795 → GF2_128)
    (v : HPort → GF2_128)
    (hb : Bound v V2WalletGrids.hGrid r ch b A sent ix eExt hExt)
    (hv : hSource.Satisfied (QuadraticLayer.input v)) (j : Fin 34) :
    column (v (.r j), v (.fstar j)) sent j =
      column (reconstruct V2WalletGrids.hGrid r ch b A sent ix eExt hExt j) sent j := by
  rw [h_sound r ch b A sent ix eExt hExt v hb hv j]

theorem a_complete (r : Responses GoldilocksExt2 512 17 9)
    (ch : Challenges GoldilocksExt2 29 3 9 32)
    (b : Batch GoldilocksExt2 29 17)
    (A : Fin 29 → Fin 463 → GoldilocksExt2)
    (sent : Entries GoldilocksExt2 29 49)
    (ix : Fin 49 ↪ Fin (3584-512))
    (eExt hExt : Fin 3584 → GoldilocksExt2) :
    aSource.Satisfied (QuadraticLayer.input
      (witness V2WalletGrids.aGrid r ch b A sent ix eExt hExt)) :=
  (QuadraticLayer.satisfied_iff aCircuit _).mpr
    (complete V2WalletGrids.aGrid r ch b A sent ix eExt hExt)

theorem h_complete (r : Responses GF2_128 653 29 10)
    (ch : Challenges GF2_128 53 11 10 32)
    (b : Batch GF2_128 53 29)
    (A : Fin 53 → Fin 619 → GF2_128)
    (sent : Entries GF2_128 53 34)
    (ix : Fin 34 ↪ Fin (9795-653))
    (eExt hExt : Fin 9795 → GF2_128) :
    hSource.Satisfied (QuadraticLayer.input
      (witness V2WalletGrids.hGrid r ch b A sent ix eExt hExt)) :=
  (QuadraticLayer.satisfied_iff hCircuit _).mpr
    (complete V2WalletGrids.hGrid r ch b A sent ix eExt hExt)

abbrev AInput := V2OpeningReplay.Input GoldilocksExt2
  (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.aOuter V2WalletWireSigned.aLayout)
  29 3 463 3584 32

abbrev HInput := V2OpeningReplay.Input GF2_128
  (V2WalletWireOuter.componentLayout 16 V2WalletWireSigned.hOuter V2WalletWireSigned.hLayout)
  53 11 619 9795 32

/-- A successful native parse supplies the same sent rows, ordered nonce
bytes, response, batch, point and indices used by the actual Merkle leaves.
The port circuit's reconstructed R/f-star therefore has identical leaf bytes. -/
theorem a_packet_leaves {cap : ℕ} (I : AInput)
    (sent : Entries GoldilocksExt2 29 49)
    (_hsent : V2AuthenticatedOpening.sentRows (q := 49) 29 I.packet.columns = some sent)
    (eExt hExt : Fin 3584 → GoldilocksExt2) (v : APort → GoldilocksExt2)
    (hb : Bound v V2WalletGrids.aGrid I.packet.responses I.challenges I.prior.batch
      (I.prior.accumulate (fun j => I.challenges.gammaAlpha (Fin.natAdd 29 j)))
      sent I.ix eExt hExt)
    (hv : aSource.Satisfied (QuadraticLayer.input v)) :
    (List.ofFn fun j : Fin 49 => V2AuthenticatedOpening.leaf (cap := cap)
      Codec.FieldBytes.goldilocksExt2
      ((Codec.chunks 49 V2WalletWireSigned.aLayout.saltBytes I.packet.nonces) j)
      (v (.r j), v (.fstar j)) sent j) =
      V2AuthenticatedOpening.leaves (cap := cap) Codec.FieldBytes.goldilocksExt2
        I.packet V2WalletGrids.aGrid I.challenges I.prior.batch
        (I.prior.accumulate (fun j => I.challenges.gammaAlpha (Fin.natAdd 29 j)))
        sent I.ix eExt hExt := by
  unfold V2AuthenticatedOpening.leaves
  apply congrArg List.ofFn
  funext j
  exact congrArg (fun rf => V2AuthenticatedOpening.leaf (cap := cap)
    Codec.FieldBytes.goldilocksExt2
    ((Codec.chunks 49 V2WalletWireSigned.aLayout.saltBytes I.packet.nonces) j)
    rf sent j) (a_sound I.packet.responses I.challenges I.prior.batch
    (I.prior.accumulate (fun j => I.challenges.gammaAlpha (Fin.natAdd 29 j)))
    sent I.ix eExt hExt v hb hv j)

theorem h_packet_leaves {cap : ℕ} (I : HInput)
    (sent : Entries GF2_128 53 34)
    (_hsent : V2AuthenticatedOpening.sentRows (q := 34) 53 I.packet.columns = some sent)
    (eExt hExt : Fin 9795 → GF2_128) (v : HPort → GF2_128)
    (hb : Bound v V2WalletGrids.hGrid I.packet.responses I.challenges I.prior.batch
      (I.prior.accumulate (fun j => I.challenges.gammaAlpha (Fin.natAdd 53 j)))
      sent I.ix eExt hExt)
    (hv : hSource.Satisfied (QuadraticLayer.input v)) :
    (List.ofFn fun j : Fin 34 => V2AuthenticatedOpening.leaf (cap := cap)
      Codec.FieldBytes.gf2_128
      ((Codec.chunks 34 V2WalletWireSigned.hLayout.saltBytes I.packet.nonces) j)
      (v (.r j), v (.fstar j)) sent j) =
      V2AuthenticatedOpening.leaves (cap := cap) Codec.FieldBytes.gf2_128
        I.packet V2WalletGrids.hGrid I.challenges I.prior.batch
        (I.prior.accumulate (fun j => I.challenges.gammaAlpha (Fin.natAdd 53 j)))
        sent I.ix eExt hExt := by
  unfold V2AuthenticatedOpening.leaves
  apply congrArg List.ofFn
  funext j
  exact congrArg (fun rf => V2AuthenticatedOpening.leaf (cap := cap)
    Codec.FieldBytes.gf2_128
    ((Codec.chunks 34 V2WalletWireSigned.hLayout.saltBytes I.packet.nonces) j)
    rf sent j) (h_sound I.packet.responses I.challenges I.prior.batch
    (I.prior.accumulate (fun j => I.challenges.gammaAlpha (Fin.natAdd 53 j)))
    sent I.ix eExt hExt v hb hv j)

end GordieHowe.Folding.V2SignedSolvePart
