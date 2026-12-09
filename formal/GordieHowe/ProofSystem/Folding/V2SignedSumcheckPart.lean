-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2OpeningSumcheckPart
public import GordieHowe.ProofSystem.Folding.V2SignedOpeningPair
public import GordieHowe.ProofSystem.Folding.QuadraticLayer

@[expose] public section

/-!
# The two native signed-payment sumcheck circuits

The A circuit reads nine encoded round pairs and E positions 49 through
511. The H circuit reads ten pairs and E positions 34 through 652. Both
circuits require the externally derived equality weights, transcript values,
and physical response ports through `Bound`.
-/

namespace GordieHowe.Folding.V2SignedSumcheckPart

open V2OpeningSumcheckPart V2OpeningEquations V2ResponseReplay V2EvaluationTranscript

abbrev APort := Port 9 3 463
abbrev HPort := Port 10 11 619

noncomputable abbrev aCircuit : QuadraticSystem GoldilocksExt2 APort :=
  circuit (K := GoldilocksExt2) (nk := 9) (l := 3) (κ := 463)

noncomputable abbrev hCircuit : QuadraticSystem GF2_128 HPort :=
  circuit (K := GF2_128) (nk := 10) (l := 11) (κ := 619)

theorem a_layout : V2WalletWireSigned.aLayout.block = 512 ∧
    V2WalletWireSigned.aLayout.nk = 9 ∧ 49 + 463 = 512 := by decide

theorem h_layout : V2WalletWireSigned.hLayout.block = 653 ∧
    V2WalletWireSigned.hLayout.nk = 10 ∧ 34 + 619 = 653 := by decide

theorem a_equation_count : Fintype.card aCircuit.Eq = 21 := by decide
theorem h_equation_count : Fintype.card hCircuit.Eq = 23 := by decide

noncomputable abbrev aSource := QuadraticLayer.source aCircuit
noncomputable abbrev hSource := QuadraticLayer.source hCircuit

theorem a_sound (r : Responses GoldilocksExt2 512 17 9)
    (ch : Challenges GoldilocksExt2 29 3 9 32) (target : Fin 3 → GoldilocksExt2)
    (v : APort → GoldilocksExt2)
    (hb : Bound (by decide : 49 + 463 ≤ 512) v r ch target)
    (hv : aCircuit.Holds v) :
    sumcheckAccepts 49 (by decide : 49 + 463 ≤ 512) r ch target :=
  sound (by decide) r ch target v hb hv

theorem h_sound (r : Responses GF2_128 653 29 10)
    (ch : Challenges GF2_128 53 11 10 32) (target : Fin 11 → GF2_128)
    (v : HPort → GF2_128)
    (hb : Bound (by decide : 34 + 619 ≤ 653) v r ch target)
    (hv : hCircuit.Holds v) :
    sumcheckAccepts 34 (by decide : 34 + 619 ≤ 653) r ch target :=
  sound (by decide) r ch target v hb hv

theorem a_complete (r : Responses GoldilocksExt2 512 17 9)
    (ch : Challenges GoldilocksExt2 29 3 9 32) (target : Fin 3 → GoldilocksExt2)
    (ha : sumcheckAccepts 49 (by decide : 49 + 463 ≤ 512) r ch target) :
    aCircuit.Holds (witness (by decide : 49 + 463 ≤ 512) r ch target) :=
  complete (by decide) r ch target ha

theorem h_complete (r : Responses GF2_128 653 29 10)
    (ch : Challenges GF2_128 53 11 10 32) (target : Fin 11 → GF2_128)
    (ha : sumcheckAccepts 34 (by decide : 34 + 619 ≤ 653) r ch target) :
    hCircuit.Holds (witness (by decide : 34 + 619 ≤ 653) r ch target) :=
  complete (by decide) r ch target ha

/-- The source layer checks the 21 A equations with the verifier's public
constant-one input and padding. -/
theorem a_source_sound (r : Responses GoldilocksExt2 512 17 9)
    (ch : Challenges GoldilocksExt2 29 3 9 32) (target : Fin 3 → GoldilocksExt2)
    (v : APort → GoldilocksExt2)
    (hb : Bound (by decide : 49 + 463 ≤ 512) v r ch target)
    (hv : aSource.Satisfied (QuadraticLayer.input v)) :
    sumcheckAccepts 49 (by decide : 49 + 463 ≤ 512) r ch target :=
  a_sound r ch target v hb ((QuadraticLayer.satisfied_iff aCircuit v).mp hv)

theorem h_source_sound (r : Responses GF2_128 653 29 10)
    (ch : Challenges GF2_128 53 11 10 32) (target : Fin 11 → GF2_128)
    (v : HPort → GF2_128)
    (hb : Bound (by decide : 34 + 619 ≤ 653) v r ch target)
    (hv : hSource.Satisfied (QuadraticLayer.input v)) :
    sumcheckAccepts 34 (by decide : 34 + 619 ≤ 653) r ch target :=
  h_sound r ch target v hb ((QuadraticLayer.satisfied_iff hCircuit v).mp hv)

theorem a_source_complete (r : Responses GoldilocksExt2 512 17 9)
    (ch : Challenges GoldilocksExt2 29 3 9 32) (target : Fin 3 → GoldilocksExt2)
    (ha : sumcheckAccepts 49 (by decide : 49 + 463 ≤ 512) r ch target) :
    aSource.Satisfied
      (QuadraticLayer.input (witness (by decide : 49 + 463 ≤ 512) r ch target)) :=
  (QuadraticLayer.satisfied_iff aCircuit _).mpr (a_complete r ch target ha)

theorem h_source_complete (r : Responses GF2_128 653 29 10)
    (ch : Challenges GF2_128 53 11 10 32) (target : Fin 11 → GF2_128)
    (ha : sumcheckAccepts 34 (by decide : 34 + 619 ≤ 653) r ch target) :
    hSource.Satisfied
      (QuadraticLayer.input (witness (by decide : 34 + 619 ≤ 653) r ch target)) :=
  (QuadraticLayer.satisfied_iff hCircuit _).mpr (h_complete r ch target ha)

end GordieHowe.Folding.V2SignedSumcheckPart
