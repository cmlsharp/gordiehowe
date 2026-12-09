-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2ResponseGold2
public import GordieHowe.Applications.MLDSA44.Emulated.System.Source
public import GordieHowe.Applications.MLDSA44.System.Application

@[expose] public section

/-!
# The signed ROM payment's cross-field bit copy

The signed payment uses the emulated ML-DSA source with a GF(2^128) H domain
and a Goldilocks² A domain. `Native.xhOf` and `Native.xaOf` are the exact
`w1Encode`-then-challenge crossing bits grouped into the ROM MAC's 52 chunks
of 128 bits. `BitsAgree` is the conclusion of GH's cross-field MAC lowering.
The theorem below turns it into a single Boolean tape whose two field images
are those actual source cells. It does not replace the MAC proof by a free
copy: a caller must supply the MAC's `BitsAgree` conclusion.
-/

namespace GordieHowe.Folding.V2PaymentCrossing

open GordieHowe

abbrev Source := MLDSA44.Emulated.Source GF2_128 GoldilocksExt2 32

def hBit (a : Source) (c : Fin MLDSA44.Native.Params.Profile.rom.nch)
    (j : Fin MLDSA44.Native.Params.Profile.rom.macWidth) : GF2_128 :=
  MLDSA44.Native.xhOf MLDSA44.Native.Params.Profile.rom a.toSource c j

def aBit (a : Source) (c : Fin MLDSA44.Native.Params.Profile.rom.nch)
    (j : Fin MLDSA44.Native.Params.Profile.rom.macWidth) : GoldilocksExt2 :=
  MLDSA44.Native.xaOf MLDSA44.Native.Params.Profile.rom a.toSource c j

/-- The actual signed-payment H/A crossing has one underlying Boolean tape
exactly when the GH MAC's `BitsAgree` source conclusion holds. -/
theorem bitsAgree_iff_shared (a : Source) :
    BitsAgree (hBit a) (aBit a) ↔
      ∃ tape : Fin MLDSA44.Native.Params.Profile.rom.nch →
          Fin MLDSA44.Native.Params.Profile.rom.macWidth → Bool,
        (∀ c j, hBit a c j = if tape c j then 1 else 0) ∧
        (∀ c j, aBit a c j = if tape c j then 1 else 0) := by
  constructor
  · intro h
    let tape c j := decide (hBit a c j = 1)
    refine ⟨tape, ?_, ?_⟩
    · intro c j
      rcases h.left c j with hz | ho
      · simp [tape, hz]
      · simp [tape, ho]
    · intro c j
      rcases h.right c j with hz | ho
      · have hn : hBit a c j ≠ 1 := fun hh =>
          zero_ne_one (hz.symm.trans ((h.agree c j).mp hh))
        simp [tape, hn, hz]
      · have hh : hBit a c j = 1 := (h.agree c j).mpr ho
        simp [tape, hh, ho]
  · rintro ⟨tape, hh, ha⟩
    refine ⟨?_, ?_, ?_⟩
    · intro c j
      rw [hh c j]
      cases tape c j <;> simp
    · intro c j
      rw [ha c j]
      cases tape c j <;> simp
    · intro c j
      rw [hh c j, ha c j]
      cases tape c j <;> simp

/-- The MAC copy is the same bit at every flattened source position,
including all `w1` bits and both challenge bits per coefficient. -/
theorem flattened_copy (a : Source) (h : BitsAgree (hBit a) (aBit a))
    (t : Fin (MLDSA44.Native.Params.Profile.rom.macWidth *
      MLDSA44.Native.Params.Profile.rom.nch)) :
    MLDSA44.HashCircuit.crossBits a.w1H (MLDSA44.Native.cBitsH a.toSource) t = 1 ↔
      MLDSA44.HashCircuit.crossBits a.w1A
        (MLDSA44.Native.cBitsA a.toSource) t = 1 := by
  exact MLDSA44.Native.cross_agree (P := MLDSA44.Native.Params.Profile.rom) h t

end GordieHowe.Folding.V2PaymentCrossing
