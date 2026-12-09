-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.Transcript.FieldReaders
public import GordieHowe.ProofSystem.Folding.V2SignedBatchPin

@[expose] public section

/-!
# Native GF(2^256) four-limb byte codec

The native `GF2_256::of_bytes_field` calls `N1::of_bytes`, which reads four
successive little-endian `uint64_t` limbs. The inverse calls `N1::to_bytes`.
The existing `bytesEquiv 32` and `gf2_256Coords` are the executable formal
codec: bit `8 * (8 * limb + byte) + bit` is polynomial coefficient of that
degree. These lemmas factor its byte array into the native four limbs and
check both round trips without appealing to an external fixture.
-/

namespace GordieHowe.Folding.V2SignedBatchCodec

open GordieHowe GordieHowe.QROM GordieHowe.SPBCS

def bytesOfLimbs (limbs : Fin 4 → Fin 8 → Byte) : Fin 32 → Byte :=
  fun i => limbs ⟨i.val / 8, by have := i.isLt; omega⟩
    ⟨i.val % 8, Nat.mod_lt _ (by omega)⟩

def limbsOfBytes (bytes : Fin 32 → Byte) : Fin 4 → Fin 8 → Byte :=
  fun limb i => bytes ⟨8 * limb.val + i.val, by
    have := limb.isLt
    have := i.isLt
    omega⟩

theorem bytesOfLimbs_limbsOfBytes (bytes : Fin 32 → Byte) :
    bytesOfLimbs (limbsOfBytes bytes) = bytes := by
  funext i
  change bytes ⟨8 * (i.val / 8) + i.val % 8, by omega⟩ = bytes i
  have hi : 8 * (i.val / 8) + i.val % 8 = i.val := by omega
  simpa only [hi]

theorem limbsOfBytes_bytesOfLimbs (limbs : Fin 4 → Fin 8 → Byte) :
    limbsOfBytes (bytesOfLimbs limbs) = limbs := by
  funext limb i
  change limbs ⟨(8 * limb.val + i.val) / 8, by omega⟩
      ⟨(8 * limb.val + i.val) % 8, by omega⟩ = limbs limb i
  have hdiv : (8 * limb.val + i.val) / 8 = limb.val := by
    have := i.isLt
    omega
  have hmod : (8 * limb.val + i.val) % 8 = i.val := by
    have := i.isLt
    omega
  have hl : (⟨(8 * limb.val + i.val) / 8, by omega⟩ : Fin 4) = limb :=
    Fin.ext hdiv
  have hi : (⟨(8 * limb.val + i.val) % 8, by omega⟩ : Fin 8) = i :=
    Fin.ext hmod
  rw [hl, hi]

/-- The repository's executable little-endian 32-byte field codec. -/
def nativeCodec : (Fin 32 → Byte) ≃ GF2_256 :=
  (bytesEquiv 32).trans gf2_256Coords.symm

theorem coords_val (x : GF2_256) (j : Fin 256) :
    (gf2_256Coords x j).val = x.toNat / 2 ^ j.val % 2 := rfl

theorem bytesEquiv_val (bytes : Fin 32 → Byte) (j : Fin 256) :
    ((bytesEquiv 32 bytes) j).val =
      (bytes ⟨j.val / 8, by have := j.isLt; omega⟩).val /
        2 ^ (j.val % 8) % 2 := rfl

theorem nativeCodec_bit (bytes : Fin 32 → Byte) (j : Fin 256) :
    gf2_256Unpack (nativeCodec bytes) j =
      (BitVec.ofFin (w := 8)
        (bytes ⟨j.val / 8, by have := j.isLt; omega⟩)).getLsbD (j.val % 8) := by
  have hc : gf2_256Coords (nativeCodec bytes) = bytesEquiv 32 bytes := by
    exact Equiv.apply_symm_apply gf2_256Coords (bytesEquiv 32 bytes)
  have hv := congrArg Fin.val (congrFun hc j)
  change (nativeCodec bytes).toNat / 2 ^ j.val % 2 =
      (bytes ⟨j.val / 8, by have := j.isLt; omega⟩).val /
        2 ^ (j.val % 8) % 2 at hv
  change (nativeCodec bytes).toNat.testBit j.val =
      (bytes ⟨j.val / 8, by have := j.isLt; omega⟩).val.testBit (j.val % 8)
  simp only [Nat.testBit_eq_decide_div_mod_eq]
  exact congrArg (fun x : ℕ => decide (x = 1)) hv

/-- The field literal in each 32-byte `pin_bytes` row is exactly the
repository's executable `GF2_256` byte codec. This closes the formal
equivalence between the polynomial-basis sum and the native four-limb
little-endian byte order. -/
theorem literal_eq_nativeCodec (bytes : Fin 32 → Byte) :
    V2SignedBatchPin.literal 32 (by decide) bytes = nativeCodec bytes := by
  calc
    V2SignedBatchPin.literal 32 (by decide) bytes =
        ∑ j : Fin 256,
          if gf2_256Unpack (nativeCodec bytes) j then gf2_256E j else 0 := by
            apply Finset.sum_congr rfl
            intro j _
            have hj : j.val < 8 * 32 := by have := j.isLt; omega
            simp only [V2SignedBatchPin.literal, V2SignedBatchPin.expectedBit,
              dif_pos hj]
            rw [nativeCodec_bit]
    _ = nativeCodec bytes := gf2_256_pack_unpack _

/-- `pin_bytes` zero-fills the unused tail of its final 32-byte field
literal. This is the same canonical 32-byte codec used for a full chunk. -/
def paddedBytes (n : ℕ) (hn : n ≤ 32)
    (bytes : Fin n → Byte) (i : Fin 32) : Byte :=
  if h : i.val < n then bytes ⟨i.val, h⟩ else 0

theorem literal_eq_padded_nativeCodec (n : ℕ) (hn : n ≤ 32)
    (bytes : Fin n → Byte) :
    V2SignedBatchPin.literal n hn bytes =
      nativeCodec (paddedBytes n hn bytes) := by
  have hbit (j : Fin 256) :
      V2SignedBatchPin.expectedBit n hn bytes j =
        gf2_256Unpack (nativeCodec (paddedBytes n hn bytes)) j := by
    rw [nativeCodec_bit]
    by_cases hj : j.val < 8 * n
    · have hi : j.val / 8 < n := by omega
      simp only [V2SignedBatchPin.expectedBit, dif_pos hj,
        paddedBytes, dif_pos hi]
    · have hi : ¬ j.val / 8 < n := by omega
      simp [V2SignedBatchPin.expectedBit, paddedBytes, hj, hi]
  calc
    V2SignedBatchPin.literal n hn bytes =
        ∑ j : Fin 256,
          if gf2_256Unpack (nativeCodec (paddedBytes n hn bytes)) j
          then gf2_256E j else 0 := by
            unfold V2SignedBatchPin.literal
            apply Finset.sum_congr rfl
            intro j _
            rw [hbit]
    _ = nativeCodec (paddedBytes n hn bytes) := gf2_256_pack_unpack _

def fieldOfLimbs (limbs : Fin 4 → Fin 8 → Byte) : GF2_256 :=
  nativeCodec (bytesOfLimbs limbs)

def limbsOfField (x : GF2_256) : Fin 4 → Fin 8 → Byte :=
  limbsOfBytes (nativeCodec.symm x)

theorem limbsOfField_fieldOfLimbs (limbs : Fin 4 → Fin 8 → Byte) :
    limbsOfField (fieldOfLimbs limbs) = limbs := by
  simp only [limbsOfField, fieldOfLimbs, nativeCodec.symm_apply_apply,
    limbsOfBytes_bytesOfLimbs]

theorem fieldOfLimbs_limbsOfField (x : GF2_256) :
    fieldOfLimbs (limbsOfField x) = x := by
  simp only [fieldOfLimbs, limbsOfField, bytesOfLimbs_limbsOfBytes,
    nativeCodec.apply_symm_apply]

end GordieHowe.Folding.V2SignedBatchCodec
