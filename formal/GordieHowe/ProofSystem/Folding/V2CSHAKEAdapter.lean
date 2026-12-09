-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletHash
public import GordieHowe.Applications.Keccak.Gadgets.WordAbsorb

@[expose] public section

/-! The wallet's cSHAKE domain in the existing checked Keccak sponge. -/

namespace GordieHowe.Folding.V2CSHAKEAdapter

open GordieHowe.QROM
open V2WalletHash
open GordieHowe GordieHowe.Shake256

def spec : SpongeSpec := ⟨136, 0x04, by decide, by decide, by decide, by decide⟩

theorem payload_length_32 (key : Digest 32) (salt : FiatShamirSalt 32) :
    (V2WalletHash.payload key salt).length = 200 := by
  simp [V2WalletHash.payload, V2WalletHash.customization_length]

/-- Canonical field-bit input tape for the wallet's complete customization,
key, and salt payload. The Keccak word-absorb relation can share these cells
with the projected verifier transcript. -/
def payloadInput {K : Type} [Field K] {saltBytes : ℕ}
    (key : Digest 32) (salt : FiatShamirSalt saltBytes) :
    Fin (V2WalletHash.payload key salt).length → GordieHowe.BitWires K 8 :=
  fun i j => GordieHowe.Bits.constBit
    ((V2WalletHash.payload key salt)[i.val]'i.isLt).toNat j.val

theorem payloadInput_bool {K : Type} [Field K] [DecidableEq K]
    {saltBytes : ℕ} (key : Digest 32) (salt : FiatShamirSalt saltBytes)
    (i : Fin (V2WalletHash.payload key salt).length) :
    GordieHowe.Bits.AllBool (payloadInput (K := K) key salt i) := by
  intro j
  exact GordieHowe.Bits.constBit_bool _ _

theorem payloadInput_bytes {K : Type} [Field K] [DecidableEq K]
    {saltBytes : ℕ} (key : Digest 32) (salt : FiatShamirSalt saltBytes) :
    GordieHowe.Shake256.inputBytes (payloadInput (K := K) key salt) =
      (V2WalletHash.payload key salt).map UInt8.toNat := by
  have hpoint (i : Fin (V2WalletHash.payload key salt).length) :
      GordieHowe.Bits.natOfBits (payloadInput (K := K) key salt i) =
        ((V2WalletHash.payload key salt)[i.val]'i.isLt).toNat := by
    change GordieHowe.Bits.natOfBits
      (fun j : Fin 8 => GordieHowe.Bits.constBit (K := K)
        ((V2WalletHash.payload key salt)[i.val]'i.isLt).toNat j.val) = _
    rw [GordieHowe.Bits.natOfBits_constBit]
    exact Nat.mod_eq_of_lt (UInt8.toNat_lt _)
  unfold GordieHowe.Shake256.inputBytes
  simp only [hpoint]
  exact List.ofFn_getElem_eq_map _ _

theorem fsXof_spec {saltBytes m : ℕ} (key : Digest 32)
    (salt : FiatShamirSalt saltBytes) (i : Fin m) :
    (V2WalletHash.fsXof (m := m) key salt i).val =
      xofFin spec.xof ((V2WalletHash.payload key salt).map UInt8.toNat) m i := by
  unfold V2WalletHash.fsXof
  rw [show spec.xof = spongeXof 136 0x04 by rfl]
  rw [xofFin_spongeXof_eq_getElem! (by decide)]
  simp only [keccakSponge]
  simp [List.map_map, Function.comp_def]
  rw [ByteArray.getElem_eq_getElem_data]

/-- The existing checked Keccak word-absorb relation, instantiated at the
wallet's cSHAKE suffix and exact customization/payload bytes. Its squeezed
output cells equal the native wallet XOF stream. -/
theorem wordAbsorb_fsXof {np aux len outLen saltBytes : ℕ}
    {K : Type} [Field K] [DecidableEq K] [CharP K 2]
    {B : GordieHowe.PackedClaim.PackedBasis K 4}
    {sh : GordieHowe.KeccakBatch.Shape np aux}
    {c : GordieHowe.KeccakSponge.Call spec sh len outLen}
    {hook outWord : Fin np → Fin 5 → Fin 5 → Fin 4 → K}
    {input : Fin len → GordieHowe.BitWires K 8}
    {start fin : Fin np → GordieHowe.Keccak.State K}
    (key : Digest 32) (salt : FiatShamirSalt saltBytes)
    (hpayload : GordieHowe.Shake256.inputBytes input =
      (V2WalletHash.payload key salt).map UInt8.toNat)
    (hH : GordieHowe.KeccakBatch.Holds sh start fin)
    (hstart : ∀ p x y, GordieHowe.Bits.AllBool (start p x y))
    (hdec : ∀ p x y z, start p x y z =
      GordieHowe.PackedClaim.decode B (hook p x y (GordieHowe.KeccakTrace.zChunk z))
        (GordieHowe.KeccakTrace.zBit z))
    (hfin : ∀ p x y z, fin p x y z =
      GordieHowe.PackedClaim.decode B (outWord p x y (GordieHowe.KeccakTrace.zChunk z))
        (GordieHowe.KeccakTrace.zBit z))
    (hin : ∀ i, GordieHowe.Bits.AllBool (input i))
    (habsorb : GordieHowe.KeccakSponge.WordAbsorb B c hook outWord input)
    (o : Fin outLen) :
    GordieHowe.Bits.natOfBits
      (GordieHowe.Shake256.squeezeOut (sp := spec) (fun k => fin (c.perm k)) o) =
      (V2WalletHash.fsXof (m := outLen) key salt o).val := by
  have hs := GordieHowe.KeccakSponge.wordAbsorb_sound
    (B := B) (sp := spec) (sh := sh) (c := c) (hook := hook) (outWord := outWord)
    (input := input) hH hstart hdec hfin hin habsorb o
  rw [hpayload] at hs
  rw [fsXof_spec]
  exact hs

end GordieHowe.Folding.V2CSHAKEAdapter
