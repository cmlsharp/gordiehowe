-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWire
public import GordieHowe.SPBCS.Format.FieldCodecs

@[expose] public section

/-!
# Native column subfield decoders

Goldilocks quadratic columns encode their prime-subfield coefficient as a
canonical 64-bit little-endian residue. Binary columns encode coordinates
in the native `beta_` basis, supplied by the initialized C++ field. The
binary constructor below consumes those basis vectors explicitly; proving
the C++ initialization yields a particular Lean vector is a separate task.
-/

namespace GordieHowe.Folding.V2WalletWireFields

open GordieHowe GordieHowe.SPBCS
open GordieHowe.Folding.V2WalletWire

/-- Eight bytes as a little-endian unsigned integer. -/
def word64 (b : Fin 8 → Byte) : ℕ :=
  ∑ i : Fin 8, (b i).val * 256 ^ i.val

/-- The exact `Fp64G2::of_bytes_subfield` residue test and embedding. -/
def goldilocks2 : SubfieldReader GoldilocksExt2 8 where
  decode b :=
    if h : word64 b < pGold then
      some (goldilocksExt2Coords.symm
        (fun i => if i.val = 0 then (word64 b : ZMod pGold) else 0))
    else none
  contains x := decide (goldilocksExt2Coords x 1 = 0)
  decode_contains b x h := by
    dsimp at h
    split_ifs at h with hb
    obtain rfl := Option.some.inj h
    simp [Equiv.apply_symm_apply]

/-- The native binary field's `of_scalar` map from packed subfield bits to
the binary field, parameterized by the initialized `beta_` basis. -/
def binaryEmbed {K : Type} [AddCommMonoid K] {sb : ℕ}
    (beta : Fin (8 * sb) → K) (b : Fin sb → Byte) : K :=
  ∑ i : Fin (8 * sb), if Nat.testBit (b ⟨i.val / 8, by omega⟩).val (i.val % 8)
    then beta i else 0

/-- The binary reader with its native basis; `contains` tests exactly the
image of the `of_scalar` map, so a full-width encoding of any such value is
rejected in canonical mode. -/
def binaryReader {K : Type} [AddCommMonoid K] [DecidableEq K]
    {sb : ℕ} (beta : Fin (8 * sb) → K) : SubfieldReader K sb where
  decode b := some (binaryEmbed beta b)
  contains x := decide (∃ b : Fin sb → Byte, binaryEmbed beta b = x)
  decode_contains b x h := by
    have heq := Option.some.inj h
    exact decide_eq_true (show ∃ b' : Fin sb → Byte, binaryEmbed beta b' = x from
      ⟨b, heq⟩)

def gf2_128 (sb : ℕ) (beta : Fin (8 * sb) → GF2_128) :
    SubfieldReader GF2_128 sb := binaryReader beta

def gf2_256 (sb : ℕ) (beta : Fin (8 * sb) → GF2_256) :
    SubfieldReader GF2_256 sb := binaryReader beta

/-- A zero prime-subfield coordinate is a valid canonical opening. -/
example : (goldilocks2.decode (fun _ => 0)).isSome = true := by decide

/-- The Goldilocks modulus itself is rejected as a noncanonical residue. -/
example : goldilocks2.decode (![1, 0, 0, 0, 255, 255, 255, 255]) = none := by
  decide

/-- A canonical first empty full-field run followed by one subfield value. -/
example : (readRuns Codec.FieldBytes.goldilocksExt2 goldilocks2 2 2 1
    false true 0
    ((List.replicate 4 0) ++ [1, 0, 0, 0] ++ List.replicate 8 0)).isSome = true := by
  decide

/-- A later empty run is forbidden unless the preceding run reached the cap. -/
example : readRuns Codec.FieldBytes.goldilocksExt2 goldilocks2 2 2 1
    false false 0 [0, 0, 0, 0] = none := by
  decide

end GordieHowe.Folding.V2WalletWireFields
