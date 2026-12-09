-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2ResponseCells
public import GordieHowe.Foundations.Fields.GoldilocksCoords
public import GordieHowe.Foundations.Fields.Counter

@[expose] public section

/-!
# Canonical Goldilocks² response field packing

The signed V2 ROM payment's odd-field verifier uses the native
`FieldBytes.goldilocksExt2` codec: two canonical residues below `pGold`,
each written in eight little-endian bytes. The public basis below reconstructs
the exact extension element from those 128 byte bits. Its coordinates are
separate; reducing the whole 128-bit integer modulo `pGold` would be wrong.
-/

namespace GordieHowe.Folding.V2ResponseGold2

open GordieHowe GordieHowe.Folding.V2ResponseCells

private theorem digit_val {m n : ℕ} (a : Fin (m ^ n)) (i : Fin n) :
    ((finFunctionFinEquiv.symm a) i).val = a.val / m ^ i.val % m := by
  rfl

/-- The two native 64-bit residues viewed as one little-endian 128-bit integer. -/
def total (x : GoldilocksExt2) : ℕ :=
  (goldilocksExt2Coords x 0).val + 2 ^ 64 * (goldilocksExt2Coords x 1).val

/-- Exact numeric value of native canonical byte `byte`. -/
theorem byte_val (x : GoldilocksExt2) (byte : Fin 16) :
    (SPBCS.Codec.FieldBytes.goldilocksExt2.toBytes x byte).val =
      total x / 256 ^ byte.val % 256 := by
  change (finFunctionFinEquiv.symm (Fin.castLE (SPBCS.Codec.FieldBytes.coords_le
    (by norm_num : 64 * 2 ≤ 8 * 16))
    (finFunctionFinEquiv (fun i : Fin 2 =>
      (⟨(goldilocksExt2Coords x i).val,
        (ZMod.val_lt _).trans_le (by norm_num [pGold])⟩ : Fin (2 ^ 64))))) byte).val = _
  rw [digit_val, Fin.val_castLE]
  have htotal :
      (finFunctionFinEquiv (fun i : Fin 2 =>
        (⟨(goldilocksExt2Coords x i).val,
          (ZMod.val_lt _).trans_le (by norm_num [pGold])⟩ : Fin (2 ^ 64))) : ℕ) = total x := by
    rw [finFunctionFinEquiv_apply]
    simp [Fin.sum_univ_succ, total]
    ring
  rw [htotal]

def coordIndex (byte : Fin 16) : Fin 2 := ⟨byte.val / 8, by omega⟩
def offsetBit (byte : Fin 16) (bit : Fin 8) : Fin 64 :=
  ⟨8 * (byte.val % 8) + bit.val, by omega⟩

private theorem total_mod (x : GoldilocksExt2) :
    total x % 2 ^ 64 = (goldilocksExt2Coords x 0).val := by
  have hlt : (goldilocksExt2Coords x 0).val < 2 ^ 64 :=
    (ZMod.val_lt _).trans_le (by norm_num [pGold])
  norm_num at hlt
  simp [total, hlt]

private theorem total_div (x : GoldilocksExt2) :
    total x / 2 ^ 64 = (goldilocksExt2Coords x 1).val := by
  have hlt : (goldilocksExt2Coords x 0).val < 2 ^ 64 :=
    (ZMod.val_lt _).trans_le (by norm_num [pGold])
  norm_num at hlt
  simp [total, Nat.add_mul_div_left, Nat.div_eq_of_lt hlt]

/-- The native byte bit is exactly the corresponding bit of one canonical
prime-field coordinate. -/
theorem byte_bit (x : GoldilocksExt2) (byte : Fin 16) (bit : Fin 8) :
    (SPBCS.Codec.FieldBytes.goldilocksExt2.toBytes x byte).val.testBit bit.val =
      (goldilocksExt2Coords x (coordIndex byte)).val.testBit (offsetBit byte bit).val := by
  rw [byte_val]
  rw [show (256 : ℕ) = 2 ^ 8 from rfl, ← pow_mul]
  rw [Nat.testBit_mod_two_pow]
  simp only [bit.isLt, decide_true, Bool.true_and, Nat.testBit_div_two_pow]
  by_cases hb : byte.val < 8
  · have hc : coordIndex byte = 0 := Fin.ext (by simp [coordIndex, Nat.div_eq_of_lt hb])
    rw [hc]
    have hk : bit.val + 8 * byte.val < 64 := by omega
    have h := congrArg (fun n : ℕ => n.testBit (bit.val + 8 * byte.val)) (total_mod x)
    rw [Nat.testBit_mod_two_pow] at h
    simp only [hk, decide_true, Bool.true_and] at h
    simpa [offsetBit, Nat.mod_eq_of_lt hb, Nat.add_comm] using h
  · have hc : coordIndex byte = 1 := Fin.ext (by simp [coordIndex]; omega)
    rw [hc]
    have h := congrArg (fun n : ℕ => n.testBit (bit.val + 8 * byte.val - 64)) (total_div x)
    rw [Nat.testBit_div_two_pow] at h
    have hm : byte.val % 8 = byte.val - 8 := by omega
    have hi : bit.val + 8 * byte.val - 64 + 64 = bit.val + 8 * byte.val := by omega
    have ho : bit.val + 8 * byte.val - 64 = bit.val + 8 * (byte.val - 8) := by omega
    rw [hi, ho] at h
    simpa [offsetBit, hm, Nat.add_comm] using h

/-- A byte bit contributes `2^(8*(byte mod 8)+bit)` to one of the two
prime-field coordinates of the Goldilocks quadratic extension. -/
def goldBasis (byte : Fin 16) (bit : Fin 8) : GoldilocksExt2 :=
  goldilocksExt2Coords.symm (fun c =>
    if c = coordIndex byte then ((2 ^ (offsetBit byte bit).val : ℕ) : ZMod pGold) else 0)

private theorem coords_sum {ι : Type} [Fintype ι] (f : ι → GoldilocksExt2) (c : Fin 2) :
    goldilocksExt2Coords (∑ i, f i) c = ∑ i, goldilocksExt2Coords (f i) c := by
  classical
  have h (s : Finset ι) :
      goldilocksExt2Coords (∑ i ∈ s, f i) c =
        ∑ i ∈ s, goldilocksExt2Coords (f i) c := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change (PolyRep.coordsEquiv (PolyRep.zero : Vector (ZMod pGold) 2)) c = 0
      simp [PolyRep.coordsEquiv, PolyRep.zero]
    | @insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      rw [goldilocksExt2Coords_add, ih]
  exact h Finset.univ

private theorem coordIndex_equiv (c : Fin 2) (u : Fin 8) :
    coordIndex (finProdFinEquiv (c, u)) = c := by
  apply Fin.ext
  change (u.val + 8 * c.val) / 8 = c.val
  omega

private theorem offsetBit_equiv (c : Fin 2) (u bit : Fin 8) :
    offsetBit (finProdFinEquiv (c, u)) bit = finProdFinEquiv (u, bit) := by
  apply Fin.ext
  change 8 * ((u.val + 8 * c.val) % 8) + bit.val = bit.val + 8 * u.val
  omega

/-- The native canonical bytes reconstruct the exact Goldilocks² element. -/
theorem decode (x : GoldilocksExt2) :
    (∑ byte : Fin 16, ∑ bit : Fin 8,
      goldBasis byte bit *
        (if (SPBCS.Codec.FieldBytes.goldilocksExt2.toBytes x byte).val.testBit bit.val
          then (1 : GoldilocksExt2) else 0)) = x := by
  simp only [mul_ite, mul_one, mul_zero]
  simp_rw [byte_bit]
  apply goldilocksExt2Coords.injective
  funext c
  rw [coords_sum]
  simp_rw [coords_sum]
  rw [← (finProdFinEquiv : Fin 2 × Fin 8 ≃ Fin 16).sum_comp
    (fun byte : Fin 16 => ∑ bit : Fin 8,
      goldilocksExt2Coords
        (if (goldilocksExt2Coords x (coordIndex byte)).val.testBit
            (offsetBit byte bit).val then goldBasis byte bit else 0) c)]
  rw [Fintype.sum_prod_type]
  simp only [coordIndex_equiv, offsetBit_equiv]
  have hz : goldilocksExt2Coords (0 : GoldilocksExt2) c = 0 := by
    change (PolyRep.coordsEquiv (PolyRep.zero : Vector (ZMod pGold) 2)) c = 0
    simp [PolyRep.coordsEquiv, PolyRep.zero]
  have hterm (i : Fin 2) (u bit : Fin 8) :
      goldilocksExt2Coords
        (if (goldilocksExt2Coords x i).val.testBit (finProdFinEquiv (u, bit)).val
          then goldBasis (finProdFinEquiv (i, u)) bit else 0) c =
        if (goldilocksExt2Coords x i).val.testBit (finProdFinEquiv (u, bit)).val
          then if c = i then ((2 ^ (finProdFinEquiv (u, bit)).val : ℕ) : ZMod pGold)
            else 0
          else 0 := by
    split_ifs with hb hc
    · simp only [goldBasis, Equiv.apply_symm_apply]
      rw [coordIndex_equiv, offsetBit_equiv]
      simp [hc]
    · simp only [goldBasis, Equiv.apply_symm_apply]
      rw [coordIndex_equiv]
      simp [hc]
    · exact hz
  simp_rw [hterm]
  have hswap (i : Fin 2) (u bit : Fin 8) :
      (if (goldilocksExt2Coords x i).val.testBit (finProdFinEquiv (u, bit)).val
        then if c = i then ((2 ^ (finProdFinEquiv (u, bit)).val : ℕ) : ZMod pGold)
          else 0 else 0) =
      if c = i then
        (if (goldilocksExt2Coords x i).val.testBit (finProdFinEquiv (u, bit)).val
          then ((2 ^ (finProdFinEquiv (u, bit)).val : ℕ) : ZMod pGold) else 0)
      else 0 := by
    split_ifs <;> rfl
  simp_rw [hswap]
  calc
    _ = ∑ i : Fin 2, if c = i then
          ∑ u : Fin 8, ∑ bit : Fin 8,
            if (goldilocksExt2Coords x i).val.testBit (finProdFinEquiv (u, bit)).val
              then ((2 ^ (finProdFinEquiv (u, bit)).val : ℕ) : ZMod pGold) else 0
        else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hci : c = i <;> simp [hci]
    _ = ∑ u : Fin 8, ∑ bit : Fin 8,
          if (goldilocksExt2Coords x c).val.testBit (finProdFinEquiv (u, bit)).val
            then ((2 ^ (finProdFinEquiv (u, bit)).val : ℕ) : ZMod pGold) else 0 := by
          simp
    _ = goldilocksExt2Coords x c := by
          let n := (goldilocksExt2Coords x c).val
          have hn : (goldilocksExt2Coords x c).val < 2 ^ 64 :=
            (ZMod.val_lt _).trans_le (by norm_num [pGold])
          have hs := GordieHowe.sum_testBit_two_pow 64
            (goldilocksExt2Coords x c).val hn
          have hcast := congrArg (fun n : ℕ => (n : ZMod pGold)) hs
          calc
            _ = ∑ z : Fin 8 × Fin 8,
                if n.testBit (finProdFinEquiv z).val then
                  ((2 ^ (finProdFinEquiv z).val : ℕ) : ZMod pGold) else 0 := by
                  rw [Fintype.sum_prod_type]
            _ = ∑ i : Fin 64, if n.testBit i.val then
                  ((2 ^ i.val : ℕ) : ZMod pGold) else 0 :=
                    (finProdFinEquiv : Fin 8 × Fin 8 ≃ Fin 64).sum_comp
                      (fun i : Fin 64 => if n.testBit i.val then
                        ((2 ^ i.val : ℕ) : ZMod pGold) else 0)
            _ = goldilocksExt2Coords x c := by
                  simpa only [n, Nat.cast_sum, Nat.cast_ite, Nat.cast_pow,
                    Nat.cast_ofNat, Nat.cast_zero, ZMod.natCast_zmod_val] using hcast

/-- Unconditional field packing for the signed payment's odd-field response
site. In conjunction with `gf128FieldPack`, both V2 domains now have concrete
bit-to-field maps for their native canonical bytes. -/
def fieldPack : V2ResponseCells.FieldPack GoldilocksExt2 16 where
  bytes := SPBCS.Codec.FieldBytes.goldilocksExt2
  basis := goldBasis
  decode := decode

end GordieHowe.Folding.V2ResponseGold2
