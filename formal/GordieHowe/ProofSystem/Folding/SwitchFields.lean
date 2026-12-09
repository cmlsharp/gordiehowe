-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Foundations.Fields.GF2_128
public import GordieHowe.Foundations.Fields.GF2_256
public import GordieHowe.Foundations.Fields.GoldilocksQuartic
public import GordieHowe.Foundations.Fields.GoldilocksRoots

@[expose] public section

/-!
# Outer fields and evaluation grids for the classical aggregate

The signed V2 wallet uses GF(2^128) and the quadratic Goldilocks field.
The constrained code switch uses larger challenge fields, with a pinned,
injective arithmetic lift on each stream. Binary evaluations enumerate
an additive subspace of the outer polynomial basis. Odd evaluations use
the same family of radix-two roots as the native Goldilocks implementation.
-/

namespace GordieHowe.Folding.SwitchFields

open Polynomial BinarySpread

/-- Polynomial-basis image of the inner binary generator in GF(2^256).
The certificate below checks the hexadecimal constant in the kernel. -/
def binaryRootBits : ℕ :=
  0x3eb106695b05c8abd55c2988283d9f1da69bdb254da449172672838721aefb

def binaryRoot : GF2_256 := gf2_256OfNat binaryRootBits

private def exponents : Fin 5 → ℕ := ![128, 7, 2, 1, 0]

private theorem exponent_lt (i : Fin 5) : exponents i < 2^8 := by
  fin_cases i <;> decide

private def terms (i : Fin 5) :=
  gf2_256Exec.pow 8 (exponents i) (gf2_256Exec.ofBits binaryRootBits)

private theorem certificate : gf2_256Exec.sum 5 terms = 0 := by decide +kernel

theorem binary_root_relation : aeval binaryRoot gf2_128Poly = 0 := by
  have hc := congrArg (valVia gf2_256RingEquiv gf2_256Exec) certificate
  rw [gf2_256Rep.valVia_sum gf2_256RingEquiv 5 terms (fun i =>
    gf2_256Rep.canon_pow (Rep.canon_ofBits _) 8 (exponents i) (exponent_lt i)),
    gf2_256Rep.valVia_zero] at hc
  have ht (i : Fin 5) : valVia gf2_256RingEquiv gf2_256Exec (terms i) =
      binaryRoot ^ exponents i := by
    rw [terms, gf2_256Rep.valVia_pow gf2_256RingEquiv (Rep.canon_ofBits _) (exponent_lt i),
      gf2_256Val_ofBits, binaryRoot]
  simp only [ht, Fin.sum_univ_succ, exponents, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Finset.univ_eq_empty, Finset.sum_empty, pow_zero, pow_one, add_zero] at hc
  simpa [gf2_128Poly, add_assoc] using hc

/-- This homomorphism fixes the inner basis, so the same map is used for
wallet gates, public inputs and every interpolation coefficient. -/
noncomputable def binaryEmbedding : GF2_128 →ₐ[ZMod 2] GF2_256 :=
  (AdjoinRoot.liftAlgHom gf2_128Poly (Algebra.ofId _ _) binaryRoot binary_root_relation).comp
    gf2_128ToSpec.toAlgHom

theorem binaryEmbedding_generator : binaryEmbedding gf2_128Root = binaryRoot := by
  simp only [binaryEmbedding, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, gf2_128ToSpec_root]
  exact AdjoinRoot.liftAlgHom_root gf2_128Poly (Algebra.ofId _ _) _ _

theorem binaryEmbedding_injective : Function.Injective binaryEmbedding :=
  binaryEmbedding.toRingHom.injective

noncomputable abbrev oddEmbedding := goldilocksExt2ToQuartic

theorem oddEmbedding_injective : Function.Injective oddEmbedding := injective_goldilocksExt2ToQuartic

theorem binary_challenge_card : 2^255 ≤ Fintype.card GF2_256 := by rw [gf2_256_card]; norm_num

theorem odd_challenge_card : 2^255 ≤ Fintype.card GoldilocksExt4 := by
  rw [goldilocksExt4_card, pGold_eq]; norm_num

/-- For n a power of two the first n bit patterns are an additive subspace.
Even the largest priced binary stage fits with distinct evaluation points. -/
def binaryDomain (n : ℕ) (hn : n ≤ 2^256) : Fin n ↪ GF2_256 :=
  (Fin.castLEEmb hn).trans (BitVec.equivFin (m := 256)).symm.toEquiv.toEmbedding

/-- A length-2^s subgroup of the native primitive 2^32 root, included in
the quartic field. The order certificate prevents repeated FFT nodes. -/
noncomputable def oddDomain (s : ℕ) (hs : s ≤ 32) : Fin (2^s) ↪ GoldilocksExt4 where
  toFun i := algebraMap (ZMod pGold) GoldilocksExt4 (goldRootStored ^ (i.val * 2^(32-s)))
  inj' := by
    intro i j hij
    have hfull : 2^s * 2^(32-s) = 2^32 := by rw [← pow_add, Nat.add_sub_of_le hs]
    have hi := Nat.mul_lt_mul_of_pos_right i.isLt (show 0 < 2^(32-s) by positivity)
    have hj := Nat.mul_lt_mul_of_pos_right j.isLt (show 0 < 2^(32-s) by positivity)
    rw [hfull] at hi hj
    exact Fin.ext <| Nat.eq_of_mul_eq_mul_right (by positivity)
      (isPrimitiveRoot_goldRootStored.pow_inj hi hj (injective_algebraMap_goldilocksExt4 hij))

end GordieHowe.Folding.SwitchFields
