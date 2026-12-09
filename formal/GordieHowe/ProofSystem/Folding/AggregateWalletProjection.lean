-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0
module

public import GordieHowe.ProofSystem.Folding.SwitchFields

@[expose] public section

/-!
# Projecting wallet coordinates in the inner fields

One wide lane weight has two coordinates over the corresponding wallet
field. Interchanging this decomposition with the lane sum lifts only the
final coordinates. The binary basis consists of one and the outer
polynomial generator. Its independence follows from the field certificates.
-/
namespace GordieHowe.Folding.AggregateWalletProjection

open BinarySpread SwitchFields

variable {K L : Type} [Field K] [Field L]

def join (f : K →+* L) (root : L) (z : K × K) : L := f z.1 + root * f z.2

theorem join_injective (f : K →+* L) (root : L) (outside : root ∉ Set.range f) :
    Function.Injective (join f root) := by
  rintro ⟨a,b⟩ ⟨c,d⟩ h
  change f a + root * f b = f c + root * f d at h
  by_cases hb : b = d
  · subst d
    exact Prod.ext (f.injective (add_right_cancel h)) rfl
  · have hne : f (b-d) ≠ 0 := fun z => hb (sub_eq_zero.mp (f.injective (z.trans f.map_zero.symm)))
    have he : root * f (b-d) = f (c-a) := by
      simp only [map_sub,mul_sub]
      linear_combination h
    exact (outside ⟨(c-a)/(b-d),by rw [map_div₀]; exact ((eq_div_iff hne).mpr he).symm⟩).elim

theorem projection {n : ℕ} (f : K →+* L) (root : L) (a b x : Fin n → K) :
    (∑ i, join f root (a i,b i) * f (x i)) =
      join f root (∑ i, a i * x i, ∑ i, b i * x i) := by
  simp only [join,add_mul,map_sum,map_mul,Finset.sum_add_distrib,
    Finset.mul_sum,mul_assoc]

theorem binary_root_outside : gf2_256Root ∉ Set.range binaryEmbedding := by
  rintro ⟨x,hx⟩
  have fixed : gf2_256Root ^ (2^128) = gf2_256Root := by
    rw [← hx, ← map_pow, ← gf2_128_card, FiniteField.pow_card]
  have cert : gf2_256Root ^ (2^128) = gf2_256OfNat gf2_256X128 := by
    rw [← gf2_256Val_ofBits_two, ← gf2_256Rep.valVia_sqPow gf2_256RingEquiv
      (Rep.canon_ofBits _), gf2_256_sqPow_128_two,gf2_256Val_ofBits]
  exact (by decide +kernel : gf2_256OfNat gf2_256X128 ≠ gf2_256Root) (cert.symm.trans fixed)

noncomputable def binaryJoin := join binaryEmbedding.toRingHom gf2_256Root

theorem binary_bijective : Function.Bijective binaryJoin := by
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨join_injective _ _ binary_root_outside,?_⟩
  rw [Fintype.card_prod,gf2_128_card,gf2_256_card,←pow_add]

end GordieHowe.Folding.AggregateWalletProjection
