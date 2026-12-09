-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWirePublicBlock
public import GordieHowe.ProofSystem.Folding.V2ResponseGold2

@[expose] public section

/-! Canonical 64-bit odd-field limbs and public response positions of the
signed-V2 packet. The quotient equation is the one-gate canonicality check
for a Boolean 64-bit limb. -/

namespace GordieHowe.Folding.V2WalletWireCanonicalRS

open V2WalletWirePublicLayout

def aHResponse (c : Controls) : ℕ := c.aStart + 6512
def aEResponse (c : Controls) : ℕ :=
  c.aStart + 6512 + 8464 + 16 * (1 + 2 * 9)
def hHResponse (c : Controls) : ℕ := c.hStart + 6800
def hEResponse (c : Controls) : ℕ :=
  c.hStart + 6800 + 10912 + 16 * (1 + 2 * 10)

set_option maxRecDepth 4096 in
theorem a_response_geometry (c : Controls) :
    aHResponse c + 512 * 16 ≤ aEResponse c ∧
    aEResponse c + 512 * 16 + 3136 =
      V2WalletWirePublicControls.aRunStart c := by
  constructor <;>
    simp [aHResponse, aEResponse,
      V2WalletWirePublicControls.aRunStart]

set_option maxRecDepth 4096 in
theorem h_response_geometry (c : Controls) :
    hHResponse c + 653 * 16 ≤ hEResponse c ∧
    hEResponse c + 653 * 16 + 2176 =
      V2WalletWirePublicControls.hRunStart c := by
  constructor <;>
    simp [hHResponse, hEResponse,
      V2WalletWirePublicControls.hRunStart]

theorem response_from_domain_starts (c : Controls)
    (aStart hStart : ℕ)
    (ha : aStart = c.aStart) (hh : hStart = c.hStart) :
    aHResponse c = aStart + 6512 ∧
    aEResponse c = aStart + 6512 + 8464 + 16 * (1 + 2 * 9) ∧
    hHResponse c = hStart + 6800 ∧
    hEResponse c = hStart + 6800 + 10912 + 16 * (1 + 2 * 10) := by
  subst aStart
  subst hStart
  exact ⟨rfl, rfl, rfl, rfl⟩

abbrev Half := Fin (2^32)

def limb (hi lo : Half) : ℕ := hi.val * 2^32 + lo.val

def pop32 (hi : Half) : ℕ :=
  (Finset.univ.filter (fun i : Fin 32 => hi.val.testBit i.val)).card

def gap32 (hi : Half) : ℕ := 32 - pop32 hi

theorem pop32_le (hi : Half) : pop32 hi ≤ 32 := by
  unfold pop32
  exact (Finset.card_filter_le (Finset.univ : Finset (Fin 32))
    (fun i : Fin 32 => hi.val.testBit i.val)).trans (by simp)

theorem pop32_eq_32_iff (hi : Half) :
    pop32 hi = 32 ↔ hi.val = 2^32 - 1 := by
  have hfilter : pop32 hi = 32 ↔
      ∀ i : Fin 32, hi.val.testBit i.val = true := by
    unfold pop32
    simpa using (Finset.card_filter_eq_iff
      (s := (Finset.univ : Finset (Fin 32)))
      (p := fun i : Fin 32 => hi.val.testBit i.val = true))
  rw [hfilter]
  constructor
  · intro h
    have hb (i : Fin 32) : hi.val.testBit i.val = true :=
      h i
    have hv : BitVec.ofNat 32 hi.val = BitVec.allOnes 32 := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hiBound
      rw [BitVec.getLsbD_ofNat, BitVec.getLsbD_allOnes]
      simp [hiBound, hb ⟨i, hiBound⟩]
    have hval := congrArg BitVec.toNat hv
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi.isLt] using hval
  · intro h i
    rw [h]
    rw [Nat.testBit_two_pow_sub_one]
    simp [i.isLt]

theorem gap32_eq_zero_iff (hi : Half) :
    gap32 hi = 0 ↔ hi.val = 2^32 - 1 := by
  have hp := pop32_le hi
  constructor
  · intro h
    have hpop : pop32 hi = 32 := by unfold gap32 at h; omega
    exact (pop32_eq_32_iff hi).mp hpop
  · intro h
    have hpop := (pop32_eq_32_iff hi).mpr h
    simp [gap32, hpop]

theorem canonical_iff (hi lo : Half) :
    limb hi lo < pGold ↔ hi.val < 2^32 - 1 ∨ lo.val = 0 := by
  rw [pGold_eq]
  unfold limb
  have hhi := hi.isLt
  have hlo := lo.isLt
  omega

/-- A Boolean 64-bit limb is canonical exactly when one quotient witness
solves the degree-two gate `(32 - popcount(hi)) * t = lo`. The exceptional
high half is all ones; then the low half must be zero. -/
theorem quotient_exists_iff_canonical (hi lo : Half) :
    (∃ t : GoldilocksExt2,
      (gap32 hi : GoldilocksExt2) * t = (lo.val : GoldilocksExt2)) ↔
      limb hi lo < pGold := by
  rw [canonical_iff]
  constructor
  · rintro ⟨t, ht⟩
    by_cases hg : gap32 hi = 0
    · right
      have hz : (lo.val : GoldilocksExt2) = 0 := by
        simpa [hg] using ht.symm
      by_contra hn
      have hpos : 0 < lo.val := by omega
      exact (goldilocksExt2_natCast_ne_zero hpos
        (lo.isLt.trans_le (by rw [pGold_eq]; norm_num))) hz
    · left
      have hh : hi.val ≠ 2^32 - 1 :=
        fun h => hg ((gap32_eq_zero_iff hi).mpr h)
      omega
  · intro h
    rcases h with hhi | hlo
    · have hg : gap32 hi ≠ 0 := by
        intro hzero
        have hmax := (gap32_eq_zero_iff hi).mp hzero
        omega
      have hpos : 0 < gap32 hi := by omega
      have hlt : gap32 hi < pGold := by
        have hp := pop32_le hi
        rw [pGold_eq]
        unfold gap32
        omega
      have hcast : (gap32 hi : GoldilocksExt2) ≠ 0 :=
        goldilocksExt2_natCast_ne_zero hpos hlt
      refine ⟨(lo.val : GoldilocksExt2) / (gap32 hi : GoldilocksExt2), ?_⟩
      field_simp
    · refine ⟨0, ?_⟩
      simp [hlo]

/-- The same one-gate check in the quartic odd aggregation field used by the
outer RS oracle. -/
theorem quotient_exists_iff_canonical_quartic (hi lo : Half) :
    (∃ t : GoldilocksExt4,
      (gap32 hi : GoldilocksExt4) * t = (lo.val : GoldilocksExt4)) ↔
      limb hi lo < pGold := by
  rw [canonical_iff]
  constructor
  · rintro ⟨t, ht⟩
    by_cases hg : gap32 hi = 0
    · right
      have hz : (lo.val : GoldilocksExt4) = 0 := by
        simpa [hg] using ht.symm
      by_contra hn
      have hpos : 0 < lo.val := by omega
      exact (goldilocksExt4_natCast_ne_zero hpos
        (lo.isLt.trans_le (by rw [pGold_eq]; norm_num))) hz
    · left
      have hh : hi.val ≠ 2^32 - 1 :=
        fun h => hg ((gap32_eq_zero_iff hi).mpr h)
      omega
  · intro h
    rcases h with hhi | hlo
    · have hg : gap32 hi ≠ 0 := by
        intro hzero
        have hmax := (gap32_eq_zero_iff hi).mp hzero
        omega
      have hpos : 0 < gap32 hi := by omega
      have hlt : gap32 hi < pGold := by
        have hp := pop32_le hi
        rw [pGold_eq]
        unfold gap32
        omega
      have hcast : (gap32 hi : GoldilocksExt4) ≠ 0 :=
        goldilocksExt4_natCast_ne_zero hpos hlt
      refine ⟨(lo.val : GoldilocksExt4) / (gap32 hi : GoldilocksExt4), ?_⟩
      field_simp
    · refine ⟨0, ?_⟩
      simp [hlo]

end GordieHowe.Folding.V2WalletWireCanonicalRS
