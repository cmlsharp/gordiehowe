-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.GKR.ClaimEvaluation
public import GordieHowe.Model.IOP.Rounds

@[expose] public section

/-!
# The multilinear extension of a table, folded low bit first

`evalTable w g = Σ_i eq(g, i) w[i]` reads bit `j` of the index `i` as variable `j`, paired with
`g j` (`PackedClaim.eqPt`, little-endian). Folding the low bit at `z` in the multilinear basis,
`(1 − z) w[2i] + z w[2i+1]` (`foldLowMle`), binds variable `0`: the extension at `g` is the
extension of the folded table at the other coordinates, `Fin.tail g` (`evalTable_foldLowMle`).
After all variables the folded scalar is the extension (`foldAllMle_eq`).
-/

namespace GordieHowe.GKR.ClaimEvaluation

open IOP (evenIdx oddIdx evenIdx_or_oddIdx sum_pairs sum_pow_zero')

variable {F : Type} [Field F]

/-- **The multilinear fold of the low bit** at `z`: entry `i` is `(1 − z) w[2i] + z w[2i+1]`. -/
def foldLowMle {k : ℕ} (z : F) (w : Fin (2 ^ (k + 1)) → F) : Fin (2 ^ k) → F :=
  fun i => (1 - z) * w (evenIdx i) + z * w (oddIdx i)

/-- **A table folded at all its challenges** in the multilinear basis, low bit first. -/
def foldAllMle : (k : ℕ) → (Fin k → F) → (Fin (2 ^ k) → F) → F
  | 0, _, w => w ⟨0, Nat.two_pow_pos 0⟩
  | k + 1, z, w => foldAllMle k (Fin.tail z) (foldLowMle (z 0) w)

/-- The equality weight of an even entry: bit `0` is clear. -/
theorem eqPt_evenIdx {k : ℕ} (g : Fin (k + 1) → F) (i : Fin (2 ^ k)) :
    PackedClaim.eqPt g (evenIdx i).val = (1 - g 0) * PackedClaim.eqPt (Fin.tail g) i.val := by
  have h2 : 2 * i.val / 2 = i.val := by omega
  simp only [PackedClaim.eqPt, Fin.prod_univ_succ, evenIdx, Fin.val_zero, Fin.val_succ,
    Nat.testBit_add_one, h2, Nat.testBit_zero, Nat.mul_mod_right, Fin.tail]
  simp

/-- The equality weight of an odd entry: bit `0` is set. -/
theorem eqPt_oddIdx {k : ℕ} (g : Fin (k + 1) → F) (i : Fin (2 ^ k)) :
    PackedClaim.eqPt g (oddIdx i).val = g 0 * PackedClaim.eqPt (Fin.tail g) i.val := by
  have h2 : (2 * i.val + 1) / 2 = i.val := by omega
  have h1 : (2 * i.val + 1) % 2 = 1 := by omega
  simp only [PackedClaim.eqPt, Fin.prod_univ_succ, oddIdx, Fin.val_zero, Fin.val_succ,
    Nat.testBit_add_one, h2, Nat.testBit_zero, h1, Fin.tail]
  simp

/-- **The extension read through the multilinear fold of the low bit** at its coordinate. -/
theorem evalTable_foldLowMle {k : ℕ} (w : Fin (2 ^ (k + 1)) → F) (g : Fin (k + 1) → F) :
    evalTable w g = evalTable (foldLowMle (g 0) w) (Fin.tail g) := by
  unfold evalTable
  rw [sum_pairs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eqPt_evenIdx, eqPt_oddIdx, foldLowMle]
  ring

/-- **A table folded at all coordinates of `g`**, low bit first, is its extension at `g`. -/
theorem foldAllMle_eq : (k : ℕ) → (g : Fin k → F) → (w : Fin (2 ^ k) → F) →
    foldAllMle k g w = evalTable w g
  | 0, g, w => by
    rw [foldAllMle, evalTable, sum_pow_zero']
    simp [PackedClaim.eqPt]
  | k + 1, g, w => by
    rw [foldAllMle, foldAllMle_eq k, ← evalTable_foldLowMle]

/-- **A table of one entry is its extension** at the empty point. -/
theorem evalTable_zero (w : Fin (2 ^ 0) → F) (g : Fin 0 → F) :
    evalTable w g = w ⟨0, Nat.two_pow_pos 0⟩ := by
  rw [← foldAllMle_eq, foldAllMle]

/-- **A nonzero table's low-bit fold vanishes at one point at most**: the fold at a pair
`(w[2j], w[2j+1]) ≠ (0, 0)` is `w[2j] + z (w[2j+1] − w[2j])`, of degree at most one in `z` and not
zero. -/
theorem eq_of_foldLowMle_eq_zero {k : ℕ} {w : Fin (2 ^ (k + 1)) → F} (hw : w ≠ 0) {a b : F}
    (ha : foldLowMle a w = 0) (hb : foldLowMle b w = 0) : a = b := by
  obtain ⟨i, hi⟩ : ∃ i, w i ≠ 0 := Function.ne_iff.mp hw
  obtain ⟨j, hj⟩ := evenIdx_or_oddIdx i
  have ha' := congrFun ha j
  have hb' := congrFun hb j
  simp only [foldLowMle, Pi.zero_apply] at ha' hb'
  have hne : w (evenIdx j) ≠ w (oddIdx j) := by
    intro he
    rw [he] at ha'
    have h0 : w (oddIdx j) = 0 := by linear_combination ha'
    rcases hj with rfl | rfl
    · exact hi (he.trans h0)
    · exact hi h0
  have hab : (b - a) * (w (evenIdx j) - w (oddIdx j)) = 0 := by linear_combination ha' - hb'
  rcases mul_eq_zero.mp hab with h | h
  · exact (sub_eq_zero.mp h).symm
  · exact absurd (sub_eq_zero.mp h) hne

end GordieHowe.GKR.ClaimEvaluation
