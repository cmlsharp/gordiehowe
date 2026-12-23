-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Int.Interval
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement

@[expose] public section

/-!
# The arithmetic of the link in the exponent

The link in the exponent states a relation `Σ_i w_i b_i = t` over `F_p` (bits `b_i`, weights
`w_i`, target `t`) as a product check in a group `G` of order `M` (`GF(2^m)^*`, `M = 2^m - 1`):
with a generator `g` and a quotient `k`,
`(∏_i [b_i] g^(α w_i)) · (g^(-p))^k = g^(α t)`, every exponent the canonical integer of an element
of `F_p` and `α` a rescaling (`α = 1` in the exact case).

* `product_check_iff`: with `orderOf g = M`, the product check holds iff `M` divides the integer
  difference `D = Σ_i [b_i] (α w_i) - (α t) - k p` (`difference`).
* `difference_cast`: `D` read in `F_p` is `α` times the relation's residual.
* `residual_eq_zero_of_productCheck`: the exact case. With `n ≤ K`, `k < K` and `K p < M`, the
  check forces `D = 0`, so the relation holds.
* `two_bad_card`, `two_bad_probability_le`: the rescaled case. For a false relation, the pairs of
  nonzero rescalings `(α₁, α₂)` for which some quotients pass both checks number at most
  `(2 ⌊K p / M⌋ + 1)^2`, whatever quotients the prover picks after seeing both.
* `card_mul_eq_le_one`: the challenge `η` of a linear equation with a nonzero coefficient
  satisfies it for at most one value.

Ported from the arithmetic of Longfellow ZK's V2 adapter (product check, bounded difference,
collision count); the rescalings here are the units of `ZMod p`.
-/

namespace GordieHowe.Link

open Finset

variable {p n : ℕ} [Fact p.Prime]

/-- **The residual of the relation** `Σ_i [b_i] w_i - t` over `F_p`. -/
def residual (w : Fin n → ZMod p) (b : Fin n → Bool) (t : ZMod p) : ZMod p :=
  (∑ i, if b i then w i else 0) - t

/-- **The rescaled sum over the integers**: `Σ_i [b_i] (α w_i)`, each term a canonical integer. -/
def scaledSum (w : Fin n → ZMod p) (b : Fin n → Bool) (α : ZMod p) : ℕ :=
  ∑ i, if b i then (α * w i).val else 0

/-- **The integer difference of the check**: `Σ_i [b_i] (α w_i) - (α t) - k p`. -/
def difference (w : Fin n → ZMod p) (b : Fin n → Bool) (t α : ZMod p) (k : ℕ) : ℤ :=
  scaledSum w b α - (α * t).val - (k : ℤ) * p

/-- **The difference in `F_p`** is `α` times the residual. -/
theorem difference_cast (w : Fin n → ZMod p) (b : Fin n → Bool) (t α : ZMod p) (k : ℕ) :
    (difference w b t α k : ZMod p) = α * residual w b t := by
  have hs : ((scaledSum w b α : ℕ) : ZMod p) = ∑ i, if b i then α * w i else 0 := by
    simp only [scaledSum, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    split <;> simp
  simp only [difference, Int.cast_sub, Int.cast_mul, Int.cast_natCast, hs, ZMod.natCast_zmod_val,
    ZMod.natCast_self, mul_zero, sub_zero, residual, mul_sub, mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  split <;> simp

/-- **The difference is bounded**: with at most `K` bits and a quotient below `K`,
`|D| ≤ K p`. -/
theorem difference_natAbs_le (w : Fin n → ZMod p) (b : Fin n → Bool) (t α : ZMod p) {K k : ℕ}
    (hn : n ≤ K) (hk : k < K) : (difference w b t α k).natAbs ≤ K * p := by
  have hsum : scaledSum w b α ≤ n * (p - 1) := by
    refine (sum_le_sum fun i _ =>
      show (if b i then (α * w i).val else 0) ≤ p - 1 by
        split
        · have := (α * w i).val_lt; omega
        · omega).trans_eq ?_
    simp
  have hp := (Fact.out : p.Prime).pos
  have hsum' : (scaledSum w b α : ℤ) ≤ (K : ℤ) * p := by
    have := hsum.trans (Nat.mul_le_mul hn (Nat.sub_le p 1))
    exact_mod_cast this
  have hsum0 : (0 : ℤ) ≤ scaledSum w b α := by positivity
  have ht : ((α * t).val : ℤ) < p := by exact_mod_cast (α * t).val_lt
  have ht0 : (0 : ℤ) ≤ (α * t).val := by positivity
  have hk' : (k : ℤ) + 1 ≤ K := by exact_mod_cast hk
  have hp' : (0 : ℤ) < p := by exact_mod_cast hp
  have hk0 : (0 : ℤ) ≤ k := by positivity
  have hlo : -((K * p : ℕ) : ℤ) ≤ difference w b t α k := by
    simp only [difference, Nat.cast_mul]
    nlinarith
  have hhi : difference w b t α k ≤ ((K * p : ℕ) : ℤ) := by
    simp only [difference, Nat.cast_mul]
    nlinarith
  omega

/-- **The product check** with generator `g`, rescaling `α` and quotient `k`:
`(∏_i [b_i] g^(α w_i)) · (g^(-p))^k = g^(α t)`. -/
def ProductCheck {G : Type*} [CommGroup G] (g : G) (w : Fin n → ZMod p) (b : Fin n → Bool)
    (t α : ZMod p) (k : ℕ) : Prop :=
  (∏ i, if b i then g ^ (α * w i).val else 1) * (g ^ (-(p : ℤ))) ^ k = g ^ (α * t).val

/-- **The product check is a divisibility**: with `orderOf g = M`, it holds iff `M` divides the
difference. -/
theorem product_check_iff {G : Type*} [CommGroup G] (g : G) {M : ℕ} (hg : orderOf g = M)
    (w : Fin n → ZMod p) (b : Fin n → Bool) (t α : ZMod p) (k : ℕ) :
    ProductCheck g w b t α k ↔ (M : ℤ) ∣ difference w b t α k := by
  have hprod : (∏ i, if b i then g ^ (α * w i).val else 1) = g ^ scaledSum w b α := by
    rw [scaledSum, ← prod_pow_eq_pow_sum]
    refine prod_congr rfl fun i _ => ?_
    split <;> simp
  have hq : (g ^ (-(p : ℤ))) ^ k = g ^ (-(p : ℤ) * (k : ℤ)) := by
    rw [← zpow_natCast, ← zpow_mul]
  rw [ProductCheck, hprod, ← zpow_natCast g (scaledSum w b α), ← zpow_natCast g (α * t).val, hq,
    ← zpow_add, ← mul_inv_eq_one, ← zpow_sub, ← orderOf_dvd_iff_zpow_eq_one, hg]
  have he : (scaledSum w b α : ℤ) + -(p : ℤ) * (k : ℤ) - (α * t).val = difference w b t α k := by
    simp only [difference]
    ring
  rw [he]

/-- **A bounded multiple of a larger number is zero.** -/
theorem eq_zero_of_dvd_of_natAbs_lt {M : ℕ} {d : ℤ} (hd : (M : ℤ) ∣ d) (hlt : d.natAbs < M) :
    d = 0 := by
  obtain ⟨z, rfl⟩ := hd
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · exfalso
    have : M ≤ ((M : ℤ) * z).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_right M (Int.natAbs_pos.mpr hz)
    omega

/-- **The exact case**: with at most `K` bits, a quotient below `K` and `K p < M`, a passing
product check at `α = 1` forces the relation. -/
theorem residual_eq_zero_of_productCheck {G : Type*} [CommGroup G] (g : G) {M K : ℕ}
    (hg : orderOf g = M) (hKM : K * p < M) (w : Fin n → ZMod p) (b : Fin n → Bool) (t : ZMod p)
    {k : ℕ} (hn : n ≤ K) (hk : k < K) (h : ProductCheck g w b t 1 k) : residual w b t = 0 := by
  have hd := (product_check_iff g hg w b t 1 k).1 h
  have h0 := eq_zero_of_dvd_of_natAbs_lt hd
    ((difference_natAbs_le w b t 1 hn hk).trans_lt hKM)
  have := difference_cast w b t 1 k
  rw [h0, Int.cast_zero, one_mul] at this
  exact this.symm

/-- **The residues of the bounded multiples of `M`** in `F_p`: the images of `M z`,
`|z| ≤ H`. -/
noncomputable def residues (p M H : ℕ) : Finset (ZMod p) :=
  (Icc (-(H : ℤ)) H).image fun z : ℤ => (((M : ℤ) * z : ℤ) : ZMod p)

theorem residues_card (p M H : ℕ) : (residues p M H).card ≤ 2 * H + 1 := by
  refine card_image_le.trans_eq ?_
  simp only [Int.card_Icc]
  omega

theorem cast_mem_residues {M B : ℕ} (hM : 0 < M) {d : ℤ} (hB : d.natAbs ≤ B)
    (hd : (M : ℤ) ∣ d) : (d : ZMod p) ∈ residues p M (B / M) := by
  obtain ⟨z, rfl⟩ := hd
  have hz : z.natAbs ≤ B / M := by
    refine (Nat.le_div_iff_mul_le hM).2 ?_
    simpa [Int.natAbs_mul, Nat.mul_comm] using hB
  refine mem_image.2 ⟨z, mem_Icc.2 ?_, rfl⟩
  omega

open scoped Classical in
/-- **A bad rescaling**: some quotient below `K` passes the check at `α`. -/
def Bad (w : Fin n → ZMod p) (b : Fin n → Bool) (t : ZMod p) (M K : ℕ) (α : (ZMod p)ˣ) : Prop :=
  ∃ k < K, (M : ℤ) ∣ difference w b t α k

open scoped Classical in
/-- **At most `2 ⌊K p / M⌋ + 1` bad rescalings** for a false relation. -/
theorem bad_card (w : Fin n → ZMod p) (b : Fin n → Bool) (t : ZMod p) {M K : ℕ} (hM : 0 < M)
    (hn : n ≤ K) (hfalse : residual w b t ≠ 0) :
    (univ.filter (Bad w b t M K)).card ≤ 2 * (K * p / M) + 1 := by
  refine le_trans ?_ (residues_card p M (K * p / M))
  refine card_le_card_of_injOn (fun α : (ZMod p)ˣ => (α : ZMod p) * residual w b t) ?_ ?_
  · intro α hα
    obtain ⟨k, hk, hd⟩ := (mem_filter.1 hα).2
    change (α : ZMod p) * residual w b t ∈ residues p M (K * p / M)
    rw [← difference_cast w b t α k]
    exact cast_mem_residues hM (difference_natAbs_le w b t α hn hk) hd
  · intro α _ β _ h
    exact Units.ext (mul_right_cancel₀ hfalse h)

open scoped Classical in
/-- **At most `(2 ⌊K p / M⌋ + 1)^2` bad pairs of rescalings** for a false relation: the quotients
may depend on both rescalings, the pair is bad only if each is. -/
theorem two_bad_card (w : Fin n → ZMod p) (b : Fin n → Bool) (t : ZMod p) {M K : ℕ}
    (hM : 0 < M) (hn : n ≤ K) (hfalse : residual w b t ≠ 0) :
    (univ.filter fun a : (ZMod p)ˣ × (ZMod p)ˣ =>
      Bad w b t M K a.1 ∧ Bad w b t M K a.2).card ≤ (2 * (K * p / M) + 1) ^ 2 := by
  have heq : (univ.filter fun a : (ZMod p)ˣ × (ZMod p)ˣ =>
      Bad w b t M K a.1 ∧ Bad w b t M K a.2) =
      univ.filter (Bad w b t M K) ×ˢ univ.filter (Bad w b t M K) := by
    ext a
    simp
  rw [heq, card_product, sq]
  exact Nat.mul_le_mul (bad_card w b t hM hn hfalse) (bad_card w b t hM hn hfalse)

open scoped Classical in
/-- **The probability of a bad pair** of uniform nonzero rescalings is at most
`(2 ⌊K p / M⌋ + 1)^2 / (p - 1)^2`. -/
theorem two_bad_probability_le (w : Fin n → ZMod p) (b : Fin n → Bool) (t : ZMod p) {M K : ℕ}
    (hM : 0 < M) (hn : n ≤ K) (hfalse : residual w b t ≠ 0) :
    ((univ.filter fun a : (ZMod p)ˣ × (ZMod p)ˣ =>
      Bad w b t M K a.1 ∧ Bad w b t M K a.2).card : ℚ) /
        Fintype.card ((ZMod p)ˣ × (ZMod p)ˣ) ≤
      ((2 * (K * p / M) + 1 : ℕ) : ℚ) ^ 2 / ((p - 1 : ℕ) : ℚ) ^ 2 := by
  have hc := (Nat.cast_le (α := ℚ)).2 (two_bad_card w b t hM hn hfalse)
  have h := div_le_div_of_nonneg_right hc (show (0 : ℚ) ≤ ((p - 1 : ℕ) : ℚ) ^ 2 by positivity)
  rw [Fintype.card_prod, ZMod.card_units p]
  simpa [sq] using h

/-- **One root of a linear equation**: with `a ≠ 0`, at most one `η` has `a η = c`. -/
theorem card_mul_eq_le_one {K : Type*} [Field K] [Fintype K] [DecidableEq K] {a : K} (ha : a ≠ 0)
    (c : K) : (univ.filter fun η : K => a * η = c).card ≤ 1 := by
  refine card_le_one.2 fun x hx y hy => ?_
  rw [mem_filter] at hx hy
  exact mul_left_cancel₀ ha (hx.2.trans hy.2.symm)

end GordieHowe.Link
