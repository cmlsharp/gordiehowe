-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.Round
public import GordieHowe.ProofSystem.Zerocheck.ZeroExtend
public import GordieHowe.ProofSystem.Zerocheck.QuadRule

@[expose] public section

/-!
# Tables on the Boolean cube, folded high bit first

Tables `Fin (2 ^ ν) → K` read as functions on the cube `{0, 1}^ν`, variable `l` the bit `ν − 1 − l`
of the index (variable `0` the most significant bit, bound first by a sumcheck). The lower half
of `Fin (2 ^ (ν + 1))` (`lo`) has the first variable `0`, the upper half (`hi`) has it `1`.

* **Weights and extensions**: `eqWeight r m`, the equality weight of index `m` at `r ∈ K^ν`;
  `mle t r`, the multilinear extension of `t` at `r`; `popcount`, the table whose extension is
  `linear r = r_0 + … + r_(ν−1)`.
* **The fold** of the first variable at `x` (`fold`), and the extension read through it
  (`mle_fold`).
* **The sumcheck of a sum of products** `Σ_q W_q · t_q`: the partial sums `partialSum` and the
  round polynomials `roundPoly`, by recursion on `ν` through folds; the sum relation (F1,
  `roundPoly_endpoints`) and the value at the challenge (F2, `roundPoly_eval_self`), the first and
  last partial sums.
* **The verifier's running claims** with round messages in coefficient form `(c_0, c_2)`
  (`nextClaim`, `claims`), the bad rounds (`RoundBad`) and their count over the image of any
  injection into `K` (`card_roundBad_le`).
* **The covering lemma** (`roundMask_surjective`): with the weight `popcount − Λ(r)`, the round
  polynomials of tables cover every consistent family of quadratics.
-/

namespace GordieHowe.PolyTest.Fold

open Polynomial
open scoped NNReal

variable {K : Type} [Field K] {ν nw : ℕ}

/-! ### Halves -/

/-- **The index `b` in the lower half** of `Fin (2 ^ (ν + 1))`. -/
def lo (b : Fin (2 ^ ν)) : Fin (2 ^ (ν + 1)) :=
  ⟨b.val, by have := b.isLt; rw [pow_succ]; omega⟩

/-- **The index `2^ν + b` in the upper half** of `Fin (2 ^ (ν + 1))`. -/
def hi (b : Fin (2 ^ ν)) : Fin (2 ^ (ν + 1)) :=
  ⟨2 ^ ν + b.val, by have := b.isLt; rw [pow_succ]; omega⟩

/-- The value of a lower-half index. -/
@[simp] theorem val_lo (b : Fin (2 ^ ν)) : (lo b).val = b.val := rfl

/-- The value of an upper-half index. -/
@[simp] theorem val_hi (b : Fin (2 ^ ν)) : (hi b).val = 2 ^ ν + b.val := rfl

/-- A sum over `Fin (2 ^ (ν + 1))` is the sum over its two halves. -/
theorem sum_halves {M : Type} [AddCommMonoid M] (f : Fin (2 ^ (ν + 1)) → M) :
    ∑ m, f m = ∑ b : Fin (2 ^ ν), (f (lo b) + f (hi b)) := by
  classical
  let g : ℕ → M := fun m => if h : m < 2 ^ (ν + 1) then f ⟨m, h⟩ else 0
  have hg : ∀ m : Fin (2 ^ (ν + 1)), g m.val = f m := fun m => by simp [g, m.isLt]
  have h1 : ∑ m, f m = ∑ m ∈ Finset.range (2 ^ ν + 2 ^ ν), g m := by
    rw [← two_mul, ← pow_succ', ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun m _ => (hg m).symm
  rw [h1, Finset.sum_range_add, Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range g,
    ← Fin.sum_univ_eq_sum_range (fun x => g (2 ^ ν + x))]
  congr 1
  · exact Finset.sum_congr rfl fun b _ => hg (lo b)
  · exact Finset.sum_congr rfl fun b _ => hg (hi b)

/-- A sum over `Fin (2 ^ 0)` is its one term. -/
theorem sum_pow_zero {M : Type} [AddCommMonoid M] (f : Fin (2 ^ 0) → M) :
    ∑ m, f m = f ⟨0, by norm_num⟩ :=
  Fintype.sum_eq_single _ fun m hm =>
    absurd (Fin.ext (by have h : m.val < 1 := m.isLt.trans_eq (by norm_num)
                        show m.val = 0; omega)) hm

/-- **The table with given halves**: `L` on the lower half, `H` on the upper half. -/
def ofHalves (L H : Fin (2 ^ ν) → K) : Fin (2 ^ (ν + 1)) → K :=
  fun m => if h : m.val < 2 ^ ν then L ⟨m.val, h⟩ else
    H ⟨m.val - 2 ^ ν, by
      have h1 := m.isLt; have h2 : 2 ^ (ν + 1) = 2 ^ ν * 2 := pow_succ 2 ν; omega⟩

omit [Field K] in
/-- The table with given halves on the lower half. -/
@[simp] theorem ofHalves_lo (L H : Fin (2 ^ ν) → K) (b : Fin (2 ^ ν)) :
    ofHalves L H (lo b) = L b := by
  simp [ofHalves, b.isLt]

omit [Field K] in
/-- The table with given halves on the upper half. -/
@[simp] theorem ofHalves_hi (L H : Fin (2 ^ ν) → K) (b : Fin (2 ^ ν)) :
    ofHalves L H (hi b) = H b := by
  simp [ofHalves]

/-! ### Weights and extensions -/

/-- **The equality weight** of the index `m` at `r`: `Π_l (r_l` if bit `ν − 1 − l` of `m` is set,
else `1 − r_l)`. -/
def eqWeight (r : Fin ν → K) (m : ℕ) : K :=
  ∏ l : Fin ν, if m.testBit (Fin.rev l).val then r l else 1 - r l

/-- **The multilinear extension** of the table `t` at `r`: `Σ_m eq(r, m) · t m`. -/
def mle (t : Fin (2 ^ ν) → K) (r : Fin ν → K) : K :=
  ∑ m, eqWeight r m.val * t m

variable (ν) in
/-- **The number of set bits** of `m` below `ν`, in `K`. -/
def popcount (m : ℕ) : K :=
  ((Finset.univ.filter fun l : Fin ν => m.testBit l.val).card : K)

/-- **The linear form** `r_0 + … + r_(ν−1)`, the extension of `popcount` (`mle_popcount`). -/
def linear (r : Fin ν → K) : K :=
  ∑ l, r l

/-- **The fold of the first variable at `x`**: entry `b` is `(1 − x) t[b] + x t[2^ν + b]`. -/
def fold (x : K) (t : Fin (2 ^ (ν + 1)) → K) : Fin (2 ^ ν) → K :=
  fun b => (1 - x) * t (lo b) + x * t (hi b)

/-- The equality weight of a lower-half index. -/
theorem eqWeight_lo (r : Fin (ν + 1) → K) (b : Fin (2 ^ ν)) :
    eqWeight r b.val = (1 - r 0) * eqWeight (Fin.tail r) b.val := by
  unfold eqWeight
  rw [Fin.prod_univ_succ]
  congr 1
  · simp [Nat.testBit_lt_two_pow b.isLt]
  · refine Finset.prod_congr rfl fun l _ => ?_
    have : (Fin.rev l.succ).val = (Fin.rev l).val := by simp [Fin.val_rev]
    simp only [this, Fin.tail]

/-- The equality weight of an upper-half index. -/
theorem eqWeight_hi (r : Fin (ν + 1) → K) (b : Fin (2 ^ ν)) :
    eqWeight r (2 ^ ν + b.val) = r 0 * eqWeight (Fin.tail r) b.val := by
  unfold eqWeight
  rw [Fin.prod_univ_succ]
  congr 1
  · simp [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow b.isLt]
  · refine Finset.prod_congr rfl fun l _ => ?_
    have : (Fin.rev l.succ).val = (Fin.rev l).val := by simp [Fin.val_rev]
    have hl : (Fin.rev l).val < ν := (Fin.rev l).isLt
    simp only [this, Fin.tail, Nat.testBit_two_pow_add_gt hl]

/-- **The extension read through the fold** of the first variable at its challenge. -/
theorem mle_fold (t : Fin (2 ^ (ν + 1)) → K) (r : Fin (ν + 1) → K) :
    mle t r = mle (fold (r 0) t) (Fin.tail r) := by
  unfold mle
  rw [sum_halves]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [val_lo, val_hi, eqWeight_lo, eqWeight_hi, fold]
  ring

/-- The extension of a table plus a constant. -/
theorem mle_add_const (f : Fin (2 ^ ν) → K) (c : K) (r : Fin ν → K) :
    mle (fun m => f m + c) r = mle f r + c * mle (fun _ => (1 : K)) r := by
  simp only [mle, mul_add, Finset.sum_add_distrib, Finset.mul_sum, mul_one]
  congr 1
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The extension of the constant table `1` is `1`. -/
theorem mle_one (r : Fin ν → K) : mle (fun _ => (1 : K)) r = 1 := by
  induction ν with
  | zero => simp [mle, eqWeight]
  | succ ν ih =>
    rw [mle_fold]
    have : fold (r 0) (fun _ : Fin (2 ^ (ν + 1)) => (1 : K)) = fun _ => 1 := by
      funext b; simp [fold]
    rw [this, ih]

/-- The extension of a sum of tables is the sum of the extensions. -/
theorem mle_add {ν : ℕ} (f g : Fin (2 ^ ν) → K) (r : Fin ν → K) :
    mle (fun m => f m + g m) r = mle f r + mle g r := by
  simp only [mle, mul_add, Finset.sum_add_distrib]

/-- The extension of a multiple of a table. -/
theorem mle_mul {ν : ℕ} (c : K) (f : Fin (2 ^ ν) → K) (r : Fin ν → K) :
    mle (fun m => c * f m) r = c * mle f r := by
  simp only [mle, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

/-- The extension of a constant table. -/
theorem mle_const {ν : ℕ} (c : K) (r : Fin ν → K) :
    mle (fun _ => c) r = c := by
  have := mle_mul c (fun _ => (1 : K)) r
  simp only [mul_one] at this
  rw [this, mle_one, mul_one]

/-- The extension of a padded table against the cube positions. -/
theorem mle_zeroExtend {d ν : ℕ} (hd : d ≤ 2 ^ ν) (t : Fin d → K)
    (r : Fin ν → K) :
    mle (CoordSumcheck.zeroExtend ν t) r = ∑ m : Fin d, eqWeight r m.val * t m :=
  CoordSumcheck.sum_mul_zeroExtend hd (fun b => eqWeight r b.val) t

/-- The index `0` has no set bits. -/
theorem popcount_zero : popcount (K := K) ν 0 = 0 := by
  simp [popcount]

/-- The index `1` has one set bit when there is a variable. -/
theorem popcount_one (h : 0 < ν) : popcount (K := K) ν 1 = 1 := by
  have hset : (Finset.univ.filter fun l : Fin ν => (1 : ℕ).testBit l.val) = {⟨0, h⟩} := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hl
      by_contra hne
      have hpos : 0 < l.val := Nat.pos_of_ne_zero fun e => hne (Fin.ext e)
      rw [Nat.testBit_lt_two_pow (Nat.one_lt_two_pow hpos.ne')] at hl
      exact absurd hl (by decide)
    · rintro rfl
      show Nat.testBit 1 0 = true
      rfl
  simp [popcount, hset]

/-- The number of set bits of a lower-half index. -/
theorem popcount_lo (b : Fin (2 ^ ν)) : popcount (K := K) (ν + 1) b.val = popcount ν b.val := by
  unfold popcount
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  simp [Nat.testBit_lt_two_pow b.isLt]

/-- The number of set bits of an upper-half index. -/
theorem popcount_hi (b : Fin (2 ^ ν)) :
    popcount (K := K) (ν + 1) (2 ^ ν + b.val) = popcount ν b.val + 1 := by
  unfold popcount
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
  have h : ∀ i : Fin ν, (2 ^ ν + b.val).testBit i.val = b.val.testBit i.val :=
    fun i => Nat.testBit_two_pow_add_gt i.isLt _
  simp [h, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow b.isLt]

/-- The extension of `popcount` is `linear`. -/
theorem mle_popcount (r : Fin ν → K) : mle (fun m => popcount ν m.val) r = linear r := by
  induction ν with
  | zero => simp [mle, popcount, linear]
  | succ ν ih =>
    rw [mle_fold]
    have : fold (r 0) (fun m : Fin (2 ^ (ν + 1)) => popcount (ν + 1) m.val) =
        fun b => popcount ν b.val + r 0 := by
      funext b
      simp only [fold, val_lo, val_hi, popcount_lo, popcount_hi]
      ring
    rw [this, mle_add_const, ih, mle_one, linear, linear, Fin.sum_univ_succ]
    simp only [Fin.tail]
    ring

/-! ### The sumcheck of a sum of products -/

/-- **The fold of every table** at `x`. -/
def foldAll (x : K) (W : Fin nw → Fin (2 ^ (ν + 1)) → K) : Fin nw → Fin (2 ^ ν) → K :=
  fun q => fold x (W q)

/-- **The linear polynomial** with value `a` at `0` and `b` at `1`. -/
noncomputable def line (a b : K) : K[X] := C (b - a) * X + C a

/-- The value of a linear polynomial. -/
theorem eval_line (a b x : K) : (line a b).eval x = (1 - x) * a + x * b := by
  simp [line]; ring

/-- A linear polynomial has degree at most one. -/
theorem natDegree_line_le (a b : K) : (line a b).natDegree ≤ 1 :=
  natDegree_linear_le

/-- **The round polynomial of the first variable**: `Σ_q Σ_b` the product of the lines of `W_q`
and `t_q` between the halves. -/
noncomputable def firstPoly (W t : Fin nw → Fin (2 ^ (ν + 1)) → K) : K[X] :=
  ∑ q, ∑ b, line (W q (lo b)) (W q (hi b)) * line (t q (lo b)) (t q (hi b))

/-- The first round polynomial at `x` is the sum of the products of the folds at `x`. -/
theorem eval_firstPoly (W t : Fin nw → Fin (2 ^ (ν + 1)) → K) (x : K) :
    (firstPoly W t).eval x = ∑ q, ∑ b, fold x (W q) b * fold x (t q) b := by
  simp only [firstPoly, eval_finsetSum, eval_mul, eval_line, fold]

/-- The first round polynomial has degree at most two. -/
theorem natDegree_firstPoly_le (W t : Fin nw → Fin (2 ^ (ν + 1)) → K) :
    (firstPoly W t).natDegree ≤ 2 :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ => natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    natDegree_mul_le.trans (Nat.add_le_add (natDegree_line_le _ _) (natDegree_line_le _ _))

/-- **The round polynomials**, by recursion on the number of variables. -/
noncomputable def roundPolyAux : (ν : ℕ) → (Fin nw → Fin (2 ^ ν) → K) →
    (Fin nw → Fin (2 ^ ν) → K) → (Fin ν → K) → Fin ν → K[X]
  | 0, _, _, _, j => j.elim0
  | ν + 1, W, t, r, j => Fin.cases (motive := fun _ => K[X]) (firstPoly W t)
      (roundPolyAux ν (foldAll (r 0) W) (foldAll (r 0) t) (Fin.tail r)) j

/-- **The partial sums**, by recursion on the number of variables. -/
def partialSumAux : (ν : ℕ) → (Fin nw → Fin (2 ^ ν) → K) → (Fin nw → Fin (2 ^ ν) → K) →
    (Fin ν → K) → ℕ → K
  | 0, W, t, _, _ => ∑ q, ∑ m, W q m * t q m
  | _ + 1, W, t, _, 0 => ∑ q, ∑ m, W q m * t q m
  | ν + 1, W, t, r, j + 1 => partialSumAux ν (foldAll (r 0) W) (foldAll (r 0) t) (Fin.tail r) j

/-- **The partial sum before round `j`**: `Σ_q W̃_q · t̃_q` with the variables before `j` at their
challenges and the others summed over the cube. -/
def partialSum (W t : Fin nw → Fin (2 ^ ν) → K) (r : Fin ν → K) (j : ℕ) : K :=
  partialSumAux ν W t r j

/-- **The round polynomial of round `j`**: `Σ_q W̃_q · t̃_q` with variable `j` free, the earlier
ones at their challenges and the later ones summed. -/
noncomputable def roundPoly (W t : Fin nw → Fin (2 ^ ν) → K) (r : Fin ν → K) (j : Fin ν) :
    K[X] :=
  roundPolyAux ν W t r j

/-- The first round polynomial. -/
theorem roundPoly_zero (W t : Fin nw → Fin (2 ^ (ν + 1)) → K) (r : Fin (ν + 1) → K) :
    roundPoly W t r 0 = firstPoly W t := rfl

/-- The later round polynomials are those of the folded tables. -/
theorem roundPoly_succ (W t : Fin nw → Fin (2 ^ (ν + 1)) → K) (r : Fin (ν + 1) → K)
    (j : Fin ν) :
    roundPoly W t r j.succ = roundPoly (foldAll (r 0) W) (foldAll (r 0) t) (Fin.tail r) j := rfl

/-- The later partial sums are those of the folded tables. -/
theorem partialSum_succ (W t : Fin nw → Fin (2 ^ (ν + 1)) → K) (r : Fin (ν + 1) → K) (j : ℕ) :
    partialSum W t r (j + 1) = partialSum (foldAll (r 0) W) (foldAll (r 0) t) (Fin.tail r) j :=
  rfl

variable (W t : Fin nw → Fin (2 ^ ν) → K)

/-- The first partial sum is the sum of the products over the cube. -/
theorem partialSum_zero (r : Fin ν → K) :
    partialSum W t r 0 = ∑ q, ∑ m, W q m * t q m := by
  cases ν <;> rfl

/-- The last partial sum is the product of the extensions at `r`. -/
theorem partialSum_last (r : Fin ν → K) :
    partialSum W t r ν = ∑ q, mle (W q) r * mle (t q) r := by
  induction ν with
  | zero =>
    show ∑ q, ∑ m, W q m * t q m = _
    simp [mle, eqWeight]
  | succ ν ih =>
    rw [partialSum_succ, ih]
    simp only [mle_fold (W _), mle_fold (t _), foldAll]

/-- The partial sum before round `j` reads only the challenges before `j`. -/
theorem partialSum_congr {r r' : Fin ν → K} {j : ℕ} (h : ∀ v : Fin ν, v.val < j → r v = r' v) :
    partialSum W t r j = partialSum W t r' j := by
  induction ν generalizing j with
  | zero => rfl
  | succ ν ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [partialSum_succ, partialSum_succ, h 0 (Nat.succ_pos _)]
      exact ih _ _ fun v hv => h v.succ (by simpa using hv)

/-- The round polynomial of round `j` reads only the challenges before `j`. -/
theorem roundPoly_congr {r r' : Fin ν → K} {j : Fin ν} (h : ∀ v : Fin ν, v < j → r v = r' v) :
    roundPoly W t r j = roundPoly W t r' j := by
  induction ν with
  | zero => exact j.elim0
  | succ ν ih =>
    revert h
    refine Fin.cases (fun _ => rfl) (fun i h => ?_) j
    rw [roundPoly_succ, roundPoly_succ, h 0 (Fin.succ_pos _)]
    exact ih _ _ fun v hv => h v.succ (Fin.succ_lt_succ_iff.mpr hv)

/-- The round polynomials have degree at most two. -/
theorem natDegree_roundPoly_le (r : Fin ν → K) (j : Fin ν) :
    (roundPoly W t r j).natDegree ≤ 2 := by
  induction ν with
  | zero => exact j.elim0
  | succ ν ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · exact natDegree_firstPoly_le W t
    · rw [roundPoly_succ]; exact ih _ _ _ _

/-- **F1, the sum relation**: the round polynomial at `0` and `1` sums to the partial sum. -/
theorem roundPoly_endpoints (r : Fin ν → K) (j : Fin ν) :
    (roundPoly W t r j).eval 0 + (roundPoly W t r j).eval 1 = partialSum W t r j := by
  induction ν with
  | zero => exact j.elim0
  | succ ν ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [roundPoly_zero, eval_firstPoly, eval_firstPoly, ← Finset.sum_add_distrib,
        Fin.val_zero, partialSum_zero]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [← Finset.sum_add_distrib, sum_halves]
      exact Finset.sum_congr rfl fun b _ => by simp [fold]
    · rw [roundPoly_succ, ih, Fin.val_succ, partialSum_succ]

/-- **F2, the value at the challenge**: the round polynomial at `r_j` is the next partial sum. -/
theorem roundPoly_eval_self (r : Fin ν → K) (j : Fin ν) :
    (roundPoly W t r j).eval (r j) = partialSum W t r (j.val + 1) := by
  induction ν with
  | zero => exact j.elim0
  | succ ν ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [roundPoly_zero, eval_firstPoly, Fin.val_zero, partialSum_succ, partialSum_zero]
      rfl
    · rw [roundPoly_succ, Fin.val_succ, partialSum_succ, ← ih]
      rfl

/-! ### Linearity and coefficients of the round polynomials -/

/-- The fold of a linear combination of tables. -/
theorem fold_linComb (x a b : K) (t t' : Fin (2 ^ (ν + 1)) → K) :
    fold x (fun m => a * t m + b * t' m) = fun m => a * fold x t m + b * fold x t' m := by
  funext m
  simp only [fold]
  ring

/-- The line through a linear combination of values. -/
theorem line_linComb (a b x1 x2 y1 y2 : K) :
    line (a * x1 + b * y1) (a * x2 + b * y2) = C a * line x1 x2 + C b * line y1 y2 := by
  simp only [line, map_add, map_mul, map_sub]
  ring

/-- The product of two lines, by coefficients. -/
theorem line_mul_line (a b c d : K) :
    line a b * line c d = C ((b - a) * (d - c)) * X ^ 2 + C ((b - a) * c + a * (d - c)) * X +
      C (a * c) := by
  simp only [line, map_mul, map_add, map_sub]
  ring

/-- **The round polynomials are linear in the tables.** -/
theorem roundPoly_linComb_tables (W t t' : Fin nw → Fin (2 ^ ν) → K) (a b : K) (r : Fin ν → K)
    (j : Fin ν) :
    roundPoly W (fun q m => a * t q m + b * t' q m) r j =
      C a * roundPoly W t r j + C b * roundPoly W t' r j := by
  induction ν with
  | zero => exact j.elim0
  | succ ν ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [roundPoly_zero, firstPoly, line_linComb, mul_add, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ => by ring
    · rw [roundPoly_succ, roundPoly_succ, roundPoly_succ]
      have h : foldAll (r 0) (fun q m => a * t q m + b * t' q m) =
          fun q m => a * foldAll (r 0) t q m + b * foldAll (r 0) t' q m := by
        funext q
        exact fold_linComb _ _ _ _ _
      rw [h, ih]

/-- **The round polynomials are linear in the weights.** -/
theorem roundPoly_linComb_weights (W W' t : Fin nw → Fin (2 ^ ν) → K) (a b : K) (r : Fin ν → K)
    (j : Fin ν) :
    roundPoly (fun q m => a * W q m + b * W' q m) t r j =
      C a * roundPoly W t r j + C b * roundPoly W' t r j := by
  induction ν with
  | zero => exact j.elim0
  | succ ν ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [roundPoly_zero, firstPoly, line_linComb, add_mul, Finset.sum_add_distrib,
        Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun b _ => by ring
    · rw [roundPoly_succ, roundPoly_succ, roundPoly_succ]
      have h : foldAll (r 0) (fun q m => a * W q m + b * W' q m) =
          fun q m => a * foldAll (r 0) W q m + b * foldAll (r 0) W' q m := by
        funext q
        exact fold_linComb _ _ _ _ _
      rw [h, ih]

/-- **The round polynomials are the sums of the rows' round polynomials.** -/
theorem roundPoly_eq_sum (W t : Fin nw → Fin (2 ^ ν) → K) (r : Fin ν → K) (j : Fin ν) :
    roundPoly W t r j = ∑ q, roundPoly (fun _ : Fin 1 => W q) (fun _ => t q) r j := by
  induction ν with
  | zero => exact j.elim0
  | succ ν ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [roundPoly_zero, firstPoly, Finset.univ_unique, Finset.sum_singleton]
    · rw [roundPoly_succ, ih]
      exact Finset.sum_congr rfl fun q _ => rfl

/-- The round polynomials of a zero table vanish. -/
theorem roundPoly_zero_table (W : Fin nw → Fin (2 ^ ν) → K) (r : Fin ν → K) (j : Fin ν) :
    roundPoly W (fun _ _ => 0) r j = 0 := by
  have h := roundPoly_linComb_tables W (fun _ _ => 0) (fun _ _ => 0) 0 0 r j
  simp only [mul_zero, add_zero, map_zero, zero_mul] at h
  exact h

/-- The round coefficients, by recursion on the number of variables. -/
def roundCoeffsAux : (ν : ℕ) → (Fin nw → Fin (2 ^ ν) → K) → (Fin nw → Fin (2 ^ ν) → K) →
    (Fin ν → K) → Fin ν → K × K
  | 0, _, _, _, j => j.elim0
  | ν + 1, W, t, r, j => Fin.cases (motive := fun _ => K × K)
      (∑ q, ∑ b, W q (lo b) * t q (lo b),
        ∑ q, ∑ b, (W q (hi b) - W q (lo b)) * (t q (hi b) - t q (lo b)))
      (roundCoeffsAux ν (foldAll (r 0) W) (foldAll (r 0) t) (Fin.tail r)) j

/-- **The coefficients `(c_0, c_2)` of the round polynomial of round `j`**, computed from the
tables by folds: `O(nw · 2^ν)` field operations per round. -/
def roundCoeffs (W t : Fin nw → Fin (2 ^ ν) → K) (r : Fin ν → K) (j : Fin ν) : K × K :=
  roundCoeffsAux ν W t r j

/-- The round coefficients are the coefficients of the round polynomial at `0` and `2`. -/
theorem roundCoeffs_eq (W t : Fin nw → Fin (2 ^ ν) → K) (r : Fin ν → K) (j : Fin ν) :
    roundCoeffs W t r j = ((roundPoly W t r j).coeff 0, (roundPoly W t r j).coeff 2) := by
  induction ν with
  | zero => exact j.elim0
  | succ ν ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [roundCoeffs, roundCoeffsAux, Fin.cases_zero, roundPoly_zero, firstPoly,
        line_mul_line, finsetSum_coeff, coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      simp
    · exact ih _ _ _ _

/-! ### The verifier's running claims -/

/-- **One round's update** from the round message `(c_0, c_2)`: the quadratic
`c_0 + c_1 X + c_2 X²` with `c_1 = claim − 2 c_0 − c_2` (so that its values at `0` and `1` sum to
the claim), at `x`. -/
def nextClaim (claim : K) (c : K × K) (x : K) : K :=
  c.1 + (claim - 2 * c.1 - c.2) * x + c.2 * x ^ 2

/-- **The verifier's running claims** from the input claim `c0`, the round messages and the
challenges: entry `j` is the claim before round `j`, the last entry the claim after the rounds. -/
def claims (c0 : K) (msg : Fin ν → K × K) (r : Fin ν → K) : Fin (ν + 1) → K :=
  Fin.induction c0 fun i c => nextClaim c (msg i) (r i)

/-- The claim after round `i` is the update of the claim before it. -/
theorem claims_succ (c0 : K) (msg : Fin ν → K × K) (r : Fin ν → K) (i : Fin ν) :
    claims c0 msg r i.succ = nextClaim (claims c0 msg r i.castSucc) (msg i) (r i) := by
  simp only [claims, Fin.induction_succ]

/-- The claim before round `j` reads only the messages and challenges before `j`. -/
theorem claims_congr (c0 : K) {msg msg' : Fin ν → K × K} {r r' : Fin ν → K} (j : Fin (ν + 1))
    (hm : ∀ v : Fin ν, v.val < j.val → msg v = msg' v)
    (hr : ∀ v : Fin ν, v.val < j.val → r v = r' v) :
    claims c0 msg r j = claims c0 msg' r' j := by
  induction j using Fin.induction with
  | zero => rfl
  | succ i ih =>
    have hi : i.val < i.succ.val := by simp
    rw [claims_succ, claims_succ, ih (fun v hv => hm v (by simp at hv ⊢; omega))
      (fun v hv => hr v (by simp at hv ⊢; omega)), hm i hi, hr i hi]

/-- **Round `j` is bad**: its incoming claim is not the partial sum and its outgoing claim is. -/
def RoundBad (c0 : K) (msg : Fin ν → K × K) (r : Fin ν → K) (j : Fin ν) : Prop :=
  claims c0 msg r j.castSucc ≠ partialSum W t r j ∧
    claims c0 msg r j.succ = partialSum W t r (j.val + 1)

/-- **The quadratic of the round message** `(c_0, c_2)` with incoming claim `c`. -/
noncomputable def respPoly (c : K) (m : K × K) : K[X] :=
  C m.2 * X ^ 2 + C (c - 2 * m.1 - m.2) * X + C m.1

/-- The quadratic of a round message at `x` is the update at `x`. -/
theorem eval_respPoly (c : K) (m : K × K) (x : K) : (respPoly c m).eval x = nextClaim c m x := by
  simp [respPoly, nextClaim]; ring

/-- **The coefficient-form round rule** (`GordieHowe.Sumcheck.Rule`): the message `(c_0, c_2)` with
incoming claim `c` is `respPoly c m`, read back as `p(0) + p(1)`. -/
noncomputable def foldRule : Sumcheck.Rule K (K × K) where
  resp := respPoly
  read := (leval (0 : K) + leval (1 : K)).toAddMonoidHom
  natDegree_resp _ _ := natDegree_quadratic_le
  read_resp c m := by
    change (respPoly c m).eval 0 + (respPoly c m).eval 1 = c
    rw [eval_respPoly, eval_respPoly, nextClaim, nextClaim]
    ring

/-- **The update reads a quadratic off its coefficients**: for `p` of degree at most two, the
update from `p(0) + p(1)` with the message `(p_0, p_2)` at `x` is `p(x)`. -/
theorem nextClaim_coeff {p : K[X]} (hp : p.natDegree ≤ 2) (x : K) :
    nextClaim (p.eval 0 + p.eval 1) (p.coeff 0, p.coeff 2) x = p.eval x := by
  have h : ∀ y : K, p.eval y = p.coeff 0 + p.coeff 1 * y + p.coeff 2 * y ^ 2 := fun y => by
    rw [eval_eq_sum_range' (n := 3) (by omega)]
    simp [Finset.sum_range_succ]
  rw [h 0, h 1, h x, nextClaim]
  ring

/-- **The honest running claims are the partial sums**: from the sum over the cube, the messages
`roundCoeffs` carry every claim to the partial sum. -/
theorem claims_roundCoeffs (W t : Fin nw → Fin (2 ^ ν) → K) (r : Fin ν → K) (j : Fin (ν + 1)) :
    claims (∑ q, ∑ m, W q m * t q m) (fun i => roundCoeffs W t r i) r j = partialSum W t r j := by
  induction j using Fin.induction with
  | zero => exact (partialSum_zero W t r).symm
  | succ i ih =>
    rw [claims_succ, ih, Fin.val_castSucc, roundCoeffs_eq, ← roundPoly_endpoints,
      nextClaim_coeff (natDegree_roundPoly_le W t r i), roundPoly_eval_self, Fin.val_succ]

/-- **At most two challenges make round `j` bad**, among the challenges drawn from any finite
type `C'` embedded in `K` (all of `K`, or `K` without `1`). -/
theorem card_roundBad_le {C' : Type} [Fintype C'] (e : C' ↪ K) (c0 : K) (msg : Fin ν → K × K)
    (r : Fin ν → K) (j : Fin ν)
    [DecidablePred fun x : C' => RoundBad W t c0 msg (Function.update r j (e x)) j] :
    ((Finset.univ.filter fun x : C' => RoundBad W t c0 msg (Function.update r j (e x)) j).card :
      ℝ≥0) ≤ (2 / Fintype.card C' : ℝ≥0) * Fintype.card C' := by
  classical
  have hlt : ∀ x : K, ∀ v : Fin ν, v.val < j.val → Function.update r j x v = r v :=
    fun x v hv => Function.update_of_ne (fun h => by rw [h] at hv; exact lt_irrefl _ hv) _ _
  set c := claims c0 msg r j.castSucc
  have hc : ∀ x, claims c0 msg (Function.update r j x) j.castSucc = c := fun x =>
    claims_congr c0 j.castSucc (fun _ _ => rfl) fun v hv => hlt x v (by simpa using hv)
  have hT : ∀ x, partialSum W t (Function.update r j x) j = partialSum W t r j :=
    fun x => partialSum_congr W t (hlt x)
  have hR : ∀ x, roundPoly W t (Function.update r j x) j = roundPoly W t r j :=
    fun x => roundPoly_congr W t fun v hv => hlt x v hv
  refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun x hx => ?_))
    ((foldRule (K := K)).card_bad_le e (roundPoly W t r j) (natDegree_roundPoly_le W t r j) c
      (msg j))
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hx).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, And.intro ?_ ?_⟩
  · change c ≠ (roundPoly W t r j).eval 0 + (roundPoly W t r j).eval 1
    rw [roundPoly_endpoints]
    rw [hc, hT] at h1
    exact h1
  · change (respPoly c (msg j)).eval (e x) = (roundPoly W t r j).eval (e x)
    rw [claims_succ, hc, Function.update_self, ← roundPoly_eval_self, hR,
      Function.update_self, ← eval_respPoly] at h2
    exact h2

/-- **The round count for any event implying a bad round**: at most two challenges of `C'` satisfy
an event `B` that implies round `j` bad at the updated challenges. -/
theorem card_roundBad_le_of_imp {C' : Type} [Fintype C'] (e : C' ↪ K) (c0 : K)
    (msg : Fin ν → K × K) (r : Fin ν → K) (j : Fin ν) (B : C' → Prop) [DecidablePred B]
    (hB : ∀ x, B x → RoundBad W t c0 msg (Function.update r j (e x)) j) :
    ((Finset.univ.filter B).card : ℝ≥0) ≤ (2 / Fintype.card C' : ℝ≥0) * Fintype.card C' := by
  classical
  exact le_trans (Nat.cast_le.mpr (Finset.card_le_card fun x hx => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, hB x (Finset.mem_filter.mp hx).2⟩)) (card_roundBad_le W t e c0 msg r j)

/-- **Soundness of the rounds**: when the last claim is the product of the extensions at `r`, the
input claim is the sum over the cube, or some round is bad. -/
theorem sound (c0 : K) (msg : Fin ν → K × K) (r : Fin ν → K)
    (h : claims c0 msg r (Fin.last ν) = ∑ q, mle (W q) r * mle (t q) r) :
    c0 = ∑ q, ∑ m, W q m * t q m ∨ ∃ j, RoundBad W t c0 msg r j := by
  suffices key : ∀ j : Fin (ν + 1),
      claims c0 msg r j = partialSum W t r j ∨ ∃ i, RoundBad W t c0 msg r i by
    rcases key 0 with h0 | hb
    · exact Or.inl (by rw [← partialSum_zero W t r]; exact h0)
    · exact Or.inr hb
  intro j
  induction j using Fin.reverseInduction with
  | last => exact Or.inl (by rw [h, Fin.val_last, partialSum_last])
  | cast i ih =>
    rcases ih with hs | hb
    · by_cases hi : claims c0 msg r i.castSucc = partialSum W t r i
      · exact Or.inl hi
      · exact Or.inr ⟨i, hi, by simpa using hs⟩
    · exact Or.inr hb

/-! ### Vanishing extensions -/

/-- **The extension of `t` vanishes after the first `j` challenges of `r`**: it is zero at every
point that agrees with `r` on the variables below `j`. At `j = 0` the extension vanishes
everywhere; at `j = ν` it vanishes at `r`. -/
def Doomed (t : Fin (2 ^ ν) → K) (r : Fin ν → K) (j : ℕ) : Prop :=
  ∀ r' : Fin ν → K, (∀ v : Fin ν, v.val < j → r' v = r v) → mle t r' = 0

/-- **A table whose extension vanishes everywhere is zero.** -/
theorem eq_zero_of_mle_eq_zero : ∀ {n : ℕ} (t : Fin (2 ^ n) → K), (∀ r, mle t r = 0) → t = 0
  | 0, t, h => by
    haveI : Subsingleton (Fin (2 ^ 0)) := Fin.subsingleton_iff_le_one.mpr (by norm_num)
    funext m
    have := h Fin.elim0
    rw [mle, Fintype.sum_subsingleton _ m] at this
    simpa [eqWeight] using this
  | n + 1, t, h => by
    have hf : ∀ x, fold x t = 0 := fun x =>
      eq_zero_of_mle_eq_zero (fold x t) fun r => by
        have := h (Fin.cons x r)
        rwa [mle_fold, Fin.cons_zero, Fin.tail_cons] at this
    funext m
    by_cases hm : m.val < 2 ^ n
    · have e : lo ⟨m.val, hm⟩ = m := Fin.ext rfl
      have := congrFun (hf 0) ⟨m.val, hm⟩
      simp only [fold, sub_zero, one_mul, zero_mul, add_zero, e, Pi.zero_apply] at this
      simpa using this
    · have hlt : m.val - 2 ^ n < 2 ^ n := by
        have : m.val < 2 ^ n * 2 := lt_of_lt_of_eq m.isLt (pow_succ 2 n)
        omega
      have e : hi ⟨m.val - 2 ^ n, hlt⟩ = m := Fin.ext (by
        show 2 ^ n + (m.val - 2 ^ n) = m.val
        omega)
      have := congrFun (hf 1) ⟨m.val - 2 ^ n, hlt⟩
      simp only [fold, sub_self, zero_mul, zero_add, one_mul, e, Pi.zero_apply] at this
      simpa using this

/-- An extension vanishes after no challenge exactly when the table is zero. -/
theorem doomed_zero_iff (t : Fin (2 ^ ν) → K) (r : Fin ν → K) :
    Doomed t r 0 ↔ t = 0 := by
  constructor
  · intro h
    exact eq_zero_of_mle_eq_zero t fun r' => h r' fun v hv => absurd hv (Nat.not_lt_zero _)
  · rintro rfl r' _
    simp [mle]

/-- An extension vanishes after all `ν` challenges exactly when it vanishes at `r`. -/
theorem doomed_last_iff (t : Fin (2 ^ ν) → K) (r : Fin ν → K) :
    Doomed t r ν ↔ mle t r = 0 := by
  constructor
  · intro h
    exact h r fun _ _ => rfl
  · intro h r' hr'
    rw [show r' = r from funext fun v => hr' v v.isLt]
    exact h

/-- Whether the extension vanishes after the first `j` challenges reads those challenges only. -/
theorem doomed_congr (t : Fin (2 ^ ν) → K) {r r' : Fin ν → K} {j : ℕ}
    (h : ∀ v : Fin ν, v.val < j → r v = r' v) : Doomed t r j ↔ Doomed t r' j := by
  constructor
  · intro hd r'' h'
    exact hd r'' fun v hv => (h' v hv).trans (h v hv).symm
  · intro hd r'' h'
    exact hd r'' fun v hv => (h' v hv).trans (h v hv)

/-- The equality weight is affine in each challenge. -/
theorem eqWeight_update (r : Fin ν → K) (j : Fin ν) (x : K) (m : ℕ) :
    eqWeight (Function.update r j x) m =
      (1 - x) * eqWeight (Function.update r j 0) m + x * eqWeight (Function.update r j 1) m := by
  unfold eqWeight
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  have hrest : ∀ y : K, ∏ l ∈ Finset.univ.erase j,
      (if m.testBit (Fin.rev l).val then Function.update r j y l else 1 - Function.update r j y l) =
      ∏ l ∈ Finset.univ.erase j, (if m.testBit (Fin.rev l).val then r l else 1 - r l) :=
    fun y => Finset.prod_congr rfl fun l hl => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
  rw [hrest x, hrest 0, hrest 1]
  simp only [Function.update_self]
  split_ifs <;> ring

/-- **The extension is affine in each challenge.** -/
theorem mle_update (t : Fin (2 ^ ν) → K) (r : Fin ν → K) (j : Fin ν) (x : K) :
    mle t (Function.update r j x) =
      (1 - x) * mle t (Function.update r j 0) + x * mle t (Function.update r j 1) := by
  unfold mle
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun m _ => by rw [eqWeight_update]; ring

/-- **One challenge dooms a live extension for at most one value**: for challenges drawn from any
finite type embedded in `K`, at most one value of challenge `j` makes an extension that does not
vanish after the first `j` challenges vanish after `j + 1`. -/
theorem card_doomed_step_le {C' : Type} [Fintype C'] (e : C' ↪ K) (t : Fin (2 ^ ν) → K)
    (r : Fin ν → K) (j : Fin ν) [DecidablePred fun x : C' =>
      ¬ Doomed t (Function.update r j (e x)) j.val ∧
        Doomed t (Function.update r j (e x)) (j.val + 1)] :
    (Finset.univ.filter fun x : C' =>
      ¬ Doomed t (Function.update r j (e x)) j.val ∧
        Doomed t (Function.update r j (e x)) (j.val + 1)).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr fun a ha b hb => ?_
  obtain ⟨hna, hda⟩ := (Finset.mem_filter.mp ha).2
  obtain ⟨-, hdb⟩ := (Finset.mem_filter.mp hb).2
  by_contra hab
  have hne : e a ≠ e b := fun h => hab (e.injective h)
  apply hna
  intro r' hr'
  have hag : ∀ y, ∀ v : Fin ν, v.val < j.val + 1 →
      Function.update r' j y v = Function.update r j y v := fun y v hv => by
    by_cases hvj : v = j
    · subst hvj
      simp
    · rw [Function.update_of_ne hvj, Function.update_of_ne hvj]
      have hlt : v.val < j.val := by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with h | h
        · exact h
        · exact absurd (Fin.ext h) hvj
      simpa [Function.update_of_ne hvj] using hr' v hlt
  have h1 := hda _ (hag (e a))
  have h2 := hdb _ (hag (e b))
  rw [mle_update] at h1 h2
  rw [show r' = Function.update r' j (r' j) from (Function.update_eq_self j r').symm, mle_update]
  have hsub : e b - e a ≠ 0 := sub_ne_zero.mpr hne.symm
  have hAB : mle t (Function.update r' j 0) = mle t (Function.update r' j 1) := by
    have h3 : (e b - e a) * (mle t (Function.update r' j 0) - mle t (Function.update r' j 1)) =
        0 := by linear_combination h1 - h2
    linear_combination (mul_eq_zero.mp h3).resolve_left hsub
  have hA : mle t (Function.update r' j 0) = 0 := by linear_combination h1 + (e a) * hAB
  rw [← hAB, hA]
  ring

/-! ### The covering lemma -/

/-- **The covering weight** `ω = Λ − Λ(r)` as a table: `popcount m − linear r`. -/
def omega (r : Fin ν → K) : Fin (2 ^ ν) → K :=
  fun m => popcount ν m.val - linear r

/-- The covering weight folds to the covering weight of the remaining challenges. -/
theorem fold_omega (r : Fin (ν + 1) → K) : fold (r 0) (omega r) = omega (Fin.tail r) := by
  funext b
  simp only [fold, omega, val_lo, val_hi, popcount_lo, popcount_hi, linear, Fin.sum_univ_succ,
    Fin.tail]
  ring

/-- **The consistent round polynomials at `r`**: degree at most two, the sum relation between
consecutive rounds, and the last one vanishing at its challenge. -/
def Consistent (r : Fin ν → K) (p : Fin ν → K[X]) : Prop :=
  (∀ j, (p j).natDegree ≤ 2) ∧
    (∀ i j : Fin ν, j.val = i.val + 1 → (p j).eval 0 + (p j).eval 1 = (p i).eval (r i)) ∧
    ∀ j : Fin ν, j.val + 1 = ν → (p j).eval (r j) = 0

/-- The consistent families restrict to the rounds after the first. -/
theorem Consistent.tail {r : Fin (ν + 1) → K} {p : Fin (ν + 1) → K[X]} (hp : Consistent r p) :
    Consistent (Fin.tail r) (fun j => p j.succ) :=
  ⟨fun j => hp.1 j.succ, fun i j h => hp.2.1 i.succ j.succ (by simp [h]),
    fun j h => hp.2.2 j.succ (by simp [h])⟩

/-- A polynomial of degree at most two vanishing at `x` is `(X − x)(a X + b)`. -/
theorem exists_eq_mul_line {d : K[X]} (hd : d.natDegree ≤ 2) {x : K} (hx : d.eval x = 0) :
    ∃ a b : K, d = (X - C x) * (C a * X + C b) := by
  set q := d /ₘ (X - C x)
  have hq : (X - C x) * q = d := mul_divByMonic_eq_iff_isRoot.mpr hx
  have hqd : q.natDegree ≤ 1 := by
    rw [natDegree_divByMonic _ (monic_X_sub_C x), natDegree_X_sub_C]; omega
  refine ⟨q.coeff 1, q.coeff 0, ?_⟩
  rw [← hq, ← eq_X_add_C_of_natDegree_le_one hqd]

/-- The first round polynomial of the covering weight on a table with given halves, moved along
the kernel of the fold: `L + x s` and `H − (1 − x) s`. -/
theorem firstPoly_kernel (r : Fin (ν + 1) → K) (L H s : Fin (2 ^ ν) → K) :
    firstPoly (fun _ : Fin 1 => omega r)
        (fun _ => ofHalves (fun b => L b + r 0 * s b) (fun b => H b - (1 - r 0) * s b)) =
      firstPoly (fun _ : Fin 1 => omega r) (fun _ => ofHalves L H) -
        (X - C (r 0)) * ∑ b, C (s b) * (X - C (r 0) + C (omega (Fin.tail r) b)) := by
  have hw : ∀ b : Fin (2 ^ ν), line (omega r (lo b)) (omega r (hi b)) =
      X - C (r 0) + C (omega (Fin.tail r) b) := fun b => by
    simp only [line, omega, val_lo, val_hi, popcount_lo, popcount_hi, linear, Fin.sum_univ_succ,
      Fin.tail]
    simp only [map_sub, map_add, map_one]
    ring
  simp only [firstPoly, Finset.univ_unique, Finset.sum_singleton, ofHalves_lo, ofHalves_hi, hw,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [line, map_sub, map_add, map_mul, map_one]
  ring

/-- **The step of the covering lemma**: a preimage `(L, H)` of `S` under the fold at `r_0` is moved
along the kernel of the fold, at the first two indices, to a preimage whose first round polynomial
is any `p₀` of degree at most two with `p₀(r_0) = Σ_b ω'(b) S(b)`. -/
theorem exists_step (r : Fin (ν + 2) → K) (L H S : Fin (2 ^ (ν + 1)) → K)
    (hLH : ∀ b, (1 - r 0) * L b + r 0 * H b = S b) (p0 : K[X]) (hp0 : p0.natDegree ≤ 2)
    (hS : p0.eval (r 0) = ∑ b, omega (Fin.tail r) b * S b) :
    ∃ s : Fin (2 ^ (ν + 1)) → K, (∀ b : Fin (2 ^ (ν + 1)), 2 ≤ b.val → s b = 0) ∧
      firstPoly (fun _ : Fin 1 => omega r)
        (fun _ => ofHalves (fun b => L b + r 0 * s b) (fun b => H b - (1 - r 0) * s b)) = p0 := by
  classical
  set T0 := firstPoly (fun _ : Fin 1 => omega r) (fun _ => ofHalves L H)
  have hT0 : T0.eval (r 0) = ∑ b, omega (Fin.tail r) b * S b := by
    simp only [T0, eval_firstPoly, Finset.univ_unique, Finset.sum_singleton, fold_omega]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [fold, ofHalves_lo, ofHalves_hi, hLH]
  have hdeg : (p0 - T0).natDegree ≤ 2 :=
    (natDegree_sub_le _ _).trans (max_le hp0 (natDegree_firstPoly_le _ _))
  obtain ⟨a, b', hab⟩ := exists_eq_mul_line hdeg (by rw [eval_sub, hS, hT0, sub_self])
  have h2 : 1 < 2 ^ (ν + 1) := Nat.one_lt_two_pow (Nat.succ_ne_zero ν)
  set i0 : Fin (2 ^ (ν + 1)) := ⟨0, by omega⟩
  set i1 : Fin (2 ^ (ν + 1)) := ⟨1, h2⟩
  set e0 := omega (Fin.tail r) i0
  have he1 : omega (Fin.tail r) i1 = e0 + 1 := by
    simp only [e0, omega, i0, i1, popcount]
    have : (Finset.univ.filter fun l : Fin (ν + 1) => (1 : ℕ).testBit l.val) = {0} := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Nat.testBit_one_eq_true_iff_self_eq_zero, Fin.ext_iff, Fin.val_zero]
    simp [this]; ring
  set a1 := -b' + a * (e0 - r 0)
  set a0 := -a - a1
  refine ⟨fun b => if b = i0 then a0 else if b = i1 then a1 else 0, fun b hb => ?_, ?_⟩
  · have h0 : b ≠ i0 := fun h => by rw [h] at hb; simp [i0] at hb
    have h1 : b ≠ i1 := fun h => by rw [h] at hb; simp [i1] at hb
    simp [h0, h1]
  · rw [firstPoly_kernel]
    have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
    have hsum : ∑ b, C (if b = i0 then a0 else if b = i1 then a1 else 0) *
        (X - C (r 0) + C (omega (Fin.tail r) b)) =
        C a0 * (X - C (r 0) + C e0) + C a1 * (X - C (r 0) + C (e0 + 1)) := by
      rw [← he1, Finset.sum_eq_add i0 i1 hne (fun b _ hb => by simp [hb.1, hb.2])
        (by simp) (by simp)]
      simp [hne.symm, e0]
    rw [hsum, show p0 = T0 + (p0 - T0) by ring, hab]
    simp only [a0, a1, map_add, map_sub, map_neg, map_mul, map_one]
    ring

/-- The first round's sum relation, read on the tables of the later rounds. -/
theorem eval_first_eq {n : ℕ} {r : Fin (n + 2) → K} {p : Fin (n + 2) → K[X]}
    (hp : Consistent r p) {S : Fin (2 ^ (n + 1)) → K}
    (hS : roundPoly (fun _ : Fin 1 => omega (Fin.tail r)) (fun _ => S) (Fin.tail r) 0 =
      p (Fin.succ 0)) :
    (p 0).eval (r 0) = ∑ b, omega (Fin.tail r) b * S b := by
  rw [← hp.2.1 0 (Fin.succ 0) rfl, ← hS, roundPoly_endpoints, Fin.val_zero, partialSum_zero]
  simp

/-- The covering lemma on all tables, for `n + 1` variables. -/
theorem exists_table (n : ℕ) (r : Fin (n + 1) → K) (p : Fin (n + 1) → K[X])
    (hp : Consistent r p) :
    ∃ T : Fin (2 ^ (n + 1)) → K,
      ∀ j, roundPoly (fun _ : Fin 1 => omega r) (fun _ => T) r j = p j := by
  induction n with
  | zero =>
    obtain ⟨a, b, hab⟩ := exists_eq_mul_line (hp.1 0) (hp.2.2 0 rfl)
    refine ⟨ofHalves (fun _ => b) (fun _ => a + b), fun j => ?_⟩
    obtain rfl : j = 0 := Subsingleton.elim (α := Fin 1) _ _
    rw [roundPoly_zero, hab]
    simp only [firstPoly, Finset.univ_unique, Finset.sum_singleton, ofHalves_lo, ofHalves_hi]
    rw [sum_pow_zero]
    have hw0 : omega r (lo (⟨0, by norm_num⟩ : Fin (2 ^ 0))) = -r 0 := by
      simp [omega, popcount, linear]
    have hw1 : omega r (hi (⟨0, by norm_num⟩ : Fin (2 ^ 0))) = 1 - r 0 := by
      simp [omega, popcount, linear]
    rw [hw0, hw1]
    simp only [line, map_sub, map_neg, map_one, map_add]
    ring
  | succ n ih =>
    obtain ⟨S, hS⟩ := ih (Fin.tail r) (fun j => p j.succ) hp.tail
    have hsum := eval_first_eq hp (hS 0)
    by_cases hr : r 0 = 1
    · obtain ⟨s, -, hs⟩ := exists_step r (fun _ => 0) S S (fun b => by simp [hr]) (p 0) (hp.1 0)
        hsum
      refine ⟨ofHalves (fun b => 0 + r 0 * s b) (fun b => S b - (1 - r 0) * s b), fun j => ?_⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [roundPoly_zero]; exact hs
      · rw [roundPoly_succ, ← hS i]
        congr 1
        · funext _; exact fold_omega r
        · funext _ b; simp [foldAll, fold, hr]
    · have h1 : (1 : K) - r 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hr)
      obtain ⟨s, -, hs⟩ := exists_step r (fun b => S b / (1 - r 0)) (fun _ => 0) S
        (fun b => by field_simp; ring) (p 0) (hp.1 0) hsum
      refine ⟨ofHalves (fun b => S b / (1 - r 0) + r 0 * s b) (fun b => 0 - (1 - r 0) * s b),
        fun j => ?_⟩
      refine Fin.cases ?_ (fun i => ?_) j
      · rw [roundPoly_zero]; exact hs
      · rw [roundPoly_succ, ← hS i]
        congr 1
        · funext _; exact fold_omega r
        · funext _ b; simp only [foldAll, fold, ofHalves_lo, ofHalves_hi]; field_simp; ring

/-- **The covering lemma**: with weight `ω`, the round polynomials of the tables supported on the
first `κ` indices cover every consistent family, when `κ = 2^ν`, or when
`2^(ν−1) + 2 ≤ κ` and the first challenge is not `1`. -/
theorem roundMask_surjective {κ : ℕ} (hν : 0 < ν) (hκ : κ ≤ 2 ^ ν) (r : Fin ν → K)
    (hlay : κ = 2 ^ ν ∨ (2 ^ (ν - 1) + 2 ≤ κ ∧ r ⟨0, hν⟩ ≠ 1)) (p : Fin ν → K[X])
    (hp : Consistent r p) :
    ∃ T : Fin (2 ^ ν) → K, (∀ m, κ ≤ m.val → T m = 0) ∧
      ∀ j, roundPoly (fun _ : Fin 1 => omega r) (fun _ => T) r j = p j := by
  obtain ⟨n, rfl⟩ : ∃ n, ν = n + 1 := ⟨ν - 1, by omega⟩
  rcases hlay with rfl | ⟨hlo, hr⟩
  · obtain ⟨T, hT⟩ := exists_table n r p hp
    exact ⟨T, fun m hm => absurd m.isLt (by omega), hT⟩
  · cases n with
    | zero => simp at hlo; omega
    | succ n =>
      have hr0 : r 0 ≠ 1 := hr
      obtain ⟨S, hS⟩ := exists_table n (Fin.tail r) (fun j => p j.succ) hp.tail
      have hsum := eval_first_eq hp (hS 0)
      have h1 : (1 : K) - r 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hr0)
      obtain ⟨s, hs2, hs⟩ := exists_step r (fun b => S b / (1 - r 0)) (fun _ => 0) S
        (fun b => by field_simp; ring) (p 0) (hp.1 0) hsum
      refine ⟨ofHalves (fun b => S b / (1 - r 0) + r 0 * s b) (fun b => 0 - (1 - r 0) * s b),
        fun m hm => ?_, fun j => ?_⟩
      · have hm' : 2 ^ (n + 1) + 2 ≤ m.val := by simpa using hlo.trans hm
        simp only [ofHalves, show ¬ m.val < 2 ^ (n + 1) by omega, dite_false]
        rw [hs2 _ (by simp; omega)]
        ring
      · refine Fin.cases ?_ (fun i => ?_) j
        · rw [roundPoly_zero]; exact hs
        · rw [roundPoly_succ, ← hS i]
          congr 1
          · funext _; exact fold_omega r
          · funext _ b; simp only [foldAll, fold, ofHalves_lo, ofHalves_hi]; field_simp; ring

end GordieHowe.PolyTest.Fold
