-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2OpeningPolynomial

@[expose] public section

/-!
# The native upper-row divided-difference loop

In `LigeroVerifier::batch_solve` row l of the in-place triangular sweep
reads the two old values at i and i-1. The descending order ensures that
the latter has not been overwritten. The diagonal of this triangle gives
the coefficients used by the reverse Horner sweep. This file proves the
two sweeps recover the Lagrange interpolant on any distinct finite grid.
-/

namespace GordieHowe.Folding.V2Newton

open Polynomial LigeroInterpolation
variable {K : Type} [Field K]

/-- Order-l divided difference on the nodes at a through a+l. -/
def delta (x v : ℕ → K) : ℕ → ℕ → K
  | 0, a => v a
  | l+1, a => (delta x v l (a+1) - delta x v l a) / (x (a+l+1)-x a)

/-- The net effect of native pass l. Cells before the diagonal stay fixed.
The descending loop implements these simultaneous right-hand sides. -/
def buffer (x v : ℕ → K) : ℕ → ℕ → K
  | 0, i => v i
  | l+1, i => if l+1 ≤ i then
      (buffer x v l i - buffer x v l (i-1)) * (x i-x (i-(l+1)))⁻¹
    else buffer x v l i

theorem buffer_eq (x v : ℕ → K) (l i : ℕ) :
    buffer x v l i = delta x v (min l i) (i-min l i) := by
  induction l generalizing i with
  | zero => simp [buffer, delta]
  | succ l ih =>
    by_cases h : l+1 ≤ i
    · rw [buffer, ite_eq_left h, min_eq_left h, ih i, ih (i-1),
        min_eq_left (by omega : l ≤ i), min_eq_left (by omega : l ≤ i-1), delta]
      rw [show i-(l+1)+1 = i-l by omega, show i-1-l = i-(l+1) by omega,
        show i-(l+1)+l+1 = i by omega, div_eq_mul_inv]
    · have hi : i ≤ l := by omega
      simp only [buffer, ite_eq_right h, min_eq_right hi, min_eq_right (by omega : i ≤ l+1),
        ih i]

def Distinct (x : ℕ → K) (a n : ℕ) : Prop :=
  ∀ i j, a ≤ i → i < j → j < a+n → x j ≠ x i

omit [Field K] in
theorem Distinct.restrict {x : ℕ → K} {a n b m : ℕ} (h : Distinct x a n)
    (hab : a ≤ b) (hend : b+m ≤ a+n) : Distinct x b m :=
  fun i j hbi hij hj => h i j (by omega) hij (by omega)

/-- Divided differences of b+(X-c)w, including an arbitrary constant b.
Only the distinctness of the current window is required. -/
theorem delta_factor (x w : ℕ → K) (b c : K) (l a : ℕ)
    (hd : Distinct x a (l+2)) :
    delta x (fun j => b+(x j-c)*w j) (l+1) a =
      (x a-c)*delta x w (l+1) a + delta x w l (a+1) := by
  induction l generalizing a with
  | zero =>
    have hn : x (a+1)-x a ≠ 0 := sub_ne_zero.mpr (hd a (a+1) (by omega) (by omega) (by omega))
    simp only [delta, Nat.add_zero]
    field_simp
    ring
  | succ l ih =>
    have he : x (a+(l+1)+1)-x a ≠ 0 :=
      sub_ne_zero.mpr (hd a _ (by omega) (by omega) (by omega))
    have ht : x ((a+1)+l+1)-x (a+1) ≠ 0 :=
      sub_ne_zero.mpr (hd (a+1) _ (by omega) (by omega) (by omega))
    have htail := ih (a+1) (hd.restrict (by omega) (by omega))
    have hhead := ih a (hd.restrict (by omega) (by omega))
    rw [delta, htail, hhead]
    have diff : delta x w l ((a+1)+1) - delta x w l (a+1) =
        (x (a+(l+1)+1)-x (a+1)) * delta x w (l+1) (a+1) := by
      rw [delta, show a+(l+1)+1 = (a+1)+l+1 by omega]
      field_simp
    rw [show delta x w (l+1+1) a =
      (delta x w (l+1) (a+1) - delta x w (l+1) a)/(x (a+(l+1)+1)-x a) from rfl]
    field_simp [he]
    linear_combination diff

/-- Reverse Horner on the next n coefficients, starting at logical node a. -/
def horner (x coeff : ℕ → K) (z : K) : ℕ → ℕ → K
  | 0, _ => 0
  | n+1, a => (z - x a) * horner x coeff z n (a+1) + coeff a

theorem horner_congr (x c c' : ℕ → K) (z : K) (n a : ℕ)
    (h : ∀ j, a ≤ j → j < a+n → c j = c' j) :
    horner x c z n a = horner x c' z n a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [horner, horner, h a (by omega) (by omega), ih (a+1) (fun j hj hk =>
      h j (by omega) (by omega))]

/-- Dividing by X-x(a) separates the constant term of the Newton basis. -/
theorem split_eval (p : K[X]) (u z : K) :
    p.eval z = p.eval u + (z-u)*(p /ₘ (X-C u)).eval z := by
  have h := congrArg (Polynomial.eval z) (modByMonic_add_div p (X-C u))
  simpa only [modByMonic_X_sub_C_eq_C_eval, eval_add, eval_mul, eval_sub, eval_X, eval_C] using h.symm

theorem horner_samples (x : ℕ → K) (p : K[X]) (z : K) (n a : ℕ)
    (hd : Distinct x a n) (hp : p.degree < n) :
    horner x (fun j => delta x (fun t => p.eval (x t)) (j-a) a) z n a = p.eval z := by
  induction n generalizing a p with
  | zero =>
    have hz : p = 0 := by
      by_contra hn
      rw [degree_eq_natDegree hn] at hp
      exact Nat.not_lt_zero _ (by exact_mod_cast hp)
    simp [horner, hz]
  | succ n ih =>
    let q := p /ₘ (X-C (x a))
    have hq : q.degree < n := by
      by_cases hp0 : p = 0
      · simp [q, hp0]
      · have hlt : q.degree < p.degree := degree_divByMonic_lt _ _ hp0 (by simp)
        rw [degree_eq_natDegree hp0] at hp hlt
        have hn : p.natDegree < n+1 := by exact_mod_cast hp
        exact hlt.trans_le (by exact_mod_cast Nat.le_of_lt_succ hn)
    have e : (fun t => p.eval (x t)) = (fun t => p.eval (x a)+(x t-x a)*q.eval (x t)) :=
      funext (fun t => split_eval p (x a) (x t))
    have hcoef (j : ℕ) (hj : a+1 ≤ j) (hend : j < a+1+n) :
        delta x (fun t => p.eval (x t)) (j-a) a =
          delta x (fun t => q.eval (x t)) (j-(a+1)) (a+1) := by
      rw [e, show j-a = (j-(a+1))+1 by omega,
        delta_factor _ _ _ _ _ _ (hd.restrict le_rfl (by omega))]
      ring
    rw [horner, horner_congr _ _ _ _ n (a+1) hcoef,
      ih q (a+1) (hd.restrict (by omega) (by omega)) hq, Nat.sub_self, delta,
      split_eval p (x a) z]
    ring

theorem delta_congr (x v w : ℕ → K) (l a : ℕ)
    (h : ∀ j, a ≤ j → j ≤ a+l → v j = w j) :
    delta x v l a = delta x w l a := by
  induction l generalizing a with
  | zero => exact h a le_rfl (by omega)
  | succ l ih =>
    rw [delta, delta, ih (a+1) (fun j hj hk => h j (by omega) (by omega)),
      ih a (fun j hj hk => h j hj (by omega))]

/-- Converting a finite array to an indexable function. All accesses in the
native algorithm are inside the checked size. -/
def row {s : ℕ} (v : Fin s → K) (i : ℕ) : K := if h : i < s then v ⟨i,h⟩ else 0

/-- Materialize each triangular pass once. Reading the previous vector
is equivalent to the native descending in-place update. -/
def sweeps {s : ℕ} (x v : Fin s → K) : ℕ → Vector K s
  | 0 => Vector.ofFn v
  | l+1 =>
    let prev := sweeps x v l
    Vector.ofFn fun i =>
      if l+1 ≤ i.val then
        (prev.get i - prev.get ⟨i.val-1, by have := i.isLt; omega⟩) *
          (x i - x ⟨i.val-(l+1), by have := i.isLt; omega⟩)⁻¹
      else prev.get i

theorem sweeps_buffer {s : ℕ} (x v : Fin s → K) (l : ℕ) (i : Fin s) :
    (sweeps x v l).get i = buffer (row x) (row v) l i.val := by
  have hg (f : Fin s → K) (a : Fin s) : (Vector.ofFn f).get a = f a :=
    Vector.getElem_ofFn a.isLt
  induction l generalizing i with
  | zero => simp [sweeps, buffer, row, hg, i.isLt]
  | succ l ih =>
    have hl : i.val-(l+1) < s := by have := i.isLt; omega
    simp [sweeps, buffer, hg, ih, row, i.isLt, hl]

def nativeEval {s : ℕ} (x v : Fin s → K) (z : K) : K :=
  let q := sweeps x v (s-1)
  horner (row x) (row q.get) z s 0

/-- The actual divided differences and reverse Horner return exactly the
Lagrange map used by the verified two-site wallet replay. -/
theorem nativeEval_eq {s : ℕ} (x v : Fin s → K) (hx : Function.Injective x) (z : K) :
    nativeEval x v z = interpolateEval x v z := by
  let p := interpolate x v
  have hp : p.degree < s := by
    simpa [p, interpolate] using Lagrange.degree_interpolate_lt (s := Finset.univ) v hx.injOn
  have hd : Distinct (row x) 0 s := by
    intro i j _ hij hjs
    have hj : j < s := by omega
    have hi : i < s := by omega
    simp only [row, dite_eq_left hi, dite_eq_left hj]
    exact fun he => (Nat.ne_of_lt hij) (congrArg Fin.val (hx he)).symm
  have hcoef (j : ℕ) (_ : 0 ≤ j) (hj' : j < 0+s) :
      row (sweeps x v (s-1)).get j = delta (row x) (fun t => p.eval (row x t)) (j-0) 0 := by
    have hj : j < s := by omega
    rw [row, dite_eq_left hj, sweeps_buffer, buffer_eq, min_eq_right (by omega : j ≤ s-1),
      Nat.sub_self, Nat.sub_zero]
    apply delta_congr
    intro t _ ht
    have hts : t < s := by omega
    simp only [row, dite_eq_left hts]
    exact (interpolate_eval hx v ⟨t,hts⟩).symm
  rw [nativeEval, horner_congr _ _ _ z s 0 hcoef, horner_samples _ p z s 0 hd hp]
  exact eval_interpolate x v z

/-- At any queried column the native loop gives the replayed H, including
when the prover supplies an incorrect low extension on a replay tape. -/
theorem native_hAt {k s n nk : ℕ} (G : V2OpeningEquations.Grid K k s n)
    (r : V2ResponseReplay.Responses K k s nk) (low : Fin n → K) (j : Fin n) :
    low j + G.v j * nativeEval (fun i => G.y (G.upper i))
      (fun i => (r.1 (Fin.natAdd k i)-low (G.upper i))/G.v (G.upper i)) (G.y j) =
      G.hAt r low j := by
  rw [nativeEval_eq _ _ (V2OpeningPolynomial.upper_inj G)]
  rfl

end GordieHowe.Folding.V2Newton
