-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.Basic.NNReal.Basic

@[expose] public section

/-!
# Degree-two rounds over an embedded challenge type

A **round rule** (`Rule`) reads a round message `m` with the incoming claim `c` as a polynomial
`resp c m` of degree at most two, and a linear functional `read` gives the claim back:
`read (resp c m) = c`. A round of a sumcheck is **bad** for the true round polynomial `p`
(`Rule.Bad`) when the incoming claim is not `read p` and the response agrees with `p` at the
challenge. At most two challenges of any finite type `C'` embedded in the field make a round
bad (`Rule.card_bad_le`): the response minus `p` is a nonzero polynomial of degree at most two,
and such a polynomial has at most two roots among the embedded challenges (`card_roots_le`).

The sumcheck forms of the library are rules: the coefficient form `(c₀, c₂)` with
`read p = p(0) + p(1)` (`GordieHowe.PolyTest.Fold.foldRule`), and the single-hand form `(c₀, c₁)`
with `read p = p(0) + [X²] p` (`GordieHowe.GKR.SingleHand.shRule`).
-/

namespace GordieHowe.Sumcheck

open Polynomial
open scoped NNReal

/-- **At most two challenges of an embedded type are roots** of a nonzero polynomial of degree at
most two: an event at `x` implying `q (e x) = 0` holds for at most `2/|C'|` of `C'`. -/
theorem card_roots_le {K C' : Type} [Field K] [Fintype C'] (e : C' ↪ K) (q : K[X]) (hq : q ≠ 0)
    (hdeg : q.natDegree ≤ 2) (B : C' → Prop) [DecidablePred B]
    (hB : ∀ x, B x → q.eval (e x) = 0) :
    ((Finset.univ.filter B).card : ℝ≥0) ≤ (2 / Fintype.card C' : ℝ≥0) * Fintype.card C' := by
  classical
  set A := Finset.univ.filter B
  have hA2 : A.card ≤ 2 := by
    have hsub : A.map e ⊆ q.roots.toFinset := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp hy
      rw [Multiset.mem_toFinset, mem_roots hq, IsRoot]
      exact hB x (Finset.mem_filter.mp hx).2
    calc A.card = (A.map e).card := (Finset.card_map e).symm
      _ ≤ q.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ Multiset.card q.roots := Multiset.toFinset_card_le _
      _ ≤ q.natDegree := card_roots' q
      _ ≤ 2 := hdeg
  by_cases h0 : Fintype.card C' = 0
  · have : A.card = 0 := Nat.eq_zero_of_le_zero ((Finset.card_le_univ A).trans h0.le)
    simp [this]
  · rw [div_mul_cancel₀ _ (by exact_mod_cast h0)]
    exact_mod_cast hA2

/-- A quadratic `a X² + b X + c` with `c ≠ 0` is nonzero. -/
theorem quadratic_ne_zero {K : Type} [Field K] (a b c : K) (hc : c ≠ 0) :
    C a * X ^ 2 + C b * X + C c ≠ 0 := by
  intro h
  apply hc
  have h0 := congrArg (fun p : K[X] => p.coeff 0) h
  simp only [coeff_add, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_C, coeff_zero] at h0
  simpa using h0

/-- **A degree-two round rule**: the response polynomial of the claim and the message, of degree
at most two, and the linear functional that reads the claim back from a response. -/
structure Rule (K M : Type) [Field K] where
  /-- The response polynomial of the incoming claim and the round message. -/
  resp : K → M → K[X]
  /-- The functional that reads a claim from a round polynomial. -/
  read : K[X] →+ K
  /-- Every response has degree at most two. -/
  natDegree_resp : ∀ c m, (resp c m).natDegree ≤ 2
  /-- The functional reads the incoming claim back from a response. -/
  read_resp : ∀ c m, read (resp c m) = c

namespace Rule

variable {K M : Type} [Field K]

/-- **The round is bad** at the challenge `x`, for the true round polynomial `p`: the incoming
claim `c` is not `read p`, and the response to the message `m` agrees with `p` at `x`. -/
def Bad (R : Rule K M) (p : K[X]) (c : K) (m : M) (x : K) : Prop :=
  c ≠ R.read p ∧ (R.resp c m).eval x = p.eval x

/-- **At most two challenges make a round bad**, among the challenges of any finite type `C'`
embedded in the field, for a true round polynomial of degree at most two. -/
theorem card_bad_le (R : Rule K M) {C' : Type} [Fintype C'] (e : C' ↪ K) (p : K[X])
    (hp : p.natDegree ≤ 2) (c : K) (m : M) [DecidablePred fun x : C' => R.Bad p c m (e x)] :
    ((Finset.univ.filter fun x : C' => R.Bad p c m (e x)).card : ℝ≥0) ≤
      (2 / Fintype.card C' : ℝ≥0) * Fintype.card C' := by
  by_cases hc : c = R.read p
  · have : (Finset.univ.filter fun x : C' => R.Bad p c m (e x)) = ∅ :=
      Finset.filter_eq_empty_iff.mpr fun x _ h => h.1 hc
    rw [this, Finset.card_empty, Nat.cast_zero]
    positivity
  · refine card_roots_le e (R.resp c m - p) (fun h => hc ?_)
      ((natDegree_sub_le _ _).trans (max_le (R.natDegree_resp c m) hp)) _ fun x h => ?_
    · rw [← sub_eq_zero.mp h, R.read_resp]
    · rw [eval_sub, h.2, sub_self]

end Rule

end GordieHowe.Sumcheck
