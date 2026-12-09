-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2OpeningPolynomial
public import GordieHowe.Foundations.Algebra.AffineForm

@[expose] public section

/-!
# Fixed-grid linear form for the H upper-node correction

The query value in the second omitted-row equation is an affine form in
the systematic H interpolation outputs and the upper response words parsed
from the same packet. Coefficients depend only on the native grid and query
position. There is no independent H-at-query witness.
-/

namespace GordieHowe.Folding.V2OpeningHLinear

open GordieHowe GordieHowe.Folding.V2OpeningEquations
  GordieHowe.Folding.V2OpeningPolynomial
  GordieHowe.Folding.V2ResponseReplay GordieHowe.LigeroInterpolation

variable {K : Type} [Field K] {block s n nk : ℕ}

inductive Cell (n s : ℕ)
  | low : Fin n → Cell n s
  | upper : Fin s → Cell n s
  deriving DecidableEq, Fintype

/-- Native split-interpolation coefficient of upper response word `i` at
query position `j`; field division is total even before nonzero is proved. -/
noncomputable def coefficient (G : Grid K block s n) (j : Fin n) (i : Fin s) : K :=
  G.v j * Lagrange.basisEval Finset.univ (fun k => G.y (G.upper k)) i (G.y j) /
    G.v (G.upper i)

def assignment (_G : Grid K block s n) (r : Responses K block s nk)
    (low : Fin n → K) : Cell n s → K
  | .low j => low j
  | .upper i => r.1 (Fin.natAdd block i)

/-- A finite affine form with one low output at the query, and two terms
per upper node: its physical response and its low extension value. -/
noncomputable def form (G : Grid K block s n) (j : Fin n) :
    AffineForm K (Cell n s) :=
  AffineForm.var (.low j) +
    AffineForm.sumFin (fun i : Fin s => coefficient G j i •
      (AffineForm.var (.upper i) - AffineForm.var (.low (G.upper i))))

noncomputable def value (G : Grid K block s n) (r : Responses K block s nk)
    (low : Fin n → K) (j : Fin n) : K :=
  low j + ∑ i : Fin s, coefficient G j i *
    (r.1 (Fin.natAdd block i) - low (G.upper i))

theorem form_eval (G : Grid K block s n) (r : Responses K block s nk)
    (low : Fin n → K) (j : Fin n) :
    (form G j).eval (assignment G r low) = value G r low j := by
  simp [form, assignment, value]

theorem value_eq_hAt (G : Grid K block s n) (r : Responses K block s nk)
    (low : Fin n → K) (j : Fin n) : value G r low j = G.hAt r low j := by
  unfold value Grid.hAt interpolateEval
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold coefficient
  simp only [div_eq_mul_inv]
  ring

/-- When the query is itself an upper node, the affine form returns the
physical upper response. The denominator is nonzero by grid distinctness. -/
theorem form_upper (G : Grid K block s n) (r : Responses K block s nk)
    (low : Fin n → K) (i : Fin s) :
    (form G (G.upper i)).eval (assignment G r low) =
      r.1 (Fin.natAdd block i) := by
  rw [form_eval, value_eq_hAt]
  have hn : G.v (G.upper i) ≠ 0 :=
    v_ne_at_leaf G (G.upper i) (Nat.le_add_right _ _)
  unfold Grid.hAt
  rw [← eval_interpolate, interpolate_eval (upper_inj G)]
  field_simp
  ring

theorem form_upper_of_equal_query (G : Grid K block s n)
    (r : Responses K block s nk) (low : Fin n → K)
    (j : Fin n) (i : Fin s) (h : G.y j = G.y (G.upper i)) :
    (form G j).eval (assignment G r low) =
      r.1 (Fin.natAdd block i) := by
  have hj : j = G.upper i := G.distinct h
  subst j
  exact form_upper G r low i

/-- On the genuine projected low H map, this affine form is also the full
degree-`<block+s` interpolation of the parsed H response. -/
theorem form_full (G : Grid K block s n) (r : Responses K block s nk)
    (j : Fin n) :
    (form G j).eval (assignment G r
      (extension (fun i => G.y (G.base i)) G.y (hResponse r))) =
      interpolateEval (nodes G) r.1 (G.y j) := by
  rw [form_eval, value_eq_hAt]
  exact hAt_full G r j

end GordieHowe.Folding.V2OpeningHLinear
