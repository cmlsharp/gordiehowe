-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2OpeningEquations

@[expose] public section

/-!
# The split interpolation used for the high H response

The native polynomial table constructs V by extending X^k on the first k
nodes and subtracting this extension from X^k. It inverts V on the extra
s nodes. With distinct nodes, these inverses always exist. If the low map
is correct, the reconstructed H equals the unique degree-<k+s interpolant
of the entire parsed H array at every query, including the extra s nodes.
-/

namespace GordieHowe.Folding.V2OpeningPolynomial

open Polynomial LigeroInterpolation V2OpeningEquations V2ResponseReplay

variable {K : Type} [Field K] {k s n nk : ℕ}

theorem monomial_remainder (nodes : Fin k → K) (hi : Function.Injective nodes) :
    X^k - interpolate nodes (fun i => nodes i ^ k) = Lagrange.nodal Finset.univ nodes := by
  let Z := Lagrange.nodal Finset.univ nodes
  have hZ : Z.degree = k := by simp [Z]
  have hd : ((X : K[X])^k-Z).degree < k := by
    have h := degree_sub_lt_left (p := (X : K[X])^k) (q := Z)
      (by simp [hZ]) (pow_ne_zero _ X_ne_zero)
      ((monic_X_pow _).leadingCoeff.trans Lagrange.nodal_monic.leadingCoeff.symm)
    simpa using h
  have he : (X : K[X])^k-Z = interpolate nodes (fun i => nodes i^k) := by
    apply Lagrange.eq_interpolate_of_eval_eq _ hi.injOn (by simpa using hd)
    intro i h
    simp [Z, Lagrange.eval_nodal_at_node h]
  change X^k - _ = Z
  rw [← he]
  abel

omit [Field K] in
theorem base_inj (G : Grid K k s n) : Function.Injective (fun i => G.y (G.base i)) :=
  fun _ _ h => Fin.ext (congrArg (fun j : Fin n => j.val) (G.distinct h))

omit [Field K] in
theorem upper_inj (G : Grid K k s n) : Function.Injective (fun i => G.y (G.upper i)) := by
  intro i j h
  have h' := congrArg Fin.val (G.distinct h)
  exact Fin.ext (Nat.add_left_cancel h')

theorem v_nodal (G : Grid K k s n) (j : Fin n) :
    G.v j = (Lagrange.nodal Finset.univ (fun i => G.y (G.base i))).eval (G.y j) := by
  rw [Grid.v, ← monomial_remainder _ (base_inj G), eval_sub, eval_pow, eval_X, eval_interpolate]

theorem v_zero_base (G : Grid K k s n) (i : Fin k) : G.v (G.base i) = 0 := by
  rw [v_nodal]
  exact Lagrange.eval_nodal_at_node (v := fun a => G.y (G.base a)) (Finset.mem_univ i)

theorem v_ne_at_leaf (G : Grid K k s n) (j : Fin n) (h : k ≤ j.val) : G.v j ≠ 0 := by
  rw [v_nodal]
  apply Lagrange.eval_nodal_not_at_node
  intro i _ he
  have he' : j.val = i.val := congrArg Fin.val (G.distinct he)
  have := i.isLt
  omega

def nodes (G : Grid K k s n) (i : Fin (k+s)) : K := G.y (Fin.castLE G.fits i)

/-- The low-response map and native high-row reconstruction interpolate one
polynomial on both node regions. The claim includes s=0 and k=0. -/
theorem hAt_full (G : Grid K k s n) (r : Responses K k s nk) (j : Fin n) :
    let low := extension (fun i => G.y (G.base i)) G.y (hResponse r)
    G.hAt r low j = interpolateEval (nodes G) r.1 (G.y j) := by
  let D := fun i => G.y (G.base i)
  let E := fun i => G.y (G.upper i)
  let L := interpolate D (hResponse r)
  let Z := Lagrange.nodal Finset.univ D
  let high := fun i => (r.1 (Fin.natAdd k i) - L.eval (E i)) / Z.eval (E i)
  let Q := interpolate E high
  let H := L + Z*Q
  have dl : L.degree < k := by simpa [L, interpolate] using
    (Lagrange.degree_interpolate_lt (s := Finset.univ) (v := D) (hResponse r) (base_inj G).injOn)
  have dq : Q.degree < s := by simpa [Q, interpolate] using
    (Lagrange.degree_interpolate_lt (s := Finset.univ) (v := E) high (upper_inj G).injOn)
  have dz : Z.degree = k := by simp [Z]
  have dh : H.degree < k+s := by
    apply (degree_add_le _ _).trans_lt (max_lt _ _)
    · exact dl.trans_le (by exact_mod_cast Nat.le_add_right k s)
    · rw [degree_mul, dz]
      exact WithBot.add_lt_add_left (by simp) dq
  have hd : Function.Injective (nodes G) := fun _ _ h =>
    Fin.ext (congrArg (fun z : Fin n => z.val) (G.distinct h))
  have hn (i : Fin (k+s)) : H.eval (nodes G i) = r.1 i := by
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · change H.eval (D a) = hResponse r a
      simp only [H, Z, eval_add, eval_mul, Lagrange.eval_nodal_at_node (Finset.mem_univ a),
        zero_mul, add_zero]
      exact interpolate_eval (base_inj G) (hResponse r) a
    · change H.eval (E b) = r.1 (Fin.natAdd k b)
      have hz : Z.eval (E b) ≠ 0 := (v_nodal G (G.upper b)) ▸
        v_ne_at_leaf G (G.upper b) (Nat.le_add_right _ _)
      rw [show H = L + Z*Q from rfl, eval_add, eval_mul, show Q = interpolate E high from rfl,
        interpolate_eval (upper_inj G)]
      dsimp only [high]
      field_simp
      ring
  have hfull : H = interpolate (nodes G) r.1 :=
    Lagrange.eq_interpolate_of_eval_eq _ hd.injOn (by simpa using dh) (fun i _ => hn i)
  have low_eq (i : Fin n) : extension D G.y (hResponse r) i = L.eval (G.y i) :=
    (eval_interpolate _ _ _).symm
  rw [← eval_interpolate, ← hfull]
  change G.hAt r (extension D G.y (hResponse r)) j = (L + Z*Q).eval (G.y j)
  simp only [Grid.hAt, low_eq, v_nodal, eval_add, eval_mul]
  rw [show Q.eval (G.y j) = interpolateEval E high (G.y j) from eval_interpolate E high _]

end GordieHowe.Folding.V2OpeningPolynomial
