-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.ProjectedQuadratics

@[expose] public section

/-!
# Compiling finite local verifier relations

A local verifier operation can be specified by a finite table of allowed
records. One selector per row and quadratic consistency equations realize
exactly that table over either outer field. This gives an extensional
reference for a byte operation. A hash or a large verifier transition
normally uses a gate decomposition with the same public input/output relation.
-/

namespace GordieHowe.Folding.ReplayLocalTable

open scoped Classical
variable {K Addr Col : Type} [Field K] [Fintype Col] {rows : ℕ}

noncomputable def normalization (selector : Fin rows → Addr) : AffineForm K Addr :=
  (AffineForm.sumFin fun j => AffineForm.var (selector j)) - AffineForm.ofConst 1

noncomputable def system (entries : Fin rows → Col → K) (loc : Col → Addr)
    (selector : Fin rows → Addr) : QuadraticSystem K Addr where
  Eq := Unit ⊕ (Fin rows × Col)
  polynomial
    | .inl _ => (normalization selector).toMvPolynomial
    | .inr (j,c) => MvPolynomial.X (selector j) * ((AffineForm.var (loc c) -
        AffineForm.ofConst (entries j c)).toMvPolynomial)
  degree
    | .inl _ => (AffineForm.totalDegree_toMvPolynomial_le _).trans (by decide)
    | .inr (j,c) => by
      apply (MvPolynomial.totalDegree_mul _ _).trans
      exact (Nat.add_le_add (le_of_eq (MvPolynomial.totalDegree_X _))
        (AffineForm.totalDegree_toMvPolynomial_le _))

theorem holds_iff (entries : Fin rows → Col → K) (loc : Col → Addr) (selector : Fin rows → Addr)
    (a : Addr → K) : (system entries loc selector).Holds a ↔
      (∑ j, a (selector j)) = 1 ∧ ∀ j c, a (selector j) * (a (loc c) - entries j c) = 0 := by
  constructor
  · intro h
    have ht := h (.inl ())
    have hs (j : Fin rows) (c : Col) := h (.inr (j,c))
    simp only [system,normalization,AffineForm.eval_toMvPolynomial,AffineForm.eval_sub,
      AffineForm.eval_sumFin,AffineForm.eval_var,AffineForm.eval_ofConst,sub_eq_zero,map_mul,
      MvPolynomial.eval_X] at ht hs
    exact ⟨ht,hs⟩
  · rintro ⟨hs,hc⟩ (u | ⟨j,c⟩)
    · simpa [system,normalization] using sub_eq_zero.mpr hs
    · simpa [system] using hc j c

theorem sound (entries : Fin rows → Col → K) (loc : Col → Addr) (selector : Fin rows → Addr)
    (a : Addr → K) (h : (system entries loc selector).Holds a) :
    ∃ j, ∀ c, a (loc c) = entries j c := by
  obtain ⟨hn,hc⟩ := (holds_iff _ _ _ _).mp h
  have hnz : ∃ j, a (selector j) ≠ 0 := by
    by_contra! hz
    simp [hz] at hn
  obtain ⟨j,hj⟩ := hnz
  exact ⟨j, fun c => sub_eq_zero.mp ((mul_eq_zero.mp (hc j c)).resolve_left hj)⟩

theorem complete (entries : Fin rows → Col → K) (loc : Col → Addr) (selector : Fin rows → Addr)
    (a : Addr → K) (j : Fin rows)
    (ha : ∀ c, a (loc c) = entries j c)
    (hs : ∀ i, a (selector i) = if i = j then 1 else 0) :
    (system entries loc selector).Holds a := by
  apply (holds_iff _ _ _ _).mpr
  refine ⟨by simp [hs],fun i c => ?_⟩
  by_cases hi : i = j <;> simp [hs,hi,ha]

/-- A finite native relation determines its own reference table, including
the empty relation. This enumeration is only needed when an operation has
no smaller certified gate representation. -/
noncomputable def records {K Col : Type} [Fintype K] [Fintype Col] (valid : (Col → K) → Prop) :=
  Fintype.equivFin {v : Col → K // valid v}

noncomputable def localSystem [Fintype K] (valid : (Col → K) → Prop)
    (loc : Col → Addr) (select : Fin (Fintype.card {v : Col → K // valid v}) → Addr) :
    QuadraticSystem K Addr :=
  system (fun j => ((records valid).symm j).val) loc select

theorem local_sound [Fintype K] (valid : (Col → K) → Prop) (loc : Col → Addr)
    (select : Fin (Fintype.card {v : Col → K // valid v}) → Addr) (a : Addr → K)
    (h : (localSystem valid loc select).Holds a) : valid (a ∘ loc) := by
  obtain ⟨j,hj⟩ := sound _ _ _ _ h
  have he : a ∘ loc = ((records valid).symm j).val := funext hj
  exact he ▸ ((records valid).symm j).property

end GordieHowe.Folding.ReplayLocalTable
