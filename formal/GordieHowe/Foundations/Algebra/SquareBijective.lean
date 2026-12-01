-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Algebra.CharP.Reduced
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Squaring is a bijection of a finite field of characteristic 2

The Frobenius `x ↦ x ^ 2` of a field of characteristic 2 is injective (`frobenius_inj`), hence
bijective on a finite field (`sq_bijective`), and so is its coordinatewise action on vectors
(`pi_sq_bijective`).
-/

namespace GordieHowe

variable (K : Type) [Field K] [Finite K] [CharP K 2]

/-- **Squaring is a bijection** of a finite field of characteristic 2. -/
theorem sq_bijective : Function.Bijective fun x : K => x ^ 2 :=
  Finite.injective_iff_bijective.mp fun a b h => frobenius_inj K 2 h

/-- **Squaring every coordinate is a bijection** of the vectors over a finite field of
characteristic 2. -/
theorem pi_sq_bijective (σ : Type) : Function.Bijective fun v : σ → K => fun s => v s ^ 2 := by
  refine ⟨fun v w h => funext fun s => (sq_bijective K).1 (congrFun h s), fun t => ?_⟩
  choose v hv using fun s => (sq_bijective K).2 (t s)
  exact ⟨v, funext hv⟩

end GordieHowe
