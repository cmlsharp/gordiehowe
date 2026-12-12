-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Data.Fintype.Card
public import Mathlib.Algebra.Field.Basic

public section

/-!
# Challenges outside a listed set, and the nonzero challenges

The elements of a field outside a finite set `U` (`Outside U`, embedded by `outsideEmb`): the
challenges drawn outside a listed set. The terminal challenges of the single-hand GKR and of the batch's linear terminal are drawn from
the nonzero field elements (`NonzeroCh K`, the elements outside `{0}`), embedded in the field by `nonzeroEmb K`. The honest
provers' hiding needs every terminal challenge nonzero (`nonzeroEmb_ne_zero`).
-/

namespace GordieHowe.FieldProof

/-- **The elements of `K` outside the finite set `U`**, the challenges drawn outside a listed
set. -/
@[expose] def Outside {K : Type} (U : Finset K) : Type := {x : K // x ∉ U}

/-- The elements outside a set are finite over a finite field. -/
instance instFintypeOutside {K : Type} [Fintype K] [DecidableEq K] (U : Finset K) :
    Fintype (Outside U) :=
  inferInstanceAs (Fintype {x : K // x ∉ U})

/-- The elements outside a set have decidable equality. -/
instance instDecidableEqOutside {K : Type} [DecidableEq K] (U : Finset K) :
    DecidableEq (Outside U) :=
  inferInstanceAs (DecidableEq {x : K // x ∉ U})

/-- **The elements outside `U` are as many as `K`'s less `U`'s.** -/
theorem card_outside {K : Type} [Fintype K] [DecidableEq K] (U : Finset K) :
    Fintype.card (Outside U) = Fintype.card K - U.card := by
  change Fintype.card {x : K // ¬ x ∈ U} = _
  rw [Fintype.card_subtype_compl, Fintype.card_coe]

/-- **The elements outside `U` in `K`.** -/
@[expose] def outsideEmb {K : Type} (U : Finset K) : Outside U ↪ K := Function.Embedding.subtype _

/-- **The nonzero elements of the field `K`**, the terminal challenges: the elements outside
`{0}`. -/
abbrev NonzeroCh (K : Type) [Field K] : Type := Outside ({0} : Finset K)

variable (K : Type) [Field K]

/-- The nonzero elements of a field are nonempty: `1` is one. -/
instance instNonemptyNonzeroCh : Nonempty (NonzeroCh K) :=
  ⟨⟨1, by simp only [Finset.mem_singleton]; exact one_ne_zero⟩⟩

/-- The default nonzero element of a field: `1`. -/
instance instInhabitedNonzeroCh : Inhabited (NonzeroCh K) :=
  ⟨⟨1, by simp only [Finset.mem_singleton]; exact one_ne_zero⟩⟩

/-- **A finite field has `|K| − 1` nonzero elements.** -/
theorem card_nonzeroCh [Fintype K] [DecidableEq K] :
    Fintype.card (NonzeroCh K) = Fintype.card K - 1 := by
  rw [card_outside, Finset.card_singleton]

/-- **The nonzero elements in the field.** -/
@[expose] def nonzeroEmb : NonzeroCh K ↪ K := outsideEmb _

/-- Every embedded terminal challenge is nonzero. -/
theorem nonzeroEmb_ne_zero (c : NonzeroCh K) : nonzeroEmb K c ≠ 0 := fun h =>
  c.2 (Finset.mem_singleton.mpr h)

end GordieHowe.FieldProof
