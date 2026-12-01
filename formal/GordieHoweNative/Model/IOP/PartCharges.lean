-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

@[expose] public section

/-!
# The round charges of a part of a domain's proof, as data

The records and list functions of round charges with no Mathlib import, so that definitions
without Mathlib can read them; the theory (`GordieHowe/Model/IOP/PartCharges.lean`) states their
bounds.

A part of a domain's proof charges its rounds by two lists (`PartCharges`): the list read for the
largest round error (`maxList`) and the list read for the summed round errors (`sumList`).
`diag` charges both by one list, `pair` charges one value for each, `append` concatenates the
lists of two parts in sequence, `maxOf` and `sumOf` concatenate a list of parts' lists, `join`
charges a list of parts by both, and `map`
maps every charge. A fraction of naturals (`Frac`) is the computable form of a charge.
-/

namespace GordieHowe.IOP

/-- **The round charges of a part of a domain's proof**: the list read for the largest round error
and the list read for the summed round errors. -/
structure PartCharges (α : Type) where
  /-- The charges read for the largest round error. -/
  maxList : List α
  /-- The charges read for the summed round errors. -/
  sumList : List α

namespace PartCharges

variable {α : Type}

/-- **The charges of a part bounded index by index by one list**: both lists `L`. -/
def diag (L : List α) : PartCharges α := ⟨L, L⟩

/-- **The charges of a part charging one value for the largest error and one for the sum**: `[x]`
and `[y]`. -/
def pair (x y : α) : PartCharges α := ⟨[x], [y]⟩

/-- **The charges of a domain for the largest round error**: its parts' `maxList`s in order. -/
def maxOf (ps : List (PartCharges α)) : List α := ps.flatMap PartCharges.maxList

/-- **The charges of a domain for the summed round errors**: its parts' `sumList`s in order. -/
def sumOf (ps : List (PartCharges α)) : List α := ps.flatMap PartCharges.sumList

/-- **The charges of a list of parts in sequence**: their lists for the largest error in order
(`maxOf`) and their lists for the sum in order (`sumOf`). -/
def join (ps : List (PartCharges α)) : PartCharges α := ⟨maxOf ps, sumOf ps⟩

/-- **The charges of a part mapped elementwise.** -/
def map {β : Type} (f : α → β) (c : PartCharges α) : PartCharges β :=
  ⟨c.maxList.map f, c.sumList.map f⟩

/-- **The charges of two parts in sequence**: each list of the first, then the second's. -/
def append (c₁ c₂ : PartCharges α) : PartCharges α :=
  ⟨c₁.maxList ++ c₂.maxList, c₁.sumList ++ c₂.sumList⟩

end PartCharges

/-- **A fraction of naturals** `num / den`. -/
structure Frac where
  /-- The numerator. -/
  num : Nat
  /-- The denominator. -/
  den : Nat
  deriving DecidableEq, Repr

end GordieHowe.IOP
