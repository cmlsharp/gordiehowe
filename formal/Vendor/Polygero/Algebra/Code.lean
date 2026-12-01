/-
Vendored from https://github.com/longfellow-zk/longfellow-zk, commit f3e77e22,
file formal/polygero/Algebra/Code.lean.
Copyright 2025 Google LLC
Licensed under the Apache License, Version 2.0 (Vendor/Polygero-LICENSE).
Modified for the GordieHowe module system and toolchain; `Word` is defined as `Fin n → F` in place
of the import of `ReedSolomon.Domain` (`CodingTheory.Word`), with the Mathlib imports that file
supplied.
-/
module

public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Submodule.Basic
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-! Minimal punctured-domain adapter for the imported reconstruction proof.
Word representation is shared with the existing coding-theory development. -/
namespace Codes
abbrev Word (F : Type*) (n : ℕ) := Fin n → F
variable {F : Type*} {n k : ℕ}
variable [Field F] [DecidableEq F]

structure RSCode (F : Type*) [Field F] (n k : ℕ) where
  node : Fin n → F
  node_injective : Function.Injective node
  dimension_le_length : k ≤ n

namespace RSCode

variable (C : RSCode F n k)

/-- Restrict a word to a finite set of coordinates, reindexed by a canonical
`Fin` type. -/
noncomputable def restrictWord (_C : RSCode F n k)
    (S : Finset (Fin n)) (x : Word F n) :
    Word F S.card :=
  fun j ↦ x ((Finset.equivFin S).symm j).1

/-- Puncture an RS evaluation code to a finite set of coordinates. -/
noncomputable def puncture (S : Finset (Fin n)) (hk : k ≤ S.card) :
    RSCode F S.card k where
  node j := C.node ((Finset.equivFin S).symm j).1
  node_injective := C.node_injective.comp
    (Subtype.val_injective.comp (Finset.equivFin S).symm.injective)
  dimension_le_length := hk

omit [DecidableEq F] in
@[simp] theorem puncture_node (S : Finset (Fin n)) (hk : k ≤ S.card)
    (j : Fin S.card) :
    (C.puncture S hk).node j = C.node ((Finset.equivFin S).symm j).1 := rfl

end RSCode
end Codes
