-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.RealizedProgram.Names
public import Mathlib.Data.Fin.VecNotation

public section

/-!
# GordieHowe: rows and matrices of identifiers

An irregular repeated gadget (one object per row, at positions that are not a family
`RealizedProgram.IdFamily`) is named by a row or a matrix of identifiers, indexed by `Fin n`. The
compiler emits one as `Id.vec ![n₀, …]` (`Id.mat ![![…], …]`): entry `i` reads back as the numeral
`v i` by one projection, so a definition at a variable `i` reduces as one over `v` does.
-/

namespace GordieHowe.RealizedProgram.Id

variable {k : IdKind}

/-- **A row of identifiers**, entry `i` the identifier at position `v i`. -/
@[expose] def vec {n : Nat} (v : Fin n → Nat) : Fin n → Id k := fun i => ⟨v i⟩

@[simp] theorem vec_val {n : Nat} (v : Fin n → Nat) (i : Fin n) : (vec (k := k) v i : Nat) = v i :=
  rfl

/-- **A matrix of identifiers**, entry `(i, j)` the identifier at position `v i j`. -/
@[expose] def mat {n m : Nat} (v : Fin n → Fin m → Nat) : Fin n → Fin m → Id k :=
  fun i j => ⟨v i j⟩

@[simp] theorem mat_val {n m : Nat} (v : Fin n → Fin m → Nat) (i : Fin n) (j : Fin m) :
    (mat (k := k) v i j : Nat) = v i j :=
  rfl

end GordieHowe.RealizedProgram.Id
