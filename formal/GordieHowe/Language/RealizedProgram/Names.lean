-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.RealizedProgram

public section

/-!
# GordieHowe: kind-typed identifiers of a realized program

A realized program's tables are lists, and an identifier is a position in one of them
(`GordieHowe/Language/RealizedProgram.lean`). An application's hand-written proofs read the
positions of the source objects they are about through a *naming schema*: a class over the program
with one field per object, typed by the object's kind (`RealizedProgram.Id`), filled per program
by the compiler from the object's source path (`Names.lean` beside each generated program).

An identifier of kind `k` is a natural number tagged with `k`, so that a value's position is never
passed where a predicate's is read. It coerces to `Nat` (`Id.val`), the argument the program's
accessors take. A *range* is an inclusive run of identifiers of one kind; a *family* is a
repeated gadget's identifiers of one kind, `base + stride · i` for `i < count`.

The bodies are exposed: an identifier of a concrete program reduces to its numeral by one
projection of a constructor, which `decide`, `omega` (after `simp only`) and the kernel read for
free.
-/

namespace GordieHowe.RealizedProgram

/-- **The kinds of a program's identifiers**: the program's tables, plus constants (values the
compiler creates for the constants the expressions read). -/
inductive IdKind where
  /-- A value (`RealizedProgram.values`). -/
  | value
  /-- A constant value (a value of kind `.constant`). -/
  | const
  /-- A predicate (`RealizedProgram.predicates`). -/
  | pred
  /-- A shared expression (`RealizedProgram.exprs`, read as `Expr.ref`). -/
  | expr
  /-- A challenge (`RealizedProgram.challenges`). -/
  | chal
  /-- A domain (`RealizedProgram.domains`). -/
  | domain
  /-- A field (`RealizedProgram.fields`). -/
  | field
  /-- A slot of a source role: the slot column of the program's generated source-role table
  (`SourceRoleEntry.slot`), which the application reads as a witness component. -/
  | roleSlot
  deriving DecidableEq, Repr

/-- **An identifier of kind `k`**: a position in the program's table of that kind. -/
structure Id (k : IdKind) where
  /-- The position. -/
  val : Nat
  deriving Repr

attribute [coe] Id.val

instance (k : IdKind) : CoeOut (Id k) Nat := ⟨Id.val⟩

/-- A value's identifier. -/
abbrev ValueId := Id .value

/-- A constant value's identifier. -/
abbrev ConstId := Id .const

/-- A predicate's identifier. -/
abbrev PredId := Id .pred

/-- A shared expression's identifier. -/
abbrev ExprId := Id .expr

/-- A challenge's identifier. -/
abbrev ChalId := Id .chal

/-- A domain's identifier. -/
abbrev DomainId := Id .domain

/-- A field's identifier. -/
abbrev FieldId := Id .field

namespace Id

variable {k : IdKind}

theorem val_injective : Function.Injective (Id.val : Id k → Nat) := fun a b h => by
  cases a; cases b; cases h; rfl

@[simp] theorem val_inj {a b : Id k} : (a : Nat) = b ↔ a = b := val_injective.eq_iff

/-- **Equality of identifiers, decided on their positions.** A plain exposed definition instead
of a derived instance: a derived `DecidableEq` does not reduce in importing modules, so `decide`
(also `+kernel`) gets stuck on membership of an identifier in a list. This one reduces to
`Nat.decEq` on the two numerals. -/
@[expose] def decEq (a b : Id k) : Decidable (a = b) := decidable_of_iff ((a : Nat) = b) val_inj

instance : DecidableEq (Id k) := decEq

end Id

/-- **An inclusive run of identifiers of kind `k`**, from `lo` to `hi`. -/
structure IdRange (k : IdKind) where
  /-- The first identifier. -/
  lo : Id k
  /-- The last identifier. -/
  hi : Id k
  deriving DecidableEq, Repr

namespace IdRange

variable {k : IdKind}

/-- **`n` lies in the run.** -/
@[expose] def Mem (r : IdRange k) (n : Nat) : Prop := (r.lo : Nat) ≤ n ∧ n ≤ r.hi

instance (r : IdRange k) (n : Nat) : Decidable (r.Mem n) := inferInstanceAs (Decidable (_ ∧ _))

/-- **The run's length**: the number of identifiers from `lo` to `hi`. -/
@[expose] def length (r : IdRange k) : Nat := r.hi + 1 - r.lo

/-- **The run's positions**, in order. -/
@[expose] def toList (r : IdRange k) : List Nat := List.range' r.lo r.length

theorem mem_toList {r : IdRange k} {n : Nat} : n ∈ r.toList ↔ r.Mem n := by
  simp only [toList, length, Mem, List.mem_range'_1]
  omega

end IdRange

/-- **A repeated gadget's identifiers of kind `k`**: `base + stride · i` for `i < count`. The
generated naming instance states the family's regularity (each member's shape, the same at every
repetition) as a fact over `get`. -/
structure IdFamily (k : IdKind) where
  /-- The first repetition's identifier. -/
  base : Id k
  /-- The distance between consecutive repetitions. -/
  stride : Nat
  /-- The number of repetitions. -/
  count : Nat
  deriving DecidableEq, Repr

namespace IdFamily

variable {k : IdKind}

/-- **Repetition `i`'s identifier.** -/
@[expose] def get (f : IdFamily k) (i : Nat) : Id k := ⟨f.base + f.stride * i⟩

@[simp] theorem get_val (f : IdFamily k) (i : Nat) : (f.get i : Nat) = f.base + f.stride * i := rfl

/-- Distinct repetitions of a family with a positive stride have distinct identifiers. -/
theorem get_injective {f : IdFamily k} (hs : 0 < f.stride) : Function.Injective f.get := by
  intro i j h
  have := congrArg Id.val h
  simp only [get_val, Nat.add_left_cancel_iff] at this
  exact Nat.eq_of_mul_eq_mul_left hs this

end IdFamily

/-- **A repeated gadget's identifiers of kind `k`, in rows**: `base + rowStride · r + stride · t`
    for
`r < rows` and `t < count` (the rounds of several permutations, one row per permutation). -/
structure IdGrid (k : IdKind) where
  /-- Row `0`'s first identifier. -/
  base : Id k
  /-- The distance between consecutive rows. -/
  rowStride : Nat
  /-- The number of rows. -/
  rows : Nat
  /-- The distance between consecutive entries of a row. -/
  stride : Nat
  /-- The number of entries of a row. -/
  count : Nat
  deriving DecidableEq, Repr

namespace IdGrid

variable {k : IdKind}

/-- **Entry `t` of row `r`.** -/
@[expose] def get (g : IdGrid k) (r t : Nat) : Id k := ⟨g.base + g.rowStride * r + g.stride * t⟩

@[simp] theorem get_val (g : IdGrid k) (r t : Nat) :
    (g.get r t : Nat) = g.base + g.rowStride * r + g.stride * t := rfl

/-- **Row `r`** as a family. -/
@[expose] def row (g : IdGrid k) (r : Nat) : IdFamily k := ⟨⟨g.base + g.rowStride * r⟩, g.stride,
    g.count⟩

@[simp] theorem row_get (g : IdGrid k) (r t : Nat) : (g.row r).get t = g.get r t := rfl

/-- **The row and the entry of identifier `n`**, if `n` is an entry of the grid: the inverse of
    `get`
read off the grid's base and strides, checked against `get`. -/
@[expose] def owner? (g : IdGrid k) (n : Nat) : Option (Nat × Nat) :=
  if n < g.base then none
  else
    let r := (n - g.base) / g.rowStride
    let t := (n - g.base) % g.rowStride / g.stride
    if r < g.rows ∧ t < g.count ∧ (g.get r t : Nat) = n then some (r, t) else none

/-- **An owned position is its owner's entry.** -/
theorem get_of_owner? {g : IdGrid k} {n r t : Nat} (h : g.owner? n = some (r, t)) :
    (g.get r t : Nat) = n := by
  unfold owner? at h
  by_cases h0 : n < g.base
  · rw [if_pos h0] at h
    cases h
  · rw [if_neg h0] at h
    dsimp only at h
    by_cases h1 : (n - g.base) / g.rowStride < g.rows ∧ (n - g.base) % g.rowStride / g.stride <
        g.count ∧
        (g.get ((n - g.base) / g.rowStride) ((n - g.base) % g.rowStride / g.stride) : Nat) = n
    · rw [if_pos h1] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact h1.2.2
    · rw [if_neg h1] at h
      cases h

/-- **`owner?` inverts `get`** on a grid whose rows do not overlap (`stride · count ≤ rowStride`).
    -/
theorem owner?_get {g : IdGrid k} (hs : 0 < g.stride) (hrow : g.stride * g.count ≤ g.rowStride)
    {r t : Nat} (hr : r < g.rows) (ht : t < g.count) : g.owner? (g.get r t) = some (r, t) := by
  have hst : g.stride * t < g.rowStride :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left ht hs) hrow
  have hpos : 0 < g.rowStride := Nat.lt_of_le_of_lt (Nat.zero_le _) hst
  have hd : (g.get r t : Nat) - g.base = g.stride * t + g.rowStride * r := by
    rw [get_val]
    omega
  have hdiv : (g.stride * t + g.rowStride * r) / g.rowStride = r := by
    rw [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt hst, Nat.zero_add]
  have hmod : (g.stride * t + g.rowStride * r) % g.rowStride = g.stride * t := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hst]
  have htt : g.stride * t / g.stride = t := Nat.mul_div_cancel_left t hs
  unfold owner?
  rw [if_neg (by rw [get_val]; omega)]
  simp only [hd, hdiv, hmod, htt]
  simp [hr, ht]

end IdGrid

end GordieHowe.RealizedProgram
