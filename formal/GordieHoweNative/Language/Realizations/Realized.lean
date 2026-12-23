-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.RealizedProgram.Protocol

/-!
# GordieHowe: the compiled definitions of `GordieHowe.Language.Realizations.Realized`

The definitions of `GordieHowe.Language.Realizations.Realized` that the certificate checkers run, and the
facts their bodies use, in the Mathlib-free library `GordieHoweNative`, which Lake compiles to
a shared library (`precompileModules`): native mode runs the checkers as compiled code. The
declarations keep their names. Their lemmas are in
`GordieHowe/Language/Realizations/Realized.lean`, which imports this module.
-/

local notation "ℕ" => Nat

@[expose] public section

namespace GordieHowe.RealizedProgram

open Export
/-- **A member of a table group's LogUp sum**: `(pred, needle, first, count)`, the coordinates
`[first, first + count)` of needle `needle` (an index into the `in` predicate's needles) of the `in`
predicate `pred` (`TableGroup.members`). -/
abbrev Member : Type := ℕ × ℕ × ℕ × ℕ

namespace Member

/-- The `in` predicate of a member. -/
def pred (m : Member) : ℕ := m.1

/-- The needle of a member, an index into its predicate's needles. -/
def needle (m : Member) : ℕ := m.2.1

/-- The first coordinate of a member. -/
def first (m : Member) : ℕ := m.2.2.1

/-- The number of coordinates of a member. -/
def count (m : Member) : ℕ := m.2.2.2

end Member

section

variable (ir : RealizedProgram)

/-- **The lookup realization of a predicate body**: an `in` realized by lookups. -/
def lookupOf? : PredBody → Option LookupRealization
  | .mem _ _ _ (.lookup r) => some r
  | _ => none

/-- **Needle `n` of predicate `p`**, an expression of its lookup realization (a default expression
when `p` has none). -/
def needleExpr (p n : ℕ) : Expr :=
  ((lookupOf? (ir.predicate p).body).map fun r => r.needles.getD n default).getD default

/-- **The size `T` of table `t`**: the range `[0, T)`, the size of a committed table's first
column (the one a single-record `in` reads, `RealizedProgram.InRows`), or the length of the expression whose
coordinates are the rows. -/
def tableSize (t : ℕ) : ℕ :=
  match (ir.table t).rows with
  | .range T => T
  | .columns cols => (ir.value (cols.headD 0)).size
  | .expr e' => ir.exprLen e'

/-- **The challenge `α` of table `t`.** -/
def alphaOf (t : ℕ) : ℕ := (ir.table t).alpha

/-- **The challenge of copy `redraw` of table `t`'s LogUp identity**: the table's challenge `α`
for the first copy (`none`), the challenge `j` of the second draw for `some j`. -/
def copyChal (t : ℕ) (redraw : Option ℕ) : ℕ := redraw.getD (ir.alphaOf t)

/-- **Copy `redraw` of table `t` is one the program draws**: the first copy, or the second at the
redraw of the table's challenge (`redrawOf`). -/
def copyOkB (t : ℕ) (redraw : Option ℕ) : Bool :=
  match redraw with
  | none => true
  | some j => ir.redrawOf (ir.alphaOf t) == some j

/-- **Group `g` of table `t`.** -/
def groupOf (t g : ℕ) : TableGroup := (ir.table t).groups.getD g default

/-- **The members of group `g` of table `t`**, in the order its LogUp sum reads them. -/
def members (t g : ℕ) : List Member := (ir.groupOf t g).members

/-- **The number of needles of group `g` of table `t`**: the coordinates of its members. -/
def groupCount (t g : ℕ) : ℕ := ((ir.members t g).map Member.count).sum

/-- **The number of groups of table `t`.** -/
def groupCountOf (t : ℕ) : ℕ := (ir.table t).groups.length

/-- **The largest table challenge `j` avoids**: `tmax` for the sampler `fieldMinusTables (range
tmax)`, `0` otherwise. -/
def tmaxOf (j : ℕ) : ℕ :=
  match (ir.challenge j).sampler with
  | .fieldMinusTables (.range T) => T
  | _ => 0

/-- Whether a predicate body is a field `equal`. -/
def _root_.GordieHowe.RealizedProgram.PredBody.isEqual : PredBody → Bool
  | .equal _ _ _ _ => true
  | _ => false


/-- **The error numerator of predicate `p`'s MAC when keyed by challenge `j`**: for a MAC-realized
cross-field `equal` whose key is `j`, its key form's numerator (`MacKeyForm.numerator`: the chunk
count for powers, `1` for independent keys); no numerator for a cross-field `equal` keyed by
another challenge or realized by a link, or for a predicate of another kind. -/
def macNumeratorOf (j p : ℕ) : Option ℕ :=
  match (ir.predicate p).body with
  | .cross c =>
    if c.real.isMac = true ∧ c.mac.key = j then some (c.mac.keys.numerator c.mac.chunks)
    else none
  | .equal _ _ _ _ => none
  | .mem _ _ _ _ => none
  | .mod _ _ _ _ _ => none

/-- **The error numerators of the MACs keyed by challenge `j`**: one per cross-field `equal`
whose key is `j`. -/
def macNumeratorsAt (j : ℕ) : List ℕ :=
  (List.range ir.predicates.length).filterMap (ir.macNumeratorOf j)

/-- **The groups at challenge `j`**: the pairs `(t, g)` of a table `t` with challenge `j` and one
of its groups `g`. -/
def realGroups (j : ℕ) : List (ℕ × ℕ) :=
  ((List.range ir.tables.length).filter fun t => ir.alphaOf t = j).flatMap fun t =>
    (List.range (ir.groupCountOf t)).map fun g => (t, g)

/-- **The error terms at challenge `j`**: per group at `j`, its lookup polynomial's degree bound
`N_g + T − 1` (`N_g` needles, `T` rows: the range `[0, T)` or another table's) and the number
`tmax` of values `j` avoids; per MAC keyed by `j`, its key form's error numerator
(`macNumeratorsAt`, `MacKeyForm.numerator`). -/
def realErrorTerms (j : ℕ) : List (ℕ × ℕ) :=
  (ir.realGroups j).map (fun tg => (ir.groupCount tg.1 tg.2 + ir.tableSize tg.1 - 1, ir.tmaxOf j)) ++
    (ir.macNumeratorsAt j).map fun n => (n, ir.tmaxOf j)

end

/-- Whether a predicate body is a `mod_0` (an integer equality). -/
def _root_.GordieHowe.RealizedProgram.PredBody.isIntEq : PredBody → Bool
  | .mod _ 0 _ _ _ => true
  | _ => false

/-- **Whether a predicate body is a `mod_q` in the field form**: `isFieldForm` at a predicate read
from a walk of the predicates (`isFieldForm_eq`). -/
def PredBody.isFieldForm : PredBody → Bool
  | .mod _ _ _ _ real => real.form == .field
  | _ => false

end GordieHowe.RealizedProgram
