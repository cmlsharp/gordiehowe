-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHowe.Applications.Configuration.Instantiate

/-!
# Tests of `instantiate_config`'s argument matching and readable statements

A toy record and toy templates, instantiated with named arguments:

* a binder `_F` takes the argument named `F`;
* the projections of a record argument (a constant) are reduced, those of any other argument stay
  folded;
* with `at p`, a template whose arguments read the command's proof-system binder is stated at
  `p` through `id`;
* a name given twice, a name no template carries, two binders of one template with one name and
  an argument of the wrong type are errors;
* the stated type is beta-reduced where a function argument is applied, and an instance whose
  last argument is the proof-system binder has the template at the other arguments as its value
  (eta).
-/

open Lean Meta

namespace GordieHoweTest.ConfigInstantiate

/-- A toy record: two figures. -/
structure Toy where
  /-- The first figure. -/
  n : Nat
  /-- The second figure. -/
  m : Nat

/-- A toy proof system. -/
structure PS where
  /-- Its size. -/
  size : Nat

namespace Tmpl

/-- The first figure plus one; the facts are not read. -/
@[config_template]
def bump (R : Toy) (_F : Unit) : Nat :=
  R.n + 1

/-- The second figure of a setting-like argument is at least zero. -/
@[config_template]
theorem m_nonneg (S : Toy) : 0 ≤ S.m :=
  Nat.zero_le _

/-- A positive number is positive. -/
@[config_template]
theorem pos (k : Nat) (h : 0 < k) : 0 < k :=
  h

end Tmpl

/-- The toy record. -/
def toy : Toy := ⟨2, 3⟩

/-- The toy proof system. -/
def ps : PS := ⟨7⟩

instantiate_config GordieHoweTest.ConfigInstantiate.A from [GordieHoweTest.ConfigInstantiate.Tmpl]
  (R := toy) (F := ()) (S := Toy.mk 4 5)

instantiate_config GordieHoweTest.ConfigInstantiate.B from [GordieHoweTest.ConfigInstantiate.Tmpl]
  (C : PS) => (k := C.size + 1) (h := Nat.succ_pos _) at ps

/-- The printed value of a definition and the printed type of a constant. -/
def printed (n : Name) : MetaM (String × String) := do
  let some ci := (← getEnv).find? n | throwError "missing {n}"
  let v ← match ci.value? (allowOpaque := true) with
    | some v => pure (toString (← ppExpr v))
    | none => pure ""
  return (v, toString (← ppExpr ci.type))

run_meta do
  -- `_F` takes `F`, and the record's projection is reduced in the value.
  let (v, _) ← printed `GordieHoweTest.ConfigInstantiate.A.bump
  unless v == "2 + 1" do throwError "A.bump's value: {v}"
  -- The constructor application is not a record argument: its projection stays folded.
  let some ci := (← getEnv).find? `GordieHoweTest.ConfigInstantiate.A.m_nonneg |
    throwError "A.m_nonneg"
  unless (ci.type.find? fun e => e.isAppOf ``Toy.m).isSome do
    throwError "A.m_nonneg's statement reduced the projection: {← ppExpr ci.type}"
  -- `at ps`: stated at `ps`, its value the instance at a free proof system through `id`.
  let some cb := (← getEnv).find? `GordieHoweTest.ConfigInstantiate.B.pos | throwError "B.pos"
  let (_, t) ← printed `GordieHoweTest.ConfigInstantiate.B.pos
  unless t == "0 < ps.size + 1" do throwError "B.pos's type: {t}"
  let some val := cb.value? (allowOpaque := true) | throwError "B.pos has no value"
  unless val.isAppOf ``id do throwError "B.pos's value is not through id: {← ppExpr val}"

example : A.bump = 2 + 1 := rfl

/-- error: instantiate_config: the argument R is given twice -/
#guard_msgs in
instantiate_config GordieHoweTest.ConfigInstantiate.D from [GordieHoweTest.ConfigInstantiate.Tmpl]
  (R := toy) (R := toy)

/-- error: instantiate_config: no template of [GordieHoweTest.ConfigInstantiate.Tmpl] has a binder named Q -/
#guard_msgs in
instantiate_config GordieHoweTest.ConfigInstantiate.E from [GordieHoweTest.ConfigInstantiate.Tmpl]
  (R := toy) (F := ()) (Q := toy)

/-- error: instantiate_config: the argument R does not have the type of the binder R of GordieHoweTest.ConfigInstantiate.Tmpl.bump, Toy -/
#guard_msgs in
instantiate_config GordieHoweTest.ConfigInstantiate.H from [GordieHoweTest.ConfigInstantiate.Tmpl]
  (R := (5 : Nat))

namespace Twice

/-- Two binders with one argument name (`_k` takes `k`). -/
@[config_template]
theorem dup (k : Nat) (_k : Nat) : k = k :=
  rfl

end Twice

/-- error: instantiate_config: two binders of GordieHoweTest.ConfigInstantiate.Twice.dup are named _k -/
#guard_msgs in
instantiate_config GordieHoweTest.ConfigInstantiate.J from [GordieHoweTest.ConfigInstantiate.Twice]
  (k := 1)

namespace Apply

/-- A function at the proof system's size. -/
@[config_template]
noncomputable def applyAt (f : Nat → Nat) (C : PS) : Nat :=
  f C.size

/-- The proof system's size is at most a function above the identity at it. -/
@[config_template]
theorem le_applyAt (f : Nat → Nat) (C : PS) (h : ∀ n, n ≤ f n) : C.size ≤ f C.size :=
  h _

end Apply

instantiate_config GordieHoweTest.ConfigInstantiate.K from [GordieHoweTest.ConfigInstantiate.Apply]
  (C : PS) => (f := fun n => n + 1) (C := C) (h := fun n => Nat.le_succ n) at ps

run_meta do
  -- Beta: the function argument applied in the statement is reduced.
  let (_, t) ← printed `GordieHoweTest.ConfigInstantiate.K.le_applyAt
  unless t == "ps.size ≤ ps.size + 1" do throwError "K.le_applyAt's type: {t}"
  -- Eta: the definition's value is the template at the function, not `fun C => …` of it.
  let some cd := (← getEnv).find? `GordieHoweTest.ConfigInstantiate.K.applyAt |
    throwError "K.applyAt"
  let some val := cd.value? (allowOpaque := true) | throwError "K.applyAt has no value"
  unless val.isAppOf ``Apply.applyAt && !val.isLambda do
    throwError "K.applyAt's value: {← ppExpr val}"

end GordieHoweTest.ConfigInstantiate
