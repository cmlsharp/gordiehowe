-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.Realizations.RealizeGrouped

/-!
# GordieHowe: the compiled definitions of `GordieHowe.Language.Realizations.Derivation.Events`

The definitions of `GordieHowe.Language.Realizations.Derivation.Events` that the certificate checkers run, and the
facts their bodies use, in the Mathlib-free library `GordieHoweNative`, which Lake compiles to
a shared library (`precompileModules`): native mode runs the checkers as compiled code. The
declarations keep their names. Their lemmas are in
`GordieHowe/Language/Realizations/Derivation/Events.lean`, which imports this module.
-/

local notation "ℕ" => Nat

@[expose] public section

namespace GordieHowe.RealizedProgram

open Export
section

variable {ir : RealizedProgram} {primeNodes : ℕ → List String}

variable (ir) in
/-- **The interval-free MAC shape of a MAC-realized cross-field `equal` `c`, decided**, by the
tail: `macHostedCoreB`, `macTwoCoreB`, `macModularCoreB`. -/
def macTailCoreB (pid : ℕ) (c : CrossPred) : Bool :=
  match c.mac.tail with
  | .hosted _ => ir.macHostedCoreB pid c
  | .twoTail _ => ir.macTwoCoreB pid c
  | .modular t => ir.macModularCoreB pid c t

variable (ir) in
/-- **The interval-free MAC shape of the cross-field `equal` `c`, decided**: `c` is realized by
a MAC (a link fails) of the shape `macTailCoreB`. -/
def macCoreOkB (pid : ℕ) (c : CrossPred) : Bool :=
  match c.real with
  | .mac _ => ir.macTailCoreB pid c
  | .link _ => false

end

end GordieHowe.RealizedProgram
