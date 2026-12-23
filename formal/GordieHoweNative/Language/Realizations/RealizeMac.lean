-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.Realizations.RealizeLookup

/-!
# GordieHowe: the compiled definitions of `GordieHowe.Language.Realizations.RealizeMac`

The definitions of `GordieHowe.Language.Realizations.RealizeMac` that the certificate checkers run, and the
facts their bodies use, in the Mathlib-free library `GordieHoweNative`, which Lake compiles to
a shared library (`precompileModules`): native mode runs the checkers as compiled code. The
declarations keep their names. Their lemmas are in
`GordieHowe/Language/Realizations/RealizeMac.lean`, which imports this module.
-/

local notation "ℕ" => Nat

@[expose] public section

namespace GordieHowe.RealizedProgram

open Export
section

variable {ir : RealizedProgram} {primeNodes : ℕ → List String} {L : ℕ → ℕ → Option Ivl}

variable (ir) in
/-- **A tail of a check over a field**: `macTailAtB` at odd characteristic or `macTailTwoB`. -/
def sideTailB (pid d : ℕ) (z : Expr) (b : ℕ) (real : MacRealization) (t : ℕ) : Bool :=
  (ir.macTailAtB pid d z b real t && decide (2 < ir.charOf (ir.domainField d))) ||
    ir.macTailTwoB pid d z b real t

variable (ir) in
/-- **`MacCommon` as a Boolean**: `c` is realized by a MAC (a link fails) meeting the
conditions every MAC realization meets, whatever its tail. -/
def macCommonB (pid : ℕ) (c : CrossPred) : Bool :=
  match c.real with
  | .mac _ =>
    decide (c.kind.width = 1) && decide (0 < c.mac.width) &&
      decide (c.mac.macField < ir.fields.length) && ir.macKeyB pid c.mac && ir.macTagB c.mac &&
      ir.macOperandsB c.x c.y c.mac && ir.macBlindsBeforeB c.mac
  | .link _ => false

variable (ir) in
/-- **`MacHosted` as a Boolean**: the conditions of a MAC that `x`'s domain hosts. -/
def macHostedB (pid : ℕ) (c : CrossPred) : Bool :=
  ir.macCommonB pid c && decide (ir.domainField c.dx = c.mac.macField) &&
    decide (ir.exprLen c.x ≤ c.mac.chunks * c.mac.width) &&
    decide (ir.exprLen c.y = ir.exprLen c.x) && ir.macHalfB pid c

variable (ir) in
/-- **`MacHostedCore` as a Boolean**, except its tail (which the caller matches). -/
def macHostedCoreB (pid : ℕ) (c : CrossPred) : Bool :=
  ir.macHostedB pid c && decide (2 < ir.charOf (ir.domainField c.dy))

variable (ir) in
/-- **`MacTwoCore` as a Boolean**, except its tail (which the caller matches). -/
def macTwoCoreB (pid : ℕ) (c : CrossPred) : Bool :=
  ir.macCommonB pid c && decide (c.mac.hPredicate = none) &&
    decide (ir.exprLen c.x = c.mac.chunks * c.mac.width) &&
    decide (ir.exprLen c.y = c.mac.chunks * c.mac.width)

variable (ir) in
/-- **`MacModularCore` as a Boolean** at the modular tail `t`, except the tail's equation (which
the caller matches). -/
def macModularCoreB (pid : ℕ) (c : CrossPred) (t : ModularTail) : Bool :=
  ir.macHostedB pid c && decide (0 < c.mac.chunks) && ir.modularTailB pid c t

end

end GordieHowe.RealizedProgram
