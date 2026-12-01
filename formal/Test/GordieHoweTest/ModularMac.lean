-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Realizations.ModularMac
public import Mathlib.Algebra.Field.ZMod

/-!
# The modular MAC tail's accumulator at a non-Boolean operand, at a concrete instance

`ModularMac.fieldRow_ne_acc_of_two` at one chunk of width `1` over `ZMod 2`: the field row and the
accumulator of `natBits X_A` differ at `X_A = (2)` in `ZMod 3`.
-/

public section

namespace GordieHoweTest.ModularMac

open GordieHowe Conv

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

/-- **The one-bit basis of `ZMod 2`**: the element `1`, coordinate `x = 1`. -/
def oneBitBasis : MACBasis 1 (ZMod 2) where
  e := fun _ => 1
  unpack := fun x _ => decide (x = 1)
  pack_unpack := by decide
  pack_injective := by decide

/-- **The field row and the accumulator differ at a non-Boolean operand, at a concrete instance**
(`fieldRow_ne_acc_of_two`): one chunk of width `1` over `H = ZMod 2` with the one-bit basis, no
taps, weight `1`, and `X_A = (2)` in `K = ZMod 3`, where the matrix entry is `1` and `2 · 1 < 3`. -/
theorem fieldRow_ne_acc_example :
    let XA : Fin 1 → Fin 1 → ZMod 3 := fun c b => if c.1 = 0 ∧ b.1 = 0 then 2 else 0
    (∑ c, ∑ b, (Conv.matrix ∅ (bitsNat oneBitBasis ((fun _ => (1 : ZMod 2)) c)) 0 b : ZMod 3) *
        XA c b) ≠
      (ModularMac.acc ∅ oneBitBasis (fun _ => (1 : ZMod 2)) (ModularMac.natBits XA) 0 : ZMod 3) :=
  ModularMac.fieldRow_ne_acc_of_two (p := 3) ∅ oneBitBasis (fun _ => 1) Nat.one_pos Nat.one_pos 0
    (by decide) (by decide)

end GordieHoweTest.ModularMac
