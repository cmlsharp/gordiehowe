-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.FieldInterps.Registry
public import GordieHowe.ProofSystem.FieldProof.OutsideReader

@[expose] public section

/-!
# The registry's readers of a field outside listed elements

At every field of a descriptor (`InterpDesc`), the reader of a uniform field element outside a
listed finite set (`FieldProof.outsideReader` at the field's C++ reader `InterpDesc.reader`),
under the load condition,
implied by the check on the registry's numerals (`outsideOkB`: the field reader's draws and bytes and the
field's size).
-/

namespace GordieHowe.InterpDesc

open RealizedProgram

variable (D : InterpDesc)

/-- **The load condition of field `f`'s reader outside `n` listed elements, on the numerals**:
`2 (D + 1) (2 b + 3)^D · n ≤ |K|` at the reader's `D` draws of `b` bytes (`loadN`) and the
field's size (`cardN`). -/
def outsideOkB (f n : ℕ) : Bool :=
  Nat.ble (2 * ((D.loadN f).1 + 1) * (2 * (D.loadN f).2 + 3) ^ (D.loadN f).1 * n) (D.cardN f)

/-- **The numerals' check gives the load condition** of the field's reader outside at most `n`
listed elements. -/
theorem outsideLoadOk_of_outsideOkB (f : ℕ) {e : List ℕ} {n : ℕ} (hn : e.length ≤ n)
    (h : D.outsideOkB f n = true) : FieldProof.OutsideLoadOk (D.reader f) e := by
  obtain ⟨h1, h2⟩ := D.load_eq f
  refine FieldProof.OutsideLoadOk.of_length_le hn ?_
  rw [h1, h2, D.card f, D.specCard_eq f]
  exact Nat.le_of_ble_eq_true h

/-- **The reader of field `f` outside the listed elements** `e`, reading `d` where it rejects. -/
def outsideReader (f : ℕ) (e : List ℕ) (h : D.outsideOkB f e.length = true)
    (d : FieldProof.Outside (FieldProof.outsideSet (D.interp f).K e)) :
    SPBCS.CReader (FieldProof.Outside (FieldProof.outsideSet (D.interp f).K e)) :=
  FieldProof.outsideReader (D.reader f) e (D.outsideLoadOk_of_outsideOkB f le_rfl h) d

end GordieHowe.InterpDesc
