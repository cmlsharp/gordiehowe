-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Model.IOP.PartCharges
public import GordieHoweNative.Language.ProofForms

@[expose] public section

/-!
# The fractions of a batch under the linear terminal, as data

The fractions of a batch under the linear terminal, with its zerocheck point in the form `pt`, on a
field of `q` elements with `qc` terminal challenges (`fracsLin`, the point's `pointFracs`), with
no Mathlib import, so that the figures' check can compute them. Their values are the batch's
charges (`BatchedZerocheck.Linear.map_fracsLin`, in
`GordieHowe/ProofSystem/Zerocheck/LinearTerminal/Charges.lean`). The batch's moves (`roundsLin`),
and a batch's phase's at either terminal (`BatchedZerocheck.movesAt`).
-/

namespace GordieHowe.BatchedZerocheck.Linear

open IOP IOP.PartCharges
open GordieHowe.RealizedProgram (BatchPoint)

/-- **The fractions of the zerocheck point of `n` coordinates in the form `pt`** on a field of `q`
elements: `n/q` for the point in one move, `1/q` for each coordinate. -/
def pointFracs (q n : Nat) : BatchPoint → List Frac
  | .oneMessage => [⟨n, q⟩]
  | .coordinates => List.replicate n ⟨1, q⟩

/-- **The fractions of a batch under the linear terminal** of degree `D` with its zerocheck point
in the form `pt`, on a field of `q` elements with `qc` terminal challenges: the point's, then
`D (w − 1)/q`, `n` copies of `D/q`, `D/qc` and `1/q`. -/
def fracsLin (q qc D w n : Nat) (pt : BatchPoint) : PartCharges Frac :=
  diag (pointFracs q n pt ++ ⟨D * (w - 1), q⟩ :: (List.replicate n ⟨D, q⟩ ++ [⟨D, qc⟩, ⟨1, q⟩]))

/-- **The moves of the zerocheck point of `n` coordinates in the form `pt`**: one, or `n`. -/
def pointMoves (n : Nat) : BatchPoint → Nat
  | .oneMessage => 1
  | .coordinates => n

/-- **The moves of a batch under the linear terminal** of degree `D` with `n` rounds and its
zerocheck point in the form `pt`: the point's, then `2 n + 5` and the `D − 1` moves of `d`. -/
def roundsLin (D n : Nat) (pt : BatchPoint) : Nat := pointMoves n pt + (2 * n + 5 + (D - 1))

end GordieHowe.BatchedZerocheck.Linear

namespace GordieHowe.BatchedZerocheck

open GordieHowe.RealizedProgram (BatchTerminal)

/-- **The moves of a batch's phase at the terminal `t`** of degree `D` with `n` zerocheck rounds:
`2 n + 5` at the product terminal, the linear terminal's at its point form (`Linear.roundsLin`). -/
def movesAt : BatchTerminal → Nat → Nat → Nat
  | .products, _, n => 2 * n + 5
  | .linear pt, D, n => Linear.roundsLin D n pt

end GordieHowe.BatchedZerocheck

namespace GordieHowe.RealizedProgram

open GordieHowe.IOP

/-- **A batch's own entries at the terminal `t` as fractions** (`BatchTerminal.share`), with its
fractions `c pt` at each point form `pt`: none at the product terminal, its fractions at the
terminal's point form at the linear terminal. -/
def BatchTerminal.shareFracs :
    BatchTerminal → (BatchPoint → PartCharges Frac) → List (PartCharges Frac)
  | .products, _ => []
  | .linear pt, c => [c pt]

end GordieHowe.RealizedProgram
