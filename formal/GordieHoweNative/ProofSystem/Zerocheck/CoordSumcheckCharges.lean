-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Model.IOP.PartCharges

@[expose] public section

/-!
# The fractions of the coordinate sumcheck, as data

The fractions of `m` coordinate-sumcheck rounds on a field of `q` elements
(`coordSumcheckFracs`), with no Mathlib import, so that the figures' check can compute them. Their
values are the rounds' charges (`FieldProof.MaskedReduction.map_coordSumcheckFracs`, in
`GordieHowe/ProofSystem/Zerocheck/CoordSumcheckCharges.lean`).
-/

namespace GordieHowe.FieldProof.MaskedReduction

open IOP IOP.PartCharges

/-- **The fractions of `m` coordinate-sumcheck rounds** on a field of `q` elements: `m` copies of
`2 / q`. -/
def coordSumcheckFracs (q m : Nat) : PartCharges Frac :=
  diag (List.replicate m ⟨2, q⟩)

end GordieHowe.FieldProof.MaskedReduction
