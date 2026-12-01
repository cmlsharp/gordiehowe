-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Model.IOP.PartCharges

@[expose] public section

/-!
# The fraction of the Frobenius response, as data

The fraction of the Frobenius response on a field of `q` elements (`fracs`), with no Mathlib
import, so that the figures' check can compute it. Its value is the response's charge
(`Frobenius.map_fracs`, in `GordieHowe/ProofSystem/RingSwitching/Frobenius/Charges.lean`).
-/

namespace GordieHowe.Frobenius

open IOP IOP.PartCharges

/-- **The fraction of the Frobenius response** on a field of `q` elements: `⟨1, q⟩`. -/
def fracs (q : Nat) : PartCharges Frac := diag [⟨1, q⟩]

end GordieHowe.Frobenius
