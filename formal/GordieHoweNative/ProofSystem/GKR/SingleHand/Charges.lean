-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Model.IOP.PartCharges

@[expose] public section

/-!
# The fractions of the single-hand GKR, as data

The fractions of the single-hand protocol at its layers' input dimensions on a field of `q`
elements with `qc` terminal challenges (`layerFracs`, `tailFracsOfDims`, `fracListOfDims`,
`fracsOfDims`, and `fracsOfShape` at a shape bound), with no Mathlib import, so that the figures' check can compute them. Their values
are the protocol's charges (`GKR.SingleHand.map_fracsOfDims`, in
`GordieHowe/ProofSystem/GKR/SingleHand/Charges.lean`).
-/

namespace GordieHowe.GKR.SingleHand

open IOP IOP.PartCharges

/-- **The fractions of one layer** on a field of `q` elements with `qc` terminal challenges and
weights point fraction `w`. -/
def layerFracs (q qc : Nat) (w : Frac) (b : Nat) : List Frac :=
  w :: (List.replicate b ⟨2, q⟩ ++ [⟨2, qc⟩])

/-- **The fractions of the later layers and the last `alpha` at the input dimensions `bs`**. -/
def tailFracsOfDims (q qc : Nat) : List Nat → List Frac
  | [] => [⟨1, q⟩]
  | b :: bs => layerFracs q qc ⟨2, q⟩ b ++ tailFracsOfDims q qc bs

/-- **The fraction list of the single-hand protocol at the layers' input dimensions `bs`** on a
field of `q` elements with `qc` terminal challenges; none at the empty list. -/
def fracListOfDims (q qc : Nat) : List Nat → List Frac
  | [] => []
  | b :: bs => layerFracs q qc ⟨1, q⟩ b ++ tailFracsOfDims q qc bs

/-- **The fractions of the single-hand protocol at the layers' input dimensions `bs`**: the
diagonal charges of `fracListOfDims`. -/
def fracsOfDims (q qc : Nat) (bs : List Nat) : PartCharges Frac := diag (fracListOfDims q qc bs)

/-- **The fractions of the single-hand protocol at a shape bound**: `L` layers, each of input
dimension `w` (`fracsOfDims` at `List.replicate L w`). -/
def fracsOfShape (q qc w L : Nat) : PartCharges Frac := fracsOfDims q qc (List.replicate L w)

end GordieHowe.GKR.SingleHand
