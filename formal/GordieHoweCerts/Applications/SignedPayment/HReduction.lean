-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.HRootTargets
public import GordieHoweCerts.Applications.SignedPayment.HBitStagePacket
public import GordieHoweCerts.Applications.SignedPayment.HProductFromPacket
public import GordieHowe.ProofSystem.Folding.V2SignedOpeningPair

@[expose] public section

/-!
# Physical signed H reduction

The combined logical vector contains the fifteen direct GKR rows, the
terminal input row, the 334 affine rows, both batched zerocheck rows, and
the sixteen squaring-chain measurement masks. The bit coordinates of the
terminal input pass through the stage; the affine bit coordinates and the
batch product have their separate source-derived routes. All weights and
message values are read from the same checked packet.
-/

namespace GordieHowe.Folding.SignedPaymentHReduction

open GordieHowe
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireRoot
open GordieHowe.Folding.V2WalletWireRootSigned
open GordieHowe.Folding.V2SignedOpeningPair
open GordieHowe.Folding.SignedPaymentGkrLogical
open GordieHowe.Folding.SignedPaymentGkrRows
open GordieHowe.Folding.SignedPaymentGkrInput
open GordieHowe.Folding.SignedPaymentHAffinePacket
open GordieHowe.Folding.SignedPaymentHBatchRows
open GordieHowe.Folding.SignedPaymentHBitStagePacket
open GordieHowe.Folding.SignedPaymentHProductFromPacket
open GordieHowe.Folding.SignedPaymentRootChild
open GordieHowe.Folding.SignedPaymentHRootTargets

/-- `TreeLayout::mask_L[bit] = 65 + 350`; the first sixteen cells are
the native `sigma(k)` masks, followed by 120 squaring-chain cells. -/
def bitMaskBase : Nat := 415

def bitMaskTwist (k : Fin 16) : Nat :=
  if k.val = 0 then 0 else 16 + k.val * (k.val + 1) / 2 - 1

theorem bitMaskTwist_bound (k : Fin 16) : bitMaskTwist k < 136 := by
  fin_cases k <;> decide

/-- The stage remainder adds `sigma(k)^(2^k)` to its RHS and the same
twisted mask cell to its coefficients. Its measurement rows add the
untwisted mask cells. Both are scaled by their root row weight. -/
def maskCoefficient (root : Fin 368 → GF2_128)
    (i : Fin 325780) : GF2_128 :=
  ((List.finRange 16).map fun k =>
    (if i.val = bitMaskBase + bitMaskTwist k then root ⟨15, by decide⟩ else 0) +
    (if i.val = bitMaskBase + k.val then
      root ⟨16 + k.val, by have := k.isLt; omega⟩ else 0)).sum

def termCoefficient (terms : List (Fin 325780 × GF2_128))
    (i : Fin 325780) : GF2_128 :=
  ((terms.filter fun (pos, _) => pos == i).map (·.2)).sum

/-- The non-bit part of the terminal GKR input row is retained by the
stage remainder. Packed bit coordinates are handled by `gkrEqContribution`.
The masked bit-stage basis also contributes its own 16 measurement masks. -/
noncomputable def logicalCoefficients (params : ByteArray)
    (packet : Packet 32) (statement : ByteArray)
    (system : V2WalletWireNativeTranscript.SystemMeta) :
    Option (Fin 325780 → GF2_128) := do
  let layer ← hGkr packet statement system
  let gkr ← hRows packet statement system
  let pub ← GordieHowe.Folding.SignedPaymentPhasePublic.publics packet statement system
  let input ← hInputRow pub.2 gkr.2
  let affine ← contribution packet statement system
  let batch ← SignedPaymentHBatchRows.rows params packet statement system
  let stage ← hStageWeights packet statement system
  let root ← hRootWeights packet statement system
  let eqWords ← gkrEqContribution packet statement system
  pure fun i =>
    layer.2 i + affine.2 i + eqWords i + maskCoefficient root i +
    (if 617 ≤ i.val ∧ i.val < 77561 then 0 else
      root ⟨15, by decide⟩ * stage ⟨0, by decide⟩ *
        ((input.terms.filter fun (_, pos) => pos == i).map (·.1)).sum) +
    root ⟨15, by decide⟩ * stage ⟨335, by decide⟩ *
      termCoefficient batch.2.terms i +
    root ⟨366, by decide⟩ * termCoefficient batch.1.terms i

/-- The exact H `Reduction` expected by the signed opening pair. Its
eleven target values and all 32,200 committed coefficients are computed
from the original packet, statement, and fixed ViewMap certificate. -/
noncomputable def reduction (params : ByteArray)
    (system : V2WalletWireNativeTranscript.SystemMeta) :
    Reduction GF2_128 53 11 619 := fun x domain main => do
  let packet := x.2
  let statement := x.1
  let physical ← packet.domains[1]?
  if domain.data.toList.map UInt8.toFin != physical then none else
  let prefixes ← V2WalletWireNativeTranscript.prefixes packet statement system
  if prefixes.getLast? != some main then none else
  let t ← targets params packet statement system
  let C ← logicalCoefficients params packet statement system
  let product ← part params packet statement system
  let productVector ← hProductVector [product]
  let delta ← hFrobeniusDeltas packet statement system
  pure {
    target := t
    accumulate := fun alpha i j =>
      let combined := fun pos : Fin 325780 =>
        C pos + (productVector[pos.val]?.getD 0)
      let base := rowCoefficient 619 32200 (hAccumulate combined alpha) i j
      let frob := fun pos : Fin 32200 =>
        atCell (frobeniusCells hResponseCell hSquareCell hChainRelations
          (List.ofFn delta) (alpha ⟨9, by decide⟩)
          (alpha ⟨10, by decide⟩)) pos
      base + rowCoefficient 619 32200 frob i j
  }

theorem mask_cell_range (k : Fin 16) :
    bitMaskBase + k.val < 325780 ∧
    bitMaskBase + bitMaskTwist k < 325780 := by
  have h := bitMaskTwist_bound k
  have hk := k.isLt
  simp [bitMaskBase]
  omega

end GordieHowe.Folding.SignedPaymentHReduction
