-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.GkrRows
public import GordieHowe.ProofSystem.Folding.SignedPaymentInputMap

@[expose] public section

/-!
# Signed V2 GKR terminal input rows

The source circuit's terminal `Final` claim is evaluated on the compiler's
five fixed input-to-tree runs. Public circuit inputs are explicit here and
must be constructed from the signed statement and phase run before these
rows can enter the final reduction.
-/

namespace GordieHowe.Folding.SignedPaymentGkrInput

open GordieHowe GordieHowe.GKR
open GordieHowe.Folding.V2WalletWireGkrCircuit
open GordieHowe.Folding.SignedPaymentInputMap

def aForm (pub : Fin 1934 → GoldilocksExt2)
    (x : Fin (2 ^ 15)) : AffineForm GoldilocksExt2 (Fin 24621) :=
  if hp : x.val < 1934 then .ofConst (pub ⟨x.val, hp⟩)
  else if hi : x.val < 26161 then
    match aInputL ⟨x.val, hi⟩ with
    | some j => .var j
    | none => 0
  else 0

def hForm (pub : Fin 58 → GF2_128)
    (x : Fin (2 ^ 19)) : AffineForm GF2_128 (Fin 325780) :=
  if hp : x.val < 58 then .ofConst (pub ⟨x.val, hp⟩)
  else if hi : x.val < 320593 then
    match hInputL ⟨x.val, hi⟩ with
    | some j => .var j
    | none => 0
  else 0

def aForms : SourceInput.InputForms GoldilocksExt2 (Fin 24621)
    (Fin 1934 → GoldilocksExt2) 15 where
  form := aForm

def hForms : SourceInput.InputForms GF2_128 (Fin 325780)
    (Fin 58 → GF2_128) 19 where
  form := hForm

/-- The terminal claim with the native GKR pad range `30..419`. -/
noncomputable def aInputRow (pub : Fin 1934 → GoldilocksExt2)
    (fin : GordieHowe.GKR.SingleHand.Final GoldilocksExt2
      (Fin aSource.shPads) (2 ^ aSource.tail.inputDim)) :
    Option (AffineForm GoldilocksExt2 (Fin 24621)) :=
  if h : aSource.shPads = 390 then
    some (GordieHowe.GKR.SingleHand.inputClaim aSource aForms
      (fun i => ⟨30 + i.val, by have := i.isLt; omega⟩) pub fin)
  else none

/-- The terminal claim with the native GKR pad range `65..414`. -/
noncomputable def hInputRow (pub : Fin 58 → GF2_128)
    (fin : GordieHowe.GKR.SingleHand.Final GF2_128
      (Fin hSource.shPads) (2 ^ hSource.tail.inputDim)) :
    Option (AffineForm GF2_128 (Fin 325780)) :=
  if h : hSource.shPads = 350 then
    some (GordieHowe.GKR.SingleHand.inputClaim hSource hForms
      (fun i => ⟨65 + i.val, by have := i.isLt; omega⟩) pub fin)
  else none

end GordieHowe.Folding.SignedPaymentGkrInput
