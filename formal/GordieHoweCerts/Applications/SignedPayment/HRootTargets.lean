-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.HBatchRows
public import GordieHoweCerts.Applications.SignedPayment.HAffinePacket
public import GordieHoweCerts.Applications.SignedPayment.GkrLogical

@[expose] public section

/-!
# The eleven signed H opening targets

`TreeRows::stage` replaces the 336 touching rows by one remainder and
16 measurement rows. The root order retains the first 15 GKR layer rows,
puts the remainder in slot 15 and measurements in slots 16..31, and leaves
the bit batch's terminal zerocheck row at slot 366. The other original
touching slots are disabled. The root then supplies eight child
measurements and one final RHS; the two Frobenius RHSs are appended.
-/

namespace GordieHowe.Folding.SignedPaymentHRootTargets

open GordieHowe
open GordieHowe.QROM GordieHowe.SPBCS GordieHowe.SPBCS.Enc
open GordieHowe.Folding.V2ResponseReplay
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletWireBranches
open GordieHowe.Folding.V2WalletWireRootSigned
open GordieHowe.Folding.SignedPaymentGkrLogical
open GordieHowe.Folding.SignedPaymentHAffinePacket
open GordieHowe.Folding.SignedPaymentHBatchRows

def readFields (packet : Packet 32) (offset count : Nat) :
    Option (Fin count → GF2_128) := do
  let domain ← packet.domains[1]?
  let raw ← checkedSlice domain offset (16 * count)
  let (values, rest) ← (rawFieldArray Codec.FieldBytes.gf2_128 count).parse raw
  if rest.isEmpty then some values else none

/-- The native stage has 16 GF(2) Frobenius measurement rows. -/
def stageMeasurement (packet : Packet 32) :
    Option (Fin 16 → GF2_128) := readFields packet 6400 16

/-- Root child measurements in native stage order. -/
def rootMeasurement (packet : Packet 32) :
    Option (Fin 8 → GF2_128) := readFields packet 6672 8

/-- The physical Frobenius response scalar, written after the eight root
measurements even though its byte offset precedes them in ZkProof. -/
def frobeniusResponse (packet : Packet 32) : Option GF2_128 := do
  let values ← readFields packet 6656 1
  pure (values ⟨0, by decide⟩)

noncomputable def rootTarget (params : ByteArray) (packet : Packet 32)
    (statement : ByteArray)
    (system : V2WalletWireNativeTranscript.SystemMeta) : Option GF2_128 := do
  let layer ← hGkr packet statement system
  let input ← hInputStageTarget packet statement system
  let affine ← contribution packet statement system
  let batch ← rows params packet statement system
  let stage ← hStageWeights packet statement system
  let root ← hRootWeights packet statement system
  let measured ← stageMeasurement packet
  let stageError := ((List.finRange 16).map fun k =>
    (measured k) ^ (2 ^ k.val)).sum
  let measurementTarget := ((List.finRange 16).map fun k =>
    root ⟨16 + k.val, by have := k.isLt; omega⟩ * measured k).sum
  pure (layer.1 + input + affine.1 +
    root ⟨15, by decide⟩ *
      (stage ⟨335, by decide⟩ * batch.2.rhs - stageError) +
    measurementTarget + root ⟨366, by decide⟩ * batch.1.rhs)

/-- `root_rhs` over eight GF(2^16)-to-GF(2^128) child
measurements, then the final root equation, followed by the two physical
Frobenius response equations. -/
noncomputable def targets (params : ByteArray) (packet : Packet 32)
    (statement : ByteArray)
    (system : V2WalletWireNativeTranscript.SystemMeta) :
    Option (Fin 11 → GF2_128) := do
  let root ← rootMeasurement packet
  let value ← rootTarget params packet statement system
  let resp ← frobeniusResponse packet
  let last := value - ((List.finRange 8).map fun k =>
    (root k) ^ (2 ^ (16 * k.val))).sum
  pure fun i =>
    if h : i.val < 8 then root ⟨i.val, h⟩
    else if i.val = 8 then last
    else if i.val = 9 then resp
    else resp * resp

theorem active_root_slot_count : 15 + 1 + 16 + 1 = 33 := by decide
theorem root_order_count : 352 + 16 = 368 := by decide
theorem terminal_slot : 350 + 16 = 366 := by decide

end GordieHowe.Folding.SignedPaymentHRootTargets
