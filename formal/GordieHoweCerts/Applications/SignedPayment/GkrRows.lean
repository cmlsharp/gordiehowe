-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SignedPaymentGkrTranscript
public import GordieHoweCerts.Applications.SignedPayment.GkrCircuit
public import GordieHoweCerts.Applications.SignedPayment.GkrPointPlan
public import GordieHowe.ProofSystem.FieldProof.OutsideReader
public import GordieHowe.ProofSystem.Folding.V2WalletWireSigned

@[expose] public section

/-!
# Signed V2 single-hand affine rows from original proof bytes

The exact generated circuit, physical GKR message slice, source-derived
Fiat–Shamir points, and compiled readers meet at `GkrTranscript.readout`.
This computes the native GKR layer rows and final input claim; projecting
them through the tree's input forms is a separate arithmetic map.
-/

namespace GordieHowe.Folding.SignedPaymentGkrRows

open GordieHowe.QROM GordieHowe.SPBCS
open GordieHowe.FieldProof
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireBranches
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletWireGkrTrace
open GordieHowe.Folding.V2WalletWireGkrCircuit
open GordieHowe.Folding.SignedPaymentGkrTranscript
open GordieHowe.Folding.V2ResponseReplay

/-- Decode all `SingleHand::message_size` field elements from the same
domain section used by the signed-wallet wire parser. -/
def readSent {K : Type} (FB : Codec.FieldBytes K 16) (count : ℕ)
    (packet : Packet 32) (side : V2WalletWireSigned.Domain) : Option (List K) := do
  let domainBytes ← packet.domains[if side = .A then 0 else 1]?
  let (_, raw) ← messages side domainBytes
  let (sent, rest) ← (rawFieldArray FB count).parse raw
  if rest.isEmpty then some (List.ofFn sent) else none

theorem aOutsideOk : OutsideLoadOk CReader.goldilocksExt2 [0] := by
  have hload : CReader.goldilocksExt2.load = ⟨2, 8⟩ := by
    change (CReader.ext (CReader.zmod pGold) goldilocksExt2Coords.symm).load = _
    rw [CReader.ext_load]
    change (CReader.prime (Nat.pos_of_ne_zero (NeZero.ne pGold))
      (ZMod.finEquiv pGold).toEquiv).load.nsmul 2 = _
    rw [CReader.prime_load]
    simp [Load.nsmul, Rejection.byteLen, pGold_eq, Nat.size]
    decide +kernel
  simp [OutsideLoadOk, hload, outsideSet, goldilocksExt2_card, pGold_eq]

theorem hOutsideOk : OutsideLoadOk CReader.gf2_128 [0] := by
  simp [OutsideLoadOk, outsideSet, gf2_128_card]

noncomputable def aNonzero : CReader (NonzeroCh GoldilocksExt2) :=
  nonzeroReader CReader.goldilocksExt2 aOutsideOk

noncomputable def hNonzero : CReader (NonzeroCh GF2_128) :=
  nonzeroReader CReader.gf2_128 hOutsideOk

/-- A's exact GKR layer rows and input claim, from this packet and public
statement. -/
noncomputable def aRows (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) := do
  let sent ← readSent Codec.FieldBytes.goldilocksExt2 374 packet .A
  let draws ← gkrChallengesFromPacket CReader.goldilocksExt2 aNonzero
    packet statement system .A
  SignedPaymentGkrTranscript.readout aSource sent draws

/-- H's exact GKR layer rows and input claim, from this packet and public
statement. -/
noncomputable def hRows (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) := do
  let sent ← readSent Codec.FieldBytes.gf2_128 335 packet .H
  let draws ← gkrChallengesFromPacket CReader.gf2_128 hNonzero
    packet statement system .H
  SignedPaymentGkrTranscript.readout hSource sent draws

end GordieHowe.Folding.SignedPaymentGkrRows
