-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.HBitStage
public import GordieHoweCerts.Applications.SignedPayment.GkrRows
public import GordieHowe.ProofSystem.Folding.V2WalletWireRootSigned

@[expose] public section

/-!
# Physical GKR equality claim through the H bit stage

The terminal `SingleHand.Final.weights` come from the source GKR circuit,
its actual field messages and physical Fiat–Shamir branch. The first H
bit-stage weight scales that input row; the root's 16 measurement weights
route its packed bits into the source-determined `group_at` positions.
-/

namespace GordieHowe.Folding.SignedPaymentHBitStagePacket

open GordieHowe
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireRootSigned
open GordieHowe.Folding.SignedPaymentGkrRows
open GordieHowe.Folding.SignedPaymentHBitStage

noncomputable def gkrEqContribution (packet : Packet 32)
    (statement : ByteArray)
    (sys : V2WalletWireNativeTranscript.SystemMeta) :
    Option (Fin 325780 → GF2_128) := do
  let rows ← hRows packet statement sys
  let stage ← hStageWeights packet statement sys
  let root ← hRootWeights packet statement sys
  pure (addGkrEqWords (fun _ => 0) rows.2.weights stage root)

end GordieHowe.Folding.SignedPaymentHBitStagePacket
