-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.HAffine
public import GordieHowe.ProofSystem.Folding.V2WalletWireRootSigned

@[expose] public section

/-!
# Signed H affine rows from the physical packet

The 334 compiled affine rows use the payment identifier in the public
statement. Their stage and root weights are drawn from the verifier's
transcript over the same packet. The bit-stage route removes the source bit
coordinates and places their forms on the 16 root measurement rows.
-/

namespace GordieHowe.Folding.SignedPaymentHAffinePacket

open GordieHowe
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireRootSigned
open GordieHowe.Folding.SignedPaymentHAffine

noncomputable def contribution (packet : Packet 32)
    (statement : ByteArray)
    (sys : V2WalletWireNativeTranscript.SystemMeta) :
    Option (GF2_128 × (Fin 325780 → GF2_128)) := do
  if statement.size != 1344 then none else
  let stage ← hStageWeights packet statement sys
  let root ← hRootWeights packet statement sys
  pure (target statement stage root, coefficient statement stage root)

end GordieHowe.Folding.SignedPaymentHAffinePacket
