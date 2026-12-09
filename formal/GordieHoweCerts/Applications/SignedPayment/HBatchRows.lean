-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.HBatchBitPhase
public import GordieHoweCerts.Applications.SignedPayment.HViewPublics

@[expose] public section

/-!
# Both signed H batch reduction rows

The first row is the masked zerocheck terminal check. The second is the
four-round bit-phase opening, including its statement-derived ViewMap
constant. Both read the same checked physical packet and fixed static
map certificate; no row target or coefficient is supplied as a witness.
-/

namespace GordieHowe.Folding.SignedPaymentHBatchRows

open GordieHowe
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.SignedPaymentHBatchSkip
open GordieHowe.Folding.SignedPaymentHBatchBitPhase
open GordieHowe.Folding.SignedPaymentHViewPublics

noncomputable def openingRow (params : ByteArray) (packet : Packet 32)
    (statement : ByteArray)
    (system : V2WalletWireNativeTranscript.SystemMeta) :
    Option SignedPaymentHBatchSkip.Row := do
  let o ← opening packet statement system
  let c ← constant params packet statement system
  pure ⟨target o c, o.terms⟩

noncomputable def rows (params : ByteArray) (packet : Packet 32)
    (statement : ByteArray)
    (system : V2WalletWireNativeTranscript.SystemMeta) :
    Option (SignedPaymentHBatchSkip.Row × SignedPaymentHBatchSkip.Row) := do
  let first ← terminalRow packet statement system
  let second ← openingRow params packet statement system
  pure (first, second)

end GordieHowe.Folding.SignedPaymentHBatchRows
