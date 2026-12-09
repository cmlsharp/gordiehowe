-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.AReduction
public import GordieHoweCerts.Applications.SignedPayment.HReduction

@[expose] public section

/-!
# Concrete signed V2 opening reductions

Both field domains now supply the native opening pair directly from the
same parsed packet. The H ViewMap parameters are the fixed compiled
certificate bytes; A's key matrix is decoded from the public statement.
-/

namespace GordieHowe.Folding.SignedPaymentReductions

open GordieHowe.Folding.V2SignedOpeningPair

noncomputable def concrete (params : ByteArray)
    (system : V2WalletWireNativeTranscript.SystemMeta) : Reductions where
  A := SignedPaymentAReduction.reduction system
  H := SignedPaymentHReduction.reduction params system

end GordieHowe.Folding.SignedPaymentReductions
