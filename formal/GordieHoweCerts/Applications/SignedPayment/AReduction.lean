-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.ASignatureAffine
public import GordieHoweCerts.Applications.SignedPayment.RootChild
public import GordieHowe.ProofSystem.Folding.V2SignedOpeningPair

@[expose] public section

/-!
# Physical signed A reduction

The 17 direct GKR rows, 128 MAC rows, 1,024 signature rows, 1,024
range-top rows, and two Boolean batch rows are combined by 2,195 root
challenges. Their affine coefficients are routed through the native
Goldilocks prime-subfield child, whose two measurements and root row
form the three opening targets.
-/

namespace GordieHowe.Folding.SignedPaymentAReduction

open GordieHowe
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireRoot
open GordieHowe.Folding.V2WalletWireRootSigned
open GordieHowe.Folding.V2SignedOpeningPair
open GordieHowe.Folding.SignedPaymentGkrLogical
open GordieHowe.Folding.SignedPaymentRootChild

noncomputable def logical (packet : Packet 32) (statement : ByteArray)
    (system : V2WalletWireNativeTranscript.SystemMeta) :
    Option (GoldilocksExt2 × (Fin 24621 → GoldilocksExt2)) := do
  let gkr ← aGkr packet statement system
  let mac ← SignedPaymentAMacAffine.contribution packet statement system
  let sig ← SignedPaymentASignatureAffine.contribution packet statement system
  let range ← SignedPaymentARangeNorm.contribution packet statement system
  let batch ← SignedPaymentABatchDense.contribution packet statement system
  pure (gkr.1 + mac.1 + sig.1 + range.1 + batch.1,
    fun i => gkr.2 i + mac.2 i + sig.2 i + range.2 i + batch.2 i)

/-- Complete A `Reduction` for the signed opening pair, tied to one
strictly parsed packet and its physical A domain slice. -/
noncomputable def reduction
    (system : V2WalletWireNativeTranscript.SystemMeta) :
    Reduction GoldilocksExt2 29 3 463 := fun x domain main => do
  let packet := x.2
  let statement := x.1
  let physical ← packet.domains[0]?
  if domain.data.toList.map UInt8.toFin != physical then none else
  let prefixes ← V2WalletWireNativeTranscript.prefixes packet statement system
  if prefixes.getLast? != some main then none else
  let combined ← logical packet statement system
  let targets ← aTargets combined.1 domain
  pure {
    target := targets
    accumulate := fun alpha i j =>
      rowCoefficient 463 12982 (aAccumulate combined.2 alpha) i j
  }

theorem row_count : 17 + 128 + 1024 + 1024 + 2 = 2195 := by decide

end GordieHowe.Folding.SignedPaymentAReduction
