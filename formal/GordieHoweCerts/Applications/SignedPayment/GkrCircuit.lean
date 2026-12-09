-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.SignedV2Seed41.GKR.A
public import GordieHoweCerts.Generated.SignedV2Seed41.GKR.H
public import GordieHowe.ProofSystem.GKR.CertificateBridge

@[expose] public section

/-!
# The exact emitted signed-payment GKR circuits

The `.ghc` files are compiler-generated circuit data, not proof answers.
Their generated kernel modules check each against the realized Program.
`toSource` gives the same layered source representation consumed by the
single-hand verifier row formulas.
-/

namespace GordieHowe.Folding.V2WalletWireGkrCircuit

open GordieHowe
open GordieHowe.RealizedProgram

noncomputable def aSource : GKR.LayeredCircuit GoldilocksExt2 15 :=
  GKR.CertificateBridge.toSource
    GordieHowe.Generated.SignedV2Seed41.GKR.A.cert.layered
    GordieHowe.Generated.SignedV2Seed41.GKR.A.cert.w
    (GordieHowe.Generated.SignedV2Seed41.GKR.A.cert.consts.decode
      RealizedProgram.gold2.decode) 15

-- `ninputs = 320593`, so the native single-hand input layer needs 19 bits.
noncomputable def hSource : GKR.LayeredCircuit GF2_128 19 :=
  GKR.CertificateBridge.toSource
    GordieHowe.Generated.SignedV2Seed41.GKR.H.cert.layered
    GordieHowe.Generated.SignedV2Seed41.GKR.H.cert.w
    (GordieHowe.Generated.SignedV2Seed41.GKR.H.cert.consts.decode
      RealizedProgram.gf128.decode) 19

end GordieHowe.Folding.V2WalletWireGkrCircuit
