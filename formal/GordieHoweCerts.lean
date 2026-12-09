-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe
public import GordieHoweCerts.Applications.Falcon512.Emulated.QROMParams.Figures
public import GordieHoweCerts.Applications.Falcon512.Emulated.QROMParams.Theorem
public import GordieHoweCerts.Applications.Falcon512.Emulated.ROMParams.Figures
public import GordieHoweCerts.Applications.Falcon512.Emulated.ROMParams.Theorem
public import GordieHoweCerts.Applications.Falcon512.Emulated.V2Params
public import GordieHoweCerts.Applications.Falcon512.Emulated.V2QParams
public import GordieHoweCerts.Applications.Falcon512.Native.QROMParams.Figures
public import GordieHoweCerts.Applications.Falcon512.Native.QROMParams.Theorem
public import GordieHoweCerts.Applications.Falcon512.Native.ROMParams.Figures
public import GordieHoweCerts.Applications.Falcon512.Native.ROMParams.Theorem
public import GordieHoweCerts.Applications.Falcon512.Ring.Carrier.QROMParams.Figures
public import GordieHoweCerts.Applications.Falcon512.Ring.Carrier.QROMParams.RingForger
public import GordieHoweCerts.Applications.Falcon512.Ring.Carrier.QROMParams.RingScheme
public import GordieHoweCerts.Applications.Falcon512.Ring.Carrier.QROMParams.Theorem
public import GordieHoweCerts.Applications.Falcon512.Ring.Carrier.ROMParams.Figures
public import GordieHoweCerts.Applications.Falcon512.Ring.Carrier.ROMParams.RingForger
public import GordieHoweCerts.Applications.Falcon512.Ring.Carrier.ROMParams.RingScheme
public import GordieHoweCerts.Applications.Falcon512.Ring.Carrier.ROMParams.Theorem
public import GordieHoweCerts.Applications.Falcon512.Ring.Native.QROMParams.Figures
public import GordieHoweCerts.Applications.Falcon512.Ring.Native.QROMParams.RingForger
public import GordieHoweCerts.Applications.Falcon512.Ring.Native.QROMParams.RingProgram
public import GordieHoweCerts.Applications.Falcon512.Ring.Native.QROMParams.RingScheme
public import GordieHoweCerts.Applications.Falcon512.Ring.Native.QROMParams.Theorem
public import GordieHoweCerts.Applications.Falcon512.Ring.Native.ROMParams.Figures
public import GordieHoweCerts.Applications.Falcon512.Ring.Native.ROMParams.RingForger
public import GordieHoweCerts.Applications.Falcon512.Ring.Native.ROMParams.RingScheme
public import GordieHoweCerts.Applications.Falcon512.Ring.Native.ROMParams.Theorem
public import GordieHoweCerts.Applications.MLDSA44.Emulated.QROMParams.Figures
public import GordieHoweCerts.Applications.MLDSA44.Emulated.QROMParams.Theorem
public import GordieHoweCerts.Applications.MLDSA44.Emulated.ROMParams.Figures
public import GordieHoweCerts.Applications.MLDSA44.Emulated.ROMParams.Theorem
public import GordieHoweCerts.Applications.MLDSA44.Emulated.V2Params
public import GordieHoweCerts.Applications.MLDSA44.Emulated.V2Params.ProgramFacts
public import GordieHoweCerts.Applications.MLDSA44.Emulated.V2QParams
public import GordieHoweCerts.Applications.MLDSA44.Emulated.V2QParams.ProgramFacts
public import GordieHoweCerts.Applications.MLDSA44.Native.QROMParams
public import GordieHoweCerts.Applications.MLDSA44.Native.QROMParams.Figures
public import GordieHoweCerts.Applications.MLDSA44.Native.QROMParams.Theorem
public import GordieHoweCerts.Applications.MLDSA44.Native.ROMParams
public import GordieHoweCerts.Applications.MLDSA44.Native.ROMParams.Figures
public import GordieHoweCerts.Applications.MLDSA44.Native.ROMParams.Theorem
public import GordieHoweCerts.Applications.MLDSA44.Native.V2Params.Facts
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.QROMParams.Figures
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.QROMParams.RingForger
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.QROMParams.RingScheme
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.QROMParams.Theorem
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.ROMParams.Figures
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.ROMParams.RingForger
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.ROMParams.RingScheme
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.ROMParams.Theorem
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2Params.RingForger
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2Params.RingScheme
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2Params.Theorem
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.RingForger
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.RingScheme
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.Theorem
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.QROMParams.Figures
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.QROMParams.RingForger
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.QROMParams.RingScheme
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.QROMParams.Theorem
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.ROMParams.Figures
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.ROMParams.RingForger
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.ROMParams.RingScheme
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.ROMParams.Theorem
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.V2Params.Facts
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.V2Params.RingForger
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.V2Params.RingScheme
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.V2Params.Theorem
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.V2QParams.RingForger
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.V2QParams.RingScheme
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.V2QParams.Theorem
public import GordieHoweCerts.Applications.SignedPayment.BranchCert
public import GordieHoweCerts.Applications.SignedPayment.FreshOpening
public import GordieHoweCerts.Applications.SignedPayment.GkrCircuit
public import GordieHoweCerts.Applications.SignedPayment.GkrInput
public import GordieHoweCerts.Applications.SignedPayment.GkrLogical
public import GordieHoweCerts.Applications.SignedPayment.GkrPointPlan
public import GordieHoweCerts.Applications.SignedPayment.GkrRootPrefix
public import GordieHoweCerts.Applications.SignedPayment.GkrRows
public import GordieHoweCerts.Applications.SignedPayment.HAffinePacket
public import GordieHoweCerts.Applications.SignedPayment.HBitStagePacket
public import GordieHoweCerts.Applications.SignedPayment.HProductFromPacket
public import GordieHoweCerts.Applications.SignedPayment.HViewInputs
public import GordieHoweCerts.Applications.SignedPayment.HViewMap
public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnBlock
public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnContext
public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnDecode
public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnKnowledge
public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnVariableKnowledge
public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnVariableWire
public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnSource
public import GordieHoweCerts.Applications.SignedPayment.PrivateColumnWire
public import GordieHoweCerts.Applications.SignedPayment.Release
public import GordieHoweCerts.Applications.SignedPayment.RootChild
public import GordieHoweCerts.Generated.Falcon512.Emulated.QROMParams.Certified
public import GordieHoweCerts.Generated.Falcon512.Emulated.QROMParams.NameFacts
public import GordieHoweCerts.Generated.Falcon512.Emulated.ROMParams.Certified
public import GordieHoweCerts.Generated.Falcon512.Emulated.ROMParams.NameFacts
public import GordieHoweCerts.Generated.Falcon512.Emulated.V2Params.Certified
public import GordieHoweCerts.Generated.Falcon512.Emulated.V2Params.NameFacts
public import GordieHoweCerts.Generated.Falcon512.Emulated.V2Params.Plan
public import GordieHoweCerts.Generated.Falcon512.Emulated.V2QParams.Certified
public import GordieHoweCerts.Generated.Falcon512.Emulated.V2QParams.NameFacts
public import GordieHoweCerts.Generated.Falcon512.Emulated.V2QParams.Plan
public import GordieHoweCerts.Generated.Falcon512.Native.QROMParams.Certified
public import GordieHoweCerts.Generated.Falcon512.Native.QROMParams.NameFacts
public import GordieHoweCerts.Generated.Falcon512.Native.ROMParams.Certified
public import GordieHoweCerts.Generated.Falcon512.Native.ROMParams.NameFacts
public import GordieHoweCerts.Generated.Falcon512.Ring.Carrier.QROMParams.Certified
public import GordieHoweCerts.Generated.Falcon512.Ring.Carrier.ROMParams.Certified
public import GordieHoweCerts.Generated.Falcon512.Ring.Native.QROMParams.Certified
public import GordieHoweCerts.Generated.Falcon512.Ring.Native.ROMParams.Certified
public import GordieHoweCerts.Generated.MDL.ECDSA.ROMParams.Certified
public import GordieHoweCerts.Generated.MDL.MLDSA44.Attrs1.QROMParams.Certified
public import GordieHoweCerts.Generated.MDL.MLDSA44.Attrs1.ROMParams.Certified
public import GordieHoweCerts.Generated.MLDSA44.Emulated.QROMParams.Certified
public import GordieHoweCerts.Generated.MLDSA44.Emulated.QROMParams.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Emulated.ROMParams.Certified
public import GordieHoweCerts.Generated.MLDSA44.Emulated.ROMParams.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Emulated.V2Params.Certified
public import GordieHoweCerts.Generated.MLDSA44.Emulated.V2Params.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Emulated.V2Params.Plan
public import GordieHoweCerts.Generated.MLDSA44.Emulated.V2QParams.Certified
public import GordieHoweCerts.Generated.MLDSA44.Emulated.V2QParams.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Emulated.V2QParams.Plan
public import GordieHoweCerts.Generated.MLDSA44.Native.QROMParams.Certified
public import GordieHoweCerts.Generated.MLDSA44.Native.QROMParams.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Native.ROMParams.Certified
public import GordieHoweCerts.Generated.MLDSA44.Native.ROMParams.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Native.V2Params.Certified
public import GordieHoweCerts.Generated.MLDSA44.Native.V2Params.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Native.V2QParams.Certified
public import GordieHoweCerts.Generated.MLDSA44.Native.V2QParams.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.QROMParams.Certified
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.QROMParams.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.ROMParams.Certified
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.ROMParams.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2Params.Certified
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2Params.EmulatedSource.Certified
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2Params.EmulatedSource.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2Params.EmulatedSource.Plan
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2Params.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2Params.NativeSource.Certified
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2Params.NativeSource.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2Params.NativeSource.Plan
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2Params.Plan
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.Certified
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.Certified
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.Plan
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Certified
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Plan
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.Plan
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.QROMParams.Certified
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.QROMParams.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.ROMParams.Certified
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.ROMParams.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2Params.Certified
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2Params.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2Params.Plan
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.Certified
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Certified
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Plan
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.Plan
public import GordieHoweCerts.Generated.RSA2048.Goldilocks2.Msg2KiB.ROMParams.Certified
public import GordieHoweCerts.Generated.SHA256.Batched1KiB.ROMParams.Certified
public import GordieHoweCerts.Generated.SHA256.Batched2KiB.ROMParams.Certified
public import GordieHoweCerts.Generated.SHA256.Batched32KiB.ROMParams.Certified
public import GordieHoweCerts.Generated.SHA256.Batched64B.ROMParams.Certified
public import GordieHoweCerts.Generated.SHA256.Batched8Blocks.QROMParams.Certified
public import GordieHoweCerts.Generated.SHA256.Batched8Blocks.ROMParams.Certified
public import GordieHoweCerts.Generated.SHA256.Batched8KiB.QROMParams.Certified
public import GordieHoweCerts.Generated.SHA256.Batched8KiB.ROMParams.Certified
public import GordieHoweCerts.Generated.SHA3.Batched1KiB.QROMParams.Certified
public import GordieHoweCerts.Generated.SHA3.Batched1KiB.ROMParams.Certified
public import GordieHoweCerts.Generated.SHA3.Batched32KiB.ROMParams.Certified
public import GordieHoweCerts.Generated.SHA3.Batched8KiB.ROMParams.Certified
public import GordieHoweCerts.PaperManifest
public import GordieHoweCerts.Applications.SignedPayment.HSourcePorts
public import GordieHoweCerts.Applications.SignedPayment.OddSourcePorts

@[expose] public section

/-!
# GordieHowe: the certificate library

The exported programs, plans and certificates (`GordieHoweCerts/Generated/`) and every module that
imports one, directly or through another. The root imports every program's proof system from its
certificates (`GordieHoweCerts/Generated/<program>/Certified.lean`, which imports the program's facts,
its validity, realization and completion certificates and its GKR circuits' certificates), the
modules with the applications' headline theorems, and the paper manifest. The modules are named
`GordieHoweCerts.<path>`; their declarations keep the `GordieHowe` namespaces.

`lake build` (the default target `GordieHowe`) checks no certificate; `lake build GordieHoweCerts`
and `scripts/check.sh --certs` check them. `GordieHowe` imports no module of this library
(`scripts/cert_boundary.py`).
-/
