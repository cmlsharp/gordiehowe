-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.ForkFigures
public import GordieHoweCerts.Applications.Falcon512.Ring.Carrier.V2QParams.Theorem
public import GordieHowe.ProofSystem.Program.BCSFormat
public import GordieHowe.Applications.Falcon512.Ring.Native.System.Codecs
public import GordieHowe.ProofSystem.Program.Transcript.ReaderLoads

@[expose] public section

/-!
# GordieHowe: the compiled circuits and transcript data of `Falcon512.Ring.Carrier.V2QParams`

The data the series–parallel transcript of the BCS transformation is built from, for the protocol at the realized program
of the Falcon ring carrier at the V2Q parameters (`GordieHowe.Falcon512.Ring.Carrier.V2QParams.proofSystem`), with the statement a
ring signature statement `(R, m, r)` of rings of at most `64` keys (`GordieHowe.Falcon512.Ring.RStmt`) read through
the program's statement (`GordieHowe.Falcon512.Ring.stmtOf`: the keys' coefficients and the coefficients of
`HashToPoint(r ‖ m)`, which the verifier computes) and checked (`GordieHowe.Falcon512.Ring.ringOk`: `64` keys and a
successful hash), as the native rings' (`iop`: the soundness IOP of the proof system at the frontend's
round-by-round knowledge soundness, `RealizedProgram.ProofSystem.IOP.comapWith stmtOf ringOk`). The series–parallel
transcript is in `GordieHoweCerts/Applications/Falcon512/Ring/Carrier/V2QParams.lean`, its statements in
`GordieHoweCerts/Applications/Falcon512/Ring/Carrier/V2QParams.lean`.

* **The proof systems** (`ProofSystems`): the definitions below are generic over them; the
  statements are at `proofSystem` (`GordieHoweCerts/Generated/Falcon512/Ring/Carrier/V2QParams/Certified.lean`).
* **The transcript data**: the label `gordiehowe:falcon-ring-carrier`, the ring statement's
  writes are in `GordieHowe.Falcon512.Ring.Native.stmtCodecN`; the phase's codecs (no late value, Goldilocks⁴ in
  `32` bytes), the C++ challenge readers of Goldilocks⁴ and LogUp's `α` outside `[0, 2048)`.
-/

namespace GordieHowe.Falcon512.Ring.Carrier.V2QParams

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP RelativePacking GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations GordieHowe.Ring
open Generated.Falcon512.Ring.Carrier.V2QParams.Program (program)
open Generated.Falcon512.Ring.Carrier.V2QParams (interp ProofSystems)
open Native (CoreWit scheme)
open scoped NNReal ENNReal

variable {msgLen : ℕ} (G : Signer msgLen)

/-! ## The compiled circuits and the multi-circuit IOP -/

variable {G} (C : ProofSystems)

/-- **The relation of the BCS transformation**: the statement passes the check (`ringOk`) and the
realized program's relation holds at its program statement, on the witness read from that statement. -/
abbrev ringStmtRel : Set (Ring.RStmt G × (program.Valuation interp → CoreWit)) :=
  RealizedProgram.ProofSystem.checkedRel Ring.stmtOf Ring.ringOk
    (RealizedProgram.ProofSystem.relOf Ring.rel)

/-! ## The transcript -/

/-- **The label write of the Falcon ring carriers**: `gordiehowe:falcon-ring-carrier` (`system.h`,
`"gordiehowe:" + s.name()`, `examples/rings/falcon_ring.h`). -/
def label : List Byte :=
  TranscriptEncoding.labelBytes (asciiBytes "gordiehowe:falcon-ring-carrier")

end GordieHowe.Falcon512.Ring.Carrier.V2QParams
