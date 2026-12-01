-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.ForkFigures
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.V2Params.Theorem
public import GordieHowe.Applications.MLDSA44.Ring.Codecs
public import GordieHowe.ProofSystem.Program.BCSFormat
public import GordieHowe.ProofSystem.Program.Transcript.ReaderLoads

@[expose] public section

/-!
# GordieHowe: the compiled circuits and transcript data of `MLDSA44.Ring.Native.V2Params`

The data the series–parallel transcript of the BCS transformation is built from, for the protocol
at the realized program of the native ML-DSA-44 ring at the V2 parameters
(`GordieHowe.MLDSA44.Ring.Native.V2Params.proofSystem`), with the statement a ring statement
`(R, M′, ())` of rings of at most `64` keys and `msgLen`-byte message representatives
(`GordieHowe.MLDSA44.Ring.RStmt msgLen`), read through the program's statement
(`GordieHowe.MLDSA44.Ring.Native.stmtOf`: the keys' rows and every member's `μ` limbs, which the
verifier computes) and checked (`GordieHowe.MLDSA44.Ring.ringOk`: `64` keys, each with an `ExpandA`
within the byte budget). The transcript is in
`GordieHoweCerts/Applications/MLDSA44/Ring/Native/V2Params.lean`.

* **The proof systems** (`ProofSystems`, `ProofSystem.lean`): the definitions below are generic over
  them; the statements are at `proofSystem` (`GordieHoweCerts/Generated/MLDSA44/Ring/Native/V2Params/Certified.lean`).
* **The relation** (`ringStmtRel msgLen`): the statement passes the check and the realized
  program's relation holds at its program statement.
* **The transcript data**: the phases' codecs (`GordieHowe.RealizedProgram.appWrites`: `32` bytes in
  `F_q^6`, `32` bytes in `GF(2^128)`), the C++ challenge readers of both fields and LogUp's `α`
  outside the table values; the label (`GordieHowe.MLDSA44.Ring.labelNative`) and the ring
  statement's writes (`GordieHowe.MLDSA44.Ring.stmtCodecN`) are the rings' shared ones.
-/

namespace GordieHowe.MLDSA44.Ring.Native.V2Params

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP RelativePacking
  GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations
open Generated.MLDSA44.Ring.Native.V2Params.Program (program)
open Generated.MLDSA44.Ring.Native.V2Params (interp)
open scoped NNReal ENNReal

/-! ## The compiled circuits and the relation -/

variable (msgLen : ℕ) in
/-- **The relation of the BCS transformation** at `msgLen`-byte message representatives: the
statement passes the check (`ringOk`) and the realized program's relation `Native.rel` holds at its
program statement (`Native.stmtOf`), on the witness read from that statement. -/
abbrev ringStmtRel : Set (RStmt msgLen × (program.Valuation interp → Native.RingW)) :=
  RealizedProgram.ProofSystem.checkedRel (Native.stmtOf (program := program) (I := interp)) ringOk
    (RealizedProgram.ProofSystem.relOf
      (Native.rel (program := program) (F0 := RealizedProgram.fq6) (FH := RealizedProgram.gf128)))

end GordieHowe.MLDSA44.Ring.Native.V2Params
