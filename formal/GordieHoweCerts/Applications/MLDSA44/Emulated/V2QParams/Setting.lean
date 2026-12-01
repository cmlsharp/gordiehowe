-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.ForkFigures
public import GordieHoweCerts.Applications.MLDSA44.Emulated.V2QParams.Theorem
public import GordieHoweCerts.Applications.MLDSA44.Native.ROMParams.Setting
public import GordieHoweCerts.Applications.MLDSA44.Emulated.Statement
public import GordieHowe.ProofSystem.Program.BCSFormat
public import GordieHowe.ProofSystem.Program.Transcript.ReaderLoads

@[expose] public section

/-!
# GordieHowe: the compiled circuits and transcript data of `MLDSA44.Emulated.V2QParams`

The data the series–parallel transcript of the BCS transformation is built from, for the protocol
at the realized program of the emulated ML-DSA-44 proof of possession at the quantum-sized V2
parameters (`GordieHowe.MLDSA44.Emulated.V2QParams.proofSystem`), with the statement an encoded
public key whose `ExpandA` finishes within the byte budget (`KeyStmt`), read through the statement
values it determines (`stmtOf`: `key.a` the key's `A` in coefficient form, `key.t1` its `t1`, `tr`
the bits of `H(pk)`; `iop`: the soundness IOP of the proof system at the frontend's round-by-round
knowledge soundness, `MultiCircuitIOP.comap stmtOf`). The transcript and the statements are in
`GordieHoweCerts/Applications/MLDSA44/Emulated/V2QParams.lean`.

* **The statement** (`KeyStmt`, `keyStmtCodec`, `stmtOf`, `keyOf_stmtOf`, `stmtBounded_stmtOf`):
  as native's; the statement values lie within the declared bounds `key.a < q`, `key.t1 < 2^10`
  (`stmtBounded_stmtOf`).
* **The proof systems** (`ProofSystems`, `ProofSystem.lean`): the definitions below are generic over
  them; the statements are at `proofSystem`
  (`GordieHoweCerts/Generated/MLDSA44/Emulated/V2QParams/Certified.lean`).
* **The transcript data**: the label `gordiehowe:ml-dsa-44-possession-emulated`, `48`-byte
  digests, the key-and-context writes, the codecs of domain `A`'s circuit proof (Goldilocks⁴, `32`
  bytes) and domain `H`'s (`GF(2^256)`, `32` bytes), the C++ challenge readers and LogUp's `α`
  outside `[0, 4096)`.
* **The facts the setting is built from**: the sum over the two domains (`sum_domains`) and the
  circuits' widths and layers.
-/

namespace GordieHowe.MLDSA44.Emulated.V2QParams

open Generated.MLDSA44.Emulated.V2QParams.Names

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP RelativePacking
open GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations
open Generated.MLDSA44.Emulated.V2QParams.Program (program)
open Generated.MLDSA44.Emulated.V2QParams (interp ProofSystems)
open scoped NNReal ENNReal

/-! ## The statement -/

/-- **The statements of the BCS transformation**: those of the native program at the ROM parameters
(`Native.ROMParams.KeyStmt`), encoded ML-DSA-44 public keys whose `ExpandA` finishes within the byte
budget. One type, with its one decidable equality (`Native.ROMParams.instDecidableEqKeyStmt`),
serves every ML-DSA-44 configuration. -/
abbrev KeyStmt : Type := Native.ROMParams.KeyStmt

/-- **The codec of a statement**: the key-and-context codec (`keyContextCodec 0`), parsing only
keys whose `ExpandA` finishes within the byte budget (decided by `MLDSA44.ExpandAWithin`'s
instance); the writes (`Codec.ser`) are the key-and-context codec's. -/
def keyStmtCodec : Codec KeyStmt :=
  (MLDSA44.PoP.StatementWrites.keyContextCodec 0).mapPartial Subtype.val
    (fun s => if h : MLDSA44.ExpandAWithin _root_.MLDSA.mldsa44 (MLDSA44.pkDecode44 s.key).rho then
      some ⟨s, h⟩ else none)
    (fun b => by simp [b.2]) (fun {a b} h => by
      split_ifs at h with ha
      · cases h
        rfl)

/-- **The statement values' program facts** (`Emulated.MldsaEStmt`). -/
instance : Emulated.MldsaEStmt program where
  keyA_field := by shape_decide
  keyT1_field := by shape_decide
  ranges := Generated.MLDSA44.Emulated.V2QParams.ShapeFacts.statement_ranges
  keyA_size := by shape_decide
  keyT1_size := by shape_decide
  keyA_leaf := by shape_decide
  keyT1_leaf := by shape_decide
  tr_leaf := by shape_decide
  keyA_ne_keyT1 := by decide
  tr_ne_keyA := by decide
  tr_ne_keyT1 := by decide

/-- **The statement values of a key** (`Emulated.stmtOfKey`). -/
noncomputable abbrev stmtOfKey (pk : MLDSA44.PublicKey44) : program.Valuation interp :=
  Emulated.stmtOfKey RealizedProgram.gold4 RealizedProgram.gf256 pk

/-- **The statement values of a statement** (`Emulated.stmtOf`).

Running time: `Emulated.stmtOf`'s paragraph. -/
def stmtOf (s : KeyStmt) : program.Valuation interp :=
  Emulated.stmtOf RealizedProgram.gold4 RealizedProgram.gf256 s

/-- A statement's values are its decoded key's. -/
theorem stmtOf_eq (s : KeyStmt) : stmtOf s = stmtOfKey (MLDSA44.pkDecode44 s.1.key) :=
  Emulated.stmtOf_eq s

/-- **A key's statement holds the key's preprocessing** (`Emulated.keyOf_stmtOfKey`). -/
theorem keyOf_stmtOfKey (pk : MLDSA44.PublicKey44) : KeyOf pk (stmtOfKey pk) :=
  Emulated.keyOf_stmtOfKey pk

/-- **A statement's values hold its decoded key's preprocessing** (`Emulated.keyOf_stmtOf`). -/
theorem keyOf_stmtOf (s : KeyStmt) : KeyOf (MLDSA44.pkDecode44 s.1.key) (stmtOf s) :=
  Emulated.keyOf_stmtOf s

/-- **A key's statement values lie within the declared bounds** (`Emulated.stmtBounded_stmtOf`). -/
theorem stmtBounded_stmtOf (s : KeyStmt) : program.StmtBounded interp (stmtOf s) :=
  Emulated.stmtBounded_stmtOf s

/-! ## The compiled circuits and the multi-circuit IOP -/

variable (C : ProofSystems)

/-- **The relation of the BCS transformation**: the relation `rel` at the realized program, at the
statement values of the key, on the witness read from those values. -/
abbrev keyRel : Set (KeyStmt × (program.Valuation interp → MLDSA44.VarWitness)) :=
  {p | (stmtOf p.1, p.2) ∈ RealizedProgram.ProofSystem.relOf rel}

/-- **The label write of `MLDSA44.Emulated.V2QParams`**: `gordiehowe:ml-dsa-44-possession-emulated`
(`system.h`, `"gordiehowe:" + s.name()`, the plan's system name). -/
def label : List Byte :=
  TranscriptEncoding.labelBytes (asciiBytes "gordiehowe:ml-dsa-44-possession-emulated")

end GordieHowe.MLDSA44.Emulated.V2QParams
