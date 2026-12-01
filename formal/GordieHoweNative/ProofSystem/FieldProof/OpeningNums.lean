-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

@[expose] public section

/-!
# The numbers of an opening test's transcript

The numbers an opening test's transcript data states (`OpeningTest.Nums`), with no Mathlib
import, so that the kernel-side figure record holds the same record as the transcript data
(`GordieHowe/ProofSystem/FieldProof/OpeningTranscript.lean`).
-/

namespace GordieHowe.FieldProof.OpeningTest

/-- **The stream grant of `m` field elements** of `fb` bytes: four times their bytes. -/
def elemsGrant (m fb : Nat) : Nat := 4 * m * fb

/-- **The numbers of an opening test's transcript**: the bytes its proof phase's codecs and its
commit rounds' codecs need at a field width, the bytes of a serialized leaf at a field width,
the queried leaves, the leaves, the field elements its proof phase's readers draw before the
column query and its commit rounds' readers draw, its commit rounds and its proof-phase
rounds, and the stream grants of the commit rounds' points and of the proof phase's first
challenge. -/
structure Nums where
  /-- The bytes the proof phase's codecs need at field width `fb`. -/
  writeBytes : Nat → Nat
  /-- The bytes the commit rounds' codecs need at field width `fb`. -/
  commitWriteBytes : Nat → Nat
  /-- The bytes of a serialized leaf at field width `fb`. -/
  leafBytes : Nat → Nat
  /-- The queried leaves. -/
  queries : Nat
  /-- The leaves. -/
  leaves : Nat
  /-- The field elements the proof phase's readers draw before the column query. -/
  testElems : Nat
  /-- The field elements the commit rounds' readers draw. -/
  commitElems : Nat
  /-- The commit rounds. -/
  nCommit : Nat
  /-- The proof-phase rounds. -/
  nProof : Nat
  /-- The stream bytes the commit rounds' challenges are granted, at most, per point. -/
  commitGrant : Nat
  /-- The stream bytes the opening test grants its proof phase's first challenge; the program's
  grant `g` for that challenge extends it to `max g proofGrant`. -/
  proofGrant : Nat

end GordieHowe.FieldProof.OpeningTest
