-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHowe.ProofSystem.Folding.V2SignedPrivateTraceCheck

open GordieHowe.Folding.V2SignedPrivateTraceCheck

/-!
Run from `formal/` with `GH_ROW_FILE=/absolute/path/to/export.rows lake env lean
../analysis/aggregation/check_signed_private_rows.lean`. Set
`GH_STRICT_SEED41=1` to require the original first-leaf fixture geometry, or
`GH_FULL_ROWS=1` to compare all 112 rows.
-/

def run : IO Unit := do
  let path ← match ← IO.getEnv "GH_ROW_FILE" with
    | some path => pure path
    | none => throw (IO.userError "set GH_ROW_FILE to a native row export")
  let text ← IO.FS.readFile path
  let trace ← match parse text with
    | some trace => pure trace
    | none => throw (IO.userError "native row export did not parse")
  unless trace.shape do
    throw (IO.userError "relative native row geometry failed")
  if (← IO.getEnv "GH_STRICT_SEED41") == some "1" then
    unless trace.fixtureShape do
      throw (IO.userError "strict seed-41 first-leaf geometry failed")
  unless decide (trace.rows[0]! = trace.expected ⟨0, by decide⟩) do
    throw (IO.userError "first affine row differs")
  unless decide (trace.rows[1]! = trace.expected ⟨1, by decide⟩) do
    throw (IO.userError "second affine row differs")
  if (← IO.getEnv "GH_FULL_ROWS") == some "1" then
    unless trace.matches do
      throw (IO.userError "one of 112 native rows differs")
  IO.println s!"checked lane={trace.lane} ordinal={trace.ordinal} nonceBit={trace.nonceBit} firstWordBit={trace.firstWordBit}"

#eval run
