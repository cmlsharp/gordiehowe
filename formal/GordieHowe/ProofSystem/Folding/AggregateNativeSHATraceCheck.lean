-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHowe.ProofSystem.Folding.AggregateNativeSHASchedule

open GordieHowe.Folding.AggregateNativeSHATrace
open GordieHowe.Folding.AggregateNativeSHASchedule

/-- Run with `lake env lean --run` and one path emitted by the native test. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    let contents ← IO.FS.readFile path
    match checkText contents with
    | some trace =>
      if scheduleCheck trace then
        IO.println s!"checked {trace.gateCount} SHA gates and {trace.rows.size} raw rows"
        return 0
      else
        IO.eprintln "native SHA rows differ from independent schedule replay"
        return 1
    | none =>
      IO.eprintln "native SHA trace failed parsing or certificate checks"
      return 1
  | _ =>
    IO.eprintln "usage: lean --run AggregateNativeSHATraceCheck.lean TRACE"
    return 2
