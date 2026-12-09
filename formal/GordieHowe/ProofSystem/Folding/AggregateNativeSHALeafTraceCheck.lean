-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHowe.ProofSystem.Folding.AggregateNativeSHALeafTrace

open GordieHowe.Folding.AggregateNativeSHALeafTrace
open GordieHowe.Folding.AggregateNativeSHAGenericSchedule

/-- Check a native `GH_NATIVE_SHA_LEAF_V1` fixture, including its source
bytes, witness rows, exact normalized gate stream and all 16 SHA blocks. -/
def main (args : List String) : IO UInt32 := do
  match args with
  | [path] =>
    match (← parseFile path) with
    | none =>
      IO.eprintln "native leaf trace failed parsing"
      return 1
    | some x =>
      IO.println s!"parsed {x.trace.gateCount} native leaf gates"
      if !x.trace.shapeCheck then
        IO.eprintln "native leaf gate dependencies failed"
        return 1
      if !x.trace.witnessCheck then
        IO.eprintln "native leaf row values failed"
        return 1
      if !sourceCheck x then
        IO.eprintln "native leaf source bytes or digest failed"
        return 1
      IO.println s!"validated {x.trace.gateCount} native leaf rows; checking SHA schedule"
      if !leafCheck x.trace x.digestWires then
        IO.eprintln "native leaf rows differ from generic SHA replay"
        return 1
      IO.println "checked 16-block signed H leaf SHA schedule"
      return 0
  | _ =>
    IO.eprintln "usage: lean --run AggregateNativeSHALeafTraceCheck.lean TRACE"
    return 2
