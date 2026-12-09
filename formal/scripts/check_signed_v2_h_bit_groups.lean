-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHoweCerts.Applications.SignedPayment.HBitStage

open GordieHowe.Folding.SignedPaymentHBitStage

private def readU64 (bytes : ByteArray) (offset : Nat) : Nat :=
  (List.range 8).foldl (fun n j =>
    n + (bytes[offset + j]?.getD 0).toNat * 256 ^ j) 0

def main (args : List String) : IO Unit := do
  let path : String ← match args[0]? with
    | some path => pure path
    | none => throw (IO.userError "usage: h_bit_groups.lean RAW_GROUPS")
  let raw ← IO.FS.readBinFile path
  unless raw.size == 76960 && readU64 raw 0 == 4809 &&
      readU64 raw (8 + 16 * 4809) == 0 do
    throw (IO.userError "native bit group geometry")
  for g in [:4809] do
    let index : Fin 4809 := Fin.ofNat 4809 g
    unless readU64 raw (8 + 16 * g) == (groupAt index).val &&
        readU64 raw (16 + 16 * g) == (if isAlias index then 1 else 0) do
      throw (IO.userError s!"native bit group {g}")
    unless groupOf (groupAt index) == some index do
      throw (IO.userError s!"bit group inverse {g}")
  IO.println "signed V2 H bit stage: 4809 Lean group positions and aliases match native"
