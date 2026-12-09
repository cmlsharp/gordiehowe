-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHoweCerts.Applications.SignedPayment.HViewInputs

open GordieHowe
open GordieHowe.Folding.SignedPaymentHViewInputs
open GordieHowe.Folding.SignedPaymentHViewMap

local instance : Inhabited GF2_128 := ⟨0⟩

private def fromBytes (xs : Array UInt8) (offset : Nat) : GF2_128 :=
  gf2_128OfBitVec (BitVec.ofNat 128 ((List.range 16).foldl (fun n i =>
    n + (xs[offset + i]?.getD 0).toNat * 256 ^ i) 0))

def main : IO Unit := do
  let input ← IO.FS.readBinFile
    "GordieHoweCerts/Applications/SignedPayment/HViewData/seed41-inputs.bin"
  let (n, _) ← match readU64 input 0 with
    | some x => pure x
    | none => throw (IO.userError "input header")
  unless n == 16 do throw (IO.userError "skip basis count")
  let r := gf2_128OfBitVec (BitVec.ofNat 128 0x2a17fc0368d61e78581b6f22fc622abe)
  let got := skipBasis r
  for i in [:16] do
    unless got[i]! == fromBytes input.data (8 + 16 * i) do
      throw (IO.userError s!"skip basis {i}")
  IO.println "signed V2 H skip basis: all sixteen native Lagrange weights match"
