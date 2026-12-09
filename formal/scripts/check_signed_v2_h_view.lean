-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHoweCerts.Applications.SignedPayment.HViewMap

open GordieHowe
open GordieHowe.Folding.SignedPaymentHViewMap

private def fromBytes (xs : Array UInt8) (offset : Nat) : GF2_128 :=
  gf2_128OfBitVec (BitVec.ofNat 128 ((List.range 16).foldl (fun n i =>
    n + (xs[offset + i]?.getD 0).toNat * 256 ^ i) 0))

private def fieldArray (xs : ByteArray) (offset : Nat) : Option (Array GF2_128 × Nat) := do
  let (count, offset) ← readU64 xs offset
  if offset + 16 * count > xs.size then none else
    some ((List.range count).toArray.map (fun i => fromBytes xs.data (offset + 16 * i)),
      offset + 16 * count)

private def requireSome {α : Type} (name : String) (v : Option α) : IO α :=
  match v with
  | some a => pure a
  | none => throw (IO.userError name)

private def expected : List (Nat × Nat) :=
  [(0, 0xe1be0aec7c180a53c78038d9fc462f10),
   (1, 0xd485d89e41227420eff8ae0af33e6c25),
   (1000, 0xc7ab4726803b06442b76bd6824bdc02b),
   (10000, 0x1c58cf446af9600dd766be69e946762f),
   (50000, 0x46e421b182284f28908decc32c8a8b7d),
   (100000, 0x8a9d94ae8350076bb1802718fb67c3b0),
   (200000, 0x7f6630e9b7d278c09f48b1cf4f1b8fb4),
   (247592, 0x70aa8303961d1b9e67f8ae443e5f8e4c)]

def main (args : List String) : IO Unit := do
  let paramsPath : String ← requireSome "usage: h_view.lean RAW_PARAMS [INPUTS]" args[0]?
  let inputPath := args[1]?.getD
    "GordieHoweCerts/Applications/SignedPayment/HViewData/seed41-inputs.bin"
  let raw ← IO.FS.readBinFile paramsPath
  let m ← requireSome "native BitViewMap parameters" (parse raw)
  let input ← IO.FS.readBinFile inputPath
  let (lb, pos) ← requireSome "lb" (fieldArray input 0)
  let (s, pos) ← requireSome "s" (fieldArray input pos)
  let (u, pos) ← requireSome "u" (fieldArray input pos)
  let (eq, pos) ← requireSome "eq" (fieldArray input pos)
  unless pos == input.size do throw (IO.userError "input trailing bytes")
  for (q, want) in expected do
    let got ← requireSome s!"word {q}" (probe m lb s u eq q)
    unless got.toNat == want do
      throw (IO.userError s!"word {q}: got {got.toNat}, want {want}")
    IO.println s!"word {q}: native coefficient matches"
