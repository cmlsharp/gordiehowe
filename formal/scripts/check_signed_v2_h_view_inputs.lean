-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHoweCerts.Applications.SignedPayment.HViewInputs

open GordieHowe
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.SignedPaymentHViewInputs
open GordieHowe.Folding.SignedPaymentHViewMap

private def requireSome {α : Type} (what : String) : Option α → IO α
  | some x => pure x
  | none => throw (IO.userError what)

private def fromBytes (xs : Array UInt8) (offset : Nat) : GF2_128 :=
  gf2_128OfBitVec (BitVec.ofNat 128 ((List.range 16).foldl (fun n i =>
    n + (xs[offset + i]?.getD 0).toNat * 256 ^ i) 0))

private def readFieldArray (raw : ByteArray) (offset : Nat) : Option (Array GF2_128 × Nat) := do
  let (count, offset) ← readU64 raw offset
  if offset + count * 16 > raw.size then none else
    some ((List.range count).toArray.map (fun i => fromBytes raw.data (offset + 16 * i)),
      offset + 16 * count)

def main : IO Unit := do
  let proof ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.proof"
  let statement ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.statement"
  let systemBytes ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.system"
  let native ← IO.FS.readBinFile
    "GordieHoweCerts/Applications/SignedPayment/HViewData/seed41-inputs.bin"
  let packet ← requireSome "packet" (readNativeSignedProof proof)
  let system ← requireSome "system" (readSystemMeta systemBytes)
  IO.eprintln "H ViewMap: deriving native inputs from packet"
  let got ← requireSome "inputs" (inputs packet statement system)
  let (lb, pos) ← requireSome "native lb" (readFieldArray native 0)
  let (s, pos) ← requireSome "native s" (readFieldArray native pos)
  let (u, pos) ← requireSome "native u" (readFieldArray native pos)
  let (eq, pos) ← requireSome "native eq" (readFieldArray native pos)
  unless pos == native.size && got.lb == lb && got.s == s &&
      got.u == u && got.eq == eq do
    throw (IO.userError "packet-derived native H view inputs")
  IO.println "signed V2 H ViewMap: all four dynamic inputs match native"
