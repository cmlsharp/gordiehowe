-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHowe.ProofSystem.Folding.SignedPaymentHBitPhase

open GordieHowe.QROM GordieHowe.SPBCS.Enc
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.SignedPaymentHBitPhase

private def requireSome {α : Type} (name : String) (value : Option α) : IO α :=
  match value with
  | some v => pure v
  | none => throw (IO.userError name)

private def expected : List (List Byte) :=
  [([0x45,0x82,0xc1,0xbc,0x7f,0xcf,0xa9,0x3a,0x31,0xb1,0x6e,0x0a,0x4f,0x6b,0x9c,0x34] : List Byte),
   [0xec,0x84,0x70,0xd9,0x68,0x16,0x2a,0xfe,0xb5,0xac,0x6c,0xfe,0x50,0x1b,0x7d,0x28],
   [0x0e,0xc8,0x3c,0x09,0xe8,0x53,0x01,0xda,0x9c,0x84,0x73,0x2b,0x40,0xaf,0xb3,0x02],
   [0xd7,0x99,0x10,0x90,0x13,0xfd,0x29,0x46,0x18,0xb1,0xf0,0x4f,0xaa,0xa8,0xf9,0x86]]

def main : IO Unit := do
  let proof ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.proof"
  let transcript ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.main-transcript"
  let hBranch ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.branch.2.1.0"
  let rawProof := proof.data.toList.map UInt8.toFin
  let (seed, _) ← requireSome "seed" (takeFin 32 rawProof)
  let mainPrefix := (transcript.data.toList.map UInt8.toFin).take 25479
  let domainLabel := bstrWrite (branchPayload 1 0 "GF(2^128)")
  let branchBytes := hBranch.data.toList.map UInt8.toFin
  for (offset, i) in ([2090, 2172, 2254, 2336] : List Nat).zipIdx do
    let prior := mainPrefix ++ domainLabel ++ branchBytes.take offset
    let r ← requireSome s!"rho[{i}]" (rhoAt seed prior)
    let got := List.ofFn (GordieHowe.SPBCS.Codec.FieldBytes.gf2_128.toBytes r)
    if got != expected[i]! then
      throw (IO.userError s!"rho[{i}] native bytes")
  IO.println "signed V2 H bit-phase rho: four native round challenges match"
