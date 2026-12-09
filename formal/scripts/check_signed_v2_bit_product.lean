-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHoweCerts.Applications.SignedPayment.RootChild

open GordieHowe
open GordieHowe.QROM
open GordieHowe.Folding.SignedPaymentRootChild

def fromBytes (xs : Array UInt8) (offset : Nat) : GF2_128 :=
  gf2_128OfBitVec (BitVec.ofNat 128 ((List.range 16).foldl (fun n i =>
    n + (xs[offset + i]?.getD 0).toNat * 256 ^ i) 0))

def toBytes (x : GF2_128) : List Byte :=
  SPBCS.Enc.le64 x.toNat ++ SPBCS.Enc.le64 (x.toNat / 2 ^ 64)

def main (args : List String) : IO Unit := do
  let source : String ← match args[0]? with
    | some path => pure path
    | none => throw (IO.userError "usage: bit_product.lean EQ_BYTES OUTPUT_BYTES")
  let dest : String ← match args[1]? with
    | some path => pure path
    | none => throw (IO.userError "usage: bit_product.lean EQ_BYTES OUTPUT_BYTES")
  let input ← IO.FS.readBinFile source
  unless input.size == 256 do throw (IO.userError "expected sixteen GF(2^128) values")
  let eq : Fin 16 → GF2_128 := fun i => fromBytes input.data (16 * i.val)
  let result := (List.finRange 16).flatMap fun k => toBytes (hBitProductDFromEq eq k)
  unless result.length == 256 do throw (IO.userError "bit product result length")
  IO.FS.writeBinFile dest (ByteArray.mk ((result.map fun b => b.val.toUInt8).toArray))
  IO.println "signed H bit product: computed all sixteen D values"
