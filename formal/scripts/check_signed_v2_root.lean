-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHowe.ProofSystem.Folding.V2WalletWireRootSigned

open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletWireRootSigned
open GordieHowe.Folding.V2ResponseReplay
open GordieHowe.SPBCS

def expect (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError label)

def asByteArray (xs : List GordieHowe.QROM.Byte) : ByteArray :=
  ByteArray.mk ((xs.map fun b => UInt8.ofNat b.val).toArray)

def main : IO Unit := do
  let proof ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.proof"
  let packet ← match readNativeSignedProof proof with
    | some x => pure x
    | none => throw (IO.userError "signed packet")
  let a ← match packet.domains[0]? with
    | some x => pure (asByteArray x)
    | none => throw (IO.userError "A domain")
  let h ← match packet.domains[1]? with
    | some x => pure (asByteArray x)
    | none => throw (IO.userError "H domain")
  let am ← match aMeasurements a with
    | some x => pure x
    | none => throw (IO.userError "A root measurements")
  let hm ← match hMeasurements h with
    | some x => pure x
    | none => throw (IO.userError "H root measurements")
  let hs ← match hStageMeasurements h with
    | some x => pure x
    | none => throw (IO.userError "H stage measurements")
  let resp ← match hFrobeniusResponse h with
    | some x => pure x
    | none => throw (IO.userError "H Frobenius scalar")
  let aslice ← match checkedSlice (a.data.toList.map UInt8.toFin) 6480 32 with
    | some x => pure x
    | none => throw (IO.userError "A root slice")
  let hslice ← match checkedSlice (h.data.toList.map UInt8.toFin) 6672 128 with
    | some x => pure x
    | none => throw (IO.userError "H root slice")
  let sslice ← match checkedSlice (h.data.toList.map UInt8.toFin) 6400 256 with
    | some x => pure x
    | none => throw (IO.userError "H stage slice")
  let fslice ← match checkedSlice (h.data.toList.map UInt8.toFin) 6656 16 with
    | some x => pure x
    | none => throw (IO.userError "H Frobenius slice")
  expect ((rawFieldArray Codec.FieldBytes.goldilocksExt2 2).ser am == aslice)
    "A root measurement round trip"
  expect ((rawFieldArray Codec.FieldBytes.gf2_128 8).ser hm == hslice)
    "H root measurement round trip"
  expect ((rawFieldArray Codec.FieldBytes.gf2_128 16).ser hs == sslice)
    "H stage measurement round trip"
  expect ((rawFieldArray Codec.FieldBytes.gf2_128 1).ser (fun _ => resp) == fslice)
    "H Frobenius scalar round trip"
  let aTarget ← match aTargets 0 a with
    | some x => pure x
    | none => throw (IO.userError "A targets")
  let ht ← match hTargets 0 h with
    | some x => pure x
    | none => throw (IO.userError "H targets")
  expect (aTarget 0 == am 0 && aTarget 1 == am 1) "A measurement target order"
  expect ((List.finRange 8).all fun i => ht ⟨i.val, by omega⟩ == hm i)
    "H measurement target order"
  expect (ht ⟨9, by decide⟩ == resp && ht ⟨10, by decide⟩ == resp * resp)
    "H Frobenius RHS order"
  IO.println "signed V2 root: physical measurements and Frobenius RHS agree"
