-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHowe.ProofSystem.Folding.V2WalletWireSigned

open GordieHowe.Folding.V2WalletWireSigned

/-- Replace exactly `count` physical bytes at `offset`. -/
def replaceBytes (bytes : ByteArray) (offset count : Nat)
    (replacement : List UInt8) : ByteArray :=
  ByteArray.mk ((bytes.data.toList.take offset ++ replacement ++
    bytes.data.toList.drop (offset + count)).toArray)

def expect (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

def main : IO Unit := do
  let bytes ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.proof"
  expect (bytes.size == 126828) "signed V2 fixture length"
  let parsed ← match readNativeSignedProof bytes with
    | some p => pure p
    | none => throw (IO.userError "native signed V2 proof did not parse")
  expect (parsed.messages.length == 1296) "phase-one message bytes"
  let absorbed ← match phaseTranscriptWrites parsed.messages with
    | some x => pure x
    | none => throw (IO.userError "phase-one transcript expansion")
  expect (absorbed.length == 4139) "three full-width phase transcript writes"
  let nativeAbsorbed ← IO.FS.readBinFile
    "../analysis/fixtures/signed-v2-seed41.phase-writes"
  expect (nativeAbsorbed.data.toList.map UInt8.toFin == absorbed)
    "phase transcript bytes disagree with native FieldValues::absorb"
  expect (parsed.domains.map List.length == [57784, 67684]) "domain section lengths"
  let statement ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.statement"
  expect (statement.size == 1344) "native ML-DSA-44 public key and payment ID"
  expect ((readNativeSignedProof (bytes.push 0)).isNone) "surplus after seal"
  expect ((readNativeSignedProof (replaceBytes bytes 48 2 [255, 255])).isNone)
    "out-of-range MAC quotient"
  -- A's first full-field column is non-subfield. Zero belongs to the
  -- prime subfield, so this is a noncanonical full-field run value.
  expect ((readNativeSignedProof (replaceBytes bytes 27940 16
    (List.replicate 16 0))).isNone) "noncanonical full-field column"
  -- A's path count immediately precedes its 8032 sibling bytes.
  expect ((readNativeSignedProof (replaceBytes bytes 51076 4
    [0, 0, 0, 0])).isNone) "sibling count below nreq"
  IO.println "signed V2 wire: native proof and phase writes match; four tamperings rejected"
