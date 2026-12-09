-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHowe.ProofSystem.Folding.V2WalletWireNativeTranscript

open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletHash

def expect (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

def main : IO Unit := do
  let proof ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.proof"
  let statement ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.statement"
  let systemBytes ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.system"
  let trace ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.main-transcript"
  let keys ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.main-keys"
  let packet ← match readNativeSignedProof proof with
    | some p => pure p
    | none => throw (IO.userError "native proof parse")
  let system ← match readSystemMeta systemBytes with
    | some s => pure s
    | none => throw (IO.userError "compiled system metadata")
  IO.eprintln "signed V2 transcript: parsed packet and compiled metadata"
  let p0 ← match initial packet statement system with
    | some x => pure x
    | none => throw (IO.userError "initial transcript")
  let traceBytes := trace.data.toList.map UInt8.toFin
  let keyBytes := keys.data.toList.map UInt8.toFin
  expect (traceBytes.take 1563 == p0) "initial native typed writes"
  IO.eprintln "signed V2 transcript: initial bytes match"
  expect (List.ofFn (SHA256.digest p0) == keyBytes.take 32)
    "initial SHA-256 key"
  IO.eprintln "signed V2 transcript: initial SHA computed"
  let (p0', pA, pH) ← match roots packet statement system with
    | some p => pure p
    | none => throw (IO.userError "commitment roots")
  expect (p0' == p0) "root replay starts at initial main"
  IO.eprintln "signed V2 transcript: roots constructed"
  let pAH ← match afterAH packet pH with
    | some p => pure p
    | none => throw (IO.userError "A LDT")
  IO.eprintln "signed V2 transcript: A H constructed"
  let pHH ← match afterHH packet pAH with
    | some p => pure p
    | none => throw (IO.userError "H LDT")
  IO.eprintln "signed V2 transcript: H H constructed"
  let pPhase ← match afterPhase packet pHH with
    | some p => pure p
    | none => throw (IO.userError "phase transcript")
  let ps := [p0, pA, pH, pAH, pHH, pPhase]
  IO.eprintln "signed V2 transcript: six prefixes constructed"
  let offsets := #[1563, 1693, 1823, 10337, 21299, 25479]
  expect (ps.length == offsets.size && keyBytes.length == 32 * offsets.size)
    "six transcript checkpoints"
  for (p, i) in ps.zipIdx do
    let n := offsets[i]!
    expect (p.length == n) s!"checkpoint {i} length"
    expect (traceBytes.take n == p) s!"checkpoint {i} native bytes"
    expect (List.ofFn (SHA256.digest p) == (keyBytes.drop (32*i)).take 32)
      s!"checkpoint {i} SHA-256 key"
    IO.eprintln s!"signed V2 transcript: checkpoint {i} matched"
  expect (List.ofFn (SHA256.digest traceBytes) == List.ofFn packet.sealBytes)
    "native main transcript and physical seal"
  IO.println "signed V2: reconstructed main transcript through phase messages; native keys and seal match"
