-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHowe.ProofSystem.Folding.V2WalletWireNativeTranscript

open GordieHowe.QROM
open GordieHowe.Folding.V2WalletHash
open GordieHowe.Folding.V2WalletWireNativeTranscript

def expect (ok : Bool) (what : String) : IO Unit :=
  unless ok do throw (IO.userError what)

def main : IO Unit := do
  let proof ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.proof"
  let trace ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.main-transcript"
  let keys ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.main-keys"
  let seed : FiatShamirSalt 32 := fun i => (proof.data[i.val]!).toFin
  let traceBytes := trace.data.toList.map UInt8.toFin
  let keyBytes := keys.data.toList.map UInt8.toFin
  for (offset, keyIndex) in [(1823, 2), (10337, 3), (21299, 4)] do
    let prior := traceBytes.take offset
    expect (List.ofFn (SHA256.digest prior) ==
      (keyBytes.drop (32 * keyIndex)).take 32)
      s!"SHA-256 challenge key at {offset}"
    expect (closePoint seed prior == (traceBytes.drop offset).take 41)
      s!"cSHAKE write-back at {offset}"
    IO.eprintln s!"signed V2 point {offset}: SHA-256 and cSHAKE match"
