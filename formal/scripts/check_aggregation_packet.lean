-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHowe.ProofSystem.Folding.WalletBlockReader

open GordieHowe.QROM GordieHowe.SPBCS
open GordieHowe.Folding.WalletBlockReader GordieHowe.Folding.WalletBlockBytes

def require (condition : Bool) (message : String) : IO Unit :=
  unless condition do throw (IO.userError message)

def main : IO Unit := do
  let native ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.proof"
  let bytes := native.data.toList.map UInt8.toFin
  let framedLength := Enc.le64 bytes.length
  let second : List Byte := [0, 1, 255]
  let tape := framedLength ++ bytes ++ Enc.le64 second.length ++ second ++ [0,0]
  let some (ps,pad) := read 2 tape | throw (IO.userError "valid two-packet tape rejected")
  require (ps.map Subtype.val == [bytes,second] && pad == [0,0]) "packet order, bytes or padding changed"
  require ((read 1 (Enc.le64 (bytes.length+1) ++ bytes)).isNone) "truncated proof accepted"
  require ((read 1 ((List.replicate 8 255) ++ bytes)).isNone) "oversized proof accepted"
  let valid : Fin 32 → Byte := fun i => if i.val = 0 then 1 else if i.val = 8 then 42 else 0
  let badPad : Fin 32 → Byte := fun i => if i.val = 31 then 99 else valid i
  require ((extract 1 (bitTape (m := 1) valid)).isSome) "valid padded tape rejected"
  require ((extract 1 (bitTape (m := 1) badPad)).isNone) "nonzero padding accepted"
  IO.println s!"Recovered the {bytes.length}-byte signed wallet and second packet in order."
