-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHowe.ProofSystem.Folding.V2SignedPrivatePinDecode

/-! Exercise the formal byte decoder on a native `/1` pin preimage.

From `formal/`:
`lake env lean --run ../analysis/aggregation/check_signed_private_section.lean
  /path/to/program.bin [--radius]`

This checks the H source-section boundaries and first/last physical records.
The full ordered-row differential remains `check_signed_private_program.lean`.
-/

open GordieHowe.Folding.V2SignedPrivatePinDecode

def require (condition : Bool) (message : String) : IO Unit :=
  if condition then pure () else throw (IO.userError message)

def check (path : System.FilePath) (radius : Bool) : IO Unit := do
  let data ← IO.FS.readBinFile path
  let start := signedHSourceStart radius
  let terms := 3051918
  let endPos := start + 56*terms
  require (read64? data (start-16) == some 784502) "H equation header"
  require (read64? data (start-8) == some terms) "H corner header"
  require (read64? data endPos == some 512) "H zero-pad assignment index"
  require (read64? data (endPos+8) == some 512) "H bit count"
  require (read64? data (endPos+16) == some 0) "first nonce cell"
  require (read64? data (endPos+16+8*511) == some 511) "last nonce cell"
  require (read64? data (endPos+16+8*512) == some 0) "H map count"
  require (data.size == endPos+16+8*512+8) "trailing section bytes"
  let some first := readCorner? data start
    | throw (IO.userError "short first source corner")
  let some last := readCorner? data (start+56*(terms-1))
    | throw (IO.userError "short last source corner")
  require (first.equation == 0 && first.left == 514 && first.right == 0)
    "first decoded corner address"
  require (last.equation == 784501 && last.left == 7790 && last.right == 620)
    "last decoded corner address"
  IO.println s!"decoded H section at {start}: {terms} corners, first/last addresses, pad and nonce bounds"

def main (args : List String) : IO Unit :=
  match args with
  | [path] => check path false
  | [path, "--radius"] => check path true
  | _ => throw (IO.userError "usage: check_signed_private_section.lean PROGRAM [--radius]")
