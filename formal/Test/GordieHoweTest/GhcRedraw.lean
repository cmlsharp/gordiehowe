-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.ProgramCodecs
public meta import GordieHoweNative.ProgramCodecs

public section

/-! # The realization circuit's copy in the `.ghc` codec

`RealCircuit.logup table group redraw` decodes with its copy: `none` (the table's challenge) and
`some j` (the second draw `j`), in the plain and the spine form; an option tag outside `0`, `1` is
rejected. These are decoder tests, not proof axioms.
-/

namespace GordieHoweTest.GhcRedraw

open GordieHowe.Ghc GordieHowe.RealizedProgram

open Lean Elab Command in
run_cmd do
  let cases : List (RealCircuit × ByteArray) :=
    [(.logup 3 0 none, ByteArray.mk #[0, 3, 0, 0]),
     (.logup 0 1 (some 4), ByteArray.mk #[0, 0, 1, 1, 4]),
     (.macH 5, ByteArray.mk #[1, 5])]
  for (expected, plain) in cases do
    let check (bytes : ByteArray) (reader : D RealCircuit) := do
      match reader.run 0 |>.run { bytes } with
      | .ok (actual, pos) =>
        unless actual == expected && Decode.toE actual == Decode.toE expected &&
            pos == bytes.size do
          throwError "a realization circuit or its consumed byte count differs"
      | .error e => throwError e
    check plain Decode.dec
    check (ByteArray.mk #[0] ++ plain) Decode.spine
  match (Decode.dec (α := RealCircuit)).run 0 |>.run { bytes := ByteArray.mk #[0, 0, 0, 2] } with
  | .error _ => pure ()
  | .ok _ => throwError "an option tag outside 0 and 1 was accepted"
  match (Decode.dec (α := RealCircuit)).run 0 |>.run { bytes := ByteArray.mk #[0, 0, 0] } with
  | .error _ => pure ()
  | .ok _ => throwError "a realization circuit without its copy was accepted"

end GordieHoweTest.GhcRedraw
