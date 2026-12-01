-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public meta import Lean.Elab.Command

/-!
# GordieHowe: the description format

`descriptionFormat`, the number of the format of the description records (`RealizedProgram` and
the records it reads, `ProofParams`), and the command `gh_format n`, which a generated description
file runs after its imports. The command fails unless `n` is the library's format number, so a
file printed for another format fails at this command, before any of its literals elaborates.
-/

public meta section

namespace GordieHowe

/-- **The description format number.** The number is increased in the same commit as any change
to a description record (a record that a generated `Program.lean` or `Params.lean` prints). -/
def descriptionFormat : Nat := 4

open Lean Elab Command in
/-- `gh_format n`: the generated file was printed for description format `n`. -/
syntax (name := ghFormat) "gh_format " num : command

open Lean Elab Command in
/-- The elaborator of `gh_format n`: no effect when `n` is `descriptionFormat`, an error naming
both numbers otherwise. -/
@[command_elab ghFormat]
def elabGhFormat : CommandElab := fun stx => do
  let n := stx[1].isNatLit?.getD 0
  unless n == descriptionFormat do
    throwError m!"this file was generated for description format {n}; the library reads format \
      {descriptionFormat}: regenerate with the matching compiler"

end GordieHowe
