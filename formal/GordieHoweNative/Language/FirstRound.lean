-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Std

/-!
# GordieHowe: the first round of the evaluation opening test

`FirstRound`, the kind of the first round's challenge of the evaluation opening test, which the
parameters of a proof name (`EvalNums.first`) and the plan's evaluation test record
(`Export.EvalTest.firstRound`) refers to.
-/

@[expose] public section

namespace GordieHowe

/-- **The first round's challenge of the evaluation test**: a field element (`field`), or one
outside the listed elements (`outside`). -/
inductive FirstRound where
  | field
  | outside (excluded : List Nat)
  deriving Repr, DecidableEq, Inhabited

end GordieHowe
