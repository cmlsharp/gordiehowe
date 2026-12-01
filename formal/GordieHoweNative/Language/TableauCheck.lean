-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData
public import GordieHoweNative.Language.TableauNums

/-!
# GordieHowe: a domain's tableau check

`tableauFitB` is a domain's tableau test at its descriptor's numbers (`TableauDesc.nums`,
`OpeningMatch.lean`) and its field's point domain size. The descriptor's certificate has these
numbers (`TableauDesc.cert_nums`, Mathlib-side).
-/

@[expose] public section

namespace GordieHowe

open RealizedProgram

/-- **A domain's tableau tests at its numbers `t`**: the layout facts at its field's point domain
of size `q`. -/
def tableauFitB (t : TableauNums) (q : Nat) : Bool :=
  t.validB q

end GordieHowe
