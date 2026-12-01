-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.RealizedProgram
public import GordieHoweNative.Language.Export.Valid
public import GordieHoweNative.Language.ProofParams

/-!
# GordieHowe: the compiled definitions of `GordieHowe.Language.RealizedProgram.WithPlan`

The plan's domain of each program domain and the nodes of its fields, in the Mathlib-free library
`GordieHoweNative`. The declarations keep their names; their lemmas are in
`GordieHowe/Language/RealizedProgram/WithPlan.lean`, which imports this module.
-/

@[expose] public section

namespace GordieHowe.RealizedProgram


/-- **The parameters of program domain `d`**, by position (`ParamsOk.domains` states that the
parameters have one entry per program domain). -/
def paramsAt (prm : ProofParams) (d : Nat) : Option DomainParams := prm.domains[d]?

/-- **The packing edges of domain `d`** (none when the parameters have no entry `d`). -/
def _root_.GordieHowe.ProofParams.packingOf (prm : ProofParams) (d : Nat) : List PackingEdge :=
  ((paramsAt prm d).map (·.packing)).getD []

/-- **The prime-subfield nodes of domain `d`**: the field's own node when the field has degree
`1`, and the children of degree `1` of its packing tree. -/
def primeNodesOf (prm : ProofParams) (ir : RealizedProgram) (d : Nat) : List String :=
  (if (ir.field (ir.domainField d)).degree = 1 then [(ir.field (ir.domainField d)).name]
    else []) ++
    ((prm.packingOf d).filter (·.childDegree = 1)).map (·.child)

/-- **The packing-tree nodes of domain `d`**: its field's node, and each edge's child and
parent. -/
def treeNodesOf (prm : ProofParams) (ir : RealizedProgram) (d : Nat) : List String :=
  (ir.field (ir.domainField d)).name :: (prm.packingOf d).flatMap fun e => [e.child, e.parent]

end GordieHowe.RealizedProgram
