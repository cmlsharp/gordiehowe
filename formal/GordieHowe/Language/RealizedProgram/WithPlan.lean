-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.RealizedProgram.Check
public import GordieHowe.Language.RealizedProgram.CheckValues
public import GordieHowe.Language.Export.Valid
public import GordieHowe.Language.RealizedProgram.MemberValues
public import GordieHoweNative.Language.RealizedProgram.WithPlan

@[expose] public section

/-!
# GordieHowe: a program with its proof's parameters

The conditions that tie a program (`GordieHowe.RealizedProgram`) to its interpretation and to its
proof's parameters (`GordieHowe.ProofParams`):

* `Interp.Registered`: the interpretation of the program's fields follows the field registry
  (`GordieHowe.RealizedProgram.Export.fieldRegistry`);
* `primeNodesOf`, `treeNodesOf`, `ProofParams.packingOf`: the prime-subfield nodes, the packing-tree nodes and
  the packing edges of each domain, read from the program and the proof's parameters (defined in
  `GordieHoweNative/Language/RealizedProgram/WithPlan.lean`; `Interp.Lawful` ties the prime nodes to
  the interpretation);
* `RealizedProgram.Valid ir`: the program is well formed and has the challenge and pad orders, the
  validity conditions the proof system reads.
-/

namespace GordieHowe.RealizedProgram

open Export

/-- **The interpretation follows the registry**: every field of the program is read as a field
whose specification is a registry entry's (`Export.fieldRegistry`) with the program's name and
characteristic, of characteristic and cardinality that specification's. -/
structure Interp.Registered (I : Interp) (ir : RealizedProgram) : Prop where
  /-- The specification is a registry entry's. -/
  registry : ∀ f < ir.fields.length, ∃ e ∈ fieldRegistry, e.spec = (I f).spec
  /-- The name is the program's. -/
  name : ∀ f < ir.fields.length, (I f).spec.name = (ir.field f).name
  /-- The characteristic is the program's. -/
  characteristic : ∀ f < ir.fields.length, (I f).spec.characteristic = (ir.field f).characteristic
  /-- The Lean field has the specification's characteristic. -/
  ringChar : ∀ f < ir.fields.length, _root_.ringChar (I f).K = (I f).spec.characteristic
  /-- The Lean field has the specification's cardinality. -/
  card : ∀ f < ir.fields.length,
    Fintype.card (I f).K = (I f).spec.characteristic ^ (I f).spec.degree

/-- **The program is valid**: the validity conditions some theorem reads, well-formedness
(`RealizedProgram.WellFormed`), the challenge order (`RealizedProgram.ChallengeOrder`) and the pad
order (`RealizedProgram.PadOrderValid`). The other conditions that `Valid.lean` and
`Export/Valid.lean` define (the messages, reads, degrees, type sources, targets, pad realizations
and the eleven plan conditions of `Plan.Valid`) are read by no
theorem and are no longer certified. -/
structure Valid (ir : RealizedProgram) : Prop where
  /-- Well-formedness. -/
  wellFormed : ir.WellFormed
  /-- The challenge order. -/
  order : ir.ChallengeOrder
  /-- The pad order. -/
  pads : ir.PadOrderValid

end GordieHowe.RealizedProgram
