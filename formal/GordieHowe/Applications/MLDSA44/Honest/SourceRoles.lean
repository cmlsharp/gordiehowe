-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.RealizedProgram.SourceRoles
public import GordieHowe.Language.RealizedProgram.Semantics
public import GordieHowe.Language.RealizedProgram.Names
public import GordieHowe.Applications.MLDSA44.Honest.SourceSlots

public section

namespace GordieHowe.MLDSA44

open RealizedProgram

/-- **The computational components of an ML-DSA hash witness.**
Round words are indexed by permutation, round and word coordinate, independently of program IDs;
the program's word slots of the rounds (`roundSlots`, a grid of the source-role table's slots,
row = permutation) say which slot reads which round. -/
structure HashSourceValues (K : Type) where
  buffer : Nat → K
  flags : Nat → K
  w1 : Nat → K
  mu : Nat → K
  rounds : Nat → Nat → Nat → K
  /-- The rounds' word slots (`MldsaNRoleSlots.hashRoundSlots`). -/
  roundSlots : IdGrid .roleSlot

/-- **Interpret hash-role slots.** The fixed bit slots (`HashSlot.buffer`, `HashSlot.flags`) are
the message buffer and flags; the fixed word slots (`HashSlot.w1`, `HashSlot.mu`) are `w1` and `mu`.
Any other word slot reads the round whose slot it is (`IdGrid.owner?` of `roundSlots`). Other tags
and bit slots contribute zero. -/
@[expose] def HashSourceValues.meaning {K : Type} [Zero K] (s : HashSourceValues K) :
    SourceRole → Nat → Nat → K
  | .hashBit, HashSlot.buffer, j => s.buffer j
  | .hashBit, HashSlot.flags, j => s.flags j
  | .hashWord, HashSlot.w1, j => s.w1 j
  | .hashWord, HashSlot.mu, j => s.mu j
  | .hashWord, slot, j => match s.roundSlots.owner? slot with
    | some (p, t) => s.rounds p t j
    | none => 0
  | _, _, _ => 0

/-- **Read hash witness values through an already constructed source classifier.**
Only the classifier lookup depends on the program value index. -/
@[expose] def HashSourceValues.valuation {program : RealizedProgram} {I : Interp}
    (s : HashSourceValues (I 1).K) (classifier : SourceRoleClassifier) : program.Valuation I :=
  fun v j => match classifier.lookup v with
    | some (role, slot) => castElt (a := 1) (s.meaning role slot j)
    | none => 0

/-- **A named role lookup selects its exact witness component.** -/
theorem HashSourceValues.valuation_of_lookup {program : RealizedProgram} {I : Interp}
    (s : HashSourceValues (I 1).K) {classifier : SourceRoleClassifier} {v : Nat}
    {role : SourceRole} {slot : Nat} (h : classifier.lookup v = some (role, slot)) (j : Nat) :
    s.valuation (program := program) classifier v j = castElt (s.meaning role slot j) := by
  simp only [valuation, h]

/-- **An absent role contributes zero.** -/
theorem HashSourceValues.valuation_of_none {program : RealizedProgram} {I : Interp}
    (s : HashSourceValues (I 1).K) {classifier : SourceRoleClassifier} {v : Nat}
    (h : classifier.lookup v = none) (j : Nat) :
    s.valuation (program := program) classifier v j = 0 := by
  simp only [valuation, h]

/-- **A round's word slot reads the round**: a slot other than `w1`'s and `mu`'s that
`roundSlots` assigns to round `t` of permutation `p`. -/
theorem HashSourceValues.meaning_round {K : Type} [Zero K] (s : HashSourceValues K)
    {slot p t : Nat} (j : Nat) (hw1 : slot ≠ HashSlot.w1) (hmu : slot ≠ HashSlot.mu)
    (h : s.roundSlots.owner? slot = some (p, t)) :
    s.meaning .hashWord slot j = s.rounds p t j := by
  unfold meaning
  split <;> simp_all [HashSlot.w1, HashSlot.mu]

end GordieHowe.MLDSA44
