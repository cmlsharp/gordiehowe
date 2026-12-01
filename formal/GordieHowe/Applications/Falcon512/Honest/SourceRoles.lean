-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.RealizedProgram.SourceRoles
public import GordieHowe.Language.RealizedProgram.Semantics
public import GordieHowe.Language.RealizedProgram.Names
public import GordieHowe.Applications.Falcon512.Honest.SourceSlots

public section

namespace GordieHowe.Falcon512

open RealizedProgram

/-- **The computational components of the Falcon hash witness.**
Round words are indexed by permutation, round and word coordinate, independently of program IDs;
the program's word slots of the rounds (`roundSlots`, a grid of the source-role table's slots, row
= permutation) say which slot reads which round. -/
structure HashSourceValues (K : Type) where
  nonce : Nat → K
  message : Nat → K
  flags : Nat → K
  state : Nat → K
  rounds : Nat → Nat → Nat → K
  /-- The rounds' word slots (`FalconRoleSlots.hashRoundSlots`). -/
  roundSlots : IdGrid .roleSlot

/-- **Read the witness component named by a hash role and slot.** The fixed bit slots
(`HashSlot.nonce`, `HashSlot.message`, `HashSlot.flags`) are the nonce, the message and the flags;
the fixed word slot `HashSlot.state` is the squeezed state. Any other word slot reads the round
whose slot it is (`IdGrid.owner?` of `roundSlots`). Other tags and bit slots contribute zero. -/
@[expose] def HashSourceValues.meaning {K : Type} [Zero K] (s : HashSourceValues K) :
    SourceRole → Nat → Nat → K
  | .hashBit, HashSlot.nonce, j => s.nonce j
  | .hashBit, HashSlot.message, j => s.message j
  | .hashBit, HashSlot.flags, j => s.flags j
  | .hashWord, HashSlot.state, j => s.state j
  | .hashWord, slot, j => match s.roundSlots.owner? slot with
    | some (p, t) => s.rounds p t j
    | none => 0
  | _, _, _ => 0

/-- **Read a hash witness through a captured checked classifier.** -/
@[expose] def HashSourceValues.valuation {program : RealizedProgram} {I : Interp}
    (s : HashSourceValues (I 0).K) (classifier : SourceRoleClassifier) : program.Valuation I :=
  fun v j => match classifier.lookup v with
    | some (role, slot) => castElt (a := 0) (s.meaning role slot j)
    | none => 0

/-- **A checked lookup selects its exact witness component.** -/
theorem HashSourceValues.valuation_of_lookup {program : RealizedProgram} {I : Interp}
    (s : HashSourceValues (I 0).K) {classifier : SourceRoleClassifier} {v : Nat}
    {role : SourceRole} {slot : Nat} (h : classifier.lookup v = some (role, slot)) (j : Nat) :
    s.valuation (program := program) classifier v j = castElt (s.meaning role slot j) := by
  simp only [valuation, h]

/-- **A round's word slot reads the round**: a slot other than the squeezed state's that
`roundSlots` assigns to round `t` of permutation `p`. -/
theorem HashSourceValues.meaning_round {K : Type} [Zero K] (s : HashSourceValues K)
    {slot p t : Nat} (j : Nat) (hst : slot ≠ HashSlot.state)
    (h : s.roundSlots.owner? slot = some (p, t)) :
    s.meaning .hashWord slot j = s.rounds p t j := by
  unfold meaning
  split <;> simp_all [HashSlot.state]

end GordieHowe.Falcon512
