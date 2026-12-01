-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.RealizedProgram.Names

@[expose] public section

/-!
# GordieHowe: the names of a Keccak trace and of the SHAKE padding gadget

The source objects a Keccak-f trace (`GordieHowe/Applications/Keccak/HashCircuit`) and the SHAKE
padding gadget create in a realized program, as components of an application's naming schema
(`GordieHowe/Language/RealizedProgram/Names.lean`):

* `KeccakTableNames`: the constant states, the `24` round constants and the index maps every
  round reads (the bit view of a round's words, the rate and state maps, `θ`'s column sums, the
  linear layer's five maps and `χ`'s two), and the value of round `t`'s constant (`rcLeaf`);
* `ShakePaddingNames`: the padding gadget's predicates, shared expressions, constants and index
  maps;
* the round table of a trace whose first permutation is one family of rounds and whose later
  permutations are the rows of one grid (`roundId`, `roundOwner?`).
-/

namespace GordieHowe.Keccak

open RealizedProgram

/-- **The names of a Keccak-f trace's round table** (an application schema's component): the
constant states, the round constants and the index maps every round reads. -/
structure KeccakTableNames where
  /-- The all-ones state, read by every round's `χ`. -/
  keccakOnesState : ConstId
  /-- The all-zeros state, every round's right-hand side. -/
  keccakZerosState : ConstId
  /-- The round constants' states (`ι`), round `0 … 23` in order. -/
  keccakRoundConstants : List ValueId
  /-- The bit view of a round's committed words. -/
  roundWordsViewIdx : IndexMap
  /-- The rate map: the absorbed block's lanes in the state. -/
  keccakRateIdx : IndexMap
  /-- The state map of the absorbed block. -/
  keccakStateIdx : IndexMap
  /-- The index map of `θ`'s column sums, read in every round's column-sum expression
  (`colShape?`). -/
  keccakThetaColSumIdx : IndexMap
  /-- Index map 1 of the linear layer, read in every round's linear expression (`linShape?`). -/
  keccakLin1Idx : IndexMap
  /-- Index map 2 of the linear layer, read in every round's linear expression (`linShape?`). -/
  keccakLin2Idx : IndexMap
  /-- Index map 3 of the linear layer, read in every round's linear expression (`linShape?`). -/
  keccakLin3Idx : IndexMap
  /-- Index map 4 of the linear layer, read in every round's linear expression (`linShape?`). -/
  keccakLin4Idx : IndexMap
  /-- Index map 5 of the linear layer, read in every round's linear expression (`linShape?`). -/
  keccakLin5Idx : IndexMap
  /-- The first index map of `χ`, read in every round's body. -/
  keccakChi1Idx : IndexMap
  /-- The second index map of `χ`, read in every round's body. -/
  keccakChi2Idx : IndexMap

/-- **The value of round `t`'s constant** (`ι`'s state, `keccakRoundConstants`). -/
def KeccakTableNames.rcLeaf (K : KeccakTableNames) (t : Fin 24) : Nat :=
  (K.keccakRoundConstants.map Id.val).getD t 0

/-- **The names of the SHAKE padding gadget** (an application schema's component): the predicates
`padding.monotone`, `.max`, `.min`, `.suffix`, `.zeros`, `.output`, their shared expressions,
constants and index maps. -/
structure ShakePaddingNames where
  /-- `padding.monotone`: the in-message flags are a prefix. -/
  padMonotone : PredId
  /-- `padding.max`: the message's maximal flag. -/
  padMax : PredId
  /-- `padding.min`: the message's minimal flag. -/
  padMin : PredId
  /-- `padding.suffix`: the buffer is the message then the suffix. -/
  padSuffix : PredId
  /-- `padding.zeros`: the buffer is zero past the suffix. -/
  padZeros : PredId
  /-- `padding.output`: the padded block. -/
  padOutput : PredId
  /-- The shifted flags, `padding.suffix.shape.left.first.first`. -/
  padShiftedFlags : ExprId
  /-- The packed bytes, `padding.suffix.shape.left.second.first`. -/
  padPackedBytes : ExprId
  /-- The selector pair, `padding.output.shape.left.first.first.shared.first.first`. -/
  padSelectorPair : ExprId
  /-- The selector, `padding.output.shape.left.first.first`. -/
  padSelector : ExprId
  /-- The constant `1`, read by `padding.min`. -/
  padOne : ConstId
  /-- The constant `0`, read by `padding.max`. -/
  padZero : ConstId
  /-- The zeros of `padding.monotone`. -/
  padMonotoneZeros : ConstId
  /-- The byte basis of `padding.suffix`. -/
  padByteBasis : ConstId
  /-- The suffix bits of `padding.suffix`. -/
  padSuffixBits : ConstId
  /-- The zeros of `padding.suffix`. -/
  padZeros136 : ConstId
  /-- The final bit of `padding.zeros`. -/
  padFinalBit : ConstId
  /-- The flags' shift, read in the body of `padding.monotone`. -/
  flagsShiftIdx : IndexMap
  /-- The flags, read in the body of `padding.monotone`. -/
  flagsIdx : IndexMap
  /-- The zeros' map, read in the body of `padding.monotone`. -/
  zeros135Idx : IndexMap
  /-- The maximal flag, read in the body of `padding.max`. -/
  maxFlagIdx : IndexMap
  /-- The minimal flag, read in the body of `padding.min`. -/
  minFlagIdx : IndexMap
  /-- The head of `padShiftedFlags`. -/
  run136Idx : IndexMap
  /-- The byte-to-bits map, read in `padPackedBytes`. -/
  byteBitRepIdx : IndexMap
  /-- The byte constant's zero map, read in the body of `padding.zeros`. -/
  byteConstZeroIdx : IndexMap
  /-- The head of `padSelectorPair`. -/
  run2Idx : IndexMap
  /-- Entry `0` of the selector, read in `padSelector`. -/
  entry0Idx : IndexMap
  /-- Entry `1` of the selector, read in `padSelector`. -/
  entry1Idx : IndexMap
  /-- The output's broadcast, read in the body of `padding.output`. -/
  outputBroadcastIdx : IndexMap

/-! ## A round table of one family and one grid -/

section Rounds

variable {k : IdKind}

/-- **Round `t` of permutation `p`** of a trace whose first permutation's rounds are the family
`first` and whose later permutations' rounds are the rows of the grid `rest`. -/
def roundId (first : IdFamily k) (rest : IdGrid k) (p t : Nat) : Id k :=
  if p = 0 then first.get t else rest.get (p - 1) t

theorem roundId_zero (first : IdFamily k) (rest : IdGrid k) (t : Nat) :
    roundId first rest 0 t = first.get t := rfl

theorem roundId_succ (first : IdFamily k) (rest : IdGrid k) (p t : Nat) :
    roundId first rest (p + 1) t = rest.get p t := rfl

/-- **The round owning identifier `n`** in a table of `perms` permutations of `rounds` rounds, the
first such in permutation-then-round order. -/
def roundOwner? (first : IdFamily k) (rest : IdGrid k) (perms rounds : Nat) (n : Nat) :
    Option (Fin perms × Fin rounds) :=
  ((List.finRange perms).flatMap fun p => (List.finRange rounds).map fun t => (p, t)).find?
    fun pt => (roundId first rest pt.1 pt.2 : Nat) == n

/-- **An owned identifier is its owner's round.** -/
theorem roundId_of_roundOwner? {first : IdFamily k} {rest : IdGrid k} {perms rounds n : Nat}
    {p : Fin perms} {t : Fin rounds} (h : roundOwner? first rest perms rounds n = some (p, t)) :
    (roundId first rest p t : Nat) = n := by
  unfold roundOwner? at h
  simpa using List.find?_some h

end Rounds

end GordieHowe.Keccak
