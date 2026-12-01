-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.MLDSA44.Names.Native

@[expose] public section

/-!
# GordieHowe: definitions read off a native ML-DSA-44 program's names

Definitions that read only the native naming schema (`GordieHowe.MLDSA44.MldsaNNames`), so that a
generated module, which imports only the libraries, can state facts about them:

* the Keccak trace's round table: the predicate (`MldsaNNames.roundPred`), output value (`outVal`),
  linear part (`linRef`), `θ` column sums (`colRef`), committed words (`wordsVal`) and input
  (`roundInput`) of round `t` of permutation `p`, and the round owning a words value
  (`wordsOwner?`);
* the hash's committed inputs (`IsHashValue`);
* the roles of domain `A`'s committed cells (`Native.ACell`, `Native.aCellRoles`,
`Native.aCellOf?`).

The trace has ten Keccak-f permutations: permutation `0` is `μ`'s absorb, permutations `1 … 7` are
`c̃'`'s seven absorbs, permutations `8` and `9` the SampleInBall stream's absorb and squeeze.
-/

namespace GordieHowe.MLDSA44

namespace MldsaNNames

variable {program : RealizedProgram} (N : MldsaNNames program)

/-- **The predicate of round `t` of permutation `p`**: round `t` of `μ`'s absorb
(`muRoundPreds`) for `p = 0`, else row `p − 1` of the later rounds (`coreRoundPreds`: `c̃'`'s
rounds, then the stream's). -/
def roundPred (p : Fin 10) (t : Fin 24) : Nat :=
  if (p : Nat) = 0 then N.muRoundPreds.get t else N.coreRoundPreds.get (p - 1) t

/-- **The output value of round `t` of permutation `p`**: `μ`'s absorb (`muRoundOutputs`) for
`p = 0`, `c̃'`'s seven absorbs (`cTildeRoundOutputs`) for `p ≤ 7`, the stream's absorb and squeeze
(`sibRoundOutputs`) for `p = 8, 9`. -/
def outVal (p t : Nat) : Nat :=
  if p = 0 then N.muRoundOutputs.get t
  else if p < 8 then N.cTildeRoundOutputs.get (p - 1) t else N.sibRoundOutputs.get (p - 8) t

/-- **The shared expression of round `t`'s linear part**: `μ`'s absorb (`muRoundLinear`) for
`p = 0`, else row `p − 1` of the later rounds (`coreRoundLinear`). -/
def linRef (p : Fin 10) (t : Fin 24) : Nat :=
  if (p : Nat) = 0 then N.muRoundLinear.get t else N.coreRoundLinear.get (p - 1) t

/-- **The shared expression of round `t`'s `θ` column sums**: `μ`'s absorb (`muRoundColSums`) for
`p = 0`, else row `p − 1` of the later rounds (`coreRoundColSums`). -/
def colRef (p : Fin 10) (t : Fin 24) : Nat :=
  if (p : Nat) = 0 then N.muRoundColSums.get t else N.coreRoundColSums.get (p - 1) t

/-- **The committed words of round `t`'s output** (`*.value.words`): `μ`'s absorb
(`muRoundWords`) for `p = 0`, `c̃'`'s seven absorbs (`cTildeRoundWords`) for `p ≤ 7`, the stream's
absorb and squeeze (`sibRoundWords`) for `p = 8, 9`. -/
def wordsVal (p : Fin 10) (t : Fin 24) : Nat :=
  if (p : Nat) = 0 then N.muRoundWords.get t
  else if (p : Nat) < 8 then N.cTildeRoundWords.get (p - 1) t else N.sibRoundWords.get (p - 8) t

/-- **The round whose committed words are value `v`**, the first such. -/
def wordsOwner? (v : Nat) : Option (Fin 10 × Fin 24) :=
  ((List.finRange 10).flatMap fun p => (List.finRange 24).map fun t => (p, t)).find?
    fun pt => N.wordsVal pt.1 pt.2 == v

/-- **The input of permutation `p`**: `μ`'s absorbed block (`muAbsorbed`), `c̃'`'s first block
(`cTildeAbsorbed0`) and later blocks (`cTildeAbsorbed`), the stream's absorbed block
(`sibAbsorbed`) and its squeeze input (`sibSqueezeInput`). -/
def roundInput (p : Fin 10) : Nat :=
  if (p : Nat) = 0 then N.muAbsorbed
  else if (p : Nat) = 1 then N.cTildeAbsorbed0
  else if (p : Nat) < 8 then N.cTildeAbsorbed.get (p - 2)
  else if (p : Nat) = 8 then N.sibAbsorbed else N.sibSqueezeInput

/-- `μ`'s absorb reads its absorbed block. -/
theorem roundInput_mu : N.roundInput 0 = N.muAbsorbed := rfl

/-- `c̃'`'s first absorb reads its first block. -/
theorem roundInput_cTilde0 : N.roundInput 1 = N.cTildeAbsorbed0 := rfl

/-- `c̃'`'s later absorbs read its later blocks. -/
theorem roundInput_cTilde (p : Fin 10) (h2 : 2 ≤ (p : Nat)) (h7 : (p : Nat) ≤ 7) :
    N.roundInput p = N.cTildeAbsorbed.get (p - 2) := by
  simp only [roundInput, show (p : Nat) ≠ 0 by omega, show (p : Nat) ≠ 1 by omega,
    show (p : Nat) < 8 by omega, if_false, if_true]

/-- The stream's absorb reads its absorbed block. -/
theorem roundInput_sib : N.roundInput 8 = N.sibAbsorbed := rfl

/-- The stream's squeeze reads its input. -/
theorem roundInput_sibSqueeze : N.roundInput 9 = N.sibSqueezeInput := rfl

end MldsaNNames

section Hash

variable {program : RealizedProgram} [N : MldsaNNames program]

/-- **Value `v` is a committed input of the hash.** -/
def IsHashValue (v : Nat) : Prop :=
  v = N.msg ∨ v = N.msgInMessage ∨ v = N.w1Words ∨ v = N.muOutWords ∨ (N.wordsOwner? v).isSome

instance (v : Nat) : Decidable (IsHashValue (program := program) v) :=
    by unfold IsHashValue; infer_instance

end Hash

namespace Native

/-- **The roles of domain `A`'s committed cells**: the hint, the challenge bits, `w'`, UseHint's
output bits and signs, and the low and high digits of the values bound to two digits (`z + 130993`,
the UseHint offset and slack). -/
inductive ACell where
  | hint | challenge | w | w1 | nonpositive | zLo | zHi | offsetLo | offsetHi | slackLo | slackHi
  deriving DecidableEq

variable (program : RealizedProgram) [N : MldsaNNames program]

/-- **Domain `A`'s committed cells with their roles**, by name: each digit run's two digits zipped
with their roles. -/
-- The constructors are written in full: as `.hint` they would wait for the type of `++`'s
-- operands, and the elaborator retries each postponed one (3 s).
def aCellRoles : List (Nat × ACell) :=
  [(N.h.val, ACell.hint), (N.challengeC.val, ACell.challenge), (N.signatureW.val, ACell.w),
    (N.hintW1.val, ACell.w1), (N.hintNonpositive.val, ACell.nonpositive)] ++
  (N.zDigits.map RealizedProgram.Id.val).zip [ACell.zLo, ACell.zHi] ++
  (N.hintOffsetDigits.map RealizedProgram.Id.val).zip [ACell.offsetLo, ACell.offsetHi] ++
  (N.hintSlackDigits.map RealizedProgram.Id.val).zip [ACell.slackLo, ACell.slackHi]

/-- **The role of a committed cell of domain `A`**, if it is one. -/
def aCellOf? (v : Nat) : Option ACell := List.lookup v (aCellRoles program)

end Native

end GordieHowe.MLDSA44
