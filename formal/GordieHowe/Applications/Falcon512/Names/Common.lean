-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Keccak.Names
public import GordieHowe.Language.Library.Select
public import GordieHowe.Applications.Keccak.Frontend.Rounds

@[expose] public section

/-!
# GordieHowe: the naming schema every Falcon-512 proof-of-possession program shares

The source objects a Falcon-512 proof-of-possession program (C++
`lib/gordiehowe/examples/falcon/falcon_names.h`) has whatever its domain `A`: the counts, domains
and fields, the hash `h2p.shake` (its buffer, views and Keccak rounds), the selection `h2p.select`,
the crossing `crossing.c_A` and the statement `statement.hhat`, one field each, named by the
object's source path and typed by its kind (`GordieHowe.RealizedProgram.Id`). The compiler fills it
for every program (`Names.lean` beside the generated program). The native and emulated schemas
extend it (`FalconNNames`, `FalconENames`); the hash, selection and crossing classes take it.

Definitions over the names (no numerals): the round table of `h2p.shake` (`roundPred`, `outVal`,
`wordsVal`, `linRef`, `colRef`, `roundSrc`; the round constants' values are
`Keccak.KeccakTableNames.rcLeaf`), the stream's views (`viewVal`), the round
owning a words value (`wordsOwner?`), the hash's committed inputs (`IsHashValue`) and the
selection's shape (`selShape`).

The trace has eleven Keccak-f permutations: permutation `0` absorbs the padded block, permutations
`1 … 10` are the ten squeezes.
-/

namespace GordieHowe.Falcon512

open RealizedProgram

/-- **The names of the program-wide objects**: the counts, the domains and their fields, the hash's
predicate run, the source challenges and the predicate lists by role (`FalconHNames`'s
component). -/
structure FalconProgramNames where
  /-- Domain `H`. -/
  domainH : DomainId
  /-- Domain `A`. -/
  domainA : DomainId
  /-- Domain `H`'s field. -/
  fieldH : FieldId
  /-- Domain `A`'s field. -/
  fieldA : FieldId
  /-- The number of predicates. -/
  predicateCount : Nat
  /-- The number of shared expressions. -/
  exprCount : Nat
  /-- The number of challenges. -/
  challengeCount : Nat
  /-- The number of phases. -/
  phaseCount : Nat
  /-- The hash's predicates, `h2p.shake.blocks.r0 … h2p.shake.squeeze.r239`. -/
  hashPreds : IdRange .pred
  /-- The source program's challenges. -/
  sourceChallenges : List ChalId
  /-- The realization's predicates, by role: `.realization _`, or `.type v` with `v` not a source
  value, in program order. -/
  realizationPreds : List PredId
  /-- Domain `A`'s source predicates. -/
  aSourcePreds : List PredId
  /-- The predicates of a second draw (`h2p.select#2.route`), if any. -/
  secondDrawPreds : List PredId

/-- **The names of the hash `h2p.shake`**: its inputs, state and views, its buffer's shared
expressions, the round families and the views' index maps; the Keccak table and the padding gadget
as parents (`FalconHNames`'s component). -/
structure FalconHashNames extends Keccak.KeccakTableNames, Keccak.ShakePaddingNames where
  /-- `nonce`. -/
  nonce : ValueId
  /-- `message`. -/
  message : ValueId
  /-- `message.in_message`, the in-message flags. -/
  messageInMessage : ValueId
  /-- `h2p.shake.state.words`. -/
  shakeStateWords : ValueId
  /-- `h2p.shake.state`. -/
  shakeState : ValueId
  /-- `h2p.shake.blocks.r23.value`, the absorb's last output. -/
  absorbLastOutput : ValueId
  /-- The views the stream reads: `h2p.shake.state`, `h2p.shake.out.p1 … p10`. -/
  streamViews : List ValueId
  /-- The buffer's input, `h2p.shake.padding.suffix.shape.left.second.first.shared.first.first
  .first.first.shared.first`. -/
  bufferInput : ExprId
  /-- The buffer, `h2p.shake.padding.suffix.shape.left.second.first.shared.first.first.first
  .first`. -/
  buffer : ExprId
  /-- The absorbed block, `h2p.shake.blocks.r0.shape.left.second.first.first.shared.first.first
  .first`. -/
  absorbed : ExprId
  /-- The padded block's view, `h2p.shake.padding.output.shape.left.second.second.first`. -/
  absorbOutView : ExprId
  /-- The first squeeze's input, `h2p.shake.squeeze.r0.shape.left.second.first.first.shared.first
  .first.first`. -/
  squeezeInput : ExprId
  /-- The absorb's zeros, `const0`'s reading in `h2p.shake.blocks.r0`. -/
  zeros512 : ConstId
  /-- The absorb's rounds `h2p.shake.blocks.r{t}`. -/
  absorbRoundPreds : IdFamily .pred
  /-- The squeezes' rounds `h2p.shake.squeeze.r{24 p + t}`, row `p` the squeeze. -/
  squeezeRoundPreds : IdGrid .pred
  /-- The absorb's round outputs `….value`. -/
  absorbRoundOutputs : IdFamily .value
  /-- The squeezes' round outputs `….value`. -/
  squeezeRoundOutputs : IdGrid .value
  /-- The absorb's round words `….value.words`. -/
  absorbRoundWords : IdFamily .value
  /-- The squeezes' round words `….value.words`. -/
  squeezeRoundWords : IdGrid .value
  /-- The absorb's rounds' linear parts `<round>.linear`. -/
  absorbRoundLinear : IdFamily .expr
  /-- The squeezes' rounds' linear parts `<round>.linear`. -/
  squeezeRoundLinear : IdGrid .expr
  /-- The absorb's rounds' `θ` column sums `<round>.columns`. -/
  absorbRoundColSums : IdFamily .expr
  /-- The squeezes' rounds' `θ` column sums `<round>.columns`. -/
  squeezeRoundColSums : IdGrid .expr
  /-- The bit view of the output blocks `h2p.shake.out.p1 … p9`. -/
  outViewIdx : IndexMap
  /-- The bit view of the last output block `h2p.shake.out.p10`. -/
  lastOutViewIdx : IndexMap

/-- **The names of the selection `h2p.select`** (`FalconHNames`'s component). -/
structure FalconSelectNames where
  /-- `h2p.select.raw.words`. -/
  selectRawWords : ValueId
  /-- `h2p.select.raw`, the selected words' bits. -/
  selectRaw : ValueId
  /-- `h2p.select.count`. -/
  selectCount : ValueId
  /-- `h2p.select.full`. -/
  selectFull : ValueId
  /-- The value `h2p.select.delta`. -/
  selectDeltaValue : ValueId
  /-- `h2p.select.start`. -/
  selectStart : PredId
  /-- `h2p.select.step`. -/
  selectStep : PredId
  /-- `h2p.select.done`. -/
  selectDone : PredId
  /-- `h2p.select.route`. -/
  selectRoute : PredId
  /-- `[h2p.select.start, h2p.select.step, h2p.select.done, h2p.select.route]`. -/
  selectPreds : List PredId
  /-- The stream, `h2p.select.route.shape.left.first.first.first.shared.first.first.first.shared
  .argument.0`. -/
  selectStream : ExprId
  /-- The comparisons, `h2p.select.route.shape.left.first.first.first.shared.first.first.first`. -/
  selectLt : ExprId
  /-- The acceptance bits, `h2p.select.route.shape.left.first.first.first`. -/
  selectAcc : ExprId
  /-- The bits of the cutoff `61445`. -/
  selectCutoffBits : ConstId
  /-- The ones of the route. -/
  selectOnes : ConstId
  /-- The generator `g`. -/
  selectG : ConstId
  /-- The zeros of `h2p.select.step`. -/
  selectZerosStep : ConstId
  /-- `g^512`. -/
  selectGN : ConstId
  /-- The zeros of `h2p.select.done`. -/
  selectZerosDone : ConstId
  /-- The basis `e_u`. -/
  selectBasis : ConstId
  /-- The labels `g^j`. -/
  selectLabels : ConstId
  /-- The constant `1` at the selection's reading. -/
  selectOne : ConstId
  /-- The constant `0` at the selection's reading. -/
  selectZero : ConstId
  /-- The challenge `h2p.select.delta`. -/
  selectDelta : ChalId
  /-- The bit view of `h2p.select.raw`. -/
  selectRawViewIdx : IndexMap
  /-- The head of `selectStream`. -/
  selectStreamIdx : IndexMap
  /-- The cutoff's map, read in `selectLt`. -/
  selectCutoffIdx : IndexMap
  /-- The basis's map, read in the body of `h2p.select.route`. -/
  selectBasisIdx : IndexMap

/-- **The names of the crossing, the signature's source objects and the statement**
(`FalconHNames`'s component). -/
structure FalconCrossNames where
  /-- `crossing.c_A`, the sample bits in domain `A`. -/
  crossingCA : ValueId
  /-- `s2`, the signature polynomial. -/
  s2 : ValueId
  /-- `signature.s1`. -/
  signatureS1 : ValueId
  /-- `statement.hhat`, the key's transform. -/
  statementHhat : ValueId
  /-- `mac.equal`. -/
  macEqual : PredId
  /-- `crossing.c_A.boolean`. -/
  crossingCABoolean : PredId
  /-- `signature.equation`'s source predicate. -/
  signatureEquationSource : PredId
  /-- `signature.equation`'s realized predicate. -/
  signatureEquationRealized : PredId

/-- **The naming schema every Falcon-512 proof-of-possession program has**: the program-wide
objects, the hash, the selection, the crossing and the statement, bundled by component. The native
and emulated schemas extend it; the classes of the hash, the selection and the crossing take it. -/
class FalconHNames (program : RealizedProgram) extends FalconProgramNames, FalconHashNames,
    FalconSelectNames, FalconCrossNames

namespace FalconHNames

variable {program : RealizedProgram} (N : FalconHNames program)

/-! ## The round table of `h2p.shake` -/

/-- **The predicate of round `t` of permutation `p`**: the absorb's round `t` (`absorbRoundPreds`)
for `p = 0`, else round `t` of squeeze `p − 1` (`squeezeRoundPreds`). -/
def roundPred (p : Fin 11) (t : Fin 24) : Nat :=
  Keccak.roundId N.absorbRoundPreds N.squeezeRoundPreds p t

/-- **The output value of round `t` of permutation `p`** (`….value`). -/
def outVal (p t : Nat) : Nat :=
  Keccak.roundId N.absorbRoundOutputs N.squeezeRoundOutputs p t

/-- **The committed words of round `t`'s output** (`….value.words`). -/
def wordsVal (p t : Nat) : Nat :=
  Keccak.roundId N.absorbRoundWords N.squeezeRoundWords p t

/-- **The shared expression of round `t`'s linear part** (`<round>.linear`). -/
def linRef (p : Fin 11) (t : Fin 24) : Nat :=
  Keccak.roundId N.absorbRoundLinear N.squeezeRoundLinear p t

/-- **The shared expression of round `t`'s `θ` column sums** (`<round>.columns`). -/
def colRef (p : Fin 11) (t : Fin 24) : Nat :=
  Keccak.roundId N.absorbRoundColSums N.squeezeRoundColSums p t

/-- **State `t` of permutation `p`**: the input of round `t` (`t < 24`), the output of round
`t − 1` (`t ≥ 1`). The absorb reads the absorbed block (`absorbed`), the first squeeze its input
(`squeezeInput`), every other squeeze the previous permutation's output. -/
def roundSrc (p : Fin 11) (t : Fin 25) : StateSrc :=
  if (t : Nat) = 0 then
    (if (p : Nat) = 0 then .ref N.absorbed else if (p : Nat) = 1 then .ref N.squeezeInput
      else .leaf (N.outVal (p - 1) 23))
  else .leaf (N.outVal p (t - 1))

/-- **The view the stream reads its samples' block `k` from** (`streamViews`):
`h2p.shake.state` for the first block, the output views `h2p.shake.out.p1 … p10` for the
others. -/
def viewVal (k : Nat) : Nat :=
  (N.streamViews.map Id.val).getD k 0

/-- **The round whose committed words are value `v`**, the first such. -/
def wordsOwner? (v : Nat) : Option (Fin 11 × Fin 24) :=
  Keccak.roundOwner? N.absorbRoundWords N.squeezeRoundWords 11 24 v

/-- **An owned value is its owner's words.** -/
theorem wordsVal_of_wordsOwner? {v : Nat} {p : Fin 11} {t : Fin 24}
    (h : N.wordsOwner? v = some (p, t)) : N.wordsVal p t = v :=
  Keccak.roundId_of_roundOwner? h

/-! ## The selection -/

/-- **The selection's shape** (`SelectShape`): domain `H`, the counter, the completion flags, `δ`,
the selected words' bits, the stream, the comparisons, the acceptance bits and the selection's
constants. -/
abbrev selShape : SelectShape :=
  ⟨N.domainH, N.selectCount, N.selectFull, N.selectDeltaValue, N.selectRaw, N.selectStream,
    N.selectLt, N.selectAcc, N.selectOne, N.selectZero, N.selectZerosStep, N.selectZerosDone,
    N.selectOnes, N.selectG, N.selectGN, N.selectBasis, N.selectLabels, N.selectCutoffBits⟩

end FalconHNames

section Hash

variable {program : RealizedProgram} [N : FalconHNames program]

/-- **Value `v` is a committed input of the hash**: the nonce, the message, its flags, the
squeezed state's words or a round's words. -/
def IsHashValue (v : Nat) : Prop :=
  v = N.nonce ∨ v = N.message ∨ v = N.messageInMessage ∨ v = N.shakeStateWords ∨
    (N.wordsOwner? v).isSome

instance (v : Nat) : Decidable (IsHashValue (program := program) v) :=
  by unfold IsHashValue; infer_instance

end Hash

/-- **The selection's committed cells**: the selected words, the counter and the completion
flags. -/
def SelCells (program : RealizedProgram) [N : FalconHNames program] : List Nat :=
  [(N.selectRawWords : Nat), N.selectCount, N.selectFull]

end GordieHowe.Falcon512
