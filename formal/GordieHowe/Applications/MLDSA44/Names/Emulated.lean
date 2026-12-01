-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.RealizedProgram.Names
public import GordieHowe.Language.RealizedProgram.Embed

public section

/-!
# GordieHowe: the naming schema of an emulated ML-DSA-44 program

The source objects of an emulated ML-DSA-44 program (C++ `lib/gordiehowe/examples/mldsa/`) that the
emulated frontend's hand-written proofs read, one field each, named by the object's source path
and typed by its kind (`GordieHowe.RealizedProgram.Id`). The compiler fills it for every emulated
program (`Names.lean` beside the generated program), finding each object by its source path, and
emits the facts the frontends read at the fields.

Objects of the native program that the emulated program holds as domain `H` are read through the
native program's schema (`GordieHowe.MLDSA44.MldsaNNames`) at `MldsaEmbed.nat` and the renaming;
the fields here are the emulated program's own positions. Shared expressions, index maps and
constants have no source name; each field's origin rule is in the emitter contract.
-/

namespace GordieHowe.MLDSA44.Emulated

open RealizedProgram

/-- **The naming schema of an emulated ML-DSA-44 program**: the positions of the source
objects the emulated frontend reads, present in every profile (V1 and V2). -/
class MldsaENames (program : RealizedProgram) where
  /-- `key.a`. -/
  keyA : ValueId
  /-- `key.t1`. -/
  keyT1 : ValueId
  /-- `z`. -/
  z : ValueId
  /-- `h`. -/
  h : ValueId
  /-- `challenge.c`. -/
  challengeC : ValueId
  /-- `signature.w`. -/
  signatureW : ValueId
  /-- `norm.z.offset`. -/
  normZOffset : ValueId
  /-- `hint.w1`. -/
  hintW1 : ValueId
  /-- `hint.nonpositive`. -/
  hintNonpositive : ValueId
  /-- `hint.offset`. -/
  hintOffset : ValueId
  /-- `hint.slack`. -/
  hintSlack : ValueId
  /-- `tr`. -/
  tr : ValueId
  /-- `msg`. -/
  msg : ValueId
  /-- `msg.in_message`. -/
  msgInMessage : ValueId
  /-- `h2c.sample.select.j`. -/
  selectJ : ValueId
  /-- `h2c.sample.select.threshold`. -/
  selectThreshold : ValueId
  /-- `h2c.sample.mem.read_value`. -/
  memReadValue : ValueId
  /-- `h2c.sample.mem.read_origin`. -/
  memReadOrigin : ValueId
  /-- `h2c.sample.mem.c_enc`. -/
  memCEnc : ValueId
  /-- `h2c.sample.mem.final_origin`. -/
  memFinalOrigin : ValueId
  /-- `h2c.sample.mem.unit`. -/
  memUnit : ValueId
  /-- `h2c.sample.mem.origin`. -/
  memOrigin : ValueId
  /-- A constant (`constBits43`, export name `const0`; origin in the contract). -/
  constBits43 : ConstId
  /-- A constant (`constOnes1024`, export name `const1`; origin in the contract). -/
  constOnes1024 : ConstId
  /-- A constant (`constBits0`, export name `const2`; origin in the contract). -/
  constBits0 : ConstId
  /-- A constant (`constOne`, export name `const3`; origin in the contract). -/
  constOne : ConstId
  /-- A constant (`constNegQ`, export name `const4`; origin in the contract). -/
  constNegQ : ConstId
  /-- A constant (`constZeros1024`, export name `const5`; origin in the contract). -/
  constZeros1024 : ConstId
  /-- A constant (`constGamma2Minus1`, export name `const6`; origin in the contract). -/
  constGamma2Minus1 : ConstId
  /-- The digits of `range.signature.w` (`range.signature.w.d0`, `range.signature.w.d1`, ...), in
      order; the number of digits is the program's (it differs by profile), so a proof reads the
      list's length from the instance. -/
  signatureWDigits : List ValueId
  /-- The digits of `range.norm.z` (`range.norm.z.d0`, `range.norm.z.d1`, ...), in order; the number
      of digits is the program's (it differs by profile), so a proof reads the list's length from
      the instance. -/
  zDigits : List ValueId
  /-- The digits of `range.hint.offset` (`range.hint.offset.d0`, `range.hint.offset.d1`, ...), in
      order; the number of digits is the program's (it differs by profile), so a proof reads the
      list's length from the instance. -/
  hintOffsetDigits : List ValueId
  /-- The digits of `range.hint.slack` (`range.hint.slack.d0`, `range.hint.slack.d1`, ...), in
      order; the number of digits is the program's (it differs by profile), so a proof reads the
      list's length from the instance. -/
  hintSlackDigits : List ValueId
  /-- The digits of `range.signature.w` (`range.signature.w.d0`, `range.signature.w.d1`, ...), the
      digits of `range.norm.z` (`range.norm.z.d0`, `range.norm.z.d1`, ...), the digits of
      `range.hint.offset` (`range.hint.offset.d0`, `range.hint.offset.d1`, ...), the digits of
      `range.hint.slack` (`range.hint.slack.d0`, `range.hint.slack.d1`, ...), in order; the number
      of digits is the program's (it differs by profile), so a proof reads the list's length from
      the instance. -/
  digitValues : List ValueId
  /-- `[h, challenge.c, hint.w1, hint.nonpositive]`. -/
  aFixedCells : List ValueId
  /-- `[z, signature.w, hint.offset, hint.slack]`. -/
  boundValues : List ValueId
  /-- `[key.a, key.t1, tr, z, signature.w, hint.offset, hint.slack]`. -/
  nonCommittedSourceValues : List ValueId
  /-- `[key.a, key.t1]`. -/
  statementRangeValues : List ValueId
  /-- `hint.w1_bound`. -/
  hintW1Bound : PredId
  /-- `hint.decompose`. -/
  hintDecompose : PredId
  /-- `hint.interval`. -/
  hintInterval : PredId
  /-- `mac.A`. -/
  macA : PredId
  /-- `signature.relation`, the realization's equality form (the program has two predicates of this
      name). -/
  signatureRelationEqual : PredId
  /-- `range.norm.z.top`. -/
  rangeNormZTop : PredId
  /-- `h.boolean`. -/
  hBoolean : PredId
  /-- `challenge.c.boolean`. -/
  challengeCBoolean : PredId
  /-- `hint.w1.boolean`. -/
  hintW1Boolean : PredId
  /-- `hint.nonpositive.boolean`. -/
  hintNonpositiveBoolean : PredId
  /-- `signature.w`. -/
  signatureWRange : PredId
  /-- `norm.z`. -/
  normZ : PredId
  /-- `hint.offset`. -/
  hintOffsetRange : PredId
  /-- `hint.slack`. -/
  hintSlackRange : PredId
  /-- `hint_weight.weight`. -/
  hintWeight : PredId
  /-- `signature.relation.q`. -/
  signatureRelationQ : PredId
  /-- `signature.relation`, the source predicate (mod `q`; the program has two predicates of this
      name). -/
  signatureRelationSource : PredId
  /-- `mac.equal`. -/
  macEqual : PredId
  /-- [hint.w1_bound, hint.decompose, hint.interval, h.boolean, challenge.c.boolean,
      hint.w1.boolean, hint.nonpositive.boolean, signature.w, norm.z, hint.offset, hint.slack,
      hint_weight.weight, signature.relation] -/
  algebraPreds : List PredId
  /-- The realization's predicates, by role: `.realization _`, or `.type v` with `v` not a source
      value, in program order. -/
  realizationPreds : List PredId
  /-- `[h.boolean, challenge.c.boolean, hint.w1.boolean, hint.nonpositive.boolean]`. -/
  booleanPreds : List PredId
  /-- The run `h2c.mu.blocks.r0 .. h2c.sample.mem.fresh`. -/
  heldPreds : IdRange .pred
  /-- The shared expression `hint.interval.shape.right.first.shared.second.shared.first`. -/
  useHintHS : ExprId
  /-- The shared expression `hint.decompose.shape.left.first.shared.first.first.second.first.first.first.first.second.first`. -/
  useHintHMinusHS : ExprId
  /-- The shared expression `hint.interval.shape.right.first.shared.first.second`. -/
  useHintIsZero : ExprId
  /-- The shared expression `hint.interval.shape.right.first.shared.second`. -/
  useHintIsTop : ExprId
  /-- The shared expression `hint.interval.shape.right.first`. -/
  useHintEndpoint : ExprId
  /-- The shared expression `hint.decompose.shape.left.first`. -/
  decomposeResidual : ExprId
  /-- The shared expression `mac.equal.shape.right`. -/
  macEqualRight : ExprId
  /-- The shared expression `signature.relation.shape.left.first.second.first.first`. -/
  challengeSupport : ExprId
  /-- The shared expression `signature.relation.shape.left.second.first.first`. -/
  challengeSign : ExprId
  /-- The shared expression `mac.equal.shape.left`. -/
  macEqualLeft : ExprId
  /-- The index map read in `hint.w1_bound body; hint.interval.shape.right.first.shared.*`. -/
  constBitsBroadcastIdx : IndexMap
  /-- The index map read in `hint.decompose and hint.interval bodies`. -/
  constBroadcastIdx : IndexMap
  /-- The index map read in `mac.equal.shape.right`. -/
  macEqualRightIdx : IndexMap
  /-- The index map read in `signature.relation.shape.left.first.second.first.first`. -/
  challengeSupportIdx : IndexMap
  /-- The index map read in `signature.relation.shape.left.second.first.first`. -/
  challengeSignIdx : IndexMap
  /-- `h2c.sample.select.delta`. -/
  sampleSelectDelta : ChalId
  /-- `h2c.sample.mem.delta`. -/
  sampleMemDelta : ChalId
  /-- `[h2c.sample.select.delta, h2c.sample.mem.delta]`. -/
  sourceChallenges : List ChalId
  /-- The number of challenges.length. -/
  challengeCount : Nat
  /-- The length of `predicates`. -/
  predicateCount : Nat
  /-- The number of exprs.length. -/
  exprCount : Nat
  /-- The number of phases. -/
  phaseCount : Nat
  /-- `A`. -/
  domainA : DomainId
  /-- `H`. -/
  domainH : DomainId
  /-- `Goldilocks^2`. -/
  fieldA : FieldId
  /-- `GF(2^128)`. -/
  fieldH : FieldId
  /-- `embedding_native.H`. -/
  nativeEmbedding : EmbedData
  /-- The range bound of `hint.offset` and `hint.slack` (the `N` of both lookups' `.range N`). -/
  offsetBound : ℕ
  /-- The base of `signature.w`'s digits (the `b` of its bound expression `d_0 + b d_1 + …`). -/
  signatureWBase : ℕ
  /-- The base of `z`'s digits (the `b` of its bound expression `d_0 + b d_1 + …`). -/
  zBase : ℕ
  /-- The base of `hint.offset`'s digits (the `b` of its bound expression `d_0 + b d_1 + …`). -/
  hintOffsetBase : ℕ
  /-- The base of `hint.slack`'s digits (the `b` of its bound expression `d_0 + b d_1 + …`). -/
  hintSlackBase : ℕ

/-- **The names of the V1 MAC realization**: the objects of an emulated program at the V1
profiles that the V2 profiles do not have. -/
class MldsaENamesV1 (program : RealizedProgram) extends MldsaENames program where
  /-- `mac.blind`. -/
  macBlind : ValueId
  /-- `mac.blind.boolean`. -/
  macBlindBoolean : PredId
  /-- `mac.low`. -/
  macLow : PredId
  /-- `mac.high`. -/
  macHigh : PredId
  /-- `mac.nowrap`. -/
  macNowrap : PredId
  /-- `mac`. -/
  mac : PredId

/-- **The names of SampleInBall's second draw**: the redraws of an emulated program that draws
SampleInBall's two challenges twice (the V2 profile); the frontend reads the copies through the
native program. -/
class MldsaESecondDrawNames (program : RealizedProgram) extends MldsaENames program where
  /-- `h2c.sample.select#2.delta`, the redraw of `sampleSelectDelta`. -/
  sampleSelectDeltaCopy : ChalId
  /-- `h2c.sample.mem#2.delta`, the redraw of `sampleMemDelta`. -/
  sampleMemDeltaCopy : ChalId

end GordieHowe.MLDSA44.Emulated
