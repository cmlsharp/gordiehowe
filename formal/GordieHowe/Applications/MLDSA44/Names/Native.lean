-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.RealizedProgram.Names
public import GordieHowe.Applications.Keccak.Names

public section

/-!
# GordieHowe: the naming schema of a native ML-DSA-44 program

The source objects of a native ML-DSA-44 program (C++
`lib/gordiehowe/examples/mldsa/mldsa_native.h`)
that the native frontend's hand-written proofs read, one field each, named by the object's source
path and typed by its kind (`GordieHowe.RealizedProgram.Id`). The compiler fills it for every native
program (`Names.lean` beside the generated program), finding each object by its source path, and
emits the facts the frontends read at the fields. The Keccak rounds are families (`IdFamily`,
`IdGrid`), regular in their identifiers; the emitted instance states their regularity. Shared
expressions, index maps and constants have no source name; each field's origin rule is in the
emitter contract.
-/

namespace GordieHowe.MLDSA44

open RealizedProgram

/-- **The names of the program-wide objects: the counts, domains and fields, the predicate runs, the
    source challenges and the typed value lists of domain `H`** (`MldsaNNames`'s component). -/
structure MldsaNProgramNames where
  /-- `[msg, msg.in_message]`. -/
  hTypedMuValues : List ValueId
  /-- `[z, h, msg, msg.in_message, h2c.c_tilde.out]`. -/
  extractorReads : List ValueId
  /-- `[msg, msg.in_message, h2c.c_tilde.out]`. -/
  extractorHReads : List ValueId
  /-- The run `signature.relation` to the last predicate before domain `H`'s run. -/
  aPredRange : IdRange .pred
  /-- The run `h2c.mu.blocks.r0 .. h2c.mu.padding.output`. -/
  muPreds : IdRange .pred
  /-- The run `h2c.mu.blocks.r0 .. h2c.sib.r47`. -/
  hashPreds : IdRange .pred
  /-- The length of `predicates`. -/
  predicateCount : Nat
  /-- The length of `exprs`. -/
  exprCount : Nat
  /-- The number of phases. -/
  phaseCount : Nat
  /-- The length of `challenges`. -/
  challengeCount : Nat
  /-- `A`. -/
  domainA : DomainId
  /-- `H`. -/
  domainH : DomainId
  /-- `F_q^6`. -/
  fieldA : FieldId
  /-- `GF(2^128)`. -/
  fieldH : FieldId

/-- **The names of domain `A`'s algebra: the statement, the signature's values, UseHint, the norms
    and the crossing's operands** (`MldsaNNames`'s component). -/
structure MldsaNAlgebraNames where
  /-- `key.a_hat`. -/
  keyAHat : ValueId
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
  /-- `range.norm.z.h0`. -/
  rangeNormZH0 : ValueId
  /-- `range.norm.z.h1`. -/
  rangeNormZH1 : ValueId
  /-- `range.static:A.512`. -/
  rangeStaticA512 : ValueId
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
  /-- A constant (`constZeros1024`, export name `const0`; origin in the contract). -/
  constZeros1024 : ConstId
  /-- A constant (`constBits43`, export name `const1`; origin in the contract). -/
  constBits43 : ConstId
  /-- A constant (`constOnes1024`, export name `const2`; origin in the contract). -/
  constOnes1024 : ConstId
  /-- A constant (`constBits0`, export name `const3`; origin in the contract). -/
  constBits0 : ConstId
  /-- A constant (`constOne`, export name `const4`; origin in the contract). -/
  constOne : ConstId
  /-- A constant (`constGamma2Minus1`, export name `const5`; origin in the contract). -/
  constGamma2Minus1 : ConstId
  /-- A constant (`constOneH`, export name `const6`; origin in the contract). -/
  constOneH : ConstId
  /-- A constant (`zeroH`, export name `const35`; origin in the contract). -/
  zeroH : ConstId
  /-- A constant (`gf16Basis`, export name `const36`; origin in the contract). -/
  gf16Basis : ConstId
  /-- `h`, `challenge.c`, `signature.w`, `hint.w1`, `hint.nonpositive`, the digits of `range.norm.z`
      (`range.norm.z.d0`, `range.norm.z.d1`, ...), the digits of `range.hint.offset`
      (`range.hint.offset.d0`, `range.hint.offset.d1`, ...), the digits of `range.hint.slack`
      (`range.hint.slack.d0`, `range.hint.slack.d1`, ...), in order; the number of digits is the
      program's (it differs by profile), so a proof reads the list's length from the instance. -/
  aCells : List ValueId
  /-- `[z, hint.offset, hint.slack]`. -/
  aBoundValues : List ValueId
  /-- `[key.a_hat, key.t1, tr, z, hint.offset, hint.slack]`. -/
  nonCommittedSourceValues : List ValueId
  /-- [z, h, challenge.c, signature.w, hint.w1, hint.nonpositive, hint.offset, hint.slack] -/
  aWitnessRoleValues : List ValueId
  /-- `signature.relation`. -/
  signatureRelation : PredId
  /-- `hint.w1_bound`. -/
  hintW1Bound : PredId
  /-- `hint.decompose`. -/
  hintDecompose : PredId
  /-- `hint.interval`. -/
  hintInterval : PredId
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
  /-- `norm.z`. -/
  normZ : PredId
  /-- `hint.offset`. -/
  hintOffsetRange : PredId
  /-- `hint.slack`. -/
  hintSlackRange : PredId
  /-- `hint_weight.weight`. -/
  hintWeight : PredId
  /-- `[h.boolean, challenge.c.boolean, hint.w1.boolean, hint.nonpositive.boolean]`. -/
  booleanPreds : List PredId
  /-- [signature.relation, hint.w1_bound, hint.decompose, hint.interval, h.boolean,
      challenge.c.boolean, hint.w1.boolean, hint.nonpositive.boolean, norm.z, hint.offset,
      hint.slack, hint_weight.weight] -/
  aSourcePreds : List PredId
  /-- [hint.w1_bound, hint.decompose, hint.interval, h.boolean, challenge.c.boolean,
      hint.w1.boolean, hint.nonpositive.boolean, norm.z, hint.offset, hint.slack,
      hint_weight.weight] -/
  aGadgetSourcePreds : List PredId
  /-- The shared expression `signature.relation.shape.left.first.second.first.first`. -/
  challengeSupport : ExprId
  /-- The shared expression `signature.relation.shape.left.second.first.first`. -/
  challengeSign : ExprId
  /-- The shared expression `hint.interval.shape.right.first.shared.second.shared.first`. -/
  useHintHS : ExprId
  /-- The shared expression
      `hint.decompose.shape.left.first.first.second.first.first.first.first.second.first`. -/
  useHintHMinusHS : ExprId
  /-- The shared expression `hint.interval.shape.right.first.shared.first.second`. -/
  useHintIsZero : ExprId
  /-- The shared expression `hint.interval.shape.right.first.shared.second`. -/
  useHintIsTop : ExprId
  /-- The shared expression `hint.interval.shape.right.first`. -/
  useHintEndpoint : ExprId
  /-- The index map read in `signature.relation.shape.left.first.second.first.first`. -/
  challengeSupportIdx : IndexMap
  /-- The index map read in `signature.relation.shape.left.second.first.first`. -/
  challengeSignIdx : IndexMap
  /-- The index map read in `body of hint.w1_bound; hint.interval.shape.right.first.shared.first.second; hint.interval.shape.right.first.shared.second`. -/
  constBitsBroadcastIdx : IndexMap
  /-- The index map read in `body of hint.interval`. -/
  constBroadcastIdx : IndexMap

/-- **The names of domain `H`'s hashes: `μ`, `c̃'` and the SampleInBall stream (the Keccak rounds,
    the padding, the views)** (`MldsaNNames`'s component). -/
structure MldsaNHashNames extends Keccak.KeccakTableNames where
  /-- `tr`. -/
  tr : ValueId
  /-- `msg`. -/
  msg : ValueId
  /-- `msg.in_message`. -/
  msgInMessage : ValueId
  /-- `w1.words`. -/
  w1Words : ValueId
  /-- `w1`. -/
  w1 : ValueId
  /-- `h2c.mu.blocks.r23.value`. -/
  muBlocksR23Value : ValueId
  /-- `h2c.mu.out.words`. -/
  muOutWords : ValueId
  /-- `h2c.mu.out`. -/
  muOut : ValueId
  /-- `h2c.c_tilde.r167.value.words`. -/
  cTildeR167ValueWords : ValueId
  /-- `h2c.c_tilde.r167.value`. -/
  cTildeR167Value : ValueId
  /-- `h2c.c_tilde.out`. -/
  cTildeOut : ValueId
  /-- `h2c.sib.r23.value.words`. -/
  sibR23ValueWords : ValueId
  /-- `h2c.sib.r23.value`. -/
  sibR23Value : ValueId
  /-- `h2c.sib.r47.value.words`. -/
  sibR47ValueWords : ValueId
  /-- `h2c.sib.r47.value`. -/
  sibR47Value : ValueId
  /-- `h2c.sib.out.p0`. -/
  sibOutP0 : ValueId
  /-- `h2c.sib.out.p1`. -/
  sibOutP1 : ValueId
  /-- A constant (`muPadZeros16`, export name `const8`; origin in the contract). -/
  muPadZeros16 : ConstId
  /-- A constant (`zeros512`, export name `const9`; origin in the contract). -/
  zeros512 : ConstId
  /-- A constant (`muPadMonotoneZeros`, export name `const34`; origin in the contract). -/
  muPadMonotoneZeros : ConstId
  /-- A constant (`muPadSuffix`, export name `const37`; origin in the contract). -/
  muPadSuffix : ConstId
  /-- A constant (`muPadZeros136`, export name `const38`; origin in the contract). -/
  muPadZeros136 : ConstId
  /-- A constant (`muPadFinalBit`, export name `const39`; origin in the contract). -/
  muPadFinalBit : ConstId
  /-- A constant (`cTildeInputPad`, export name `const40`; origin in the contract). -/
  cTildeInputPad : ConstId
  /-- A constant (`sibInputPad`, export name `const41`; origin in the contract). -/
  sibInputPad : ConstId
  /-- `[w1.words, h2c.mu.out.words]`. -/
  hashWordRoleValues : List ValueId
  /-- `[const6, const34, const35, const37, const38, const39]`. -/
  muPadConsts : List ValueId
  /-- `[const8, const9, const40, const41]`. -/
  hashInputConsts : List ValueId
  /-- [h2c.c_tilde.out, h2c.c_tilde.r167.value, h2c.sib.out.p0, h2c.sib.r23.value, h2c.sib.out.p1,
      h2c.sib.r47.value] -/
  hashOutputViews : List ValueId
  /-- `h2c.mu.padding.monotone`. -/
  muPadMonotonePred : PredId
  /-- `h2c.mu.padding.max`. -/
  muPadMaxPred : PredId
  /-- `h2c.mu.padding.min`. -/
  muPadMinPred : PredId
  /-- `h2c.mu.padding.suffix`. -/
  muPadSuffixPred : PredId
  /-- `h2c.mu.padding.zeros`. -/
  muPadZerosPred : PredId
  /-- `h2c.mu.padding.output`. -/
  muPadOutputPred : PredId
  /-- [h2c.mu.padding.monotone, h2c.mu.padding.max, h2c.mu.padding.min, h2c.mu.padding.suffix,
      h2c.mu.padding.zeros, h2c.mu.padding.output] -/
  muPadPreds : List PredId
  /-- [h2c.mu.padding.monotone, h2c.mu.padding.max, h2c.mu.padding.min, h2c.mu.padding.suffix,
      h2c.mu.padding.zeros] -/
  muPadPredsNoOutput : List PredId
  /-- The shared expression
      `h2c.mu.padding.suffix.shape.left.second.first.shared.first.first.first.first`. -/
  muBuffer : ExprId
  /-- The shared expression
      `h2c.mu.blocks.r0.shape.left.second.first.first.shared.first.first.first`. -/
  muAbsorbed : ExprId
  /-- The shared expression `h2c.mu.padding.suffix.shape.left.first.first`. -/
  muPadShiftedFlags : ExprId
  /-- The shared expression `h2c.mu.padding.suffix.shape.left.second.first`. -/
  muPadPackedBytes : ExprId
  /-- The shared expression `h2c.mu.padding.output.shape.left.first.first.shared.first.first`. -/
  muPadSelectorPair : ExprId
  /-- The shared expression `h2c.mu.padding.output.shape.left.first.first`. -/
  muPadSelector : ExprId
  /-- The shared expression `h2c.mu.padding.output.shape.left.second.second.first`. -/
  muOutView : ExprId
  /-- The shared expression `h2c.c_tilde.r0.shape.left.second.first.first.shared.first.first.first.shared.first.first.first.first`. -/
  cTildeInput : ExprId
  /-- The shared expression `h2c.c_tilde.r0.shape.left.second.first.first.shared.first.first.first`.
      -/
  cTildeAbsorbed0 : ExprId
  /-- The shared expression `h2c.sib.r0.shape.left.second.first.first.shared.first.first.first`. -/
  sibAbsorbed : ExprId
  /-- The shared expression `h2c.sib.r24.shape.left.second.first.first.shared.first.first.first`. -/
  sibSqueezeInput : ExprId
  /-- the absorbed blocks of `c̃'`'s permutations 2 ... 7 (`*.shape.absorbed`) -/
  cTildeAbsorbed : IdFamily .expr
  /-- the 24 rounds of `μ`'s permutation (`h2c.mu.blocks.r0` ...) -/
  muRoundPreds : IdFamily .pred
  /-- the rounds of `c̃'`'s and SampleInBall's 9 permutations, row = permutation (`h2c.c_tilde.r0`
      ...) -/
  coreRoundPreds : IdGrid .pred
  /-- the round outputs of `μ`'s permutation (`*.shape.output`) -/
  muRoundOutputs : IdFamily .value
  /-- the round outputs of `c̃'`'s 7 permutations -/
  cTildeRoundOutputs : IdGrid .value
  /-- the round outputs of SampleInBall's 2 permutations -/
  sibRoundOutputs : IdGrid .value
  /-- the linear parts of `μ`'s rounds (`*.shape.linear`) -/
  muRoundLinear : IdFamily .expr
  /-- the linear parts of the other 9 permutations' rounds -/
  coreRoundLinear : IdGrid .expr
  /-- the column sums of `μ`'s rounds (`*.shape.linear`'s `θ` column sums) -/
  muRoundColSums : IdFamily .expr
  /-- the column sums of the other 9 permutations' rounds -/
  coreRoundColSums : IdGrid .expr
  /-- the committed words of `μ`'s round outputs (`h2c.mu.blocks.r{t}.value.words`) -/
  muRoundWords : IdFamily .value
  /-- the committed words of `c̃'`'s round outputs (`h2c.c_tilde.r{s}.value.words`) -/
  cTildeRoundWords : IdGrid .value
  /-- the committed words of SampleInBall's round outputs (`h2c.sib.r{s}.value.words`) -/
  sibRoundWords : IdGrid .value
  /-- The index map read in `kind of value w1`. -/
  w1WordsBitViewIdx : IndexMap
  /-- The index map read in `kind of value h2c.mu.out`. -/
  muOutViewIdx : IndexMap
  /-- The index map read in `kind of value h2c.c_tilde.out`. -/
  cTildeOutViewIdx : IndexMap
  /-- The index map read in `kind of value h2c.sib.out.p0, h2c.sib.out.p1`. -/
  sibOutViewIdx : IndexMap
  /-- The index map read in `body of h2c.mu.padding.output; h2c.mu.padding.suffix.shape.left.second.first.shared.first.first.first.first; h2c.mu.padding.output.shape.left.second.second.first`. -/
  run512Idx : IndexMap
  /-- The index map read in
      `h2c.mu.padding.suffix.shape.left.second.first.shared.first.first.first.first`. -/
  run528Idx : IndexMap
  /-- The index map read in
      `h2c.mu.padding.suffix.shape.left.second.first.shared.first.first.first.first`. -/
  run560Idx : IndexMap
  /-- The index map read in `body of h2c.mu.padding.monotone`. -/
  flagsShiftIdx : IndexMap
  /-- The index map read in `body of
      h2c.mu.padding.monotone; h2c.mu.padding.suffix.shape.left.first.first`. -/
  flagsIdx : IndexMap
  /-- The index map read in `body of h2c.mu.padding.monotone`. -/
  muPadZeros135Idx : IndexMap
  /-- The index map read in `body of h2c.mu.padding.max`. -/
  flag98Idx : IndexMap
  /-- The index map read in `body of h2c.mu.padding.min`. -/
  flag65Idx : IndexMap
  /-- The index map read in `h2c.mu.padding.suffix.shape.left.first.first`. -/
  run136Idx : IndexMap
  /-- The index map read in `h2c.mu.padding.suffix.shape.left.second.first`. -/
  byteBitRepIdx : IndexMap
  /-- The index map read in `body of h2c.mu.padding.zeros`. -/
  byteConstZeroIdx : IndexMap
  /-- The index map read in `h2c.mu.padding.output.shape.left.first.first.shared.first.first`. -/
  run2Idx : IndexMap
  /-- The index map read in `h2c.mu.padding.output.shape.left.first.first`. -/
  entry0Idx : IndexMap
  /-- The index map read in `h2c.mu.padding.output.shape.left.first.first`. -/
  entry1Idx : IndexMap
  /-- The index map read in `body of h2c.mu.padding.output`. -/
  zeros512Idx : IndexMap
  /-- The index map read in `h2c.c_tilde.r0.shape.left.second.first.first.shared.first.first.first.shared.first.first.first.first`. -/
  w1RunIdx : IndexMap
  /-- The index map read in `h2c.c_tilde.r0.shape.left.second.first.first.shared.first.first.first.shared.first.first.first.first`. -/
  cTildePaddedIdx : IndexMap
  /-- The index map read in `h2c.c_tilde.r0.shape.left.second.first.first.shared.first.first.first.shared.first.first.first.first.shared.first.first`. -/
  cTildeMessageIdx : IndexMap
  /-- The index map read in `h2c.c_tilde.r24.shape.absorbed`. -/
  cTildeBlock1Idx : IndexMap
  /-- The index map read in `h2c.c_tilde.r48.shape.absorbed`. -/
  cTildeBlock2Idx : IndexMap
  /-- The index map read in `h2c.c_tilde.r72.shape.absorbed`. -/
  cTildeBlock3Idx : IndexMap
  /-- The index map read in `h2c.c_tilde.r96.shape.absorbed`. -/
  cTildeBlock4Idx : IndexMap
  /-- The index map read in `h2c.c_tilde.r120.shape.absorbed`. -/
  cTildeBlock5Idx : IndexMap
  /-- The index map read in `h2c.c_tilde.r144.shape.absorbed`. -/
  cTildeBlock6Idx : IndexMap

/-- **The names of SampleInBall's selection and memory check** (`MldsaNNames`'s component). -/
structure MldsaNSampleNames where
  /-- `h2c.sample.select.j`. -/
  selectJ : ValueId
  /-- `h2c.sample.select.threshold.words`. -/
  selectThresholdWords : ValueId
  /-- `h2c.sample.select.threshold`. -/
  selectThreshold : ValueId
  /-- `h2c.sample.select.delta`. -/
  sampleSelectDeltaValue : ValueId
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
  /-- `h2c.sample.mem.delta`. -/
  sampleMemDeltaValue : ValueId
  /-- A constant (`selectStartBits`, export name `const42`; origin in the contract). -/
  selectStartBits : ConstId
  /-- A constant (`selectZeros8`, export name `const43`; origin in the contract). -/
  selectZeros8 : ConstId
  /-- A constant (`selectOnes225`, export name `const44`; origin in the contract). -/
  selectOnes225 : ConstId
  /-- A constant (`selectZeros2104`, export name `const45`; origin in the contract). -/
  selectZeros2104 : ConstId
  /-- A constant (`selectLabels`, export name `const46`; origin in the contract). -/
  selectLabels : ConstId
  /-- A constant (`memZeros39`, export name `const47`; origin in the contract). -/
  memZeros39 : ConstId
  /-- A constant (`memOriginBasis`, export name `const48`; origin in the contract). -/
  memOriginBasis : ConstId
  /-- A constant (`memAddresses`, export name `const49`; origin in the contract). -/
  memAddresses : ConstId
  /-- A constant (`memUntouchedAddresses`, export name `const50`; origin in the contract). -/
  memUntouchedAddresses : ConstId
  /-- A constant (`memZeros217`, export name `const51`; origin in the contract). -/
  memZeros217 : ConstId
  /-- A constant (`memStepOrigins`, export name `const52`; origin in the contract). -/
  memStepOrigins : ConstId
  /-- A constant (`memStepOriginBits`, export name `const53`; origin in the contract). -/
  memStepOriginBits : ConstId
  /-- A constant (`memOnes39`, export name `const54`; origin in the contract). -/
  memOnes39 : ConstId
  /-- [msg, msg.in_message, h2c.sample.select.j, h2c.sample.mem.read_value,
      h2c.sample.mem.read_origin, h2c.sample.mem.c_enc, h2c.sample.mem.final_origin,
      h2c.sample.mem.unit, h2c.sample.mem.origin] -/
  hTypedValues : List ValueId
  /-- [h2c.sample.select.j, h2c.sample.mem.read_value, h2c.sample.mem.read_origin,
      h2c.sample.mem.c_enc, h2c.sample.mem.final_origin, h2c.sample.mem.unit, h2c.sample.mem.origin]
      -/
  hTypedCoreValues : List ValueId
  /-- [h2c.sib.out.p0, h2c.sib.out.p1, h2c.sample.select.j, h2c.sample.select.threshold,
      h2c.sample.mem.read_value, h2c.sample.mem.read_origin, h2c.sample.mem.c_enc,
      h2c.sample.mem.final_origin, h2c.sample.mem.unit, h2c.sample.mem.origin] -/
  sampleReads : List ValueId
  /-- [w1.words, h2c.mu.out.words, h2c.sample.select.threshold.words, h2c.sample.mem.read_value,
      h2c.sample.mem.c_enc, h2c.sample.mem.final_origin, h2c.sample.mem.unit, h2c.sample.mem.origin]
      -/
  hWordCells : List ValueId
  /-- `[msg, msg.in_message, h2c.sample.select.j, h2c.sample.mem.read_origin]`. -/
  hBitCells : List ValueId
  /-- [h2c.sample.mem.read_value, h2c.sample.mem.read_origin, h2c.sample.mem.c_enc,
      h2c.sample.mem.final_origin, h2c.sample.mem.unit, h2c.sample.mem.origin] -/
  memCells : List ValueId
  /-- [h2c.sample.mem.read_value, h2c.sample.mem.c_enc, h2c.sample.mem.final_origin,
      h2c.sample.mem.unit, h2c.sample.mem.origin] -/
  memWordCells : List ValueId
  /-- [h2c.sample.select.j, h2c.sample.select.threshold.words, h2c.sample.mem.read_value,
      h2c.sample.mem.read_origin, h2c.sample.mem.c_enc, h2c.sample.mem.final_origin,
      h2c.sample.mem.unit, h2c.sample.mem.origin] -/
  selectionRoleValues : List ValueId
  /-- [z, h, challenge.c, signature.w, norm.z.offset, hint.w1, hint.nonpositive, hint.offset,
      hint.slack, w1, h2c.mu.out, h2c.c_tilde.out, h2c.sample.select.j,
      h2c.sample.select.threshold.words, h2c.sample.mem.read_value, h2c.sample.mem.read_origin,
      h2c.sample.mem.c_enc, h2c.sample.mem.final_origin, h2c.sample.mem.unit, h2c.sample.mem.origin]
      -/
  ringReadValues : List ValueId
  /-- `h2c.sample.select.start`. -/
  selectStart : PredId
  /-- `h2c.sample.select.step`. -/
  selectStep : PredId
  /-- `h2c.sample.select.route`. -/
  selectRoute : PredId
  /-- `h2c.sample.mem.unit`. -/
  memUnitPred : PredId
  /-- `h2c.sample.mem.origin`. -/
  memOriginPred : PredId
  /-- `h2c.sample.mem`. -/
  memPermutation : PredId
  /-- `h2c.sample.mem.fresh`. -/
  memFresh : PredId
  /-- The run `h2c.mu.blocks.r0 .. h2c.sample.mem.fresh`. -/
  hPreds : IdRange .pred
  /-- The run `h2c.c_tilde.r0 .. h2c.sample.mem.fresh`. -/
  corePreds : IdRange .pred
  /-- The run `h2c.sample.select.start .. h2c.sample.mem.fresh`. -/
  samplePreds : IdRange .pred
  /-- `[h2c.sample.select.start, h2c.sample.select.step, h2c.sample.select.route]`. -/
  selectPreds : List PredId
  /-- [h2c.sample.mem.unit, h2c.sample.mem.origin, h2c.sample.mem, h2c.sample.mem.fresh] -/
  memPreds : List PredId
  /-- `[h2c.sample.mem#2, h2c.sample.select#2.route]`, the second SampleInBall draw's memory check
      and
  route, in order; empty in a program with one draw (the V1 profiles). -/
  secondDrawPreds : List PredId
  /-- The shared expression `h2c.sample.select.start.shape.left.first.first`. -/
  selectThresholds : ExprId
  /-- The shared expression `h2c.sample.select.step.shape.left.second.first`. -/
  selectThresholdRows : ExprId
  /-- The shared expression `h2c.sample.select.route.shape.left.first.first.first.shared.first.first.first.shared.argument0`. -/
  selectStreamBits : ExprId
  /-- The shared expression
      `h2c.sample.select.route.shape.left.first.first.first.shared.first.first.first`. -/
  selectAccept : ExprId
  /-- The shared expression `h2c.sample.select.route.shape.left.first.first.first`. -/
  selection : ExprId
  /-- The shared expression
      `h2c.sample.select.step.shape.left.second.second.first.second.first.first`. -/
  selectionRows : ExprId
  /-- The shared expression `h2c.sample.select.step.shape.left.second.second.first.second.first.second.second.shared.second.shared.second`. -/
  selectThrBit0 : ExprId
  /-- The shared expression `h2c.sample.select.step.shape.left.second.second.first.second.first.second.second.shared.second`. -/
  selectAnd01 : ExprId
  /-- The shared expression `h2c.sample.select.step.shape.left.second.second.first.second.first.second.second.shared.first.second`. -/
  selectThrBit2 : ExprId
  /-- The shared expression
      `h2c.sample.select.step.shape.left.second.second.first.second.first.second.second`. -/
  selectAnd03 : ExprId
  /-- The shared expression `h2c.sample.select.step.shape.left.second.second.first.second.first.second.first.second.shared.second`. -/
  selectThrBit4 : ExprId
  /-- The shared expression
      `h2c.sample.select.step.shape.left.second.second.first.second.first.second.first.second`. -/
  selectAnd45 : ExprId
  /-- The shared expression `h2c.sample.mem.unit.shape.left.second.first.first`. -/
  memSigns : ExprId
  /-- The shared expression
      `h2c.sample.mem.shape.left.first.first.second.first.first.first.first.first`. -/
  memSelectedAddresses : ExprId
  /-- The index map read in `kind of value h2c.sample.select.threshold`. -/
  thresholdWordsViewIdx : IndexMap
  /-- The index map read in `body of
      h2c.sample.mem; h2c.sib.r0.shape.left.second.first.first.shared.first.first.first`. -/
  run256Idx : IndexMap
  /-- The index map read in `h2c.sample.select.start.shape.left.first.first`. -/
  thresholdLowPairsIdx : IndexMap
  /-- The index map read in `h2c.sample.select.start.shape.left.first.first; h2c.sample.select.route.shape.left.first.first.first`. -/
  identity264Idx : IndexMap
  /-- The index map read in `h2c.sample.select.start.shape.left.first.first`. -/
  dupPairsIdx : IndexMap
  /-- The index map read in `h2c.sample.select.start.shape.left.first.first`. -/
  thresholdDecodeIdx : IndexMap
  /-- The index map read in `body of h2c.sample.select.start`. -/
  first8Idx : IndexMap
  /-- The index map read in `body of h2c.sample.select.step`. -/
  rowsNextIdx : IndexMap
  /-- The index map read in `h2c.sample.select.step.shape.left.second.first`. -/
  rowsPrevIdx : IndexMap
  /-- The index map read in `h2c.sample.select.route.shape.left.first.first.first.shared.first.first.first.shared.argument0`. -/
  streamFrom64Idx : IndexMap
  /-- The index map read in `body of h2c.sample.mem; h2c.sample.select.route.shape.left.first.first.first; h2c.sample.mem.unit.shape.left.second.first.first`. -/
  first39Idx : IndexMap
  /-- The index map read in `h2c.sample.select.route.shape.left.first.first.first`. -/
  rows39To263Idx : IndexMap
  /-- The index map read in `h2c.sample.select.route.shape.left.first.first.first`. -/
  from312Idx : IndexMap
  /-- The index map read in `h2c.sample.select.route.shape.left.first.first.first`. -/
  topBitsIdx : IndexMap
  /-- The index map read in
      `h2c.sample.select.step.shape.left.second.second.first.second.first.first`. -/
  rows0To262Idx : IndexMap
  /-- The index map read in `h2c.sample.select.step.shape.left.second.second.first.second.first.second.second.shared.second.shared.second`. -/
  selectCol0Idx : IndexMap
  /-- The index map read in `body of h2c.sample.select.step`. -/
  selectLevel1Idx : IndexMap
  /-- The index map read in `h2c.sample.select.step.shape.left.second.second.first.second.first.second.second.shared.second`. -/
  selectCol1Idx : IndexMap
  /-- The index map read in `body of h2c.sample.select.step`. -/
  selectLevel2Idx : IndexMap
  /-- The index map read in `h2c.sample.select.step.shape.left.second.second.first.second.first.second.second.shared.first.second`. -/
  selectCol2Idx : IndexMap
  /-- The index map read in `body of h2c.sample.select.step`. -/
  selectLevel3Idx : IndexMap
  /-- The index map read in
      `h2c.sample.select.step.shape.left.second.second.first.second.first.second.second`. -/
  selectCol3Idx : IndexMap
  /-- The index map read in `body of h2c.sample.select.step`. -/
  selectLevel4Idx : IndexMap
  /-- The index map read in `h2c.sample.select.step.shape.left.second.second.first.second.first.second.first.second.shared.second`. -/
  selectCol4Idx : IndexMap
  /-- The index map read in `body of h2c.sample.select.step`. -/
  selectLevel5Idx : IndexMap
  /-- The index map read in
      `h2c.sample.select.step.shape.left.second.second.first.second.first.second.first.second`. -/
  selectCol5Idx : IndexMap
  /-- The index map read in `body of h2c.sample.select.step`. -/
  selectLevel6Idx : IndexMap
  /-- The index map read in `body of h2c.sample.select.step`. -/
  selectCol6Idx : IndexMap
  /-- The index map read in `body of h2c.sample.select.step`. -/
  selectLevel7Idx : IndexMap
  /-- The index map read in `body of h2c.sample.select.route`. -/
  zeros264Idx : IndexMap
  /-- The index map read in `body of h2c.sample.select.route`. -/
  identity2112Idx : IndexMap
  /-- The index map read in `body of h2c.sample.select.route`. -/
  perByteUIdx : IndexMap
  /-- The index map read in `body of h2c.sample.mem.unit`. -/
  broadcast39Idx : IndexMap
  /-- The index map read in
      `h2c.sample.mem.shape.left.first.first.second.first.first.first.first.first`. -/
  identity312Idx : IndexMap
  /-- The index map read in
      `h2c.sample.mem.shape.left.first.first.second.first.first.first.first.first`. -/
  perByteU39Idx : IndexMap
  /-- The index map read in `body of h2c.sample.mem.origin`. -/
  identity234Idx : IndexMap
  /-- The index map read in `body of h2c.sample.mem.origin`. -/
  originBasisIdx : IndexMap
  /-- The index map read in `body of h2c.sample.mem`. -/
  deltaBroadcast295Idx : IndexMap
  /-- The index map read in `body of h2c.sample.mem`. -/
  identity295Idx : IndexMap
  /-- `h2c.sample.select.delta`. -/
  sampleSelectDelta : ChalId
  /-- `h2c.sample.mem.delta`. -/
  sampleMemDelta : ChalId
  /-- `[h2c.sample.select.delta, h2c.sample.mem.delta]`. -/
  sourceChallenges : List ChalId

/-- **The names of the MAC realization: `mac.equal` and the realization predicates**
    (`MldsaNNames`'s component). -/
structure MldsaNMacNames where
  /-- `mac.A`. -/
  macA : PredId
  /-- `mac.equal`. -/
  macEqual : PredId
  /-- The realization's predicates, by role: `.realization _`, or `.type v` with `v` not a source
      value, in program order. -/
  realizationPreds : List PredId
  /-- The shared expression `mac.equal.shape.right`. -/
  macEqualRight : ExprId
  /-- The shared expression `mac.equal.shape.left.shared.first.second.second.shared`. -/
  decodedSign : ExprId
  /-- The shared expression `mac.equal.shape.left.shared.first.second.first`. -/
  decodedSupport : ExprId
  /-- The shared expression `mac.equal.shape.left.shared.first.second.second`. -/
  decodedSignAlias : ExprId
  /-- The shared expression `mac.equal.shape.left`. -/
  macEqualLeft : ExprId
  /-- The index map read in `mac.equal.shape.right; h2c.c_tilde.r0.shape.left.second.first.first.shared.first.first.first.shared.first.first.first.first`. -/
  macEqualRightIdx : IndexMap
  /-- The index map read in `mac.equal.shape.left`. -/
  macEqualLeftIdx : IndexMap

/-- **The naming schema of a native ML-DSA-44 program**: the positions of the source objects the
native frontend reads, present in every profile (V1 and V2), bundled by component (each component
a structure, so no constructor carries more fields than the compiler's IR allows). -/
class MldsaNNames (program : RealizedProgram) extends MldsaNProgramNames, MldsaNAlgebraNames,
    MldsaNHashNames, MldsaNSampleNames, MldsaNMacNames

/-- **The names of the V1 MAC realization**: the objects of a native program at the V1
profiles that the V2 profiles do not have. -/
class MldsaNNamesV1 (program : RealizedProgram) extends MldsaNNames program where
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
  /-- [hint.w1_bound, hint.decompose, hint.interval, range.norm.z.top, h.boolean,
      challenge.c.boolean, hint.w1.boolean, hint.nonpositive.boolean, mac.blind.boolean, norm.z,
      hint.offset, hint.slack, hint_weight.weight] -/
  ringAPreds : List PredId

/-- **The names of SampleInBall's second draw**: the objects of a native program that draws
SampleInBall's two challenges twice (the V2 profile), each the copy at the redraw of a first-draw
object; a program with one draw has none of them. -/
class MldsaNSecondDrawNames (program : RealizedProgram) extends MldsaNNames program where
  /-- `h2c.sample.mem#2`, the memory check at the redraw. -/
  memPermutationCopy : PredId
  /-- `h2c.sample.select#2.route`, the selection's route at the redraw. -/
  selectRouteCopy : PredId
  /-- `h2c.sample.select#2.delta`, the redraw of `sampleSelectDelta`. -/
  sampleSelectDeltaCopy : ChalId
  /-- `h2c.sample.mem#2.delta`, the redraw of `sampleMemDelta`. -/
  sampleMemDeltaCopy : ChalId
  /-- The value `h2c.sample.select#2.delta`. -/
  sampleSelectDeltaCopyValue : ValueId
  /-- The value `h2c.sample.mem#2.delta`. -/
  sampleMemDeltaCopyValue : ValueId

end GordieHowe.MLDSA44
