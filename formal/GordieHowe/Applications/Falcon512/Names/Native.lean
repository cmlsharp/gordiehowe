-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Falcon512.Names.Common

@[expose] public section

/-!
# GordieHowe: the naming schema of a native Falcon-512 program

The objects of a native Falcon-512 proof-of-possession program (C++
`lib/gordiehowe/examples/falcon/falcon_native.h`) the native frontend reads beyond the common
schema (`FalconHNames`): domain `A`'s norm (`norm.*`) and encoding (`encoding.*`), with the index
maps its shared expressions read, each the head of the named expression it is read through.
-/

namespace GordieHowe.Falcon512

open RealizedProgram

/-- **The names of domain `A`'s norm and encoding** (`FalconNNames`'s component). -/
structure FalconNormNames where
  /-- `norm.a`. -/
  normA : ValueId
  /-- `norm.sq`. -/
  normSq : ValueId
  /-- `norm.cc`. -/
  normCc : ValueId
  /-- `norm.nd`. -/
  normNd : ValueId
  /-- `norm.nc`. -/
  normNc : ValueId
  /-- `norm.D`. -/
  normD : ValueId
  /-- `norm.Dc`. -/
  normDc : ValueId
  /-- `norm.target`. -/
  normTarget : ValueId
  /-- `encoding.slack.offset`. -/
  encodingSlackOffset : ValueId
  /-- `norm.zero`. -/
  normZero : ConstId
  /-- `norm.center.constant.right`. -/
  normCenterZeros : ConstId
  /-- `norm.center`. -/
  normCenter : PredId
  /-- `norm.top`. -/
  normTop : PredId
  /-- `norm.column0`. -/
  normColumn0 : PredId
  /-- `norm.column1`. -/
  normColumn1 : PredId
  /-- `norm.column2`. -/
  normColumn2 : PredId
  /-- `norm.column3`. -/
  normColumn3 : PredId
  /-- `norm.column4`. -/
  normColumn4 : PredId
  /-- `norm.column5`. -/
  normColumn5 : PredId
  /-- `norm.normalize`. -/
  normNormalize : PredId
  /-- `norm.complement`. -/
  normComplement : PredId
  /-- `norm.Dc.boolean`. -/
  normDcBoolean : PredId
  /-- `encoding.b.boolean`. -/
  encodingBBoolean : PredId
  /-- The range predicate of `norm.a`. -/
  normARange : PredId
  /-- The range predicate of `norm.sq`. -/
  normSqRange : PredId
  /-- The range predicate of `norm.cc`. -/
  normCcRange : PredId
  /-- The range predicate of `norm.nd`. -/
  normNdRange : PredId
  /-- The range predicate of `norm.nc`. -/
  normNcRange : PredId
  /-- The range predicate of `norm.D`. -/
  normDRange : PredId
  /-- `encoding.high`. -/
  encodingHigh : PredId
  /-- `encoding.slack`. -/
  encodingSlack : PredId
  /-- `norm.center.shape.left.first.first`. -/
  normCenterInput : ExprId
  /-- `norm.center.shape.left.second.first.first.first.first`. -/
  normCenterDigit0 : ExprId
  /-- `norm.center.shape.left.second.first.first.first.second.first`. -/
  normCenterDigit1 : ExprId
  /-- `norm.center.shape.left.second.first.first.second.first`. -/
  normCenterDigit2 : ExprId
  /-- `norm.top.shape.left`. -/
  normTopCarry : ExprId
  /-- `norm.column0.shape.left.first`. -/
  normColumn0Left : ExprId
  /-- `norm.column0.shape.right.first`. -/
  normColumn0Sq : ExprId
  /-- `norm.column0.shape.right.second.first`. -/
  normColumn0Cc : ExprId
  /-- `norm.column1.shape.left.first.first.second`. -/
  normColumn1Digit : ExprId
  /-- `norm.column1.shape.left.second`. -/
  normColumn1Carry : ExprId
  /-- `norm.column1.shape.right.first`. -/
  normColumn1Sq : ExprId
  /-- `norm.column1.shape.right.second.first`. -/
  normColumn1Cc : ExprId
  /-- `norm.column4.shape.left.first.first`. -/
  normColumn4Digit : ExprId
  /-- `norm.column2.shape.left.second`. -/
  normColumn2Carry : ExprId
  /-- `norm.column2.shape.right.first`. -/
  normColumn2Sq : ExprId
  /-- `norm.column2.shape.right.second.first`. -/
  normColumn2Cc : ExprId
  /-- `norm.column3.shape.left.second`. -/
  normColumn3Carry : ExprId
  /-- `norm.column3.shape.right.first`. -/
  normColumn3Sq : ExprId
  /-- `norm.column3.shape.right.second.first`. -/
  normColumn3Cc : ExprId
  /-- `norm.column4.shape.left.second`. -/
  normColumn4Carry : ExprId
  /-- `norm.column4.shape.right.first`. -/
  normColumn4Sq : ExprId
  /-- `norm.column4.shape.right.second.first`. -/
  normColumn4Cc : ExprId
  /-- `norm.column5.shape.left`. -/
  normColumn5Left : ExprId
  /-- `norm.column5.shape.right`. -/
  normColumn5Right : ExprId
  /-- `norm.normalize.shape.left.first.first`. -/
  normNormalizeNd : ExprId
  /-- `norm.normalize.shape.left.first.second.first`. -/
  normNormalizeSq : ExprId
  /-- `norm.normalize.shape.left.second`. -/
  normNormalizeNc : ExprId
  /-- `norm.normalize.shape.right.second.first`. -/
  normNormalizeRight : ExprId
  /-- `norm.complement.shape.left.first.first`. -/
  normComplementNd : ExprId
  /-- `norm.complement.shape.left.second`. -/
  normComplementDc : ExprId
  /-- `encoding.b.boolean.shape.right.shared.second.first`. -/
  encodingHighExpr : ExprId
  /-- `encoding.b.boolean.shape.right.shared.first`. -/
  encodingMidExpr : ExprId
  /-- `encoding.b.boolean.shape.right`. -/
  encodingB : ExprId
  /-- The head of `normCenterInput`. -/
  normCenterInputIdx : IndexMap
  /-- The head of `normCenterDigit0`. -/
  normDigit0Idx : IndexMap
  /-- The head of `normCenterDigit1`. -/
  normDigit1Idx : IndexMap
  /-- The head of `normCenterDigit2`. -/
  normDigit2Idx : IndexMap
  /-- The head of `normTopCarry`. -/
  normTopIdx : IndexMap
  /-- The head of `normColumn0Sq`. -/
  normSq0Idx : IndexMap
  /-- The head of `normColumn1Sq`. -/
  normSq1Idx : IndexMap
  /-- The head of `normColumn2Sq`. -/
  normSq2Idx : IndexMap
  /-- The head of `normColumn3Sq`. -/
  normSq3Idx : IndexMap
  /-- The head of `normColumn4Sq`. -/
  normSq4Idx : IndexMap
  /-- The head of `normColumn5Right`. -/
  normSq5Idx : IndexMap
  /-- The head of `normColumn0Cc`. -/
  normCc0Idx : IndexMap
  /-- The head of `normColumn1Cc`. -/
  normCc1Idx : IndexMap
  /-- The head of `normColumn2Cc`. -/
  normCc2Idx : IndexMap
  /-- The head of `normColumn3Cc`. -/
  normCc3Idx : IndexMap
  /-- The head of `normColumn4Cc`. -/
  normCc4Idx : IndexMap
  /-- The head of `normNormalizeNd`. -/
  normNdIdx : IndexMap
  /-- The head of `normNormalizeSq`. -/
  normSqBatchIdx : IndexMap
  /-- The head of `normNormalizeNc`. -/
  normNcIdx : IndexMap
  /-- The head of `normNormalizeRight`. -/
  normNcOutIdx : IndexMap
  /-- The head of `normComplementNd`. -/
  normComplementNdIdx : IndexMap
  /-- The head of `normComplementDc`. -/
  normDcIdx : IndexMap
  /-- The head of `encodingHighExpr`. -/
  encodingHighIdx : IndexMap
  /-- The head of `encodingMidExpr`. -/
  encodingMidIdx : IndexMap

/-- **The names of native domain `A`'s committed values and the signature equation's zeros**
(`FalconNNames`'s component; the norm does not read them). -/
structure FalconNativeANames where
  /-- `signature.equation.realized.constant.right`. -/
  signatureZeros : ConstId
  /-- `[crossing.c_A, s2, signature.s1, norm.a, norm.sq, norm.cc, norm.nd, norm.nc, norm.D,
  norm.Dc]`. -/
  normValues : List ValueId

/-- **The naming schema of a native Falcon-512 program**: the common schema, domain `A`'s norm and
encoding, and domain `A`'s values. -/
class FalconNNames (program : RealizedProgram) extends FalconHNames program, FalconNormNames,
    FalconNativeANames

/-- **The names of the selection's second draw**: the objects of a native program that draws
`h2p.select.delta` twice (the V2 profile), each the copy at the redraw of a first-draw object; a
program with one draw has none of them. -/
class FalconNSecondDrawNames (program : RealizedProgram) extends FalconNNames program where
  /-- `h2p.select#2.route`, the selection's route at the redraw. -/
  selectRouteCopy : PredId
  /-- `h2p.select#2.delta`, the redraw of `selectDelta`. -/
  selectDeltaCopy : ChalId
  /-- The value `h2p.select#2.delta`. -/
  selectDeltaCopyValue : ValueId

end GordieHowe.Falcon512
