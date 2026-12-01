-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Frontend.Cross
public import GordieHowe.Language.Library.Select
public import GordieHowe.Applications.MLDSA44.System.RisingSelection
public import GordieHowe.Applications.MLDSA44.System.Fields

@[expose] public section

/-!
# GordieHowe frontend: `MLDSA44.Native.ROMParams`, SampleInBall's selection

SampleInBall's rejection sampling (`examples/mldsa/sample_in_ball.h`, `sample_in_ball_select`:
`select_first` over the stream bytes `8 … 271` of `h2c.sib.out` with the scan `SampleInBallScan`)
read off the program's predicates `h2c.sample.select.start`, `.step` and `.route` (the names
`selectStart`, `selectStep`, `selectRoute` of `MldsaNNames`), as the hand-built gadget
`SelectFirstTau.run` (`selectRun`) on the candidate bytes, the selected bytes
`h2c.sample.select.j` (`selectJ`), the committed low threshold bits `h2c.sample.select.threshold`
(`selectThreshold`) and `δ = h2c.sample.select.delta` (`sampleSelectDeltaValue`), at the selection
field of domain `H` (`HField.sel`):

* the decoded thresholds (the shared expression `selectThresholds`) are `SelectFirstTau.decode` of
  the low bits (`thrBits_eq`: bits `6` and `7` the `OR` of low bits `4` and `5`);
* the acceptance (`selectAccept`, `Logic::leq`) is `Bits.leVar`, the selection (`selection`) is
  `SelectFirstTau.selected` (`full` from position `39` on, the threshold's top bit);
* `.start` is `SelectFirstTau.initialOk`, `.step` (the Sklansky prefix ANDs, `selectionRows` …
  `selectAnd45`) is `SelectFirstTau.stepOk`, `.route` (the two products) is
  `SelectFirstTau.fingerprintOk`.
-/

namespace GordieHowe.MLDSA44

open GordieHowe.Bits

/-- **The entries of level `k` of the prefix ANDs**: entry `(k + 1) i + c` is entry `k i + c` of
the previous level below `c = k`, entry `i` of the new column at `c = k`. -/
def levelMap (k : ℕ) : ℕ → ℕ := fun n =>
  if n % (k + 1) < k then k * (n / (k + 1)) + n % (k + 1) else 263 * k + n / (k + 1)

variable (program : RealizedProgram) [N : MldsaNNames program] in
/-- **The left side of the selection's route at the challenge value `v`**: the candidates' tagged
product over the selected positions plus the claims' product, both shifted by `v`
(`h2c.sample.select.route` at `v = sampleSelectDeltaValue`; its redraw's copy
`h2c.sample.select#2.route` at the redraw's value). -/
def selectRouteLhs (v : RealizedProgram.ValueId) : RealizedProgram.Expr :=
  .add (.prod 264 (.mux (.ref N.selection) (.add (.reindex N.zeros264Idx (.leaf v)) (.add (.apply
    (.sum 8) (.mul (.reindex N.identity2112Idx (.ref N.selectThresholds)) (.reindex N.perByteUIdx
    (.leaf N.gf16Basis)))) (.scale (.const 2) (.apply (.sum 8) (.mul (.reindex N.identity2112Idx
    (.ref N.selectStreamBits)) (.reindex N.perByteUIdx (.leaf N.gf16Basis))))))) (.reindex
    N.zeros264Idx (.leaf N.constOneH)))) (.prod 39 (.add (.reindex N.broadcast39Idx (.leaf v)) (.add
    (.leaf N.selectLabels) (.scale (.const 2) (.apply (.sum 8) (.mul (.reindex N.identity312Idx
    (.leaf N.selectJ)) (.reindex N.perByteU39Idx (.leaf N.gf16Basis))))))))

/-- **The program facts of domain `H` SampleInBall's selection reads** (`MldsaHCross` and), at the
program's names: the selection's predicates and shared expressions, their index maps, constants,
lengths and the selected bytes' type. Each program instantiates it from its generated facts. -/
class MldsaHSelect (program : RealizedProgram) [N : MldsaNNames program] : Prop extends MldsaHCross
    program where
  /-- The stream's first part is a bit view. -/
  sibOutP0_bitView : program.isBitView N.sibOutP0 = true
  /-- The stream's second part is a bit view. -/
  sibOutP1_bitView : program.isBitView N.sibOutP1 = true
  /-- The committed low threshold bits are a bit view. -/
  selectThreshold_bitView : program.isBitView N.selectThreshold = true
  /-- The selection's predicates are predicates of domain `H`'s core. -/
  selectPreds_core : ∀ p ∈ [N.selectStart, N.selectStep, N.selectRoute],
    (N.corePreds.lo : ℕ) ≤ p ∧ (p : ℕ) ≤ N.corePreds.hi
  /-- The selected bytes are a node-typed value of domain `H`'s core. -/
  selectJ_typed : N.selectJ ∈ N.hTypedCoreValues
  /-- The body of `h2c.sample.select.start`. -/
  selectStart_body :
    ∃ t, (program.predicate N.selectStart).body = .equal N.domainH (.add (.reindex N.first8Idx (.ref
        N.selectThresholds)) (.leaf N.selectStartBits)) (.leaf N.selectZeros8) t
  /-- The body of `h2c.sample.select.step`. -/
  selectStep_body :
    ∃ t, (program.predicate N.selectStep).body = .equal N.domainH (.add (.reindex N.rowsNextIdx
        (.ref N.selectThresholds)) (.add (.ref N.selectThresholdRows) (.reindex N.selectLevel7Idx
        (.concat (.reindex N.selectLevel6Idx (.concat (.reindex N.selectLevel5Idx (.concat (.reindex
        N.selectLevel4Idx (.concat (.reindex N.selectLevel3Idx (.concat (.reindex N.selectLevel2Idx
        (.concat (.reindex N.selectLevel1Idx (.concat (.reindex N.rows0To262Idx (.ref
        N.selectionRows)) (.reindex N.rows0To262Idx (.mul (.ref N.selectionRows) (.ref
        N.selectThrBit0))))) (.reindex N.rows0To262Idx (.mul (.ref N.selectionRows) (.ref
        N.selectAnd01))))) (.reindex N.rows0To262Idx (.mul (.ref N.selectionRows) (.mul (.ref
        N.selectThrBit2) (.ref N.selectAnd01)))))) (.reindex N.rows0To262Idx (.mul (.ref
        N.selectionRows) (.ref N.selectAnd03))))) (.reindex N.rows0To262Idx (.mul (.ref
        N.selectionRows) (.mul (.ref N.selectThrBit4) (.ref N.selectAnd03)))))) (.reindex
        N.rows0To262Idx (.mul (.ref N.selectionRows) (.mul (.ref N.selectAnd45) (.ref
        N.selectAnd03)))))) (.reindex N.rows0To262Idx (.mul (.ref N.selectionRows) (.mul (.mul
        (.reindex N.selectCol6Idx (.ref N.selectThresholdRows)) (.ref N.selectAnd45)) (.ref
        N.selectAnd03)))))))) (.leaf N.selectZeros2104) t
  /-- The body of `h2c.sample.select.route`. -/
  selectRoute_body : ∃ t, (program.predicate N.selectRoute).body = .equal N.domainH
      (selectRouteLhs program N.sampleSelectDeltaValue) (.leaf N.zeroH) t
  /-- The decoded thresholds: the low bits, then the `OR` of low bits `4` and `5` twice. -/
  selectThresholds_eq : program.expr N.selectThresholds = .reindex N.thresholdDecodeIdx (.concat
      (.leaf N.selectThreshold) (.reindex N.dupPairsIdx (.reindex N.identity264Idx (.logic .any 2
      [.reindex N.thresholdLowPairsIdx (.leaf N.selectThreshold)]))))
  /-- The thresholds of rows `0 … 262`. -/
  selectThresholdRows_eq : program.expr N.selectThresholdRows = .reindex N.rowsPrevIdx (.ref
      N.selectThresholds)
  /-- The stream's bits from byte `8` on. -/
  selectStreamBits_eq : program.expr N.selectStreamBits = .reindex N.streamFrom64Idx
      (RealizedProgram.concatR (.leaf N.sibOutP0) [.leaf N.sibOutP1])
  /-- The acceptance. -/
  selectAccept_eq : program.expr N.selectAccept = .logic .leq 8 [.ref N.selectStreamBits, .ref
      N.selectThresholds]
  /-- The selection. -/
  selection_eq : program.expr N.selection = .reindex N.identity264Idx (.concat (.reindex
      N.first39Idx (.ref N.selectAccept)) (.mul (.reindex N.rows39To263Idx (.ref N.selectAccept))
      (.sub (.leaf N.selectOnes225) (.sub (.leaf N.selectOnes225) (.reindex N.topBitsIdx (.reindex
      N.from312Idx (.ref N.selectThresholds)))))))
  /-- The selection of rows `0 … 262`. -/
  selectionRows_eq : program.expr N.selectionRows = .reindex N.rows0To262Idx (.ref N.selection)
  /-- Bit `0` of the rows' thresholds. -/
  selectThrBit0_eq : program.expr N.selectThrBit0 = .reindex N.selectCol0Idx (.ref
      N.selectThresholdRows)
  /-- The `AND` of bits `0` and `1`. -/
  selectAnd01_eq : program.expr N.selectAnd01 = .mul (.reindex N.selectCol1Idx (.ref
      N.selectThresholdRows)) (.ref N.selectThrBit0)
  /-- Bit `2` of the rows' thresholds. -/
  selectThrBit2_eq : program.expr N.selectThrBit2 = .reindex N.selectCol2Idx (.ref
      N.selectThresholdRows)
  /-- The `AND` of bits `0 … 3`. -/
  selectAnd03_eq : program.expr N.selectAnd03 = .mul (.mul (.reindex N.selectCol3Idx (.ref
      N.selectThresholdRows)) (.ref N.selectThrBit2)) (.ref N.selectAnd01)
  /-- Bit `4` of the rows' thresholds. -/
  selectThrBit4_eq : program.expr N.selectThrBit4 = .reindex N.selectCol4Idx (.ref
      N.selectThresholdRows)
  /-- The `AND` of bits `4` and `5`. -/
  selectAnd45_eq : program.expr N.selectAnd45 = .mul (.reindex N.selectCol5Idx (.ref
      N.selectThresholdRows)) (.ref N.selectThrBit4)
  /-- The selection's shared expressions are in the table. -/
  selectExprs_lt : ∀ r ∈ [N.selectThresholds, N.selectThresholdRows, N.selectStreamBits,
      N.selectAccept,
    N.selection, N.selectionRows, N.selectThrBit0, N.selectAnd01, N.selectThrBit2, N.selectAnd03,
    N.selectThrBit4, N.selectAnd45], (r : ℕ) < program.exprs.length
  /-- The constants of the thresholds and the acceptance. -/
  selConstsA : program.isConstant N.zeroH = true ∧ program.constEntries N.zeroH = [0] ∧
      program.isConstant N.selectOnes225 = true ∧ program.constEntries N.selectOnes225 =
      List.replicate 225 1 ∧ program.valueField N.zeroH = 1 ∧ program.valueField N.selectOnes225 = 1
      ∧ (program.value N.selectThreshold).size = 1584 ∧ (program.value N.sibOutP0).size = 1088 ∧
      (program.value N.sibOutP1).size = 1088
  /-- The facts of the selected bytes' type. -/
  jFacts : (N.selectJ : ℕ) < program.values.length ∧ program.IsSourceValue N.selectJ ∧
      (program.value N.selectJ).typeSource = .node ∧ (program.value N.selectJ).type = .bit ∧
      (program.value N.selectJ).size = 312
  /-- The lengths of the selection's pieces. -/
  selLens : program.exprLen (.reindex N.first39Idx (.ref N.selectAccept)) = 39
  /-- The constants of the start and the steps. -/
  stepConsts : program.isConstant N.selectStartBits = true ∧ program.constEntries N.selectStartBits
      = [1, 0, 0, 1, 1, 0, 1, 1] ∧ program.isConstant N.selectZeros8 = true ∧ program.constEntries
      N.selectZeros8 = List.replicate 8 0 ∧ program.isConstant N.selectZeros2104 = true ∧
      program.constEntries N.selectZeros2104 = List.replicate 2104 0 ∧ program.valueField
      N.selectStartBits = 1 ∧ program.valueField N.selectZeros8 = 1 ∧ program.valueField
      N.selectZeros2104 = 1
  /-- The constants of the route. -/
  routeConsts : program.isConstant N.gf16Basis = true ∧ program.valueField N.gf16Basis = 1 ∧
      (program.constEntries N.gf16Basis).getD 0 0 = 1 ∧ program.isConstant N.selectLabels = true ∧
      program.valueField N.selectLabels = 1 ∧ program.isConstant N.constOneH = true ∧
      program.valueField N.constOneH = 1 ∧ program.constEntries N.constOneH = [1] ∧ (∀ j < 39,
      (program.constEntries N.selectLabels).getD j 0 = RealizedProgram.xorSel (217 + j) fun u =>
      (program.constEntries N.gf16Basis).getD u 0)
  /-- The length of the route's candidate product's operand. -/
  routeLens : program.exprLen (.reindex N.zeros264Idx (.leaf N.sampleSelectDeltaValue)) = 264
  /-- The low bits `4` and `5` of each threshold. -/
  thresholdLowPairsIdx_eq : N.thresholdLowPairsIdx = .ofSegs [.rep [⟨(4, 1, 2), (6, 0, 0)⟩] 264]
  /-- The identity on `264`. -/
  identity264Idx_eq : N.identity264Idx = .ofSegs [.run (0, 1, 264)]
  /-- Each entry twice. -/
  dupPairsIdx_eq : N.dupPairsIdx = .ofSegs [.rep [⟨(0, 0, 2), (1, 0, 0)⟩] 264]
  /-- The thresholds' six low bits and two decoded high bits, interleaved. -/
  thresholdDecodeIdx_eq : N.thresholdDecodeIdx = .ofSegs [.rep [⟨(0, 1, 6), (6, 0, 0)⟩, ⟨(1584, 1,
      2), (2, 0, 0)⟩] 264]
  /-- The first `8` entries. -/
  first8Idx_eq : N.first8Idx = .ofSegs [.run (0, 1, 8)]
  /-- The stream's bits from `64` on. -/
  streamFrom64Idx_eq : N.streamFrom64Idx = .ofSegs [.run (64, 1, 2112)]
  /-- The first `39` entries. -/
  first39Idx_eq : N.first39Idx = .ofSegs [.run (0, 1, 39)]
  /-- The entries `39 … 263`. -/
  rows39To263Idx_eq : N.rows39To263Idx = .ofSegs [.run (39, 1, 225)]
  /-- The entries from `312` on. -/
  from312Idx_eq : N.from312Idx = .ofSegs [.run (312, 1, 1800)]
  /-- The top bits `7 + 8 k`. -/
  topBitsIdx_eq : N.topBitsIdx = .ofSegs [.run (7, 8, 225)]
  /-- Entry `0`, `264` times. -/
  zeros264Idx_eq : N.zeros264Idx = .ofSegs [.run (0, 0, 264)]
  /-- The identity on `2112`. -/
  identity2112Idx_eq : N.identity2112Idx = .ofSegs [.run (0, 1, 2112)]
  /-- The bit position `u` of each byte. -/
  perByteUIdx_eq : N.perByteUIdx = .ofSegs [.rep [⟨(0, 1, 8), (0, 0, 0)⟩] 264]
  /-- Entry `0`, `39` times. -/
  broadcast39Idx_eq : N.broadcast39Idx = .ofSegs [.run (0, 0, 39)]
  /-- The identity on `312`. -/
  identity312Idx_eq : N.identity312Idx = .ofSegs [.run (0, 1, 312)]
  /-- The bit position `u` of each of `39` bytes. -/
  perByteU39Idx_eq : N.perByteU39Idx = .ofSegs [.rep [⟨(0, 1, 8), (0, 0, 0)⟩] 39]
  /-- The next rows' thresholds. -/
  rowsNextIdx_toList : N.rowsNextIdx.toList = (List.range 2104).map fun n => 8 + n
  /-- The rows' thresholds. -/
  rowsPrevIdx_toList : N.rowsPrevIdx.toList = (List.range 2104).map fun n => n
  /-- The rows `0 … 262`. -/
  rows0To262Idx_toList : N.rows0To262Idx.toList = (List.range 263).map fun n => n
  /-- The bit columns of the rows. -/
  selectCols_toList : N.selectCol0Idx.toList = (List.range 263).map (fun n => 8 * n + 0) ∧
    N.selectCol1Idx.toList = (List.range 263).map (fun n => 8 * n + 1) ∧
    N.selectCol2Idx.toList = (List.range 263).map (fun n => 8 * n + 2) ∧
    N.selectCol3Idx.toList = (List.range 263).map (fun n => 8 * n + 3) ∧
    N.selectCol4Idx.toList = (List.range 263).map (fun n => 8 * n + 4) ∧
    N.selectCol5Idx.toList = (List.range 263).map (fun n => 8 * n + 5) ∧
    N.selectCol6Idx.toList = (List.range 263).map (fun n => 8 * n + 6)
  /-- The levels of the prefix ANDs (`levelMap`). -/
  selectLevels_toList : N.selectLevel1Idx.toList = (List.range (263 * 2)).map (levelMap 1) ∧
    N.selectLevel2Idx.toList = (List.range (263 * 3)).map (levelMap 2) ∧
    N.selectLevel3Idx.toList = (List.range (263 * 4)).map (levelMap 3) ∧
    N.selectLevel4Idx.toList = (List.range (263 * 5)).map (levelMap 4) ∧
    N.selectLevel5Idx.toList = (List.range (263 * 6)).map (levelMap 5) ∧
    N.selectLevel6Idx.toList = (List.range (263 * 7)).map (levelMap 6) ∧
    N.selectLevel7Idx.toList = (List.range (263 * 8)).map (levelMap 7)
  /-- The sizes of the steps' index maps. -/
  stepSizes : N.rows0To262Idx.size = 263 ∧ N.selectLevel1Idx.size = 263 * 2 ∧
    N.selectLevel2Idx.size = 263 * 3 ∧ N.selectLevel3Idx.size = 263 * 4 ∧
    N.selectLevel4Idx.size = 263 * 5 ∧ N.selectLevel5Idx.size = 263 * 6 ∧
    N.selectLevel6Idx.size = 263 * 7 ∧ N.selectLevel7Idx.size = 263 * 8 ∧ N.rowsNextIdx.size = 2104

/-! ## The native program at the ROM parameters -/

section ROM

open Generated.MLDSA44.Native.ROMParams Program
open Native.ROMParams Generated.MLDSA44.Native.ROMParams.Names

theorem rowsNextIdx_toList : names.rowsNextIdx.toList = (List.range 2104).map fun n => 8 + n := by
  decide +kernel
theorem rowsPrevIdx_toList : names.rowsPrevIdx.toList = (List.range 2104).map fun n => n := by
  decide +kernel
theorem rows0To262Idx_toList : names.rows0To262Idx.toList = (List.range 263).map fun n => n := by
  decide +kernel

/-- The bit columns of the rows. -/
theorem selectCols_toList : names.selectCol0Idx.toList = (List.range 263).map (fun n => 8 * n + 0) ∧
    names.selectCol1Idx.toList = (List.range 263).map (fun n => 8 * n + 1) ∧
    names.selectCol2Idx.toList = (List.range 263).map (fun n => 8 * n + 2) ∧
    names.selectCol3Idx.toList = (List.range 263).map (fun n => 8 * n + 3) ∧
    names.selectCol4Idx.toList = (List.range 263).map (fun n => 8 * n + 4) ∧
    names.selectCol5Idx.toList = (List.range 263).map (fun n => 8 * n + 5) ∧
    names.selectCol6Idx.toList = (List.range 263).map (fun n => 8 * n + 6) := by
  decide +kernel

/-- The levels of the prefix ANDs. -/
theorem selectLevels_toList : names.selectLevel1Idx.toList = (List.range (263 * 2)).map (levelMap 1)
    ∧
    names.selectLevel2Idx.toList = (List.range (263 * 3)).map (levelMap 2) ∧
    names.selectLevel3Idx.toList = (List.range (263 * 4)).map (levelMap 3) ∧
    names.selectLevel4Idx.toList = (List.range (263 * 5)).map (levelMap 4) ∧
    names.selectLevel5Idx.toList = (List.range (263 * 6)).map (levelMap 5) ∧
    names.selectLevel6Idx.toList = (List.range (263 * 7)).map (levelMap 6) ∧
    names.selectLevel7Idx.toList = (List.range (263 * 8)).map (levelMap 7) := by
  decide +kernel

/-- The sizes of the steps' index maps. -/
theorem stepSizes : names.rows0To262Idx.size = 263 ∧ names.selectLevel1Idx.size = 263 * 2 ∧
    names.selectLevel2Idx.size = 263 * 3 ∧ names.selectLevel3Idx.size = 263 * 4 ∧
    names.selectLevel4Idx.size = 263 * 5 ∧ names.selectLevel5Idx.size = 263 * 6 ∧
    names.selectLevel6Idx.size = 263 * 7 ∧ names.selectLevel7Idx.size = 263 * 8 ∧
    names.rowsNextIdx.size = 2104 := by
  decide +kernel

/-- The native program at the ROM parameters has these facts. -/
instance : MldsaHSelect program where
  sibOutP0_bitView := by shape_decide
  sibOutP1_bitView := by shape_decide
  selectThreshold_bitView := by shape_decide
  selectPreds_core := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  selectJ_typed := List.mem_cons.2 (Or.inl rfl)
  selectStart_body := ShapeFacts.predicate_h2c_2esample_2eselect_2estart_body
  selectStep_body := ShapeFacts.predicate_h2c_2esample_2eselect_2estep_body
  selectRoute_body := ShapeFacts.predicate_h2c_2esample_2eselect_2eroute_body
  selectThresholds_eq :=
      ShapeFacts.expr_h2c_2esample_2eselect_2estart_2eshape_2eleft_2efirst_2efirst_eq
  selectThresholdRows_eq :=
      ShapeFacts.expr_h2c_2esample_2eselect_2estep_2eshape_2eleft_2esecond_2efirst_eq
  selectStreamBits_eq := ShapeFacts.expr_h2c_2esample_2eselect_2eroute_2eshape_2eleft_2efirst_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_2eshared_2eargument0_eq
  selectAccept_eq := ShapeFacts.expr_h2c_2esample_2eselect_2eroute_2eshape_2eleft_2efirst_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_eq
  selection_eq :=
      ShapeFacts.expr_h2c_2esample_2eselect_2eroute_2eshape_2eleft_2efirst_2efirst_2efirst_eq
  selectionRows_eq := ShapeFacts.expr_h2c_2esample_2eselect_2estep_2eshape_2eleft_2esecond_2esecond_2efirst_2esecond_2efirst_2efirst_eq
  selectThrBit0_eq := ShapeFacts.expr_h2c_2esample_2eselect_2estep_2eshape_2eleft_2esecond_2esecond_2efirst_2esecond_2efirst_2esecond_2esecond_2eshared_2esecond_2eshared_2esecond_eq
  selectAnd01_eq := ShapeFacts.expr_h2c_2esample_2eselect_2estep_2eshape_2eleft_2esecond_2esecond_2efirst_2esecond_2efirst_2esecond_2esecond_2eshared_2esecond_eq
  selectThrBit2_eq := ShapeFacts.expr_h2c_2esample_2eselect_2estep_2eshape_2eleft_2esecond_2esecond_2efirst_2esecond_2efirst_2esecond_2esecond_2eshared_2efirst_2esecond_eq
  selectAnd03_eq := ShapeFacts.expr_h2c_2esample_2eselect_2estep_2eshape_2eleft_2esecond_2esecond_2efirst_2esecond_2efirst_2esecond_2esecond_eq
  selectThrBit4_eq := ShapeFacts.expr_h2c_2esample_2eselect_2estep_2eshape_2eleft_2esecond_2esecond_2efirst_2esecond_2efirst_2esecond_2efirst_2esecond_2eshared_2esecond_eq
  selectAnd45_eq := ShapeFacts.expr_h2c_2esample_2eselect_2estep_2eshape_2eleft_2esecond_2esecond_2efirst_2esecond_2efirst_2esecond_2efirst_2esecond_eq
  selectExprs_lt := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  selConstsA := by
    shape_decide
  jFacts := by
    shape_decide
  selLens := by shape_decide
  stepConsts := by
    shape_decide
  routeConsts := by
    shape_decide
  routeLens := by shape_decide
  thresholdLowPairsIdx_eq := rfl
  identity264Idx_eq := rfl
  dupPairsIdx_eq := rfl
  thresholdDecodeIdx_eq := rfl
  first8Idx_eq := rfl
  streamFrom64Idx_eq := rfl
  first39Idx_eq := rfl
  rows39To263Idx_eq := rfl
  from312Idx_eq := rfl
  topBitsIdx_eq := rfl
  zeros264Idx_eq := rfl
  identity2112Idx_eq := rfl
  perByteUIdx_eq := rfl
  broadcast39Idx_eq := rfl
  identity312Idx_eq := rfl
  perByteU39Idx_eq := rfl
  rowsNextIdx_toList := rowsNextIdx_toList
  rowsPrevIdx_toList := rowsPrevIdx_toList
  rows0To262Idx_toList := rows0To262Idx_toList
  selectCols_toList := selectCols_toList
  selectLevels_toList := selectLevels_toList
  stepSizes := stepSizes

open GF2_128Exec in
/-- **The embedding basis as spread products**: entry `j + 1` of the basis constant
(`gf16Basis`) is entry `j` times `g`. -/
theorem gf16Basis_chain : ∀ j < 7, gf2_128Exec.mul
    (gf2_128Exec.ofBits (BitVec.ofNat 128 ((program.constEntries names.gf16Basis).getD j 0)).toNat)
    (gf2_128Exec.ofBits gf2_128SubfieldGenBV.toNat) =
    gf2_128Exec.ofBits (BitVec.ofNat 128 ((program.constEntries names.gf16Basis).getD (j + 1)
        0)).toNat := by
  shape_decide

open GF2_128Exec in
/-- **Entry `j` of the basis constant is `g^j`** (`gf16Basis_chain`, from entry `0 = 1`). -/
theorem gf16Basis_eq_pow : ∀ j < 8,
    gf2_128OfNat ((program.constEntries names.gf16Basis).getD j 0) = gf2_128SubfieldGen ^ j
  | 0, _ => by rw [MldsaHSelect.routeConsts.2.2.1, gf2_128OfNat_one, pow_zero]
  | j + 1, hj => by
    have hmul := gfMul_eq_of_spread (gf16Basis_chain j (by omega))
    have := congrArg gf2_128OfBitVec hmul
    rw [gf2_128OfBitVec_gfMul, gf2_128OfBitVec_subfieldGenBV] at this
    change gf2_128OfNat _ * _ = gf2_128OfNat _ at this
    rw [← this, gf16Basis_eq_pow j (by omega), pow_succ]

end ROM

/-- **The program-and-field facts of domain `H` SampleInBall's selection reads**: entry `j < 8` of
the basis constant (`gf16Basis`) decodes to the selection field's embedding basis `e_j`. Each
program and field instantiates it once. -/
class MldsaHConstsSelect (program : RealizedProgram) [N : MldsaNNames program] (FH :
    RealizedProgram.FieldInterp) [HField FH] : Prop where
  /-- Entry `j < 8` of the basis constant is `e_j`. -/
  gf16Basis_decode : ∀ j (hj : j < 8), FH.decode ((program.constEntries N.gf16Basis).getD j 0) =
    (HField.sel (FH := FH)).e ⟨j, by change j < 16; omega⟩

/-- The native program at the ROM parameters, over `GF(2^128)`: entry `j` of the basis constant is
`g^j = e_j`. -/
instance : MldsaHConstsSelect Generated.MLDSA44.Native.ROMParams.Program.program
    RealizedProgram.gf128 where
  gf16Basis_decode j hj := gf16Basis_eq_pow j hj

set_option linter.unusedSectionVars false

variable {program : RealizedProgram} [N : MldsaNNames program] [MldsaHSelect program] {F0 FH :
    RealizedProgram.FieldInterp} [HField FH]
  [MldsaHConstsSelect program FH]

set_option hygiene false in
local notation "interp" => RealizedProgram.mldsaInterpOf F0 FH

/-! ## The program's data -/

/-- A shared expression of the selection is in the table. -/
theorem selectExpr_lt {r : RealizedProgram.ExprId} (hr : r ∈ [N.selectThresholds,
    N.selectThresholdRows,
    N.selectStreamBits, N.selectAccept, N.selection, N.selectionRows, N.selectThrBit0,
        N.selectAnd01,
    N.selectThrBit2, N.selectAnd03, N.selectThrBit4, N.selectAnd45]) : (r : ℕ) <
        program.exprs.length :=
  MldsaHSelect.selectExprs_lt r hr

/-- A predicate of the selection holds where domain `H`'s core holds. -/
theorem selectPred_holds {e : program.Env interp} (hs : HSatCore e) {p : RealizedProgram.PredId}
    (hp : p ∈ [N.selectStart, N.selectStep, N.selectRoute]) :
    program.HoldsAt e (program.predicate p).body :=
  hs.preds p (MldsaHSelect.selectPreds_core p hp).1 (MldsaHSelect.selectPreds_core p hp).2

instance charP_interp1 : CharP (interp 1).K 2 := HField.charTwo

/-! ## Readings -/

/-- **The SampleInBall stream's bytes** (`h2c.sib.out`). -/
def sibByte (rd : program.Valuation interp) : Fin (264 + 8) → BitWires (interp 1).K 8 :=
  Falcon512.HashCircuit.byteWires (sibBits rd)

/-- **The candidate bytes**: bytes `8 … 271` of the stream (`HashCircuit.candidates`). -/
def candBits (rd : program.Valuation interp) : Fin 264 → BitWires (interp 1).K 8 :=
  HashCircuit.candidates (sibByte rd)

/-- **The selected bytes** (`h2c.sample.select.j`, `selectJ`, `39 × 8` bits). -/
def jBits (rd : program.Valuation interp) (j : Fin 39) : BitWires (interp 1).K 8 :=
  fun b => program.evalE rd 1 (.leaf N.selectJ) (8 * j + b)

/-- **The committed low threshold bits** (`h2c.sample.select.threshold`, `selectThreshold`, `264 ×
    6`). -/
def lowThr (rd : program.Valuation interp) (i : Fin 264) :
    BitWires (interp 1).K (SelectFirstTau.lowBits 39) :=
  fun b => program.evalE rd 1 (.leaf N.selectThreshold) (6 * i + b)

/-- **The decoded thresholds** (the shared expression `selectThresholds`, `264 × 8` bits). -/
def thrBits (rd : program.Valuation interp) (i : Fin 264) : BitWires (interp 1).K 8 :=
  fun b => program.evalE rd 1 (.ref N.selectThresholds) (8 * i + b)

/-- **`δ` of the selection** (`h2c.sample.select.delta`, `sampleSelectDeltaValue`). -/
def selDelta (rd : program.Valuation interp) : (interp 1).K :=
  program.evalE rd 1 (.leaf N.sampleSelectDeltaValue) 0

theorem lowBits_39 : SelectFirstTau.lowBits 39 = 6 := by decide
theorem highFrom_39 : SelectFirstTau.highFrom 39 = 4 := by decide

/-! The index maps of the thresholds and the acceptance. -/

theorem thresholdLowPairsIdx_entry {i t : ℕ} (hi : i < 264) (ht : t < 2) :
    N.thresholdLowPairsIdx.entry (2 * i + t) = 6 * i + 4 + t := by
  rw [MldsaHSelect.thresholdLowPairsIdx_eq]
  rw [RealizedProgram.IndexMap.entry_rep (c := 2) (fun j => by simp [RealizedProgram.IndexMap.size, RealizedProgram.IdxSeg.shift]) hi ht]
  simp [RealizedProgram.IndexMap.entry, RealizedProgram.IdxSeg.shift, ht]
  omega
theorem identity264Idx_entry {i : ℕ} (hi : i < 264) : N.identity264Idx.entry i = i := by
  rw [MldsaHSelect.identity264Idx_eq]
  simp [RealizedProgram.IndexMap.ofSegs_eq, RealizedProgram.IdxSeg.expand, RealizedProgram.IndexMap.entry, hi]
theorem dupPairsIdx_entry {i t : ℕ} (hi : i < 264) (ht : t < 2) : N.dupPairsIdx.entry (2 * i + t) =
    i := by
  rw [MldsaHSelect.dupPairsIdx_eq]
  rw [RealizedProgram.IndexMap.entry_rep (c := 2) (fun j => by simp [RealizedProgram.IndexMap.size, RealizedProgram.IdxSeg.shift]) hi ht]
  simp [RealizedProgram.IndexMap.entry, RealizedProgram.IdxSeg.shift, ht]
theorem thresholdDecodeIdx_entry {i b : ℕ} (hi : i < 264) (hb : b < 8) :
    N.thresholdDecodeIdx.entry (8 * i + b) = if b < 6 then 6 * i + b else 1584 + 2 * i + (b - 6) :=
        by
  rw [MldsaHSelect.thresholdDecodeIdx_eq]
  rw [RealizedProgram.IndexMap.entry_rep (c := 8) (fun j => by simp [RealizedProgram.IndexMap.size, RealizedProgram.IdxSeg.shift]) hi hb]
  simp only [List.map_cons, List.map_nil, RealizedProgram.IndexMap.entry, RealizedProgram.IdxSeg.shift]
  split_ifs <;> omega


/-- `OR` of bits `4` and `5`. -/
theorem orRange_4_6 (f : ℕ → (interp 1).K) :
    Bits.orRange f 4 (SelectFirstTau.lowBits 39) = Bits.bor (f 4) (f 5) := by
  rw [lowBits_39, Bits.orRange, if_neg (by norm_num), if_neg (by norm_num), Bits.orRange, if_neg (by norm_num),
    if_pos rfl, Bits.orRange, if_neg (by norm_num), if_pos rfl]

/-- **The decoded thresholds are `SelectFirstTau.decode` of the low bits** (the shared expression
`selectThresholds`: the low bits, then the `OR` of low bits `4` and `5` twice). -/
theorem thrBits_eq (rd : program.Valuation interp) (i : Fin 264) :
    thrBits rd i = SelectFirstTau.decode 39 (lowThr rd i) := by
  funext b
  have hb := b.isLt
  have hi := i.isLt
  unfold thrBits
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (selectExpr_lt (program := program)
      (by simp)), MldsaHSelect.selectThresholds_eq, RealizedProgram.evalE_reindex,
    thresholdDecodeIdx_entry hi hb, RealizedProgram.evalE_concat, RealizedProgram.exprLen_leaf,
        (MldsaHSelect.selConstsA (program := program)).2.2.2.2.2.2.1]
  unfold SelectFirstTau.decode
  by_cases h6 : (b : ℕ) < 6
  · rw [if_pos h6, if_pos (by omega), dif_pos (by rw [lowBits_39]; exact h6)]
    rfl
  · rw [if_neg h6, if_neg (by omega), dif_neg (by rw [lowBits_39]; exact h6), highFrom_39,
      orRange_4_6, show 1584 + 2 * (i : ℕ) + (b - 6) - 1584 = 2 * i + (b - 6) by omega,
      RealizedProgram.evalE_reindex, dupPairsIdx_entry hi (by omega), RealizedProgram.evalE_reindex,
          identity264Idx_entry hi,
      RealizedProgram.evalE_logic₁]
    simp only [RealizedProgram.LogicOp.eval, List.headD_cons]
    rw [RealizedProgram.Ops.orTree_two, RealizedProgram.Ops.lor]
    simp only [RealizedProgram.evalE_reindex]
    rw [show (i : ℕ) * 2 + (0 + 0) = 2 * i + 0 by ring, thresholdLowPairsIdx_entry hi (by norm_num),
      show (i : ℕ) * 2 + (0 + 1) = 2 * i + 1 by ring, thresholdLowPairsIdx_entry hi (by norm_num)]
    rw [dif_pos (show (4 : ℕ) < SelectFirstTau.lowBits 39 by decide),
      dif_pos (show (5 : ℕ) < SelectFirstTau.lowBits 39 by decide)]
    simp only [Bits.bor, Bits.bnot]
    rfl


/-! ## The candidates and the acceptance -/


theorem streamFrom64Idx_entry {t : ℕ} (ht : t < 2112) : N.streamFrom64Idx.entry t = 64 + t := by
  rw [MldsaHSelect.streamFrom64Idx_eq]
  simp [RealizedProgram.IndexMap.ofSegs_eq, RealizedProgram.IdxSeg.expand,
      RealizedProgram.IndexMap.entry, ht]
  omega

/-- The zero constant of `H` reads `0`. -/
theorem evalE_zeroH (rd : program.Valuation interp) (h : ∀ i, rd N.zeroH i =
    (interp (program.valueField N.zeroH)).decode ((program.constEntries N.zeroH).getD i 0)) (i : ℕ)
        :
    program.evalE rd 1 (.leaf N.zeroH) i = 0 := by
  rw [RealizedProgram.evalE_leaf, h, (MldsaHSelect.selConstsA (program := program)).2.1]
  have h0 : ([0] : List ℕ).getD i 0 = 0 := by cases i <;> simp
  rw [h0]
  generalize program.valueField N.zeroH = a
  unfold RealizedProgram.castElt
  split
  · rename_i hab
    subst hab
    exact HField.decode_zero
  · rfl

/-- **The stream's bits** (the shared expression `selectStreamBits`): bit `t` is bit `64 + t` of
    `h2c.sib.out`
(the bytes from `8` on of the two squeezed blocks). -/
theorem evalE_selectStreamBits (e : program.Env interp) {t : ℕ} (ht : t < 2112) :
    program.evalE (program.reader e) 1 (.ref N.selectStreamBits) t = sibBits (program.reader e) ⟨64
        + t, by omega⟩ := by
  have hl := (MldsaHSelect.selConstsA (program := program)).2.2.2.2.2.2.2.1
  have hl' := (MldsaHSelect.selConstsA (program := program)).2.2.2.2.2.2.2.2
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (selectExpr_lt (program := program)
      (by simp)),
    MldsaHSelect.selectStreamBits_eq]
  unfold sibBits
  by_cases h1 : t < 1024
  · rw [RealizedProgram.evalE_wiring_part _ _ _ _ _ (j := 0) (k := 64 + t) (by simp)
      (by simp [RealizedProgram.exprLen_leaf, hl] <;> omega)
      (by simp [streamFrom64Idx_entry ht, RealizedProgram.partBase]), if_pos (show 64 + t < 1088
          by omega)]
    rfl
  · rw [RealizedProgram.evalE_wiring_part _ _ _ _ _ (j := 1) (k := t - 1024) (by simp)
      (by simp [RealizedProgram.exprLen_leaf, hl'] <;> omega)
      (by
          simp [streamFrom64Idx_entry ht, RealizedProgram.partBase, RealizedProgram.exprLen_leaf,
            hl] <;> omega),
      if_neg (show ¬ 64 + t < 1088 by omega), show 64 + t - 1088 = t - 1024 by omega]
    rfl

/-- **The candidate bytes' bits** read through the stream's shared expression. -/
theorem candBits_eq (e : program.Env interp) (i : Fin 264) (b : Fin 8) :
    candBits (program.reader e) i b = program.evalE (program.reader e) 1 (.ref N.selectStreamBits)
        (8 * i + b) := by
  rw [evalE_selectStreamBits e (by omega)]
  unfold candBits HashCircuit.candidates sibByte Falcon512.HashCircuit.byteWires
  congr 1
  apply Fin.ext
  change 8 * (8 + (i : ℕ)) + b = 64 + (8 * i + b)
  omega


/-! ## Bits -/

/-- The stream's bits are bits (bit views of the squeezed words). -/
theorem sibBits_bool (e : program.Env interp) (t : Fin (8 * 272)) :
    sibBits (program.reader e) t = 0 ∨ sibBits (program.reader e) t = 1 := by
  unfold sibBits
  split
  · exact RealizedProgram.evalE_leaf_bool_of_isBitView e MldsaHSelect.sibOutP0_bitView 1 _
  · exact RealizedProgram.evalE_leaf_bool_of_isBitView e MldsaHSelect.sibOutP1_bitView 1 _

/-- The candidate bytes are bits. -/
theorem candBits_bool (e : program.Env interp) (i : Fin 264) : AllBool (candBits (program.reader e) i) :=
  fun _ => sibBits_bool e _

/-- The low threshold bits are bits (a bit view). -/
theorem lowThr_bool (e : program.Env interp) (i : Fin 264) : AllBool (lowThr (program.reader e) i) :=
  fun _ => RealizedProgram.evalE_leaf_bool_of_isBitView e MldsaHSelect.selectThreshold_bitView 1 _

/-- The decoded thresholds are bits. -/
theorem thrBits_bool (e : program.Env interp) (i : Fin 264) : AllBool (thrBits (program.reader e) i) := by
  rw [thrBits_eq]
  exact SelectFirstTau.decode_allBool (lowThr_bool e i)

/-- A bit-typed source value of domain `H` (by its node) is `0` or `1` where domain `H`'s core
holds. -/
theorem bool_of_bitTypedH {e : program.Env interp} (hs : HSatCore e) {v : RealizedProgram.ValueId}
    (hv : v ∈ N.hTypedCoreValues)
    (hty : (program.value v).type = .bit) {i : ℕ} (hi : i < (program.value v).size) :
    program.evalE (program.reader e) 1 (.leaf v) i = 0 ∨
      program.evalE (program.reader e) 1 (.leaf v) i = 1 := by
  have h := hs.types v hv i hi
  rw [hty] at h
  exact RealizedProgram.castElt_bool h

/-- The selected bytes are bits where the source program holds (their node type). -/
theorem jBits_bool {e : program.Env interp} (hs : HSatCore e) (j : Fin 39) :
    AllBool (jBits (program.reader e) j) := fun b => by
  obtain ⟨-, -, -, hty, hsz⟩ := MldsaHSelect.jFacts (program := program)
  exact bool_of_bitTypedH hs MldsaHSelect.selectJ_typed hty (by rw [hsz]; omega)

/-! ## The acceptance and the selection -/

/-- **The acceptance** (the shared expression `selectAccept`, `Logic::leq` of the candidate and the
threshold) is `Bits.leVar`. -/
theorem evalE_selectAccept (e : program.Env interp) (i : Fin 264) :
    program.evalE (program.reader e) 1 (.ref N.selectAccept) i =
      Bits.leVar (candBits (program.reader e) i) (thrBits (program.reader e) i) := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (selectExpr_lt (program := program)
      (by simp)), MldsaHSelect.selectAccept_eq, RealizedProgram.evalE_logic]
  simp only [RealizedProgram.LogicOp.eval, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero]
  have hc : ∀ (t : ℕ) (ht : t < 8), program.evalE (program.reader e) 1 (.ref N.selectStreamBits) (i
      * 8 + t) =
      candBits (program.reader e) i ⟨t, ht⟩ := fun t ht => by
    rw [candBits_eq e i ⟨t, ht⟩, Nat.mul_comm]
  have ht : ∀ (t : ℕ) (ht : t < 8), program.evalE (program.reader e) 1 (.ref N.selectThresholds) (i
      * 8 + t) =
      thrBits (program.reader e) i ⟨t, ht⟩ := fun t ht => by
    unfold thrBits
    rw [Nat.mul_comm]
  rw [RealizedProgram.Ops.leqWord_eq_leVar (fun t ht' => by rw [hc t ht']; exact candBits_bool e i _)
    (fun t ht' => by rw [ht t ht']; exact thrBits_bool e i _)]
  have hc' : (fun t : Fin 8 => program.evalE (program.reader e) 1 (.ref N.selectStreamBits) (i * 8 +
      t)) =
      candBits (program.reader e) i := funext fun t => hc t t.isLt
  have ht' : (fun t : Fin 8 => program.evalE (program.reader e) 1 (.ref N.selectThresholds) (i * 8 +
      t)) =
      thrBits (program.reader e) i := funext fun t => ht t t.isLt
  rw [hc', ht']

theorem first39Idx_entry {i : ℕ} (hi : i < 39) : N.first39Idx.entry i = i := by
  rw [MldsaHSelect.first39Idx_eq]
  simp [RealizedProgram.IndexMap.ofSegs_eq, RealizedProgram.IdxSeg.expand, RealizedProgram.IndexMap.entry, hi]
theorem rows39To263Idx_entry {k : ℕ} (hk : k < 225) : N.rows39To263Idx.entry k = 39 + k := by
  rw [MldsaHSelect.rows39To263Idx_eq]
  simp [RealizedProgram.IndexMap.ofSegs_eq, RealizedProgram.IdxSeg.expand, RealizedProgram.IndexMap.entry, hk]
  omega
theorem from312Idx_entry {k : ℕ} (hk : k < 1800) : N.from312Idx.entry k = 312 + k := by
  rw [MldsaHSelect.from312Idx_eq]
  simp [RealizedProgram.IndexMap.ofSegs_eq, RealizedProgram.IdxSeg.expand, RealizedProgram.IndexMap.entry, hk]
  omega
theorem topBitsIdx_entry {k : ℕ} (hk : k < 225) : N.topBitsIdx.entry k = 7 + 8 * k := by
  rw [MldsaHSelect.topBitsIdx_eq]
  simp [RealizedProgram.IndexMap.ofSegs_eq, RealizedProgram.IdxSeg.expand, RealizedProgram.IndexMap.entry, hk]
  omega

/-- The ones constant of the selection (`selectOnes225`) reads `1`. -/
theorem evalE_selectOnes225 (e : program.Env interp) {k : ℕ} (hk : k < 225) :
    program.evalE (program.reader e) 1 (.leaf N.selectOnes225) k = 1 := by
  rw [RealizedProgram.evalE_leaf_of_isConstant e (MldsaHSelect.selConstsA (program :=
      program)).2.2.1,
    RealizedProgram.constRead_of_valueField (MldsaHSelect.selConstsA (program :=
        program)).2.2.2.2.2.1, (MldsaHSelect.selConstsA (program := program)).2.2.2.1,
    List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hk, Option.getD_some]
  exact HField.decode_one

/-- **The selection** (the shared expression `selection`) is `SelectFirstTau.selected`: the
    acceptance,
and from position `39` on the threshold's top bit (`full` its complement). -/
theorem evalE_selection (e : program.Env interp) (i : Fin 264) :
    program.evalE (program.reader e) 1 (.ref N.selection) i =
      SelectFirstTau.selected 39 (candBits (program.reader e)) (thrBits (program.reader e)) i := by
  have hi := i.isLt
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (selectExpr_lt (program := program)
      (by simp)), MldsaHSelect.selection_eq, RealizedProgram.evalE_reindex,
    identity264Idx_entry hi, RealizedProgram.evalE_concat, MldsaHSelect.selLens]
  unfold SelectFirstTau.selected SelectFirstTau.full
  by_cases h39 : (i : ℕ) < 39
  · rw [if_pos h39, if_pos h39, RealizedProgram.evalE_reindex, first39Idx_entry h39,
      show ((i : ℕ)) = ((i : Fin 264) : ℕ) from rfl, evalE_selectAccept]
    simp [Bits.bnot]
  · rw [if_neg h39, if_neg h39, RealizedProgram.evalE_mul, RealizedProgram.evalE_reindex,
      rows39To263Idx_entry (by omega),
      show 39 + ((i : ℕ) - 39) = i by omega, evalE_selectAccept, RealizedProgram.evalE_sub,
          RealizedProgram.evalE_sub,
      evalE_selectOnes225 e (by omega), RealizedProgram.evalE_reindex,
          RealizedProgram.evalE_reindex, topBitsIdx_entry (by omega),
      from312Idx_entry (by omega), show 312 + (7 + 8 * ((i : ℕ) - 39)) = 8 * i + 7 by omega]
    simp only [Bits.bnot]
    rfl


/-! ## `h2c.sample.select.start` and `.step` -/

/-- A constant of `H` reads its entry decoded in domain `H`'s field. -/
theorem evalE_constH (e : program.Env interp) {v : ℕ} (hc : program.isConstant v = true)
    (hf : program.valueField v = 1) (j : ℕ) :
    program.evalE (program.reader e) 1 (.leaf v) j = (interp 1).decode ((program.constEntries v).getD j 0) := by
  rw [RealizedProgram.evalE_leaf_of_isConstant e hc, RealizedProgram.constRead_of_valueField hf]

/-- A replicated `0` reads `0`. -/
theorem getD_replicate_zero (n j : ℕ) : (List.replicate n 0).getD j 0 = 0 := by
  rw [List.getD_eq_getElem?_getD]
  rcases lt_or_ge j n with h | h
  · rw [List.getElem?_replicate, if_pos h, Option.getD_some]
  · rw [List.getElem?_eq_none (by rw [List.length_replicate]; exact h), Option.getD_none]

theorem decode_zero' : (interp 1).decode 0 = 0 := HField.decode_zero

/-- In characteristic two, `a + b = 0` is `a = b`. -/
theorem eq_of_add_eq_zero₂ {a b : (interp 1).K} (h : a + b = 0) : a = b :=
  (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq b)

theorem first8Idx_entry {b : ℕ} (hb : b < 8) : N.first8Idx.entry b = b := by
  rw [MldsaHSelect.first8Idx_eq]
  simp [RealizedProgram.IndexMap.ofSegs_eq, RealizedProgram.IdxSeg.expand, RealizedProgram.IndexMap.entry, hb]

/-- **`h2c.sample.select.start`**: the first threshold is `256 − τ = 217`. -/
theorem initialOk_thr {e : program.Env interp} (hs : HSatCore e) :
    SelectFirstTau.initialOk 39 (thrBits (program.reader e)) = true := by
  have h := selectPred_holds hs (p := N.selectStart) (by simp)
  obtain ⟨_, h264⟩ := MldsaHSelect.selectStart_body (program := program)
  rw [h264] at h
  simp only [SelectFirstTau.initialOk, List.all_eq_true, List.mem_finRange, true_implies,
    Bool.or_eq_true, decide_eq_true_eq, ne_eq]
  intro i
  by_cases h0 : (i : ℕ) = 0
  · right
    intro b
    have hb := b.isLt
    have hh := h b (by
      rw [RealizedProgram.exprLen_add, RealizedProgram.exprLen_reindex]
      rw [MldsaHSelect.first8Idx_eq]
      simp [RealizedProgram.IndexMap.ofSegs_eq, RealizedProgram.IdxSeg.expand, RealizedProgram.IndexMap.size])
    change program.evalE _ (program.domainField N.domainH) _ b = program.evalE _
        (program.domainField N.domainH) _ b
      at hh
    rw [MldsaHCross.domainH_field, RealizedProgram.evalE_add, RealizedProgram.evalE_reindex,
        first8Idx_entry hb,
      evalE_constH e (MldsaHSelect.stepConsts (program := program)).1 (MldsaHSelect.stepConsts
          (program := program)).2.2.2.2.2.2.1,
      evalE_constH e (MldsaHSelect.stepConsts (program := program)).2.2.1 (MldsaHSelect.stepConsts
          (program := program)).2.2.2.2.2.2.2.1, (MldsaHSelect.stepConsts (program := program)).2.1,
          (MldsaHSelect.stepConsts (program := program)).2.2.2.1,
      getD_replicate_zero, decode_zero'] at hh
    have hthr := eq_of_add_eq_zero₂ hh
    unfold thrBits
    rw [show 8 * (i : ℕ) + b = b by omega, hthr]
    unfold Bits.constBit
    interval_cases (b : ℕ) <;> first | exact HField.decode_one | exact HField.decode_zero
  · exact Or.inl h0


/-! The index maps of the steps: the rows `0 … 262`, the next rows, the bit columns `c` of a row,
and the levels of the prefix ANDs (level `k` interleaves `k` columns of each row with one more). -/






/-- **One level of the prefix ANDs**: coordinate `(k + 1) i + c` of the level is coordinate `k i + c`
of the previous level below `c = k`, coordinate `i` of the new column at `c = k`. -/
theorem evalE_level (rd : program.Valuation interp) {k : ℕ} {idx : RealizedProgram.IndexMap} {A B : RealizedProgram.Expr}
    (hidx : idx.toList = (List.range (263 * (k + 1))).map (levelMap k))
    (hA : program.exprLen A = 263 * k) {i c : ℕ} (hi : i < 263) (hc : c ≤ k) :
    program.evalE rd 1 (.reindex idx (.concat A B)) ((k + 1) * i + c) =
      if c < k then program.evalE rd 1 A (k * i + c) else program.evalE rd 1 B i := by
  have hn : (k + 1) * i + c < 263 * (k + 1) := by nlinarith
  have hdiv : ((k + 1) * i + c) / (k + 1) = i := by
    rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]
  have hmod : ((k + 1) * i + c) % (k + 1) = c := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  rw [RealizedProgram.evalE_reindex, RealizedProgram.IndexMap.entry_of_toList hidx hn, RealizedProgram.evalE_concat, hA]
  unfold levelMap
  rw [hdiv, hmod]
  by_cases hck : c < k
  · rw [if_pos hck, if_pos hck, if_pos (by nlinarith)]
  · rw [if_neg hck, if_neg hck, if_neg (by omega), Nat.add_sub_cancel_left]


variable (program) in
/-- **The index map of level `k`** of the prefix ANDs (`k = 1 … 7`). -/
def levelIdx : ℕ → RealizedProgram.IndexMap
  | 1 => N.selectLevel1Idx
  | 2 => N.selectLevel2Idx
  | 3 => N.selectLevel3Idx
  | 4 => N.selectLevel4Idx
  | 5 => N.selectLevel5Idx
  | 6 => N.selectLevel6Idx
  | _ => N.selectLevel7Idx

variable (program) in
/-- **The column level `k` adds**: the selection times the AND of the threshold's bits below `k`
(the shared expressions `selectThrBit0` … `selectAnd45`). -/
def levelCol : ℕ → RealizedProgram.Expr
  | 1 => .reindex N.rows0To262Idx (.mul (.ref N.selectionRows) (.ref N.selectThrBit0))
  | 2 => .reindex N.rows0To262Idx (.mul (.ref N.selectionRows) (.ref N.selectAnd01))
  | 3 => .reindex N.rows0To262Idx (.mul (.ref N.selectionRows) (.mul (.ref N.selectThrBit2) (.ref
      N.selectAnd01)))
  | 4 => .reindex N.rows0To262Idx (.mul (.ref N.selectionRows) (.ref N.selectAnd03))
  | 5 => .reindex N.rows0To262Idx (.mul (.ref N.selectionRows) (.mul (.ref N.selectThrBit4) (.ref
      N.selectAnd03)))
  | 6 => .reindex N.rows0To262Idx (.mul (.ref N.selectionRows) (.mul (.ref N.selectAnd45) (.ref
      N.selectAnd03)))
  | _ => .reindex N.rows0To262Idx (.mul (.ref N.selectionRows) (.mul (.mul (.reindex N.selectCol6Idx
      (.ref N.selectThresholdRows)) (.ref N.selectAnd45)) (.ref N.selectAnd03)))

variable (program) in
/-- **Level `k` of the prefix ANDs**: level `1` the selection, level `k + 1` interleaving level `k`
with `levelCol k`. -/
def chain : ℕ → RealizedProgram.Expr
  | 0 => .reindex N.rows0To262Idx (.ref N.selectionRows)
  | 1 => .reindex N.rows0To262Idx (.ref N.selectionRows)
  | k + 2 => .reindex (levelIdx program (k + 1)) (.concat (chain (k + 1)) (levelCol program (k +
      1)))

theorem levelIdx_toList {k : ℕ} (h1 : 1 ≤ k) (h7 : k ≤ 7) :
    (levelIdx program k).toList = (List.range (263 * (k + 1))).map (levelMap k) := by
  obtain ⟨h63, h65, h67, h69, h71, h73, h75⟩ := MldsaHSelect.selectLevels_toList (program :=
      program)
  interval_cases k <;> assumption

theorem levelIdx_size {k : ℕ} (h1 : 1 ≤ k) (h7 : k ≤ 7) : (levelIdx program k).size = 263 * (k + 1)
    := by
  obtain ⟨-, h63, h65, h67, h69, h71, h73, h75, -⟩ := MldsaHSelect.stepSizes (program := program)
  interval_cases k <;> assumption

theorem exprLen_chain : ∀ {k : ℕ}, 1 ≤ k → k ≤ 8 → program.exprLen (chain program k) = 263 * k
  | 1, _, _ => by
    rw [chain, RealizedProgram.exprLen_reindex, (MldsaHSelect.stepSizes (program := program)).1]
  | k + 2, _, h8 => by
    rw [chain, RealizedProgram.exprLen_reindex]
    exact levelIdx_size (by omega) (by omega)

/-- **The prefix ANDs read by level `k`**: below level `k`, coordinate `k i + b` of level `k` is
coordinate `i` of the column level `b` added, or of the selection at `b = 0`. -/
theorem evalE_chain (rd : program.Valuation interp) {i : ℕ} (hi : i < 263) :
    ∀ {k : ℕ}, 1 ≤ k → k ≤ 8 → ∀ {b : ℕ}, b < k →
      program.evalE rd 1 (chain program k) (k * i + b) =
        if b = 0 then program.evalE rd 1 (.reindex N.rows0To262Idx (.ref N.selectionRows)) i
        else program.evalE rd 1 (levelCol program b) i
  | 1, _, _, b, hb => by
    obtain rfl : b = 0 := by omega
    rw [chain, if_pos rfl, Nat.one_mul, Nat.add_zero]
  | k + 2, _, h8, b, hb => by
    have hk := @evalE_chain rd i hi (k + 1) (by omega) (by omega)
    rw [chain, show k + 2 = (k + 1) + 1 from rfl, evalE_level rd (levelIdx_toList (by omega) (by omega))
      (exprLen_chain (by omega) (by omega)) hi (by omega)]
    by_cases hbk : b < k + 1
    · rw [if_pos hbk]
      exact hk hbk
    · obtain rfl : b = k + 1 := by omega
      rw [if_neg hbk, if_neg (by omega)]


/-! ### The columns of the prefix ANDs -/

/-- **Bit `c` of threshold `i`** (the shared expression `selectThresholds` at `8 i + c`). -/
def thrAt (rd : program.Valuation interp) (i c : ℕ) : (interp 1).K :=
  program.evalE rd 1 (.ref N.selectThresholds) (8 * i + c)

theorem thrBits_apply (rd : program.Valuation interp) (i : Fin 264) (c : Fin 8) :
    thrBits rd i c = thrAt rd i c := rfl

section Columns

variable (e : program.Env interp) {i : ℕ} (hi : i < 263)
include hi

/-- The threshold of row `i` read through the steps' row view (`selectThresholdRows`). -/
theorem evalE_selectThresholdRows {b : ℕ} (hb : b < 8) :
    program.evalE (program.reader e) 1 (.ref N.selectThresholdRows) (8 * i + b) = thrAt
        (program.reader e) i b := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (selectExpr_lt (program := program)
      (by simp)), MldsaHSelect.selectThresholdRows_eq, RealizedProgram.evalE_reindex,
    RealizedProgram.IndexMap.entry_of_toList MldsaHSelect.rowsPrevIdx_toList (by omega)]
  rfl

/-- Column `c` of row `i` of the thresholds. -/
theorem evalE_col {idx : RealizedProgram.IndexMap} {c : ℕ}
    (hidx : idx.toList = (List.range 263).map (fun n => 8 * n + c)) (hc : c < 8) :
    program.evalE (program.reader e) 1 (.reindex idx (.ref N.selectThresholdRows)) i = thrAt
        (program.reader e) i c := by
  rw [RealizedProgram.evalE_reindex, RealizedProgram.IndexMap.entry_of_toList hidx hi,
      evalE_selectThresholdRows e hi hc]

theorem evalE_selectionRows : program.evalE (program.reader e) 1 (.ref N.selectionRows) i =
    program.evalE (program.reader e) 1 (.ref N.selection) i := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (selectExpr_lt (program := program)
      (by simp)), MldsaHSelect.selectionRows_eq, RealizedProgram.evalE_reindex,
    RealizedProgram.IndexMap.entry_of_toList MldsaHSelect.rows0To262Idx_toList hi]

theorem evalE_selectThrBit0 :
    program.evalE (program.reader e) 1 (.ref N.selectThrBit0) i = thrAt (program.reader e) i 0 := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (selectExpr_lt (program := program)
      (by simp)), MldsaHSelect.selectThrBit0_eq,
    evalE_col e hi (MldsaHSelect.selectCols_toList (program := program)).1 (by norm_num)]

theorem evalE_selectAnd01 : program.evalE (program.reader e) 1 (.ref N.selectAnd01) i =
    thrAt (program.reader e) i 1 * thrAt (program.reader e) i 0 := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (selectExpr_lt (program := program)
      (by simp)), MldsaHSelect.selectAnd01_eq, RealizedProgram.evalE_mul,
    evalE_col e hi (MldsaHSelect.selectCols_toList (program := program)).2.1 (by norm_num),
        evalE_selectThrBit0 e hi]

theorem evalE_selectThrBit2 :
    program.evalE (program.reader e) 1 (.ref N.selectThrBit2) i = thrAt (program.reader e) i 2 := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (selectExpr_lt (program := program)
      (by simp)), MldsaHSelect.selectThrBit2_eq,
    evalE_col e hi (MldsaHSelect.selectCols_toList (program := program)).2.2.1 (by norm_num)]

theorem evalE_selectAnd03 : program.evalE (program.reader e) 1 (.ref N.selectAnd03) i =
    thrAt (program.reader e) i 3 * thrAt (program.reader e) i 2 *
      (thrAt (program.reader e) i 1 * thrAt (program.reader e) i 0) := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (selectExpr_lt (program := program)
      (by simp)), MldsaHSelect.selectAnd03_eq, RealizedProgram.evalE_mul,
    RealizedProgram.evalE_mul, evalE_col e hi (MldsaHSelect.selectCols_toList (program :=
        program)).2.2.2.1 (by norm_num), evalE_selectThrBit2 e hi,
    evalE_selectAnd01 e hi]

theorem evalE_selectThrBit4 :
    program.evalE (program.reader e) 1 (.ref N.selectThrBit4) i = thrAt (program.reader e) i 4 := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (selectExpr_lt (program := program)
      (by simp)), MldsaHSelect.selectThrBit4_eq,
    evalE_col e hi (MldsaHSelect.selectCols_toList (program := program)).2.2.2.2.1 (by norm_num)]

theorem evalE_selectAnd45 : program.evalE (program.reader e) 1 (.ref N.selectAnd45) i =
    thrAt (program.reader e) i 5 * thrAt (program.reader e) i 4 := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (selectExpr_lt (program := program)
      (by simp)), MldsaHSelect.selectAnd45_eq, RealizedProgram.evalE_mul,
    evalE_col e hi (MldsaHSelect.selectCols_toList (program := program)).2.2.2.2.2.1 (by norm_num),
        evalE_selectThrBit4 e hi]

/-- **The column level `b` adds** is the selection times the AND of the threshold's bits below
`b` (`Bits.increment`'s carry). -/
theorem evalE_levelCol {b : ℕ} (hb1 : 1 ≤ b) (hb : b < 8) :
    program.evalE (program.reader e) 1 (levelCol program b) i =
      program.evalE (program.reader e) 1 (.ref N.selection) i *
        ∏ j : Fin 8, if (j : ℕ) < b then thrAt (program.reader e) i j else 1 := by
  rw [Fin.prod_univ_eight]
  interval_cases b <;>
    simp only [levelCol, RealizedProgram.evalE_reindex, RealizedProgram.IndexMap.entry_of_toList
        MldsaHSelect.rows0To262Idx_toList hi,
      RealizedProgram.evalE_mul, evalE_selectionRows e hi, evalE_selectThrBit0 e hi,
          evalE_selectAnd01 e hi,
      evalE_selectThrBit2 e hi, evalE_selectAnd03 e hi, evalE_selectThrBit4 e hi, evalE_selectAnd45
          e hi,
      evalE_col e hi (MldsaHSelect.selectCols_toList (program := program)).2.2.2.2.2.2
          (by norm_num)] <;>
    norm_num <;> first | ring1 | (left; ring1)

end Columns


/-! ### The steps -/

/-- **`h2c.sample.select.step`**: the next threshold is the threshold plus the prefix ANDs' flips
(`chain 8`). -/
theorem selectStep_chain : ∃ t, (program.predicate N.selectStep).body = .equal N.domainH (.add
    (.reindex N.rowsNextIdx (.ref N.selectThresholds))
    (.add (.ref N.selectThresholdRows) (chain program 8))) (.leaf N.selectZeros2104) t :=
  MldsaHSelect.selectStep_body (program := program)

/-- The zeros of the steps (`selectZeros2104`) read `0`. -/
theorem evalE_selectZeros2104 (e : program.Env interp) (j : ℕ) : program.evalE (program.reader e) 1
    (.leaf N.selectZeros2104) j = 0 := by
  rw [evalE_constH e (MldsaHSelect.stepConsts (program := program)).2.2.2.2.1
      (MldsaHSelect.stepConsts (program := program)).2.2.2.2.2.2.2.2, (MldsaHSelect.stepConsts
      (program := program)).2.2.2.2.2.1,
    getD_replicate_zero]
  exact HField.decode_zero

/-- **The threshold recurrence** at row `i < 263`, bit `b`: the next threshold's bit is the bit
plus the selection times the carry. -/
theorem thr_succ {e : program.Env interp} (hs : HSatCore e) {i b : ℕ} (hi : i < 263)
    (hb : b < 8) :
    thrAt (program.reader e) (i + 1) b = thrAt (program.reader e) i b +
      program.evalE (program.reader e) 1 (.ref N.selection) i *
        ∏ j : Fin 8, if (j : ℕ) < b then thrAt (program.reader e) i j else 1 := by
  have h := selectPred_holds hs (p := N.selectStep) (by simp)
  obtain ⟨_, h265⟩ := selectStep_chain (program := program)
  rw [h265] at h
  have hh := h (8 * i + b) (by
    rw [RealizedProgram.exprLen_add, RealizedProgram.exprLen_reindex, (MldsaHSelect.stepSizes
        (program := program)).2.2.2.2.2.2.2.2]
    omega)
  change program.evalE _ (program.domainField N.domainH) _ _ =
    program.evalE _ (program.domainField N.domainH) _ _ at hh
  rw [MldsaHCross.domainH_field, evalE_selectZeros2104, RealizedProgram.evalE_add,
      RealizedProgram.evalE_add, RealizedProgram.evalE_reindex,
    RealizedProgram.IndexMap.entry_of_toList MldsaHSelect.rowsNextIdx_toList (by omega),
        evalE_selectThresholdRows e hi hb,
    evalE_chain _ hi (by norm_num) le_rfl hb] at hh
  have hnext : thrAt (program.reader e) (i + 1) b =
      program.evalE (program.reader e) 1 (.ref N.selectThresholds) (8 + (8 * i + b)) := by
    unfold thrAt
    congr 1
    ring
  rw [hnext]
  have hsel : program.evalE (program.reader e) 1 (.reindex N.rows0To262Idx (.ref N.selectionRows)) i
      =
      program.evalE (program.reader e) 1 (.ref N.selection) i := by
    rw [RealizedProgram.evalE_reindex, RealizedProgram.IndexMap.entry_of_toList
        MldsaHSelect.rows0To262Idx_toList hi, evalE_selectionRows e hi]
  by_cases hb0 : b = 0
  · subst hb0
    rw [if_pos rfl, hsel] at hh
    have := eq_of_add_eq_zero₂ hh
    rw [this]
    simp
  · rw [if_neg hb0, evalE_levelCol e hi (by omega) hb] at hh
    exact eq_of_add_eq_zero₂ hh

/-- **`h2c.sample.select.step` is `SelectFirstTau.stepOk`**: the next threshold is
`mux(selected, thr + 1, thr)` bitwise (characteristic two: the carry's `XOR` is `+`). -/
theorem stepOk_thr {e : program.Env interp} (hs : HSatCore e) :
    SelectFirstTau.stepOk 39 (candBits (program.reader e)) (thrBits (program.reader e)) = true := by
  simp only [SelectFirstTau.stepOk, List.all_eq_true, List.mem_finRange, true_implies]
  intro i
  split_ifs with h
  · simp only [List.all_eq_true, List.mem_finRange, true_implies, decide_eq_true_eq]
    intro b
    have hb := b.isLt
    rw [← evalE_selection, thrBits_apply]
    change thrAt (program.reader e) ((i : ℕ) + 1) b = _
    rw [thr_succ hs (by omega) hb]
    unfold SelectFirstTau.next SelectScan.mux Bits.increment Bits.bxor
    have h2 : (2 : (interp 1).K) = 0 := CharTwo.two_eq_zero
    simp only [thrBits_apply]
    linear_combination (program.evalE (program.reader e) 1 (.ref N.selection) i *
      thrAt (program.reader e) i b *
        ∏ j : Fin 8, if (j : ℕ) < (b : ℕ) then thrAt (program.reader e) i j else 1) * h2
  · rfl


/-! ## `h2c.sample.select.route` -/

/-- **The selection field of domain `H`** (`HField.sel`). -/
abbrev selF : SelectionField (interp 1).K 264 := HField.sel

theorem selF_X : (interp 1).decode 2 = selF.X := HField.decode_two

/-- **Entry `u < 8` of the basis constant** (`gf16Basis`) is the embedding basis `e_u`. -/
theorem evalE_gf16Basis (e : program.Env interp) {u : ℕ} (hu : u < 8) :
    program.evalE (program.reader e) 1 (.leaf N.gf16Basis) u = selF.e ⟨u, by change u < 16; omega⟩
        := by
  rw [evalE_constH e (MldsaHSelect.routeConsts (program := program)).1 (MldsaHSelect.routeConsts
      (program := program)).2.1, MldsaHConstsSelect.gf16Basis_decode u hu]

theorem identity2112Idx_entry {t : ℕ} (ht : t < 2112) : N.identity2112Idx.entry t = t := by
  rw [MldsaHSelect.identity2112Idx_eq]
  simp [RealizedProgram.IndexMap.ofSegs_eq, RealizedProgram.IdxSeg.expand, RealizedProgram.IndexMap.entry, ht]
theorem perByteUIdx_entry {i u : ℕ} (hi : i < 264) (hu : u < 8) : N.perByteUIdx.entry (8 * i + u) =
    u := by
  rw [MldsaHSelect.perByteUIdx_eq]
  rw [RealizedProgram.IndexMap.entry_rep (c := 8) (fun j => by simp [RealizedProgram.IndexMap.size, RealizedProgram.IdxSeg.shift]) hi hu]
  simp [RealizedProgram.IndexMap.entry, RealizedProgram.IdxSeg.shift, hu]
theorem identity312Idx_entry {t : ℕ} (ht : t < 312) : N.identity312Idx.entry t = t := by
  rw [MldsaHSelect.identity312Idx_eq]
  simp [RealizedProgram.IndexMap.ofSegs_eq, RealizedProgram.IdxSeg.expand, RealizedProgram.IndexMap.entry, ht]
theorem perByteU39Idx_entry {j u : ℕ} (hj : j < 39) (hu : u < 8) : N.perByteU39Idx.entry (8 * j + u)
    = u := by
  rw [MldsaHSelect.perByteU39Idx_eq]
  rw [RealizedProgram.IndexMap.entry_rep (c := 8) (fun j => by simp [RealizedProgram.IndexMap.size, RealizedProgram.IdxSeg.shift]) hj hu]
  simp [RealizedProgram.IndexMap.entry, RealizedProgram.IdxSeg.shift, hu]
theorem zeros264Idx_entry {i : ℕ} (hi : i < 264) : N.zeros264Idx.entry i = 0 := by
  rw [MldsaHSelect.zeros264Idx_eq]
  simp [RealizedProgram.IndexMap.ofSegs_eq, RealizedProgram.IdxSeg.expand, RealizedProgram.IndexMap.entry, hi]
theorem broadcast39Idx_entry {j : ℕ} (hj : j < 39) : N.broadcast39Idx.entry j = 0 := by
  rw [MldsaHSelect.broadcast39Idx_eq]
  simp [RealizedProgram.IndexMap.ofSegs_eq, RealizedProgram.IdxSeg.expand, RealizedProgram.IndexMap.entry, hj]

/-- **An embedding of eight bits through the basis constant** (`sum 8` of the bits times the
basis constant `gf16Basis`): `F.embedBits` of the bits. -/
theorem evalE_embed8 (e : program.Env interp) {V : RealizedProgram.Expr} {i : ℕ} {idxA idxB : RealizedProgram.IndexMap}
    {n : ℕ} (hi : i < n)
    (hA : ∀ t < 8 * n, idxA.entry t = t) (hB : ∀ u < 8, idxB.entry (8 * i + u) = u)
    {bits : BitWires (interp 1).K 8}
    (hbits : ∀ u : Fin 8, program.evalE (program.reader e) 1 V (8 * i + u) = bits u) :
    program.evalE (program.reader e) 1
        (.apply (.sum 8) (.mul (.reindex idxA V) (.reindex idxB (.leaf N.gf16Basis)))) i =
      selF.embedBits (by decide) bits := by
  rw [RealizedProgram.evalE_apply_sum]
  unfold SelectionField.embedBits
  refine Finset.sum_congr rfl fun u _ => ?_
  have hu := u.isLt
  rw [RealizedProgram.evalE_mul, RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex,
    show i * 8 + (u : ℕ) = 8 * i + u by ring, hA _ (by omega), hB u hu, hbits u, evalE_gf16Basis e
        hu]
  rfl


/-- **The claimed outputs' labels** (the constant `selectLabels`): entry `j` is the embedding of
`256 − τ + j = 217 + j`. -/
theorem evalE_selectLabels (e : program.Env interp) {j : ℕ} (hj : j < 39) :
    program.evalE (program.reader e) 1 (.leaf N.selectLabels) j = selF.embed (256 - 39 + j) := by
  rw [evalE_constH e (MldsaHSelect.routeConsts (program := program)).2.2.2.1
      (MldsaHSelect.routeConsts (program := program)).2.2.2.2.1, (MldsaHSelect.routeConsts (program
      := program)).2.2.2.2.2.2.2.2 j hj,
    RealizedProgram.decode_xorSel, SelectionField.embed_of_lt_256 _ (by omega)]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [MldsaHConstsSelect.gf16Basis_decode u u.isLt]

/-- The constant `1` (`constOneH`) reads `1`. -/
theorem evalE_constOneH (e : program.Env interp) : program.evalE (program.reader e) 1 (.leaf
    N.constOneH) 0 = 1 := by
  rw [evalE_constH e (MldsaHSelect.routeConsts (program := program)).2.2.2.2.2.1
      (MldsaHSelect.routeConsts (program := program)).2.2.2.2.2.2.1, (MldsaHSelect.routeConsts
      (program := program)).2.2.2.2.2.2.2.1]
  exact HField.decode_one


/-- **A route predicate is `SelectFirstTau.fingerprintOk`** at its challenge value `v`: where the
predicate `p`, of body the route's at `v` (`selectRouteLhs`), holds, in characteristic two the
candidates' product over the selected positions and the claims' product agree at `v`'s value
(`h2c.sample.select.route` at `sampleSelectDeltaValue`, its redraw's copy at the copy's value). -/
theorem fingerprintOk_routeAt {e : program.Env interp} {p : RealizedProgram.PredId}
    {v : RealizedProgram.ValueId} (hp : program.HoldsAt e (program.predicate p).body)
    (hbody : ∃ t, (program.predicate p).body = .equal N.domainH (selectRouteLhs program v)
      (.leaf N.zeroH) t) :
    SelectFirstTau.fingerprintOk selF 39 (candBits (program.reader e)) (jBits (program.reader e))
      (thrBits (program.reader e)) (program.evalE (program.reader e) 1 (.leaf v) 0) = true := by
  have h36 := fun i => RealizedProgram.reader_of_constant e (RealizedProgram.kind_of_isConstant
      (MldsaHSelect.selConstsA (program := program)).1) i
  have h := hp
  obtain ⟨_, h266⟩ := hbody
  rw [h266, selectRouteLhs] at h
  -- The operand's length is its index map's, whatever value it reindexes.
  have hlen : program.exprLen (.reindex N.zeros264Idx (.leaf v)) = 264 :=
    MldsaHSelect.routeLens (program := program)
  have h0 := h 0 (by
    rw [RealizedProgram.exprLen_add, RealizedProgram.exprLen_prod, RealizedProgram.exprLen_mux, RealizedProgram.exprLen_add,
      hlen]
    norm_num)
  change program.evalE _ (program.domainField N.domainH) (.prod 264 _) 0 +
    program.evalE _ (program.domainField N.domainH) (.prod 39 _) 0 =
      program.evalE _ (program.domainField N.domainH) _ 0 at h0
  rw [MldsaHCross.domainH_field, RealizedProgram.evalE_prod, RealizedProgram.evalE_prod,
      List.prod_map_range,
    List.prod_map_range, evalE_zeroH _ h36] at h0
  unfold SelectFirstTau.fingerprintOk
  rw [decide_eq_true_iff, List.finRange_foldl_mul_eq_prod, List.finRange_foldl_mul_eq_prod]
  refine RealizedProgram.eq_of_add_eq_zero_charTwo (Eq.trans ?_ h0)
  refine congrArg₂ (· + ·) ?_ ?_
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hi := i.isLt
    rw [Nat.zero_mul, Nat.zero_add, RealizedProgram.evalE_mux, evalE_selection e i,
        RealizedProgram.evalE_add,
      RealizedProgram.evalE_reindex, zeros264Idx_entry hi, RealizedProgram.evalE_add,
      evalE_embed8 e hi (fun t ht => identity2112Idx_entry (by omega)) (fun u hu =>
          perByteUIdx_entry hi hu)
        (bits := thrBits (program.reader e) i) (fun u => rfl),
      RealizedProgram.evalE_scale_const,
      evalE_embed8 e hi (fun t ht => identity2112Idx_entry (by omega)) (fun u hu =>
          perByteUIdx_entry hi hu)
        (bits := candBits (program.reader e) i) (fun u => (candBits_eq e i u).symm),
      RealizedProgram.evalE_reindex, zeros264Idx_entry hi, evalE_constOneH, selF_X, SelectScan.mux,
          SelectFirstTau.enc,
      CharTwo.sub_eq_add]
  · refine Finset.prod_congr rfl fun j _ => ?_
    have hj := j.isLt
    rw [Nat.zero_mul, Nat.zero_add, RealizedProgram.evalE_add, RealizedProgram.evalE_reindex,
        broadcast39Idx_entry hj,
      RealizedProgram.evalE_add, evalE_selectLabels e hj, RealizedProgram.evalE_scale_const,
      evalE_embed8 e hj (fun t ht => identity312Idx_entry (by omega)) (fun u hu =>
          perByteU39Idx_entry hj hu)
        (bits := jBits (program.reader e) j) (fun u => rfl),
      selF_X, SelectFirstTau.enc, CharTwo.sub_eq_add]

/-- **`h2c.sample.select.route` is `SelectFirstTau.fingerprintOk`**: in characteristic two the
candidates' product over the selected positions and the claims' product agree at `δ`. -/
theorem fingerprintOk_route {e : program.Env interp} (hs : HSatCore e) :
    SelectFirstTau.fingerprintOk selF 39 (candBits (program.reader e)) (jBits (program.reader e))
      (thrBits (program.reader e)) (selDelta (program.reader e)) = true :=
  fingerprintOk_routeAt (selectPred_holds hs (p := N.selectRoute) (by simp))
    MldsaHSelect.selectRoute_body

/-- **The selection's predicates are the gadget at a route**: where domain `H`'s core holds and a
route predicate `p` at the challenge value `v` holds (`fingerprintOk_routeAt`),
`SelectFirstTau.run` holds on the candidate bytes, the selected bytes, the low threshold bits and
`v`'s value. -/
theorem selectRunAt {e : program.Env interp} (hs : HSatCore e) {p : RealizedProgram.PredId}
    {v : RealizedProgram.ValueId} (hp : program.HoldsAt e (program.predicate p).body)
    (hbody : ∃ t, (program.predicate p).body = .equal N.domainH (selectRouteLhs program v)
      (.leaf N.zeroH) t) :
    SelectFirstTau.run selF 39 (candBits (program.reader e)) (jBits (program.reader e))
      (lowThr (program.reader e)) (program.evalE (program.reader e) 1 (.leaf v) 0) = true := by
  have hthr : (fun i => SelectFirstTau.decode 39 (lowThr (program.reader e) i)) =
      thrBits (program.reader e) := funext fun i => (thrBits_eq _ i).symm
  unfold SelectFirstTau.run
  simp only [hthr, initialOk_thr hs, fingerprintOk_routeAt hp hbody, stepOk_thr hs, Bool.and_true]

/-- **The selection's predicates are the gadget**: where domain `H`'s core holds,
`SelectFirstTau.run` holds on the candidate bytes, the selected bytes, the low threshold bits and
`δ` at the selection field at the ROM parameters. -/
theorem selectRun {e : program.Env interp} (hs : HSatCore e) :
    SelectFirstTau.run selF 39 (candBits (program.reader e)) (jBits (program.reader e))
      (lowThr (program.reader e)) (selDelta (program.reader e)) = true :=
  selectRunAt hs (selectPred_holds hs (p := N.selectRoute) (by simp)) MldsaHSelect.selectRoute_body

end GordieHowe.MLDSA44
