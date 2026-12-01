-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Falcon512.Frontend.Basic
public import GordieHowe.Applications.Falcon512.Names.Native
public import GordieHowe.Language.RealizedProgram.Check
public import GordieHowe.Language.Realizations.RealizeGrouped

@[expose] public section

/-!
# GordieHowe frontend: the native Falcon norm and encoding of a domain

The Falcon frontend's reading of the native norm and the encoding (`NativeNorm`,
`NativeEncoding`) off a program's predicates, generic in the program, its
interpretation `I` and the identifiers of the domain that holds them (`FalconNorm`, decided per
program): the native programs' domain `A` and the native rings' one domain hold the same
predicates up to the numbering of their values, shared expressions, predicates and index maps.
Wherever the source program holds:

* **the norm's witness** (`normWit`): the magnitude digits `norm.a`, the square digits `norm.sq`,
  each column carry `norm.cc` (below `189`) split into two base-`64` limbs, the batch digits and
  carries `norm.nd`, `norm.nc`, the complement `norm.D` and its carries `norm.Dc`; the native
  norm's constraint groups hold at the input `s1 ‖ s2` (`normHolds`) and its digits are below `64`
  (`digitsBelow`);
* **the encoding** (`encodingBits`, `slack_below`, `encodingRequests`): the parity bits of `s2`
  are bits, the high parts below `16` and the slack `392 − Σ h` below `393`.

Each lemma reads one predicate at its coordinates (`norm.center`, `norm.column0` …
`norm.column5`, `norm.normalize`, `norm.complement`, `norm.top`, the type check of `norm.Dc`,
`encoding.b.boolean`, the ranges `norm.a` … `norm.D`, `encoding.high`, `encoding.slack`), the
integer `mod_q`s (`q = 0`) as integer equalities of the values' integer readings, which cast to the
field equations as the values are in the prime subfield (`intOf_cast`, their node types).
-/

namespace GordieHowe.Falcon512.Norm

open GordieHowe.Bits

/-! ## The program facts -/

/-- **The names the native norm and encoding read** (a component of a program's naming schema):
domain `A` and its field, `s2`, `signature.s1` and the norm's own objects (`FalconNormNames`). A
native Falcon proof-of-possession program's names give it (`FalconNNames`). -/
class FalconNormSite (program : RealizedProgram) extends FalconNormNames where
  /-- The norm's domain. -/
  normDomain : RealizedProgram.DomainId
  /-- The norm's field. -/
  normField : RealizedProgram.FieldId
  /-- `s2`. -/
  normS2 : RealizedProgram.ValueId
  /-- `signature.s1`. -/
  normS1 : RealizedProgram.ValueId

/-- **A native Falcon program's norm site**: domain `A`, its field, `s2` and `signature.s1`. -/
instance {program : RealizedProgram} [N : FalconNNames program] : FalconNormSite program :=
  { N.toFalconNormNames with
    normDomain := N.domainA, normField := N.fieldA, normS2 := N.s2, normS1 := N.signatureS1 }

/-- **The shared expressions of the norm and the encoding.** -/
def FalconNormSite.normExprs {program : RealizedProgram} (S : FalconNormSite program) : List ℕ :=
  [(S.normCenterInput : ℕ), (S.normCenterDigit0 : ℕ), (S.normCenterDigit1 : ℕ),
    (S.normCenterDigit2 : ℕ), (S.normTopCarry : ℕ), (S.normColumn0Left : ℕ), (S.normColumn0Sq : ℕ),
    (S.normColumn0Cc : ℕ), (S.normColumn1Digit : ℕ), (S.normColumn1Carry : ℕ),
    (S.normColumn1Sq : ℕ), (S.normColumn1Cc : ℕ), (S.normColumn4Digit : ℕ),
    (S.normColumn2Carry : ℕ), (S.normColumn2Sq : ℕ), (S.normColumn2Cc : ℕ),
    (S.normColumn3Carry : ℕ), (S.normColumn3Sq : ℕ), (S.normColumn3Cc : ℕ),
    (S.normColumn4Carry : ℕ), (S.normColumn4Sq : ℕ), (S.normColumn4Cc : ℕ),
    (S.normColumn5Left : ℕ), (S.normColumn5Right : ℕ), (S.normNormalizeNd : ℕ),
    (S.normNormalizeSq : ℕ), (S.normNormalizeNc : ℕ), (S.normNormalizeRight : ℕ),
    (S.normComplementNd : ℕ), (S.normComplementDc : ℕ), (S.encodingHighExpr : ℕ),
    (S.encodingMidExpr : ℕ), (S.encodingB : ℕ)]

/-- **The program facts of a native Falcon norm and encoding** at its names (`FalconNormSite`; each
program instantiates them from its generated facts): the domain's field, the predicates' bodies,
the shared expressions of the norm and the encoding, and the index maps of the norm and the
encoding, with their entries. -/
class FalconNorm (program : RealizedProgram) [S : FalconNormSite program] : Prop where
  /-- The domain's field. -/
  domainField : program.domainField S.normDomain = S.normField
  /-- The program's shared expressions read only earlier entries. -/
  refsOrdered : program.RefsOrdered
  /-- The predicates are source predicates. -/
  inSource_A : ∀ p ∈ [(S.normCenter : ℕ), (S.normTop : ℕ), (S.normColumn0 : ℕ),
    (S.normColumn1 : ℕ), (S.normColumn2 : ℕ), (S.normColumn3 : ℕ), (S.normColumn4 : ℕ),
    (S.normColumn5 : ℕ), (S.normNormalize : ℕ), (S.normComplement : ℕ), (S.normDcBoolean : ℕ),
    (S.encodingBBoolean : ℕ), (S.normARange : ℕ), (S.normSqRange : ℕ), (S.normCcRange : ℕ),
    (S.normNdRange : ℕ), (S.normNcRange : ℕ), (S.normDRange : ℕ), (S.encodingHigh : ℕ),
    (S.encodingSlack : ℕ)],
    p < program.predicates.length ∧ program.inSource (program.predicate p) = true
  /-- `norm.center`. -/
  center : ∃ t, (program.predicate S.normCenter).body = .equal S.normDomain (.add (.mul
      (.ref S.normCenterInput) (.ref S.normCenterInput))
    (.scale (.const 12288) (.mul (.add (.add (.ref S.normCenterDigit0) (.scale (.const 64)
    (.ref S.normCenterDigit1)))
      (.scale (.const 4096) (.ref S.normCenterDigit2))) (.add (.add (.ref S.normCenterDigit0)
        (.scale (.const 64) (.ref S.normCenterDigit1))) (.scale (.const 4096)
        (.ref S.normCenterDigit2)))))) (.leaf S.normCenterZeros) t
  /-- `norm.top`. -/
  top : ∃ t, (program.predicate S.normTop).body = .equal S.normDomain (.ref S.normTopCarry)
      (.leaf S.normZero) t
  /-- `norm.column0`. -/
  col0 : ∃ real, (program.predicate S.normColumn0).body =
    .mod S.normDomain 0 (.mul (.ref S.normColumn0Left) (.ref S.normColumn0Left)) (.add
        (.ref S.normColumn0Sq)
      (.scale (.const 64) (.ref S.normColumn0Cc))) real
  /-- `norm.column1`. -/
  col1 : ∃ real, (program.predicate S.normColumn1).body = .mod S.normDomain 0
    (.add (.scale (.const 2) (.mul (.ref S.normColumn0Left) (.ref S.normColumn1Digit)))
        (.ref S.normColumn1Carry))
    (.add (.ref S.normColumn1Sq) (.scale (.const 64) (.ref S.normColumn1Cc))) real
  /-- `norm.column2`. -/
  col2 : ∃ real, (program.predicate S.normColumn2).body = .mod S.normDomain 0
    (.add (.add (.scale (.const 2) (.mul (.ref S.normColumn0Left) (.ref S.normColumn4Digit)))
      (.mul (.ref S.normColumn1Digit) (.ref S.normColumn1Digit))) (.ref S.normColumn2Carry))
    (.add (.ref S.normColumn2Sq) (.scale (.const 64) (.ref S.normColumn2Cc))) real
  /-- `norm.column3`. -/
  col3 : ∃ real, (program.predicate S.normColumn3).body = .mod S.normDomain 0
    (.add (.scale (.const 2) (.mul (.ref S.normColumn1Digit) (.ref S.normColumn4Digit)))
        (.ref S.normColumn3Carry))
    (.add (.ref S.normColumn3Sq) (.scale (.const 64) (.ref S.normColumn3Cc))) real
  /-- `norm.column4`. -/
  col4 : ∃ real, (program.predicate S.normColumn4).body = .mod S.normDomain 0
    (.add (.mul (.ref S.normColumn4Digit) (.ref S.normColumn4Digit)) (.ref S.normColumn4Carry))
    (.add (.ref S.normColumn4Sq) (.scale (.const 64) (.ref S.normColumn4Cc))) real
  /-- `norm.column5`. -/
  col5 : ∃ real, (program.predicate S.normColumn5).body = .mod S.normDomain 0
      (.ref S.normColumn5Left) (.ref S.normColumn5Right) real
  /-- `norm.normalize`. -/
  normalize : ∃ real, (program.predicate S.normNormalize).body = .mod S.normDomain 0
    (.add (.add (.ref S.normNormalizeNd) (.apply (.batched 102 (.sum 63)) (.ref S.normNormalizeSq)))
        (.ref S.normNormalizeNc))
    (.add (.leaf S.normNd) (.scale (.const 64) (.ref S.normNormalizeRight))) real
  /-- `norm.complement`. -/
  complement : ∃ real, (program.predicate S.normComplement).body = .mod S.normDomain 0
    (.add (.add (.ref S.normComplementNd) (.leaf S.normD)) (.ref S.normComplementDc))
    (.add (.leaf S.normTarget) (.scale (.const 64) (.leaf S.normDc))) real
  /-- `norm.Dc.boolean`. -/
  dcBool : ∃ t, (program.predicate S.normDcBoolean).body = .equal S.normDomain (.mul
      (.leaf S.normDc) (.leaf S.normDc)) (.leaf S.normDc) t
  /-- `encoding.b.boolean`. -/
  encB : ∃ t, (program.predicate S.encodingBBoolean).body = .equal S.normDomain (.mul
      (.ref S.encodingB) (.ref S.encodingB)) (.ref S.encodingB) t
  /-- `norm.a`. -/
  rangeA : ∃ real, (program.predicate S.normARange).body = .mem S.normDomain [.leaf S.normA]
      (.range 64) real
  /-- `norm.sq`. -/
  rangeSq : ∃ real, (program.predicate S.normSqRange).body = .mem S.normDomain [.leaf S.normSq]
      (.range 64) real
  /-- `norm.cc`. -/
  rangeCc : ∃ real, (program.predicate S.normCcRange).body = .mem S.normDomain [.leaf S.normCc]
      (.range 189) real
  /-- `norm.nd`. -/
  rangeNd : ∃ real, (program.predicate S.normNdRange).body = .mem S.normDomain [.leaf S.normNd]
      (.range 64) real
  /-- `norm.nc`. -/
  rangeNc : ∃ real, (program.predicate S.normNcRange).body = .mem S.normDomain [.leaf S.normNc]
      (.range 64) real
  /-- `norm.D`. -/
  rangeD : ∃ real, (program.predicate S.normDRange).body = .mem S.normDomain [.leaf S.normD]
      (.range 64) real
  /-- `encoding.high`. -/
  high : ∃ real, (program.predicate S.encodingHigh).body = .mem S.normDomain
      [.ref S.encodingHighExpr] (.range 16) real
  /-- `encoding.slack`. -/
  slack : ∃ real, (program.predicate S.encodingSlack).body =
    .mem S.normDomain [.add (.scale (.const 12288) (.apply (.sum 512) (.ref S.encodingHighExpr)))
        (.leaf S.encodingSlackOffset)] (.range 393)
      real
  /-- The norm's shared expressions. -/
  exprs_norm : program.expr S.normCenterInput = .reindex S.normCenterInputIdx (.concat
      (.leaf S.normS1) (.leaf S.normS2)) ∧
    program.expr S.normCenterDigit0 = .reindex S.normDigit0Idx (.leaf S.normA) ∧
    program.expr S.normCenterDigit1 = .reindex S.normDigit1Idx (.leaf S.normA) ∧
    program.expr S.normCenterDigit2 = .reindex S.normDigit2Idx (.concat (.leaf S.normA)
        (.leaf S.normZero)) ∧
    program.expr S.normTopCarry = .reindex S.normTopIdx (.leaf S.normDc) ∧
    program.expr S.normColumn0Left = .reindex S.normDigit0Idx (.leaf S.normA) ∧
    program.expr S.normColumn0Sq = .reindex S.normSq0Idx (.leaf S.normSq) ∧
    program.expr S.normColumn0Cc = .reindex S.normCc0Idx (.leaf S.normCc) ∧
    program.expr S.normColumn1Digit = .reindex S.normDigit1Idx (.leaf S.normA) ∧
    program.expr S.normColumn1Carry = .reindex S.normCc0Idx (.leaf S.normCc) ∧
    program.expr S.normColumn1Sq = .reindex S.normSq1Idx (.leaf S.normSq) ∧
    program.expr S.normColumn1Cc = .reindex S.normCc1Idx (.leaf S.normCc) ∧
    program.expr S.normColumn4Digit = .reindex S.normDigit2Idx (.concat (.leaf S.normA)
        (.leaf S.normZero)) ∧
    program.expr S.normColumn2Carry = .reindex S.normCc1Idx (.leaf S.normCc) ∧
    program.expr S.normColumn2Sq = .reindex S.normSq2Idx (.leaf S.normSq) ∧
    program.expr S.normColumn2Cc = .reindex S.normCc2Idx (.leaf S.normCc) ∧
    program.expr S.normColumn3Carry = .reindex S.normCc2Idx (.leaf S.normCc) ∧
    program.expr S.normColumn3Sq = .reindex S.normSq3Idx (.leaf S.normSq) ∧
    program.expr S.normColumn3Cc = .reindex S.normCc3Idx (.leaf S.normCc) ∧
    program.expr S.normColumn4Carry = .reindex S.normCc3Idx (.leaf S.normCc) ∧
    program.expr S.normColumn4Sq = .reindex S.normSq4Idx (.leaf S.normSq) ∧
    program.expr S.normColumn4Cc = .reindex S.normCc4Idx (.leaf S.normCc) ∧
    program.expr S.normColumn5Left = .reindex S.normCc4Idx (.leaf S.normCc) ∧
    program.expr S.normColumn5Right = .reindex S.normSq5Idx (.leaf S.normSq) ∧
    program.expr S.normNormalizeNd = .reindex S.normNdIdx (.concat (.leaf S.normNd)
        (.leaf S.normZero)) ∧
    program.expr S.normNormalizeSq = .reindex S.normSqBatchIdx (.concat (.leaf S.normSq)
        (.leaf S.normZero)) ∧
    program.expr S.normNormalizeNc = .reindex S.normNcIdx (.concat (.leaf S.normNc)
        (.leaf S.normZero)) ∧
    program.expr S.normNormalizeRight = .reindex S.normNcOutIdx (.concat (.leaf S.normNc)
        (.leaf S.normZero)) ∧
    program.expr S.normComplementNd = .reindex S.normComplementNdIdx (.leaf S.normNd) ∧
    program.expr S.normComplementDc = .reindex S.normDcIdx (.concat (.leaf S.normDc)
        (.leaf S.normZero))
  /-- The encoding's shared expressions. -/
  exprs_enc : program.expr S.encodingHighExpr = .reindex S.encodingHighIdx (.leaf S.normA) ∧
    program.expr S.encodingMidExpr = .reindex S.encodingMidIdx (.leaf S.normA) ∧
    program.expr S.encodingB = .add (.ref S.encodingMidExpr) (.scale (.const 12287)
        (.ref S.encodingHighExpr))
  /-- The encoding's index maps. -/
  idx_enc : (∀ j < 512, S.encodingHighIdx.entry j = 3 * (512 + j) + 2) ∧
    (∀ j < 512, S.encodingMidIdx.entry j = 3 * (512 + j) + 1) ∧ S.encodingHighIdx.size = 512 ∧
        S.encodingMidIdx.size = 512
  /-- The sizes of the values read. -/
  sizes_A : (program.value S.normS2).size = 512 ∧ (program.value S.normS1).size = 512 ∧
    (program.value S.normA).size = 3072 ∧ (program.value S.normSq).size = 6144 ∧
    (program.value S.normCc).size = 5120 ∧ (program.value S.normNd).size = 102 ∧
    (program.value S.normNc).size = 85 ∧ (program.value S.normD).size = 6 ∧
    (program.value S.normDc).size = 6 ∧ (program.value S.normZero).size = 1 ∧
    (program.value S.normCenterZeros).size = 1024
  /-- The values read are prime-typed private source values. -/
  primeA_all : ∀ v ∈ [(S.normS2 : ℕ), (S.normS1 : ℕ), (S.normA : ℕ), (S.normSq : ℕ),
    (S.normCc : ℕ), (S.normNd : ℕ), (S.normNc : ℕ), (S.normD : ℕ)], v < program.values.length ∧
    program.IsSourceValue v ∧ (program.value v).typeSource = .node ∧
    (program.value v).type = .sub "GF(p^1)" ∧ program.valueField v = S.normField ∧
    program.isConstant v = false
  /-- `norm.Dc` is S.normA non-constant value of field `fA`. -/
  fields_A : program.valueField S.normDc = S.normField ∧ program.isConstant S.normDc = false
  /-- The program binds no value to an expression. -/
  noBound : ∀ v < program.values.length,
    (match (program.value v).kind with
      | .bound _ => false
      | _ => true) = true
  /-- The zero constants and the slack offset. -/
  consts_A : program.isConstant S.normZero = true ∧ program.valueField S.normZero = S.normField ∧
    (program.constEntries S.normZero).getD 0 0 = 0 ∧ program.isConstant S.normCenterZeros = true ∧
    program.valueField S.normCenterZeros = S.normField ∧ program.constEntries S.normCenterZeros =
        List.replicate 1024 0 ∧
    program.isConstant S.encodingSlackOffset = true ∧ program.valueField S.encodingSlackOffset =
        S.normField ∧
    (program.constEntries S.encodingSlackOffset).getD 0 0 = 392
  /-- The constant `z1` is zero. -/
  normZero_const : ∃ es, (program.value S.normZero).kind = .constant es ∧ es.getD 0 0 = 0
  /-- The target holds the base-`64` digits of `β² = 34034726`. -/
  normTarget_digits : program.valueField S.normTarget = S.normField ∧ ∃ es,
      (program.value S.normTarget).kind = .constant es ∧
    ∀ m < 6, es.getD m 0 = NativeNorm.digit 34034726 m
  /-- The entries of the norm's index maps (coefficient `i < 1024`: digit `3 i + l`, square digit
  `6 i + m`, carry `5 i + m`; the top digit of an `s2` coefficient reads the zero padding at
  `3072`). -/
  normCenterInputIdx_entry : ∀ i < 1024, S.normCenterInputIdx.entry i = i
  normDigit0Idx_entry : ∀ i < 1024, S.normDigit0Idx.entry i = 3 * i
  normDigit1Idx_entry : ∀ i < 1024, S.normDigit1Idx.entry i = 3 * i + 1
  normDigit2Idx_entry : ∀ i < 1024, S.normDigit2Idx.entry i = if i < 512 then 3 * i + 2 else 3072
  normSq0Idx_entry : ∀ i < 1024, S.normSq0Idx.entry i = 6 * i
  normCc0Idx_entry : ∀ i < 1024, S.normCc0Idx.entry i = 5 * i
  normSq1Idx_entry : ∀ i < 1024, S.normSq1Idx.entry i = 6 * i + 1
  normCc1Idx_entry : ∀ i < 1024, S.normCc1Idx.entry i = 5 * i + 1
  normSq2Idx_entry : ∀ i < 1024, S.normSq2Idx.entry i = 6 * i + 2
  normCc2Idx_entry : ∀ i < 1024, S.normCc2Idx.entry i = 5 * i + 2
  normSq3Idx_entry : ∀ i < 1024, S.normSq3Idx.entry i = 6 * i + 3
  normCc3Idx_entry : ∀ i < 1024, S.normCc3Idx.entry i = 5 * i + 3
  normSq4Idx_entry : ∀ i < 1024, S.normSq4Idx.entry i = 6 * i + 4
  normCc4Idx_entry : ∀ i < 1024, S.normCc4Idx.entry i = 5 * i + 4
  normSq5Idx_entry : ∀ i < 1024, S.normSq5Idx.entry i = 6 * i + 5
  normCenterInputIdx_size : S.normCenterInputIdx.size = 1024
  normDigit0Idx_size : S.normDigit0Idx.size = 1024
  normDigit1Idx_size : S.normDigit1Idx.size = 1024
  normDigit2Idx_size : S.normDigit2Idx.size = 1024
  normCc4Idx_size : S.normCc4Idx.size = 1024
  /-- The entries of the batches' maps (`6 b + m`: batch `b`, column `m`) and the complement's. -/
  normNdIdx_entry : ∀ j < 102, S.normNdIdx.entry j = if j < 6 then 102 else j - 6
  normNcIdx_entry : ∀ j < 102, S.normNcIdx.entry j = if j % 6 = 0 then 85 else 5 * (j / 6) +
      j % 6 - 1
  normNcOutIdx_entry : ∀ j < 102, S.normNcOutIdx.entry j = if j % 6 < 5 then 5 * (j / 6) +
      j % 6 else 85
  normComplementNdIdx_entry : ∀ j < 6, S.normComplementNdIdx.entry j = 96 + j
  normDcIdx_entry : ∀ j < 6, S.normDcIdx.entry j = if j = 0 then 6 else j - 1
  normTopIdx_entry : S.normTopIdx.entry 0 = 5
  normSqBatchIdx_entry : ∀ b < 17, ∀ m < 6, ∀ s < 63, S.normSqBatchIdx.entry ((6 * b + m) * 63 +
      s) =
    if 63 * b + s < 1024 then 6 * (63 * b + s) + m else 6144
  /-- The sizes of the batches', the complement's and the encoding's maps. -/
  idx_sizes : S.normNdIdx.size = 102 ∧ S.normSqBatchIdx.size = 6426 ∧ S.normNcIdx.size = 102 ∧
      S.normNcOutIdx.size = 102 ∧
    S.normComplementNdIdx.size = 6 ∧ S.normDcIdx.size = 6 ∧ S.encodingHighIdx.size = 512 ∧
        S.encodingMidIdx.size = 512 ∧ S.normTopIdx.size = 1

variable {program : RealizedProgram} {I : RealizedProgram.Interp} [S : FalconNormSite program]
  [FalconNorm program]

set_option hygiene false in
local notation "dA" => (S.normDomain : ℕ)
set_option hygiene false in
local notation "fA" => (S.normField : ℕ)
set_option hygiene false in
local notation "vS2" => (S.normS2 : ℕ)
set_option hygiene false in
local notation "vS1" => (S.normS1 : ℕ)
set_option hygiene false in
local notation "vA" => (S.normA : ℕ)
set_option hygiene false in
local notation "vSq" => (S.normSq : ℕ)
set_option hygiene false in
local notation "vCc" => (S.normCc : ℕ)
set_option hygiene false in
local notation "vNd" => (S.normNd : ℕ)
set_option hygiene false in
local notation "vNc" => (S.normNc : ℕ)
set_option hygiene false in
local notation "vD" => (S.normD : ℕ)
set_option hygiene false in
local notation "vDc" => (S.normDc : ℕ)
set_option hygiene false in
local notation "vTgt" => (S.normTarget : ℕ)
set_option hygiene false in
local notation "vOff" => (S.encodingSlackOffset : ℕ)
set_option hygiene false in
local notation "vZ1" => (S.normZero : ℕ)
set_option hygiene false in
local notation "vZ" => (S.normCenterZeros : ℕ)

variable [AField (I fA)]

/-- The discharger of the side conditions of the readings: a shared expression of the norm or the
encoding (`FalconNormSite.normExprs`), or arithmetic. -/
macro "norm_disch" : tactic =>
  `(tactic| first
    | (unfold FalconNormSite.normExprs
       repeat (first | apply List.mem_cons_self | apply List.mem_cons_of_mem)
       done)
    | norm_num)

variable (program) in
/-- The high parts' shared expression (`FalconNorm.eHigh`). -/
abbrev eHi : ℕ := S.encodingHighExpr

variable (program) in
/-- The middle digits' shared expression (`FalconNorm.eMid`). -/
abbrev eMd : ℕ := S.encodingMidExpr

variable (program) in
/-- The parity bits' shared expression (`FalconNorm.eB`). -/
abbrev eBt : ℕ := S.encodingB

/-! ## Reading the values -/

/-- **A value of the domain** read in its field. -/
def rdA (e : program.Env I) (v i : ℕ) : (I fA).K :=
  program.evalE (program.reader e) fA (.leaf v) i

/-- **`s2`** read in the domain's field. -/
def s2F (e : program.Env I) (i : Fin falcon512.n) : (I fA).K := rdA e vS2 i

/-- **A field `equal` of the domain holds coordinatewise in its field.** -/
theorem holdsAt_equalA {e : program.Env I} {lhs rhs : RealizedProgram.Expr} {t : RealizedProgram.Target}
    (h : program.HoldsAt e (.equal dA lhs rhs t)) :
    ∀ i < program.exprLen lhs,
      program.evalE (program.reader e) fA lhs i = program.evalE (program.reader e) fA rhs i :=
  fun i hi => by
    have := h i hi
    unfold RealizedProgram.evalWith at this
    rwa [FalconNorm.domainField (program := program)] at this

/-- **The integer reading of a value** for `mod_q` (`RealizedProgram.intOf`). -/
abbrev ia (e : program.Env I) (v i : ℕ) : ℤ :=
  program.intOf (program.reader e) v i

theorem cast_toNat_castElt {a : ℕ} (ha : a = fA) (x : (I a).K)
    (hx : x ∈ (I a).node "GF(p^1)") :
    (((I a).toNat x : ℕ) : (I fA).K) = (RealizedProgram.castElt x : (I fA).K) := by
  subst ha
  rw [RealizedProgram.castElt_self]
  exact AField.natCast_toNat hx

variable (program) in
/-- **A private source value of `A` typed in the prime subfield by its node.** -/
def PrimeA (v : ℕ) : Prop :=
  v < program.values.length ∧ program.IsSourceValue v ∧ (program.value v).typeSource = .node ∧
    (program.value v).type = .sub "GF(p^1)" ∧ program.valueField v = fA ∧
    program.isConstant v = false

/-- **No value of the program is bound** (`noBound`; a value past the table is the default). -/
theorem kind_ne_bound (v : ℕ) (x : RealizedProgram.Expr) : (program.value v).kind ≠ .bound x := by
  intro h
  by_cases hv : v < program.values.length
  · have := FalconNorm.noBound (program := program) v hv
    rw [h] at this
    cases this
  · have hd : program.value v = default := by
      simp only [RealizedProgram.value_eq_getD, List.getD_eq_getElem?_getD]
      rw [List.getElem?_eq_none (by omega), Option.getD_none]
    rw [hd] at h
    cases h

/-- **The integer reading of a prime-typed value casts to the value** where the source program holds
(its node type, `SourceSatAt.types`). -/
theorem intOf_cast {e : program.Env I} (hs : program.SourceSatAt e) {v : ℕ} (hv : PrimeA program v)
    {i : ℕ} (hi : i < (program.value v).size) : ((ia e v i : ℤ) : (I fA).K) = rdA e v i := by
  obtain ⟨hvl, hsrc, hts, hty, hf, hc⟩ := hv
  have hmem := hs.types v hvl hsrc hts i hi
  rw [hty] at hmem
  have hint : program.intOf (program.reader e) v i =
      ((I (program.valueField v)).toNat (program.reader e v i) : ℤ) := by
    unfold RealizedProgram.intOf
    unfold RealizedProgram.isConstant at hc
    split
    · rename_i es h
      rw [h] at hc
      cases hc
    · rename_i x h
      exact absurd h (kind_ne_bound _ x)
    · rfl
  rw [ia, hint, Int.cast_natCast]
  exact cast_toNat_castElt hf _ hmem

/-- **A source predicate holds** where the source program holds. -/
theorem holdsAt {e : program.Env I} (hs : program.SourceSatAt e) {p : ℕ}
    (hp : p < program.predicates.length) (hsrc : program.inSource (program.predicate p) = true) :
    program.HoldsAt e (program.predicate p).body :=
  hs.preds _ (RealizedProgram.predicate_mem hp) hsrc

/-- **An integer `mod_q` with `q = 0`** is an integer equality at every coordinate. -/
theorem eq_of_modZero {rd : program.Valuation I} {d : ℕ} {l r : RealizedProgram.Expr} {real : RealizedProgram.ModRealization}
    (h : program.HoldsWith rd (.mod d 0 l r real)) {i : ℕ} (hi : i < program.exprLen l) :
    program.evalIntWith rd d l i = program.evalIntWith rd d r i := by
  have := h i hi
  rwa [Nat.cast_zero, zero_dvd_iff, sub_eq_zero] at this

/-- **A range membership of one record** gives a natural below the bound. -/
theorem natBelow_of_mem {rd : program.Valuation I} {n : ℕ} {r : RealizedProgram.Expr} {real : RealizedProgram.InRealization}
    (h : program.HoldsWith rd (.mem dA [r] (.range n) real)) {i : ℕ} (hi : i < program.exprLen r) :
    ∃ k < n, program.evalE rd fA r i = k := by
  have := h i hi
  obtain ⟨k, hk, hkv⟩ := this r (List.mem_singleton_self r)
  refine ⟨k, hk, ?_⟩
  unfold RealizedProgram.evalWith at hkv
  rw [(FalconNorm.domainField (program := program))] at hkv
  exact hkv

/-! ## The shared expressions of domain `A` -/

theorem expr_normCenterInput : program.expr S.normCenterInput =
    .reindex (S.normCenterInputIdx) (RealizedProgram.concatR (.leaf vS1) [.leaf vS2]) :=
  FalconNorm.exprs_norm.1
theorem expr_normCenterDigit0 : program.expr S.normCenterDigit0 = .reindex (S.normDigit0Idx)
    (.leaf vA) :=
  FalconNorm.exprs_norm.2.1
theorem expr_normCenterDigit1 : program.expr S.normCenterDigit1 = .reindex (S.normDigit1Idx)
    (.leaf vA) :=
  FalconNorm.exprs_norm.2.2.1
theorem expr_normCenterDigit2 : program.expr S.normCenterDigit2 = .reindex (S.normDigit2Idx)
    (.concat (.leaf vA) (.leaf vZ1)) :=
  FalconNorm.exprs_norm.2.2.2.1
theorem expr_normTopCarry : program.expr S.normTopCarry = .reindex (S.normTopIdx) (.leaf vDc) :=
  FalconNorm.exprs_norm.2.2.2.2.1
theorem expr_normColumn0Left : program.expr S.normColumn0Left = .reindex (S.normDigit0Idx)
    (.leaf vA) :=
  FalconNorm.exprs_norm.2.2.2.2.2.1
theorem expr_normColumn0Sq : program.expr S.normColumn0Sq = .reindex (S.normSq0Idx) (.leaf vSq) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.1
theorem expr_normColumn0Cc : program.expr S.normColumn0Cc = .reindex (S.normCc0Idx) (.leaf vCc) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.1
theorem expr_normColumn1Digit : program.expr S.normColumn1Digit = .reindex (S.normDigit1Idx)
    (.leaf vA) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.1
theorem expr_normColumn1Carry : program.expr S.normColumn1Carry = .reindex (S.normCc0Idx)
    (.leaf vCc) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.1
theorem expr_normColumn1Sq : program.expr S.normColumn1Sq = .reindex (S.normSq1Idx) (.leaf vSq) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.1
theorem expr_normColumn1Cc : program.expr S.normColumn1Cc = .reindex (S.normCc1Idx) (.leaf vCc) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.2.1
theorem expr_normColumn4Digit : program.expr S.normColumn4Digit = .reindex (S.normDigit2Idx)
    (.concat (.leaf vA) (.leaf vZ1)) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem expr_normColumn2Carry : program.expr S.normColumn2Carry = .reindex (S.normCc1Idx)
    (.leaf vCc) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem expr_normColumn2Sq : program.expr S.normColumn2Sq = .reindex (S.normSq2Idx) (.leaf vSq) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem expr_normColumn2Cc : program.expr S.normColumn2Cc = .reindex (S.normCc2Idx) (.leaf vCc) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem expr_normColumn3Carry : program.expr S.normColumn3Carry = .reindex (S.normCc2Idx)
    (.leaf vCc) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem expr_normColumn3Sq : program.expr S.normColumn3Sq = .reindex (S.normSq3Idx) (.leaf vSq) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem expr_normColumn3Cc : program.expr S.normColumn3Cc = .reindex (S.normCc3Idx) (.leaf vCc) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem expr_normColumn4Carry : program.expr S.normColumn4Carry = .reindex (S.normCc3Idx)
    (.leaf vCc) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem expr_normColumn4Sq : program.expr S.normColumn4Sq = .reindex (S.normSq4Idx) (.leaf vSq) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem expr_normColumn4Cc : program.expr S.normColumn4Cc = .reindex (S.normCc4Idx) (.leaf vCc) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem expr_normColumn5Left : program.expr S.normColumn5Left = .reindex (S.normCc4Idx)
    (.leaf vCc) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem expr_normColumn5Right : program.expr S.normColumn5Right = .reindex (S.normSq5Idx)
    (.leaf vSq) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem expr_normNormalizeNd : program.expr S.normNormalizeNd = .reindex (S.normNdIdx) (.concat
    (.leaf vNd) (.leaf vZ1)) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem expr_normNormalizeSq : program.expr S.normNormalizeSq = .reindex (S.normSqBatchIdx) (.concat
    (.leaf vSq) (.leaf vZ1)) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem expr_normNormalizeNc : program.expr S.normNormalizeNc = .reindex (S.normNcIdx) (.concat
    (.leaf vNc) (.leaf vZ1)) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem expr_normNormalizeRight : program.expr S.normNormalizeRight = .reindex (S.normNcOutIdx)
    (.concat (.leaf vNc) (.leaf vZ1)) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem expr_normComplementNd : program.expr S.normComplementNd = .reindex (S.normComplementNdIdx)
    (.leaf vNd) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem expr_normComplementDc : program.expr S.normComplementDc = .reindex (S.normDcIdx) (.concat
    (.leaf vDc) (.leaf vZ1)) :=
  FalconNorm.exprs_norm.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

theorem exprHigh : program.expr (eHi program) = .reindex (S.encodingHighIdx) (.leaf vA) :=
  FalconNorm.exprs_enc.1
theorem exprMid : program.expr (eMd program) = .reindex (S.encodingMidIdx) (.leaf vA) :=
  FalconNorm.exprs_enc.2.1
theorem exprB : program.expr (eBt program) = .add (.ref (eMd program))
    (.scale (.const 12287) (.ref (eHi program))) := FalconNorm.exprs_enc.2.2

/-- Domain `A`'s values are prime-typed private source values. -/
theorem primeA {v : ℕ} (hv : v ∈ [vS2, vS1, vA, vSq, vCc, vNd, vNc, vD]) :
    PrimeA program v :=
  FalconNorm.primeA_all v hv

/-! ## The square columns -/

/-- **A shared expression of the norm or the encoding is below the expressions' length**: each has
its body (`exprs_norm`, `exprs_enc`). -/
theorem exprs_lt {k : ℕ} (hk : k ∈ S.normExprs) : k < program.exprs.length := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27, h28, h29⟩ := FalconNorm.exprs_norm (program := program)
  obtain ⟨g0, g1, g2⟩ := FalconNorm.exprs_enc (program := program)
  simp only [FalconNormSite.normExprs, List.mem_cons, List.not_mem_nil, or_false] at hk
  refine RealizedProgram.expr_lt_of_ne_default ?_
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl <;>
    simp only [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18,
      h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, g0, g1, g2] <;>
    intro hc <;> cases hc

/-- A reference of domain `A` reads its shared expression on the integers. -/
theorem evalIntWith_refA (rd : program.Valuation I) (d : ℕ) {k : ℕ} (hk : k ∈ S.normExprs) :
    program.evalIntWith rd d (.ref k) = program.evalIntWith rd d (program.expr k) :=
  RealizedProgram.evalIntWith_ref (FalconNorm.refsOrdered (program := program)) rd d (exprs_lt hk)

/-- A reference of domain `A` reads its shared expression. -/
theorem evalE_refA (rd : program.Valuation I) (f : ℕ) {k : ℕ} (hk : k ∈ S.normExprs) :
    program.evalE rd f (.ref k) = program.evalE rd f (program.expr k) :=
  RealizedProgram.evalE_ref (FalconNorm.refsOrdered (program := program)) rd f (exprs_lt hk)

/-- A reference of domain `A` has its shared expression's length. -/
theorem exprLen_refA {k : ℕ} (hk : k ∈ S.normExprs) :
    program.exprLen (.ref k) = program.exprLen (program.expr k) :=
  RealizedProgram.exprLen_ref (FalconNorm.refsOrdered (program := program)) (exprs_lt hk)

/-- The zero constant `normZero` reads `0` on the integers. -/
theorem intOf_normZero (rd : program.Valuation I) : program.intOf rd vZ1 0 = 0 := by
  obtain ⟨es, hk, he⟩ := FalconNorm.normZero_const (program := program)
  unfold RealizedProgram.intOf
  simp only [hk, he]
  simp [RealizedProgram.FieldInterp.centered]

/-- **The magnitude's top digit** on the integers: digit `2` of coefficient `i`, `0` for an `s₂`
coefficient (its top slot holds the encoding's high part). -/
def topInt (e : program.Env I) (i : ℕ) : ℤ :=
  if i < 512 then ia e vA (3 * i + 2) else 0

theorem evalIntWith_top (e : program.Env I) {i : ℕ} (hi : i < 1024) :
    program.evalIntWith (program.reader e) dA (.ref S.normColumn4Digit) i = topInt e i := by
  rw [evalIntWith_refA _ _ (by norm_disch), expr_normColumn4Digit,
      RealizedProgram.evalIntWith_reindex, (FalconNorm.normDigit2Idx_entry
      (program := program)) i hi,
    RealizedProgram.evalIntWith_concat, RealizedProgram.exprLen_leaf, (FalconNorm.sizes_A (program := program)).2.2.1, topInt]
  split_ifs with h1 h2 h2
  · rfl
  · omega
  · omega
  · rw [show 3072 - 3072 = 0 from rfl, RealizedProgram.evalIntWith_leaf]
    exact intOf_normZero _

/-- **`norm.column0`**: `a₀² = sq₀ + 64 c₀`. -/
theorem column0_int {e : program.Env I} (hs : program.SourceSatAt e) {i : ℕ} (hi : i < 1024) :
    ia e vA (3 * i) * ia e vA (3 * i) = ia e vSq (6 * i) + 64 * ia e vCc (5 * i) := by
  obtain ⟨_, hbd⟩ := FalconNorm.col0 (program := program)
  have h := holdsAt hs (FalconNorm.inSource_A (program := program) S.normColumn0 (by simp)).1
    (FalconNorm.inSource_A (program := program) S.normColumn0 (by simp)).2
  rw [hbd] at h
  have := eq_of_modZero h (i := i) (by
    rw [RealizedProgram.exprLen_mul, exprLen_refA (by norm_disch), expr_normColumn0Left,
        RealizedProgram.exprLen_reindex,
      (FalconNorm.normDigit0Idx_size (program := program))]
    exact hi)
  simp (disch := norm_disch) only [(FalconNorm.domainField (program := program)), RealizedProgram.FieldInterp.centered,
    AField.spec_char, RealizedProgram.evalIntWith_add, RealizedProgram.evalIntWith_mul,
    RealizedProgram.evalIntWith_scale_const, evalIntWith_refA, expr_normColumn0Left,
    expr_normColumn0Sq, expr_normColumn0Cc,
    RealizedProgram.evalIntWith_reindex, RealizedProgram.evalIntWith_leaf,
    (FalconNorm.normDigit0Idx_entry (program := program)) i hi, (FalconNorm.normSq0Idx_entry
    (program := program)) i hi,
    (FalconNorm.normCc0Idx_entry (program := program)) i hi] at this
  exact this

/-- **`norm.column1`**: `2 a₀ a₁ + c₀ = sq₁ + 64 c₁`. -/
theorem column1_int {e : program.Env I} (hs : program.SourceSatAt e) {i : ℕ} (hi : i < 1024) :
    2 * (ia e vA (3 * i) * ia e vA (3 * i + 1)) + ia e vCc (5 * i) =
      ia e vSq (6 * i + 1) + 64 * ia e vCc (5 * i + 1) := by
  obtain ⟨_, hbd⟩ := FalconNorm.col1 (program := program)
  have h := holdsAt hs (FalconNorm.inSource_A (program := program) S.normColumn1 (by simp)).1
    (FalconNorm.inSource_A (program := program) S.normColumn1 (by simp)).2
  rw [hbd] at h
  have := eq_of_modZero h (i := i) (by
    rw [RealizedProgram.exprLen_add, RealizedProgram.exprLen_scale, RealizedProgram.exprLen_mul, exprLen_refA (by norm_disch),
      expr_normColumn0Left, RealizedProgram.exprLen_reindex, (FalconNorm.normDigit0Idx_size
      (program := program))]
    exact hi)
  simp (disch := norm_disch) only [(FalconNorm.domainField (program := program)), RealizedProgram.FieldInterp.centered,
    AField.spec_char, RealizedProgram.evalIntWith_add, RealizedProgram.evalIntWith_mul,
    RealizedProgram.evalIntWith_scale_const, evalIntWith_refA, expr_normColumn0Left,
    expr_normColumn1Digit, expr_normColumn1Carry, expr_normColumn1Sq, expr_normColumn1Cc,
    RealizedProgram.evalIntWith_reindex, RealizedProgram.evalIntWith_leaf,
    (FalconNorm.normDigit0Idx_entry (program := program)) i hi, (FalconNorm.normDigit1Idx_entry
    (program := program)) i hi,
    (FalconNorm.normCc0Idx_entry (program := program)) i hi, (FalconNorm.normSq1Idx_entry
    (program := program)) i hi, (FalconNorm.normCc1Idx_entry (program := program)) i hi] at this
  exact this

/-- **`norm.column2`**: `2 a₀ a₂ + a₁² + c₁ = sq₂ + 64 c₂` (`a₂` the top digit, `topInt`). -/
theorem column2_int {e : program.Env I} (hs : program.SourceSatAt e) {i : ℕ} (hi : i < 1024) :
    2 * (ia e vA (3 * i) * topInt e i) + ia e vA (3 * i + 1) * ia e vA (3 * i + 1) +
        ia e vCc (5 * i + 1) = ia e vSq (6 * i + 2) + 64 * ia e vCc (5 * i + 2) := by
  obtain ⟨_, hbd⟩ := FalconNorm.col2 (program := program)
  have h := holdsAt hs (FalconNorm.inSource_A (program := program) S.normColumn2 (by simp)).1
    (FalconNorm.inSource_A (program := program) S.normColumn2 (by simp)).2
  rw [hbd] at h
  have := eq_of_modZero h (i := i) (by
    rw [RealizedProgram.exprLen_add, RealizedProgram.exprLen_add, RealizedProgram.exprLen_scale, RealizedProgram.exprLen_mul,
      exprLen_refA (by norm_disch), expr_normColumn0Left, RealizedProgram.exprLen_reindex,
      (FalconNorm.normDigit0Idx_size (program := program))]
    exact hi)
  rw [RealizedProgram.evalIntWith_add, RealizedProgram.evalIntWith_add, RealizedProgram.evalIntWith_scale_const,
    RealizedProgram.evalIntWith_mul, evalIntWith_top e hi] at this
  simp (disch := norm_disch) only [(FalconNorm.domainField (program := program)), RealizedProgram.FieldInterp.centered,
    AField.spec_char, RealizedProgram.evalIntWith_add, RealizedProgram.evalIntWith_mul,
    RealizedProgram.evalIntWith_scale_const, evalIntWith_refA, expr_normColumn0Left,
    expr_normColumn1Digit, expr_normColumn2Carry, expr_normColumn2Sq, expr_normColumn2Cc,
    RealizedProgram.evalIntWith_reindex, RealizedProgram.evalIntWith_leaf,
    (FalconNorm.normDigit0Idx_entry (program := program)) i hi, (FalconNorm.normDigit1Idx_entry
    (program := program)) i hi,
    (FalconNorm.normCc1Idx_entry (program := program)) i hi, (FalconNorm.normSq2Idx_entry
    (program := program)) i hi, (FalconNorm.normCc2Idx_entry (program := program)) i hi] at this
  exact this

/-- **`norm.column3`**: `2 a₁ a₂ + c₂ = sq₃ + 64 c₃`. -/
theorem column3_int {e : program.Env I} (hs : program.SourceSatAt e) {i : ℕ} (hi : i < 1024) :
    2 * (ia e vA (3 * i + 1) * topInt e i) + ia e vCc (5 * i + 2) =
      ia e vSq (6 * i + 3) + 64 * ia e vCc (5 * i + 3) := by
  obtain ⟨_, hbd⟩ := FalconNorm.col3 (program := program)
  have h := holdsAt hs (FalconNorm.inSource_A (program := program) S.normColumn3 (by simp)).1
    (FalconNorm.inSource_A (program := program) S.normColumn3 (by simp)).2
  rw [hbd] at h
  have := eq_of_modZero h (i := i) (by
    rw [RealizedProgram.exprLen_add, RealizedProgram.exprLen_scale, RealizedProgram.exprLen_mul,
      exprLen_refA (by norm_disch), expr_normColumn1Digit, RealizedProgram.exprLen_reindex]
    rw [(FalconNorm.normDigit1Idx_size (program := program))]
    exact hi)
  rw [RealizedProgram.evalIntWith_add, RealizedProgram.evalIntWith_scale_const, RealizedProgram.evalIntWith_mul,
    evalIntWith_top e hi] at this
  simp (disch := norm_disch) only [(FalconNorm.domainField (program := program)), RealizedProgram.FieldInterp.centered,
    AField.spec_char, RealizedProgram.evalIntWith_add, evalIntWith_refA, expr_normColumn1Digit,
    expr_normColumn3Carry,
    expr_normColumn3Sq, expr_normColumn3Cc, RealizedProgram.evalIntWith_scale_const,
    RealizedProgram.evalIntWith_reindex,
    RealizedProgram.evalIntWith_leaf, (FalconNorm.normDigit1Idx_entry (program := program)) i hi,
    (FalconNorm.normCc2Idx_entry (program := program)) i hi, (FalconNorm.normSq3Idx_entry
    (program := program)) i hi,
    (FalconNorm.normCc3Idx_entry (program := program)) i hi] at this
  exact this

/-- **`norm.column4`**: `a₂² + c₃ = sq₄ + 64 c₄`. -/
theorem column4_int {e : program.Env I} (hs : program.SourceSatAt e) {i : ℕ} (hi : i < 1024) :
    topInt e i * topInt e i + ia e vCc (5 * i + 3) =
      ia e vSq (6 * i + 4) + 64 * ia e vCc (5 * i + 4) := by
  obtain ⟨_, hbd⟩ := FalconNorm.col4 (program := program)
  have h := holdsAt hs (FalconNorm.inSource_A (program := program) S.normColumn4 (by simp)).1
    (FalconNorm.inSource_A (program := program) S.normColumn4 (by simp)).2
  rw [hbd] at h
  have := eq_of_modZero h (i := i) (by
    rw [RealizedProgram.exprLen_add, RealizedProgram.exprLen_mul, exprLen_refA (by norm_disch),
        expr_normColumn4Digit,
      RealizedProgram.exprLen_reindex]
    rw [(FalconNorm.normDigit2Idx_size (program := program))]
    exact hi)
  rw [RealizedProgram.evalIntWith_add, RealizedProgram.evalIntWith_mul, evalIntWith_top e hi] at this
  simp (disch := norm_disch) only [(FalconNorm.domainField (program := program)), RealizedProgram.FieldInterp.centered,
    AField.spec_char, RealizedProgram.evalIntWith_add, evalIntWith_refA, expr_normColumn4Carry,
    expr_normColumn4Sq,
    expr_normColumn4Cc, RealizedProgram.evalIntWith_scale_const,
    RealizedProgram.evalIntWith_reindex,
    RealizedProgram.evalIntWith_leaf, (FalconNorm.normCc3Idx_entry (program := program)) i hi,
    (FalconNorm.normSq4Idx_entry (program := program)) i hi, (FalconNorm.normCc4Idx_entry
    (program := program)) i hi,
    ] at this
  exact this

/-- **`norm.column5`**: `c₄ = sq₅`. -/
theorem column5_int {e : program.Env I} (hs : program.SourceSatAt e) {i : ℕ} (hi : i < 1024) :
    ia e vCc (5 * i + 4) = ia e vSq (6 * i + 5) := by
  obtain ⟨_, hbd⟩ := FalconNorm.col5 (program := program)
  have h := holdsAt hs (FalconNorm.inSource_A (program := program) S.normColumn5 (by simp)).1
    (FalconNorm.inSource_A (program := program) S.normColumn5 (by simp)).2
  rw [hbd] at h
  have := eq_of_modZero h (i := i) (by
    rw [exprLen_refA (by norm_disch), expr_normColumn5Left, RealizedProgram.exprLen_reindex]
    rw [(FalconNorm.normCc4Idx_size (program := program))]
    exact hi)
  simp (disch := norm_disch) only [(FalconNorm.domainField (program := program)), RealizedProgram.FieldInterp.centered,
    AField.spec_char, evalIntWith_refA, expr_normColumn5Left, expr_normColumn5Right,
    RealizedProgram.evalIntWith_reindex,
    RealizedProgram.evalIntWith_leaf, (FalconNorm.normCc4Idx_entry (program := program)) i hi,
    (FalconNorm.normSq5Idx_entry (program := program)) i hi] at this
  exact this

/-! ## The batches and the complement -/

theorem coefInt_zero : (I (program.domainField dA)).coefInt 0 = 0 := by
  rw [(FalconNorm.domainField (program := program))]
  change (I fA).centered ((I fA).toNat 0) = 0
  rw [AField.toNat_zero]
  simp [RealizedProgram.FieldInterp.centered, AField.spec_char]

theorem coefInt_one : (I (program.domainField dA)).coefInt 1 = 1 := by
  rw [(FalconNorm.domainField (program := program))]
  change (I fA).centered ((I fA).toNat 1) = 1
  rw [AField.toNat_one]
  simp [RealizedProgram.FieldInterp.centered, AField.spec_char]

theorem centered_2 : (I (program.domainField dA)).centered 2 = 2 := by
  rw [(FalconNorm.domainField (program := program))]
  change (I fA).centered 2 = 2
  simp [RealizedProgram.FieldInterp.centered, AField.spec_char]

theorem centered_64 : (I (program.domainField dA)).centered 64 = 64 := by
  rw [(FalconNorm.domainField (program := program))]
  change (I fA).centered 64 = 64
  simp [RealizedProgram.FieldInterp.centered, AField.spec_char]

/-- **A coordinate of a value padded by the zero constant**, on the integers. -/
theorem evalIntWith_concatNormZero (e : program.Env I) {v n : ℕ} (hn : (program.value v).size = n)
    (j : ℕ) (hj : j ≤ n) :
    program.evalIntWith (program.reader e) dA (.concat (.leaf v) (.leaf vZ1)) j =
      if j < n then ia e v j else 0 := by
  rw [RealizedProgram.evalIntWith_concat, RealizedProgram.exprLen_leaf, hn]
  split_ifs with h
  · rfl
  · rw [RealizedProgram.evalIntWith_leaf, show j - n = 0 by omega]
    exact intOf_normZero _

/-- **The previous batch's digits** on the integers: `norm.nd` of batch `b − 1`, `0` for the first
batch. -/
def prevInt (e : program.Env I) (b m : ℕ) : ℤ :=
  if b = 0 then 0 else ia e vNd (6 * (b - 1) + m)

/-- **The square digits of batch `b`** in column `m`, on the integers: coefficients
`63 b, …, 63 b + 62` below `1024`. -/
def batchSqInt (e : program.Env I) (b m : ℕ) : ℤ :=
  ∑ s : Fin 63, if 63 * b + (s : ℕ) < 1024 then ia e vSq (6 * (63 * b + s) + m) else 0

/-- **The incoming batch carry** on the integers: `norm.nc` of column `m − 1`, `0` for column
`0`. -/
def ncInInt (e : program.Env I) (b m : ℕ) : ℤ :=
  if m = 0 then 0 else ia e vNc (5 * b + m - 1)

/-- **The outgoing batch carry** on the integers: `norm.nc` of column `m`, `0` for column `5`. -/
def ncOutInt (e : program.Env I) (b m : ℕ) : ℤ :=
  if m < 5 then ia e vNc (5 * b + m) else 0

theorem evalIntWith_normalizeNd (e : program.Env I) {b m : ℕ} (hb : b < 17) (hm : m < 6) :
    program.evalIntWith (program.reader e) dA (.ref S.normNormalizeNd) (6 * b + m) =
        prevInt e b m := by
  rw [evalIntWith_refA _ _ (by norm_disch), expr_normNormalizeNd,
      RealizedProgram.evalIntWith_reindex,
    (FalconNorm.normNdIdx_entry (program := program)) _ (by omega), prevInt]
  by_cases hb0 : b = 0
  · subst hb0
    rw [if_pos (by omega), if_pos rfl,
        evalIntWith_concatNormZero e (FalconNorm.sizes_A (program := program)).2.2.2.2.2.1 _ le_rfl,
      if_neg (lt_irrefl _)]
  · rw [if_neg (by omega), if_neg hb0,
      evalIntWith_concatNormZero e (FalconNorm.sizes_A
      (program := program)).2.2.2.2.2.1 _ (by omega),
      if_pos (by omega), show 6 * b + m - 6 = 6 * (b - 1) + m by omega]

theorem evalIntWith_normalizeNc (e : program.Env I) {b m : ℕ} (hb : b < 17) (hm : m < 6) :
    program.evalIntWith (program.reader e) dA (.ref S.normNormalizeNc) (6 * b + m) =
        ncInInt e b m := by
  rw [evalIntWith_refA _ _ (by norm_disch), expr_normNormalizeNc,
      RealizedProgram.evalIntWith_reindex,
    (FalconNorm.normNcIdx_entry (program := program)) _ (by omega), ncInInt, show (6 * b +
    m) % 6 = m by omega,
    show (6 * b + m) / 6 = b by omega]
  by_cases hm0 : m = 0
  · rw [if_pos hm0, if_pos hm0,
      evalIntWith_concatNormZero e (FalconNorm.sizes_A (program := program)).2.2.2.2.2.2.1 _ le_rfl,
      if_neg (lt_irrefl _)]
  · rw [if_neg hm0, if_neg hm0,
      evalIntWith_concatNormZero e (FalconNorm.sizes_A
      (program := program)).2.2.2.2.2.2.1 _ (by omega),
      if_pos (by omega)]

theorem evalIntWith_normalizeRight (e : program.Env I) {b m : ℕ} (hb : b < 17) (hm : m < 6) :
    program.evalIntWith (program.reader e) dA (.ref S.normNormalizeRight) (6 * b + m) =
        ncOutInt e b m := by
  rw [evalIntWith_refA _ _ (by norm_disch), expr_normNormalizeRight,
      RealizedProgram.evalIntWith_reindex,
    (FalconNorm.normNcOutIdx_entry (program := program)) _ (by omega), ncOutInt, show (6 * b +
    m) % 6 = m by omega,
    show (6 * b + m) / 6 = b by omega]
  by_cases hm5 : m < 5
  · rw [if_pos hm5, if_pos hm5,
      evalIntWith_concatNormZero e (FalconNorm.sizes_A
      (program := program)).2.2.2.2.2.2.1 _ (by omega),
      if_pos (by omega)]
  · rw [if_neg hm5, if_neg hm5,
      evalIntWith_concatNormZero e (FalconNorm.sizes_A (program := program)).2.2.2.2.2.2.1 _ le_rfl,
      if_neg (lt_irrefl _)]

theorem evalIntWith_normalizeSq (e : program.Env I) {b m : ℕ} (hb : b < 17) (hm : m < 6)
    (s : Fin 63) :
    program.evalIntWith (program.reader e) dA (.ref S.normNormalizeSq) ((6 * b + m) * 63 + s) =
      if 63 * b + (s : ℕ) < 1024 then ia e vSq (6 * (63 * b + s) + m) else 0 := by
  rw [evalIntWith_refA _ _ (by norm_disch), expr_normNormalizeSq,
      RealizedProgram.evalIntWith_reindex,
    (FalconNorm.normSqBatchIdx_entry (program := program)) b hb m hm s s.isLt]
  split_ifs with h1
  · rw [evalIntWith_concatNormZero e (FalconNorm.sizes_A (program := program)).2.2.2.1 _ (by omega),
      if_pos (by omega)]
  · rw [evalIntWith_concatNormZero e (FalconNorm.sizes_A (program := program)).2.2.2.1 _ le_rfl,
      if_neg (lt_irrefl _)]

/-- **`norm.normalize`**: batch `b`'s column `m`, `prev + Σ sq + nc_{m−1} = nd + 64 nc_m`. -/
theorem normalize_int {e : program.Env I} (hs : program.SourceSatAt e) {b m : ℕ}
    (hb : b < 17) (hm : m < 6) :
    prevInt e b m + batchSqInt e b m + ncInInt e b m =
      ia e vNd (6 * b + m) + 64 * ncOutInt e b m := by
  obtain ⟨_, hbd⟩ := FalconNorm.normalize (program := program)
  have h := holdsAt hs (FalconNorm.inSource_A (program := program) S.normNormalize (by simp)).1
    (FalconNorm.inSource_A (program := program) S.normNormalize (by simp)).2
  rw [hbd] at h
  have hj : 6 * b + m < 102 := by omega
  have := eq_of_modZero h (i := 6 * b + m) (by
    rw [RealizedProgram.exprLen_add, RealizedProgram.exprLen_add, exprLen_refA (by norm_disch),
        expr_normNormalizeNd,
      RealizedProgram.exprLen_reindex, (FalconNorm.idx_sizes (program := program)).1]
    exact hj)
  rw [RealizedProgram.evalIntWith_add, RealizedProgram.evalIntWith_add, RealizedProgram.evalIntWith_apply,
    RealizedProgram.NamedOp.applyInt_batched_sum coefInt_zero coefInt_one _ _ hj, RealizedProgram.evalIntWith_add,
    RealizedProgram.evalIntWith_scale_const, centered_64, RealizedProgram.evalIntWith_leaf,
    evalIntWith_normalizeNd e hb hm, evalIntWith_normalizeNc e hb hm,
    evalIntWith_normalizeRight e hb hm] at this
  rw [Finset.sum_congr rfl fun s _ => evalIntWith_normalizeSq e hb hm s] at this
  exact this

/-- The complement's target digits (`norm.target`, value `555`) read on the integers: the base-`64`
digits of `β² = 34034726`. -/
theorem intOf_normTarget (rd : program.Valuation I) {m : ℕ} (hm : m < 6) :
    program.intOf rd vTgt m = (NativeNorm.digit 34034726 m : ℤ) := by
  obtain ⟨hf, es, hk, he⟩ := FalconNorm.normTarget_digits (program := program)
  unfold RealizedProgram.intOf
  simp only [hk, he m hm, hf]
  have hd : NativeNorm.digit 34034726 m < 64 := Nat.mod_lt _ (by norm_disch)
  change (I fA).centered _ = _
  unfold RealizedProgram.FieldInterp.centered
  rw [AField.spec_char, if_pos (by omega)]

/-- **The incoming complement carry** on the integers: `norm.Dc` of column `m − 1`, `0` for
column `0`. -/
def dcInInt (e : program.Env I) (m : ℕ) : ℤ :=
  if m = 0 then 0 else ia e vDc (m - 1)

/-- **`norm.complement`**: `S_m + D_m + Dc_{m−1} = digit(β², m) + 64 Dc_m`, `S` the last batch's
digits. -/
theorem complement_int {e : program.Env I} (hs : program.SourceSatAt e) {m : ℕ}
    (hm : m < 6) :
    ia e vNd (96 + m) + ia e vD m + dcInInt e m =
      (NativeNorm.digit 34034726 m : ℤ) + 64 * ia e vDc m := by
  obtain ⟨_, hbd⟩ := FalconNorm.complement (program := program)
  have h := holdsAt hs (FalconNorm.inSource_A (program := program) S.normComplement (by simp)).1
    (FalconNorm.inSource_A (program := program) S.normComplement (by simp)).2
  rw [hbd] at h
  have := eq_of_modZero h (i := m) (by
    rw [RealizedProgram.exprLen_add, RealizedProgram.exprLen_add, exprLen_refA (by norm_disch),
        expr_normComplementNd,
      RealizedProgram.exprLen_reindex, (FalconNorm.idx_sizes (program := program)).2.2.2.2.1]
    exact hm)
  rw [RealizedProgram.evalIntWith_add, RealizedProgram.evalIntWith_add, RealizedProgram.evalIntWith_add,
    RealizedProgram.evalIntWith_scale_const, centered_64, RealizedProgram.evalIntWith_leaf,
    RealizedProgram.evalIntWith_leaf, RealizedProgram.evalIntWith_leaf, intOf_normTarget _ hm,
    evalIntWith_refA _ _ (by norm_disch), expr_normComplementNd,
    evalIntWith_refA _ _ (by norm_disch), expr_normComplementDc,
    RealizedProgram.evalIntWith_reindex, RealizedProgram.evalIntWith_reindex,
    (FalconNorm.normComplementNdIdx_entry (program := program)) m hm,
    (FalconNorm.normDcIdx_entry (program := program)) m hm,
    RealizedProgram.evalIntWith_leaf] at this
  rw [dcInInt]
  by_cases hm0 : m = 0
  · rw [if_pos hm0]
    rw [if_pos hm0,
        evalIntWith_concatNormZero e (FalconNorm.sizes_A
        (program := program)).2.2.2.2.2.2.2.2.1 _ le_rfl,
      if_neg (lt_irrefl _)] at this
    exact this
  · rw [if_neg hm0]
    rw [if_neg hm0,
        evalIntWith_concatNormZero e (FalconNorm.sizes_A
        (program := program)).2.2.2.2.2.2.2.2.1 _ (by omega),
      if_pos (by omega)] at this
    exact this

/-! ## The field equations -/

/-- The zero constant `normZero` reads `0` in domain `A`. -/
theorem evalE_normZero (e : program.Env I) :
    program.evalE (program.reader e) fA (.leaf vZ1) 0 = 0 := by
  obtain ⟨hcZ, hfZ, heZ, -⟩ := FalconNorm.consts_A (program := program)
  rw [RealizedProgram.evalE_leaf_of_isConstant e hcZ, RealizedProgram.constRead_of_valueField hfZ,
      heZ]
  exact (AField.decode_lt (FA := I fA) 0 (by norm_num)).trans Nat.cast_zero

/-- The zero constant `normCenterZeros` reads `0` in domain `A`. -/
theorem evalE_normCenterZeros (e : program.Env I) (i : ℕ) :
    program.evalE (program.reader e) fA (.leaf vZ) i = 0 := by
  obtain ⟨-, -, -, hcZs, hfZs, heZs, -⟩ := FalconNorm.consts_A (program := program)
  rw [RealizedProgram.evalE_leaf_of_isConstant e hcZs, RealizedProgram.constRead_of_valueField hfZs,
      heZs,
    List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> exact (AField.decode_lt (FA := I fA) 0 (by norm_num)).trans Nat.cast_zero

/-- **A coordinate of a value padded by the zero constant.** -/
theorem evalE_concatNormZero (e : program.Env I) {v n : ℕ} (hn : (program.value v).size = n)
    (j : ℕ) (hj : j ≤ n) :
    program.evalE (program.reader e) fA (.concat (.leaf v) (.leaf vZ1)) j =
      if j < n then rdA e v j else 0 := by
  rw [RealizedProgram.evalE_concat, RealizedProgram.exprLen_leaf, hn]
  split_ifs with h
  · rfl
  · rw [show j - n = 0 by omega]
    exact evalE_normZero e

/-- **`norm.top`**: the last complement carry is `0`. -/
theorem top_eq {e : program.Env I} (hs : program.SourceSatAt e) : rdA e vDc 5 = 0 := by
  obtain ⟨_, hbd⟩ := FalconNorm.top (program := program)
  have h := holdsAt hs (FalconNorm.inSource_A (program := program) S.normTop (by simp)).1
    (FalconNorm.inSource_A (program := program) S.normTop (by simp)).2
  rw [hbd] at h
  have := holdsAt_equalA h 0 (by
    rw [exprLen_refA (by norm_disch), expr_normTopCarry, RealizedProgram.exprLen_reindex,
        (FalconNorm.idx_sizes (program := program)).2.2.2.2.2.2.2.2]
    norm_num)
  change program.evalE _ fA (.ref S.normTopCarry) 0 = program.evalE _ fA (.leaf vZ1) 0 at this
  rw [evalE_refA _ _ (by norm_disch), expr_normTopCarry, RealizedProgram.evalE_reindex,
      (FalconNorm.normTopIdx_entry (program := program)), evalE_normZero] at this
  exact this

/-- **The type check of `norm.Dc`**: the complement carries are bits. -/
theorem dc_bool {e : program.Env I} (hs : program.SourceSatAt e) {m : ℕ} (hm : m < 6) :
    rdA e vDc m * rdA e vDc m = rdA e vDc m := by
  obtain ⟨_, hbd⟩ := FalconNorm.dcBool (program := program)
  have h := holdsAt hs (FalconNorm.inSource_A (program := program) (S.normDcBoolean) (by simp)).1
    (FalconNorm.inSource_A (program := program) (S.normDcBoolean) (by simp)).2
  rw [hbd] at h
  exact holdsAt_equalA h m (by rw [RealizedProgram.exprLen_mul, RealizedProgram.exprLen_leaf, (FalconNorm.sizes_A (program := program)).2.2.2.2.2.2.2.2.1]; exact hm)

/-- **The coefficient the norm reads**: `s₁` below `512`, then `s₂` (the norm's input
`s₁ ‖ s₂`). -/
def normInF (e : program.Env I) (i : ℕ) : (I fA).K :=
  if i < 512 then rdA e vS1 i else rdA e vS2 (i - 512)

/-- **The magnitude's top digit**: digit `2` of coefficient `i`, `0` for an `s₂` coefficient. -/
def topF (e : program.Env I) (i : ℕ) : (I fA).K :=
  if i < 512 then rdA e vA (3 * i + 2) else 0

theorem evalE_centerInput (e : program.Env I) {i : ℕ} (hi : i < 1024) :
    program.evalE (program.reader e) fA (.ref S.normCenterInput) i = normInF e i := by
  have h1 := (FalconNorm.sizes_A (program := program)).2.1
  have h2 := (FalconNorm.sizes_A (program := program)).1
  rw [evalE_refA _ _ (by norm_disch), expr_normCenterInput, normInF]
  by_cases h : i < 512
  · rw [if_pos h, RealizedProgram.evalE_wiring_part _ _ _ _ _ (j := 0) (k := i) (by simp)
      (by simp [RealizedProgram.exprLen_leaf, h1, h])
      (by simp [FalconNorm.normCenterInputIdx_entry (program := program) i hi,
          RealizedProgram.partBase])]
    rfl
  · rw [if_neg h, RealizedProgram.evalE_wiring_part _ _ _ _ _ (j := 1) (k := i - 512) (by simp)
      (by simp [RealizedProgram.exprLen_leaf, h2]; omega)
      (by simp [FalconNorm.normCenterInputIdx_entry (program := program) i hi,
          RealizedProgram.partBase,
        RealizedProgram.exprLen_leaf, h1]; omega)]
    rfl

theorem evalE_centerDigit2 (e : program.Env I) {i : ℕ} (hi : i < 1024) :
    program.evalE (program.reader e) fA (.ref S.normCenterDigit2) i = topF e i := by
  rw [evalE_refA _ _ (by norm_disch), expr_normCenterDigit2, RealizedProgram.evalE_reindex,
      (FalconNorm.normDigit2Idx_entry (program := program)) i hi, topF]
  by_cases h : i < 512
  · rw [if_pos h, if_pos h,
      evalE_concatNormZero e (FalconNorm.sizes_A (program := program)).2.2.1 _ (by omega),
      if_pos (by omega)]
  · rw [if_neg h, if_neg h,
      evalE_concatNormZero e (FalconNorm.sizes_A (program := program)).2.2.1 _ le_rfl,
      if_neg (lt_irrefl _)]

/-- Constants below `q` decode to their casts. -/
theorem decode_A {c : ℕ} (hc : c < 12289) : (I fA).decode c = (c : (I fA).K) :=
  AField.decode_lt c hc

/-- **`norm.center`**: `v² = mag²`, `v` the coefficient and `mag = a₀ + 64 a₁ + 4096 a₂` its
magnitude (`a₂` the top digit, `topF`). -/
theorem center_eq {e : program.Env I} (hs : program.SourceSatAt e) {i : ℕ} (hi : i < 1024) :
    normInF e i * normInF e i =
      (rdA e vA (3 * i) + 64 * rdA e vA (3 * i + 1) + 4096 * topF e i) *
        (rdA e vA (3 * i) + 64 * rdA e vA (3 * i + 1) + 4096 * topF e i) := by
  obtain ⟨_, hbd⟩ := FalconNorm.center (program := program)
  have h := holdsAt hs (FalconNorm.inSource_A (program := program) S.normCenter (by simp)).1
    (FalconNorm.inSource_A (program := program) S.normCenter (by simp)).2
  rw [hbd] at h
  have := holdsAt_equalA h i (by
    rw [RealizedProgram.exprLen_add, RealizedProgram.exprLen_mul, exprLen_refA (by norm_disch),
        expr_normCenterInput,
      RealizedProgram.exprLen_reindex, (FalconNorm.normCenterInputIdx_size (program := program))]
    exact hi)
  change program.evalE _ fA _ i = program.evalE _ fA (.leaf vZ) i at this
  rw [evalE_normCenterZeros, RealizedProgram.evalE_add, RealizedProgram.evalE_mul,
      RealizedProgram.evalE_scale_const,
    RealizedProgram.evalE_mul, RealizedProgram.evalE_add, RealizedProgram.evalE_add, RealizedProgram.evalE_scale_const,
    RealizedProgram.evalE_scale_const, evalE_centerInput e hi, evalE_centerDigit2 e hi,
    evalE_refA _ _ (by norm_disch),
    expr_normCenterDigit0, evalE_refA _ _ (by norm_disch), expr_normCenterDigit1,
    RealizedProgram.evalE_reindex,
    RealizedProgram.evalE_reindex, (FalconNorm.normDigit0Idx_entry (program := program)) i hi,
    (FalconNorm.normDigit1Idx_entry (program := program)) i hi] at this
  try dsimp only at this
  simp (disch := norm_num) only [AField.decode_lt] at this
  change normInF e i * normInF e i + ((12288 : ℕ) : (I fA).K) *
    ((rdA e vA (3 * i) + ((64 : ℕ) : (I fA).K) * rdA e vA (3 * i + 1) +
      ((4096 : ℕ) : (I fA).K) * topF e i) *
    (rdA e vA (3 * i) + ((64 : ℕ) : (I fA).K) * rdA e vA (3 * i + 1) +
      ((4096 : ℕ) : (I fA).K) * topF e i)) = 0 at this
  have hq : ((12288 : ℕ) : (I fA).K) = -1 := by
    have h0 : ((12289 : ℕ) : (I fA).K) = 0 := CharP.cast_eq_zero _ 12289
    push_cast at h0 ⊢
    linear_combination h0
  rw [hq] at this
  push_cast at this
  linear_combination this

/-- **The parity bit** of `s₂` coefficient `i`: its middle digit minus twice its top digit. -/
def parityF (e : program.Env I) (i : ℕ) : (I fA).K :=
  rdA e vA (3 * (512 + i) + 1) - 2 * rdA e vA (3 * (512 + i) + 2)

/-- **`encoding.b.boolean`**: the parity bit of every `s₂` coefficient is a bit. -/
theorem parity_bool {e : program.Env I} (hs : program.SourceSatAt e) {i : ℕ} (hi : i < 512) :
    parityF e i * parityF e i = parityF e i := by
  obtain ⟨_, hbd⟩ := FalconNorm.encB (program := program)
  have h := holdsAt hs (FalconNorm.inSource_A (program := program) (S.encodingBBoolean) (by simp)).1
    (FalconNorm.inSource_A (program := program) (S.encodingBBoolean) (by simp)).2
  rw [hbd] at h
  have := holdsAt_equalA h i (by
    rw [RealizedProgram.exprLen_mul, exprLen_refA (by norm_disch), exprB,
        RealizedProgram.exprLen_add,
      exprLen_refA (by norm_disch), exprMid, RealizedProgram.exprLen_reindex, (FalconNorm.idx_enc
      (program := program)).2.2.2]
    exact hi)
  change program.evalE _ fA (.mul (.ref (eBt program)) (.ref (eBt program))) i = program.evalE _ fA (.ref (eBt program)) i at this
  have h529 : program.evalE (program.reader e) fA (.ref (eBt program)) i = parityF e i := by
    rw [evalE_refA _ _ (by norm_disch), exprB, RealizedProgram.evalE_add,
        RealizedProgram.evalE_scale_const,
      evalE_refA _ _ (by norm_disch), exprMid, evalE_refA _ _ (by norm_disch), exprHigh,
      RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex, (FalconNorm.idx_enc (program := program)).2.1 i hi, (FalconNorm.idx_enc (program := program)).1 i hi, parityF,
      decode_A (by norm_num)]
    have hq : ((12287 : ℕ) : (I fA).K) = -2 := by
      have h0 : ((12289 : ℕ) : (I fA).K) = 0 := CharP.cast_eq_zero _ 12289
      push_cast at h0 ⊢
      linear_combination h0
    rw [hq]
    unfold rdA
    ring
  rw [RealizedProgram.evalE_mul, h529] at this
  exact this

/-! ## The advice -/

/-- **The integer reading of a value of `A`** as a natural. -/
def nA (e : program.Env I) (v j : ℕ) : ℕ := (I fA).toNat (rdA e v j)

/-- The integer reading of a natural below `q` in `FA` is the natural. -/
theorem toNat_natCast_A {k : ℕ} (hk : k < 12289) : (I fA).toNat (k : (I fA).K) = k :=
  AField.toNat_natCast hk

/-- **The integer reading of a non-constant value of `A`** is its natural reading. -/
theorem ia_eq_nA (e : program.Env I) {v : ℕ} (hf : program.valueField v = fA)
    (hc : program.isConstant v = false) (j : ℕ) : ia e v j = nA e v j := by
  have hint : program.intOf (program.reader e) v j =
      ((I (program.valueField v)).toNat (program.reader e v j) : ℤ) := by
    unfold RealizedProgram.intOf
    unfold RealizedProgram.isConstant at hc
    split
    · rename_i es h
      rw [h] at hc
      cases hc
    · rename_i x h
      exact absurd h (kind_ne_bound _ x)
    · rfl
  rw [ia, hint, nA, rdA, RealizedProgram.evalE_leaf, RealizedProgram.toNat_castElt hf]

/-- **A prime-typed value of `A` is the cast of its natural reading.** -/
theorem nA_cast {e : program.Env I} (hs : program.SourceSatAt e) {v : ℕ} (hv : PrimeA program v)
    {j : ℕ} (hj : j < (program.value v).size) : ((nA e v j : ℕ) : (I fA).K) = rdA e v j := by
  have := intOf_cast hs hv hj
  rw [ia_eq_nA e hv.2.2.2.2.1 hv.2.2.2.2.2, Int.cast_natCast] at this
  exact this

/-- **Limb `l` of a column carry** `norm.cc[j]`, base `64`. -/
def ccLimb (e : program.Env I) (j : ℕ) (l : Fin 2) : (I fA).K :=
  ((if (l : ℕ) = 0 then nA e vCc j % 64 else nA e vCc j / 64 : ℕ) : (I fA).K)

/-- **The native norm's witness read off the program** (`NativeNorm.Wit`): the magnitude digits
`norm.a`, the square digits `norm.sq`, each carry `norm.cc` in two base-`64` limbs, the batch
digits and carries `norm.nd`, `norm.nc`, the complement `norm.D` and its carries `norm.Dc`. -/
def normWit (e : program.Env I) : NativeNorm.Wit (I fA).K where
  square i := ⟨fun l => rdA e vA (3 * i + l), fun m => rdA e vSq (6 * i + m),
    fun m l => ccLimb e (5 * i + m) l⟩
  batch b := ⟨fun m => rdA e vNd (6 * b + m), fun m => rdA e vNc (5 * b + m)⟩
  D m := rdA e vD m
  Dcarry m := rdA e vDc m

/-- **A column carry is its two limbs.** -/
theorem carryVal_normWit {e : program.Env I} (hs : program.SourceSatAt e) (i : Fin 1024)
    (m : Fin 5) : NativeNorm.carryVal ((normWit e).square i) m = rdA e vCc (5 * i + m) := by
  unfold NativeNorm.carryVal
  simp only [normWit, List.ofFn_succ, List.ofFn_zero, Range.reconstruct_cons]
  simp only [Range.reconstruct, List.zipIdx_nil, List.map_nil, List.sum_nil, mul_zero, add_zero,
    ccLimb, Fin.isValue, Fin.val_zero, Fin.val_succ, ite_true, show (0 : ℕ) + 1 ≠ 0 by omega,
    ite_false]
  rw [← nA_cast hs (primeA (program := program) (v := vCc) (by simp)) (by rw [(FalconNorm.sizes_A (program := program)).2.2.2.2.1]; omega)]
  have := Nat.mod_add_div (nA e vCc (5 * ↑i + ↑m)) 64
  exact_mod_cast congrArg (Nat.cast : ℕ → (I fA).K) this

/-- **The advice of the algebra read off the program** (`Native.Committed`): `signature.s1`,
the norm's witness (`normWit`), and the encoding's high slack digit `slackHi`. -/
def algOf (e : program.Env I) (slackHi : (I fA).K) :
    Native.Committed (I fA).K :=
  ⟨fun i => rdA e vS1 i, normWit e, slackHi⟩

theorem algOf_s1 (e : program.Env I) (slackHi : (I fA).K) (i : Fin falcon512.n) :
    (algOf e slackHi).s1 i = rdA e vS1 i := rfl

theorem normInputs_algOf (e : program.Env I) (slackHi : (I fA).K) (i : Fin 1024) :
    Native.normInputs (s2F e) (algOf e slackHi) i = normInF e i := by
  unfold Native.normInputs normInF
  by_cases h : (i : ℕ) < 512
  · rw [dif_pos (show (i : ℕ) < falcon512.n from h), if_pos h]
    simp only [algOf]
  · rw [dif_neg (show ¬ (i : ℕ) < falcon512.n from h), if_neg h]
    simp only [s2F, rdA]
    rfl

/-- The top digit's integer reading casts to the top digit. -/
theorem topInt_cast {e : program.Env I} (hs : program.SourceSatAt e) {i : ℕ} (hi : i < 1024) :
    ((topInt e i : ℤ) : (I fA).K) = topF e i := by
  unfold topInt topF
  split_ifs with h
  · exact intOf_cast hs (primeA (program := program) (v := vA) (by simp)) (by rw [(FalconNorm.sizes_A (program := program)).2.2.1]; omega)
  · exact Int.cast_zero

/-- The limbs the schoolbook square reads: the magnitude digits, the top one `topF`. -/
theorem limbs_normWit (e : program.Env I) (i : Fin 1024) (l : Fin 3) :
    NativeNorm.limbs (decide (512 ≤ (i : ℕ))) ((normWit e).square i) l =
      if (l : ℕ) = 2 then topF e i else rdA e vA (3 * i + l) := by
  unfold NativeNorm.limbs topF
  by_cases hl : (l : ℕ) = 2
  · rw [if_pos hl]
    by_cases hi : (i : ℕ) < 512
    · rw [if_neg (by simp; omega), if_pos hi]
      simp only [normWit, hl]
    · rw [if_pos (by simp; omega), if_neg hi]
  · rw [if_neg hl, if_neg (by simp [hl])]
    simp only [normWit]

/-- **The square check of coefficient `i`** holds (`NativeNorm.square_ok_iff`): `norm.center` and
the six columns, cast from the integers (`column0_int` … `column5_int`). -/
theorem square_ok {e : program.Env I} (hs : program.SourceSatAt e) (slackHi : (I fA).K)
    (i : Fin 1024) :
    (NativeNorm.square (decide (512 ≤ (i : ℕ)))
      (Native.normInputs (s2F e) (algOf e slackHi) i)
      ((normWit e).square i)).ok = true := by
  have hi := i.isLt
  rw [NativeNorm.square_ok_iff, normInputs_algOf]
  have hl : ∀ l : Fin 3, NativeNorm.limbs (decide (512 ≤ (i : ℕ))) ((normWit e).square i) l =
      if (l : ℕ) = 2 then topF e i else rdA e vA (3 * i + l) := limbs_normWit e i
  have c548 : ∀ j < 3072, ((ia e vA j : ℤ) : (I fA).K) = rdA e vA j := fun j hj =>
    intOf_cast hs (primeA (program := program) (v := vA) (by simp)) (by rw [(FalconNorm.sizes_A (program := program)).2.2.1]; exact hj)
  have c549 : ∀ j < 6144, ((ia e vSq j : ℤ) : (I fA).K) = rdA e vSq j := fun j hj =>
    intOf_cast hs (primeA (program := program) (v := vSq) (by simp)) (by rw [(FalconNorm.sizes_A (program := program)).2.2.2.1]; exact hj)
  have c550 : ∀ j < 5120, ((ia e vCc j : ℤ) : (I fA).K) = rdA e vCc j := fun j hj =>
    intOf_cast hs (primeA (program := program) (v := vCc) (by simp)) (by rw [(FalconNorm.sizes_A (program := program)).2.2.2.2.1]; exact hj)
  have ht := topInt_cast hs hi
  refine ⟨?_, fun m => ?_⟩
  · rw [center_eq hs hi]
    unfold NativeNorm.mag
    simp only [List.ofFn_succ, List.ofFn_zero, Range.reconstruct_cons, hl]
    simp only [Range.reconstruct, List.zipIdx_nil, List.map_nil, List.sum_nil, Fin.isValue,
      Fin.val_zero, Fin.val_succ]
    norm_num
    ring
  · have hcv : ∀ m' : Fin 5, NativeNorm.carryVal ((normWit e).square i) m' =
        rdA e vCc (5 * i + m') := carryVal_normWit hs i
    fin_cases m
    · have h0 := congrArg (Int.cast : ℤ → (I fA).K) (column0_int hs hi)
      push_cast at h0
      rw [c548 (3 * i) (by omega), c549 (6 * i) (by omega), c550 (5 * i) (by omega)] at h0
      simp only [NativeNorm.colprod, Fin.sum_univ_three, hl, NativeNorm.carryIn,
        NativeNorm.carryOut, hcv]
      norm_num
      simp only [normWit]
      linear_combination h0
    · have h0 := congrArg (Int.cast : ℤ → (I fA).K) (column1_int hs hi)
      push_cast at h0
      rw [c548 (3 * i) (by omega), c548 (3 * i + 1) (by omega), c549 (6 * i + 1) (by omega),
        c550 (5 * i) (by omega), c550 (5 * i + 1) (by omega)] at h0
      simp only [NativeNorm.colprod, Fin.sum_univ_three, hl, NativeNorm.carryIn,
        NativeNorm.carryOut, hcv]
      norm_num
      simp only [normWit]
      linear_combination h0
    · have h0 := congrArg (Int.cast : ℤ → (I fA).K) (column2_int hs hi)
      push_cast at h0
      rw [c548 (3 * i) (by omega), c548 (3 * i + 1) (by omega), ht, c549 (6 * i + 2) (by omega),
        c550 (5 * i + 1) (by omega), c550 (5 * i + 2) (by omega)] at h0
      simp only [NativeNorm.colprod, Fin.sum_univ_three, hl, NativeNorm.carryIn,
        NativeNorm.carryOut, hcv]
      norm_num
      simp only [normWit]
      linear_combination h0
    · have h0 := congrArg (Int.cast : ℤ → (I fA).K) (column3_int hs hi)
      push_cast at h0
      rw [c548 (3 * i + 1) (by omega), ht, c549 (6 * i + 3) (by omega),
        c550 (5 * i + 2) (by omega), c550 (5 * i + 3) (by omega)] at h0
      simp only [NativeNorm.colprod, Fin.sum_univ_three, hl, NativeNorm.carryIn,
        NativeNorm.carryOut, hcv]
      norm_num
      simp only [normWit]
      linear_combination h0
    · have h0 := congrArg (Int.cast : ℤ → (I fA).K) (column4_int hs hi)
      push_cast at h0
      rw [ht, c549 (6 * i + 4) (by omega), c550 (5 * i + 3) (by omega),
        c550 (5 * i + 4) (by omega)] at h0
      simp only [NativeNorm.colprod, Fin.sum_univ_three, hl, NativeNorm.carryIn,
        NativeNorm.carryOut, hcv]
      norm_num
      simp only [normWit]
      linear_combination h0
    · have h0 := congrArg (Int.cast : ℤ → (I fA).K) (column5_int hs hi)
      push_cast at h0
      rw [c549 (6 * i + 5) (by omega), c550 (5 * i + 4) (by omega)] at h0
      simp only [NativeNorm.colprod, Fin.sum_univ_three, hl, NativeNorm.carryIn,
        NativeNorm.carryOut, hcv]
      norm_num
      simp only [normWit]
      linear_combination h0

/-- The integer readings of domain `A`'s prime-typed values cast to the values. -/
theorem normNd_cast {e : program.Env I} (hs : program.SourceSatAt e) {j : ℕ} (hj : j < 102) :
    ((ia e vNd j : ℤ) : (I fA).K) = rdA e vNd j :=
  intOf_cast hs (primeA (program := program) (v := vNd) (by simp)) (by rw [(FalconNorm.sizes_A (program := program)).2.2.2.2.2.1]; exact hj)

theorem normNc_cast {e : program.Env I} (hs : program.SourceSatAt e) {j : ℕ} (hj : j < 85) :
    ((ia e vNc j : ℤ) : (I fA).K) = rdA e vNc j :=
  intOf_cast hs (primeA (program := program) (v := vNc) (by simp)) (by rw [(FalconNorm.sizes_A (program := program)).2.2.2.2.2.2.1]; exact hj)

theorem normD_cast {e : program.Env I} (hs : program.SourceSatAt e) {j : ℕ} (hj : j < 6) :
    ((ia e vD j : ℤ) : (I fA).K) = rdA e vD j :=
  intOf_cast hs (primeA (program := program) (v := vD) (by simp)) (by rw [(FalconNorm.sizes_A (program := program)).2.2.2.2.2.2.2.1]; exact hj)

theorem normSq_cast {e : program.Env I} (hs : program.SourceSatAt e) {j : ℕ} (hj : j < 6144) :
    ((ia e vSq j : ℤ) : (I fA).K) = rdA e vSq j :=
  intOf_cast hs (primeA (program := program) (v := vSq) (by simp)) (by rw [(FalconNorm.sizes_A (program := program)).2.2.2.1]; exact hj)

/-- The complement carries `norm.Dc` (bits by their type check) cast from their integer
readings. -/
theorem normDc_cast {e : program.Env I} (hs : program.SourceSatAt e) {j : ℕ} (hj : j < 6) :
    ((ia e vDc j : ℤ) : (I fA).K) = rdA e vDc j := by
  rw [ia_eq_nA e (FalconNorm.fields_A (program := program)).1 (FalconNorm.fields_A (program := program)).2, Int.cast_natCast, nA]
  rcases eq_zero_or_one_of_sq_eq_self ((sq _).trans (dc_bool hs hj)) with h | h
  · rw [h]
    change (((I fA).toNat 0 : ℕ) : (I fA).K) = 0
    rw [AField.toNat_zero, Nat.cast_zero]
  · rw [h]
    change (((I fA).toNat 1 : ℕ) : (I fA).K) = 1
    rw [AField.toNat_one, Nat.cast_one]

/-- **The batch normalization of batch `b`** holds (`NativeNorm.batchNormalize_ok_iff`), cast from
`norm.normalize` (`normalize_int`). -/
theorem batch_ok {e : program.Env I} (hs : program.SourceSatAt e) (b : Fin 17) :
    (NativeNorm.batchNormalize (NativeNorm.batchCol (normWit e) b) ((normWit e).batch b)).ok =
      true := by
  rw [NativeNorm.batchNormalize_ok_iff]
  intro m
  have hb := b.isLt
  have hm := m.isLt
  have h := congrArg (Int.cast : ℤ → (I fA).K) (normalize_int hs hb hm)
  push_cast at h
  have hprev : ((prevInt e b m : ℤ) : (I fA).K) = NativeNorm.prevDigits (normWit e) b m := by
    unfold prevInt NativeNorm.prevDigits
    split_ifs with h0
    · exact Int.cast_zero
    · rw [normNd_cast hs (by omega)]
      simp only [normWit]
  have hsq : ((batchSqInt e b m : ℤ) : (I fA).K) =
      ∑ k ∈ Finset.Ico (NativeNorm.startOf b) (NativeNorm.startOf ((b : ℕ) + 1)),
        NativeNorm.sqAt (normWit e) k m := by
    rw [NativeNorm.sum_Ico_startOf (fun k hk => by rw [NativeNorm.sqAt, dif_neg (by omega)]) hb,
      batchSqInt, Int.cast_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold NativeNorm.sqAt
    split_ifs with h1
    · rw [normSq_cast hs (by omega)]
      simp only [normWit]
    · exact Int.cast_zero
  have hin : ((ncInInt e b m : ℤ) : (I fA).K) =
      NativeNorm.carryIn ((normWit e).batch b).ncarry m := by
    unfold ncInInt NativeNorm.carryIn
    split_ifs with h0
    · exact Int.cast_zero
    · rw [normNc_cast hs (by omega)]
      simp only [normWit]
      congr 2
      omega
  have hout : ((ncOutInt e b m : ℤ) : (I fA).K) =
      NativeNorm.carryOut ((normWit e).batch b).ncarry m := by
    unfold ncOutInt NativeNorm.carryOut
    split_ifs with h0
    · rw [normNc_cast hs (by omega)]
      simp only [normWit]
    · exact Int.cast_zero
  rw [hprev, hsq, hin, hout, normNd_cast hs (by omega)] at h
  unfold NativeNorm.batchCol
  simp only [normWit] at h ⊢
  linear_combination h

/-- **The complement bound** holds (`NativeNorm.leqConst_ok_iff`): `norm.Dc` bits, the
complement's columns (`complement_int`) and the last carry `0` (`norm.top`). -/
theorem bound_ok {e : program.Env I} (hs : program.SourceSatAt e) :
    (NativeNorm.leqConst 34034726 ((normWit e).batch 16).ndig (normWit e).D
      (normWit e).Dcarry).ok = true := by
  rw [NativeNorm.leqConst_ok_iff]
  refine ⟨fun m => ?_, fun m => ?_, by simp only [normWit]; exact top_eq hs⟩
  · have := dc_bool hs m.isLt
    simp only [normWit]
    linear_combination this
  · have hm := m.isLt
    have h := congrArg (Int.cast : ℤ → (I fA).K) (complement_int hs hm)
    push_cast at h
    have hdc : ((dcInInt e m : ℤ) : (I fA).K) = NativeNorm.dcIn (normWit e).Dcarry m := by
      unfold dcInInt NativeNorm.dcIn
      split_ifs with h0
      · exact Int.cast_zero
      · rw [normDc_cast hs (by omega)]
        simp only [normWit]
    rw [normNd_cast hs (by omega), normD_cast hs hm, normDc_cast hs hm, hdc] at h
    simp only [normWit] at h ⊢
    linear_combination h

/-- **The native norm's constraint groups hold** at the program's witness (`NativeNorm.Holds`). -/
theorem normHolds {e : program.Env I} (hs : program.SourceSatAt e) (slackHi : (I fA).K) :
    NativeNorm.Holds (Native.normInputs (s2F e) (algOf e slackHi))
      (algOf e slackHi).norm :=
  ⟨square_ok hs slackHi, batch_ok hs, bound_ok hs⟩

/-- **The encoding's Boolean checks hold** (`encoding.b.boolean`, `parity_bool`). -/
theorem encodingBits {e : program.Env I} (hs : program.SourceSatAt e)
    (slackHi : (I fA).K) : NativeEncoding.BitsHold (algOf e slackHi).norm := by
  intro i
  have := parity_bool hs i.isLt
  have hp : NativeEncoding.parityBit (algOf e slackHi).norm i = parityF e i := by
    simp only [NativeEncoding.parityBit, NativeEncoding.high, algOf, normWit, parityF]
    norm_num
  rw [hp]
  linear_combination this

/-! ## The range requests -/

/-- **A range membership of a value of `A`, read at its predicate.** -/
theorem natBelow_pred {e : program.Env I} (hs : program.SourceSatAt e) {p v n sz : ℕ}
    (hp : p < program.predicates.length) (hsrc : program.inSource (program.predicate p) = true)
    {real : RealizedProgram.InRealization} (hb : (program.predicate p).body = .mem dA [.leaf v] (.range n) real)
    (hsz : (program.value v).size = sz) {i : ℕ} (hi : i < sz) :
    Range.IsNatBelow n (rdA e v i) := by
  have h := holdsAt hs hp hsrc
  rw [hb] at h
  obtain ⟨k, hk, hkv⟩ := natBelow_of_mem h (i := i) (by rw [RealizedProgram.exprLen_leaf, hsz]; exact hi)
  exact ⟨k, hk, hkv.symm⟩

theorem normA_below {e : program.Env I} (hs : program.SourceSatAt e) {j : ℕ} (hj : j < 3072) :
    Range.IsNatBelow 64 (rdA e vA j) :=
  natBelow_pred hs (FalconNorm.inSource_A (program := program) (S.normARange) (by simp)).1
    (FalconNorm.inSource_A (program := program) (S.normARange) (by simp)).2 (FalconNorm.rangeA
        (program := program)).choose_spec (FalconNorm.sizes_A (program := program)).2.2.1 hj

theorem normSq_below {e : program.Env I} (hs : program.SourceSatAt e) {j : ℕ} (hj : j < 6144) :
    Range.IsNatBelow 64 (rdA e vSq j) :=
  natBelow_pred hs (FalconNorm.inSource_A (program := program) S.normSqRange (by simp)).1
    (FalconNorm.inSource_A (program := program) S.normSqRange (by simp)).2 (FalconNorm.rangeSq
        (program := program)).choose_spec (FalconNorm.sizes_A (program := program)).2.2.2.1 hj

theorem normCc_below {e : program.Env I} (hs : program.SourceSatAt e) {j : ℕ} (hj : j < 5120) :
    Range.IsNatBelow 189 (rdA e vCc j) :=
  natBelow_pred hs (FalconNorm.inSource_A (program := program) S.normCcRange (by simp)).1
    (FalconNorm.inSource_A (program := program) S.normCcRange (by simp)).2 (FalconNorm.rangeCc
        (program := program)).choose_spec (FalconNorm.sizes_A (program := program)).2.2.2.2.1 hj

theorem normNd_below {e : program.Env I} (hs : program.SourceSatAt e) {j : ℕ} (hj : j < 102) :
    Range.IsNatBelow 64 (rdA e vNd j) :=
  natBelow_pred hs (FalconNorm.inSource_A (program := program) S.normNdRange (by simp)).1
    (FalconNorm.inSource_A (program := program) S.normNdRange (by simp)).2 (FalconNorm.rangeNd
        (program := program)).choose_spec (FalconNorm.sizes_A (program := program)).2.2.2.2.2.1 hj

theorem normNc_below {e : program.Env I} (hs : program.SourceSatAt e) {j : ℕ} (hj : j < 85) :
    Range.IsNatBelow 64 (rdA e vNc j) :=
  natBelow_pred hs (FalconNorm.inSource_A (program := program) S.normNcRange (by simp)).1
    (FalconNorm.inSource_A (program := program) S.normNcRange (by simp)).2 (FalconNorm.rangeNc
        (program := program)).choose_spec (FalconNorm.sizes_A (program := program)).2.2.2.2.2.2.1 hj

theorem normD_below {e : program.Env I} (hs : program.SourceSatAt e) {j : ℕ} (hj : j < 6) :
    Range.IsNatBelow 64 (rdA e vD j) :=
  natBelow_pred hs (FalconNorm.inSource_A (program := program) S.normDRange (by simp)).1
    (FalconNorm.inSource_A (program := program) S.normDRange (by simp)).2 (FalconNorm.rangeD
        (program := program)).choose_spec (FalconNorm.sizes_A
        (program := program)).2.2.2.2.2.2.2.1 hj

/-- **A column carry's limbs are below `64`**: the carry is below `189` (`norm.cc`). -/
theorem ccLimb_below {e : program.Env I} (hs : program.SourceSatAt e) {j : ℕ} (hj : j < 5120)
    (l : Fin 2) : Range.IsNatBelow 64 (ccLimb e j l) := by
  obtain ⟨k, hk, hkv⟩ := normCc_below hs hj
  have hn : nA e vCc j = k := by
    rw [nA, ← hkv, toNat_natCast_A (by omega)]
  unfold ccLimb
  rw [hn]
  split_ifs with hl
  · exact ⟨k % 64, Nat.mod_lt _ (by norm_disch), rfl⟩
  · exact ⟨k / 64, by omega, rfl⟩

/-- **The norm's digits are below `64`** (`norm.a`, `norm.sq`, `norm.cc`, `norm.nd`, `norm.nc`,
`norm.D`). -/
theorem digitsBelow {e : program.Env I} (hs : program.SourceSatAt e) :
    NativeNorm.DigitsBelow (normWit e) where
  a i l := by
    simp only [normWit]
    exact normA_below hs (by have := i.isLt; have := l.isLt; omega)
  sq i m := by
    simp only [normWit]
    exact normSq_below hs (by have := i.isLt; have := m.isLt; omega)
  carry i m l := by
    simp only [normWit]
    exact ccLimb_below hs (by have := i.isLt; have := m.isLt; omega) l
  ndig b m := by
    simp only [normWit]
    exact normNd_below hs (by have := b.isLt; have := m.isLt; omega)
  ncarry b m := by
    simp only [normWit]
    exact normNc_below hs (by have := b.isLt; have := m.isLt; omega)
  D m := by
    simp only [normWit]
    exact normD_below hs m.isLt

/-- **The high part of `s₂` coefficient `i`**: the top digit slot `norm.a[3 (512 + i) + 2]`. -/
def highF (e : program.Env I) (i : ℕ) : (I fA).K :=
  rdA e vA (3 * (512 + i) + 2)

theorem evalE_encodingHigh (e : program.Env I) {i : ℕ} (hi : i < 512) :
    program.evalE (program.reader e) fA (.ref (eHi program)) i = highF e i := by
  rw [evalE_refA _ _ (by norm_disch), exprHigh, RealizedProgram.evalE_reindex,
      (FalconNorm.idx_enc (program := program)).1 i hi]
  rfl

theorem exprLen_encodingHigh : program.exprLen (.ref (eHi program)) = 512 := by
  rw [exprLen_refA (by norm_disch), exprHigh, RealizedProgram.exprLen_reindex,
      (FalconNorm.idx_enc (program := program)).2.2.1]

/-- **`encoding.high`**: the high part of every `s₂` coefficient is below `16`. -/
theorem high_below {e : program.Env I} (hs : program.SourceSatAt e) {i : ℕ} (hi : i < 512) :
    ∃ k : ℕ, k < 16 ∧ (k : (I fA).K) = highF e i := by
  obtain ⟨_, hbd⟩ := FalconNorm.high (program := program)
  have h := holdsAt hs (FalconNorm.inSource_A (program := program) (S.encodingHigh) (by simp)).1
    (FalconNorm.inSource_A (program := program) (S.encodingHigh) (by simp)).2
  rw [hbd] at h
  obtain ⟨k, hk, hkv⟩ := natBelow_of_mem h (i := i) (by rw [exprLen_encodingHigh]; exact hi)
  refine ⟨k, hk, ?_⟩
  change program.evalE _ fA (.ref (eHi program)) i = _ at hkv
  rw [evalE_encodingHigh e hi] at hkv
  exact hkv.symm

/-- **`encoding.slack`**: the slack `392 − Σ h` of the high parts is a natural below `393`. -/
theorem slack_below {e : program.Env I} (hs : program.SourceSatAt e) :
    ∃ k : ℕ, k < 393 ∧ (k : (I fA).K) = 392 - ∑ i : Fin 512, highF e i := by
  obtain ⟨_, hbd⟩ := FalconNorm.slack (program := program)
  have h := holdsAt hs (FalconNorm.inSource_A (program := program) (S.encodingSlack) (by simp)).1
    (FalconNorm.inSource_A (program := program) (S.encodingSlack) (by simp)).2
  rw [hbd] at h
  obtain ⟨k, hk, hkv⟩ := natBelow_of_mem h (i := 0) (by
    rw [RealizedProgram.exprLen_add, RealizedProgram.exprLen_scale, RealizedProgram.exprLen_apply,
        exprLen_encodingHigh]
    simp [RealizedProgram.NamedOp.rows, RealizedProgram.NamedOp.cols])
  refine ⟨k, hk, ?_⟩
  change program.evalE _ fA (.add (.scale (.const 12288) (.apply (.sum 512) (.ref (eHi program))))
    (.leaf vOff)) 0 = _ at hkv
  rw [RealizedProgram.evalE_add, RealizedProgram.evalE_scale_const, RealizedProgram.evalE_apply_sum,
    RealizedProgram.evalE_leaf_of_isConstant e (FalconNorm.consts_A (program := program)).2.2.2.2.2.2.1,
    RealizedProgram.constRead_of_valueField (FalconNorm.consts_A (program := program)).2.2.2.2.2.2.2.1,
    (FalconNorm.consts_A (program := program)).2.2.2.2.2.2.2.2, decode_A (by norm_num)] at hkv
  rw [Finset.sum_congr rfl fun t _ => by rw [Nat.zero_mul, Nat.zero_add,
      evalE_encodingHigh e t.isLt]]
    at hkv
  have hq : ((12288 : ℕ) : (I fA).K) = -1 := by
    have h0 : ((12289 : ℕ) : (I fA).K) = 0 := CharP.cast_eq_zero _ 12289
    push_cast at h0 ⊢
    linear_combination h0
  try dsimp only at hkv
  simp (disch := norm_num) only [AField.decode_lt] at hkv
  change ((12288 : ℕ) : (I fA).K) * _ + ((392 : ℕ) : (I fA).K) = _ at hkv
  rw [hq] at hkv
  have hkv' : (-1 : (I fA).K) * ∑ t : Fin 512, highF e t + ((392 : ℕ) : (I fA).K) =
      (k : (I fA).K) := hkv
  push_cast at hkv'
  linear_combination -hkv'

/-- **The encoding's requests hold** at the high slack digit `k / 64` of the slack `k`
(`NativeEncoding.RequestsHold`). -/
theorem encodingRequests {e : program.Env I} (hs : program.SourceSatAt e) {k : ℕ}
    (hk : k < 393) (hkv : (k : (I fA).K) = 392 - ∑ i : Fin 512, highF e i) :
    NativeEncoding.RequestsHold (algOf e ((k / 64 : ℕ) : (I fA).K)).norm
      ((k / 64 : ℕ) : (I fA).K) where
  high i := by
    obtain ⟨h0, hh0, hh⟩ := high_below hs i.isLt
    refine ⟨h0 + 48, by omega, ?_⟩
    simp only [algOf, normWit]
    rw [Nat.cast_add, hh, highF]
    norm_num
  slackLo := by
    refine ⟨k % 64, Nat.mod_lt _ (by norm_disch), ?_⟩
    have hsum : ∑ i : Fin 512, NativeEncoding.high (algOf e ((k / 64 : ℕ) : (I fA).K)).norm i =
        ∑ i : Fin 512, highF e i := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [NativeEncoding.high, algOf, normWit, highF]
      norm_num
    rw [hsum, ← hkv]
    have := Nat.mod_add_div k 64
    have hc := congrArg (Nat.cast : ℕ → (I fA).K) this
    push_cast at hc
    linear_combination hc
  slackHi := ⟨k / 64, by omega, rfl⟩

end GordieHowe.Falcon512.Norm
