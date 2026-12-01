-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Frontend.Select
public import GordieHowe.Applications.MLDSA44.System.SampleInBall
public import GordieHowe.Applications.MLDSA44.Fields.GF2_128

@[expose] public section

/-!
# GordieHowe frontend: `MLDSA44.Native.ROMParams`, SampleInBall's memory check

SampleInBall's Fisher–Yates swaps (`examples/mldsa/sample_in_ball.h`, `sample_in_ball_shuffle`: the
offline memory check of the swaps over `256` cells, records `(address, value, origin)` packed at
`κ = x`) read off the program's predicates `h2c.sample.mem.unit`, `.origin`, `h2c.sample.mem` and
`.fresh` (the names `memUnitPred`, `memOriginPred`, `memPermutation`, `memFresh` of `MldsaNNames`)
as the hand-built `SampleInBall.Checks` (`checks`) at the memory check's record (`(samM F0)`: the
selection field at the ROM parameters, `θ = gf2_128Theta`, the positions the selected bytes
`h2c.sample.select.j`, the signs the stream's bits `0 … 38`, the decoded challenge the shared
expressions `decodedSupport` and `decodedSign`) and the lowered cells (`samLowered`: the read values
`memReadValue`, read origins `memReadOrigin`, final cells `memCEnc`, final origins
`memFinalOrigin`, units `memUnit`, origins `memOrigin`) at `δ = h2c.sample.mem.delta`
(`sampleMemDeltaValue`).
-/

namespace GordieHowe.MLDSA44

open GordieHowe.Bits

variable (program : RealizedProgram) [N : MldsaNNames program] in
/-- **The read records** of a memory-check predicate at the challenge value `v` (`295`
coordinates: per step `(j_t, read_value_t, origin_t)`, then per cell `(k, c_enc_k,
final_origin_k)`), shifted by `v`: `h2c.sample.mem` at `v = sampleMemDeltaValue`, its redraw's copy
`h2c.sample.mem#2` at the copy's value. -/
def memR (v : RealizedProgram.ValueId) : RealizedProgram.Expr :=
  .add (.reindex N.deltaBroadcast295Idx (.leaf v)) (.add (.add
    (.reindex N.identity295Idx (.concat (.reindex N.first39Idx (.ref N.memSelectedAddresses))
      (.reindex N.run256Idx (.leaf N.memAddresses))))
    (.scale (.const 2) (.reindex N.identity295Idx (.concat (.reindex N.first39Idx (.leaf
        N.memReadValue))
      (.reindex N.run256Idx (.leaf N.memCEnc))))))
    (.scale (.const 4) (.reindex N.identity295Idx (.concat (.reindex N.first39Idx (.leaf
        N.memOrigin))
      (.reindex N.run256Idx (.leaf N.memFinalOrigin))))))

variable (program : RealizedProgram) [N : MldsaNNames program] in
/-- **The write records** of a memory-check predicate at the challenge value `v` (`295`
coordinates: the initial cells `(k, 0, 0)`, per step `(j_t, unit_t, t + 1)`, per step
`(256 − τ + t, read_value_t, origin_t)`), shifted by `v`. -/
def memW (v : RealizedProgram.ValueId) : RealizedProgram.Expr :=
  .add (.reindex N.deltaBroadcast295Idx (.leaf v)) (.add (.add
    (.reindex N.identity295Idx (.concat (.reindex N.run256Idx (.concat (.leaf
        N.memUntouchedAddresses)
      (.reindex N.first39Idx (.ref N.memSelectedAddresses))))
      (.reindex N.first39Idx (.leaf N.selectLabels))))
    (.scale (.const 2) (.reindex N.identity295Idx (.concat (.reindex N.run256Idx (.concat (.leaf
        N.memZeros217)
      (.reindex N.first39Idx (.leaf N.memUnit)))) (.reindex N.first39Idx (.leaf N.memReadValue))))))
    (.scale (.const 4) (.reindex N.identity295Idx (.concat (.reindex N.run256Idx (.concat (.leaf
        N.memZeros217)
      (.reindex N.first39Idx (.leaf N.memStepOrigins)))) (.reindex N.first39Idx (.leaf
          N.memOrigin))))))

/-- **The program facts of domain `H` SampleInBall's memory check reads** (`MldsaHSelect` and), at
the program's names: the memory check's predicates and shared expressions, their index maps, the
cells' types and the rows' constants. Each program instantiates it from its generated facts. -/
class MldsaHShuffle (program : RealizedProgram) [N : MldsaNNames program] : Prop extends
    MldsaHSelect program where
  /-- The program has a phase. -/
  phases_pos : 0 < program.phases
  /-- The memory check's predicates are predicates of domain `H`'s core. -/
  memPreds_core : ∀ p ∈ [N.memUnitPred, N.memOriginPred, N.memPermutation, N.memFresh],
    (N.corePreds.lo : ℕ) ≤ p ∧ (p : ℕ) ≤ N.corePreds.hi
  /-- The memory check's word cells are node-typed values of domain `H`'s core. -/
  memWords_typed : ∀ v ∈ [N.memReadValue, N.memCEnc, N.memFinalOrigin, N.memUnit, N.memOrigin],
    v ∈ N.hTypedCoreValues
  /-- The read origins' bits are a node-typed value of domain `H`'s core. -/
  memReadOrigin_typed : N.memReadOrigin ∈ N.hTypedCoreValues
  /-- The body of `h2c.sample.mem.origin`. -/
  memOriginPred_body :
    ∃ t, (program.predicate N.memOriginPred).body = .equal N.domainH (.add (.leaf N.memOrigin)
        (.apply (.sum 6) (.mul (.reindex N.identity234Idx (.leaf N.memReadOrigin)) (.reindex
        N.originBasisIdx (.leaf N.memOriginBasis))))) (.leaf N.memZeros39) t
  /-- The body of `h2c.sample.mem.fresh`. -/
  memFresh_body :
    ∃ t, (program.predicate N.memFresh).body = .equal N.domainH (.logic .lt 6 [.leaf
        N.memReadOrigin, .leaf N.memStepOriginBits]) (.leaf N.memOnes39) t
  /-- The signs: the stream's first `39` bits. -/
  memSigns_eq : program.expr N.memSigns = .reindex N.first39Idx (.leaf N.sibOutP0)
  /-- The selected bytes' addresses. -/
  memSelectedAddresses_eq : program.expr N.memSelectedAddresses = .apply (.sum 8) (.mul (.reindex
      N.identity312Idx (.leaf N.selectJ)) (.reindex N.perByteU39Idx (.leaf N.gf16Basis)))
  /-- The decoded challenge's sign. -/
  decodedSign_eq : program.expr N.decodedSign = .add (.mul (.leaf N.memCEnc) (.leaf N.memCEnc))
      (.leaf N.memCEnc)
  /-- The memory check's shared expressions are in the table. -/
  memExprs_lt : ∀ r ∈ [N.memSigns, N.memSelectedAddresses, N.decodedSign, N.decodedSupport],
    (r : ℕ) < program.exprs.length
  /-- The facts of the cells' types. -/
  cellFacts : (∀ v ∈ [N.memReadValue, N.memCEnc, N.memFinalOrigin, N.memUnit, N.memOrigin], (v : ℕ)
      < program.values.length ∧ program.IsSourceValue v ∧ (program.value v).typeSource = .node ∧
      (program.value v).type = .sub "GF(2^16)" ∧ program.valueField v = 1) ∧ ((N.memReadOrigin : ℕ)
      < program.values.length ∧ program.IsSourceValue N.memReadOrigin ∧ (program.value
      N.memReadOrigin).typeSource = .node ∧ (program.value N.memReadOrigin).type = .bit) ∧
      (program.value N.memReadValue).size = 39 ∧ (program.value N.memReadOrigin).size = 234 ∧
      (program.value N.memCEnc).size = 256 ∧ (program.value N.memFinalOrigin).size = 256 ∧
      (program.value N.memUnit).size = 39 ∧ (program.value N.memOrigin).size = 39
  /-- The constants of the memory check's rows. -/
  memConsts : program.isConstant N.memZeros39 = true ∧ program.constEntries N.memZeros39 =
      List.replicate 39 0 ∧ program.valueField N.memZeros39 = 1 ∧ program.isConstant
      N.memOriginBasis = true ∧ program.valueField N.memOriginBasis = 1 ∧ (∀ u < 6,
      (program.constEntries N.memOriginBasis).getD u 0 = (program.constEntries N.gf16Basis).getD u
      0) ∧ program.isConstant N.memStepOriginBits = true ∧ program.valueField N.memStepOriginBits =
      1 ∧ (∀ t < 39, ∀ b < 6, (program.constEntries N.memStepOriginBits).getD (6 * t + b) 0 = (t +
      1) / 2 ^ b % 2) ∧ program.isConstant N.memOnes39 = true ∧ program.valueField N.memOnes39 = 1 ∧
      program.constEntries N.memOnes39 = List.replicate 39 1
  /-- The length of the freshness row. -/
  freshLen : program.exprLen (.logic .lt 6 [.leaf N.memReadOrigin, .leaf N.memStepOriginBits]) = 39
  /-- The body of `h2c.sample.mem`. -/
  memPermutation_body : ∃ t, (program.predicate N.memPermutation).body = .equal N.domainH (.add
      (.prod 295 (memR program N.sampleMemDeltaValue)) (.prod 295 (memW program
      N.sampleMemDeltaValue))) (.leaf N.zeroH) t
  /-- The constants of the records. -/
  recConsts : program.isConstant N.memAddresses = true ∧ program.valueField N.memAddresses = 1 ∧ (∀
      k < 256, (program.constEntries N.memAddresses).getD k 0 = RealizedProgram.xorSel k fun u =>
      (program.constEntries N.gf16Basis).getD u 0) ∧ program.isConstant N.memUntouchedAddresses =
      true ∧ program.valueField N.memUntouchedAddresses = 1 ∧ (∀ k < 217, (program.constEntries
      N.memUntouchedAddresses).getD k 0 = RealizedProgram.xorSel k fun u => (program.constEntries
      N.gf16Basis).getD u 0) ∧ program.isConstant N.memZeros217 = true ∧ program.valueField
      N.memZeros217 = 1 ∧ program.constEntries N.memZeros217 = List.replicate 217 0 ∧
      program.isConstant N.memStepOrigins = true ∧ program.valueField N.memStepOrigins = 1 ∧ (∀ t <
      39, (program.constEntries N.memStepOrigins).getD t 0 = RealizedProgram.xorSel (t + 1) fun u =>
      (program.constEntries N.gf16Basis).getD u 0)
  /-- The lengths of the records' parts. -/
  recLens : program.exprLen (.reindex N.first39Idx (.ref N.memSelectedAddresses)) = 39 ∧
      program.exprLen (.reindex N.first39Idx (.leaf N.memReadValue)) = 39 ∧ program.exprLen
      (.reindex N.first39Idx (.leaf N.memOrigin)) = 39 ∧ program.exprLen (.reindex N.run256Idx
      (.concat (.leaf N.memUntouchedAddresses) (.reindex N.first39Idx (.ref
      N.memSelectedAddresses)))) = 256 ∧ program.exprLen (.reindex N.run256Idx (.concat (.leaf
      N.memZeros217) (.reindex N.first39Idx (.leaf N.memUnit)))) = 256 ∧ program.exprLen (.reindex
      N.run256Idx (.concat (.leaf N.memZeros217) (.reindex N.first39Idx (.leaf N.memStepOrigins))))
      = 256 ∧ program.exprLen (.leaf N.memUntouchedAddresses) = 217 ∧ program.exprLen (.leaf
      N.memZeros217) = 217 ∧ program.exprLen (memR program N.sampleMemDeltaValue) = 295
  /-- The identity on `256`. -/
  run256Idx_eq : N.run256Idx = .ofSegs [.run (0, 1, 256)]
  /-- The identity on `234`. -/
  identity234Idx_eq : N.identity234Idx = .ofSegs [.run (0, 1, 234)]
  /-- The bit position `b` of each of `39` origins. -/
  originBasisIdx_eq : N.originBasisIdx = .ofSegs [.rep [⟨(0, 1, 6), (0, 0, 0)⟩] 39]
  /-- Entry `0`, `295` times. -/
  deltaBroadcast295Idx_eq : N.deltaBroadcast295Idx = .ofSegs [.run (0, 0, 295)]
  /-- The identity on `295`. -/
  identity295Idx_eq : N.identity295Idx = .ofSegs [.run (0, 1, 295)]

section ROM

open Generated.MLDSA44.Native.ROMParams Program
open Native.ROMParams Generated.MLDSA44.Native.ROMParams.Names

-- Depth 1024 needed (fails at 512): `shape_decide` in the field `recConsts`.
set_option maxRecDepth 1024 in
/-- The native program at the ROM parameters has these facts. -/
instance : MldsaHShuffle program where
  phases_pos := by shape_decide
  memPreds_core := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  memWords_typed := by decide
  memReadOrigin_typed := by decide
  memOriginPred_body := ShapeFacts.predicate_h2c_2esample_2emem_2eorigin_body
  memFresh_body := ShapeFacts.predicate_h2c_2esample_2emem_2efresh_body
  memSigns_eq :=
      ShapeFacts.expr_h2c_2esample_2emem_2eunit_2eshape_2eleft_2esecond_2efirst_2efirst_eq
  memSelectedAddresses_eq := ShapeFacts.expr_h2c_2esample_2emem_2eshape_2eleft_2efirst_2efirst_2esecond_2efirst_2efirst_2efirst_2efirst_2efirst_eq
  decodedSign_eq :=
      ShapeFacts.expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2esecond_2eshared_eq
  memExprs_lt := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  cellFacts := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  memConsts := by
    shape_decide
  freshLen := by shape_decide
  memPermutation_body := ShapeFacts.predicate_h2c_2esample_2emem_body
  recConsts := by
    shape_decide
  recLens := by
    simp only [memR]
    shape_decide
  run256Idx_eq := rfl
  identity234Idx_eq := rfl
  originBasisIdx_eq := rfl
  deltaBroadcast295Idx_eq := rfl
  identity295Idx_eq := rfl

end ROM

/-- **`θ = g^21845`**, computed in the spread representation. -/
theorem thetaPow : GF2_128Exec.gfPow 15 21845 gf2_128SubfieldGenBV =
    BitVec.ofNat 128 (54969562866131847669016652494142573320 ^^^ 1) :=
  gfPow_eq_of_spread (by norm_num) (by decide +kernel)

/-- **The constant `54969562866131847669016652494142573320` is `θ + 1`.** -/
theorem decode_theta1 : gf2_128OfNat 54969562866131847669016652494142573320 =
    gf2_128Theta.θ + 1 := by
  change gf2_128OfNat 54969562866131847669016652494142573320 = gf2_128SubfieldGen ^ 21845 + 1
  have h := congrArg gf2_128OfBitVec thetaPow
  rw [gf2_128OfBitVec_gfPow (by norm_num), gf2_128OfBitVec_subfieldGenBV] at h
  rw [h, show (54969562866131847669016652494142573320 : ℕ) =
    (54969562866131847669016652494142573320 ^^^ 1) ^^^ 1 by decide, gf2_128OfNat_xor,
    gf2_128OfNat_one]
  rfl

/-- **The program-and-field facts of domain `H` SampleInBall's memory check reads**
(`MldsaHConstsSelect` and): `h2c.sample.mem.unit` and the shared expression `decodedSupport` scale
by a constant that decodes to `θ + 1`. Each program and field instantiates it once. -/
class MldsaHConsts (program : RealizedProgram) [N : MldsaNNames program] (FH :
    RealizedProgram.FieldInterp) [HField FH] : Prop
    extends MldsaHConstsSelect program FH where
  /-- The constant `θ + 1` of `h2c.sample.mem.unit` and the shared expression `decodedSupport`. -/
  theta : ∃ c, (∃ t, (program.predicate N.memUnitPred).body = .equal N.domainH
      (.add (.leaf N.memUnit) (.add (.scale (.const c) (.ref N.memSigns)) (.reindex N.broadcast39Idx
          (.leaf N.constOneH)))) (.leaf N.memZeros39) t) ∧
    program.expr N.decodedSupport = .add (.leaf N.memCEnc) (.scale (.const c) (.ref N.decodedSign))
        ∧
    FH.decode c = (HField.Θ (FH := FH)).θ + 1

/-- The native program at the ROM parameters, over `GF(2^128)`: the constant is `θ + 1 = g^21845 + 1`. -/
instance : MldsaHConsts Generated.MLDSA44.Native.ROMParams.Program.program RealizedProgram.gf128
    where
  theta := ⟨54969562866131847669016652494142573320, Generated.MLDSA44.Native.ROMParams.ShapeFacts.predicate_h2c_2esample_2emem_2eunit_body, Generated.MLDSA44.Native.ROMParams.ShapeFacts.expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2efirst_eq,
    decode_theta1⟩

set_option linter.unusedSectionVars false

variable {program : RealizedProgram} [N : MldsaNNames program] [MldsaHShuffle program] {F0 FH :
    RealizedProgram.FieldInterp} [HField FH]
  [MldsaHConsts program FH]

set_option hygiene false in
local notation "interp" => RealizedProgram.mldsaInterpOf F0 FH

/-! ## The program's data -/

/-- A shared expression of the memory check is in the table. -/
theorem memExpr_lt {r : RealizedProgram.ExprId} (hr : r ∈ [N.memSigns, N.memSelectedAddresses,
    N.decodedSign, N.decodedSupport]) : (r : ℕ) < program.exprs.length :=
  MldsaHShuffle.memExprs_lt r hr

/-- **The read records have `295` coordinates** at every challenge value: their length is their
index map's (`recLens` at `sampleMemDeltaValue`). -/
theorem exprLen_memR (v : RealizedProgram.ValueId) : program.exprLen (memR program v) = 295 := by
  have h := (MldsaHShuffle.recLens (program := program)).2.2.2.2.2.2.2.2
  rw [memR, RealizedProgram.exprLen_add, RealizedProgram.exprLen_reindex] at h ⊢
  exact h

/-- A predicate of the memory check holds where domain `H`'s core holds. -/
theorem memPred_holds {e : program.Env interp} (hs : HSatCore e) {p : RealizedProgram.PredId}
    (hp : p ∈ [N.memUnitPred, N.memOriginPred, N.memPermutation, N.memFresh]) :
    program.HoldsAt e (program.predicate p).body :=
  hs.preds p (MldsaHShuffle.memPreds_core p hp).1 (MldsaHShuffle.memPreds_core p hp).2

/-! ## The memory check's record -/

/-- **The signs** (bits `0 … 38` of `h2c.sib.out`, `HashCircuit.signWires`). -/
def signsH (rd : program.Valuation interp) : Fin 39 → (interp 1).K :=
  HashCircuit.signWires (sibByte rd)

/-- **H's decoded challenge** at coefficient `k`: the support (the shared expression
    `decodedSupport`)
and the sign (`decodedSign`). -/
def chalPair (rd : program.Valuation interp) (k : Fin 256) :
    (interp 1).K × (interp 1).K :=
  (program.evalE rd 1 (.ref N.decodedSupport) k, program.evalE rd 1 (.ref N.decodedSign) k)

variable (program F0 FH) in
/-- **SampleInBall's memory check** of `MLDSA44.Native.ROMParams` (`SampleInBall`): `256` cells, `39`
steps, the selection field at the ROM parameters, `θ = gf2_128Theta`, the packing constant
`κ = x` (injective on the subfield's records, `gf2_128_pack_injOn`), the selected
bytes, the signs and H's decoded challenge. Its phase layout and `delta` are unused here (the
frontend states the event at the program's challenge). -/
def samM : SampleInBall (program.layout interp) (program.Env interp) (interp 1).K where
  N := 256
  τ := 39
  S := 264
  field := selF
  Θ := HField.Θ
  θ_mem := HField.θ_mem
  κ := selF.X
  packing := HField.packing3
  positions e := jBits (program.reader e)
  signs e := signsH (program.reader e)
  chal e := chalPair (program.reader e)
  k := ⟨0, MldsaHShuffle.phases_pos⟩
  delta _ := 0
  τ_le := by decide
  N_le := by decide
  τ_lt := by decide

theorem samM_τ : (samM program F0 FH).τ = 39 := rfl
theorem samM_N : (samM program F0 FH).N = 256 := rfl
theorem samM_field : (samM program F0 FH).field = selF := rfl
theorem samM_positions (e : program.Env interp) : (samM program F0 FH).positions e = jBits (program.reader e) := by
  simp only [samM]
theorem samM_chal (e : program.Env interp) : (samM program F0 FH).chal e = chalPair (program.reader e) := by
  simp only [samM]
theorem samM_signs (e : program.Env interp) : (samM program F0 FH).signs e = signsH (program.reader e) := by
  simp only [samM]
/-- **The memory check's cells** at an environment: the read values (`memReadValue`), the read
origins' bits (`memReadOrigin`), the final cells (`memCEnc`), the final origins (`memFinalOrigin`),
the units (`memUnit`) and the read origins as subfield values (`memOrigin`). -/
def samLowered (e : program.Env interp) : (samM program F0 FH).Lowered where
  base := e
  readValue t := program.evalE (program.reader e) 1 (.leaf N.memReadValue) t
  readOrigin t := fun b => program.evalE (program.reader e) 1 (.leaf N.memReadOrigin) (6 * t + b)
  cEnc k := program.evalE (program.reader e) 1 (.leaf N.memCEnc) k
  finalOrigin k := program.evalE (program.reader e) 1 (.leaf N.memFinalOrigin) k
  unit t := program.evalE (program.reader e) 1 (.leaf N.memUnit) t
  origin t := program.evalE (program.reader e) 1 (.leaf N.memOrigin) t

/-- **The challenge value `v` of a memory check**, read as a scalar (`δ` of the memory check at
`v = sampleMemDeltaValue`, `h2c.sample.mem.delta`; the redraw's at the copy's value). -/
def memDelta (v : RealizedProgram.ValueId) (rd : program.Valuation interp) : (interp 1).K :=
  program.evalE rd 1 (.leaf v) 0

section Fields

variable (e : program.Env interp)

theorem samLowered_base : (samLowered e).base = e := by
  unfold samLowered
  rfl
theorem samLowered_readOrigin (t : Fin (samM program F0 FH).τ) (b : Fin 6) :
    (samLowered e).readOrigin t b = program.evalE (program.reader e) 1 (.leaf N.memReadOrigin) (6 *
        t + b) := by
  simp only [samLowered]
theorem samLowered_readValue (t : Fin (samM program F0 FH).τ) :
    (samLowered e).readValue t = program.evalE (program.reader e) 1 (.leaf N.memReadValue) t := by
  simp only [samLowered]
theorem samLowered_cEnc (k : Fin (samM program F0 FH).N) :
    (samLowered e).cEnc k = program.evalE (program.reader e) 1 (.leaf N.memCEnc) k := by
  simp only [samLowered]
theorem samLowered_finalOrigin (k : Fin (samM program F0 FH).N) :
    (samLowered e).finalOrigin k = program.evalE (program.reader e) 1 (.leaf N.memFinalOrigin) k :=
        by
  simp only [samLowered]
theorem samLowered_unit (t : Fin (samM program F0 FH).τ) :
    (samLowered e).unit t = program.evalE (program.reader e) 1 (.leaf N.memUnit) t := by
  simp only [samLowered]
theorem samLowered_origin (t : Fin (samM program F0 FH).τ) :
    (samLowered e).origin t = program.evalE (program.reader e) 1 (.leaf N.memOrigin) t := by
  simp only [samLowered]

end Fields

/-! ## The cells' types -/

/-- **A value of `H` typed `GF(2^16)` by its node** lies in the selection subfield where the source
program holds. -/
theorem mem_E_of_typed {e : program.Env interp} (hs : HSatCore e) {v : RealizedProgram.ValueId}
    (hv : v ∈ [N.memReadValue, N.memCEnc, N.memFinalOrigin, N.memUnit, N.memOrigin]) {i : ℕ} (hi : i
        < (program.value v).size) :
    program.evalE (program.reader e) 1 (.leaf v) i ∈ selF.E := by
  obtain ⟨-, -, -, hty, hf⟩ := (MldsaHShuffle.cellFacts (program := program)).1 v hv
  have h := hs.types v (MldsaHShuffle.memWords_typed v hv) i hi
  rw [hty] at h
  rw [RealizedProgram.evalE_leaf]
  revert h
  generalize program.reader e v i = x
  generalize program.valueField v = a at hf x
  subst hf
  intro h
  rw [RealizedProgram.castElt_self]
  exact HField.mem_sel_of_node x h

/-! ## The unit, origin and freshness rows and the decoded challenge -/

/-- The zeros of the memory check's rows (`memZeros39`) read `0`. -/
theorem evalE_memZeros39 (e : program.Env interp) (j : ℕ) :
    program.evalE (program.reader e) 1 (.leaf N.memZeros39) j = 0 := by
  rw [evalE_constH e (MldsaHShuffle.memConsts (program := program)).1 (MldsaHShuffle.memConsts
      (program := program)).2.2.1, (MldsaHShuffle.memConsts (program := program)).2.1,
      getD_replicate_zero]
  exact HField.decode_zero

/-- **The signs** read through the memory check's view of the stream (`memSigns`): bit `t` of the
    stream. -/
theorem evalE_memSigns (e : program.Env interp) {t : ℕ} (ht : t < 39) :
    program.evalE (program.reader e) 1 (.ref N.memSigns) t = signsH (program.reader e) ⟨t, ht⟩ := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (memExpr_lt (program := program)
      (by simp)), MldsaHShuffle.memSigns_eq, RealizedProgram.evalE_reindex,
    first39Idx_entry ht]
  have hsg : signsH (program.reader e) ⟨t, ht⟩ = sibBits (program.reader e) ⟨t, by omega⟩ := by
    unfold signsH HashCircuit.signWires sibByte Falcon512.HashCircuit.byteWires
    exact congrArg (sibBits (program.reader e)) (Fin.ext (show 8 * (t / 8) + t % 8 = t by omega))
  rw [hsg]
  unfold sibBits
  rw [if_pos (show t < 1088 by omega)]

/-- **`h2c.sample.mem.unit`**: the unit written at step `t` is `1 + (θ + 1) sign_t`. -/
theorem unitRow {e : program.Env interp} (hs : HSatCore e) (t : Fin 39) :
    (samLowered e).unit t = MemoryShuffle.unit (samM program F0 FH).Θ (signsH (program.reader e) t) := by
  have ht := t.isLt
  have h := memPred_holds hs (p := N.memUnitPred) (by simp)
  obtain ⟨c, ⟨_, hp⟩, -, hc0⟩ := MldsaHConsts.theta (program := program) (FH := FH)
  rw [hp] at h
  have hh := h t
      (by
      rw [RealizedProgram.exprLen_add, RealizedProgram.exprLen_leaf, (MldsaHShuffle.cellFacts
        (program := program)).2.2.2.2.2.2.1]; exact ht)
  change program.evalE _ (program.domainField N.domainH) _ _ =
    program.evalE _ (program.domainField N.domainH) _ _ at hh
  rw [MldsaHCross.domainH_field, evalE_memZeros39, RealizedProgram.evalE_add,
      RealizedProgram.evalE_add, RealizedProgram.evalE_scale_const,
    evalE_memSigns e ht, RealizedProgram.evalE_reindex, broadcast39Idx_entry ht, evalE_constOneH] at hh
  have hc : (interp 1).decode c = (samM program F0 FH).Θ.θ + 1 := hc0
  rw [hc] at hh
  unfold MemoryShuffle.unit samLowered
  dsimp only
  rw [RealizedProgram.eq_of_add_eq_zero_charTwo hh, Fin.eta]
  ring

theorem identity234Idx_entry {n : ℕ} (hn : n < 234) : N.identity234Idx.entry n = n := by
  rw [MldsaHShuffle.identity234Idx_eq]
  simp [RealizedProgram.IndexMap.ofSegs_eq, RealizedProgram.IdxSeg.expand, RealizedProgram.IndexMap.entry, hn]
theorem originBasisIdx_entry {t b : ℕ} (ht : t < 39) (hb : b < 6) : N.originBasisIdx.entry (6 * t +
    b) = b := by
  rw [MldsaHShuffle.originBasisIdx_eq]
  rw [RealizedProgram.IndexMap.entry_rep (c := 6) (fun j => by simp [RealizedProgram.IndexMap.size, RealizedProgram.IdxSeg.shift]) ht hb]
  simp [RealizedProgram.IndexMap.entry, RealizedProgram.IdxSeg.shift, hb]

/-- **`h2c.sample.mem.origin`**: the read origin as a subfield value is the embedding of its bits. -/
theorem originRow {e : program.Env interp} (hs : HSatCore e) (t : Fin 39) :
    (samLowered e).origin t = (samM program F0 FH).originOf ((samLowered e).readOrigin t) := by
  have ht := t.isLt
  have h := memPred_holds hs (p := N.memOriginPred) (by simp)
  obtain ⟨_, hpOrigin⟩ := MldsaHShuffle.memOriginPred_body (program := program)
  rw [hpOrigin] at h
  have hh := h t
      (by
      rw [RealizedProgram.exprLen_add, RealizedProgram.exprLen_leaf, (MldsaHShuffle.cellFacts
        (program := program)).2.2.2.2.2.2.2]; exact ht)
  change program.evalE _ (program.domainField N.domainH) _ _ =
    program.evalE _ (program.domainField N.domainH) _ _ at hh
  rw [MldsaHCross.domainH_field, evalE_memZeros39, RealizedProgram.evalE_add,
      RealizedProgram.evalE_apply_sum] at hh
  unfold samLowered SampleInBall.originOf SelectionField.embedBits
  dsimp only
  rw [RealizedProgram.eq_of_add_eq_zero_charTwo hh]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hb := b.isLt
  rw [RealizedProgram.evalE_mul, RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex,
    show (t : ℕ) * 6 + b = 6 * t + b by ring, identity234Idx_entry (by omega), originBasisIdx_entry
        ht hb,
    evalE_constH e (MldsaHShuffle.memConsts (program := program)).2.2.2.1 (MldsaHShuffle.memConsts
        (program := program)).2.2.2.2.1, (MldsaHShuffle.memConsts (program := program)).2.2.2.2.2.1
        b hb,
    MldsaHConstsSelect.gf16Basis_decode b (by omega)]
  rfl

/-- **`h2c.sample.mem.fresh`**: the origin read at step `t` is below `t + 1`. -/
theorem freshRow {e : program.Env interp} (hs : HSatCore e) (t : Fin 39) :
    Bits.ltConst ((samLowered e).readOrigin t) ((t : ℕ) + 1) = 1 := by
  have ht := t.isLt
  have h := memPred_holds hs (p := N.memFresh) (by simp)
  obtain ⟨_, hpFresh⟩ := MldsaHShuffle.memFresh_body (program := program)
  rw [hpFresh] at h
  have hh := h t (by rw [(MldsaHShuffle.freshLen (program := program))]; exact ht)
  change program.evalE _ (program.domainField N.domainH) _ _ =
    program.evalE _ (program.domainField N.domainH) _ _ at hh
  rw [MldsaHCross.domainH_field, RealizedProgram.evalE_logic,
    evalE_constH e (MldsaHShuffle.memConsts (program := program)).2.2.2.2.2.2.2.2.2.1
        (MldsaHShuffle.memConsts (program := program)).2.2.2.2.2.2.2.2.2.2.1,
    (MldsaHShuffle.memConsts (program := program)).2.2.2.2.2.2.2.2.2.2.2,
        List.getD_eq_getElem?_getD, List.getElem?_replicate,
    if_pos ht, Option.getD_some, HField.decode_one] at hh
  simp only [RealizedProgram.LogicOp.eval, List.headD_cons, List.getD_cons_succ, List.getD_cons_zero] at hh
  have hbits : ∀ b < 6, program.evalE (program.reader e) 1 (.leaf N.memReadOrigin) (t * 6 + b) = 0 ∨
      program.evalE (program.reader e) 1 (.leaf N.memReadOrigin) (t * 6 + b) = 1 := fun b hb => by
    obtain ⟨-, -, -, hty⟩ := (MldsaHShuffle.cellFacts (program := program)).2.1
    exact bool_of_bitTypedH hs MldsaHShuffle.memReadOrigin_typed hty
        (by rw [(MldsaHShuffle.cellFacts (program := program)).2.2.2.1]; omega)
  rw [RealizedProgram.Ops.ltWord, RealizedProgram.Ops.ltReduce_congr 6 0 (a' := fun b => program.evalE (program.reader e) 1
    (.leaf N.memReadOrigin) (t * 6 + b)) (b' := fun b => Bits.constBit ((t : ℕ) + 1) b)
    (fun b _ => by rw [Nat.zero_add]) (fun b hb => by
      simp only [Nat.zero_add]
      rw [evalE_constH e (MldsaHShuffle.memConsts (program := program)).2.2.2.2.2.2.1
          (MldsaHShuffle.memConsts (program := program)).2.2.2.2.2.2.2.1,
        show (t : ℕ) * 6 + b = 6 * t + b by ring, (MldsaHShuffle.memConsts (program :=
            program)).2.2.2.2.2.2.2.2.1 t ht b hb,
        HField.decode_lt_two (Nat.mod_lt _ (by norm_num))]
      rfl), ← RealizedProgram.Ops.ltWord, RealizedProgram.Ops.ltWord_eq_ltConst (fun b hb => hbits b hb) (by omega)] at hh
  have hf : (fun b : Fin 6 => program.evalE (program.reader e) 1 (.leaf N.memReadOrigin) (6 * t +
      b)) =
      fun b : Fin 6 => program.evalE (program.reader e) 1 (.leaf N.memReadOrigin) (t * 6 + b) :=
    funext fun b => by rw [Nat.mul_comm]
  unfold samLowered
  dsimp only
  exact (congrArg (fun f => Bits.ltConst f ((t : ℕ) + 1)) hf).trans hh

/-- **The decoded challenge** is `decodeTernary` of the final cell (the shared expressions
`decodedSign` and `decodedSupport`, `θ + 1` the constant of `decodedSupport`). -/
theorem decodeRow (e : program.Env interp) (k : Fin 256) :
    (samM program F0 FH).chal (samLowered e).base k = MemoryShuffle.decodeTernary (samM program F0 FH).Θ ((samLowered e).cEnc k) := by
  obtain ⟨c, -, he, hc0⟩ := MldsaHConsts.theta (program := program) (FH := FH)
  have hc : (interp 1).decode c = (samM program F0 FH).Θ.θ + 1 := hc0
  change chalPair (program.reader e) k = _
  unfold chalPair MemoryShuffle.decodeTernary samLowered
  dsimp only
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (memExpr_lt (program := program)
      (by simp)), he, RealizedProgram.evalE_add,
    RealizedProgram.evalE_scale_const, hc, RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _
        (memExpr_lt (program := program) (by simp)),
    MldsaHShuffle.decodedSign_eq, RealizedProgram.evalE_add, RealizedProgram.evalE_mul, sq]

/-! ## The permutation -/

theorem run256Idx_entry {k : ℕ} (hk : k < 256) : N.run256Idx.entry k = k := by
  rw [MldsaHShuffle.run256Idx_eq]
  simp [RealizedProgram.IndexMap.ofSegs_eq, RealizedProgram.IdxSeg.expand, RealizedProgram.IndexMap.entry, hk]
theorem deltaBroadcast295Idx_entry {t : ℕ} (ht : t < 295) : N.deltaBroadcast295Idx.entry t = 0 := by
  rw [MldsaHShuffle.deltaBroadcast295Idx_eq]
  simp [RealizedProgram.IndexMap.ofSegs_eq, RealizedProgram.IdxSeg.expand, RealizedProgram.IndexMap.entry, ht]
theorem identity295Idx_entry {t : ℕ} (ht : t < 295) : N.identity295Idx.entry t = t := by
  rw [MldsaHShuffle.identity295Idx_eq]
  simp [RealizedProgram.IndexMap.ofSegs_eq, RealizedProgram.IdxSeg.expand, RealizedProgram.IndexMap.entry, ht]

/-- **A constant of embedded addresses** reads the embedding of its index. -/
theorem evalE_embedConst (e : program.Env interp) {v k m : ℕ} (hc : program.isConstant v = true)
    (hf : program.valueField v = 1)
    (hk : (program.constEntries v).getD k 0 = RealizedProgram.xorSel m fun u =>
        (program.constEntries N.gf16Basis).getD u 0)
    (hk' : m < 256) :
    program.evalE (program.reader e) 1 (.leaf v) k = selF.embed m := by
  rw [evalE_constH e hc hf, hk, RealizedProgram.decode_xorSel, SelectionField.embed_of_lt_256 _ hk']
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [MldsaHConstsSelect.gf16Basis_decode u u.isLt]

/-- **The selected bytes' addresses** (the shared expression `memSelectedAddresses`). -/
theorem evalE_memSelectedAddresses (e : program.Env interp) {t : ℕ} (ht : t < 39) :
    program.evalE (program.reader e) 1 (.ref N.memSelectedAddresses) t = (samM program F0 FH).addr
        (jBits (program.reader e) ⟨t, ht⟩) := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (memExpr_lt (program := program)
      (by simp)), MldsaHShuffle.memSelectedAddresses_eq]
  exact evalE_embed8 e ht (fun t' ht' => identity312Idx_entry (by omega)) (fun u hu =>
      perByteU39Idx_entry ht hu)
    (fun u => rfl)

/-- `κ² = x²` is the decoding of `4`. -/
theorem decode_four : (interp 1).decode 4 = selF.X ^ 2 := HField.decode_four

/-- **A packed record**, shifted by `δ`: `δ − (a + κ v + κ² o) = δ + a + x v + x² o`. -/
theorem sub_pack3 (δ a v o : (interp 1).K) :
    δ - (samM program F0 FH).pack3 a v o = δ + (a + (interp 1).decode 2 * v + (interp 1).decode 4 * o) := by
  rw [decode_four, selF_X, CharTwo.sub_eq_add]
  unfold SampleInBall.pack3 RecordPacking.pack
  simp only [Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, one_mul,
    pow_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  rfl

/-- **The read record of coordinate `t`**: per step `(addr j_t, read_value_t, origin_t)`, then per
cell `(k, c_enc_k, final_origin_k)`, each packed at `x` and shifted by `δ`. -/
def readRec (v : RealizedProgram.ValueId) (rd : program.Valuation interp) (t : ℕ) : (interp 1).K :=
  program.evalE rd 1 (.leaf v) 0 +
    (if t < 39 then
      program.evalE rd 1 (.ref N.memSelectedAddresses) t + (interp 1).decode 2 * program.evalE rd 1
          (.leaf N.memReadValue) t +
        (interp 1).decode 4 * program.evalE rd 1 (.leaf N.memOrigin) t
    else
      selF.embed (t - 39) + (interp 1).decode 2 * program.evalE rd 1 (.leaf N.memCEnc) (t - 39) +
        (interp 1).decode 4 * program.evalE rd 1 (.leaf N.memFinalOrigin) (t - 39))

/-- **The read records' coordinates** (`memR`, coordinate `t < 295`). -/
theorem evalE_memR {v : RealizedProgram.ValueId} (e : program.Env interp) {t : ℕ} (ht : t < 295) :
    program.evalE (program.reader e) 1 (memR program v) t = readRec v (program.reader e) t := by
  unfold memR readRec
  simp only [RealizedProgram.evalE_add, RealizedProgram.evalE_scale_const,
      RealizedProgram.evalE_reindex, deltaBroadcast295Idx_entry ht,
    identity295Idx_entry ht, RealizedProgram.evalE_concat, (MldsaHShuffle.recLens (program :=
        program)).1, (MldsaHShuffle.recLens (program := program)).2.1, (MldsaHShuffle.recLens
        (program := program)).2.2.1]
  by_cases h39 : t < 39
  · simp only [if_pos h39, first39Idx_entry h39]
  · simp only [if_neg h39, run256Idx_entry (show t - 39 < 256 by omega)]
    rw [evalE_embedConst e (MldsaHShuffle.recConsts (program := program)).1 (MldsaHShuffle.recConsts
        (program := program)).2.1 ((MldsaHShuffle.recConsts (program := program)).2.2.1 (t - 39)
        (by omega))
      (by omega)]

/-- A map over `List.finRange` is a map over `List.range` of the values. -/
theorem map_finRange_eq {α : Type*} {n : ℕ} (f : ℕ → α) :
    (List.finRange n).map (fun t : Fin n => f t) = (List.range n).map f := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_finRange]

/-- **The read records are the packed reads**, shifted by `δ`. -/
theorem reads_eq {v : RealizedProgram.ValueId} (e : program.Env interp) :
    (List.range 295).map (readRec v (program.reader e)) =
      ((samM program F0 FH).readsPacked (samLowered e)).map
        fun x => memDelta v (program.reader e) - x := by
  unfold SampleInBall.readsPacked
  rw [List.map_append, List.map_map, List.map_map, show 295 = 39 + 256 from rfl, List.range_add,
    List.map_append, List.map_map]
  have h1 : (fun x => memDelta v (program.reader e) - x) ∘ (fun t : Fin (samM program F0 FH).τ =>
      (samM program F0 FH).pack3 ((samM program F0 FH).addr ((samM program F0 FH).positions (samLowered e).base t)) ((samLowered e).readValue t)
        ((samLowered e).origin t)) =
        fun t : Fin (samM program F0 FH).τ => readRec v (program.reader e) t := by
    funext t
    have ht : (t : ℕ) < 39 := t.isLt
    simp only [Function.comp_apply, samLowered_base, samLowered_readValue,
      samLowered_origin, samM_positions, readRec, if_pos ht, evalE_memSelectedAddresses e ht,
          memDelta]
    rw [sub_pack3]
    rfl
  have h2 : (fun x => memDelta v (program.reader e) - x) ∘ (fun k : Fin (samM program F0 FH).N =>
      (samM program F0 FH).pack3 ((samM program F0 FH).field.embed (k : ℕ)) ((samLowered e).cEnc k) ((samLowered e).finalOrigin k)) =
      fun k : Fin (samM program F0 FH).N => readRec v (program.reader e) (39 + k) := by
    funext k
    simp only [Function.comp_apply, samLowered_cEnc, samLowered_finalOrigin, samM_field,
      readRec, if_neg (show ¬ 39 + (k : ℕ) < 39 by omega), Nat.add_sub_cancel_left, memDelta]
    rw [sub_pack3]
    rfl
  rw [h1, h2, map_finRange_eq (readRec v (program.reader e)),
    map_finRange_eq (fun k => readRec v (program.reader e) (39 + k)), samM_τ, samM_N]
  rfl

/-- **The write record of coordinate `t`**: the initial cells `(k, 0, 0)`, per step
`(addr j_t, unit_t, t + 1)`, per step `(256 − τ + t, read_value_t, origin_t)`, each packed at `x` and
shifted by `δ`. -/
def writeRec (v : RealizedProgram.ValueId) (rd : program.Valuation interp) (t : ℕ) : (interp 1).K :=
  program.evalE rd 1 (.leaf v) 0 +
    (if t < 217 then selF.embed t + (interp 1).decode 2 * 0 + (interp 1).decode 4 * 0
    else if t < 256 then
      program.evalE rd 1 (.ref N.memSelectedAddresses) (t - 217) +
        (interp 1).decode 2 * program.evalE rd 1 (.leaf N.memUnit) (t - 217) +
        (interp 1).decode 4 * selF.embed (t - 217 + 1)
    else
      selF.embed (256 - 39 + (t - 256)) +
        (interp 1).decode 2 * program.evalE rd 1 (.leaf N.memReadValue) (t - 256) +
        (interp 1).decode 4 * program.evalE rd 1 (.leaf N.memOrigin) (t - 256))

/-- The zeros of the initial cells (`memZeros217`) read `0`. -/
theorem evalE_memZeros217 (e : program.Env interp) (j : ℕ) :
    program.evalE (program.reader e) 1 (.leaf N.memZeros217) j = 0 := by
  rw [evalE_constH e (MldsaHShuffle.recConsts (program := program)).2.2.2.2.2.2.1
      (MldsaHShuffle.recConsts (program := program)).2.2.2.2.2.2.2.1, (MldsaHShuffle.recConsts
      (program := program)).2.2.2.2.2.2.2.2.1,
    getD_replicate_zero]
  exact HField.decode_zero

/-- **The write records' coordinates** (`memW`, coordinate `t < 295`). -/
theorem evalE_memW {v : RealizedProgram.ValueId} (e : program.Env interp) {t : ℕ} (ht : t < 295) :
    program.evalE (program.reader e) 1 (memW program v) t = writeRec v (program.reader e) t := by
  unfold memW writeRec
  simp only [RealizedProgram.evalE_add, RealizedProgram.evalE_scale_const,
      RealizedProgram.evalE_reindex, deltaBroadcast295Idx_entry ht,
    identity295Idx_entry ht, RealizedProgram.evalE_concat, (MldsaHShuffle.recLens (program :=
        program)).2.2.2.1, (MldsaHShuffle.recLens (program := program)).2.2.2.2.1,
        (MldsaHShuffle.recLens (program := program)).2.2.2.2.2.1,
    (MldsaHShuffle.recLens (program := program)).2.2.2.2.2.2.1, (MldsaHShuffle.recLens (program :=
        program)).2.2.2.2.2.2.2.1]
  by_cases h256 : t < 256
  · simp only [if_pos h256, run256Idx_entry h256]
    by_cases h217 : t < 217
    · rw [if_pos h217, if_pos h217, if_pos h217, if_pos h217,
        evalE_embedConst e (MldsaHShuffle.recConsts (program := program)).2.2.2.1
            (MldsaHShuffle.recConsts (program := program)).2.2.2.2.1 ((MldsaHShuffle.recConsts
            (program := program)).2.2.2.2.2.1 t h217)
          (by omega), evalE_memZeros217]
    · rw [if_neg h217, if_neg h217, if_neg h217, if_neg h217]
      simp only [first39Idx_entry (show t - 217 < 39 by omega)]
      rw [evalE_embedConst e (MldsaHShuffle.recConsts (program := program)).2.2.2.2.2.2.2.2.2.1
          (MldsaHShuffle.recConsts (program := program)).2.2.2.2.2.2.2.2.2.2.1
        ((MldsaHShuffle.recConsts (program := program)).2.2.2.2.2.2.2.2.2.2.2 (t - 217) (by omega))
            (by omega)]
  · rw [if_neg h256, if_neg h256, if_neg h256, if_neg (by omega), if_neg h256]
    simp only [first39Idx_entry (show t - 256 < 39 by omega)]
    rw [evalE_selectLabels e (by omega)]

/-- **The write records are the packed writes**, shifted by `δ`. -/
theorem writes_eq {v : RealizedProgram.ValueId} (e : program.Env interp) :
    (List.range 295).map (writeRec v (program.reader e)) =
      ((samM program F0 FH).writesPacked (samLowered e)).map
        fun x => memDelta v (program.reader e) - x := by
  unfold SampleInBall.writesPacked
  rw [List.map_append, List.map_append, List.map_map, List.map_map, List.map_map,
    show 295 = (217 + 39) + 39 from rfl, List.range_add, List.range_add, List.map_append,
    List.map_append, List.map_map, List.map_map]
  have h0 : (fun x => memDelta v (program.reader e) - x) ∘
      (fun k => (samM program F0 FH).pack3 ((samM program F0 FH).field.embed k) 0 0) =
        fun k => if k < 217 then writeRec v (program.reader e) k else
          memDelta v (program.reader e) -
            (samM program F0 FH).pack3 ((samM program F0 FH).field.embed k) 0 0 := by
    funext k
    simp only [Function.comp_apply]
    split_ifs with hk
    · simp only [samM_field, memDelta, writeRec, if_pos hk]
      rw [sub_pack3]
      rfl
    · rfl
  have h1 : (fun x => memDelta v (program.reader e) - x) ∘ (fun t : Fin (samM program F0 FH).τ =>
      (samM program F0 FH).pack3 ((samM program F0 FH).addr ((samM program F0 FH).positions (samLowered e).base t)) ((samLowered e).unit t)
        ((samM program F0 FH).field.embed ((t : ℕ) + 1))) =
      fun t : Fin (samM program F0 FH).τ => writeRec v (program.reader e) (217 + t) := by
    funext t
    have ht : (t : ℕ) < 39 := t.isLt
    simp only [Function.comp_apply, samLowered_base, samLowered_unit, samM_positions, samM_field,
      memDelta, writeRec, if_neg (show ¬ 217 + (t : ℕ) < 217 by omega),
      if_pos (show 217 + (t : ℕ) < 256 by omega), Nat.add_sub_cancel_left,
          evalE_memSelectedAddresses e ht]
    rw [sub_pack3]
    rfl
  have h2 : (fun x => memDelta v (program.reader e) - x) ∘ (fun t : Fin (samM program F0 FH).τ =>
      (samM program F0 FH).pack3 ((samM program F0 FH).field.embed ((samM program F0 FH).N - (samM program F0 FH).τ + (t : ℕ))) ((samLowered e).readValue t)
        ((samLowered e).origin t)) =
      fun t : Fin (samM program F0 FH).τ => writeRec v (program.reader e) (217 + 39 + t) := by
    funext t
    rw [Function.comp_apply]
    simp only [samLowered_readValue, samLowered_origin, samM_field, samM_N,
      samM_τ, memDelta, writeRec, if_neg (show ¬ 217 + 39 + (t : ℕ) < 217 by omega),
      if_neg (show ¬ 217 + 39 + (t : ℕ) < 256 by omega),
      show 217 + 39 + (t : ℕ) - 256 = t by omega]
    rw [sub_pack3]
    rfl
  rw [h0, h1, h2, map_finRange_eq (fun t => writeRec v (program.reader e) (217 + t)),
    map_finRange_eq (fun t => writeRec v (program.reader e) (217 + 39 + t)), samM_N, samM_τ]
  have h3 : (List.range 217).map (fun k => if k < 217 then writeRec v (program.reader e) k else
      memDelta v (program.reader e) -
        (samM program F0 FH).pack3 ((samM program F0 FH).field.embed k) 0 0) =
      (List.range 217).map (writeRec v (program.reader e)) :=
    List.map_congr_left fun k hk => if_pos (List.mem_range.1 hk)
  rw [show 256 - 39 = 217 from rfl, h3]
  rfl

/-- **A memory-check predicate at the challenge value `v`**: where the predicate `p`, of body the
memory check's at `v` (`memR`, `memW`), holds, the read records' product and the write records'
product agree at `v`'s value (characteristic two); `h2c.sample.mem` at `sampleMemDeltaValue`, its
redraw's copy at the copy's value. -/
theorem permRow {e : program.Env interp} {p : RealizedProgram.PredId} {v : RealizedProgram.ValueId}
    (hp : program.HoldsAt e (program.predicate p).body)
    (hbody : ∃ t, (program.predicate p).body = .equal N.domainH (.add (.prod 295 (memR program v))
      (.prod 295 (memW program v))) (.leaf N.zeroH) t) :
    (((samM program F0 FH).readsPacked (samLowered e)).map
        fun x => memDelta v (program.reader e) - x).prod =
      (((samM program F0 FH).writesPacked (samLowered e)).map
        fun x => memDelta v (program.reader e) - x).prod := by
  have h36 := fun i => RealizedProgram.reader_of_constant e (RealizedProgram.kind_of_isConstant
      (MldsaHSelect.selConstsA (program := program)).1) i
  have h := hp
  obtain ⟨_, hpPerm⟩ := hbody
  rw [hpPerm] at h
  have h0 := h 0 (by
    rw [RealizedProgram.exprLen_add, RealizedProgram.exprLen_prod, exprLen_memR]
    norm_num)
  change program.evalE _ (program.domainField N.domainH) (.prod 295 (memR program v)) 0 +
    program.evalE _ (program.domainField N.domainH) (.prod 295 (memW program v)) 0 =
      program.evalE _ (program.domainField N.domainH) _ 0 at h0
  rw [MldsaHCross.domainH_field, RealizedProgram.evalE_prod, RealizedProgram.evalE_prod, evalE_zeroH
      _ h36] at h0
  have hR : (List.range 295).map (fun t => program.evalE (program.reader e) 1 (memR program v) (0 *
      295 + t)) =
      (List.range 295).map (readRec v (program.reader e)) :=
    List.map_congr_left fun t ht => by
      rw [Nat.zero_mul, Nat.zero_add, evalE_memR e (List.mem_range.1 ht)]
  have hW : (List.range 295).map (fun t => program.evalE (program.reader e) 1 (memW program v) (0 *
      295 + t)) =
      (List.range 295).map (writeRec v (program.reader e)) :=
    List.map_congr_left fun t ht => by
      rw [Nat.zero_mul, Nat.zero_add, evalE_memW e (List.mem_range.1 ht)]
  rw [hR, hW, reads_eq, writes_eq] at h0
  exact RealizedProgram.eq_of_add_eq_zero_charTwo h0

/-- **The memory check's constraints hold** (`SampleInBall.Checks`) at the program's cells and the
value of `v`, where domain `H`'s core holds and a memory-check predicate `p` at `v` holds
(`permRow`): `δ = h2c.sample.mem.delta` with `h2c.sample.mem`, or the redraw with its copy. -/
theorem checks {e : program.Env interp} (hs : HSatCore e) {p : RealizedProgram.PredId}
    {v : RealizedProgram.ValueId} (hp : program.HoldsAt e (program.predicate p).body)
    (hbody : ∃ t, (program.predicate p).body = .equal N.domainH (.add (.prod 295 (memR program v))
      (.prod 295 (memW program v))) (.leaf N.zeroH) t) :
    (samM program F0 FH).Checks (samLowered e) (memDelta v (program.reader e)) where
  originBits t b := by
    obtain ⟨-, -, -, hty⟩ := (MldsaHShuffle.cellFacts (program := program)).2.1
    have ht := t.isLt
    have hb := b.isLt
    rw [samLowered_readOrigin]
    exact bool_of_bitTypedH hs MldsaHShuffle.memReadOrigin_typed hty (by
      rw [(MldsaHShuffle.cellFacts (program := program)).2.2.2.1]
      change (t : ℕ) < 39 at ht
      omega)
  readValue_mem t := by
    rw [samLowered_readValue, samM_field]
    exact mem_E_of_typed hs (by simp)
        (by rw [(MldsaHShuffle.cellFacts (program := program)).2.2.1]; exact t.isLt)
  cEnc_mem k := by
    rw [samLowered_cEnc, samM_field]
    exact mem_E_of_typed hs (by simp)
        (by rw [(MldsaHShuffle.cellFacts (program := program)).2.2.2.2.1]; exact k.isLt)
  finalOrigin_mem k := by
    rw [samLowered_finalOrigin, samM_field]
    exact mem_E_of_typed hs (by simp)
        (by rw [(MldsaHShuffle.cellFacts (program := program)).2.2.2.2.2.1]; exact k.isLt)
  unitRow t := unitRow hs t
  originRow t := originRow hs t
  fresh t := freshRow hs t
  decode k := decodeRow e k
  perm := permRow hp hbody

/-- **SampleInBall's memory check is sound** (`SampleInBall.shuffles_or_bad`): where domain `H`'s
core holds and a memory-check predicate `p` at the challenge value `v` holds (`checks`), on checked
positions H's decoded challenge is the ternary decoding of the shuffle, or `v`'s value is a root of
the permutation event. -/
theorem shuffles_or_bad {e : program.Env interp} (hs : HSatCore e) {p : RealizedProgram.PredId}
    {v : RealizedProgram.ValueId} (hp : program.HoldsAt e (program.predicate p).body)
    (hbody : ∃ t, (program.predicate p).body = .equal N.domainH (.add (.prod 295 (memR program v))
      (.prod 295 (memW program v))) (.leaf N.zeroH) t) :
    (samM program F0 FH).Shuffles (samLowered e).base ∨
      ((samM program F0 FH).bad (samLowered e)).BadAt (memDelta v (program.reader e)) :=
  (samM program F0 FH).shuffles_or_bad (checks hs hp hbody)

end GordieHowe.MLDSA44
