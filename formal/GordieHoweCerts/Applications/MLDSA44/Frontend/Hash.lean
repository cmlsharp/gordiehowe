-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Frontend.HashData
public import GordieHoweCerts.Applications.MLDSA44.Frontend.Select

@[expose] public section

/-!
# GordieHowe frontend: `MLDSA44.Native.ROMParams`, the three SHAKE256 calls

The instance of the frontend's hash view (`GordieHowe.MLDSA44.HashView`) for the native
ML-DSA-44 proof of possession at the ROM parameters (`hashView`), over the ten Keccak-f permutations of domain `H`
(`GordieHoweCerts/Applications/MLDSA44/Frontend/HashData.lean`), in two parts: the core
(`hashViewCore`, `HashViewCore`: `c̃'` and the SampleInBall stream, permutations `1 … 9`, sound where
domain `H`'s core holds, `HSatCore`, from the program facts `MldsaHHashCore`) and `μ`'s call
(`hashViewMu`, `HashViewMu`: permutation `0` and `μ`'s padding, sound where `μ`'s part holds,
`HSatMu`, from `MldsaHHashMu`). The core reads `μ` only as the bits of `muOut`.

* **the rounds** (`permRelation_of`, `permRelation_core`, `permRelation_mu`): permutation `p`'s round
  `t` is the round relation (`GordieHowe.RealizedProgram.roundRelation_of_shapes` at the decided
  shapes `roundShapes`) between its states;
* **`μ`** (`muSponge`): one absorb of the buffer `tr ‖ 0x00 ‖ 0x00 ‖ M`, the message at the length
  its in-message flags encode (`flag_iff`: `h2c.mu.padding.monotone`, `min`, `max`), the bytes
  past it FIPS 202's `pad10*1` with SHAKE256's suffix (`h2c.mu.padding.suffix`, `zeros`, through
  the bytes' packing in the subfield basis, `SelectionField.embedBits_eq`), the output `h2c.mu.out`
  by `h2c.mu.padding.output`;
* **`c̃'`** (`cTildeSponge`): seven absorbs of `μ ‖ w1` and its constant padding, the output the
  bit view `h2c.c_tilde.out` of the last permutation's words;
* **the SampleInBall stream** (`sibSponge`): one absorb of `c̃'` and its constant padding and one
  squeeze, the output the bit views `h2c.sib.out.p0`, `p1`.

Each call's soundness is `Shake256.squeezeOut_sound`. `μ`'s needs the statement's `tr` to be bits:
the program does not range-check that public value, so `muSponge` reads the permutations only
where `tr` is bits (`HashView.mu_out`'s premise).
-/

namespace GordieHowe.MLDSA44

open GordieHowe.Bits GordieHowe.Keccak GordieHowe.KeccakTrace

/-- **The index map of `c̃'`'s absorbed block `p − 1`** (`p = 2, …, 7`: `cTildeBlock1Idx …
    cTildeBlock6Idx`). -/
def MldsaNNames.blkIdx {program : RealizedProgram} (N : MldsaNNames program) (p : ℕ) :
    RealizedProgram.IndexMap :=
  [N.cTildeBlock1Idx, N.cTildeBlock2Idx, N.cTildeBlock3Idx, N.cTildeBlock4Idx, N.cTildeBlock5Idx,
    N.cTildeBlock6Idx].getD (p - 2) []

/-- **The program facts of domain `H`'s core SHAKE256 calls** (`MldsaHHashDataCore`, `MldsaHSelect`
and): the views' kinds and sizes, the inputs of `c̃'`'s and the stream's absorbs and their index
maps,
the round table's entries at those inputs and outputs, and the bit views of `μ` (`muOut`, `c̃'`'s
input) and `w1`. A program holding domain `H` without `μ`'s call instantiates it. -/
class MldsaHHashCore (program : RealizedProgram) [N : MldsaNNames program] : Prop extends
    MldsaHHashDataCore program, MldsaHSelect program where
  /-- The kinds of the output views and of the permutation outputs they share words with (generated
  data). -/
  view_kinds : (program.value N.cTildeOut).kind = .bits N.cTildeR167ValueWords N.cTildeOutViewIdx ∧
      (program.value N.cTildeR167Value).kind = .bits N.cTildeR167ValueWords N.roundWordsViewIdx ∧
      (program.value N.cTildeR167ValueWords).kind = .priv ∧ (program.value N.sibOutP0).kind = .bits
      N.sibR23ValueWords N.sibOutViewIdx ∧ (program.value N.sibR23Value).kind = .bits
      N.sibR23ValueWords N.roundWordsViewIdx ∧ (program.value N.sibR23ValueWords).kind = .priv ∧
      (program.value N.sibOutP1).kind = .bits N.sibR47ValueWords N.sibOutViewIdx ∧ (program.value
      N.sibR47Value).kind = .bits N.sibR47ValueWords N.roundWordsViewIdx ∧ (program.value
      N.sibR47ValueWords).kind = .priv
  /-- Facts of the views' sizes and fields, decided. -/
  view_facts : (program.value N.cTildeOut).size = 256 ∧ (program.value N.cTildeR167Value).size =
      1600 ∧ (program.value N.sibOutP0).size = 1088 ∧ (program.value N.sibR23Value).size = 1600 ∧
      (program.value N.sibOutP1).size = 1088 ∧ (program.value N.sibR47Value).size = 1600 ∧
      RealizedProgram.IndexMap.size N.cTildeOutViewIdx = 16 ∧ RealizedProgram.IndexMap.size
      N.roundWordsViewIdx = 100 ∧ RealizedProgram.IndexMap.size N.sibOutViewIdx = 68 ∧ (∀ v ∈
      [N.cTildeOut, N.cTildeR167Value, N.sibOutP0, N.sibR23Value, N.sibOutP1, N.sibR47Value],
      program.valueField v = 1)
  /-- The shared expressions of the core permutations' inputs (generated data). -/
  hash_exprs : program.expr N.cTildeInput = .reindex N.cTildePaddedIdx (.concat (.reindex
      N.cTildeMessageIdx (.reindex N.cTildeMessageIdx (.concat (.reindex N.run512Idx (.leaf
      N.muOut)) (.reindex N.w1RunIdx (.leaf N.w1))))) (.leaf N.cTildeInputPad)) ∧ program.expr
      N.cTildeAbsorbed0 = .reindex N.keccakStateIdx (.reindex N.keccakStateIdx (.concat (.reindex
      N.keccakRateIdx (.ref N.cTildeInput)) (.leaf N.zeros512))) ∧ program.expr N.sibAbsorbed =
      .reindex N.keccakStateIdx (.reindex N.keccakStateIdx (.concat (.reindex N.keccakRateIdx
      (.reindex N.keccakRateIdx (.concat (.reindex N.run256Idx (.reindex N.run256Idx (.leaf
      N.cTildeOut))) (.leaf N.sibInputPad)))) (.leaf N.zeros512))) ∧ program.expr N.sibSqueezeInput
      = .reindex N.keccakStateIdx (.reindex N.keccakStateIdx (.leaf N.sibR23Value))
  /-- The inputs of `c̃'`'s later absorbs: the previous output plus the absorbed block
  (generated data). -/
  expr_blk : ∀ p : Fin 10, 2 ≤ (p : ℕ) → (p : ℕ) ≤ 7 → program.expr (N.roundInput p) = .reindex
      N.keccakStateIdx (.add (.reindex N.keccakStateIdx (.leaf (N.outVal (p - 1) 23))) (.reindex
      N.keccakStateIdx (.concat (.reindex (N.blkIdx p) (.ref N.cTildeInput)) (.leaf N.zeros512)))) ∧
      N.blkIdx p = ([(1088 * ((p : ℕ) - 1), 1, 1088)] : RealizedProgram.IndexMap)
  /-- Facts of the inputs' sizes and constants, decided. -/
  hash_sizes : (∀ r ∈ [N.cTildeInput, N.cTildeAbsorbed0, N.sibAbsorbed, N.sibSqueezeInput], (r : ℕ)
      < program.exprs.length) ∧ RealizedProgram.IndexMap.size N.run512Idx = 512 ∧
      RealizedProgram.IndexMap.size N.run528Idx = 528 ∧ RealizedProgram.IndexMap.size N.run560Idx =
      560 ∧ RealizedProgram.IndexMap.size N.keccakRateIdx = 1088 ∧ RealizedProgram.IndexMap.size
      N.keccakStateIdx = 1600 ∧ RealizedProgram.IndexMap.size N.w1RunIdx = 6144 ∧
      RealizedProgram.IndexMap.size N.cTildeMessageIdx = 6656 ∧ RealizedProgram.IndexMap.size
      N.cTildePaddedIdx = 7616 ∧ RealizedProgram.IndexMap.size N.run256Idx = 256 ∧ (program.value
      N.muPadZeros16).size = 16 ∧ (program.value N.zeros512).size = 512 ∧ (program.value
      N.cTildeInputPad).size = 960 ∧ (program.value N.sibInputPad).size = 832 ∧ program.constEntries
      N.muPadZeros16 = List.replicate 16 0 ∧ program.constEntries N.zeros512 = List.replicate 512 0
      ∧ program.constEntries N.cTildeInputPad = List.ofFn (fun r : Fin 960 => if (r : ℕ) < 5 ∨ (r :
      ℕ) = 959 then 1 else 0) ∧ program.constEntries N.sibInputPad = List.ofFn (fun r : Fin 832 =>
      if (r : ℕ) < 5 ∨ (r : ℕ) = 831 then 1 else 0) ∧ (∀ v ∈ [N.muPadZeros16, N.zeros512,
      N.cTildeInputPad, N.sibInputPad], program.isConstant v = true ∧ program.valueField v = 1)
  /-- The kinds of `μ`'s output and `w1` (bit views, generated data). -/
  bit_kinds : (program.value N.muOut).kind = .bits N.muOutWords N.muOutViewIdx ∧ (program.value
      N.w1).kind = .bits N.w1Words N.w1WordsBitViewIdx
  /-- The bits of `c̃'`'s output view: the first `16` of its words. -/
  cTildeOutViewIdx_eq : N.cTildeOutViewIdx = .ofSegs [.run (0, 1, 16)]
  /-- The bits of a round's output state: its `100` words. -/
  roundWordsViewIdx_eq : N.roundWordsViewIdx = .ofSegs [.run (0, 1, 100)]
  /-- The bits of the stream's output views: the first `68` words of the state. -/
  sibOutViewIdx_eq : N.sibOutViewIdx = .ofSegs [.run (0, 1, 68)]
  /-- The identity on `512`. -/
  run512Idx_eq : N.run512Idx = .ofSegs [.run (0, 1, 512)]
  /-- The identity on `528`. -/
  run528Idx_eq : N.run528Idx = .ofSegs [.run (0, 1, 528)]
  /-- The identity on `560`. -/
  run560Idx_eq : N.run560Idx = .ofSegs [.run (0, 1, 560)]
  /-- The identity on SHAKE256's rate, `1088`. -/
  keccakRateIdx_eq : N.keccakRateIdx = .ofSegs [.run (0, 1, 1088)]
  /-- The identity on the Keccak state, `1600`. -/
  keccakStateIdx_eq : N.keccakStateIdx = .ofSegs [.run (0, 1, 1600)]
  /-- The identity on `w1`'s `6144` bits. -/
  w1RunIdx_eq : N.w1RunIdx = .ofSegs [.run (0, 1, 6144)]
  /-- The identity on `c̃'`'s message `μ ‖ w1`, `6656`. -/
  cTildeMessageIdx_eq : N.cTildeMessageIdx = .ofSegs [.run (0, 1, 6656)]
  /-- The identity on `c̃'`'s padded input, `7616`. -/
  cTildePaddedIdx_eq : N.cTildePaddedIdx = .ofSegs [.run (0, 1, 7616)]
  /-- The identity on `256`. -/
  run256Idx_eq : N.run256Idx = .ofSegs [.run (0, 1, 256)]
  /-- `c̃'`'s output is the last round's output of its seventh absorb. -/
  cTildeR167Value_outVal : N.outVal 7 23 = N.cTildeR167Value
  /-- The stream's absorb ends in `sibR23Value`. -/
  sibR23Value_outVal : N.outVal 8 23 = N.sibR23Value
  /-- The stream's squeeze ends in `sibR47Value`. -/
  sibR47Value_outVal : N.outVal 9 23 = N.sibR47Value

/-- **The program facts of `μ`'s call in domain `H`** (`MldsaHBaseMu` and): the shapes and table
facts of permutation `0`'s rounds, the shared expressions of its input (`μ`'s buffer `muBuffer` and
absorbed state `muAbsorbed`), and `μ`'s padding's predicates, constants and index maps. -/
class MldsaHHashMu (program : RealizedProgram) [N : MldsaNNames program] : Prop extends MldsaHBaseMu
    program where
  /-- The rounds of permutation `0` are `μ`'s predicates. -/
  muRoundPreds_mu : ∀ t : Fin 24,
    (N.muPreds.lo : ℕ) ≤ N.roundPred 0 t ∧ N.roundPred 0 t ≤ N.muPreds.hi
  /-- The shapes of the rounds of permutation `0`. -/
  roundShapes_mu : ∀ t : Fin 24, (program.predicate (N.roundPred 0 t)).body.roundShape? = some
      ⟨N.domainH, N.outVal 0 t, N.linRef 0 t, N.rcLeaf t, N.keccakOnesState, N.keccakZerosState,
      N.keccakChi1Idx, N.keccakChi2Idx⟩ ∧ (program.expr (N.linRef 0 t)).linShape? = some ⟨N.roundSrc
      0 t.castSucc, N.colRef 0 t, N.keccakLin1Idx, N.keccakLin2Idx, N.keccakLin3Idx,
      N.keccakLin4Idx, N.keccakLin5Idx⟩ ∧ (program.expr (N.colRef 0 t)).colShape? = some (N.roundSrc
      0 t.castSucc, N.keccakThetaColSumIdx)
  /-- The rounds of permutation `0` are source predicates below the table's length, their shared
  expressions below the expressions' length, their outputs of `1600` coordinates. -/
  round_facts_mu : ∀ t : Fin 24, N.roundPred 0 t < program.predicates.length ∧ program.inSource
      (program.predicate (N.roundPred 0 t)) = true ∧ N.linRef 0 t < program.exprs.length ∧ N.colRef
      0 t < program.exprs.length ∧ 1600 ≤ (program.value (N.outVal 0 t)).size
  /-- The shared expressions of `μ`'s buffer and absorbed state (generated data). -/
  mu_exprs : program.expr N.muBuffer = .reindex N.keccakRateIdx (.concat (.reindex N.run528Idx
      (.concat (.reindex N.run512Idx (.leaf N.tr)) (.leaf N.muPadZeros16))) (.reindex N.run560Idx
      (.leaf N.msg))) ∧ program.expr N.muAbsorbed = .reindex N.keccakStateIdx (.reindex
      N.keccakStateIdx (.concat (.reindex N.keccakRateIdx (.reindex N.keccakRateIdx (.ref
      N.muBuffer))) (.leaf N.zeros512)))
  /-- `μ`'s padding predicates and shared expressions (generated data). -/
  pad_exprs : (∃ t, (program.predicate N.muPadMonotonePred).body = .equal N.domainH (.mul (.reindex
      N.flagsShiftIdx (.leaf N.msgInMessage)) (.add (.reindex N.flagsIdx (.leaf N.msgInMessage))
      (.reindex N.muPadZeros135Idx (.leaf N.constOneH)))) (.leaf N.muPadMonotoneZeros) t) ∧ (∃ t,
      (program.predicate N.muPadMaxPred).body = .equal N.domainH (.reindex N.flag98Idx (.leaf
      N.msgInMessage)) (.leaf N.zeroH) t) ∧ (∃ t, (program.predicate N.muPadMinPred).body = .equal
      N.domainH (.add (.reindex N.flag65Idx (.leaf N.msgInMessage)) (.leaf N.constOneH)) (.leaf
      N.zeroH) t) ∧ (∃ t, (program.predicate N.muPadSuffixPred).body = .equal N.domainH (.mul (.add
      (.ref N.muPadShiftedFlags) (.leaf N.msgInMessage)) (.add (.ref N.muPadPackedBytes) (.leaf
      N.muPadSuffix))) (.leaf N.muPadZeros136) t) ∧ (∃ t, (program.predicate N.muPadZerosPred).body
      = .equal N.domainH (.mul (.add (.ref N.muPadShiftedFlags) (.reindex N.byteConstZeroIdx (.leaf
      N.constOneH))) (.add (.ref N.muPadPackedBytes) (.mul (.reindex N.byteConstZeroIdx (.ref
      N.muPadSelector)) (.leaf N.muPadFinalBit)))) (.leaf N.muPadZeros136) t) ∧ (∃ t,
      (program.predicate N.muPadOutputPred).body = .equal N.domainH (.mul (.reindex N.zeros512Idx
      (.ref N.muPadSelector)) (.add (.reindex N.run512Idx (.leaf N.muOut)) (.reindex N.run512Idx
      (.ref N.muOutView)))) (.leaf N.zeros512) t) ∧ program.expr N.muPadShiftedFlags = .reindex
      N.run136Idx (.concat (.leaf N.constOneH) (.reindex N.flagsIdx (.leaf N.msgInMessage))) ∧
      program.expr N.muPadPackedBytes = .apply (.sum 8) (.mul (.reindex N.keccakRateIdx (.reindex
      N.keccakRateIdx (.ref N.muBuffer))) (.reindex N.byteBitRepIdx (.leaf N.gf16Basis))) ∧
      program.expr N.muPadSelectorPair = .reindex N.run2Idx (.concat (.leaf N.constOneH) (.leaf
      N.zeroH)) ∧ program.expr N.muPadSelector = .add (.reindex N.entry0Idx (.ref
      N.muPadSelectorPair)) (.reindex N.entry1Idx (.ref N.muPadSelectorPair)) ∧ program.expr
      N.muOutView = .reindex N.run512Idx (.leaf N.muBlocksR23Value)
  /-- Facts of the flags and the padding's constants, decided. -/
  pad_facts : ((N.msgInMessage : ℕ) < program.values.length ∧ program.IsSourceValue N.msgInMessage ∧
      (program.value N.msgInMessage).typeSource = .node ∧ (program.value N.msgInMessage).type =
      .bit) ∧ ((N.msg : ℕ) < program.values.length ∧ program.IsSourceValue N.msg ∧ (program.value
      N.msg).typeSource = .node ∧ (program.value N.msg).type = .bit) ∧ (program.value
      N.msgInMessage).size = 136 ∧ (program.value N.msg).size = 560 ∧ (program.value
      N.constOneH).size = 1 ∧ RealizedProgram.IndexMap.size N.flagsShiftIdx = 135 ∧
      RealizedProgram.IndexMap.size N.flag98Idx = 1 ∧ RealizedProgram.IndexMap.size N.flag65Idx = 1
      ∧ RealizedProgram.IndexMap.size N.run136Idx = 136 ∧ RealizedProgram.IndexMap.size
      N.zeros512Idx = 512 ∧ N.flag98Idx.entry 0 = 98 ∧ N.flag65Idx.entry 0 = 65 ∧ N.run2Idx.entry 0
      = 0 ∧ N.run2Idx.entry 1 = 1 ∧ N.entry0Idx.entry 0 = 0 ∧ N.entry1Idx.entry 0 = 1 ∧
      (program.value N.constOneH).size = 1 ∧ program.constEntries N.constOneH = [1] ∧
      program.constEntries N.zeroH = [0] ∧ program.constEntries N.muPadMonotoneZeros =
      List.replicate 135 0 ∧ program.constEntries N.muPadZeros136 = List.replicate 136 0 ∧ (∀ i <
      135, (program.constEntries N.muPadSuffix).getD i 0 = RealizedProgram.xorSel 0x1F fun u =>
      (program.constEntries N.gf16Basis).getD u 0) ∧ (∀ i < 135, (program.constEntries
      N.muPadFinalBit).getD i 0 = 0) ∧ (program.constEntries N.muPadFinalBit).getD 135 0 =
      RealizedProgram.xorSel 0x80 (fun u => (program.constEntries N.gf16Basis).getD u 0) ∧ (∀ v ∈
      [N.constOneH, N.muPadMonotoneZeros, N.zeroH, N.muPadSuffix, N.muPadZeros136, N.muPadFinalBit],
      program.isConstant v = true ∧ program.valueField v = 1) ∧ (∀ q ∈ [N.muPadMonotonePred,
      N.muPadMaxPred, N.muPadMinPred, N.muPadSuffixPred, N.muPadZerosPred, N.muPadOutputPred], (q :
      ℕ) < program.predicates.length ∧ program.inSource (program.predicate q) = true)
  /-- `μ`'s shared expressions exist. -/
  muExprs_lt : ∀ r ∈ [N.muBuffer, N.muAbsorbed, N.muPadShiftedFlags, N.muPadPackedBytes,
      N.muPadSelectorPair,
    N.muPadSelector, N.muOutView], (r : ℕ) < program.exprs.length
  /-- The padding's predicates are `μ`'s predicates. -/
  muPadPreds_mu : ∀ q ∈ [N.muPadMonotonePred, N.muPadMaxPred, N.muPadMinPred, N.muPadSuffixPred,
      N.muPadZerosPred, N.muPadOutputPred], (N.muPreds.lo : ℕ) ≤ q ∧ (q : ℕ) ≤ N.muPreds.hi
  /-- The in-message flags are a node-typed value of `μ`'s part. -/
  msgInMessage_typed : N.msgInMessage ∈ N.hTypedMuValues
  /-- The message part is a node-typed value of `μ`'s part. -/
  msg_typed : N.msg ∈ N.hTypedMuValues
  /-- The flags shifted by one: `i ↦ i + 1` below `135`. -/
  flagsShiftIdx_eq : N.flagsShiftIdx = .ofSegs [.run (1, 1, 135)]
  /-- The flags: the identity below `135`. -/
  flagsIdx_eq : N.flagsIdx = .ofSegs [.run (0, 1, 135)]
  /-- Entry `0`, `135` times. -/
  muPadZeros135Idx_eq : N.muPadZeros135Idx = .ofSegs [.run (0, 0, 135)]
  /-- The identity on `136`. -/
  run136Idx_eq : N.run136Idx = .ofSegs [.run (0, 1, 136)]
  /-- The basis position `u` of each of `136` bytes' bits. -/
  byteBitRepIdx_eq : N.byteBitRepIdx = .ofSegs [.rep [⟨(0, 1, 8), (0, 0, 0)⟩] 136]
  /-- Entry `0`, `136` times. -/
  byteConstZeroIdx_eq : N.byteConstZeroIdx = .ofSegs [.run (0, 0, 136)]
  /-- Entry `0`, `512` times. -/
  zeros512Idx_eq : N.zeros512Idx = .ofSegs [.run (0, 0, 512)]
  /-- `μ`'s absorb ends in `muBlocksR23Value`. -/
  muBlocksR23Value_outVal : N.outVal 0 23 = N.muBlocksR23Value

/-- **The program facts of domain `H`'s three SHAKE256 calls** (`MldsaHHashData`, `MldsaHHashCore`,
`MldsaHHashMu`). Each program instantiates it from its generated facts. -/
class MldsaHHash (program : RealizedProgram) [N : MldsaNNames program] : Prop
    extends MldsaHHashData program, MldsaHHashCore program, MldsaHHashMu program

section ROM

open Generated.MLDSA44.Native.ROMParams Program
open Native.ROMParams Generated.MLDSA44.Native.ROMParams.Names

/-- The native program at the ROM parameters has these facts. -/
instance : MldsaHHash program where
  predsMu := MldsaHBaseMu.predsMu
  typedMu := MldsaHBaseMu.typedMu
  view_kinds := ⟨ShapeFacts.value_h2c_2ec_5ftilde_2eout_kind,
      ShapeFacts.value_h2c_2ec_5ftilde_2er167_2evalue_kind,
      ShapeFacts.value_h2c_2ec_5ftilde_2er167_2evalue_2ewords_kind,
      ShapeFacts.value_h2c_2esib_2eout_2ep0_kind, ShapeFacts.value_h2c_2esib_2er23_2evalue_kind,
      ShapeFacts.value_h2c_2esib_2er23_2evalue_2ewords_kind,
      ShapeFacts.value_h2c_2esib_2eout_2ep1_kind, ShapeFacts.value_h2c_2esib_2er47_2evalue_kind,
      ShapeFacts.value_h2c_2esib_2er47_2evalue_2ewords_kind⟩
  view_facts := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  hash_exprs := ⟨ShapeFacts.expr_h2c_2ec_5ftilde_2er0_2eshape_2eleft_2esecond_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_2efirst_eq, ShapeFacts.expr_h2c_2ec_5ftilde_2er0_2eshape_2eleft_2esecond_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_eq, ShapeFacts.expr_h2c_2esib_2er0_2eshape_2eleft_2esecond_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_eq, ShapeFacts.expr_h2c_2esib_2er24_2eshape_2eleft_2esecond_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_eq⟩
  expr_blk := fun
    | ⟨0, _⟩, h, _ => absurd h (by simp)
    | ⟨1, _⟩, h, _ => absurd h (by simp)
    | ⟨2, _⟩, _, _ => ⟨ShapeFacts.expr_h2c_2ec_5ftilde_2er24_2eshape_2eabsorbed_eq,
        by simp only [Fin.val_mk]; decide +kernel⟩
    | ⟨3, _⟩, _, _ => ⟨ShapeFacts.expr_h2c_2ec_5ftilde_2er48_2eshape_2eabsorbed_eq,
        by simp only [Fin.val_mk]; decide +kernel⟩
    | ⟨4, _⟩, _, _ => ⟨ShapeFacts.expr_h2c_2ec_5ftilde_2er72_2eshape_2eabsorbed_eq,
        by simp only [Fin.val_mk]; decide +kernel⟩
    | ⟨5, _⟩, _, _ => ⟨ShapeFacts.expr_h2c_2ec_5ftilde_2er96_2eshape_2eabsorbed_eq,
        by simp only [Fin.val_mk]; decide +kernel⟩
    | ⟨6, _⟩, _, _ => ⟨ShapeFacts.expr_h2c_2ec_5ftilde_2er120_2eshape_2eabsorbed_eq,
        by simp only [Fin.val_mk]; decide +kernel⟩
    | ⟨7, _⟩, _, _ => ⟨ShapeFacts.expr_h2c_2ec_5ftilde_2er144_2eshape_2eabsorbed_eq,
        by simp only [Fin.val_mk]; decide +kernel⟩
    | ⟨8, _⟩, _, h => absurd h (by simp)
    | ⟨9, _⟩, _, h => absurd h (by simp)
  hash_sizes := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  bit_kinds := ⟨ShapeFacts.value_h2c_2emu_2eout_kind, ShapeFacts.value_w1_kind⟩
  cTildeOutViewIdx_eq := rfl
  roundWordsViewIdx_eq := rfl
  sibOutViewIdx_eq := rfl
  run512Idx_eq := rfl
  run528Idx_eq := rfl
  run560Idx_eq := rfl
  keccakRateIdx_eq := rfl
  keccakStateIdx_eq := rfl
  w1RunIdx_eq := rfl
  cTildeMessageIdx_eq := rfl
  cTildePaddedIdx_eq := rfl
  run256Idx_eq := rfl
  cTildeR167Value_outVal := rfl
  sibR23Value_outVal := rfl
  sibR47Value_outVal := rfl
  mu_exprs := ⟨ShapeFacts.expr_h2c_2emu_2epadding_2esuffix_2eshape_2eleft_2esecond_2efirst_2eshared_2efirst_2efirst_2efirst_2efirst_eq, ShapeFacts.expr_h2c_2emu_2eblocks_2er0_2eshape_2eleft_2esecond_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_eq⟩
  pad_exprs := ⟨ShapeFacts.predicate_h2c_2emu_2epadding_2emonotone_body, ShapeFacts.predicate_h2c_2emu_2epadding_2emax_body, ShapeFacts.predicate_h2c_2emu_2epadding_2emin_body, ShapeFacts.predicate_h2c_2emu_2epadding_2esuffix_body, ShapeFacts.predicate_h2c_2emu_2epadding_2ezeros_body, ShapeFacts.predicate_h2c_2emu_2epadding_2eoutput_body, ShapeFacts.expr_h2c_2emu_2epadding_2esuffix_2eshape_2eleft_2efirst_2efirst_eq, ShapeFacts.expr_h2c_2emu_2epadding_2esuffix_2eshape_2eleft_2esecond_2efirst_eq, ShapeFacts.expr_h2c_2emu_2epadding_2eoutput_2eshape_2eleft_2efirst_2efirst_2eshared_2efirst_2efirst_eq, ShapeFacts.expr_h2c_2emu_2epadding_2eoutput_2eshape_2eleft_2efirst_2efirst_eq, ShapeFacts.expr_h2c_2emu_2epadding_2eoutput_2eshape_2eleft_2esecond_2esecond_2efirst_eq⟩
  pad_facts := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  muExprs_lt := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  muPadPreds_mu := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    decide
  msgInMessage_typed := by decide
  msg_typed := by decide
  flagsShiftIdx_eq := rfl
  flagsIdx_eq := rfl
  muPadZeros135Idx_eq := rfl
  run136Idx_eq := rfl
  byteBitRepIdx_eq := rfl
  byteConstZeroIdx_eq := rfl
  zeros512Idx_eq := rfl
  muBlocksR23Value_outVal := rfl

end ROM

set_option linter.unusedSectionVars false

section Core

variable {program : RealizedProgram} [N : MldsaNNames program] [MldsaHHashCore program] {F0 FH :
    RealizedProgram.FieldInterp} [HField FH]
  [MldsaHConstsSelect program FH]

set_option hygiene false in
local notation "interp" => RealizedProgram.mldsaInterpOf F0 FH

/-! ## Sponge lemmas -/

/-- In characteristic two, `bxor` is addition. -/
theorem bxor_eq_add {K : Type*} [Field K] [CharP K 2] (a b : K) : Bits.bxor a b = a + b := by
  unfold Bits.bxor
  rw [show (2 : K) = 0 from CharTwo.two_eq_zero]
  ring

/-- **Xoring a block into a state read off coordinates** (`Shake256.xorinBlock` at SHAKE256's
rate): the state of the coordinates plus the block's bits on the first `1088`. -/
theorem xorinBlock_stateOf {K : Type*} [Field K] [CharP K 2] (a w : ℕ → K)
    (block : Fin Shake256.SpongeSpec.shake256.rate → BitWires K 8)
    (hb : ∀ (i : Fin Shake256.SpongeSpec.shake256.rate) (b : Fin 8), block i b = w (8 * i + b)) :
    Shake256.xorinBlock Shake256.SpongeSpec.shake256 (RealizedProgram.stateOf a) block =
      RealizedProgram.stateOf (fun j => if j < 1088 then a j + w j else a j) := by
  funext x y z
  unfold Shake256.xorinBlock RealizedProgram.stateOf
  have hr : Shake256.SpongeSpec.shake256.rate = 136 := rfl
  simp only [hr]
  have hk : RealizedProgram.keccakIdx x y z = 64 * ((x : ℕ) + 5 * y) + z := by
    unfold RealizedProgram.keccakIdx
    ring
  split_ifs with h1 h2 h2
  · rw [bxor_eq_add, hb]
    congr 2
    simp only
    rw [hk]
    omega
  · exfalso
    rw [hk] at h2
    have := z.isLt
    omega
  · exfalso
    rw [hk] at h2
    omega
  · rfl

/-- **A squeezed byte's bit read off coordinates**: bit `j` of byte `o` is coordinate
`8 (o mod 136) + j` of block `absorbBlocks − 1 + o / 136`. -/
theorem squeezeOut_stateOf {K : Type*} [Field K] [DecidableEq K] {len outLen : ℕ}
    {fin : ℕ → State K} (g : ℕ → ℕ → K) (hfin : ∀ k, fin k = RealizedProgram.stateOf (g k)) (o : Fin outLen)
    (j : Fin 8)
    (h : Shake256.absorbBlocks Shake256.SpongeSpec.shake256 len - 1 + (o : ℕ) / 136 <
      Shake256.numBlocks Shake256.SpongeSpec.shake256 len outLen) :
    Shake256.squeezeOut (sp := Shake256.SpongeSpec.shake256) (len := len)
        (fun k => fin k) o j =
      g (Shake256.absorbBlocks Shake256.SpongeSpec.shake256 len - 1 + (o : ℕ) / 136)
        (8 * ((o : ℕ) % 136) + j) := by
  unfold Shake256.squeezeOut
  simp only [show Shake256.SpongeSpec.shake256.rate = 136 from rfl]
  rw [dif_pos h, hfin]
  unfold RealizedProgram.stateOf RealizedProgram.keccakIdx
  congr 1
  dsimp only
  have := j.isLt
  have : (o : ℕ) % 136 < 136 := Nat.mod_lt _ (by norm_num)
  omega


/-- **A padded byte's bit** (`Shake256.paddedByte` at SHAKE256): the input's bit, the suffix
`0x1F` right after the input, `0` past it, plus `0x80` in the last absorbed block's last byte. -/
theorem paddedByte_bit {K : Type*} [Field K] [CharP K 2] [DecidableEq K] {len : ℕ}
    (input : Fin len → BitWires K 8) (k : ℕ) (i : Fin Shake256.SpongeSpec.shake256.rate)
    (b : Fin 8) :
    Shake256.paddedByte Shake256.SpongeSpec.shake256 input k i b =
      (if h : 136 * k + (i : ℕ) < len then input ⟨_, h⟩ b
        else if 136 * k + (i : ℕ) = len then constBit 0x1F b else 0) +
      (if (i : ℕ) = 135 ∧ k = Shake256.absorbBlocks Shake256.SpongeSpec.shake256 len - 1 then
        constBit 0x80 b else 0) := by
  unfold Shake256.paddedByte
  simp only [show Shake256.SpongeSpec.shake256.rate = 136 from rfl,
    show Shake256.SpongeSpec.shake256.suffix = 0x1F from rfl, show (136 : ℕ) - 1 = 135 from rfl]
  have h0 : constBit (K := K) 0 b = 0 := by
    simp [constBit]
  split_ifs <;> simp only [bxor_eq_add, Shake256.constByte, add_zero, zero_add, h0]

/-- **The bytes `shake256` returns are bytes.** -/
theorem xofFin_shake256_lt (input : List ℕ) (m : ℕ) (i : Fin m) :
    xofFin GordieHowe.shake256 input m i < 256 := by
  rw [xofFin_shake256_eq_getElem]
  simp only [GordieHowe.shake256, List.getElem_map]
  exact UInt8.toNat_lt _

/-- **A state read off coordinates** depends only on the first `1600`. -/
theorem stateOf_congr {K : Type*} {f g : ℕ → K} (h : ∀ j < 1600, f j = g j) :
    RealizedProgram.stateOf f = RealizedProgram.stateOf g := by
  funext x y z
  exact h _ (RealizedProgram.keccakIdx_lt x y z)

/-! ## The rounds -/

instance charP_domainH : CharP (interp (program.domainField N.domainH)).K 2 := by
  rw [MldsaHCross.domainH_field (program := program)]
  exact HField.charTwo

/-- A `0`/`1` entry decodes to itself in domain `H`'s field. -/
theorem decode_bitH (c : Prop) [Decidable c] : (interp 1).decode (if c then 1 else 0) =
    (if c then 1 else 0 : (interp 1).K) := by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]
    exact HField.decode_one
  · rw [if_neg hc, if_neg hc]
    exact HField.decode_zero

theorem evalE_ones (e : program.Env interp) {j : ℕ} (hj : j < 1600) :
    program.evalE (program.reader e) 1 (.leaf N.keccakOnesState) j = 1 := by
  rw [RealizedProgram.evalE_leaf_of_isConstant e (const_states (program := program)).2.2.1,
    RealizedProgram.constRead_of_valueField (const_states (program := program)).2.2.2.2.1, (const_states (program := program)).1,
    List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hj, Option.getD_some]
  exact HField.decode_one

theorem evalE_zeros (e : program.Env interp) {j : ℕ} (hj : j < 1600) :
    program.evalE (program.reader e) 1 (.leaf N.keccakZerosState) j = 0 := by
  rw [RealizedProgram.evalE_leaf_of_isConstant e (const_states (program := program)).2.2.2.1,
    RealizedProgram.constRead_of_valueField (const_states (program := program)).2.2.2.2.2.1, (const_states (program := program)).2.1,
    List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hj, Option.getD_some]
  exact HField.decode_zero

theorem evalE_rc (e : program.Env interp) (t : Fin 24) (x y : Fin 5) (z : Fin 64) :
    program.evalE (program.reader e) 1 (.leaf (N.rcLeaf t)) (RealizedProgram.keccakIdx x y z) =
      iotaVec t (x, y, z) := by
  obtain ⟨hent, hc, hf⟩ := (const_rc (program := program)) t
  rw [RealizedProgram.evalE_leaf_of_isConstant e hc, RealizedProgram.constRead_of_valueField hf, hent,
    List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact RealizedProgram.keccakIdx_lt x y z),
    List.getElem_ofFn]
  have hiff : (RealizedProgram.keccakIdx x y z < 64 ∧ (rc t).testBit (RealizedProgram.keccakIdx x y z)) ↔
      (x = 0 ∧ y = 0 ∧ (rc t).testBit z) := by
    unfold RealizedProgram.keccakIdx
    constructor
    · rintro ⟨h1, h2⟩
      have hx : (x : ℕ) = 0 := by omega
      have hy : (y : ℕ) = 0 := by omega
      refine ⟨Fin.ext hx, Fin.ext hy, ?_⟩
      rw [hx, hy] at h2
      simpa using h2
    · rintro ⟨rfl, rfl, h2⟩
      refine ⟨by simp, ?_⟩
      simpa using h2
  unfold iotaVec
  rw [decode_bitH]
  exact if_congr hiff rfl rfl

/-- **The states of permutation `p`** (`N.roundSrc`), read in domain `H`'s field. -/
def permStates (e : program.Env interp) (p : Fin 10) (t : Fin 25) :
    State (interp 1).K :=
  RealizedProgram.stateOf (program.evalE (program.reader e) 1 (N.roundSrc p t).expr)

/-- **A permutation's round relations hold** where its round predicates hold, at its rounds' shapes
and table facts (`RealizedProgram.roundRelation_of_shapes`). -/
theorem permRelation_of {e : program.Env interp} {p : Fin 10}
    (hsh : ∀ t : Fin 24, (program.predicate (N.roundPred p t)).body.roundShape? = some ⟨N.domainH,
        N.outVal p t, N.linRef p t, N.rcLeaf t, N.keccakOnesState, N.keccakZerosState,
        N.keccakChi1Idx, N.keccakChi2Idx⟩ ∧ (program.expr (N.linRef p t)).linShape? = some
        ⟨N.roundSrc p t.castSucc, N.colRef p t, N.keccakLin1Idx, N.keccakLin2Idx, N.keccakLin3Idx,
        N.keccakLin4Idx, N.keccakLin5Idx⟩ ∧ (program.expr (N.colRef p t)).colShape? = some
        (N.roundSrc p t.castSucc, N.keccakThetaColSumIdx))
    (hfacts : ∀ t : Fin 24, N.roundPred p t < program.predicates.length ∧ program.inSource
        (program.predicate (N.roundPred p t)) = true ∧ N.linRef p t < program.exprs.length ∧
        N.colRef p t < program.exprs.length ∧ 1600 ≤ (program.value (N.outVal p t)).size)
    (hh : ∀ t : Fin 24, program.HoldsAt e (program.predicate (N.roundPred p t)).body) :
    PermRelation (permStates e p) := by
  intro t
  obtain ⟨hb, hlin, hcol⟩ := hsh t
  obtain ⟨-, -, hL, hC, hsize⟩ := hfacts t
  have h := hh t
  have key : ∀ D, program.domainField N.domainH = D →
      (∀ j < 1600, program.evalE (program.reader e) D (.leaf N.keccakOnesState) j = 1) →
      (∀ j < 1600, program.evalE (program.reader e) D (.leaf N.keccakZerosState) j = 0) →
      (∀ x y z, program.evalE (program.reader e) D (.leaf (N.rcLeaf t)) (RealizedProgram.keccakIdx x
          y z) =
        iotaVec t (x, y, z)) →
      RoundRelation t (RealizedProgram.stateOf (program.evalE (program.reader e) D (N.roundSrc p
          t.castSucc).expr))
        (RealizedProgram.stateOf (program.evalE (program.reader e) D (.leaf (N.outVal p t)))) := by
    intro D hD hones hzeros hrc
    subst hD
    have h1 := @RealizedProgram.roundRelation_of_shapes program interp MldsaHCross.refsOrdered (program.reader e)
      _ _ _ _ t charP_domainH hb hlin hcol hL hC keccakMaps hsize
    have h2 := h1 hones
    have h3 := h2 hzeros
    have h4 := h3 hrc
    exact h4 h
  have hrel := key 1 MldsaHCross.domainH_field (fun j hj => evalE_ones e hj)
    (fun j hj => evalE_zeros e hj) (evalE_rc e t)
  have hout : N.roundSrc p t.succ = .leaf (N.outVal p t) := by
    unfold MldsaNNames.roundSrc
    rw [if_neg (by simp)]
    simp
  unfold permStates
  rw [hout]
  exact hrel


/-- **The round relations of permutations `1 … 9` hold** where domain `H`'s core holds
(`permRelation_of` at `roundShapes_core`). -/
theorem permRelation_core {e : program.Env interp} (hs : HSatCore e) (p : Fin 10) (hp : (p : ℕ) ≠ 0) :
    PermRelation (permStates e p) :=
  permRelation_of (roundShapes_core p hp) (round_facts_core p hp)
    fun t => hs.preds _ (roundPred_core p hp t).1 (roundPred_core p hp t).2

/-- **The output state of permutation `p`** is its last round's output value. -/
theorem permStates_last (e : program.Env interp) (p : Fin 10) :
    permStates e p (Fin.last 24) =
      RealizedProgram.stateOf (program.evalE (program.reader e) 1 (.leaf (N.outVal p 23))) := by
  unfold permStates MldsaNNames.roundSrc
  simp [RealizedProgram.StateSrc.expr]

/-- **The input state of permutation `p`** is the shared expression two before its first linear
part. -/
theorem permStates_zero (e : program.Env interp) (p : Fin 10) :
    permStates e p 0 = RealizedProgram.stateOf (program.evalE (program.reader e) 1 (.ref
        (N.roundInput p))) := by
  unfold permStates MldsaNNames.roundSrc
  simp [RealizedProgram.StateSrc.expr]

/-! ## The output views -/

/-- A bit read in an equal field identifier is the bit there. -/
theorem castElt_ofBool {a b : ℕ} (h : a = b) (c : Bool) :
    (RealizedProgram.castElt ((interp a).ofBool c) : (interp b).K) = (interp b).ofBool c := by
  subst h
  exact RealizedProgram.castElt_self _

/-- **An index map of one run of step `1`** reads `a + t` below its count. -/
theorem entry_run_one {m : RealizedProgram.IndexMap} {a n : ℕ} (h : m = .ofSegs [.run (a, 1, n)]) {t
    : ℕ} (ht : t < n) :
    m.entry t = a + t := by
  rw [h]
  exact RealizedProgram.IndexMap.entry_step_one ht

/-- **An index map of one run of step `0`** reads `a` below its count. -/
theorem entry_run_zero {m : RealizedProgram.IndexMap} {a n : ℕ} (h : m = .ofSegs [.run (a, 0, n)])
    {t : ℕ} (ht : t < n) :
    m.entry t = a := by
  rw [h]
  exact RealizedProgram.IndexMap.entry_step_zero ht

/-- **Two bit views of the same words** read alike where their selections agree. -/
theorem reader_view_eq (e : program.Env interp) {v v' w : ℕ} {s s' : RealizedProgram.IndexMap}
    (hk : (program.value v).kind = .bits w s) (hk' : (program.value v').kind = .bits w s')
    (hw : (program.value w).kind = .priv) (hf : program.valueField v = 1)
    (hf' : program.valueField v' = 1)
    (hsz : (program.value v).size / s.size = 16) (hsz' : (program.value v').size / s'.size = 16)
    {j : ℕ} (hs : s.entry (j / 16) = s'.entry (j / 16)) :
    program.evalE (program.reader e) 1 (.leaf v) j =
      program.evalE (program.reader e) 1 (.leaf v') j := by
  rw [RealizedProgram.evalE_leaf, RealizedProgram.evalE_leaf, RealizedProgram.reader_of_bits_of_priv e hk hw,
    RealizedProgram.reader_of_bits_of_priv e hk' hw, castElt_ofBool hf, castElt_ofBool hf', hsz, hsz', hs]

theorem evalE_cTildeOut (e : program.Env interp) {j : ℕ} (hj : j < 256) :
    program.evalE (program.reader e) 1 (.leaf N.cTildeOut) j =
      program.evalE (program.reader e) 1 (.leaf N.cTildeR167Value) j := by
  obtain ⟨k1, k2, k3, -⟩ := (MldsaHHashCore.view_kinds (program := program))
  obtain ⟨s1, s2, -, -, -, -, i3, i1, -, hf⟩ := (MldsaHHashCore.view_facts (program := program))
  refine reader_view_eq e k1 k2 k3 (hf N.cTildeOut (by simp)) (hf N.cTildeR167Value (by simp))
      (by rw [s1, i3])
    (by rw [s2, i1]) ?_
  rw [entry_run_one (MldsaHHashCore.cTildeOutViewIdx_eq (program := program)) (by omega),
    entry_run_one (MldsaHHashCore.roundWordsViewIdx_eq (program := program)) (by omega)]

theorem evalE_sibOutP0 (e : program.Env interp) {j : ℕ} (hj : j < 1088) :
    program.evalE (program.reader e) 1 (.leaf N.sibOutP0) j =
      program.evalE (program.reader e) 1 (.leaf N.sibR23Value) j := by
  obtain ⟨-, -, -, k1, k2, k3, -⟩ := (MldsaHHashCore.view_kinds (program := program))
  obtain ⟨-, -, s1, s2, -, -, -, i1, i4, hf⟩ := (MldsaHHashCore.view_facts (program := program))
  refine reader_view_eq e k1 k2 k3 (hf N.sibOutP0 (by simp)) (hf N.sibR23Value (by simp))
      (by rw [s1, i4])
    (by rw [s2, i1]) ?_
  rw [entry_run_one (MldsaHHashCore.sibOutViewIdx_eq (program := program)) (by omega),
    entry_run_one (MldsaHHashCore.roundWordsViewIdx_eq (program := program)) (by omega)]

theorem evalE_sibOutP1 (e : program.Env interp) {j : ℕ} (hj : j < 1088) :
    program.evalE (program.reader e) 1 (.leaf N.sibOutP1) j =
      program.evalE (program.reader e) 1 (.leaf N.sibR47Value) j := by
  obtain ⟨-, -, -, -, -, -, k1, k2, k3⟩ := (MldsaHHashCore.view_kinds (program := program))
  obtain ⟨-, -, -, -, s1, s2, -, i1, i4, hf⟩ := (MldsaHHashCore.view_facts (program := program))
  refine reader_view_eq e k1 k2 k3 (hf N.sibOutP1 (by simp)) (hf N.sibR47Value (by simp))
      (by rw [s1, i4])
    (by rw [s2, i1]) ?_
  rw [entry_run_one (MldsaHHashCore.sibOutViewIdx_eq (program := program)) (by omega),
    entry_run_one (MldsaHHashCore.roundWordsViewIdx_eq (program := program)) (by omega)]

/-! ## The permutations' inputs -/

theorem run512Idx_entry {t : ℕ} (ht : t < 512) : N.run512Idx.entry t = t :=
  (entry_run_one (MldsaHHashCore.run512Idx_eq (program := program)) ht).trans (Nat.zero_add t)

theorem run528Idx_entry {t : ℕ} (ht : t < 528) : N.run528Idx.entry t = t :=
  (entry_run_one (MldsaHHashCore.run528Idx_eq (program := program)) ht).trans (Nat.zero_add t)

theorem run560Idx_entry {t : ℕ} (ht : t < 560) : N.run560Idx.entry t = t :=
  (entry_run_one (MldsaHHashCore.run560Idx_eq (program := program)) ht).trans (Nat.zero_add t)

theorem keccakRateIdx_entry {t : ℕ} (ht : t < 1088) : N.keccakRateIdx.entry t = t :=
  (entry_run_one (MldsaHHashCore.keccakRateIdx_eq (program := program)) ht).trans (Nat.zero_add t)

theorem keccakStateIdx_entry {t : ℕ} (ht : t < 1600) : N.keccakStateIdx.entry t = t :=
  (entry_run_one (MldsaHHashCore.keccakStateIdx_eq (program := program)) ht).trans (Nat.zero_add t)

theorem w1RunIdx_entry {t : ℕ} (ht : t < 6144) : N.w1RunIdx.entry t = t :=
  (entry_run_one (MldsaHHashCore.w1RunIdx_eq (program := program)) ht).trans (Nat.zero_add t)

theorem cTildeMessageIdx_entry {t : ℕ} (ht : t < 6656) : N.cTildeMessageIdx.entry t = t :=
  (entry_run_one (MldsaHHashCore.cTildeMessageIdx_eq (program := program)) ht).trans (Nat.zero_add
      t)

theorem cTildePaddedIdx_entry {t : ℕ} (ht : t < 7616) : N.cTildePaddedIdx.entry t = t :=
  (entry_run_one (MldsaHHashCore.cTildePaddedIdx_eq (program := program)) ht).trans (Nat.zero_add t)

theorem MldsaHHashCore.run256Idx_entry {t : ℕ} (ht : t < 256) : N.run256Idx.entry t = t :=
  (entry_run_one (MldsaHHashCore.run256Idx_eq (program := program)) ht).trans (Nat.zero_add t)


/-- A constant of `H` that is all zeros reads `0`. -/
theorem evalE_zeroConst (e : program.Env interp) {v n : ℕ} (hc : program.isConstant v = true)
    (hf : program.valueField v = 1) (he : program.constEntries v = List.replicate n 0) (j : ℕ) :
    program.evalE (program.reader e) 1 (.leaf v) j = 0 := by
  rw [evalE_constH e hc hf, he, getD_replicate_zero]
  exact HField.decode_zero

/-- A constant of `H` of `0`/`1` entries reads them. -/
theorem evalE_bitConst (e : program.Env interp) {v n : ℕ} (hc : program.isConstant v = true)
    (hf : program.valueField v = 1) {c : Fin n → Prop} [DecidablePred c]
    (he : program.constEntries v = List.ofFn (fun r => if c r then 1 else 0)) {j : ℕ}
    (hj : j < n) :
    program.evalE (program.reader e) 1 (.leaf v) j = if c ⟨j, hj⟩ then 1 else 0 := by
  rw [evalE_constH e hc hf, he, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; exact hj),
    List.getElem_ofFn]
  exact decode_bitH _

/-- **`c̃'`'s padded input** (`cTildeInput`): `μ`'s `512` bits, `w1`'s `6144`, the padding's `960`.
    -/
theorem evalE_cTildeInput (e : program.Env interp) {j : ℕ} (hj : j < 7616) :
    program.evalE (program.reader e) 1 (.ref N.cTildeInput) j =
      if j < 512 then program.evalE (program.reader e) 1 (.leaf N.muOut) j
      else if j < 6656 then program.evalE (program.reader e) 1 (.leaf N.w1) (j - 512)
      else if j - 6656 < 5 ∨ j - 6656 = 959 then 1 else 0 := by
  obtain ⟨hlen, s13, -, -, -, -, -, s39, -, -, -, -, -, -, -, -, e41, -, hc⟩ :=
      (MldsaHHashCore.hash_sizes (program := program))
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (hlen _ (by simp)),
      (MldsaHHashCore.hash_exprs (program := program)).1, RealizedProgram.evalE_reindex,
    cTildePaddedIdx_entry hj, RealizedProgram.evalE_concat, RealizedProgram.exprLen_reindex, s39]
  by_cases h1 : j < 6656
  · rw [if_pos h1, RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex,
      cTildeMessageIdx_entry h1, cTildeMessageIdx_entry h1,
      RealizedProgram.evalE_concat, RealizedProgram.exprLen_reindex, s13]
    by_cases h2 : j < 512
    · rw [if_pos h2, if_pos h2, RealizedProgram.evalE_reindex, run512Idx_entry h2]
    · rw [if_neg h2, if_neg h2, if_pos h1, RealizedProgram.evalE_reindex, w1RunIdx_entry (by omega)]
  · rw [if_neg h1, if_neg (by omega), if_neg h1,
      evalE_bitConst e (hc N.cTildeInputPad (by simp)).1 (hc N.cTildeInputPad (by simp)).2 e41
          (by omega)]

/-- **`c̃'`'s first absorbed state** (`cTildeAbsorbed0`): block `0` of the padded input, then zeros.
    -/
theorem evalE_cTildeAbsorbed0 (e : program.Env interp) {j : ℕ} (hj : j < 1600) :
    program.evalE (program.reader e) 1 (.ref N.cTildeAbsorbed0) j =
      if j < 1088 then program.evalE (program.reader e) 1 (.ref N.cTildeInput) j else 0 := by
  obtain ⟨hlen, -, -, -, s16, -, -, -, -, -, -, -, -, -, -, e10, -, -, hc⟩ :=
      (MldsaHHashCore.hash_sizes (program := program))
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (hlen _ (by simp)),
      (MldsaHHashCore.hash_exprs (program := program)).2.1, RealizedProgram.evalE_reindex,
    RealizedProgram.evalE_reindex, keccakStateIdx_entry hj, keccakStateIdx_entry hj,
        RealizedProgram.evalE_concat,
    RealizedProgram.exprLen_reindex, s16]
  split_ifs with h
  · rw [RealizedProgram.evalE_reindex, keccakRateIdx_entry h]
  · exact evalE_zeroConst e (hc N.zeros512 (by simp)).1 (hc N.zeros512 (by simp)).2 e10 _

/-- **`c̃'`'s later absorbed states** (permutations `2 … 7`): the previous output plus block
`p − 1` of the padded input. -/
theorem evalE_blk (e : program.Env interp) {p : Fin 10} (h2 : 2 ≤ (p : ℕ)) (h7 : (p : ℕ) ≤ 7)
    {j : ℕ} (hj : j < 1600) :
    program.evalE (program.reader e) 1 (.ref (N.roundInput p)) j =
      program.evalE (program.reader e) 1 (.leaf (N.outVal (p - 1) 23)) j +
        if j < 1088 then program.evalE (program.reader e) 1 (.ref N.cTildeInput) (1088 * (p - 1) +
            j)
        else 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, e10, -, -, hc⟩ := (MldsaHHashCore.hash_sizes
      (program := program))
  obtain ⟨hex, hb⟩ := (MldsaHHashCore.expr_blk (program := program)) p h2 h7
  have hl : N.roundInput p < program.exprs.length :=
    RealizedProgram.expr_lt_of_ne_default (by rw [hex]; intro h; cases h)
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ hl, hex, RealizedProgram.evalE_reindex,
      keccakStateIdx_entry hj,
    RealizedProgram.evalE_add, RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex,
        keccakStateIdx_entry hj,
    RealizedProgram.evalE_concat, RealizedProgram.exprLen_reindex, hb, RealizedProgram.IndexMap.size_single]
  split_ifs with h
  · rw [RealizedProgram.evalE_reindex, RealizedProgram.IndexMap.entry_step_one h]
  · rw [evalE_zeroConst e (hc N.zeros512 (by simp)).1 (hc N.zeros512 (by simp)).2 e10]

/-- **The stream's absorbed state** (`sibAbsorbed`): `c̃'`'s `256` bits, the padding's `832`, then
zeros. -/
theorem evalE_sibAbsorbed (e : program.Env interp) {j : ℕ} (hj : j < 1600) :
    program.evalE (program.reader e) 1 (.ref N.sibAbsorbed) j =
      if j < 1088 then
        (if j < 256 then program.evalE (program.reader e) 1 (.leaf N.cTildeOut) j
        else if j - 256 < 5 ∨ j - 256 = 831 then 1 else 0)
      else 0 := by
  obtain ⟨hlen, -, -, -, s16, -, -, -, -, s47, -, -, -, -, -, e10, -, e42, hc⟩ :=
      (MldsaHHashCore.hash_sizes (program := program))
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (hlen _ (by simp)),
      (MldsaHHashCore.hash_exprs (program := program)).2.2.1, RealizedProgram.evalE_reindex,
    RealizedProgram.evalE_reindex, keccakStateIdx_entry hj, keccakStateIdx_entry hj,
        RealizedProgram.evalE_concat,
    RealizedProgram.exprLen_reindex, s16]
  by_cases h : j < 1088
  · rw [if_pos h, if_pos h, RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex,
      keccakRateIdx_entry h, keccakRateIdx_entry h,
      RealizedProgram.evalE_concat, RealizedProgram.exprLen_reindex, s47]
    by_cases h' : j < 256
    · rw [if_pos h', if_pos h', RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex,
        MldsaHHashCore.run256Idx_entry h',
        MldsaHHashCore.run256Idx_entry h']
    · rw [if_neg h', if_neg h',
        evalE_bitConst e (hc N.sibInputPad (by simp)).1 (hc N.sibInputPad (by simp)).2 e42
            (by omega)]
  · rw [if_neg h, if_neg h, evalE_zeroConst e (hc N.zeros512 (by simp)).1 (hc N.zeros512
      (by simp)).2 e10]

/-- **The stream's squeeze reads the absorb's output** (`sibSqueezeInput`). -/
theorem evalE_sibSqueezeInput (e : program.Env interp) {j : ℕ} (hj : j < 1600) :
    program.evalE (program.reader e) 1 (.ref N.sibSqueezeInput) j =
      program.evalE (program.reader e) 1 (.leaf N.sibR23Value) j := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ ((MldsaHHashCore.hash_sizes (program :=
      program)).1 _ (by simp)), (MldsaHHashCore.hash_exprs (program := program)).2.2.2,
    RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex, keccakStateIdx_entry hj,
        keccakStateIdx_entry hj]

/-! ## `c̃'`'s call -/

theorem evalE_leaf_congr {rd : program.Valuation interp} {v a b : ℕ} (h : a = b) :
    program.evalE rd 1 (.leaf v) a = program.evalE rd 1 (.leaf v) b := h ▸ rfl

/-- The bits of `0x1F`. -/
theorem constBit_1F {K : Type*} [Field K] {b : ℕ} (hb : b < 8) :
    constBit (K := K) 0x1F b = if b < 5 then 1 else 0 := by
  interval_cases b <;> simp [constBit]

/-- The bits of `0x80`. -/
theorem constBit_80 {K : Type*} [Field K] {b : ℕ} (hb : b < 8) :
    constBit (K := K) 0x80 b = if b = 7 then 1 else 0 := by
  interval_cases b <;> simp [constBit]

theorem leaf_bool (e : program.Env interp) {v w : ℕ} {sel : RealizedProgram.IndexMap}
    (hk : (program.value v).kind = .bits w sel) (i : ℕ) :
    program.evalE (program.reader e) 1 (.leaf v) i = 0 ∨
      program.evalE (program.reader e) 1 (.leaf v) i = 1 := by
  rw [RealizedProgram.evalE_leaf]
  exact RealizedProgram.castElt_bool (RealizedProgram.reader_bool_of_bits e hk i)

/-- **`c̃'`'s input bytes**: `μ`'s `64` bytes, then `w1Encode(w1)`'s `768`. -/
def ctInput (e : program.Env interp) : Fin (64 + 768) → BitWires (interp 1).K 8 :=
  fun i u => if h : (i : ℕ) < 64 then muBits (program.reader e) ⟨8 * i + u, by omega⟩
    else w1HBits (program.reader e) ⟨8 * (i - 64) + u, by omega⟩

theorem inputBytes_ct (e : program.Env interp) :
    Shake256.inputBytes (ctInput e) =
      Shake256.inputBytes (Falcon512.HashCircuit.byteWires (muBits (program.reader e))) ++
        Shake256.inputBytes (Falcon512.HashCircuit.byteWires (w1HBits (program.reader e))) := by
  unfold Shake256.inputBytes
  rw [List.ofFn_add]
  refine congrArg₂ (· ++ ·) (List.ofFn_inj.2 (funext fun i => ?_))
    (List.ofFn_inj.2 (funext fun i => ?_))
  · refine congrArg natOfBits (funext fun u => ?_)
    simp only [ctInput, Falcon512.HashCircuit.byteWires, Fin.coe_castLE, Fin.val_castAdd, muBits, w1HBits]
    split_ifs
    · exact evalE_leaf_congr rfl
    · omega
  · refine congrArg natOfBits (funext fun u => ?_)
    simp only [ctInput, Falcon512.HashCircuit.byteWires, Fin.val_natAdd, Fin.coe_castLE, muBits, w1HBits]
    split_ifs
    · omega
    · exact evalE_leaf_congr (by omega)

theorem absorbBlocks_ct : Shake256.absorbBlocks Shake256.SpongeSpec.shake256 (64 + 768) = 7 := rfl

theorem numBlocks_ct : Shake256.numBlocks Shake256.SpongeSpec.shake256 (64 + 768) 32 = 7 := rfl

/-- **`c̃'`'s padded block `k`** is block `k` of `cTildeInput`. -/
theorem paddedByte_ct (e : program.Env interp) {k : ℕ} (hk : k < 7)
    (i : Fin Shake256.SpongeSpec.shake256.rate) (b : Fin 8) :
    Shake256.paddedByte Shake256.SpongeSpec.shake256 (ctInput e) k i b =
      program.evalE (program.reader e) 1 (.ref N.cTildeInput) (1088 * k + (8 * i + b)) := by
  have hi : (i : ℕ) < 136 := i.isLt
  have hb := b.isLt
  rw [paddedByte_bit, absorbBlocks_ct, evalE_cTildeInput e (by omega)]
  simp only [ctInput, muBits, w1HBits, constBit_1F hb, constBit_80 hb]
  split_ifs <;> (try simp only [add_zero, zero_add]) <;> first
    | omega
    | exact evalE_leaf_congr (by omega)

/-- **`c̃'`'s output states**: permutation `k + 1`'s last round output. -/
def ctFin (e : program.Env interp) (k : ℕ) : State (interp 1).K :=
  RealizedProgram.stateOf (program.evalE (program.reader e) 1 (.leaf (N.outVal (k + 1) 23)))

/-- **`c̃'`'s permutation `k + 1` reads block `k` of the padded input** xored into the previous
output (the zero state for `k = 0`). -/
theorem absorbed_ct (e : program.Env interp) {k : ℕ} (hk : k < 7) :
    permStates e ⟨k + 1, by omega⟩ 0 = Shake256.xorinBlock Shake256.SpongeSpec.shake256
      (Shake256.priorOf (n := 7) (fun j => ctFin e j) k)
      (Shake256.paddedByte Shake256.SpongeSpec.shake256 (ctInput e) k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [show Shake256.priorOf (n := 7) (fun j => ctFin e j) 0 = RealizedProgram.stateOf (fun _ => 0) from rfl,
      xorinBlock_stateOf _ (fun j => program.evalE (program.reader e) 1 (.ref N.cTildeInput) (1088 *
          0 + j))
        _ (fun i b => (paddedByte_ct e hk i b).trans rfl), permStates_zero]
    refine stateOf_congr fun j hj => ?_
    rw [show N.roundInput ⟨0 + 1, by omega⟩ = N.cTildeAbsorbed0 from N.roundInput_cTilde0,
        evalE_cTildeAbsorbed0 e hj]
    split_ifs
    · rw [zero_add, Nat.mul_zero, Nat.zero_add]
    · rfl
  · have hp : Shake256.priorOf (n := 7) (fun j => ctFin e j) k = ctFin e (k - 1) := by
      unfold Shake256.priorOf
      rw [dif_pos ⟨hk0, by omega⟩]
    rw [hp, ctFin, xorinBlock_stateOf _
        (fun j => program.evalE (program.reader e) 1 (.ref N.cTildeInput) (1088 * k + j)) _
        (fun i b => (paddedByte_ct e hk i b).trans rfl), permStates_zero]
    refine stateOf_congr fun j hj => ?_
    rw [evalE_blk e (p := ⟨k + 1, by omega⟩) (by simp; omega) (by simp; omega) hj]
    simp only [show k - 1 + 1 = k by omega, show k + 1 - 1 = k by omega]
    split_ifs
    · rfl
    · exact add_zero _

theorem ctInput_bool (e : program.Env interp) (i : Fin (64 + 768)) : AllBool (ctInput e i) :=
  fun u => by
    simp only [ctInput]
    split_ifs
    · exact leaf_bool e (MldsaHHashCore.bit_kinds (program := program)).1 _
    · exact leaf_bool e (MldsaHHashCore.bit_kinds (program := program)).2 _

/-- **`c̃'`'s hash soundness** (`Shake256.squeezeOut_sound` at the seven absorbs). -/
theorem ctOut_sound {e : program.Env interp} (hs : HSatCore e) (o : Fin 32) :
    natOfBits (Shake256.squeezeOut (sp := Shake256.SpongeSpec.shake256) (len := 64 + 768)
        (fun k => ctFin e k) o) =
      xofFin Shake256.SpongeSpec.shake256.xof (Shake256.inputBytes (ctInput e)) 32 o := by
  refine Shake256.squeezeOut_sound (ctInput_bool e) (fun j h => ?_) o
  have hj : (j : ℕ) < 7 := lt_of_lt_of_eq j.isLt numBlocks_ct
  have hin : Shake256.inputOf Shake256.SpongeSpec.shake256 (ctInput e)
      (n := Shake256.numBlocks Shake256.SpongeSpec.shake256 (64 + 768) 32)
      (fun k => ctFin e k) j = permStates e ⟨j + 1, by omega⟩ 0 := by
    unfold Shake256.inputOf
    rw [absorbBlocks_ct, if_pos hj, absorbed_ct e hj]
    rfl
  rw [hin] at h
  have hf : ctFin e j = permStates e ⟨j + 1, by omega⟩ (Fin.last 24) := by
    rw [permStates_last]
    rfl
  change Shake256.Encodes (ctFin e j) _
  rw [hf]
  exact (permRelation_core hs _ (by simp)).encodes h

/-- **`c̃'`'s output is `h2c.c_tilde.out`.** -/
theorem ctOut_eq (e : program.Env interp) (o : Fin 32) :
    Shake256.squeezeOut (sp := Shake256.SpongeSpec.shake256) (len := 64 + 768)
        (fun k => ctFin e k) o = Falcon512.HashCircuit.byteWires (cTildeBits (program.reader e)) o := by
  funext j
  have ho := o.isLt
  have hj := j.isLt
  rw [squeezeOut_stateOf (fin := ctFin e)
    (fun k i => program.evalE (program.reader e) 1 (.leaf (N.outVal (k + 1) 23)) i)
    (fun _ => rfl) o j (by rw [numBlocks_ct, absorbBlocks_ct]; omega)]
  rw [absorbBlocks_ct, Nat.mod_eq_of_lt (by omega), show 7 - 1 + (o : ℕ) / 136 + 1 = 7 by omega,
    MldsaHHashCore.cTildeR167Value_outVal, ← evalE_cTildeOut e (by omega)]
  rfl

/-- **The SHAKE256 call of `c̃'`** (`SpongeView`): `μ ‖ w1`, the output read off the seventh
absorb. -/
def cTildeSponge : HSpongeCore program F0 FH 32 where
  len _ := 64 + 768
  input := ctInput
  out e := Shake256.squeezeOut (sp := Shake256.SpongeSpec.shake256) (len := 64 + 768)
    fun k => ctFin e k
  sound _ hs o := ctOut_sound hs o

/-! ## The SampleInBall stream's call -/

/-- `c̃'`'s output view's kind. -/
theorem cTildeOut_kind : (program.value N.cTildeOut).kind = .bits N.cTildeR167ValueWords
    N.cTildeOutViewIdx :=
  (MldsaHHashCore.view_kinds (program := program)).1

theorem absorbBlocks_sib : Shake256.absorbBlocks Shake256.SpongeSpec.shake256 32 = 1 := rfl

theorem numBlocks_sib : Shake256.numBlocks Shake256.SpongeSpec.shake256 32 272 = 2 := rfl

/-- **The stream's padded block** is `sibAbsorbed`. -/
theorem paddedByte_sib (e : program.Env interp) (i : Fin Shake256.SpongeSpec.shake256.rate)
    (b : Fin 8) :
    Shake256.paddedByte Shake256.SpongeSpec.shake256
        (Falcon512.HashCircuit.byteWires (cTildeBits (program.reader e))) 0 i b =
      program.evalE (program.reader e) 1 (.ref N.sibAbsorbed) (8 * i + b) := by
  have hi : (i : ℕ) < 136 := i.isLt
  have hb := b.isLt
  rw [paddedByte_bit, absorbBlocks_sib, evalE_sibAbsorbed e (by omega)]
  simp only [Falcon512.HashCircuit.byteWires, cTildeBits, constBit_1F hb, constBit_80 hb, and_true]
  split_ifs <;> (try simp only [add_zero, zero_add]) <;> first
    | omega
    | exact evalE_leaf_congr (by omega)

/-- **The stream's output states**: permutation `8 + k`'s last round output. -/
def sbFin (e : program.Env interp) (k : ℕ) : State (interp 1).K :=
  RealizedProgram.stateOf (program.evalE (program.reader e) 1 (.leaf (N.outVal (8 + k) 23)))

theorem absorbed_sib (e : program.Env interp) :
    permStates e 8 0 = Shake256.xorinBlock Shake256.SpongeSpec.shake256 (fun _ _ _ => 0)
      (Shake256.paddedByte Shake256.SpongeSpec.shake256
        (Falcon512.HashCircuit.byteWires (cTildeBits (program.reader e))) 0) := by
  rw [show (fun _ _ _ => (0 : (interp 1).K)) = RealizedProgram.stateOf (fun _ => 0) from rfl,
    xorinBlock_stateOf _ (fun j => program.evalE (program.reader e) 1 (.ref N.sibAbsorbed) j) _
      (paddedByte_sib e), permStates_zero]
  refine stateOf_congr fun j hj => ?_
  rw [N.roundInput_sib]
  split_ifs with h
  · exact (zero_add _).symm
  · rw [evalE_sibAbsorbed e hj, if_neg h]

/-- **The stream's hash soundness** (`Shake256.squeezeOut_sound` at the absorb and the
squeeze). -/
theorem sbOut_sound {e : program.Env interp} (hs : HSatCore e) (o : Fin 272) :
    natOfBits (Shake256.squeezeOut (sp := Shake256.SpongeSpec.shake256) (len := 32)
        (fun k => sbFin e k) o) =
      xofFin Shake256.SpongeSpec.shake256.xof
        (Shake256.inputBytes (Falcon512.HashCircuit.byteWires (cTildeBits (program.reader e)))) 272 o := by
  refine Shake256.squeezeOut_sound
    (Falcon512.HashCircuit.byteWires_allBool fun t => leaf_bool e (cTildeOut_kind (program :=
        program)) _) (fun j h => ?_) o
  have hj : (j : ℕ) < 2 := lt_of_lt_of_eq j.isLt numBlocks_sib
  have key : ∀ m : ℕ, (hm : m < 2) →
      Shake256.inputOf Shake256.SpongeSpec.shake256
        (Falcon512.HashCircuit.byteWires (cTildeBits (program.reader e)))
        (n := Shake256.numBlocks Shake256.SpongeSpec.shake256 32 272)
        (fun k => sbFin e k) m = permStates e ⟨8 + m, by omega⟩ 0 ∧
      sbFin e m = permStates e ⟨8 + m, by omega⟩ (Fin.last 24) := by
    intro m hm
    refine ⟨?_, by rw [permStates_last]; rfl⟩
    unfold Shake256.inputOf Shake256.priorOf
    rw [absorbBlocks_sib]
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl
    · rw [if_pos (by norm_num), dif_neg (by omega)]
      exact (absorbed_sib e).symm
    · rw [if_neg (by norm_num), dif_pos ⟨by norm_num, by rw [numBlocks_sib]; norm_num⟩,
        permStates_zero]
      refine stateOf_congr fun i hi => ?_
      rw [show N.roundInput ⟨8 + 1, by omega⟩ = N.sibSqueezeInput from N.roundInput_sibSqueeze,
          evalE_sibSqueezeInput e hi, ← MldsaHHashCore.sibR23Value_outVal]
      rfl
  obtain ⟨hin, hf⟩ := key j hj
  change Shake256.Encodes (sbFin e j) _
  rw [hf]
  change Shake256.Encodes (Shake256.inputOf Shake256.SpongeSpec.shake256
    (Falcon512.HashCircuit.byteWires (cTildeBits (program.reader e)))
    (n := Shake256.numBlocks Shake256.SpongeSpec.shake256 32 272)
    (fun k => sbFin e k) j) _ at h
  rw [hin] at h
  exact (permRelation_core hs _ (by simp)).encodes h

/-- **The stream's output is `h2c.sib.out`.** -/
theorem sbOut_eq (e : program.Env interp) (o : Fin 272) :
    natOfBits (Shake256.squeezeOut (sp := Shake256.SpongeSpec.shake256) (len := 32)
        (fun k => sbFin e k) o) = sibStream (program.reader e) o := by
  refine congrArg natOfBits (funext fun j => ?_)
  have ho := o.isLt
  have hj := j.isLt
  rw [squeezeOut_stateOf (fin := sbFin e)
    (fun k i => program.evalE (program.reader e) 1 (.leaf (N.outVal (8 + k) 23)) i)
    (fun _ => rfl) o j (by rw [numBlocks_sib, absorbBlocks_sib]; omega), absorbBlocks_sib]
  show _ = sibBits (program.reader e) ⟨8 * o + j, by omega⟩
  unfold sibBits
  rcases Nat.lt_or_ge (o : ℕ) 136 with h1 | h1
  · rw [if_pos (by simp; omega), show 1 - 1 + (o : ℕ) / 136 = 0 by omega,
      show N.outVal (8 + 0) 23 = N.sibR23Value from MldsaHHashCore.sibR23Value_outVal,
          Nat.mod_eq_of_lt h1, ← evalE_sibOutP0 e (by omega)]
  · rw [if_neg (by simp; omega), show 1 - 1 + (o : ℕ) / 136 = 1 by omega,
      show N.outVal (8 + 1) 23 = N.sibR47Value from MldsaHHashCore.sibR47Value_outVal, ←
          evalE_sibOutP1 e (by omega)]
    exact evalE_leaf_congr (by simp only; omega)

/-- **The SHAKE256 call of the SampleInBall stream** (`SpongeView`): `c̃'`, the output read off
the absorb and the squeeze. -/
def sibSponge : HSpongeCore program F0 FH 272 where
  len _ := 32
  input e := Falcon512.HashCircuit.byteWires (cTildeBits (program.reader e))
  out e := Shake256.squeezeOut (sp := Shake256.SpongeSpec.shake256) (len := 32)
    fun k => sbFin e k
  sound _ hs o := sbOut_sound hs o

/-! ## The core hash view -/

theorem cTildeSponge_input (e : program.Env interp) :
    Shake256.inputBytes (cTildeSponge.input e) =
      Shake256.inputBytes (Falcon512.HashCircuit.byteWires (muBits (program.reader e))) ++
        Shake256.inputBytes (Falcon512.HashCircuit.byteWires (w1HBits (program.reader e))) := by
  change Shake256.inputBytes (ctInput e) = _
  exact inputBytes_ct e

theorem cTildeSponge_out (e : program.Env interp) (o : Fin 32) :
    natOfBits (cTildeSponge.out e o) =
      natOfBits (Falcon512.HashCircuit.byteWires (cTildeBits (program.reader e)) o) := by
  change natOfBits (Shake256.squeezeOut (sp := Shake256.SpongeSpec.shake256) (len := 64 + 768)
    (fun k => ctFin e k) o) = _
  rw [ctOut_eq e o]

theorem sibSponge_out (e : program.Env interp) (o : Fin 272) :
    natOfBits (sibSponge.out e o) = sibStream (program.reader e) o := by
  change natOfBits (Shake256.squeezeOut (sp := Shake256.SpongeSpec.shake256) (len := 32)
    (fun k => sbFin e k) o) = _
  exact sbOut_eq e o

theorem sibSponge_input (e : program.Env interp) :
    Shake256.inputBytes (sibSponge.input e) =
      Shake256.inputBytes (Falcon512.HashCircuit.byteWires (cTildeBits (program.reader e))) := by
  simp only [sibSponge]

/-- **The core of the hash view of `MLDSA44.Native.ROMParams`** (`HashViewCore`): the SHAKE256 calls
`cTildeSponge` and `sibSponge`, their inputs and outputs the program's readings. -/
def hashViewCore : HashViewCore program F0 FH where
  cTilde := cTildeSponge
  sib := sibSponge
  cTilde_input e _ := cTildeSponge_input e
  cTilde_out e _ o := cTildeSponge_out e o
  sib_input e _ := sibSponge_input e
  sib_out e _ o := sibSponge_out e o

end Core

section Mu

variable {program : RealizedProgram} [N : MldsaNNames program] [MldsaHHashCore program]
    [MldsaHHashMu program]
  {F0 FH : RealizedProgram.FieldInterp} [HField FH] [MldsaHConstsSelect program FH]

set_option hygiene false in
local notation "interp" => RealizedProgram.mldsaInterpOf F0 FH

/-! ## Permutation `0` and `μ`'s inputs -/

/-- **The round relations of permutation `0` hold** where `μ`'s part holds (`permRelation_of` at
`MldsaHHashMu.roundShapes`). -/
theorem permRelation_mu {e : program.Env interp} (hs : HSatMu e) : PermRelation (permStates e 0) :=
  permRelation_of (p := 0) MldsaHHashMu.roundShapes_mu MldsaHHashMu.round_facts_mu
    fun t => hs.preds _ (MldsaHHashMu.muRoundPreds_mu t).1 (MldsaHHashMu.muRoundPreds_mu t).2

/-- **Every permutation's round relations hold** where domain `H`'s part holds (`permRelation_core`,
`permRelation_mu`). -/
theorem permRelation [MldsaNNamesFacts program] {e : program.Env interp} (hs : HSat e) (p : Fin 10)
    :
    PermRelation (permStates e p) := by
  by_cases hp : (p : ℕ) = 0
  · obtain rfl : p = 0 := Fin.ext hp
    exact permRelation_mu hs.mu
  · exact permRelation_core hs.core p hp

/-- **`μ`'s buffer** (`muBuffer`): `tr`'s `512` bits, two zero bytes, the message part's `560`. -/
theorem evalE_muBuffer (e : program.Env interp) {j : ℕ} (hj : j < 1088) :
    program.evalE (program.reader e) 1 (.ref N.muBuffer) j =
      if j < 512 then program.evalE (program.reader e) 1 (.leaf N.tr) j
      else if j < 528 then 0 else program.evalE (program.reader e) 1 (.leaf N.msg) (j - 528) := by
  obtain ⟨-, s13, s14, -, -, -, -, -, -, -, s9, -, -, -, e9, -, -, -, hc⟩ :=
      (MldsaHHashCore.hash_sizes (program := program))
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (MldsaHHashMu.muExprs_lt _ (by simp)),
      (MldsaHHashMu.mu_exprs (program := program)).1, RealizedProgram.evalE_reindex,
    keccakRateIdx_entry hj, RealizedProgram.evalE_concat, RealizedProgram.exprLen_reindex, s14]
  by_cases h1 : j < 528
  · rw [if_pos h1, RealizedProgram.evalE_reindex, run528Idx_entry h1, RealizedProgram.evalE_concat,
      RealizedProgram.exprLen_reindex, s13]
    by_cases h2 : j < 512
    · rw [if_pos h2, if_pos h2, RealizedProgram.evalE_reindex, run512Idx_entry h2]
    · rw [if_neg h2, if_neg h2, if_pos h1,
        evalE_zeroConst e (hc N.muPadZeros16 (by simp)).1 (hc N.muPadZeros16 (by simp)).2 e9]
  · rw [if_neg h1, if_neg (by omega), if_neg h1, RealizedProgram.evalE_reindex, run560Idx_entry
      (by omega)]

/-- **`μ`'s absorbed state** (`muAbsorbed`): the buffer, then the capacity's zeros. -/
theorem evalE_muAbsorbed (e : program.Env interp) {j : ℕ} (hj : j < 1600) :
    program.evalE (program.reader e) 1 (.ref N.muAbsorbed) j =
      if j < 1088 then program.evalE (program.reader e) 1 (.ref N.muBuffer) j else 0 := by
  obtain ⟨-, -, -, -, s16, -, -, -, -, -, -, -, -, -, -, e10, -, -, hc⟩ :=
      (MldsaHHashCore.hash_sizes (program := program))
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (MldsaHHashMu.muExprs_lt _ (by simp)),
      (MldsaHHashMu.mu_exprs (program := program)).2, RealizedProgram.evalE_reindex,
    RealizedProgram.evalE_reindex, keccakStateIdx_entry hj, keccakStateIdx_entry hj,
        RealizedProgram.evalE_concat,
    RealizedProgram.exprLen_reindex, s16]
  split_ifs with h
  · rw [RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex, keccakRateIdx_entry h,
      keccakRateIdx_entry h]
  · exact evalE_zeroConst e (hc N.zeros512 (by simp)).1 (hc N.zeros512 (by simp)).2 e10 _

/-! ## `μ`'s padding -/

theorem flagsShiftIdx_entry {i : ℕ} (hi : i < 135) : N.flagsShiftIdx.entry i = i + 1 :=
  (entry_run_one (MldsaHHashMu.flagsShiftIdx_eq (program := program)) hi).trans (Nat.add_comm 1 i)
theorem flagsIdx_entry {i : ℕ} (hi : i < 135) : N.flagsIdx.entry i = i :=
  (entry_run_one (MldsaHHashMu.flagsIdx_eq (program := program)) hi).trans (Nat.zero_add i)
theorem muPadZeros135Idx_entry {i : ℕ} (hi : i < 135) : N.muPadZeros135Idx.entry i = 0 :=
  entry_run_zero (MldsaHHashMu.muPadZeros135Idx_eq (program := program)) hi
theorem run136Idx_entry {i : ℕ} (hi : i < 136) : N.run136Idx.entry i = i :=
  (entry_run_one (MldsaHHashMu.run136Idx_eq (program := program)) hi).trans (Nat.zero_add i)
theorem byteConstZeroIdx_entry {i : ℕ} (hi : i < 136) : N.byteConstZeroIdx.entry i = 0 :=
  entry_run_zero (MldsaHHashMu.byteConstZeroIdx_eq (program := program)) hi
theorem zeros512Idx_entry {i : ℕ} (hi : i < 512) : N.zeros512Idx.entry i = 0 :=
  entry_run_zero (MldsaHHashMu.zeros512Idx_eq (program := program)) hi
theorem byteBitRepIdx_entry {i u : ℕ} (hi : i < 136) (hu : u < 8) : N.byteBitRepIdx.entry (8 * i +
    u) = u := by
  rw [MldsaHHashMu.byteBitRepIdx_eq]
  rw [RealizedProgram.IndexMap.entry_rep (c := 8) (fun j => by simp [RealizedProgram.IndexMap.size, RealizedProgram.IdxSeg.shift]) hi hu]
  simp [RealizedProgram.IndexMap.entry, RealizedProgram.IdxSeg.shift, hu]

/-- A constant of `H` given by its entry list reads its entries. -/
theorem evalE_listConst (e : program.Env interp) {v : ℕ} {l : List ℕ}
    (hc : program.isConstant v = true) (hf : program.valueField v = 1)
    (he : program.constEntries v = l) (j : ℕ) :
    program.evalE (program.reader e) 1 (.leaf v) j = (interp 1).decode (l.getD j 0) := by
  rw [evalE_constH e hc hf, he]

/-- **In-message flag `i`** (`msgInMessage`). -/
def flag (e : program.Env interp) (i : ℕ) : (interp 1).K :=
  program.evalE (program.reader e) 1 (.leaf N.msgInMessage) i

/-- A bit-typed value of `μ`'s part (by its node) is `0` or `1` where `μ`'s part holds. -/
theorem bool_of_bitTyped {e : program.Env interp} (hs : HSatMu e) {v : RealizedProgram.ValueId} (hv
    : v ∈ N.hTypedMuValues)
    (hty : (program.value v).type = .bit) {i : ℕ} (hi : i < (program.value v).size) :
    program.evalE (program.reader e) 1 (.leaf v) i = 0 ∨
      program.evalE (program.reader e) 1 (.leaf v) i = 1 := by
  have h := hs.types v hv i hi
  rw [hty] at h
  exact RealizedProgram.castElt_bool h

theorem flag_bool {e : program.Env interp} (hs : HSatMu e) {i : ℕ} (hi : i < 136) :
    flag e i = 0 ∨ flag e i = 1 :=
  bool_of_bitTyped hs MldsaHHashMu.msgInMessage_typed (MldsaHHashMu.pad_facts (program :=
      program)).1.2.2.2 (by rw [(MldsaHHashMu.pad_facts (program := program)).2.2.1]; exact hi)

/-- In characteristic two, `a + b = 0` is `a = b`. -/
theorem eq_of_add_eq_zeroH {a b : (interp 1).K} (h : a + b = 0) : a = b :=
  (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq b)

/-- The `i`-th predicate of `μ`'s padding holds where the source program holds. -/
theorem pad_holds {e : program.Env interp} (hs : HSatMu e) {q : RealizedProgram.PredId}
    (hq : q ∈ [N.muPadMonotonePred, N.muPadMaxPred, N.muPadMinPred, N.muPadSuffixPred,
        N.muPadZerosPred, N.muPadOutputPred]) : program.HoldsWith (program.reader e)
        (program.predicate q).body :=
  hs.preds q (MldsaHHashMu.muPadPreds_mu (program := program) q hq).1
    (MldsaHHashMu.muPadPreds_mu (program := program) q hq).2

theorem constPad (v : RealizedProgram.ConstId) (hv : v ∈ [N.constOneH, N.muPadMonotoneZeros,
    N.zeroH, N.muPadSuffix, N.muPadZeros136, N.muPadFinalBit]) :
    program.isConstant v = true ∧ program.valueField v = 1 :=
  (MldsaHHashMu.pad_facts (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 v
      hv

/-- **`h2c.mu.padding.monotone`**: a set flag's predecessor is set. -/
theorem flag_mono {e : program.Env interp} (hs : HSatMu e) {i : ℕ} (hi : i < 135)
    (h : flag e (i + 1) = 1) : flag e i = 1 := by
  have hh := pad_holds hs (q := N.muPadMonotonePred) (by simp)
  obtain ⟨_, hpad_muPadMonotonePred⟩ := (MldsaHHashMu.pad_exprs (program := program)).1
  rw [hpad_muPadMonotonePred] at hh
  have := hh i
      (by
      rw [RealizedProgram.exprLen_mul, RealizedProgram.exprLen_reindex, (MldsaHHashMu.pad_facts
        (program := program)).2.2.2.2.2.1]; exact hi)
  rw [RealizedProgram.evalWith_eq_iff MldsaHCross.domainH_field] at this
  rw [evalE_zeroConst e (constPad N.muPadMonotoneZeros (by simp)).1 (constPad N.muPadMonotoneZeros
      (by simp)).2
      (MldsaHHashMu.pad_facts (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    RealizedProgram.evalE_mul, RealizedProgram.evalE_add, RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex,
    RealizedProgram.evalE_reindex, flagsShiftIdx_entry hi, flagsIdx_entry hi, muPadZeros135Idx_entry
        hi, evalE_constOneH e] at this
  change flag e (i + 1) * (flag e i + 1) = 0 at this
  rw [h, one_mul] at this
  exact eq_of_add_eq_zeroH this

/-- **`h2c.mu.padding.min`**: flag `65` (`tr ‖ 0x00 ‖ 0x00`'s last byte) is set. -/
theorem flag_65 {e : program.Env interp} (hs : HSatMu e) : flag e 65 = 1 := by
  have hh := pad_holds hs (q := N.muPadMinPred) (by simp)
  obtain ⟨_, hpad_muPadMinPred⟩ := (MldsaHHashMu.pad_exprs (program := program)).2.2.1
  rw [hpad_muPadMinPred] at hh
  have := hh 0
      (by
      rw [RealizedProgram.exprLen_add, RealizedProgram.exprLen_reindex, (MldsaHHashMu.pad_facts
        (program := program)).2.2.2.2.2.2.2.1]; norm_num)
  rw [RealizedProgram.evalWith_eq_iff MldsaHCross.domainH_field] at this
  rw [evalE_listConst e (constPad N.zeroH (by simp)).1 (constPad N.zeroH (by simp)).2
      (MldsaHHashMu.pad_facts (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          RealizedProgram.evalE_add, RealizedProgram.evalE_reindex,
    (MldsaHHashMu.pad_facts (program := program)).2.2.2.2.2.2.2.2.2.2.2.1, evalE_constOneH e] at this
  exact eq_of_add_eq_zeroH ((this.trans HField.decode_zero))

/-- **`h2c.mu.padding.max`**: flag `98` (past the maximum message) is clear. -/
theorem flag_98 {e : program.Env interp} (hs : HSatMu e) : flag e 98 = 0 := by
  have hh := pad_holds hs (q := N.muPadMaxPred) (by simp)
  obtain ⟨_, hpad_muPadMaxPred⟩ := (MldsaHHashMu.pad_exprs (program := program)).2.1
  rw [hpad_muPadMaxPred] at hh
  have := hh 0
      (by
      rw [RealizedProgram.exprLen_reindex, (MldsaHHashMu.pad_facts (program :=
        program)).2.2.2.2.2.2.1]; norm_num)
  rw [RealizedProgram.evalWith_eq_iff MldsaHCross.domainH_field] at this
  rw [evalE_listConst e (constPad N.zeroH (by simp)).1 (constPad N.zeroH (by simp)).2
      (MldsaHHashMu.pad_facts (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          RealizedProgram.evalE_reindex,
    (MldsaHHashMu.pad_facts (program := program)).2.2.2.2.2.2.2.2.2.2.1] at this
  exact this.trans HField.decode_zero

/-- The set flags are downward closed. -/
theorem flag_down {e : program.Env interp} (hs : HSatMu e) {i j : ℕ} (hij : i ≤ j)
    (hj : j < 136) (h : flag e j = 1) : flag e i = 1 := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ k hik ih => exact ih (by omega) (flag_mono hs (by omega) h)

/-- **The in-message flags are the prefix of length `66 + lenOf`** (`padding.monotone`, `min`,
`max`): flag `i` is set exactly below `66 + L`, `L ≤ 32` the length the flags encode. -/
theorem flag_iff {e : program.Env interp} (hs : HSatMu e) {i : ℕ} (hi : i < 136) :
    flag e i = 1 ↔ i < 66 + lenOf (program.reader e) := by
  have hex : ∃ k, k < 136 ∧ flag e k ≠ 1 := ⟨98, by norm_num, by rw [flag_98 hs]; exact zero_ne_one⟩
  classical
  set m := Nat.find hex with hm
  have hm136 : m < 136 := (Nat.find_spec hex).1
  have hmclear : flag e m ≠ 1 := (Nat.find_spec hex).2
  have hbelow : ∀ k < m, flag e k = 1 := fun k hk => by
    have := Nat.find_min hex hk
    exact not_not.1 (not_and.1 this (by omega))
  have habove : ∀ k, m ≤ k → k < 136 → flag e k ≠ 1 := fun k hk hk' h =>
    hmclear (flag_down hs hk hk' h)
  have hm98 : m ≤ 98 := Nat.find_min' hex ⟨by norm_num, by rw [flag_98 hs]; exact zero_ne_one⟩
  have hm66 : 66 ≤ m := by
    by_contra hlt
    exact hmclear (flag_down hs (by omega) (by norm_num) (flag_65 hs))
  have hcard : (Finset.univ.filter fun k : Fin 136 => flag e k = 1).card = m := by
    have hset : (Finset.univ.filter fun k : Fin 136 => flag e k = 1) =
        Finset.univ.filter fun k : Fin 136 => (k : ℕ) < m := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h
        by_contra hk
        exact habove k (by omega) k.isLt h
      · exact hbelow k
    rw [hset, Fin.card_filter_val_lt]
    omega
  have hlen : lenOf (program.reader e) = m - 66 := by
    unfold lenOf
    change min 32 ((Finset.univ.filter fun k : Fin 136 => flag e k = 1).card - 66) = _
    rw [hcard]
    omega
  rw [hlen]
  constructor
  · intro h
    by_contra hk
    exact habove i (by omega) hi h
  · intro h
    exact hbelow i (by omega)

/-- **The shifted flags** (`muPadShiftedFlags`): `1` at byte `0`, then flag `i − 1`. -/
theorem evalE_muPadShiftedFlags (e : program.Env interp) {i : ℕ} (hi : i < 136) :
    program.evalE (program.reader e) 1 (.ref N.muPadShiftedFlags) i = if i = 0 then 1 else flag e (i
        - 1) := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (MldsaHHashMu.muExprs_lt _ (by simp)),
      (MldsaHHashMu.pad_exprs (program := program)).2.2.2.2.2.2.1,
    RealizedProgram.evalE_reindex, run136Idx_entry hi, RealizedProgram.evalE_concat,
        RealizedProgram.exprLen_leaf,
    (MldsaHHashMu.pad_facts (program := program)).2.2.2.2.1]
  split_ifs with h1 h2 h2
  · rw [show i = 0 by omega]
    exact evalE_constOneH e
  · omega
  · omega
  · rw [RealizedProgram.evalE_reindex, flagsIdx_entry (by omega)]
    rfl

/-- **`μ`'s buffer byte `i`**: bits `8 i, …, 8 i + 7` of `muBuffer`. -/
def bufByte (e : program.Env interp) (i : ℕ) : BitWires (interp 1).K 8 :=
  fun u => program.evalE (program.reader e) 1 (.ref N.muBuffer) (8 * i + u)

/-- **The packed buffer byte `i`** (`muPadPackedBytes`): its bits embedded in the subfield basis. -/
theorem evalE_muPadPackedBytes (e : program.Env interp) {i : ℕ} (hi : i < 136) :
    program.evalE (program.reader e) 1 (.ref N.muPadPackedBytes) i = selF.embedBits (by decide)
        (bufByte e i) := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (MldsaHHashMu.muExprs_lt _ (by simp)),
      (MldsaHHashMu.pad_exprs (program := program)).2.2.2.2.2.2.2.1]
  refine evalE_embed8 e hi (fun t ht => keccakRateIdx_entry ht) (fun u hu => byteBitRepIdx_entry hi
      hu) fun u => ?_
  rw [RealizedProgram.evalE_reindex, keccakRateIdx_entry (by have := u.isLt; omega)]
  rfl

/-- **The selector** (`muPadSelector`): `1`, the one block of `μ`'s buffer. -/
theorem evalE_muPadSelector (e : program.Env interp) : program.evalE (program.reader e) 1 (.ref
    N.muPadSelector) 0 = 1 := by
  rw [RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (MldsaHHashMu.muExprs_lt _ (by simp)),
      (MldsaHHashMu.pad_exprs (program := program)).2.2.2.2.2.2.2.2.2.1,
    RealizedProgram.evalE_add, RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex,
    (MldsaHHashMu.pad_facts (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        (MldsaHHashMu.pad_facts (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (MldsaHHashMu.muExprs_lt _ (by simp)),
        (MldsaHHashMu.pad_exprs (program := program)).2.2.2.2.2.2.2.2.1,
    RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex, (MldsaHHashMu.pad_facts (program
        := program)).2.2.2.2.2.2.2.2.2.2.2.2.1,
    (MldsaHHashMu.pad_facts (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        RealizedProgram.evalE_concat, RealizedProgram.evalE_concat,
    RealizedProgram.exprLen_leaf, (MldsaHHashMu.pad_facts (program := program)).2.2.2.2.1, if_pos
        (by norm_num), if_neg (by norm_num),
    evalE_constOneH e, evalE_listConst e (constPad N.zeroH (by simp)).1 (constPad N.zeroH
        (by simp)).2
      (MldsaHHashMu.pad_facts (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]
  rw [show 1 - 1 = 0 from rfl]
  change 1 + (interp 1).decode 0 = 1
  rw [HField.decode_zero, add_zero]

/-- **The embedding of a constant byte's `XOR` selection**: the packing of `c < 256`. -/
theorem decode_xorSel_gf16Basis {c : ℕ} (hc : c < 256) :
    (interp 1).decode (RealizedProgram.xorSel c fun u => (program.constEntries N.gf16Basis).getD u
        0) = selF.embed c := by
  rw [RealizedProgram.decode_xorSel, SelectionField.embed_of_lt_256 _ hc]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [MldsaHConstsSelect.gf16Basis_decode u u.isLt]

/-- **A Boolean byte packed as a constant byte is that byte** (`SelectionField.embedBits_eq`,
the embedding injective below `2^16`). -/
theorem natOfBits_of_embed {bits : BitWires (interp 1).K 8} (hb : AllBool bits) {c : ℕ}
    (hc : c < 256) (h : selF.embedBits (by decide) bits = selF.embed c) : natOfBits bits = c := by
  rw [selF.embedBits_eq _ hb] at h
  have hlt := natOfBits_lt bits
  exact selF.embed_injOn (show natOfBits bits < 2 ^ 16 by simp at hlt ⊢; omega)
    (show c < 2 ^ 16 by norm_num; omega) h

/-- **Entry `i` of a constant of domain `H`**, decoded in domain `H`'s field. -/
def cH (v i : ℕ) : (interp 1).K := (interp 1).decode ((program.constEntries v).getD i 0)

theorem cH_eq_zero {v i : ℕ} (h : (program.constEntries v).getD i 0 = 0) : cH (program := program) (F0 := F0) (FH := FH) v i = 0 := by
  rw [cH, h]
  exact HField.decode_zero

/-- **`h2c.mu.padding.suffix`** at byte `i`: where the shifted flag and the flag differ, the
packed byte is `0x1F`'s packing. -/
theorem suffix_eq {e : program.Env interp} (hs : HSatMu e) {i : ℕ} (hi : i < 136) :
    ((if i = 0 then 1 else flag e (i - 1)) + flag e i) *
      (selF.embedBits (by decide) (bufByte e i) +
        cH (program := program) (FH := FH) N.muPadSuffix i) = 0 := by
  have hh := pad_holds hs (q := N.muPadSuffixPred) (by simp)
  obtain ⟨_, hpad_muPadSuffixPred⟩ := (MldsaHHashMu.pad_exprs (program := program)).2.2.2.1
  rw [hpad_muPadSuffixPred] at hh
  have := hh i (by
    rw [RealizedProgram.exprLen_mul, RealizedProgram.exprLen_add,
      RealizedProgram.exprLen_ref MldsaHCross.refsOrdered (MldsaHHashMu.muExprs_lt _ (by simp)),
          (MldsaHHashMu.pad_exprs (program := program)).2.2.2.2.2.2.1,
      RealizedProgram.exprLen_reindex, (MldsaHHashMu.pad_facts (program :=
          program)).2.2.2.2.2.2.2.2.1]
    exact hi)
  rw [RealizedProgram.evalWith_eq_iff MldsaHCross.domainH_field] at this
  rw [evalE_zeroConst e (constPad N.muPadZeros136 (by simp)).1 (constPad N.muPadZeros136
      (by simp)).2
      (MldsaHHashMu.pad_facts (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    RealizedProgram.evalE_mul, RealizedProgram.evalE_add, RealizedProgram.evalE_add,
        evalE_muPadShiftedFlags e hi, evalE_muPadPackedBytes e hi,
    evalE_constH e (constPad N.muPadSuffix (by simp)).1 (constPad N.muPadSuffix (by simp)).2] at this
  exact this

/-- **`h2c.mu.padding.zeros`** at byte `i`: where the shifted flag is clear, the packed byte is
`0`, or `0x80`'s packing at the last byte. -/
theorem zeros_eq {e : program.Env interp} (hs : HSatMu e) {i : ℕ} (hi : i < 136) :
    ((if i = 0 then 1 else flag e (i - 1)) + 1) *
      (selF.embedBits (by decide) (bufByte e i) +
        cH (program := program) (FH := FH) N.muPadFinalBit i) = 0 := by
  have hh := pad_holds hs (q := N.muPadZerosPred) (by simp)
  obtain ⟨_, hpad_muPadZerosPred⟩ := (MldsaHHashMu.pad_exprs (program := program)).2.2.2.2.1
  rw [hpad_muPadZerosPred] at hh
  have := hh i (by
    rw [RealizedProgram.exprLen_mul, RealizedProgram.exprLen_add,
      RealizedProgram.exprLen_ref MldsaHCross.refsOrdered (MldsaHHashMu.muExprs_lt _ (by simp)),
          (MldsaHHashMu.pad_exprs (program := program)).2.2.2.2.2.2.1,
      RealizedProgram.exprLen_reindex, (MldsaHHashMu.pad_facts (program :=
          program)).2.2.2.2.2.2.2.2.1]
    exact hi)
  rw [RealizedProgram.evalWith_eq_iff MldsaHCross.domainH_field] at this
  rw [evalE_zeroConst e (constPad N.muPadZeros136 (by simp)).1 (constPad N.muPadZeros136
      (by simp)).2
      (MldsaHHashMu.pad_facts (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    RealizedProgram.evalE_mul, RealizedProgram.evalE_add, RealizedProgram.evalE_add,
        evalE_muPadShiftedFlags e hi, evalE_muPadPackedBytes e hi,
    RealizedProgram.evalE_reindex, byteConstZeroIdx_entry hi, evalE_constOneH e,
        RealizedProgram.evalE_mul,
    RealizedProgram.evalE_reindex, byteConstZeroIdx_entry hi, evalE_muPadSelector, one_mul,
    evalE_constH e (constPad N.muPadFinalBit (by simp)).1 (constPad N.muPadFinalBit (by simp)).2] at this
  exact this

/-- **`μ`'s buffer past its head is bits**: the message part (`msg`) is bit-typed. -/
theorem bufByte_bool {e : program.Env interp} (hs : HSatMu e) {i : ℕ} (hi : i < 136)
    (h66 : 66 ≤ i) : AllBool (bufByte e i) := fun u => by
  have hu := u.isLt
  change program.evalE _ 1 (.ref N.muBuffer) (8 * i + u) = 0 ∨ program.evalE _ 1 (.ref N.muBuffer)
      (8 * i + u) = 1
  rw [evalE_muBuffer e (by omega), if_neg (by omega), if_neg (by omega)]
  exact bool_of_bitTyped hs MldsaHHashMu.msg_typed (MldsaHHashMu.pad_facts (program :=
      program)).2.1.2.2.2 (by rw [(MldsaHHashMu.pad_facts (program := program)).2.2.2.1]; omega)

/-- **The padding byte at buffer byte `i ≥ 66 + L`**: the suffix `0x1F` at `66 + L`, `0x80` at
the last byte, `0` between. -/
def padConst (len i : ℕ) : ℕ := if i = len then 0x1F else if i = 135 then 0x80 else 0

/-- **The buffer past the message is the padding** (`padding.suffix`, `padding.zeros`). -/
theorem bufByte_pad {e : program.Env interp} (hs : HSatMu e) {i : ℕ} (hi : i < 136)
    (hle : 66 + lenOf (program.reader e) ≤ i) :
    natOfBits (bufByte e i) = padConst (66 + lenOf (program.reader e)) i := by
  set len := 66 + lenOf (program.reader e) with hlen
  have hL := lenOf_le (program.reader e)
  have hb := bufByte_bool hs hi (by omega)
  have hfi : flag e i = 0 := by
    rcases flag_bool hs hi with h | h
    · exact h
    · exact absurd ((flag_iff hs hi).1 h) (by omega)
  have hconst := (MldsaHHashMu.pad_facts (program :=
      program)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  by_cases heq : i = len
  · have hprev : flag e (i - 1) = 1 := (flag_iff hs (by omega)).2 (by omega)
    have h := suffix_eq hs hi
    rw [if_neg (show i ≠ 0 by omega), hprev, hfi, add_zero, one_mul, cH, hconst.1 i (by omega),
      decode_xorSel_gf16Basis (by norm_num)] at h
    rw [show padConst len i = 0x1F by unfold padConst; rw [if_pos heq]]
    exact natOfBits_of_embed hb (by norm_num) (eq_of_add_eq_zeroH h)
  · have hprev : flag e (i - 1) = 0 := by
      rcases flag_bool hs (show i - 1 < 136 by omega) with h | h
      · exact h
      · exact absurd ((flag_iff hs (by omega)).1 h) (by omega)
    have h := zeros_eq hs hi
    rw [if_neg (show i ≠ 0 by omega), hprev, zero_add, one_mul] at h
    by_cases h135 : i = 135
    · subst h135
      rw [cH, hconst.2.2.1, decode_xorSel_gf16Basis (by norm_num)] at h
      rw [show padConst len 135 = 0x80 by unfold padConst; rw [if_neg heq, if_pos rfl]]
      exact natOfBits_of_embed hb (by norm_num) (eq_of_add_eq_zeroH h)
    · rw [cH_eq_zero (hconst.2.1 i (by omega)), add_zero] at h
      rw [show padConst len i = 0 by unfold padConst; rw [if_neg heq, if_neg h135]]
      refine natOfBits_of_embed hb (by norm_num) (h.trans ?_)
      unfold SelectionField.embed selectionEmbed
      simp

/-! ## `μ`'s call -/

/-- **`μ`'s input bytes**: the buffer's first `66 + L` bytes (`tr`, two zero bytes, the message
at the flags' length `L = lenOf`). -/
def muInput (e : program.Env interp) :
    Fin (66 + lenOf (program.reader e)) → BitWires (interp 1).K 8 :=
  fun i => bufByte e i

theorem absorbBlocks_mu (e : program.Env interp) :
    Shake256.absorbBlocks Shake256.SpongeSpec.shake256 (66 + lenOf (program.reader e)) = 1 := by
  have hL := lenOf_le (program.reader e)
  unfold Shake256.absorbBlocks
  change (66 + lenOf (program.reader e)) / 136 + 1 = 1
  omega

theorem numBlocks_mu (e : program.Env interp) :
    Shake256.numBlocks Shake256.SpongeSpec.shake256 (66 + lenOf (program.reader e)) 64 = 1 := by
  unfold Shake256.numBlocks Shake256.squeezeBlocks
  rw [absorbBlocks_mu]
  rfl

/-- **`μ`'s padded block is the buffer** (`bufByte_pad` past the message). -/
theorem paddedByte_mu {e : program.Env interp} (hs : HSatMu e)
    (i : Fin Shake256.SpongeSpec.shake256.rate) (b : Fin 8) :
    Shake256.paddedByte Shake256.SpongeSpec.shake256 (muInput e) 0 i b =
      program.evalE (program.reader e) 1 (.ref N.muBuffer) (8 * i + b) := by
  have hi : (i : ℕ) < 136 := i.isLt
  have hL := lenOf_le (program.reader e)
  rw [paddedByte_bit, absorbBlocks_mu]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.sub_self, and_true]
  by_cases hlt : (i : ℕ) < 66 + lenOf (program.reader e)
  · rw [dif_pos hlt, if_neg (by omega), add_zero]
    rfl
  · have hp := bufByte_pad hs hi (by omega)
    have hb := bufByte_bool hs hi (by omega)
    have hbit : program.evalE (program.reader e) 1 (.ref N.muBuffer) (8 * i + b) =
        constBit (padConst (66 + lenOf (program.reader e)) i) b := by
      rw [← hp]
      exact (constBit_natOfBits hb b).symm
    rw [dif_neg hlt, hbit]
    unfold padConst
    by_cases heq : (i : ℕ) = 66 + lenOf (program.reader e)
    · rw [if_pos heq, if_pos heq, if_neg (by omega), add_zero]
    · rw [if_neg heq, if_neg heq, zero_add]
      by_cases h135 : (i : ℕ) = 135
      · rw [if_pos h135, if_pos h135]
      · rw [if_neg h135, if_neg h135]
        simp [constBit]

/-- **`μ`'s absorb permutation reads the padded input** xored into the zero state. -/
theorem absorbed_mu {e : program.Env interp} (hs : HSatMu e) :
    permStates e 0 0 = Shake256.xorinBlock Shake256.SpongeSpec.shake256 (fun _ _ _ => 0)
      (Shake256.paddedByte Shake256.SpongeSpec.shake256 (muInput e) 0) := by
  rw [show (fun _ _ _ => (0 : (interp 1).K)) = RealizedProgram.stateOf (fun _ => 0) from rfl,
    xorinBlock_stateOf _ (fun j => program.evalE (program.reader e) 1 (.ref N.muBuffer) j) _
      (paddedByte_mu hs), permStates_zero]
  refine stateOf_congr fun j hj => ?_
  rw [N.roundInput_mu, evalE_muAbsorbed e hj]
  split_ifs
  · exact (zero_add _).symm
  · rfl

/-- **`μ`'s buffer bytes are bits** where `tr`'s entries are. -/
theorem muInput_bool {e : program.Env interp} (hs : HSatMu e)
    (htr : AllBool (trBits (program.reader e))) (i : Fin (66 + lenOf (program.reader e))) :
    AllBool (muInput e i) := fun u => by
  have hL := lenOf_le (program.reader e)
  have hi := i.isLt
  have hu := u.isLt
  simp only [muInput, bufByte]
  rw [evalE_muBuffer e (by omega)]
  split_ifs with h1 h2
  · exact htr ⟨8 * i + u, by omega⟩
  · exact .inl rfl
  · exact bool_of_bitTyped hs MldsaHHashMu.msg_typed (MldsaHHashMu.pad_facts (program :=
      program)).2.1.2.2.2 (by rw [(MldsaHHashMu.pad_facts (program := program)).2.2.2.1]; omega)

/-- **`μ`'s output state**: the absorb permutation's last round output (`muBlocksR23Value`). -/
def muFin (e : program.Env interp) (_ : ℕ) : State (interp 1).K :=
  RealizedProgram.stateOf (program.evalE (program.reader e) 1 (.leaf N.muBlocksR23Value))

/-- **`μ`'s output bytes**: read off the absorb permutation where `tr` is bits; otherwise the
SHAKE256 bytes of the input as constant bits (the view reads the program only where `tr` is
bits). -/
noncomputable def muOut (e : program.Env interp) : Fin 64 → BitWires (interp 1).K 8 := by
  classical
  exact if AllBool (trBits (program.reader e)) then
    Shake256.squeezeOut (sp := Shake256.SpongeSpec.shake256)
      (len := 66 + lenOf (program.reader e)) fun k => muFin e k
  else fun o => Shake256.constByte (xofFin Shake256.SpongeSpec.shake256.xof
    (Shake256.inputBytes (muInput e)) 64 o)

/-- **`μ`'s hash soundness** (`Shake256.squeezeOut_sound` at the absorb permutation). -/
theorem muOut_sound {e : program.Env interp} (hs : HSatMu e) (o : Fin 64) :
    natOfBits (muOut e o) =
      xofFin Shake256.SpongeSpec.shake256.xof (Shake256.inputBytes (muInput e)) 64 o := by
  classical
  unfold muOut
  split_ifs with htr
  · refine Shake256.squeezeOut_sound (muInput_bool hs htr) (fun j h => ?_) o
    have hj : (j : ℕ) = 0 := by
      have := lt_of_lt_of_eq j.isLt (numBlocks_mu e)
      omega
    have hin : Shake256.inputOf Shake256.SpongeSpec.shake256 (muInput e)
        (n := Shake256.numBlocks Shake256.SpongeSpec.shake256 (66 + lenOf (program.reader e)) 64)
        (fun k => muFin e k) j = permStates e 0 0 := by
      unfold Shake256.inputOf Shake256.priorOf
      rw [hj, absorbBlocks_mu, if_pos (by norm_num), dif_neg (by omega), absorbed_mu hs]
    rw [hin] at h
    have hf : muFin e j = permStates e 0 (Fin.last 24) := by
      rw [permStates_last, show N.outVal ((0 : Fin 10) : ℕ) 23 = N.muBlocksR23Value from
        MldsaHHashMu.muBlocksR23Value_outVal]
      rfl
    change Shake256.Encodes (muFin e j) _
    rw [hf]
    exact (permRelation_mu hs).encodes h
  · rw [Shake256.natOfBits_constByte, Nat.mod_eq_of_lt]
    rw [Shake256.SpongeSpec.xof_shake256]
    exact xofFin_shake256_lt _ _ _

/-- **`h2c.mu.padding.output`**: `μ`'s output bits are the absorb permutation's first `512`
output bits. -/
theorem evalE_muOut {e : program.Env interp} (hs : HSatMu e) {j : ℕ} (hj : j < 512) :
    program.evalE (program.reader e) 1 (.leaf N.muOut) j =
      program.evalE (program.reader e) 1 (.leaf N.muBlocksR23Value) j := by
  have hh := pad_holds hs (q := N.muPadOutputPred) (by simp)
  obtain ⟨_, hpad_muPadOutputPred⟩ := (MldsaHHashMu.pad_exprs (program := program)).2.2.2.2.2.1
  rw [hpad_muPadOutputPred] at hh
  have := hh j
      (by
      rw [RealizedProgram.exprLen_mul, RealizedProgram.exprLen_reindex, (MldsaHHashMu.pad_facts
        (program := program)).2.2.2.2.2.2.2.2.2.1]; exact hj)
  rw [RealizedProgram.evalWith_eq_iff MldsaHCross.domainH_field] at this
  rw [evalE_zeroConst e ((MldsaHHashCore.hash_sizes (program :=
      program)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 N.zeros512 (by simp)).1
      ((MldsaHHashCore.hash_sizes (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
          N.zeros512 (by simp)).2
      (MldsaHHashCore.hash_sizes (program := program)).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    RealizedProgram.evalE_mul, RealizedProgram.evalE_reindex, zeros512Idx_entry hj,
        evalE_muPadSelector, one_mul,
    RealizedProgram.evalE_add, RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex,
        run512Idx_entry hj,
    RealizedProgram.evalE_ref MldsaHCross.refsOrdered _ _ (MldsaHHashMu.muExprs_lt _ (by simp)),
        (MldsaHHashMu.pad_exprs (program := program)).2.2.2.2.2.2.2.2.2.2,
    RealizedProgram.evalE_reindex, run512Idx_entry hj] at this
  exact eq_of_add_eq_zeroH this

/-- **`μ`'s output is `h2c.mu.out`** where `tr` is bits. -/
theorem muOut_eq {e : program.Env interp} (hs : HSatMu e)
    (htr : AllBool (trBits (program.reader e))) (o : Fin 64) :
    muOut e o = Falcon512.HashCircuit.byteWires (muBits (program.reader e)) o := by
  classical
  unfold muOut
  rw [if_pos htr]
  funext j
  have ho := o.isLt
  have hj := j.isLt
  rw [squeezeOut_stateOf (fin := muFin e) (fun _ k => program.evalE (program.reader e) 1 (.leaf
      N.muBlocksR23Value) k)
    (fun _ => rfl) o j (by rw [numBlocks_mu, absorbBlocks_mu]; omega)]
  rw [Nat.mod_eq_of_lt (by omega), ← evalE_muOut hs (by omega)]
  rfl

/-- **The input bytes of `μ`'s call** are `tr ‖ 0x00 ‖ 0x00 ‖ M`. -/
theorem inputBytes_mu (e : program.Env interp) :
    Shake256.inputBytes (muInput e) =
      Shake256.inputBytes (Falcon512.HashCircuit.byteWires (trBits (program.reader e))) ++ [0, 0] ++
        (List.ofFn (messageBytes (program.reader e))).map UInt8.toNat := by
  have hzero : natOfBits (fun _ : Fin 8 => (0 : (interp 1).K)) = 0 := by
    have := natOfBits_constBit (K := (interp 1).K) (m := 8) 0
    simpa [constBit] using this
  apply List.ext_getElem
  · simp [Shake256.inputBytes]
    omega
  intro n h₁ h₂
  simp only [Shake256.inputBytes, List.length_ofFn] at h₁
  simp only [Shake256.inputBytes, List.getElem_ofFn]
  have hbyte : ∀ i : ℕ, (hi : i < 136) → natOfBits (bufByte e i) =
      natOfBits (fun u : Fin 8 => if 8 * i + (u : ℕ) < 512 then
        program.evalE (program.reader e) 1 (.leaf N.tr) (8 * i + u)
        else if 8 * i + (u : ℕ) < 528 then 0
        else program.evalE (program.reader e) 1 (.leaf N.msg) (8 * i + u - 528)) := fun i hi => by
    refine congrArg natOfBits (funext fun u => ?_)
    exact evalE_muBuffer e (by have := u.isLt; omega)
  rw [show muInput e ⟨n, h₁⟩ = bufByte e n from rfl, hbyte n (by have := lenOf_le (program.reader e); omega)]
  by_cases h64 : n < 64
  · rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_ofFn]
    refine congrArg natOfBits (funext fun u => ?_)
    rw [if_pos (by have := u.isLt; omega)]
    rfl
  · by_cases h66 : n < 66
    · rw [List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega)]
      have hz : (fun u : Fin 8 => if 8 * n + (u : ℕ) < 512 then
          program.evalE (program.reader e) 1 (.leaf N.tr) (8 * n + u)
          else if 8 * n + (u : ℕ) < 528 then 0
          else program.evalE (program.reader e) 1 (.leaf N.msg) (8 * n + u - 528)) = fun _ => 0 :=
              by
        funext u
        have := u.isLt
        rw [if_neg (by omega), if_pos (by omega)]
      rw [hz, hzero]
      simp only [List.length_ofFn, List.length_map]
      interval_cases n <;> rfl
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_append, List.length_ofFn, List.length_map, List.length_cons,
        List.length_nil, List.getElem_map, List.getElem_ofFn]
      rw [messageBytes, Native.toNat_toUInt8_natOfBits]
      refine congrArg natOfBits (funext fun u => ?_)
      have := u.isLt
      rw [if_neg (by omega), if_neg (by omega)]
      simp only [Falcon512.HashCircuit.byteWires, messageBits]
      rw [show 8 * n + (u : ℕ) - 528 = 8 * (n - 66) + u by omega]

/-- **The SHAKE256 call of `μ`** (`SpongeView`): the buffer's first `66 + L` bytes, the output
read off the absorb permutation where `tr` is bits. -/
noncomputable def muSponge : HSpongeMu program F0 FH 64 where
  len e := 66 + lenOf (program.reader e)
  input := muInput
  out := muOut
  sound _ hs o := muOut_sound hs o

theorem muSponge_out {e : program.Env interp} (hs : HSatMu e)
    (htr : AllBool (trBits (program.reader e))) (o : Fin 64) :
    natOfBits (muSponge.out e o) = natOfBits (Falcon512.HashCircuit.byteWires (muBits (program.reader e)) o) := by
  change natOfBits (muOut e o) = _
  rw [muOut_eq hs htr o]

/-! ## The hash view -/

theorem muSponge_input (e : program.Env interp) :
    Shake256.inputBytes (muSponge.input e) =
      Shake256.inputBytes (Falcon512.HashCircuit.byteWires (trBits (program.reader e))) ++ [0, 0] ++
        (List.ofFn (messageBytes (program.reader e))).map UInt8.toNat := by
  simp only [muSponge]
  exact inputBytes_mu e

/-- **`μ`'s part of the hash view of `MLDSA44.Native.ROMParams`** (`HashViewMu`): the SHAKE256 call
`muSponge`, its input and output the program's readings. -/
noncomputable def hashViewMu : HashViewMu program F0 FH where
  mu := muSponge
  mu_input e _ := muSponge_input e
  mu_out _ hs htr o := muSponge_out hs htr o

/-- **The hash view of `MLDSA44.Native.ROMParams`** (`HashView`): the three SHAKE256 calls `muSponge`,
`cTildeSponge` and `sibSponge`, their inputs and outputs the program's readings. -/
noncomputable def hashView : HashView program F0 FH where
  toHashViewCore := hashViewCore
  toHashViewMu := hashViewMu

end Mu

end GordieHowe.MLDSA44
