-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Keccak.Frontend.Rounds
public import GordieHoweCerts.Applications.Falcon512.Frontend.HashData
public import GordieHowe.Language.RealizedProgram.Encoding
public import GordieHowe.Language.RealizedProgram.Check

@[expose] public section

/-!
# GordieHowe frontend: native Falcon, the SHAKE256 call

The instance of the frontend's hash view (`GordieHowe.Falcon512.FalconHashView`) for a native Falcon
program (`falconHashView`), generic in the program and its fields (`falconInterpOf FH FA`) at the
program facts `FalconHHash` (decided per program): the program's `h2p.shake` is SHAKE256 of the
nonce and the message, at the private length `L ≤ 32` its in-message flags encode, over a batch of
eleven Keccak-f permutations (one absorb, ten squeezes; `264` round predicates):

* **the rounds** (`permRelation`): permutation `p`'s round `t` is the round relation
  (`GordieHowe.RealizedProgram.roundRelation_of_shapes` at the decided shapes `roundShapes` and index maps
  `keccakMaps`, `GordieHoweCerts/Applications/Falcon512/Frontend/HashData.lean`) between its states `permStates p t`;
* **the squeezes' inputs** (`permStates_one_zero`, `permStates_succ_zero`): the first squeeze reads
  `h2p.shake.state`, the absorb permutation's output by `h2p.shake.padding.output`
  (`evalE_state`), every later one the previous permutation's output;
* **the absorbed block** (`absorbed_eq`): the buffer `nonce ‖ message part` is the input's
  `40 + L` bytes (`bufInput`) followed by FIPS 202's `pad10*1` with SHAKE256's suffix: the
  in-message flags are the prefix of length `40 + L` (`flag_iff`: `padding.monotone`, `min`,
  `max`), and `padding.suffix` and `padding.zeros` fix the bytes past it through their packing in
  the subfield basis `g^0, …, g^7` of `FH`'s selection field (`bufBit_pad`, `bits_eq_of_packed`);
* **the hash's soundness** (`squeeze_sound`): `Shake256.squeezeOut_sound` at those permutations;
* **the stream** (`selSample_eq`): the selection's samples are the squeezed bytes two per sample,
  read off the output views (`evalE_stream`: the stream's index maps as segments, `idx_stream`;
  `evalE_view`: the views are bit views of the permutation outputs' words).
-/


namespace GordieHowe.Falcon512

open GordieHowe.Bits GordieHowe.Keccak GordieHowe.KeccakTrace

variable {program : RealizedProgram}
    [N : FalconHNames program] {FH FA : RealizedProgram.FieldInterp}

set_option hygiene false in
local notation "interp" => RealizedProgram.falconInterpOf FH FA

/-- **Facts of the absorbed block's selector and the squeezes' inputs** (`padSelectorPair`,
`padSelector`, `padOutput`, `squeezeInput`), decided per program. -/
structure FalconHSqueezeInFacts (program : RealizedProgram) [N : FalconHNames program] : Prop where
  /-- The selector pair's first entry reads `padOne`. -/
  run2Idx_entry_zero : N.run2Idx.entry 0 = 0
  /-- The selector pair's second entry reads `padZero`. -/
  run2Idx_entry_one : N.run2Idx.entry 1 = 1
  /-- The selector reads the pair's first entry. -/
  entry0Idx_entry : N.entry0Idx.entry 0 = 0
  /-- The selector reads the pair's second entry. -/
  entry1Idx_entry : N.entry1Idx.entry 0 = 1
  /-- The output predicate broadcasts the selector. -/
  outputBroadcastIdx_entry : ∀ j < 1600, N.outputBroadcastIdx.entry j = 0
  /-- The state map is the identity on the `1600` state bits. -/
  keccakStateIdx_entry : ∀ j < 1600, N.keccakStateIdx.entry j = j
  /-- The broadcast has `1600` entries. -/
  outputBroadcastIdx_size : N.outputBroadcastIdx.size = 1600
  /-- `padOne` has one entry. -/
  padOne_size : (program.value N.padOne).size = 1
  /-- `padOne` is a constant. -/
  padOne_const : program.isConstant N.padOne = true
  /-- `padZero` is a constant. -/
  padZero_const : program.isConstant N.padZero = true
  /-- `padOne` is in field `0`. -/
  padOne_field : program.valueField N.padOne = 0
  /-- `padZero` is in field `0`. -/
  padZero_field : program.valueField N.padZero = 0
  /-- `padOne` is `1`. -/
  padOne_entry : (program.constEntries N.padOne).getD 0 0 = 1
  /-- `padZero` is `0`. -/
  padZero_entry : (program.constEntries N.padZero).getD 0 0 = 0
  /-- `padOutput` is a predicate of the program. -/
  padOutput_lt : (N.padOutput : ℕ) < program.predicates.length
  /-- `padOutput` is a source predicate. -/
  padOutput_inSource : program.inSource (program.predicate N.padOutput) = true
  /-- `squeezeInput` is an expression of the program. -/
  squeezeInput_lt : (N.squeezeInput : ℕ) < program.exprs.length

/-- **Facts of the in-message flags and the padding predicates** (`messageInMessage`, the flag index
maps, `padMonotoneZeros`), decided per program. -/
structure FalconHFlagFacts (program : RealizedProgram) [N : FalconHNames program] : Prop where
  /-- The in-message flags are a bit-typed source value of domain `H`. -/
  messageInMessage_bitTyped : (N.messageInMessage : ℕ) < program.values.length ∧
    program.IsSourceValue N.messageInMessage ∧
    (program.value N.messageInMessage).typeSource = .node ∧
    (program.value N.messageInMessage).type = .bit
  /-- There are `136` in-message flags. -/
  messageInMessage_size : (program.value N.messageInMessage).size = 136
  /-- The shifted flags read flag `i + 1`. -/
  flagsShiftIdx_entry : ∀ i < 135, N.flagsShiftIdx.entry i = i + 1
  /-- The flags read flag `i`. -/
  flagsIdx_entry : ∀ i < 135, N.flagsIdx.entry i = i
  /-- The monotonicity constant broadcasts `padOne`. -/
  zeros135Idx_entry : ∀ i < 135, N.zeros135Idx.entry i = 0
  /-- The maximum check reads flag `72`. -/
  maxFlagIdx_entry : N.maxFlagIdx.entry 0 = 72
  /-- The minimum check reads flag `39`. -/
  minFlagIdx_entry : N.minFlagIdx.entry 0 = 39
  /-- The shifted flags have `135` entries. -/
  flagsShiftIdx_size : N.flagsShiftIdx.size = 135
  /-- The maximum check reads one flag. -/
  maxFlagIdx_size : N.maxFlagIdx.size = 1
  /-- The minimum check reads one flag. -/
  minFlagIdx_size : N.minFlagIdx.size = 1
  /-- `padMonotoneZeros` is a constant. -/
  padMonotoneZeros_const : program.isConstant N.padMonotoneZeros = true
  /-- `padMonotoneZeros` is in field `0`. -/
  padMonotoneZeros_field : program.valueField N.padMonotoneZeros = 0
  /-- `padMonotoneZeros` is zero. -/
  padMonotoneZeros_entry : ∀ i < 135, (program.constEntries N.padMonotoneZeros).getD i 0 = 0
  /-- The padding predicates are source predicates of the program. -/
  padPreds_source : ∀ p ∈ [N.padMonotone, N.padMax, N.padMin, N.padSuffix, N.padZeros],
    (p : ℕ) < program.predicates.length ∧ program.inSource (program.predicate p) = true

/-- **Facts of the absorbed block and the padding's constants** (the rate and byte index maps, the
nonce and the message part, the padding constants against the selection's labels), decided per
program. -/
structure FalconHAbsorbFacts (program : RealizedProgram) [N : FalconHNames program] : Prop where
  /-- The rate map is the identity on the `1088` rate bits. -/
  keccakRateIdx_entry : ∀ j < 1088, N.keccakRateIdx.entry j = j
  /-- The rate map has `1088` entries. -/
  keccakRateIdx_size : N.keccakRateIdx.size = 1088
  /-- The shifted flags' map is the identity on `136` entries. -/
  run136Idx_entry : ∀ i < 136, N.run136Idx.entry i = i
  /-- Byte `i`'s bit `t` reads basis element `t`. -/
  byteBitRepIdx_entry : ∀ i < 136, ∀ t < 8, N.byteBitRepIdx.entry (i * 8 + t) = t
  /-- The byte broadcast reads entry `0`. -/
  byteConstZeroIdx_entry : ∀ i < 136, N.byteConstZeroIdx.entry i = 0
  /-- The shifted flags' map has `136` entries. -/
  run136Idx_size : N.run136Idx.size = 136
  /-- The flags' map has `135` entries. -/
  flagsIdx_size : N.flagsIdx.size = 135
  /-- The nonce has `320` bits. -/
  nonce_size : (program.value N.nonce).size = 320
  /-- The message part has `768` bits. -/
  message_size : (program.value N.message).size = 768
  /-- `padZero` has one entry. -/
  padZero_size : (program.value N.padZero).size = 1
  /-- `zeros512` is `512` zeros. -/
  zeros512_entries : program.constEntries N.zeros512 = List.replicate 512 0
  /-- The byte basis is the selection's first eight labels. -/
  padByteBasis_entry : ∀ t < 8, (program.constEntries N.padByteBasis).getD t 0 =
    (program.constEntries N.selectLabels).getD t 0
  /-- Each suffix-constant entry is the sum (XOR) of the selection's labels `0` to `4`. -/
  padSuffixBits_entry : ∀ i < 135, (program.constEntries N.padSuffixBits).getD i 0 =
    (program.constEntries N.selectLabels).getD 0 0 ^^^
      (program.constEntries N.selectLabels).getD 1 0 ^^^
    (program.constEntries N.selectLabels).getD 2 0 ^^^
      (program.constEntries N.selectLabels).getD 3 0 ^^^
    (program.constEntries N.selectLabels).getD 4 0
  /-- `padZeros136` is zero. -/
  padZeros136_entry : ∀ i < 136, (program.constEntries N.padZeros136).getD i 0 = 0
  /-- The final-bit constant is zero before byte `135`. -/
  padFinalBit_entry : ∀ i < 135, (program.constEntries N.padFinalBit).getD i 0 = 0
  /-- The final-bit constant's byte `135` is the selection's label `7`. -/
  padFinalBit_last : (program.constEntries N.padFinalBit).getD 135 0 =
    (program.constEntries N.selectLabels).getD 7 0
  /-- The padding constants are constants in field `0`. -/
  padConsts_const : ∀ v ∈ [N.zeros512, N.padByteBasis, N.padSuffixBits, N.padZeros136,
      N.padFinalBit], program.isConstant v = true ∧ program.valueField v = 0

/-- **The program facts of `h2p.shake`'s inputs, padding and output views** (each program
instantiates them from its generated facts): the squeezes' inputs, the in-message flags and the
padding predicates, the absorbed block and the padding constants, the stream (`selectStream`) and
the output views. -/
class FalconHHash (program : RealizedProgram) [N : FalconHNames program] : Prop
    extends FalconHHashData program where
  /-- The selector of the absorbed block and the squeezes' inputs. -/
  expr_squeezeIn : program.expr N.padSelectorPair =
        .reindex N.run2Idx (.concat (.leaf N.padOne) (.leaf N.padZero)) ∧
      program.expr N.padSelector = .add (.reindex N.entry0Idx (.ref N.padSelectorPair))
        (.reindex N.entry1Idx (.ref N.padSelectorPair)) ∧
      program.expr N.absorbOutView = .reindex N.keccakStateIdx (.leaf N.absorbLastOutput) ∧
      program.expr N.squeezeInput = .reindex N.keccakStateIdx (.leaf N.shakeState) ∧
      (∃ t, (program.predicate N.padOutput).body = .equal 0
        (.mul (.reindex N.outputBroadcastIdx (.ref N.padSelector))
          (.add (.reindex N.keccakStateIdx (.leaf N.shakeState))
            (.reindex N.keccakStateIdx (.ref N.absorbOutView)))) (.leaf N.keccakZerosState) t)
  /-- The absorb's last output is the output of its round `23`. -/
  absorbLastOutput_eq : (N.absorbLastOutput : ℕ) = N.outVal 0 23
  /-- Facts of the absorbed block's selector and the squeezes' inputs. -/
  squeezeIn_facts : FalconHSqueezeInFacts program
  /-- The padding predicates' bodies. -/
  pred_padding :
      (∃ t, (program.predicate N.padMonotone).body = .equal 0
        (.mul (.reindex N.flagsShiftIdx (.leaf N.messageInMessage))
          (.add (.reindex N.flagsIdx (.leaf N.messageInMessage))
            (.reindex N.zeros135Idx (.leaf N.padOne)))) (.leaf N.padMonotoneZeros) t) ∧
      (∃ t, (program.predicate N.padMax).body = .equal 0
        (.reindex N.maxFlagIdx (.leaf N.messageInMessage)) (.leaf N.padZero) t) ∧
      (∃ t, (program.predicate N.padMin).body = .equal 0
        (.add (.reindex N.minFlagIdx (.leaf N.messageInMessage)) (.leaf N.padOne))
          (.leaf N.padZero) t) ∧
      (∃ t, (program.predicate N.padSuffix).body = .equal 0
        (.mul (.add (.ref N.padShiftedFlags) (.leaf N.messageInMessage))
          (.add (.ref N.padPackedBytes) (.leaf N.padSuffixBits))) (.leaf N.padZeros136) t) ∧
      (∃ t, (program.predicate N.padZeros).body = .equal 0
        (.mul (.add (.ref N.padShiftedFlags) (.reindex N.byteConstZeroIdx (.leaf N.padOne)))
          (.add (.ref N.padPackedBytes)
            (.mul (.reindex N.byteConstZeroIdx (.ref N.padSelector)) (.leaf N.padFinalBit))))
          (.leaf N.padZeros136) t)
  /-- Facts of the flags and the padding predicates. -/
  flag_facts : FalconHFlagFacts program
  /-- Facts of the absorbed block and the padding's constants. -/
  absorb_facts : FalconHAbsorbFacts program
  /-- The buffer, the absorbed block and the padding's shared expressions. -/
  expr_absorb : program.expr N.bufferInput =
        .reindex N.keccakRateIdx (.concat (.leaf N.nonce) (.leaf N.message)) ∧
      program.expr N.buffer = .reindex N.keccakRateIdx (.ref N.bufferInput) ∧
      program.expr N.absorbed =
        .reindex N.keccakStateIdx (.reindex N.keccakStateIdx (.concat
          (.reindex N.keccakRateIdx (.reindex N.keccakRateIdx (.ref N.buffer)))
          (.leaf N.zeros512))) ∧
      program.expr N.padShiftedFlags = .reindex N.run136Idx
        (.concat (.leaf N.padOne) (.reindex N.flagsIdx (.leaf N.messageInMessage))) ∧
      program.expr N.padPackedBytes = .apply (.sum 8)
        (.mul (.reindex N.keccakRateIdx (.reindex N.keccakRateIdx (.ref N.buffer)))
          (.reindex N.byteBitRepIdx (.leaf N.padByteBasis)))
  /-- The stream's expression: the wiring of the eleven views (`viewVal`). -/
  expr_stream : program.expr N.selectStream =
      .reindex N.selectStreamIdx (RealizedProgram.concatR (.leaf (N.viewVal 0))
        [.leaf (N.viewVal 1), .leaf (N.viewVal 2), .leaf (N.viewVal 3), .leaf (N.viewVal 4),
          .leaf (N.viewVal 5), .leaf (N.viewVal 6), .leaf (N.viewVal 7), .leaf (N.viewVal 8),
          .leaf (N.viewVal 9), .leaf (N.viewVal 10)])
  /-- The stream's index map: sample `i`'s bit `b` reads bit `16 (i mod 68) + swapBit b` of view
  `i / 68`, whose bits start at `0` (`i < 68`) and at `1600 + 1088 (i / 68 − 1)` after. -/
  selectStreamIdx_entry : ∀ i < 717, ∀ b < 16, N.selectStreamIdx.entry (16 * i + b) =
      (if i < 68 then 0 else 1600 + 1088 * (i / 68 - 1)) +
        (16 * (i % 68) + if b < 8 then b + 8 else b - 8)
  /-- The views' sizes. -/
  view_sizes : (program.value (N.viewVal 0)).size = 1600 ∧
      (program.value (N.viewVal 1)).size = 1088 ∧ (program.value (N.viewVal 2)).size = 1088 ∧
      (program.value (N.viewVal 3)).size = 1088 ∧ (program.value (N.viewVal 4)).size = 1088 ∧
      (program.value (N.viewVal 5)).size = 1088 ∧ (program.value (N.viewVal 6)).size = 1088 ∧
      (program.value (N.viewVal 7)).size = 1088 ∧ (program.value (N.viewVal 8)).size = 1088 ∧
      (program.value (N.viewVal 9)).size = 1088 ∧ (program.value (N.viewVal 10)).size = 592
  /-- The first view is `h2p.shake.state`. -/
  viewVal_zero : N.viewVal 0 = N.shakeState
  /-- **The output views and the permutation outputs** are bit views of the same committed words:
  view `k ≥ 1` (`h2p.shake.out.p_k`) with `outViewIdx` (`lastOutViewIdx` for the last), the
  output state of permutation `k` with `roundWordsViewIdx`. -/
  view_kinds : ∀ k : Fin 10,
      (program.value (N.viewVal (k + 1))).kind =
          .bits (N.wordsVal (k + 1) 23)
            (if (k : ℕ) + 1 = 10 then N.lastOutViewIdx else N.outViewIdx) ∧
        (program.value (N.outVal (k + 1) 23)).kind =
          .bits (N.wordsVal (k + 1) 23) N.roundWordsViewIdx ∧
        (program.value (N.wordsVal (k + 1) 23)).kind = .priv
  /-- Facts of the views' selections. -/
  view_sel : N.roundWordsViewIdx.size = 100 ∧ N.outViewIdx.size = 68 ∧
      N.lastOutViewIdx.size = 37 ∧
      (∀ j < 100, N.roundWordsViewIdx.entry j = j) ∧ (∀ j < 68, N.outViewIdx.entry j = j) ∧
      (∀ j < 37, N.lastOutViewIdx.entry j = j) ∧
      ∀ k : Fin 10, program.valueField (N.viewVal (k + 1)) = 0 ∧
        program.valueField (N.outVal (k + 1) 23) = 0 ∧
        (program.value (N.outVal (k + 1) 23)).size = 1600 ∧
        (program.value (N.viewVal (k + 1))).size = zslot (k + 1)
  /-- The nonce and the message part are bit-typed source values. -/
  buf_facts : ((N.nonce : ℕ) < program.values.length ∧ program.IsSourceValue N.nonce ∧
        (program.value N.nonce).typeSource = .node ∧ (program.value N.nonce).type = .bit) ∧
      ((N.message : ℕ) < program.values.length ∧ program.IsSourceValue N.message ∧
        (program.value N.message).typeSource = .node ∧ (program.value N.message).type = .bit)

open FalconHHash FalconHHashData

variable [HField FH] [AReading FA] [FalconHBase program] [FalconHConsts program FH]
  [FalconSelField program FH FA] [FalconHHash program]

/-- **A shared expression of the hash is below the expressions' length**: each has its body
(`expr_absorb`, `expr_squeezeIn`, `expr_stream`). -/
theorem hashExpr_lt {r : RealizedProgram.ExprId} (hr : r ∈ [N.bufferInput, N.buffer, N.absorbed,
    N.padShiftedFlags, N.padPackedBytes, N.padSelectorPair, N.padSelector, N.absorbOutView,
    N.squeezeInput, N.selectStream]) : (r : ℕ) < program.exprs.length := by
  obtain ⟨a0, a1, a2, a3, a4⟩ := expr_absorb (program := program)
  obtain ⟨s0, s1, s2, s3, -⟩ := expr_squeezeIn (program := program)
  have s5 := expr_stream (program := program)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  refine RealizedProgram.expr_lt_of_ne_default ?_
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [a0, a1, a2, a3, a4, s0, s1, s2, s3, s5] <;> intro hc <;> cases hc

/-- **The predicate of round `t` of permutation `p` is one of `h2p.shake`'s.** -/
theorem roundPred_mem (p : Fin 11) (t : Fin 24) : N.hashPreds.Mem (N.roundPred p t) := by
  rw [← RealizedProgram.IdRange.mem_toList, FalconHNamesFacts.hashPreds_toList (program := program)]
  rcases Fin.eq_zero_or_eq_succ p with rfl | ⟨p', rfl⟩
  · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.2 ⟨t, List.mem_finRange t,
      rfl⟩))
  · exact List.mem_append_right _
      (List.mem_flatMap.2 ⟨p', List.mem_finRange p', List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩⟩)

/-- **The predicates of `h2p.shake` are source predicates** (`round_facts`, `flag_facts`,
`squeezeIn_facts`). -/
theorem shake_source {q : ℕ} (hq : N.hashPreds.Mem q) :
    q < program.predicates.length ∧ program.inSource (program.predicate q) = true := by
  have hq' := RealizedProgram.IdRange.mem_toList.2 hq
  rw [FalconHNamesFacts.hashPreds_toList (program := program)] at hq'
  rcases List.mem_append.1 hq' with hq' | hq'
  · rcases List.mem_append.1 hq' with hq' | hq'
    · obtain ⟨t, -, rfl⟩ := List.mem_map.1 hq'
      exact ⟨(round_facts (program := program) 0 t).1, (round_facts (program := program) 0 t).2.1⟩
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hq'
      have hp := (flag_facts (program := program)).padPreds_source
      have ho := (squeezeIn_facts (program := program)).padOutput_lt
      have hos := (squeezeIn_facts (program := program)).padOutput_inSource
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hp _ (by simp)
      · exact hp _ (by simp)
      · exact hp _ (by simp)
      · exact hp _ (by simp)
      · exact hp _ (by simp)
      · exact ⟨ho, hos⟩
  · obtain ⟨p, -, hp'⟩ := List.mem_flatMap.1 hq'
    obtain ⟨t, -, rfl⟩ := List.mem_map.1 hp'
    exact ⟨(round_facts (program := program) p.succ t).1,
      (round_facts (program := program) p.succ t).2.1⟩

/-- **A padding predicate is one of `h2p.shake`'s.** -/
theorem padPred_mem {q : RealizedProgram.PredId} (hq : q ∈ [N.padMonotone, N.padMax, N.padMin,
    N.padSuffix, N.padZeros, N.padOutput]) : N.hashPreds.Mem q := by
  rw [← RealizedProgram.IdRange.mem_toList, FalconHNamesFacts.hashPreds_toList (program := program)]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.2 ⟨q, hq, rfl⟩))

/-! ## The rounds -/

/-- `0` decodes to `0` in `FH`. -/
theorem decodeH_zero : (interp 0).decode 0 = 0 := HField.decode_zero

/-- `1` decodes to `1` in `FH`. -/
theorem decodeH_one : (interp 0).decode 1 = 1 := HField.decode_one

/-- Decoding in `FH` is additive on xors. -/
theorem decodeH_xor (a b : ℕ) :
    (interp 0).decode (a ^^^ b) = (interp 0).decode a + (interp 0).decode b :=
  HField.decode_xor a b

/-- A `0`/`1` entry decodes to itself in `FH`. -/
theorem decode_bit (c : Prop) [Decidable c] : (interp 0).decode (if c then 1 else 0) =
    (if c then 1 else 0 : (interp 0).K) := by
  by_cases hc : c
  · rw [if_pos hc, if_pos hc]
    exact decodeH_one
  · rw [if_neg hc, if_neg hc]
    exact decodeH_zero

theorem evalE_ones (e : program.Env interp) {j : ℕ} (hj : j < 1600) :
    program.evalE (program.reader e) 0 (.leaf N.keccakOnesState) j = 1 := by
  rw [RealizedProgram.evalE_leaf_of_isConstant e (const_states (program := program)).2.2.1,
    RealizedProgram.constRead_of_valueField (const_states (program := program)).2.2.2.2.1, (const_states (program := program)).1,
    List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hj, Option.getD_some]
  exact decodeH_one

theorem evalE_zeros (e : program.Env interp) {j : ℕ} (hj : j < 1600) :
    program.evalE (program.reader e) 0 (.leaf N.keccakZerosState) j = 0 := by
  rw [RealizedProgram.evalE_leaf_of_isConstant e (const_states (program := program)).2.2.2.1,
    RealizedProgram.constRead_of_valueField (const_states (program := program)).2.2.2.2.2, (const_states (program := program)).2.1,
    List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hj, Option.getD_some]
  exact decodeH_zero

theorem evalE_rc (e : program.Env interp) (t : Fin 24) (x y : Fin 5) (z : Fin 64) :
    program.evalE (program.reader e) 0 (.leaf (N.rcLeaf t)) (RealizedProgram.keccakIdx x y z) =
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
  rw [decode_bit]
  exact if_congr hiff rfl rfl

instance : CharP (interp (program.domainField 0)).K 2 :=
  fieldAt_transfer (fun J => CharP J.K 2) FalconHBase.domainField0 HField.charTwo

/-- **The states of permutation `p`** (`roundSrc`), read in `FH`. -/
def permStates (e : program.Env interp) (p : Fin 11) (t : Fin 25) :
    State (interp 0).K :=
  RealizedProgram.stateOf (program.evalE (program.reader e) 0 (N.roundSrc p t).expr)

/-- **What the hash's lemmas read of the program**: the predicates of `h2p.shake` (`hashPreds`)
hold, and the nonce, the message part and the in-message flags read bits.
The source program gives it (`SourceSatAt.hashSat`); so does the honest prover directly. -/
structure HashSat (e : program.Env interp) : Prop where
  /-- The predicates of `h2p.shake` hold. -/
  preds : ∀ q, N.hashPreds.Mem q → program.HoldsAt e (program.predicate q).body
  /-- The nonce, the message part and the flags read bits. -/
  bits : ∀ v : ℕ, (v = N.nonce ∨ v = N.message ∨ v = N.messageInMessage) →
    ∀ i < (program.value v).size,
    program.evalE (program.reader e) 0 (.leaf v) i = 0 ∨
      program.evalE (program.reader e) 0 (.leaf v) i = 1

/-- **Every permutation's round relations hold** where the source program holds
(`RealizedProgram.roundRelation_of_shapes` at `(roundShapes (program := program))`). -/
theorem permRelation {e : program.Env interp} (hs : HashSat e) (p : Fin 11) :
    PermRelation (permStates e p) := by
  intro t
  obtain ⟨hb, hlin, hcol⟩ := (roundShapes (program := program)) p t
  obtain ⟨-, -, hL, hC, hsize⟩ := (round_facts (program := program)) p t
  have h := hs.preds _ (roundPred_mem p t)
  have hrel := RealizedProgram.roundRelation_of_shapes_at (r := t) (FalconHBase.refsOrdered (program := program))
    (FalconHBase.domainField0 (program := program)) hb hlin hcol hL hC (keccakMaps
        (program := program))
    hsize (fun j hj => evalE_ones e hj) (fun j hj => evalE_zeros e hj) (evalE_rc e t) h
  have hout : N.roundSrc p t.succ = .leaf (N.outVal p t) := by
    unfold FalconHNames.roundSrc
    rw [if_neg (by simp)]
    simp
  unfold permStates
  rw [hout]
  exact hrel

/-! ## The squeezes' inputs -/

/-- A constant of domain `H` read in `FH`: its entry decoded. -/
theorem evalE_const0 (e : program.Env interp) {v : ℕ} (hc : program.isConstant v = true)
    (hf : program.valueField v = 0) (j : ℕ) :
    program.evalE (program.reader e) 0 (.leaf v) j =
      (interp 0).decode ((program.constEntries v).getD j 0) := by
  rw [RealizedProgram.evalE_leaf_of_isConstant e hc, RealizedProgram.constRead_of_valueField hf]



/-- **The absorbed block's selector is `1`** (`padSelector`: the one block of the buffer). -/
theorem evalE_selector (e : program.Env interp) :
    program.evalE (program.reader e) 0 (.ref N.padSelector) 0 = 1 := by
  have h0 := (squeezeIn_facts (program := program)).run2Idx_entry_zero
  have h1 := (squeezeIn_facts (program := program)).run2Idx_entry_one
  have h25 := (squeezeIn_facts (program := program)).entry0Idx_entry
  have h26 := (squeezeIn_facts (program := program)).entry1Idx_entry
  have hs26 := (squeezeIn_facts (program := program)).padOne_size
  have hc26 := (squeezeIn_facts (program := program)).padOne_const
  have hc0 := (squeezeIn_facts (program := program)).padZero_const
  have hf26 := (squeezeIn_facts (program := program)).padOne_field
  have hf0 := (squeezeIn_facts (program := program)).padZero_field
  have he26 := (squeezeIn_facts (program := program)).padOne_entry
  have he0 := (squeezeIn_facts (program := program)).padZero_entry
  rw [RealizedProgram.evalE_ref (FalconHBase.refsOrdered (program := program)) _ _ (hashExpr_lt
      (by simp)), (expr_squeezeIn (program := program)).2.1, RealizedProgram.evalE_add,
    RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex, h25, h26,
    RealizedProgram.evalE_ref (FalconHBase.refsOrdered (program := program)) _ _ (hashExpr_lt
    (by simp)), (expr_squeezeIn (program := program)).1, RealizedProgram.evalE_reindex,
    RealizedProgram.evalE_reindex, h0, h1, RealizedProgram.evalE_concat, RealizedProgram.evalE_concat, RealizedProgram.exprLen_leaf,
    hs26, if_pos (by norm_num), if_neg (by norm_num), evalE_const0 e hc26 hf26,
    evalE_const0 e hc0 hf0, he26, show 1 - 1 = 0 from rfl, he0, decodeH_one,
    decodeH_zero]
  exact add_zero (1 : (interp 0).K)

/-- **The squeezes start from the absorb permutation's output** (`h2p.shake.padding.output`):
`h2p.shake.state` is the last absorb round's output (`absorbLastOutput`). -/
theorem evalE_state {e : program.Env interp} (hs : HashSat e) {j : ℕ} (hj : j < 1600) :
    program.evalE (program.reader e) 0 (.leaf N.shakeState) j =
      program.evalE (program.reader e) 0 (.leaf N.absorbLastOutput) j := by
  have h27 := (squeezeIn_facts (program := program)).outputBroadcastIdx_entry
  have h7 := (squeezeIn_facts (program := program)).keccakStateIdx_entry
  have hsz := (squeezeIn_facts (program := program)).outputBroadcastIdx_size
  obtain ⟨t, hb⟩ := (expr_squeezeIn (program := program)).2.2.2.2
  have h := hs.preds N.padOutput (padPred_mem (by simp))
  rw [hb] at h
  have := holdsAt_equal0 h j (by
    rw [RealizedProgram.exprLen_mul, RealizedProgram.exprLen_reindex, hsz]
    exact hj)
  rw [evalE_zeros e hj, RealizedProgram.evalE_mul, RealizedProgram.evalE_reindex, h27 j hj, evalE_selector,
    one_mul, RealizedProgram.evalE_add, RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex, h7 j hj,
    RealizedProgram.evalE_ref (FalconHBase.refsOrdered (program := program)) _ _ (hashExpr_lt
    (by simp)), (expr_squeezeIn (program := program)).2.2.1, RealizedProgram.evalE_reindex,
    h7 j hj] at this
  exact (eq_neg_of_add_eq_zero_left this).trans (CharTwo.neg_eq _)

/-- **The first squeeze's input is the absorb permutation's output.** -/
theorem permStates_one_zero {e : program.Env interp} (hs : HashSat e) :
    permStates e 1 0 = permStates e 0 (Fin.last 24) := by
  have h1 : N.roundSrc 1 0 = .ref N.squeezeInput := rfl
  have h2 : N.roundSrc 0 (Fin.last 24) = .leaf N.absorbLastOutput := by
    rw [absorbLastOutput_eq (program := program)]
    rfl
  unfold permStates
  rw [h1, h2]
  funext x y z
  have hj := RealizedProgram.keccakIdx_lt x y z
  have h7 := (squeezeIn_facts (program := program)).keccakStateIdx_entry
  have hlen := (squeezeIn_facts (program := program)).squeezeInput_lt
  simp only [RealizedProgram.stateOf, RealizedProgram.StateSrc.expr]
  rw [RealizedProgram.evalE_ref (FalconHBase.refsOrdered (program := program)) _ _ hlen, (expr_squeezeIn (program := program)).2.2.2.1, RealizedProgram.evalE_reindex,
    h7 _ hj]
  exact evalE_state hs hj

/-- **A later squeeze's input is the previous permutation's output.** -/
theorem permStates_succ_zero (e : program.Env interp) {p : Fin 11} (hp : 2 ≤ (p : ℕ)) :
    permStates e p 0 = permStates e ⟨p - 1, by omega⟩ (Fin.last 24) := by
  unfold permStates FalconHNames.roundSrc
  simp only [Fin.val_zero, Fin.val_last, if_true, show (p : ℕ) ≠ 0 by omega,
    show (p : ℕ) ≠ 1 by omega, if_false, show (24 : ℕ) ≠ 0 by decide]

/-! ## The in-message flags -/

/-- **In-message flag `i`** (`message.in_message`), read in `FH`. -/
def flag (e : program.Env interp) (i : ℕ) : (interp 0).K :=
  program.evalE (program.reader e) 0 (.leaf N.messageInMessage) i

/-- A bit-typed source value of domain `H` (by its node) is `0` or `1` where the source program
holds. -/
theorem bool_of_bitTyped {e : program.Env interp} (hs : program.SourceSatAt e) {v : ℕ}
    (hv : v < program.values.length ∧ program.IsSourceValue v ∧
      (program.value v).typeSource = .node ∧ (program.value v).type = .bit)
    {i : ℕ} (hi : i < (program.value v).size) :
    program.evalE (program.reader e) 0 (.leaf v) i = 0 ∨
      program.evalE (program.reader e) 0 (.leaf v) i = 1 := by
  obtain ⟨hvl, hsrc, hts, hty⟩ := hv
  have h := hs.types v hvl hsrc hts i hi
  rw [hty] at h
  exact RealizedProgram.castElt_bool h



theorem flag_bool {e : program.Env interp} (hs : HashSat e) {i : ℕ} (hi : i < 136) :
    flag e i = 0 ∨ flag e i = 1 :=
  hs.bits N.messageInMessage (by simp) i
      (by rw [(flag_facts (program := program)).messageInMessage_size]; exact hi)

/-- In characteristic two, `x + 1 = 0` is `x = 1`. -/
theorem eq_one_of_add_one {x : (interp 0).K} (h : x + 1 = 0) : x = 1 :=
  (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq 1)

/-- **`h2p.shake.padding.monotone`**: a set flag's predecessor is set. -/
theorem flag_mono {e : program.Env interp} (hs : HashSat e) {i : ℕ} (hi : i < 135)
    (h : flag e (i + 1) = 1) : flag e i = 1 := by
  have h16 := (flag_facts (program := program)).flagsShiftIdx_entry
  have h17 := (flag_facts (program := program)).flagsIdx_entry
  have h18 := (flag_facts (program := program)).zeros135Idx_entry
  have hs16 := (flag_facts (program := program)).flagsShiftIdx_size
  have hc27 := (flag_facts (program := program)).padMonotoneZeros_const
  have hf27 := (flag_facts (program := program)).padMonotoneZeros_field
  have he27 := (flag_facts (program := program)).padMonotoneZeros_entry
  obtain ⟨tb, hb⟩ := (pred_padding (program := program)).1
  have hh := hs.preds N.padMonotone (padPred_mem (by simp))
  rw [hb] at hh
  have := holdsAt_equal0 hh i (by rw [RealizedProgram.exprLen_mul, RealizedProgram.exprLen_reindex, hs16]; exact hi)
  rw [evalE_const0 e hc27 hf27, he27 i hi, decodeH_zero, RealizedProgram.evalE_mul,
    RealizedProgram.evalE_add, RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex,
    h16 i hi, h17 i hi, h18 i hi, evalE_const0 e (squeezeIn_facts (program := program)).padOne_const
      (squeezeIn_facts (program := program)).padOne_field, (squeezeIn_facts
      (program := program)).padOne_entry,
    decodeH_one] at this
  change flag e (i + 1) * (flag e i + 1) = 0 at this
  rw [h, one_mul] at this
  exact eq_one_of_add_one this

/-- **`h2p.shake.padding.min`**: flag `39` (the nonce's last byte) is set. -/
theorem flag_39 {e : program.Env interp} (hs : HashSat e) : flag e 39 = 1 := by
  have h20 := (flag_facts (program := program)).minFlagIdx_entry
  have hs20 := (flag_facts (program := program)).minFlagIdx_size
  obtain ⟨tb, hb⟩ := (pred_padding (program := program)).2.2.1
  have hh := hs.preds N.padMin (padPred_mem (by simp))
  rw [hb] at hh
  have := holdsAt_equal0 hh 0 (by rw [RealizedProgram.exprLen_add, RealizedProgram.exprLen_reindex, hs20]; norm_num)
  rw [evalE_const0 e (squeezeIn_facts (program := program)).padZero_const (squeezeIn_facts
      (program := program)).padZero_field,
    (squeezeIn_facts (program := program)).padZero_entry, decodeH_zero, RealizedProgram.evalE_add,
    RealizedProgram.evalE_reindex, h20, evalE_const0 e (squeezeIn_facts
    (program := program)).padOne_const
      (squeezeIn_facts (program := program)).padOne_field, (squeezeIn_facts
      (program := program)).padOne_entry,
    decodeH_one] at this
  exact eq_one_of_add_one this

/-- **`h2p.shake.padding.max`**: flag `72` (past the maximum message) is clear. -/
theorem flag_72 {e : program.Env interp} (hs : HashSat e) : flag e 72 = 0 := by
  have h19 := (flag_facts (program := program)).maxFlagIdx_entry
  have hs19 := (flag_facts (program := program)).maxFlagIdx_size
  obtain ⟨tb, hb⟩ := (pred_padding (program := program)).2.1
  have hh := hs.preds N.padMax (padPred_mem (by simp))
  rw [hb] at hh
  have := holdsAt_equal0 hh 0 (by rw [RealizedProgram.exprLen_reindex, hs19]; norm_num)
  rw [evalE_const0 e (squeezeIn_facts (program := program)).padZero_const (squeezeIn_facts
      (program := program)).padZero_field,
    (squeezeIn_facts (program := program)).padZero_entry, decodeH_zero,
    RealizedProgram.evalE_reindex, h19]
    at this
  exact this

/-- The set flags are downward closed. -/
theorem flag_down {e : program.Env interp} (hs : HashSat e) {i j : ℕ} (hij : i ≤ j)
    (hj : j < 136) (h : flag e j = 1) : flag e i = 1 := by
  induction j, hij using Nat.le_induction with
  | base => exact h
  | succ k hik ih => exact ih (by omega) (flag_mono hs (by omega) h)

/-- **The in-message flags are the prefix of length `40 + lenOf`** (`padding.monotone`, `min`,
`max`): flag `i` is set exactly below `40 + L`, `L ≤ 32` the length the flags encode. -/
theorem flag_iff {e : program.Env interp} (hs : HashSat e) {i : ℕ} (hi : i < 136) :
    flag e i = 1 ↔ i < 40 + lenOf (program.reader e) := by
  have hex : ∃ k, k < 136 ∧ flag e k ≠ 1 := ⟨72, by norm_num, by rw [flag_72 hs]; exact zero_ne_one⟩
  classical
  set m := Nat.find hex with hm
  have hm136 : m < 136 := (Nat.find_spec hex).1
  have hmclear : flag e m ≠ 1 := (Nat.find_spec hex).2
  have hbelow : ∀ k < m, flag e k = 1 := fun k hk => by
    have := Nat.find_min hex hk
    exact not_not.1 (not_and.1 this (by omega))
  have habove : ∀ k, m ≤ k → k < 136 → flag e k ≠ 1 := fun k hk hk' h =>
    hmclear (flag_down hs hk hk' h)
  have hm72 : m ≤ 72 := Nat.find_min' hex ⟨by norm_num, by rw [flag_72 hs]; exact zero_ne_one⟩
  have hm40 : 40 ≤ m := by
    by_contra hlt
    exact hmclear (flag_down hs (by omega) (by norm_num) (flag_39 hs))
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
  have hlen : lenOf (program.reader e) = m - 40 := by
    unfold lenOf
    change min 32 ((Finset.univ.filter fun k : Fin 136 => flag e k = 1).card - 40) = _
    rw [hcard]
    omega
  rw [hlen]
  constructor
  · intro h
    by_contra hk
    exact habove i (by omega) hi h
  · intro h
    exact hbelow i (by omega)

/-! ## The absorbed block -/



/-- **Bit `j` of the hash buffer**: the nonce's `320` bits, then the message part's `768`. -/
def bufBit (e : program.Env interp) (j : ℕ) : (interp 0).K :=
  if j < 320 then program.evalE (program.reader e) 0 (.leaf N.nonce) j
  else program.evalE (program.reader e) 0 (.leaf N.message) (j - 320)

/-- A constant of domain `H` padding a value reads `0` past it. -/
theorem evalE_concat0 (e : program.Env interp) {v n : ℕ} (hn : (program.value v).size = n)
    {j : ℕ} (hj : n ≤ j) (hj' : j ≤ n) :
    program.evalE (program.reader e) 0 (.concat (.leaf v) (.leaf N.padZero)) j = 0 := by
  rw [RealizedProgram.evalE_concat, RealizedProgram.exprLen_leaf, hn, if_neg (by omega),
    show j - n = 0 by omega, evalE_const0 e (squeezeIn_facts (program := program)).padZero_const
      (squeezeIn_facts (program := program)).padZero_field, (squeezeIn_facts
      (program := program)).padZero_entry]
  exact decodeH_zero

theorem evalE_ref0 (e : program.Env interp) {j : ℕ} (hj : j < 1088) :
    program.evalE (program.reader e) 0 (.ref N.bufferInput) j = bufBit e j := by
  have h4 := (absorb_facts (program := program)).keccakRateIdx_entry
  have hs45 := (absorb_facts (program := program)).nonce_size
  have hs46 := (absorb_facts (program := program)).message_size
  rw [RealizedProgram.evalE_ref (FalconHBase.refsOrdered (program := program)) _ _ (hashExpr_lt
      (by simp)),
    (expr_absorb (program := program)).1,
    show RealizedProgram.Expr.concat (.leaf N.nonce) (.leaf N.message) =
      RealizedProgram.concatR (.leaf N.nonce) [.leaf N.message] from rfl, bufBit]
  by_cases h : j < 320
  · rw [if_pos h, RealizedProgram.evalE_wiring_part _ _ _ _ _ (j := 0) (k := j) (by simp)
      (by simp [RealizedProgram.exprLen_leaf, hs45, h]) (by simp [h4 j hj, RealizedProgram.partBase])]
    rfl
  · rw [if_neg h, RealizedProgram.evalE_wiring_part _ _ _ _ _ (j := 1) (k := j - 320) (by simp)
      (by simp [RealizedProgram.exprLen_leaf, hs46]; omega)
      (by simp [h4 j hj, RealizedProgram.partBase, RealizedProgram.exprLen_leaf, hs45]; omega)]
    rfl

theorem evalE_ref1 (e : program.Env interp) {j : ℕ} (hj : j < 1088) :
    program.evalE (program.reader e) 0 (.ref N.buffer) j = bufBit e j := by
  rw [RealizedProgram.evalE_ref (FalconHBase.refsOrdered (program := program)) _ _ (hashExpr_lt
      (by simp)), (expr_absorb (program := program)).2.1, RealizedProgram.evalE_reindex,
    (absorb_facts (program := program)).keccakRateIdx_entry j hj, evalE_ref0 e hj]

/-- **The absorbed block** (`absorbed`): the buffer's `1088` bits, then the capacity's zeros. -/
theorem evalE_absorbed (e : program.Env interp) {j : ℕ} (hj : j < 1600) :
    program.evalE (program.reader e) 0 (.ref N.absorbed) j =
        if j < 1088 then bufBit e j else 0 := by
  have h6 := (absorb_facts (program := program)).keccakRateIdx_entry
  have hs6 := (absorb_facts (program := program)).keccakRateIdx_size
  have h1 := (absorb_facts (program := program)).zeros512_entries
  have hc := (absorb_facts (program := program)).padConsts_const
  rw [RealizedProgram.evalE_ref (FalconHBase.refsOrdered (program := program)) _ _ (hashExpr_lt
      (by simp)), (expr_absorb (program := program)).2.2.1, RealizedProgram.evalE_reindex,
    RealizedProgram.evalE_reindex, (squeezeIn_facts (program := program)).keccakStateIdx_entry j hj,
    (squeezeIn_facts (program := program)).keccakStateIdx_entry j hj,
    RealizedProgram.evalE_concat, RealizedProgram.exprLen_reindex, hs6]
  split_ifs with h
  · rw [RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex, h6 j h, h6 j h, evalE_ref1 e h]
  · rw [evalE_const0 e (hc N.zeros512 (by simp)).1 (hc N.zeros512 (by simp)).2, h1,
      List.getD_eq_getElem?_getD,
      List.getElem?_replicate,
      if_pos (by omega), Option.getD_some]
    exact decodeH_zero

/-- **The shifted flags** (`padShiftedFlags`): `1` at byte `0`, then flag `i − 1`. -/
theorem evalE_shiftedFlags (e : program.Env interp) {i : ℕ} (hi : i < 136) :
    program.evalE (program.reader e) 0 (.ref N.padShiftedFlags) i =
      if i = 0 then 1 else flag e (i - 1) := by
  rw [RealizedProgram.evalE_ref (FalconHBase.refsOrdered (program := program)) _ _ (hashExpr_lt
      (by simp)), (expr_absorb (program := program)).2.2.2.1, RealizedProgram.evalE_reindex,
    (absorb_facts (program := program)).run136Idx_entry i hi, RealizedProgram.evalE_concat,
    RealizedProgram.exprLen_leaf,
    (squeezeIn_facts (program := program)).padOne_size]
  split_ifs with h1 h2 h2
  · rw [h2, evalE_const0 e (squeezeIn_facts (program := program)).padOne_const
      (squeezeIn_facts (program := program)).padOne_field, (squeezeIn_facts
      (program := program)).padOne_entry]
    exact decodeH_one
  · omega
  · omega
  · rw [RealizedProgram.evalE_reindex,
      (flag_facts (program := program)).flagsIdx_entry (i - 1) (by omega)]
    rfl

/-- **The subfield's generator** `g` of `FH`'s selection field (`HField.sel`). -/
abbrev gH : FH.K := (HField.sel (FH := FH)).g

/-- **Entry `j` of the labels `selectLabels` decodes to `g^j`** (`FalconHConsts.gpow`). -/
theorem decodeH_gpow : ∀ j < 512,
    (interp 0).decode ((program.constEntries N.selectLabels).getD j 0) = (gH (FH := FH)) ^ j :=
  FalconHConsts.gpow

/-- **The packed buffer byte `i`** (`padPackedBytes`): `Σ_t bit(8 i + t) g^t`, `g` the subfield's
generator (the byte basis `padByteBasis`, the first entries of the labels `selectLabels`). -/
theorem evalE_packedBytes (e : program.Env interp) {i : ℕ} (hi : i < 136) :
    program.evalE (program.reader e) 0 (.ref N.padPackedBytes) i =
      ∑ t : Fin 8, bufBit e (8 * i + t) * gH ^ (t : ℕ) := by
  have h6 := (absorb_facts (program := program)).keccakRateIdx_entry
  have h22 := (absorb_facts (program := program)).byteBitRepIdx_entry
  have h28 := (absorb_facts (program := program)).padByteBasis_entry
  have hc := (absorb_facts (program := program)).padConsts_const
  rw [RealizedProgram.evalE_ref (FalconHBase.refsOrdered (program := program)) _ _ (hashExpr_lt
      (by simp)), (expr_absorb (program := program)).2.2.2.2, RealizedProgram.evalE_apply_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  have ht := t.isLt
  rw [RealizedProgram.evalE_mul, RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex, RealizedProgram.evalE_reindex,
    h6 (i * 8 + t) (by omega), h6 (i * 8 + t) (by omega), evalE_ref1 e (by omega), h22 i hi t ht,
    evalE_const0 e (hc N.padByteBasis (by simp)).1 (hc N.padByteBasis (by simp)).2, h28 t ht,
    decodeH_gpow t (by omega), show i * 8 + (t : ℕ) = 8 * i + t by ring]

variable (program) in
/-- **Entry `i` of a constant of domain `H`**, decoded in `FH`. -/
abbrev constH (v i : ℕ) : (interp 0).K :=
  (interp 0).decode ((program.constEntries v).getD i 0)

/-- **The packed byte of the suffix**: `0x1F` packed (`g^0 + … + g^4`), entry `i < 135` of the
suffix bits `padSuffixBits`. -/
theorem constH_suffixBits {i : ℕ} (hi : i < 135) :
    constH program N.padSuffixBits i =
      ∑ t : Fin 8, Bits.constBit (K := (interp 0).K) 0x1F t * gH ^ (t : ℕ) := by
  rw [constH, (absorb_facts (program := program)).padSuffixBits_entry i hi, decodeH_xor,
      decodeH_xor,
    decodeH_xor, decodeH_xor, decodeH_gpow 0 (by norm_num),
    decodeH_gpow 1 (by norm_num), decodeH_gpow 2 (by norm_num),
    decodeH_gpow 3 (by norm_num), decodeH_gpow 4 (by norm_num)]
  simp only [Fin.sum_univ_eight, Bits.constBit]
  norm_num

/-- **The packed byte `0x80`** (`g^7`), entry `135` of the final bit `padFinalBit`; its other
entries `0`. -/
theorem constH_finalBit {i : ℕ} (hi : i < 136) :
    constH program N.padFinalBit i =
      ∑ t : Fin 8,
        Bits.constBit (K := (interp 0).K) (if i = 135 then 0x80 else 0) t * gH ^ (t : ℕ) := by
  by_cases h : i = 135
  · subst h
    rw [constH, (absorb_facts (program := program)).padFinalBit_last, decodeH_gpow 7 (by norm_num),
      if_pos rfl]
    simp only [Fin.sum_univ_eight, Bits.constBit]
    norm_num
  · rw [constH, (absorb_facts (program := program)).padFinalBit_entry i (by omega), decodeH_zero,
      if_neg h]
    simp [Bits.constBit]

/-- **`h2p.shake.padding.suffix`** at byte `i`: where the shifted flag and the flag differ, the
packed byte is `0x1F`. -/
theorem suffix_eq {e : program.Env interp} (hs : HashSat e) {i : ℕ} (hi : i < 136) :
    ((if i = 0 then 1 else flag e (i - 1)) + flag e i) *
      ((∑ t : Fin 8, bufBit e (8 * i + t) * gH ^ (t : ℕ)) + constH program N.padSuffixBits i) =
          0 := by
  have h21 := (absorb_facts (program := program)).run136Idx_size
  have h30 := (absorb_facts (program := program)).padZeros136_entry
  have hc := (absorb_facts (program := program)).padConsts_const
  obtain ⟨tb, hb⟩ := (pred_padding (program := program)).2.2.2.1
  have hh := hs.preds N.padSuffix (padPred_mem (by simp))
  rw [hb] at hh
  have := holdsAt_equal0 hh i (by
    rw [RealizedProgram.exprLen_mul, RealizedProgram.exprLen_add,
        RealizedProgram.exprLen_ref (FalconHBase.refsOrdered (program := program)) (hashExpr_lt
        (by simp)),
      (expr_absorb (program := program)).2.2.2.1, RealizedProgram.exprLen_reindex, h21]
    exact hi)
  rw [evalE_const0 e (hc N.padZeros136 (by simp)).1 (hc N.padZeros136 (by simp)).2, h30 i hi,
      decodeH_zero,
    RealizedProgram.evalE_mul, RealizedProgram.evalE_add, RealizedProgram.evalE_add,
    evalE_shiftedFlags e hi, evalE_packedBytes e hi,
    evalE_const0 e (hc N.padSuffixBits (by simp)).1 (hc N.padSuffixBits (by simp)).2] at this
  exact this

/-- **`h2p.shake.padding.zeros`** at byte `i`: where the shifted flag is clear, the packed byte is
`0`, or `0x80` at the last byte. -/
theorem zeros_eq {e : program.Env interp} (hs : HashSat e) {i : ℕ} (hi : i < 136) :
    ((if i = 0 then 1 else flag e (i - 1)) + 1) *
      ((∑ t : Fin 8, bufBit e (8 * i + t) * gH ^ (t : ℕ)) + constH program N.padFinalBit i) =
          0 := by
  have h23 := (absorb_facts (program := program)).byteConstZeroIdx_entry
  have h21 := (absorb_facts (program := program)).run136Idx_size
  have h30 := (absorb_facts (program := program)).padZeros136_entry
  have hc := (absorb_facts (program := program)).padConsts_const
  obtain ⟨tb, hb⟩ := (pred_padding (program := program)).2.2.2.2
  have hh := hs.preds N.padZeros (padPred_mem (by simp))
  rw [hb] at hh
  have := holdsAt_equal0 hh i (by
    rw [RealizedProgram.exprLen_mul, RealizedProgram.exprLen_add,
        RealizedProgram.exprLen_ref (FalconHBase.refsOrdered (program := program)) (hashExpr_lt
        (by simp)),
      (expr_absorb (program := program)).2.2.2.1, RealizedProgram.exprLen_reindex, h21]
    exact hi)
  rw [evalE_const0 e (hc N.padZeros136 (by simp)).1 (hc N.padZeros136 (by simp)).2, h30 i hi,
      decodeH_zero,
    RealizedProgram.evalE_mul, RealizedProgram.evalE_add, RealizedProgram.evalE_add,
    evalE_shiftedFlags e hi, evalE_packedBytes e hi,
    RealizedProgram.evalE_reindex, RealizedProgram.evalE_mul, RealizedProgram.evalE_reindex, h23 i hi, evalE_selector,
    one_mul, evalE_const0 e (squeezeIn_facts (program := program)).padOne_const
      (squeezeIn_facts (program := program)).padOne_field, (squeezeIn_facts
      (program := program)).padOne_entry,
    decodeH_one, evalE_const0 e (hc N.padFinalBit (by simp)).1 (hc N.padFinalBit
    (by simp)).2] at this
  exact this

/-- **Bytes packed in the subfield basis are injective** (`g^0, …, g^7` linearly independent over
`GF(2)`, `HField.e_li`): two Boolean bytes with the same packing are equal. -/
theorem bits_eq_of_packed {u v : Fin 8 → (interp 0).K} (hu : ∀ t, u t = 0 ∨ u t = 1)
    (hv : ∀ t, v t = 0 ∨ v t = 1)
    (h : ∑ t : Fin 8, u t * gH ^ (t : ℕ) = ∑ t : Fin 8, v t * gH ^ (t : ℕ)) : u = v := by
  let : Algebra (ZMod 2) (interp 0).K := ZMod.algebra _ 2
  have hli : LinearIndependent (ZMod 2) fun t : Fin 8 => (HField.sel (FH := FH)).e
      (Fin.castLE (by norm_num) t) :=
    (HField.e_li (FH := FH)).comp _ (Fin.castLE_injective _)
  have hsum : ∀ w : Fin 8 → (interp 0).K, (∀ t, w t = 0 ∨ w t = 1) →
      ∑ t : Fin 8, w t * gH ^ (t : ℕ) = ∑ t : Fin 8,
        if decide (w t = 1) then (HField.sel (FH := FH)).e (Fin.castLE (by norm_num) t)
        else 0 := by
    intro w hw
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [HField.e_eq]
    rcases hw t with h0 | h1
    · rw [h0, zero_mul, if_neg (by simp)]
    · rw [h1, one_mul, if_pos (by simp)]
      rfl
  have hb := boolSum_injective hli (((hsum u hu).symm.trans h).trans (hsum v hv))
  funext t
  have ht := congrFun hb t
  rcases hu t with h0 | h1 <;> rcases hv t with h0' | h1'
  · rw [h0, h0']
  · simp [h0, h1'] at ht
  · simp [h1, h0'] at ht
  · rw [h1, h1']


/-- **The source program gives what the hash's lemmas read** (`HashSat`). -/
theorem _root_.GordieHowe.RealizedProgram.SourceSatAt.hashSat {e : program.Env interp}
    (hs : program.SourceSatAt e) : Falcon512.HashSat e where
  preds q hq := hs.preds _ (RealizedProgram.predicate_mem (Falcon512.shake_source
      (program := program) hq).1)
    (Falcon512.shake_source (program := program) hq).2
  bits v hv i hi := by
    rcases hv with rfl | rfl | rfl
    · exact Falcon512.bool_of_bitTyped hs (Falcon512.FalconHHash.buf_facts (program := program)).1 hi
    · exact Falcon512.bool_of_bitTyped hs (Falcon512.FalconHHash.buf_facts (program := program)).2 hi
    · exact Falcon512.bool_of_bitTyped hs (Falcon512.FalconHHash.flag_facts
        (program := program)).messageInMessage_bitTyped hi

/-- **The buffer's bits are bits** where the source program holds. -/
theorem bufBit_bool {e : program.Env interp} (hs : HashSat e) {j : ℕ} (hj : j < 1088) :
    bufBit e j = 0 ∨ bufBit e j = 1 := by
  unfold bufBit
  split_ifs with h
  · exact hs.bits N.nonce (by simp) _
      (by rw [(absorb_facts (program := program)).nonce_size]; exact h)
  · exact hs.bits N.message (by simp) _
      (by rw [(absorb_facts (program := program)).message_size]; omega)

/-- **The padding byte at buffer byte `i ≥ 40 + L`**: the suffix `0x1F` at `40 + L`, `0x80` at the
last byte, `0` between. -/
def padConst (len i : ℕ) : ℕ := if i = len then 0x1F else if i = 135 then 0x80 else 0

theorem constBit_bool (c t : ℕ) : Bits.constBit (K := (interp 0).K) c t = 0 ∨
    Bits.constBit (K := (interp 0).K) c t = 1 := by
  unfold Bits.constBit
  split_ifs
  · exact .inr rfl
  · exact .inl rfl

/-- In characteristic two, `a + b = 0` is `a = b`. -/
theorem eq_of_add_eq_zero {a b : (interp 0).K} (h : a + b = 0) : a = b :=
  (eq_neg_of_add_eq_zero_left h).trans (CharTwo.neg_eq b)

/-- **The buffer past the message is the padding** (`padding.suffix`, `padding.zeros`): byte
`i ≥ 40 + L` of the buffer has the bits of `padConst`. -/
theorem bufBit_pad {e : program.Env interp} (hs : HashSat e) {i : ℕ} (hi : i < 136)
    (hle : 40 + lenOf (program.reader e) ≤ i) (t : Fin 8) :
    bufBit e (8 * i + t) = Bits.constBit (padConst (40 + lenOf (program.reader e)) i) t := by
  set len := 40 + lenOf (program.reader e) with hlen
  have hL := lenOf_le (program.reader e)
  have hfi : flag e i = 0 := by
    rcases flag_bool hs hi with h | h
    · exact h
    · exact absurd ((flag_iff hs hi).1 h) (by omega)
  have hbits : ∀ c : ℕ, (∑ s : Fin 8, bufBit e (8 * i + s) * gH ^ (s : ℕ)) =
      (∑ s : Fin 8, Bits.constBit (K := (interp 0).K) c s * gH ^ (s : ℕ)) →
      bufBit e (8 * i + t) = Bits.constBit c t := fun c h =>
    congrFun (bits_eq_of_packed (fun s => bufBit_bool hs (by have := s.isLt; omega))
      (fun s => constBit_bool c s) h) t
  by_cases heq : i = len
  · have hprev : flag e (i - 1) = 1 := (flag_iff hs (by omega)).2 (by omega)
    have h := suffix_eq hs hi
    rw [if_neg (by omega), hprev, hfi, add_zero, one_mul, constH_suffixBits (by omega)] at h
    rw [show padConst len i = 0x1F by unfold padConst; rw [if_pos heq]]
    exact hbits _ (eq_of_add_eq_zero h)
  · have hprev : flag e (i - 1) = 0 := by
      rcases flag_bool hs (show i - 1 < 136 by omega) with h | h
      · exact h
      · exact absurd ((flag_iff hs (by omega)).1 h) (by omega)
    have h := zeros_eq hs hi
    rw [if_neg (by omega), hprev, zero_add, one_mul, constH_finalBit hi] at h
    rw [show padConst len i = if i = 135 then 0x80 else 0 by unfold padConst; rw [if_neg heq]]
    exact hbits _ (eq_of_add_eq_zero h)

/-- **The hash's input bytes**: the first `40 + L` bytes of the buffer, the nonce's then the
message's (`L = lenOf`), byte `i` the bits `8 i, …, 8 i + 7`. -/
def bufInput (e : program.Env interp) :
    Fin (40 + lenOf (program.reader e)) → BitWires (interp 0).K 8 :=
  fun i b => bufBit e (8 * i + b)

/-- `0` xor a bit is the bit. -/
theorem bxor_zero_left {K : Type*} [Field K] (b : K) : Bits.bxor 0 b = b := by
  unfold Bits.bxor
  ring

/-- **The absorbed block is the padded input** (`Shake256.xorinBlock` of the padded bytes into the
zero state): the buffer's first `40 + L` bytes are the input, the padding predicates make the rest
FIPS 202's `pad10*1` with SHAKE256's suffix (`bufBit_pad`), and the capacity is zero. -/
theorem absorbed_eq {e : program.Env interp} (hs : HashSat e) :
    permStates e 0 0 = Shake256.xorinBlock Shake256.SpongeSpec.shake256 (fun _ _ _ => 0)
      (Shake256.paddedByte Shake256.SpongeSpec.shake256 (bufInput e) 0) := by
  have hsrc : N.roundSrc 0 0 = .ref N.absorbed := rfl
  have hL := lenOf_le (program.reader e)
  funext x y z
  have hk := RealizedProgram.keccakIdx_lt x y z
  unfold permStates
  rw [hsrc]
  simp only [RealizedProgram.stateOf, RealizedProgram.StateSrc.expr]
  rw [evalE_absorbed e hk]
  unfold Shake256.xorinBlock
  dsimp only
  have hkL : RealizedProgram.keccakIdx x y z = 8 * (8 * ((x : ℕ) + 5 * y) + (z : ℕ) / 8) + (z : ℕ) % 8 := by
    unfold RealizedProgram.keccakIdx
    omega
  have hrate : Shake256.SpongeSpec.shake256.rate = 136 := rfl
  have hsuf : Shake256.SpongeSpec.shake256.suffix = 31 := rfl
  have habs : Shake256.absorbBlocks Shake256.SpongeSpec.shake256
      (40 + lenOf (program.reader e)) = 1 := by
    unfold Shake256.absorbBlocks
    rw [hrate]
    omega
  simp only [hrate]
  split_ifs with h1 h2 h2
  · rw [bxor_zero_left (K := (interp 0).K)]
    set i := 8 * ((x : ℕ) + 5 * y) + (z : ℕ) / 8 with hi
    have hi136 : i < 136 := by omega
    unfold Shake256.paddedByte
    simp only [habs, hrate, hsuf, Nat.mul_zero, Nat.zero_add, Nat.sub_self, and_true]
    rw [hkL]
    by_cases hlt : i < 40 + lenOf (program.reader e)
    · rw [if_neg (by omega), dif_pos hlt]
      simp only [bufInput, hi]
    · have hpad := bufBit_pad hs hi136 (by omega) ⟨(z : ℕ) % 8, Nat.mod_lt _ (by norm_num)⟩
      rw [hpad]
      unfold padConst
      by_cases heq : i = 40 + lenOf (program.reader e)
      · rw [if_pos heq, if_neg (by omega), dif_neg hlt, if_pos heq]
        rfl
      · rw [if_neg heq]
        by_cases h135 : i = 135
        · rw [if_pos h135, if_pos h135, dif_neg hlt, if_neg heq]
          change _ = Bits.bxor (Bits.constBit 0 _) (Bits.constBit 128 _)
          rw [show Bits.constBit (K := (interp 0).K) 0 ((z : ℕ) % 8) = 0 by
            simp [Bits.constBit], bxor_zero_left]
        · rw [if_neg h135, if_neg h135, dif_neg hlt, if_neg heq]
          rfl
  · exfalso
    unfold RealizedProgram.keccakIdx at h1
    omega
  · exfalso
    unfold RealizedProgram.keccakIdx at h1
    omega
  · rfl

/-! ## The squeezed stream -/

/-- **The byte order of a sample**: Falcon reads sample `i` from bytes `2 i`, `2 i + 1` big-endian,
so bit `b < 8` of the sample is bit `b` of the second byte (`8 + b` of the pair), bit `b ≥ 8` bit
`b − 8` of the first. -/
def swapBit (b : ℕ) : ℕ := if b < 8 then b + 8 else b - 8

/-- **The pattern of a sample's two bytes** in the stream's index maps, from position `o`. -/
def swapPat (o : ℕ) : List RealizedProgram.RepRun :=
  [⟨(o + 8, 1, 8), (16, 0, 0)⟩, ⟨(o, 1, 8), (16, 0, 0)⟩]

theorem expand_swap_succ (o n : ℕ) : (RealizedProgram.IdxSeg.rep (swapPat o) (n + 1)).expand =
    (RealizedProgram.IdxSeg.rep (swapPat o) n).expand ++ [(o + 8 + 16 * n, 1, 8), (o + 16 * n, 1, 8)] := by
  simp only [RealizedProgram.IdxSeg.expand, List.range_succ, List.flatMap_append, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, swapPat, List.map_cons, List.map_nil, RealizedProgram.IdxSeg.shift]
  congr 2 <;> simp <;> omega

theorem size_expand_swap (o : ℕ) : ∀ n : ℕ,
    RealizedProgram.IndexMap.size (RealizedProgram.IdxSeg.rep (swapPat o) n).expand = 16 * n
  | 0 => rfl
  | n + 1 => by
    rw [expand_swap_succ, RealizedProgram.IndexMap.size_append, size_expand_swap o n]
    simp [RealizedProgram.IndexMap.size]
    ring

/-- **Entry `16 r + b` of the repeated sample pattern** is position `o + 16 r + swapBit b`. -/
theorem entry_expand_swap (o : ℕ) : ∀ {n r b : ℕ}, r < n → b < 16 →
    RealizedProgram.IndexMap.entry (RealizedProgram.IdxSeg.rep (swapPat o) n).expand (16 * r + b) =
      o + 16 * r + swapBit b
  | 0, _, _, h, _ => absurd h (by omega)
  | n + 1, r, b, hr, hb => by
    rw [expand_swap_succ, RealizedProgram.IndexMap.entry_append, size_expand_swap]
    by_cases hrn : r < n
    · rw [if_pos (by omega)]
      exact entry_expand_swap o hrn hb
    · obtain rfl : r = n := by omega
      rw [if_neg (by omega), show 16 * r + b - 16 * r = b by omega]
      unfold swapBit
      by_cases hb8 : b < 8
      · rw [RealizedProgram.IndexMap.entry, if_pos hb8, if_pos hb8]
        omega
      · rw [RealizedProgram.IndexMap.entry, if_neg hb8, RealizedProgram.IndexMap.entry, if_pos (by omega), if_neg hb8]
        omega

/-- Entry of the sample pattern at a stream position inside its window. -/
theorem entry_swap_window (o : ℕ) {n s : ℕ} (hs : s < 16 * n) :
    RealizedProgram.IndexMap.entry (RealizedProgram.IdxSeg.rep (swapPat o) n).expand s =
      o + 16 * (s / 16) + swapBit (s % 16) := by
  have h := entry_expand_swap o (n := n) (r := s / 16) (b := s % 16) (by omega)
    (Nat.mod_lt _ (by norm_num))
  rwa [show 16 * (s / 16) + s % 16 = s by omega] at h

/-- **The stream's index map by its segments**: the first view's `68` samples, then the other
views' `649` read one after another from its end (`1600`). Gives `selectStreamIdx_entry`. -/
theorem idx_stream_entry {m : RealizedProgram.IndexMap}
    (hm : m = RealizedProgram.IndexMap.ofSegs [.rep (swapPat 0) 68, .rep (swapPat 1600) 649]) :
    ∀ i < 717, ∀ b < 16, m.entry (16 * i + b) =
      (if i < 68 then 0 else 1600 + 1088 * (i / 68 - 1)) +
        (16 * (i % 68) + if b < 8 then b + 8 else b - 8) := by
  intro i hi b hb
  rw [show (if b < 8 then b + 8 else b - 8) = swapBit b from rfl, hm]
  simp only [RealizedProgram.IndexMap.ofSegs_cons, RealizedProgram.IndexMap.ofSegs_nil, List.append_nil]
  rw [RealizedProgram.IndexMap.entry_append, size_expand_swap]
  by_cases h : i < 68
  · rw [if_pos (by omega : 16 * i + b < 16 * 68), if_pos h, entry_swap_window 0 (by omega),
      show (16 * i + b) % 16 = b by omega]
    omega
  · rw [if_neg (by omega : ¬ 16 * i + b < 16 * 68), if_neg h, entry_swap_window 1600 (by omega),
      show (16 * i + b - 16 * 68) % 16 = b by omega]
    omega

theorem swapBit_lt {b : ℕ} (hb : b < 16) : swapBit b < 16 := by
  unfold swapBit
  split_ifs <;> omega

/-- **The stream** (`selectStream`, the wiring view of the eleven output views): bit `b` of sample
`i` is bit `16 (i mod 68) + swapBit b` of view `i / 68` (`RealizedProgram.evalE_wiring_part`). -/
theorem evalE_stream (e : program.Env interp) {i b : ℕ} (hi : i < 717) (hb : b < 16) :
    program.evalE (program.reader e) 0 (.ref N.selectStream) (16 * i + b) =
      program.evalE (program.reader e) 0 (.leaf (N.viewVal (i / 68)))
        (16 * (i % 68) + swapBit b) := by
  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, s10⟩ := (view_sizes (program := program))
  rw [RealizedProgram.evalE_ref (FalconHBase.refsOrdered (program := program)) _ _
    (hashExpr_lt (by simp)), (expr_stream (program := program))]
  have hsw := swapBit_lt hb
  have hent := selectStreamIdx_entry (program := program) i hi b hb
  rw [show (if b < 8 then b + 8 else b - 8) = swapBit b from rfl] at hent
  generalize hQ : i / 68 = q
  have hq : q < 11 := by omega
  rw [RealizedProgram.evalE_wiring_part _ _ _ _ _ (j := q) (k := 16 * (i % 68) + swapBit b)
    (by simp; omega)
    (by interval_cases q <;> simp [RealizedProgram.exprLen_leaf, s0, s1, s2, s3, s4, s5, s6, s7, s8,
      s9, s10] <;> omega)
    (by rw [hent]; interval_cases q <;> simp only [RealizedProgram.partBase, List.take,
      List.map, List.sum_cons, List.sum_nil, RealizedProgram.exprLen_leaf, s0, s1, s2, s3, s4, s5,
      s6, s7, s8, s9, s10] <;> split_ifs <;> omega)]
  interval_cases q <;> rfl

/-- A bit read in an equal field identifier is the bit there. -/
theorem castElt_ofBool {a b : ℕ} (h : a = b) (c : Bool) :
    (RealizedProgram.castElt ((interp a).ofBool c) : (interp b).K) = (interp b).ofBool c := by
  subst h
  exact RealizedProgram.castElt_self _



/-- **A view reads the permutation's output**: bit `j` of view `k` is bit `j` of permutation
`k`'s output state (`h2p.shake.state` is the absorb permutation's, `evalE_state`). -/
theorem evalE_view {e : program.Env interp} (hs : HashSat e) {k : ℕ} (hk : k < 11)
    {j : ℕ} (hj : j < zslot k) :
    program.evalE (program.reader e) 0 (.leaf (N.viewVal k)) j =
      program.evalE (program.reader e) 0 (.leaf (N.outVal k 23)) j := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · rw [viewVal_zero (program := program), ← absorbLastOutput_eq (program := program)]
    exact evalE_state hs (by simpa [zslot] using hj)
  · obtain ⟨k', rfl⟩ : ∃ k' : ℕ, k = k' + 1 := ⟨k - 1, by omega⟩
    have hk' : k' < 10 := by omega
    obtain ⟨hV, hS, hW⟩ := (view_kinds (program := program)) ⟨k', hk'⟩
    obtain ⟨h0, h1, h2, e0, e1, e2, hf⟩ := (view_sel (program := program))
    obtain ⟨hfV, hfS, hszS, hszV⟩ := hf ⟨k', hk'⟩
    simp only at hV hS hW hfV hfS hszS hszV
    have hz : zslot (k' + 1) ≤ 1088 := by
      unfold zslot
      rw [if_neg (by omega)]
      split_ifs
      · norm_num
      · norm_num
    rw [RealizedProgram.evalE_leaf, RealizedProgram.evalE_leaf, RealizedProgram.reader_of_bits_of_priv e hV hW,
      RealizedProgram.reader_of_bits_of_priv e hS hW, castElt_ofBool hfV, castElt_ofBool hfS, hszS, h0,
      show 1600 / 100 = 16 from rfl, hszV, e0 _ (by omega)]
    by_cases h9 : k' + 1 = 10
    · rw [if_pos h9, h2, show zslot (k' + 1) = 592 by unfold zslot; simp [h9]] at *
      rw [show 592 / 37 = 16 from rfl, e2 _ (by omega)]
    · rw [if_neg h9, h1, show zslot (k' + 1) = 1088 by unfold zslot; simp [h9]] at *
      rw [show 1088 / 68 = 16 from rfl, e1 _ (by omega)]

/-! ## The sponge view -/

/-- **The output state of permutation `j`** (`0` past the eleventh). -/
def finOf (e : program.Env interp) (j : ℕ) : State (interp 0).K :=
  if h : j < 11 then permStates e ⟨j, h⟩ (Fin.last 24) else fun _ _ _ => 0

/-- **SHAKE256 of `40 + L ≤ 72` bytes, squeezing `1434`, runs eleven permutations**: one absorb,
ten squeezes. -/
theorem numBlocks_eq {L : ℕ} (hL : L ≤ 32) :
    Shake256.numBlocks Shake256.SpongeSpec.shake256 (40 + L) (2 * falcon512.S) = 11 := by
  have hsq : Shake256.squeezeBlocks Shake256.SpongeSpec.shake256 (2 * falcon512.S) = 10 := by
    decide
  unfold Shake256.numBlocks Shake256.absorbBlocks
  rw [hsq]
  change (40 + L) / 136 + 1 + 10 = 11
  omega

/-- **The input of permutation `j` is the sponge's**: the padded block xored into the zero state
for the absorb permutation (`absorbed_eq`), the previous permutation's output for a squeeze. -/
theorem inputOf_eq {e : program.Env interp} (hs : HashSat e) {n j : ℕ}
    (hn : n = 11) (hj : j < 11) :
    Shake256.inputOf Shake256.SpongeSpec.shake256 (bufInput e) (fun k : Fin n => finOf e k) j =
      permStates e ⟨j, hj⟩ 0 := by
  have hL := lenOf_le (program.reader e)
  have habs : Shake256.absorbBlocks Shake256.SpongeSpec.shake256
      (40 + lenOf (program.reader e)) = 1 := by
    unfold Shake256.absorbBlocks
    change (40 + lenOf (program.reader e)) / 136 + 1 = 1
    omega
  unfold Shake256.inputOf
  rw [habs]
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · rw [if_pos (by norm_num)]
    change _ = permStates e 0 0
    rw [absorbed_eq hs]
    congr 1
  · rw [if_neg (by omega)]
    unfold Shake256.priorOf
    rw [dif_pos ⟨hj0, by omega⟩]
    change finOf e (j - 1) = _
    unfold finOf
    rw [dif_pos (by omega)]
    rcases Nat.lt_or_ge j 2 with h2 | h2
    · obtain rfl : j = 1 := by omega
      exact (permStates_one_zero hs).symm
    · exact (permStates_succ_zero e (p := ⟨j, hj⟩) h2).symm

theorem bufInput_bool {e : program.Env interp} (hs : HashSat e)
    (i : Fin (40 + lenOf (program.reader e))) : Bits.AllBool (bufInput e i) := fun b => by
  have hL := lenOf_le (program.reader e)
  exact bufBit_bool hs (by have := i.isLt; have := b.isLt; omega)

/-- **The hash's soundness**: every squeezed byte is SHAKE256 of the input bytes
(`Shake256.squeezeOut_sound` at the permutations' round relations, `permRelation`, and their
inputs, `inputOf_eq`). -/
theorem squeeze_sound {e : program.Env interp} (hs : HashSat e)
    (o : Fin (2 * falcon512.S)) :
    natOfBits (Shake256.squeezeOut (sp := Shake256.SpongeSpec.shake256)
        (len := 40 + lenOf (program.reader e)) (fun j => finOf e j) o) =
      xofFin Shake256.SpongeSpec.shake256.xof (Shake256.inputBytes (bufInput e))
        (2 * falcon512.S) o := by
  have hn := numBlocks_eq (lenOf_le (program.reader e))
  refine Shake256.squeezeOut_sound (bufInput_bool hs) (fun j h => ?_) o
  have hj : (j : ℕ) < 11 := by have := j.isLt; omega
  rw [inputOf_eq hs hn hj] at h
  change Shake256.Encodes (finOf e j) _
  unfold finOf
  rw [dif_pos hj]
  exact (permRelation hs ⟨j, hj⟩).encodes h

/-- **The SHAKE256 call of a native Falcon program** (`SpongeView`): the input the buffer's first
`40 + L` bytes (`bufInput`), the output read off the eleven permutations' output states
(`Shake256.squeezeOut`), sound by `squeeze_sound`. -/
def falconSponge : RealizedProgram.SpongeView program interp 0 (2 * falcon512.S) where
  len e := 40 + lenOf (program.reader e)
  input := bufInput
  out e := Shake256.squeezeOut (sp := Shake256.SpongeSpec.shake256)
    (len := 40 + lenOf (program.reader e)) fun j => finOf e j
  sound _ hs o := squeeze_sound hs.hashSat o

/-- **A squeezed byte's bit** is bit `8 (o mod 136) + j` of permutation `o / 136`'s output
state. -/
theorem squeezeOut_bit (e : program.Env interp) {o j : ℕ} (ho : o < 2 * falcon512.S) (hj : j < 8) :
    Shake256.squeezeOut (sp := Shake256.SpongeSpec.shake256) (len := 40 + lenOf (program.reader e))
        (fun k => finOf e k) ⟨o, ho⟩ ⟨j, hj⟩ =
      program.evalE (program.reader e) 0 (.leaf (N.outVal (o / 136) 23)) (8 * (o % 136) + j) := by
  have hL := lenOf_le (program.reader e)
  have habs : Shake256.absorbBlocks Shake256.SpongeSpec.shake256
      (40 + lenOf (program.reader e)) = 1 := by
    unfold Shake256.absorbBlocks
    change (40 + lenOf (program.reader e)) / 136 + 1 = 1
    omega
  have hn := numBlocks_eq hL
  have ho' : o < 1434 := ho
  unfold Shake256.squeezeOut
  simp only [habs, show Shake256.SpongeSpec.shake256.rate = 136 from rfl, Nat.sub_self,
    Nat.zero_add]
  rw [dif_pos (by rw [hn]; omega)]
  change finOf e (o / 136) _ _ _ = _
  unfold finOf
  rw [dif_pos (by omega)]
  have hsrc : N.roundSrc ⟨o / 136, by omega⟩ (Fin.last 24) = .leaf (N.outVal (o / 136) 23) := by
    unfold FalconHNames.roundSrc
    simp
  unfold permStates
  rw [hsrc]
  simp only [RealizedProgram.stateOf, RealizedProgram.StateSrc.expr]
  congr 1
  unfold RealizedProgram.keccakIdx
  simp only
  omega

/-- **An expression read at a field identifier equal to `0`**, cast to field `0`, is its reading
at `0`. -/
theorem castElt_evalE_of_eq {rd : program.Valuation interp} {f : ℕ} (hf : f = 0) (x : RealizedProgram.Expr)
    (i : ℕ) : (RealizedProgram.castElt (program.evalE rd f x i) : (interp 0).K) = program.evalE rd 0 x i := by
  subst hf
  exact RealizedProgram.castElt_self _

/-- **The selection's samples are the squeezed bytes, two per sample** (`evalE_stream`,
`evalE_view`, `squeezeOut_bit`). -/
theorem selSample_eq {e : program.Env interp} (hs : HashSat e) (i : Fin falcon512.S) :
    selSample0 e i = HashCircuit.sampleAt (falconSponge.out e) i := by
  funext b
  have hi : (i : ℕ) < 717 := i.isLt
  have hb : (b : ℕ) < 16 := b.isLt
  change RealizedProgram.castElt (program.evalE (program.reader e) (program.domainField N.domainH)
    (.ref N.selectStream) (i * 16 + b)) = _
  rw [castElt_evalE_of_eq (FalconHBase.selDomainField (program := program))]
  rw [show (i : ℕ) * 16 + b = 16 * i + b by ring, evalE_stream e hi hb,
    evalE_view hs (by omega) (by
      unfold zslot
      have := swapBit_lt hb
      split_ifs <;> omega)]
  unfold HashCircuit.sampleAt
  split_ifs with h8
  · change _ = Shake256.squeezeOut (sp := Shake256.SpongeSpec.shake256)
      (len := 40 + lenOf (program.reader e)) (fun k => finOf e k) ⟨2 * i + 1, _⟩ ⟨b, h8⟩
    rw [squeezeOut_bit e _ h8, show (2 * (i : ℕ) + 1) / 136 = i / 68 by omega]
    congr 1
    unfold swapBit
    rw [if_pos h8]
    omega
  · change _ = Shake256.squeezeOut (sp := Shake256.SpongeSpec.shake256)
      (len := 40 + lenOf (program.reader e)) (fun k => finOf e k) ⟨2 * i, _⟩ ⟨b - 8, _⟩
    rw [squeezeOut_bit e _ (by omega), show 2 * (i : ℕ) / 136 = i / 68 by omega]
    congr 1
    unfold swapBit
    rw [if_neg h8]
    omega

/-- **The input bytes are the nonce's then the message's** at the flags' length (`messageBytes`):
the buffer's first `40` bytes are the nonce, the next `L` the message. -/
theorem inputBytes_eq (e : program.Env interp) :
    Shake256.inputBytes (bufInput e) =
      Emulated.bytesOf (nonceBits (program.reader e)) ++ messageBytes (program.reader e) := by
  unfold Shake256.inputBytes messageBytes Emulated.bytesOf
  rw [List.ofFn_add]
  refine congrArg₂ (· ++ ·) ?_ ?_
  · refine List.ofFn_inj.2 (funext fun i => ?_)
    refine congrArg Bits.natOfBits (funext fun b => ?_)
    have hi : (i : ℕ) < 40 := i.isLt
    have hb := b.isLt
    simp only [bufInput, bufBit, HashCircuit.byteWires, nonceBits, Fin.val_castLE]
    rw [if_pos (by omega)]
  · refine List.ofFn_inj.2 (funext fun i => ?_)
    refine congrArg Bits.natOfBits (funext fun b => ?_)
    have hb := b.isLt
    simp only [bufInput, bufBit, HashCircuit.byteWires, messageBits, Fin.val_natAdd]
    rw [if_neg (by omega), show 8 * (40 + (i : ℕ)) + b - 320 = 8 * i + b by omega]

/-- **The hash view of a native Falcon program** (`FalconHashView`): the SHAKE256 call
`falconSponge`, whose input bytes are the nonce's and the message's at the flags' length, and whose
output, two bytes per sample, is the selection's stream. -/
def falconHashView : FalconHashView (program := program) (FH := FH) (FA := FA) where
  sponge := falconSponge
  input_bytes e _ := inputBytes_eq e
  samples e hs i :=
    (natOfBits_selSample0 e i).symm.trans (congrArg Bits.natOfBits (selSample_eq hs.hashSat i))

end GordieHowe.Falcon512
