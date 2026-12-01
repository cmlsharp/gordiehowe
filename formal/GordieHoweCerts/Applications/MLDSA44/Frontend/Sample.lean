-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Frontend.Shuffle
public import GordieHoweCerts.Generated.MLDSA44.Native.ROMParams.NameFacts

@[expose] public section

/-!
# GordieHowe frontend: `MLDSA44.Native.ROMParams`, SampleInBall's view

The instance of the frontend's SampleInBall view (`GordieHowe.MLDSA44.SampleView`, `sampleView`):

* **the events** (`sampleEvent`): at `h2c.sample.select.delta` (`sampleSelectDelta`) the
  selection's fingerprint event (`SelectFirstTau.badEvent`, degree `264`), at
  `h2c.sample.mem.delta` (`sampleMemDelta`) the memory check's permutation event
  (`SampleInBall.bad`, degree `295`); each
  reads the committed values and its challenge (`sampleEvent_use`), with probability at most
  `264/2^128` and `295/2^128` (`sampleEvent_bound`, Schwartz–Zippel);
* **the soundness** (`sampledAt`): without the events, the selection selects the first `39`
  candidates below the rising threshold (`selectRun`, `SelectFirstTau.sound`), the memory check
  makes H's decoded challenge the shuffle's ternary decoding (`shuffles_or_bad`), so the
  fixed-stream `SampleInBall` of the stream is H's decoded challenge, whose support and sign are
  bits.
-/

namespace GordieHowe.MLDSA44

open GordieHowe.Bits IOP
open scoped NNReal ENNReal

/-- **The program facts of domain `H` SampleInBall's events read** (`MldsaHShuffle` and), at the
program's names: the challenges `sampleSelectDelta`, `sampleMemDelta` (the source challenges, one
coordinate of domain `H`'s field, drawn whole) and the events' values reading nothing from the run.
Each program instantiates it from its generated facts. -/
class MldsaHSample (program : RealizedProgram) [N : MldsaNNames program] : Prop extends
    MldsaHShuffle program where
  /-- `δ` of the selection is the challenge `sampleSelectDelta`. -/
  selectDelta_kind : (program.value N.sampleSelectDeltaValue).kind = .challenge N.sampleSelectDelta
  /-- The challenge `sampleSelectDelta` lies in the field of its value. -/
  selectDelta_field : program.chalField N.sampleSelectDelta = program.valueField
      N.sampleSelectDeltaValue
  /-- `δ` of the memory check is the challenge `sampleMemDelta`. -/
  memDelta_kind : (program.value N.sampleMemDeltaValue).kind = .challenge N.sampleMemDelta
  /-- The challenge `sampleMemDelta` lies in the field of its value. -/
  memDelta_field : program.chalField N.sampleMemDelta = program.valueField N.sampleMemDeltaValue
  /-- The two challenges are distinct. -/
  sampleDeltas_ne : (N.sampleSelectDelta : ℕ) ≠ N.sampleMemDelta
  /-- The values the events read read nothing from the run (`RealizedProgram.nodeReads`). -/
  sampleReads_nil : ∀ v ∈ [N.sibOutP0, N.sibOutP1, N.selectJ, N.selectThreshold, N.memReadValue,
    N.memReadOrigin, N.memCEnc, N.memFinalOrigin, N.memUnit, N.memOrigin],
    program.nodeReads program.fuel v = []
  /-- **The source program's challenges are the members of `sourceChallenges`** (the realization
  challenges, such as `mac.beta` and `alpha:A`, are not). -/
  isSourceChal_iff : ∀ {j : ℕ}, program.IsSourceChal j ↔ j ∈ N.sourceChallenges.map
      RealizedProgram.Id.val
  /-- `h2c.sample.select.delta` is a source challenge. -/
  selectDelta_mem : N.sampleSelectDelta ∈ N.sourceChallenges
  /-- `h2c.sample.mem.delta` is a source challenge. -/
  memDelta_mem : N.sampleMemDelta ∈ N.sourceChallenges
  /-- The challenges are one coordinate of `GF(2^128)`, drawn whole. -/
  chalFacts : (program.challenge N.sampleSelectDelta).size = 1 ∧ (program.challenge
      N.sampleSelectDelta).sampler = .full ∧ program.chalField N.sampleSelectDelta = 1 ∧
      (program.challenge N.sampleMemDelta).size = 1 ∧ (program.challenge N.sampleMemDelta).sampler =
      .full ∧ program.chalField N.sampleMemDelta = 1

section ROM

open Generated.MLDSA44.Native.ROMParams Program
open Native.ROMParams Generated.MLDSA44.Native.ROMParams.Names

/-- The native program at the ROM parameters has these facts. -/
instance : MldsaHSample program where
  selectDelta_kind := ShapeFacts.value_h2c_2esample_2eselect_2edelta_kind
  selectDelta_field := by shape_decide
  memDelta_kind := ShapeFacts.value_h2c_2esample_2emem_2edelta_kind
  memDelta_field := by shape_decide
  sampleDeltas_ne := by decide
  sampleReads_nil := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  isSourceChal_iff := NameFacts.isSourceChal_iff
  selectDelta_mem := by decide
  memDelta_mem := by decide
  chalFacts := by
    shape_decide

end ROM

/-- **The round errors of SampleInBall's challenges** over a field of `2^bits` elements:
`264/2^bits` at `h2c.sample.select.delta` (the challenge `sel`), `295/2^bits` at
`h2c.sample.mem.delta` (the challenge `mem`), `0` elsewhere. -/
noncomputable def sampleEpsOf (sel mem : RealizedProgram.ChalId) (bits j : ℕ) : ℝ≥0 :=
  if j = sel then 264 / 2 ^ bits else if j = mem then 295 / 2 ^ bits else 0

@[simp] theorem sampleEpsOf_sel (sel mem : RealizedProgram.ChalId) (bits : ℕ) :
    sampleEpsOf sel mem bits sel = 264 / 2 ^ bits := if_pos rfl

set_option linter.unusedSectionVars false

variable {program : RealizedProgram} [N : MldsaNNames program] [MldsaHSample program] {F0 FH :
    RealizedProgram.FieldInterp} [HField FH]
  [MldsaHConsts program FH]

set_option hygiene false in
local notation "interp" => RealizedProgram.mldsaInterpOf F0 FH

/-! ## The events -/

/-- **The selection's event** at the committed values: the fingerprint event of the candidates,
the selected bytes and the low threshold bits (degree `264`). -/
noncomputable def selBadE (e : program.Env interp) : ChallengeEvent (interp 1).K :=
  SelectFirstTau.badEvent selF 39 (candBits (program.reader e)) (jBits (program.reader e))
    (lowThr (program.reader e)) (by decide)

/-- **The memory check's event** at the committed values: the permutation event of the packed
records (degree `295`). -/
noncomputable def memBadE (e : program.Env interp) : ChallengeEvent (interp 1).K :=
  (samM program F0 FH).bad (samLowered e)

/-- **SampleInBall's events**: at the challenge `h2c.sample.select.delta` `δ` is a root of the
selection's event, at `h2c.sample.mem.delta` of the memory check's. -/
def sampleEvent (j : ℕ) (e : program.Env interp) : Prop :=
  (j = N.sampleSelectDelta ∧ (selBadE e).BadAt (RealizedProgram.castElt (e.chal N.sampleSelectDelta
      0))) ∨
    (j = N.sampleMemDelta ∧ (memBadE e).BadAt (RealizedProgram.castElt (e.chal N.sampleMemDelta 0)))

/-- **A value of kind `.challenge j` in `j`'s field reads challenge `j`**, as a scalar of domain
`H`'s field. -/
theorem evalE_leaf_challenge (e : program.Env interp) {v : RealizedProgram.ValueId}
    {j : RealizedProgram.ChalId} (hk : (program.value v).kind = .challenge j)
    (hf : program.chalField j = program.valueField v) :
    program.evalE (program.reader e) 1 (.leaf v) 0 = RealizedProgram.castElt (e.chal j 0) := by
  rw [RealizedProgram.evalE_leaf]
  exact RealizedProgram.castElt_reader_of_challenge e hk hf 0

/-- **`δ` of the selection is the challenge `sampleSelectDelta`.** -/
theorem selDelta_eq (e : program.Env interp) :
    selDelta (program.reader e) = RealizedProgram.castElt (e.chal N.sampleSelectDelta 0) :=
  evalE_leaf_challenge e MldsaHSample.selectDelta_kind MldsaHSample.selectDelta_field

/-- **`δ` of the memory check is the challenge `sampleMemDelta`.** -/
theorem memDelta_eq (e : program.Env interp) :
    memDelta N.sampleMemDeltaValue (program.reader e) =
      RealizedProgram.castElt (e.chal N.sampleMemDelta 0) :=
  evalE_leaf_challenge e MldsaHSample.memDelta_kind MldsaHSample.memDelta_field

/-! ## The challenge-use rule -/

/-- **The events' values read alike** in two environments of one statement and committed
assignment. -/
theorem reader_sample {e e' : program.Env interp} (hs : e.stmt = e'.stmt) (ha : e.asg = e'.asg)
    {v : RealizedProgram.ValueId} (hv : v ∈ [N.sibOutP0, N.sibOutP1, N.selectJ, N.selectThreshold,
      N.memReadValue, N.memReadOrigin, N.memCEnc, N.memFinalOrigin, N.memUnit, N.memOrigin]) :
    program.reader e v = program.reader e' v :=
  RealizedProgram.reader_eq_of_nodeReads_nil (MldsaHSample.sampleReads_nil v hv) hs ha

/-- **The selection's event is fixed by the statement and the committed assignment.** -/
theorem selBadE_congr {e e' : program.Env interp} (hs : e.stmt = e'.stmt) (ha : e.asg = e'.asg) :
    selBadE e = selBadE e' := by
  unfold selBadE candBits HashCircuit.candidates sibByte Falcon512.HashCircuit.byteWires sibBits jBits lowThr
  simp only [RealizedProgram.evalE_leaf, reader_sample hs ha (v := N.sibOutP0) (by simp),
    reader_sample hs ha (v := N.sibOutP1) (by simp), reader_sample hs ha (v := N.selectJ) (by simp),
    reader_sample hs ha (v := N.selectThreshold) (by simp)]

/-- **The memory check's event is fixed by the statement and the committed assignment.** -/
theorem memBadE_congr {e e' : program.Env interp} (hs : e.stmt = e'.stmt) (ha : e.asg = e'.asg) :
    memBadE e = memBadE e' := by
  unfold memBadE SampleInBall.bad SampleInBall.readsPacked SampleInBall.writesPacked
  simp only [samLowered_base, samLowered_readValue, samLowered_origin, samLowered_cEnc,
    samLowered_finalOrigin, samLowered_unit, samM_positions]
  unfold jBits
  simp only [RealizedProgram.evalE_leaf, reader_sample hs ha (v := N.selectJ) (by simp),
    reader_sample hs ha (v := N.memReadValue) (by simp), reader_sample hs ha (v := N.memCEnc)
        (by simp),
    reader_sample hs ha (v := N.memFinalOrigin) (by simp), reader_sample hs ha (v := N.memUnit)
        (by simp),
    reader_sample hs ha (v := N.memOrigin) (by simp)]

/-- **The challenge-use rule** (`RealizedProgram.ChallengeUseAt`): each event reads the committed
assignment and its challenge. -/
theorem sampleEvent_use : RealizedProgram.ChallengeUseAt program interp sampleEvent := by
  intro j e e' h
  unfold sampleEvent
  rw [selBadE_congr h.stmt h.asg, memBadE_congr h.stmt h.asg]
  have hne : N.sampleSelectDelta ≠ N.sampleMemDelta := fun h' =>
    MldsaHSample.sampleDeltas_ne (program := program) (congrArg _ h')
  by_cases hj0 : j = N.sampleSelectDelta
  · subst hj0
    rw [h.chal N.sampleSelectDelta (Or.inr ⟨rfl, le_refl _⟩)]
    simp [hne]
  · by_cases hj1 : j = N.sampleMemDelta
    · subst hj1
      rw [h.chal N.sampleMemDelta (Or.inr ⟨rfl, le_refl _⟩)]
      simp [hne.symm]
    · simp [hj0, hj1]

/-! ## The probabilities -/

/-- **The source program's challenges are the members of `sourceChallenges`** (the realization
challenges, such as `mac.beta` and `alpha:A`, are not). -/
theorem isSourceChal_iff : ∀ {j : ℕ}, program.IsSourceChal j ↔ j ∈ N.sourceChallenges.map
    RealizedProgram.Id.val :=
  MldsaHSample.isSourceChal_iff

/-- **`h2c.sample.select.delta` is a source challenge.** -/
theorem isSourceChal_select : program.IsSourceChal N.sampleSelectDelta :=
  isSourceChal_iff.2 (List.mem_map_of_mem MldsaHSample.selectDelta_mem)

/-- **`h2c.sample.mem.delta` is a source challenge.** -/
theorem isSourceChal_mem : program.IsSourceChal N.sampleMemDelta :=
  isSourceChal_iff.2 (List.mem_map_of_mem MldsaHSample.memDelta_mem)

/-- **SampleInBall's events vanish at the other challenges.** -/
theorem not_sampleEvent {j : ℕ} (h0 : j ≠ N.sampleSelectDelta) (h1 : j ≠ N.sampleMemDelta)
    (e : program.Env interp) : ¬ sampleEvent j e := by
  simp [sampleEvent, h0, h1]

/-- **The events' probabilities** (`RealizedProgram.rbr_of_events`' `hbound`): at most `264/2^128` at
`h2c.sample.select.delta` and `295/2^128` at `h2c.sample.mem.delta`
(`RealizedProgram.probUniform_badAt_setChal_le`, Schwartz–Zippel). -/
theorem sampleEvent_bound : ∀ j, program.IsSourceChal j → ∀ e : program.Env interp,
    Pr[c ← program.ChalVal interp j : sampleEvent j (e.setChal j c)] ≤
      sampleEpsOf N.sampleSelectDelta N.sampleMemDelta (HField.bits FH) j := by
  intro j _ e
  have hne := MldsaHSample.sampleDeltas_ne (program := program)
  by_cases h0 : j = N.sampleSelectDelta
  · subst h0
    have hset : ∀ c, sampleEvent N.sampleSelectDelta (e.setChal N.sampleSelectDelta c) ↔
        (selBadE e).BadAt (RealizedProgram.castElt ((e.setChal N.sampleSelectDelta c).chal
            N.sampleSelectDelta 0)) := fun c => by
      simp only [sampleEvent, true_and, hne, false_and, or_false]
      rw [selBadE_congr (e := e.setChal N.sampleSelectDelta c) (e' := e) rfl rfl]
    simp only [hset]
    refine (RealizedProgram.probUniform_badAt_setChal_le (j := N.sampleSelectDelta)
        (MldsaHSample.chalFacts (program := program)).1 (MldsaHSample.chalFacts (program :=
        program)).2.1 (MldsaHSample.chalFacts (program := program)).2.2.1
      (selBadE e) e).trans ?_
    have hdeg : (selBadE e).deg = 264 := rfl
    have hcard : Fintype.card (interp 1).K = 2 ^ HField.bits FH := HField.card
    rw [hdeg, hcard]
    simp only [sampleEpsOf_sel]
    norm_num
  by_cases h1 : j = N.sampleMemDelta
  · subst h1
    have hset : ∀ c, sampleEvent N.sampleMemDelta (e.setChal N.sampleMemDelta c) ↔
        (memBadE e).BadAt (RealizedProgram.castElt ((e.setChal N.sampleMemDelta c).chal
            N.sampleMemDelta 0)) := fun c => by
      simp only [sampleEvent, Ne.symm hne, false_and, false_or, true_and]
      rw [memBadE_congr (e := e.setChal N.sampleMemDelta c) (e' := e) rfl rfl]
    simp only [hset]
    refine (RealizedProgram.probUniform_badAt_setChal_le (j := N.sampleMemDelta)
        (MldsaHSample.chalFacts (program := program)).2.2.2.1 (MldsaHSample.chalFacts (program :=
        program)).2.2.2.2.1
      (MldsaHSample.chalFacts (program := program)).2.2.2.2.2 (memBadE e) e).trans ?_
    have hdeg : (memBadE e).deg = 295 := (samM program F0 FH).bad_deg _
    have hcard : Fintype.card (interp 1).K = 2 ^ HField.bits FH := HField.card
    rw [hdeg, hcard]
    simp only [sampleEpsOf, if_neg (Ne.symm hne)]
    norm_num
  have hno : ∀ c, ¬ sampleEvent j (e.setChal j c) := fun c => not_sampleEvent h0 h1 _
  simp [IOP.probUniform, hno]

/-! ## Soundness -/

/-- **The stream's bytes are bytes of bits.** -/
theorem sibByte_bool (e : program.Env interp) (o : Fin (264 + 8)) :
    AllBool (sibByte (program.reader e) o) := fun _ => sibBits_bool e _

theorem chalPair_fst (rd : program.Valuation interp) (k : Fin 256) :
    (chalPair rd k).1 = program.evalE rd 1 (.ref N.decodedSupport) k := by
  simp only [chalPair]

theorem chalPair_snd (rd : program.Valuation interp) (k : Fin 256) :
    (chalPair rd k).2 = program.evalE rd 1 (.ref N.decodedSign) k := by
  simp only [chalPair]

/-- **The selection's conclusion at a challenge value**: where domain `H`'s core holds, the
selection's gadget holds at the value `δ` (`selectRunAt`) and `δ` is no root of the selection's
event (`selBadE`), the accepted candidates of the stream are the selected bytes
(`SelectFirstTau.sound`). -/
theorem acceptedCandidates_of_run {e : program.Env interp} (hs : HSatCore e) {δ : (interp 1).K}
    (hrun : SelectFirstTau.run selF 39 (candBits (program.reader e)) (jBits (program.reader e))
      (lowThr (program.reader e)) δ = true)
    (hnb : ¬ (selBadE e).BadAt δ) :
    MLDSA44.acceptedCandidates mldsa44 (sibStream (program.reader e)) =
      some fun j => natOfBits (jBits (program.reader e) j) :=
  (SelectFirstTau.acceptedCandidates_eq mldsa44 _).trans
    ((SelectFirstTau.sound (τ := 39) (by norm_num) (by norm_num) (by norm_num)
      (candBits_bool e) (jBits_bool hs) (lowThr_bool e) hrun).resolve_right hnb)

/-- **SampleInBall's soundness from its two gadgets' conclusions**: where domain `H`'s core holds
(`HSatCore`), the accepted candidates of the stream are the selected bytes (the selection,
`acceptedCandidates_of_run`) and the memory check's cells are the shuffle's (`Shuffles`, the
memory check), the fixed-stream `SampleInBall` of the stream is H's decoded challenge, whose
support and sign are bits: the positions are checked (`MLDSA44.acceptedCandidates_le`) and the
decoded challenge is the shuffle's ternary decoding (`MemoryShuffle.decodeTernary_encode`). -/
theorem sampledAt_of {e : program.Env interp} (hs : HSatCore e)
    (hacc : MLDSA44.acceptedCandidates mldsa44 (sibStream (program.reader e)) =
      some fun j => natOfBits (jBits (program.reader e) j))
    (hsh : (samM program F0 FH).Shuffles (samLowered e).base) : SampledAt (program.reader e) := by
  set rd := program.reader e
  have hp : SampleInBall.Positioned (samM program F0 FH).N ((samM program F0 FH).positions (samLowered e).base)
      ((samM program F0 FH).signs (samLowered e).base) := by
    rw [samLowered_base, samM_positions, samM_signs, samM_N]
    exact ⟨jBits_bool hs, fun t => MLDSA44.acceptedCandidates_le mldsa44 hacc t,
      fun t => sibBits_bool e _⟩
  have hdec := hsh hp
  rw [samLowered_base, samM_chal, samM_positions, samM_signs] at hdec
  have hsgn := Native.signBoolsOf_signWires (out := sibByte rd) (sibByte_bool e)
  have hfix : MLDSA44.fixedStreamChallenge mldsa44 (sibStream rd) =
      some (SampleInBall.shuffleOf (samM program F0 FH).N (jBits rd) (signsH rd)) := by
    refine (MLDSA44.fixedStreamChallenge_eq_some_iff mldsa44).mpr ⟨_, hacc, ?_⟩
    unfold SampleInBall.shuffleOf signsH
    exact congrArg _ hsgn
  have hval : ∀ k : Fin 256, chalPair rd k =
      ((if SampleInBall.shuffleOf (samM program F0 FH).N (jBits rd) (signsH rd) k = 0 then 0 else 1 : (interp 1).K),
        (if SampleInBall.shuffleOf (samM program F0 FH).N (jBits rd) (signsH rd) k = -1 then 1 else 0 : (interp 1).K)) :=
    fun k => by
      rw [hdec k]
      exact MemoryShuffle.decodeTernary_encode (samM program F0 FH).Θ
        (SampleInBall.shuffleOf (samM program F0 FH).N (jBits rd) (signsH rd) k)
        (MemoryShuffle.shuffle_ternary _ _ _ _ k)
  have hsup : ∀ k, supH rd k = if SampleInBall.shuffleOf (samM program F0 FH).N (jBits rd) (signsH rd) k = 0 then 0
      else 1 := fun k => by
    unfold supH
    rw [← chalPair_fst, hval k]
    split
    · exact HField.toNat_zero
    · exact HField.toNat_one
  have hsg : ∀ k, sgnH rd k = if SampleInBall.shuffleOf (samM program F0 FH).N (jBits rd) (signsH rd) k = -1 then 1
      else 0 := fun k => by
    unfold sgnH
    rw [← chalPair_snd, hval k]
    by_cases h : SampleInBall.shuffleOf (samM program F0 FH).N (jBits rd) (signsH rd) k = -1
    · rw [if_pos h, if_pos h]
      exact HField.toNat_one
    · rw [if_neg h, if_neg h]
      exact HField.toNat_zero
  refine ⟨?_, fun k => ?_, fun k => ?_⟩
  · rw [hfix]
    refine congrArg some (funext fun k => ?_)
    unfold chalH
    rw [hsup k, hsg k]
    rcases MemoryShuffle.shuffle_ternary (samM program F0 FH).N (samM program F0 FH).τ (fun t => natOfBits (jBits rd t))
      (SampleInBall.signBoolsOf (signsH rd)) k with h | h | h
    · change SampleInBall.shuffleOf (samM program F0 FH).N (jBits rd) (signsH rd) k = 0 at h
      simp [h]
    · change SampleInBall.shuffleOf (samM program F0 FH).N (jBits rd) (signsH rd) k = 1 at h
      simp [h]
    · change SampleInBall.shuffleOf (samM program F0 FH).N (jBits rd) (signsH rd) k = -1 at h
      simp [h]
  · rw [hsup k]
    split <;> norm_num
  · rw [hsg k]
    split <;> norm_num

/-- **SampleInBall's soundness** (`SampleView.sound`): where domain `H`'s core holds (`HSatCore`)
and neither event occurred, the fixed-stream `SampleInBall` of the stream is H's decoded challenge,
whose support and sign are bits. The selection selects the first `39` candidates below the rising
threshold (`selectRun`, `SelectFirstTau.sound`), so the positions are checked
(`MLDSA44.acceptedCandidates_le`) and the memory check makes the decoded challenge the shuffle's
ternary decoding (`shuffles_or_bad`, `MemoryShuffle.decodeTernary_encode`). -/
theorem sampledAt {e : program.Env interp} (hs : HSatCore e)
    (hno : ∀ j, program.IsSourceChal j → ¬ sampleEvent j e) : SampledAt (program.reader e) :=
  sampledAt_of hs
    (acceptedCandidates_of_run hs (selectRun hs) fun hb =>
      hno N.sampleSelectDelta isSourceChal_select (.inl ⟨rfl, by rw [← selDelta_eq]; exact hb⟩))
    ((shuffles_or_bad hs (memPred_holds hs (p := N.memPermutation) (by simp))
      MldsaHShuffle.memPermutation_body).resolve_right fun hb =>
        hno N.sampleMemDelta isSourceChal_mem (.inr ⟨rfl, by rw [← memDelta_eq]; exact hb⟩))

/-- **SampleInBall's view of `MLDSA44.Native.ROMParams`** (`SampleView`): the events `sampleEvent` at
`h2c.sample.select.delta` and `h2c.sample.mem.delta` with errors `264/2^128` and `295/2^128`, and
the soundness `sampledAt`. -/
noncomputable def sampleView : SampleView program F0 FH where
  event := sampleEvent
  eps := sampleEpsOf N.sampleSelectDelta N.sampleMemDelta (HField.bits FH)
  use := sampleEvent_use
  bound := sampleEvent_bound
  sound _ hs hno := sampledAt hs hno

end GordieHowe.MLDSA44
