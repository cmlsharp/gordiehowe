-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Emulated.Frontend.Algebra
public import GordieHoweCerts.Applications.MLDSA44.Frontend.SampleRedraw

@[expose] public section

/-!
# GordieHowe frontend: an emulated ML-DSA program, SampleInBall drawn twice

An emulated ML-DSA-44 program whose native program draws SampleInBall's challenges twice
(`MLDSA44.MldsaHSecondDraw`) holds the native program's second draw: its embedding pairs the native
copies `h2c.sample.select#2.route` and `h2c.sample.mem#2` with emulated source predicates, and the
renaming keeps the four draws' identifiers. Each such program instantiates the names of the native
program's second draw (`MldsaERedrawNames`) and their facts (`MldsaERedraw`); the native frontend's
second draw then holds through the renaming (`pull`):

* **the copies** (`copiesHold_pull`): where the emulated source program holds, both native copies
  hold in the environment read as the native program's;
* **the events** (`redrawEvent`): the native ones (`MLDSA44.redrawEvent`) read through the
  renaming, with the challenge-use rule (`redrawEvent_use`) and their probabilities over one
  draw (`redrawEvent_bound`);
* **the phase bound** (`sourcePhaseBound`): the native phase bound read through the renaming
  (`MLDSA44.probUniform_redrawEvent_le` at `drawsVia_pull`), within `Π_P₀`'s squared round errors
  (`sampleEpsSq`) over the phase (`RealizedProgram.pair_le_sum_chalError`);
* **the source program's soundness** (`sourceSound`): round-by-round knowledge soundness of
  `Π_P₀` at the one-draw errors (`RealizedProgram.rbr_of_events`) and the phase bound at the
  squared errors (`RealizedProgram.SourceSound`).
-/

namespace GordieHowe.MLDSA44.Emulated

open GordieHowe.Bits IOP RealizedProgram
open scoped NNReal ENNReal

/-! ## The names of the native program's second draw -/

/-- **The names of the native program's second draw** of an emulated program
(`MLDSA44.MldsaNSecondDrawNames` at `MldsaEmbed.nat`): each program with a second draw names its
native program's generated names. -/
class MldsaERedrawNames (program : RealizedProgram) [MldsaEmbed program] where
  /-- The native program's names, with the second draw's. -/
  natSecond : MldsaNSecondDrawNames (MldsaEmbed.nat program)

/-- **The native program's second-draw names over the embedding's names**: the copies of
`MldsaERedrawNames.natSecond` over `MldsaEmbed.natNames`, so the native frontends of both draws and
the embedding read one names instance. `natSecond`'s own parent (`toMldsaNNames`) is replaced by
`MldsaEmbed.natNames` and read nowhere. -/
@[reducible] def redrawNames (program : RealizedProgram) [MldsaEmbed program]
    [R : MldsaERedrawNames program] : MldsaNSecondDrawNames (MldsaEmbed.nat program) :=
  { R.natSecond with toMldsaNNames := MldsaEmbed.natNames }

attribute [instance] redrawNames

section Facts

variable (program : RealizedProgram) [N : MldsaESecondDrawNames program] [MldsaEmbed program]
  [MldsaERedrawNames program]

set_option hygiene false in
local notation "nat" => MldsaEmbed.nat program

set_option hygiene false in
local notation "σ" => MldsaEmbed.σ program

set_option hygiene false in
local notation "NN" => redrawNames program

/-- **The program facts of SampleInBall's second draw at an emulated program** (`MldsaHSecondDraw`
at the native program): each native predicate of `secondDrawPreds` is the emulated predicate
`MldsaEmbed.pred k`, renamed, a source predicate; the four draws are source challenges of the
emulated program; the redraws are one coordinate of domain `H`'s field there, drawn whole; and the
program has one phase. Each program with a second draw instantiates it from its generated facts. -/
class MldsaERedraw : Prop extends MldsaHSecondDraw nat where
  /-- Each native predicate of the second draw is held. -/
  secondDrawCorr : ∀ k ∈ (NN).secondDrawPreds.map RealizedProgram.Id.val,
    (nat).equalCorrB program σ (MldsaEmbed.V program) (MldsaEmbed.R program)
        ((nat).predicate k).body (program.predicate (MldsaEmbed.pred program k)).body = true ∧
      MldsaEmbed.pred program k < program.predicates.length ∧
      program.inSource (program.predicate (MldsaEmbed.pred program k)) = true
  /-- The four draws are source challenges of the emulated program. -/
  draws_source : ∀ j ∈ MLDSA44.sampleDraws nat, j ∈ N.sourceChallenges.map RealizedProgram.Id.val
  /-- The redraws are one coordinate of domain `H`'s field, drawn whole, in the emulated program. -/
  copies_full : program.IsFullScalarChal (NN).sampleSelectDeltaCopy 1 ∧
    program.IsFullScalarChal (NN).sampleMemDeltaCopy 1
  /-- The program has one phase. -/
  phases : program.phases = 1
  /-- The second draw's predicates are the memory check's copy and the route's. -/
  secondDrawPreds_eq : (NN).secondDrawPreds = [(NN).memPermutationCopy, (NN).selectRouteCopy]

end Facts

/-! ## The round errors -/

section Errors

variable (program : RealizedProgram) [N : MldsaENames program] (FH : RealizedProgram.FieldInterp)
  [HField FH]

/-- **The round errors of SampleInBall's challenges drawn twice** over domain `H`'s field:
`(264/2^bits)²` at `h2c.sample.select.delta`, `(295/2^bits)²` at `h2c.sample.mem.delta`, `0` at the
redraws (`MLDSA44.sampleEpsSqOf` at the emulated program's names). -/
noncomputable def sampleEpsSq (j : ℕ) : ℝ≥0 :=
  MLDSA44.sampleEpsSqOf N.sampleSelectDelta N.sampleMemDelta (HField.bits FH) j

/-- **The round errors are `MLDSA44.sampleEpsSqOf`** at the emulated program's names and domain
`H`'s field size. -/
theorem sampleEpsSq_eq (j : ℕ) :
    sampleEpsSq program FH j =
      MLDSA44.sampleEpsSqOf N.sampleSelectDelta N.sampleMemDelta (HField.bits FH) j :=
  rfl

variable {program FH}

/-- **The round errors vanish at the challenges the program does not draw again**, when it draws
SampleInBall's two challenges again (`RealizedProgram.redrawOf`): such a challenge is neither of
them. -/
theorem sampleEpsSq_le_of_redrawOf_none
    (hsel : ∃ j', program.redrawOf N.sampleSelectDelta = some j')
    (hmem : ∃ j', program.redrawOf N.sampleMemDelta = some j') {j : ℕ}
    (hr : program.redrawOf j = none) (q : ℝ≥0) :
    sampleEpsSq program FH j ≤ q := by
  rw [sampleEpsSq_eq, MLDSA44.sampleEpsSqOf]
  split_ifs with h1 h2
  · subst h1
    obtain ⟨j', h⟩ := hsel
    simp [h] at hr
  · subst h2
    obtain ⟨j', h⟩ := hmem
    simp [h] at hr
  · exact zero_le

/-- **The round errors are within numerators `num` over the challenge's field size, squared**,
when SampleInBall's two challenges lie in domain `H`'s field (field `1`) and their numerators are
at least `264` and `295`. -/
theorem sampleEpsSq_le_sq {F0 : RealizedProgram.FieldInterp}
    (hselF : program.chalField N.sampleSelectDelta = 1)
    (hmemF : program.chalField N.sampleMemDelta = 1) {num : ℕ → ℕ}
    (hsel : 264 ≤ num N.sampleSelectDelta) (hmem : 295 ≤ num N.sampleMemDelta) (j : ℕ) :
    sampleEpsSq program FH j ≤
      ((num j : ℝ≥0) /
        Fintype.card ((RealizedProgram.mldsaInterpOf F0 FH) (program.chalField j)).K) ^ 2 := by
  rw [sampleEpsSq_eq, MLDSA44.sampleEpsSqOf]
  split_ifs with h1 h2
  · subst h1
    have hc : Fintype.card ((RealizedProgram.mldsaInterpOf F0 FH)
        (program.chalField N.sampleSelectDelta)).K = 2 ^ HField.bits FH := by
      rw [hselF]
      exact HField.card
    rw [hc]
    push_cast
    gcongr
    exact_mod_cast hsel
  · subst h2
    have hc : Fintype.card ((RealizedProgram.mldsaInterpOf F0 FH)
        (program.chalField N.sampleMemDelta)).K = 2 ^ HField.bits FH := by
      rw [hmemF]
      exact HField.card
    rw [hc]
    push_cast
    gcongr
    exact_mod_cast hmem
  · exact zero_le

end Errors

section Embed

variable {program : RealizedProgram} [N : MldsaESecondDrawNames program] [MldsaEmbed program]
  [MldsaERedrawNames program] [MldsaERedraw program] {F0 FH : RealizedProgram.FieldInterp}

set_option hygiene false in
local notation "nat" => MldsaEmbed.nat program

set_option hygiene false in
local notation "σ" => MldsaEmbed.σ program

set_option hygiene false in
local notation "NN" => redrawNames program

set_option hygiene false in
local notation "interp" => RealizedProgram.mldsaInterpOf F0 FH

/-! ## The copies -/

/-- **A held second-draw predicate holds through the renaming** where the emulated source program
holds. -/
theorem holdsAt_secondDraw {e : program.Env interp} (hs : program.SourceSatAt e) {k : ℕ}
    (hk : k ∈ (NN).secondDrawPreds.map RealizedProgram.Id.val) :
    (nat).HoldsAt (pull e) ((nat).predicate k).body := by
  obtain ⟨hc, hl, hsrc⟩ := MldsaERedraw.secondDrawCorr k hk
  exact (holdsAt_pullEnv MldsaEmbed.embedding e hc).1 (hs.preds _ (predicate_mem hl) hsrc)

/-- **Both copies of SampleInBall's gadgets hold through the renaming** where the emulated source
program holds. -/
theorem copiesHold_pull {e : program.Env interp} (hs : program.SourceSatAt e) :
    MLDSA44.CopiesHold (program := nat) (pull e) := by
  have h := MldsaERedraw.secondDrawPreds_eq (program := program)
  exact ⟨holdsAt_secondDraw hs (by rw [h]; simp), holdsAt_secondDraw hs (by rw [h]; simp)⟩

/-! ## The events -/

variable [HField FH] [MldsaHConsts nat FH]

variable (F0 FH) in
/-- **SampleInBall's events drawn twice**: the native ones (`MLDSA44.redrawEvent`) in the
environment read as the native program's. -/
def redrawEvent (j : ℕ) (e : program.Env interp) : Prop :=
  MLDSA44.redrawEvent (program := nat) j (pull e)

/-- **The four draws are challenges of the native program.** -/
theorem draws_lt : ∀ j ∈ MLDSA44.sampleDraws nat, j < (nat).challenges.length := by
  intro j hj
  simp only [MLDSA44.sampleDraws, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · exact (MLDSA44.isSourceChal_select (program := nat)).1
  · exact (MLDSA44.isSourceChal_selectCopy (program := nat)).1
  · exact (MLDSA44.isSourceChal_mem (program := nat)).1
  · exact (MLDSA44.isSourceChal_memCopy (program := nat)).1

/-- **The challenge-use rule** (`RealizedProgram.ChallengeUseAt`), through the native one: at the
redraws, which the renaming keeps; elsewhere the event is false. -/
theorem redrawEvent_use : ChallengeUseAt program interp (redrawEvent F0 FH) := by
  intro j e e' h
  by_cases hj : j = (NN).sampleSelectDeltaCopy ∨ j = (NN).sampleMemDeltaCopy
  · refine MLDSA44.redrawEvent_use _
      (eqUpTo_pullEnv MldsaEmbed.embedding MldsaEmbed.chalPhase MldsaEmbed.chalMono ?_)
    rw [MldsaEmbed.chalId j (draws_lt j (by
      rcases hj with rfl | rfl <;> simp [MLDSA44.sampleDraws]))]
    exact h
  · push Not at hj
    simp [redrawEvent, MLDSA44.redrawEvent, hj.1, hj.2]

end Embed

section Main

variable {program : RealizedProgram} [N : MldsaESecondDrawNames program] [MldsaEMain program]
  [MldsaERedrawNames program] [MldsaERedraw program] {F0 FH : RealizedProgram.FieldInterp}

set_option hygiene false in
local notation "nat" => MldsaEmbed.nat program

set_option hygiene false in
local notation "σ" => MldsaEmbed.σ program

set_option hygiene false in
local notation "NN" => redrawNames program

set_option hygiene false in
local notation "interp" => RealizedProgram.mldsaInterpOf F0 FH

variable [HField FH] [MldsaHConsts nat FH]

/-- **The four draws are source challenges of the emulated program.** -/
theorem isSourceChal_draws : ∀ j ∈ MLDSA44.sampleDraws nat, program.IsSourceChal j :=
  fun j hj => MldsaEMain.isSourceChal_iff.2 (MldsaERedraw.draws_source j hj)

/-- **The four draws are one coordinate of domain `H`'s field, drawn whole, in the emulated
program**: the first draws by the composition's facts (`MldsaEMain.chalFacts`), the redraws by
`MldsaERedraw.copies_full`. -/
theorem draws_full : ∀ j ∈ MLDSA44.sampleDraws nat, program.IsFullScalarChal j 1 := by
  intro j hj
  obtain ⟨hs0, hs1, hs2, hm0, hm1, hm2, -, -⟩ := MldsaEMain.chalFacts (program := program)
  obtain ⟨hsel, hmem⟩ := MldsaEMain.deltas (program := program)
  obtain ⟨hcs, hcm⟩ := MldsaERedraw.copies_full (program := program)
  simp only [MLDSA44.sampleDraws, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · change program.IsFullScalarChal (MldsaEmbed.natNames (program := program)).sampleSelectDelta 1
    rw [hsel]
    exact ⟨hs0, hs1, hs2⟩
  · exact hcs
  · change program.IsFullScalarChal (MldsaEmbed.natNames (program := program)).sampleMemDelta 1
    rw [hmem]
    exact ⟨hm0, hm1, hm2⟩
  · exact hcm

/-- **The four draws lie in the same field in both programs.** -/
theorem draws_field : ∀ j ∈ MLDSA44.sampleDraws nat, program.chalField j = (nat).chalField j := by
  intro j hj
  have hn : ∀ j ∈ MLDSA44.sampleDraws nat, (nat).chalField j = 1 := by
    intro j hj
    obtain ⟨-, -, -, -, -, -, hns, hnm⟩ := MldsaEMain.chalFacts (program := program)
    obtain ⟨hsel, hmem⟩ := MldsaEMain.deltas (program := program)
    obtain ⟨hcs, hcm⟩ := MldsaHSecondDraw.copyChalFacts (program := nat)
    simp only [MLDSA44.sampleDraws, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · change (nat).chalField (MldsaEmbed.natNames (program := program)).sampleSelectDelta = 1
      rw [hsel]
      exact hns
    · exact hcs.field
    · change (nat).chalField (MldsaEmbed.natNames (program := program)).sampleMemDelta = 1
      rw [hmem]
      exact hnm
    · exact hcm.field
  rw [(draws_full j hj).field, hn j hj]

/-- **The events' probabilities over one draw**: at most `264/2^bits` at
`h2c.sample.select#2.delta` and `295/2^bits` at `h2c.sample.mem#2.delta`, the redraw alone a root
(`RealizedProgram.probUniform_badAt_setChal_le`); `0` elsewhere. -/
theorem redrawEvent_bound : ∀ j, program.IsSourceChal j → ∀ e : program.Env interp,
    Pr[c ← program.ChalVal interp j : redrawEvent F0 FH j (e.setChal j c)] ≤
      MLDSA44.sampleEpsOf (NN).sampleSelectDeltaCopy (NN).sampleMemDeltaCopy (HField.bits FH)
        j := by
  intro j _ e
  have hne := MldsaHSecondDraw.copies_ne (program := nat)
  have hcard : Fintype.card (interp 1).K = 2 ^ HField.bits FH := HField.card
  have hpull : ∀ j ∈ MLDSA44.sampleDraws nat, ∀ e : program.Env interp,
      (castElt ((pull e).chal j 0) : (interp 1).K) = castElt (e.chal j 0) := fun j hj e =>
    pull_chal_of e (draws_lt j hj) (draws_field j hj)
  have hst : ∀ c, (pull (e.setChal j c)).stmt = (pull e).stmt ∧
      (pull (e.setChal j c)).asg = (pull e).asg := fun c => ⟨rfl, rfl⟩
  by_cases h0 : j = (NN).sampleSelectDeltaCopy
  · subst h0
    have hs := draws_full (program := program) (NN).sampleSelectDeltaCopy
      (by simp [MLDSA44.sampleDraws])
    refine (probUniform_mono fun c hc => ?_).trans
      ((probUniform_badAt_setChal_le hs.size hs.sampler hs.field
        (MLDSA44.selBadE (pull e)) e).trans ?_)
    · rcases hc with ⟨-, hb⟩ | ⟨h, -⟩
      · have := bothBadAt_iff.1 hb 1
        rw [MLDSA44.selBadE_congr (hst c).1 (hst c).2, hpull _ (by simp [MLDSA44.sampleDraws])]
          at this
        exact this
      · exact absurd h hne
    · rw [show (MLDSA44.selBadE (pull e)).deg = 264 from rfl, hcard, MLDSA44.sampleEpsOf_sel]
      norm_num
  by_cases h1 : j = (NN).sampleMemDeltaCopy
  · subst h1
    have hm := draws_full (program := program) (NN).sampleMemDeltaCopy
      (by simp [MLDSA44.sampleDraws])
    refine (probUniform_mono fun c hc => ?_).trans
      ((probUniform_badAt_setChal_le hm.size hm.sampler hm.field
        (MLDSA44.memBadE (pull e)) e).trans ?_)
    · rcases hc with ⟨h, -⟩ | ⟨-, hb⟩
      · exact absurd h.symm hne
      · have := bothBadAt_iff.1 hb 1
        rw [MLDSA44.memBadE_congr (hst c).1 (hst c).2, hpull _ (by simp [MLDSA44.sampleDraws])]
          at this
        exact this
    · rw [show (MLDSA44.memBadE (pull e)).deg = 295 from
        (MLDSA44.samM nat F0 FH).bad_deg _, hcard, MLDSA44.sampleEpsOf, if_neg (Ne.symm hne)]
      norm_num
  have hno : ∀ c, ¬ redrawEvent F0 FH j (e.setChal j c) := fun c => by
    simp only [redrawEvent, MLDSA44.redrawEvent, not_or, not_and]
    exact ⟨fun h => absurd h h0, fun h => absurd h h1⟩
  simp [IOP.probUniform, hno]

/-! ## The phase bound -/

omit [HField FH] [MldsaHConsts nat FH] in
/-- **The emulated program reads SampleInBall's draws through the renaming** (`MLDSA44.DrawsVia`):
`pull` reads the statement and committed assignment only, keeps the four draws' identifiers and
fields (the challenge map is `id`), each redraw is of its first draw's phase (the program has one
phase) and declared after it. -/
theorem drawsVia_pull :
    MLDSA44.DrawsVia nat (pull (program := program) (F0 := F0) (FH := FH)) id where
  congr e e' hs ha := by
    constructor <;> simp only [pull, pullEnv, hs, ha]
  chal e j hj := pull_chal_of e (draws_lt j hj) (draws_field j hj)
  full j hj := ⟨(isSourceChal_draws j hj).1, draws_full j hj⟩
  copyPhase := by
    -- The program has one phase, so every source challenge is of phase `1`.
    have hph : ∀ j ∈ MLDSA44.sampleDraws nat, (program.challenge j).phase = 1 := fun j hj => by
      have h := isSourceChal_draws j hj
      have := h.2.1
      have := h.2.2.1
      rw [MldsaERedraw.phases (program := program)] at this
      omega
    exact ⟨(hph _ (by simp [MLDSA44.sampleDraws])).trans
        (hph _ (by simp [MLDSA44.sampleDraws])).symm,
      (hph _ (by simp [MLDSA44.sampleDraws])).trans
        (hph _ (by simp [MLDSA44.sampleDraws])).symm⟩
  copyOrder := MldsaHSecondDraw.copyOrder (program := nat)

/-- **SampleInBall's events of a phase within `Π_P₀`'s squared round errors**: over the phase's
challenges of the layout, some event of a source challenge of the phase occurs with probability at
most the sum of `roundError sampleEpsSq` over the phase's challenges
(`MLDSA44.probUniform_redrawEvent_le` through the renaming,
`RealizedProgram.pair_le_sum_chalError`). -/
theorem redrawEvent_phase_le (k : Fin program.phases) (x : program.Valuation interp)
    (a : program.Assignment interp) (r : (program.layout interp).Run) :
    Pr[c ← (program.layout interp).Ch k : ∃ j, program.IsSourceChal j ∧
        (program.challenge j).phase = k + 1 ∧
        redrawEvent F0 FH j
          (program.envOf interp x (program.transcriptOf interp a (r.setChal k c)))] ≤
      ∑ jj : program.ChalAt k, program.chalError interp
        (program.roundError interp (sampleEpsSq program FH)) jj.1 := by
  have hst : ∀ c c' : (program.layout interp).Ch k,
      (program.envOf interp x (program.transcriptOf interp a (r.setChal k c))).stmt =
        (program.envOf interp x (program.transcriptOf interp a (r.setChal k c'))).stmt ∧
      (program.envOf interp x (program.transcriptOf interp a (r.setChal k c))).asg =
        (program.envOf interp x (program.transcriptOf interp a (r.setChal k c'))).asg :=
    fun c c' => ⟨rfl, (agreeOnSource_envOf_transcriptOf x a _).asg.trans
      (agreeOnSource_envOf_transcriptOf x a _).asg.symm⟩
  have h := MLDSA44.probUniform_redrawEvent_le drawsVia_pull
    (fun c => program.envOf interp x (program.transcriptOf interp a (r.setChal k c))) hst
    (fun c jj j hj hjj h0 => envOf_transcriptOf_setChal x a r c
      (hjj ▸ isSourceChal_draws _ hj) h0)
  refine (probUniform_mono fun c hc => ?_).trans (h.trans ?_)
  · obtain ⟨j, -, hj, hev⟩ := hc
    exact ⟨j, hj, hev⟩
  · have hne : ((NN).sampleSelectDelta : ℕ) ≠ (NN).sampleMemDelta :=
      MldsaHSample.sampleDeltas_ne (program := nat)
    -- The native SampleInBall challenges are the emulated program's.
    have hsel : ((NN).sampleSelectDelta : ℕ) = N.sampleSelectDelta :=
      (MldsaEMain.deltas (program := program)).1
    have hmem : ((NN).sampleMemDelta : ℕ) = N.sampleMemDelta :=
      (MldsaEMain.deltas (program := program)).2
    have hpair := pair_le_sum_chalError (I := interp) (sampleEpsSq program FH) k
      (isSourceChal_draws _ (by simp [MLDSA44.sampleDraws]) : program.IsSourceChal
        (NN).sampleSelectDelta)
      (isSourceChal_draws _ (by simp [MLDSA44.sampleDraws]) : program.IsSourceChal
        (NN).sampleMemDelta) hne
    have hs : sampleEpsSq program FH (NN).sampleSelectDelta =
        (264 / 2 ^ HField.bits FH : ℝ≥0) ^ 2 := by
      rw [sampleEpsSq_eq, MLDSA44.sampleEpsSqOf, if_pos hsel]
    have hm : sampleEpsSq program FH (NN).sampleMemDelta =
        (295 / 2 ^ HField.bits FH : ℝ≥0) ^ 2 := by
      rw [sampleEpsSq_eq, MLDSA44.sampleEpsSqOf, if_neg (fun h => hne (h.trans hsel.symm).symm),
        if_pos hmem]
    rw [hs, hm] at hpair
    exact_mod_cast hpair

end Main

section Sound

variable {program : RealizedProgram} [N : MldsaESecondDrawNames program] [MldsaEAlgebra program]
  [MldsaERedrawNames program] [MldsaERedraw program] {F0 FH : RealizedProgram.FieldInterp}
  [RealizedProgram.PrimeCastField F0 pGold] [HField FH]

set_option hygiene false in
local notation "nat" => MldsaEmbed.nat program

set_option hygiene false in
local notation "σ" => MldsaEmbed.σ program

set_option hygiene false in
local notation "NN" => redrawNames program

set_option hygiene false in
local notation "interp" => RealizedProgram.mldsaInterpOf F0 FH

variable [MldsaHHash nat] [MldsaHConsts nat FH]

/-- **The relation from the source program without an event**: both copies hold through the
renaming (`copiesHold_pull`), so where no event occurred SampleInBall's conclusion holds
(`MLDSA44.sampledAt_of_redraws`), and the composition gives the relation (`mem_rel_of_sampled` at
`crossSound` and `algebraSound`). -/
theorem sound_of_redraws :
    ∀ e : program.Env interp, program.StatementOk interp e.stmt → program.SourceSatAt e →
      (∀ j, program.IsSourceChal j → ¬ redrawEvent F0 FH j e) →
        (e.stmt, proj e.stmt e.asg) ∈ rel := by
  intro e _ hs hno
  refine mem_rel_of_sampled crossSound algebraSound hs
    (MLDSA44.sampledAt_of_redraws (program := nat) (hSat hs).core (copiesHold_pull hs) ?_)
  intro j _ hev
  have hj : j ∈ MLDSA44.sampleDraws nat := by
    rcases hev with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp [MLDSA44.sampleDraws]
  exact hno j (isSourceChal_draws j hj) hev

variable (F0 FH) in
/-- **The state function of `Π_P₀`'s soundness** (`RealizedProgram.eventState`) at the relation,
the extractor's projection and SampleInBall's events drawn twice. -/
abbrev sourceState :=
  program.eventState interp rel proj (redrawEvent F0 FH) redrawEvent_use sound_of_redraws

/-- **The source events' phase bound at the squared errors** (`RealizedProgram.SourcePhaseBound`,
`RealizedProgram.sourcePhaseBound_eventState` at `redrawEvent_phase_le`). -/
theorem sourcePhaseBound :
    program.SourcePhaseBound interp rel proj (sourceState F0 FH)
      (program.roundError interp (sampleEpsSq program FH)) :=
  program.sourcePhaseBound_eventState interp rel proj (redrawEvent F0 FH) (sampleEpsSq program FH)
    redrawEvent_use sound_of_redraws redrawEvent_phase_le

/-- **Round-by-round knowledge soundness of `Π_P₀` at the one-draw errors**
(`RealizedProgram.rbr_of_events` at `redrawEvent_bound`): `264/2^bits` at
`h2c.sample.select#2.delta`, `295/2^bits` at `h2c.sample.mem#2.delta`. -/
theorem source_rbr_knowledge_soundness :
    RBRKnowledgeSound rel (program.sourceVerifier interp) (program.sourceExtractor interp proj)
      (sourceState F0 FH) (program.roundError interp
        (MLDSA44.sampleEpsOf (NN).sampleSelectDeltaCopy (NN).sampleMemDeltaCopy
          (HField.bits FH))) :=
  program.rbr_of_events interp rel proj (redrawEvent F0 FH) _ redrawEvent_use redrawEvent_bound
    sound_of_redraws

/-- **The source program is sound at the squared errors** (`RealizedProgram.SourceSound`):
round-by-round knowledge soundness at the one-draw errors (`source_rbr_knowledge_soundness`),
SampleInBall's events of each phase within `(264/2^bits)²` plus `(295/2^bits)²`
(`sourcePhaseBound`), and no error at `γ_end`. -/
theorem sourceSound :
    program.SourceSound interp rel proj (sourceState F0 FH)
      (program.roundError interp (sampleEpsSq program FH)) :=
  ⟨⟨_, source_rbr_knowledge_soundness, program.roundError_final interp _⟩,
    sourcePhaseBound, program.roundError_final interp _⟩

end Sound

end GordieHowe.MLDSA44.Emulated
