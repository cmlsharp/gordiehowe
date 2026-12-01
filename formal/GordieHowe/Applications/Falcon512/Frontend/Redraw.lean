-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Falcon512.Frontend.Basic
public import GordieHowe.Applications.Falcon512.Names.Emulated
public import GordieHowe.Language.Library.TableSelectDoubled
public import GordieHowe.ProofSystem.Program.ForkFigures

public section

/-!
# GordieHowe frontend: an emulated Falcon-512 program drawing `δ` twice

An emulated Falcon-512 program whose source program draws the selection's challenge
`h2p.select.delta` twice (`FalconESecondDrawNames`: the V2 profiles) holds a copy of the route,
`h2p.select#2.route`, at the second draw `h2p.select#2.delta`. Each such program instantiates the
second draw's program facts (`FalconERedraw`); the source program's soundness then holds at the
selection's squared error:

* **the copy argument** (`selCopyArgument`): the selection with the route of copy `i` at draw `i`,
  whose conclusion (the selected words are the first `512` samples below `61445`) holds wherever
  one draw is no root of the selection's event (`selBad`, degree `717`);
* **the events** (`redrawEvent`): at the second draw, both draws are roots, with the challenge-use
  rule (`redrawEvent_use`) and their probabilities over one draw (`redrawEvent_bound`);
* **the phase bound** (`redrawEvent_phase_le`): over the phase's challenges both draws are roots
  with probability at most `(717/2^bits)²`
  (`RealizedProgram.CopyArgument.probUniform_bothBadAt_le`),
  within `Π_P₀`'s squared round errors (`selectEpsSq`) over the phase
  (`RealizedProgram.single_le_sum_chalError`);
* **the source program's soundness** (`sourceSound_of_redraws`): round-by-round knowledge soundness
  of `Π_P₀` at the one-draw errors (`RealizedProgram.rbr_of_events`) and the phase bound at the
  squared errors (`RealizedProgram.SourceSound`), given the hash view and domain `A`'s algebra.
-/

namespace GordieHowe.Falcon512

open GordieHowe.Bits IOP RealizedProgram
open scoped NNReal ENNReal

/-! ## The program facts of the second draw -/

/-- **The program facts of the selection's second draw** (each program with a second draw
instantiates them from its generated facts): the route's copy `h2p.select#2.route` is the
selection's route at the value `h2p.select#2.delta` (`SelectShape.withDelta`), a source predicate;
the value is the challenge `h2p.select#2.delta`, drawn again as `h2p.select.delta` is
(`RealizedProgram.RedrawOk`: of its phase, field and sampler, one coordinate), a source challenge
declared after it. -/
class FalconERedraw (program : RealizedProgram) [N : FalconESecondDrawNames program] :
    Prop where
  /-- The route's copy is the selection's route at the copy value. -/
  copyMatches : program.SelectMatches 717 512 16 N.selectStart N.selectStep N.selectDone
    N.selectRouteCopy (N.selShape.withDelta N.selectDeltaCopyValue)
  /-- The route's copy is a source predicate. -/
  copyRoute : (N.selectRouteCopy : ℕ) < program.predicates.length ∧
    program.inSource (program.predicate N.selectRouteCopy) = true
  /-- The copy value is the challenge `h2p.select#2.delta`. -/
  copyKind : (program.value N.selectDeltaCopyValue).kind = .challenge N.selectDeltaCopy
  /-- The second draw lies in its value's field. -/
  copyField : program.chalField N.selectDeltaCopy = program.valueField N.selectDeltaCopyValue
  /-- The second draw is drawn again as the first is. -/
  copyOk : program.RedrawOk N.selectDelta N.selectDeltaCopy
  /-- The second draw is a source challenge. -/
  isSourceChal_copy : program.IsSourceChal N.selectDeltaCopy
  /-- The second draw is declared after the first. -/
  copyOrder : (N.selectDelta : ℕ) < N.selectDeltaCopy

/-! ## The round errors -/

section Errors

variable (program : RealizedProgram) [N : FalconESecondDrawNames program]
  (FH : RealizedProgram.FieldInterp) [HField FH]

/-- **The round errors of the selection drawn twice** over domain `H`'s field: `(717/2^bits)²` at
`h2p.select.delta`, `0` elsewhere (at its redraw `h2p.select#2.delta` among them). -/
noncomputable def selectEpsSq (j : ℕ) : ℝ≥0 :=
  if j = N.selectDelta then (717 / 2 ^ HField.bits FH) ^ 2 else 0

/-- **The round errors of the selection's second draw alone**: `717/2^bits` at
`h2p.select#2.delta`, `0` elsewhere. -/
noncomputable def redrawEps (j : ℕ) : ℝ≥0 :=
  if j = N.selectDeltaCopy then 717 / 2 ^ HField.bits FH else 0

variable {program FH}

/-- **The squared error at `h2p.select.delta`.** -/
theorem selectEpsSq_delta :
    selectEpsSq program FH N.selectDelta = (717 / 2 ^ HField.bits FH) ^ 2 := by
  simp [selectEpsSq]

/-- **The round errors vanish at the challenges the program does not draw again**, when it draws
`h2p.select.delta` again (`RealizedProgram.redrawOf`): such a challenge is not
`h2p.select.delta`. -/
theorem selectEpsSq_le_of_redrawOf_none
    (hsel : ∃ j', program.redrawOf N.selectDelta = some j') {j : ℕ}
    (hr : program.redrawOf j = none) (q : ℝ≥0) :
    selectEpsSq program FH j ≤ q := by
  unfold selectEpsSq
  split_ifs with h
  · subst h
    obtain ⟨j', h⟩ := hsel
    simp [h] at hr
  · exact zero_le

/-- **The round errors are within numerators `num` over the challenge's field size, squared**, when
`h2p.select.delta` lies in domain `H`'s field (field `0`) and its numerator is at least `717`. -/
theorem selectEpsSq_le_sq {FA : RealizedProgram.FieldInterp}
    (hF : program.chalField N.selectDelta = 0) {num : ℕ → ℕ} (hnum : 717 ≤ num N.selectDelta)
    (j : ℕ) :
    selectEpsSq program FH j ≤
      ((num j : ℝ≥0) /
        Fintype.card ((RealizedProgram.falconInterpOf FH FA) (program.chalField j)).K) ^ 2 := by
  unfold selectEpsSq
  split_ifs with h
  · subst h
    have hc : Fintype.card ((RealizedProgram.falconInterpOf FH FA)
        (program.chalField N.selectDelta)).K = 2 ^ HField.bits FH := by
      rw [hF]
      exact HField.card
    rw [hc]
    push_cast
    gcongr
    exact_mod_cast hnum
  · exact zero_le

end Errors

section Copy

variable {program : RealizedProgram} [N : FalconESecondDrawNames program] [FalconHBase program]
  [FalconERedraw program] {FH FA : RealizedProgram.FieldInterp} [HField FH]
  [FalconSelField program FH FA]

set_option hygiene false in
local notation "interp" => RealizedProgram.falconInterpOf FH FA

/-- **The second draw is one coordinate of field `0`, drawn whole**, as the first
(`FalconHBase.chal0`, `RedrawOk`). -/
theorem selectDeltaCopy_full : program.IsFullScalarChal N.selectDeltaCopy 0 := by
  have h := FalconERedraw.copyOk (program := program)
  obtain ⟨-, h0m, h0f⟩ := FalconHBase.chal0 (program := program)
  exact ⟨h.size, h.sampler.trans h0m, h.field.trans h0f⟩

/-- **The second draw is of the first draw's phase** (`RedrawOk.phase`). -/
theorem selectDeltaCopy_phase :
    (program.challenge N.selectDeltaCopy).phase = (program.challenge N.selectDelta).phase :=
  (FalconERedraw.copyOk (program := program)).phase

/-! ## The copy argument -/

/-- **`δ` of the route's copy is the challenge `h2p.select#2.delta`**, read in the selection's
field. -/
theorem selDeltaCopy_eq (e : program.Env interp) :
    (N.selShape.withDelta N.selectDeltaCopyValue).deltaAt program (program.reader e) =
      RealizedProgram.castElt (e.chal N.selectDeltaCopy 0) := by
  unfold RealizedProgram.SelectShape.deltaAt
  rw [RealizedProgram.evalE_leaf]
  exact RealizedProgram.castElt_reader_of_challenge e FalconERedraw.copyKind
    FalconERedraw.copyField 0

/-- **The selection's soundness at the route's copy**: where the source program holds, the
selected words are the first `512` samples below `61445`, or `h2p.select#2.delta` is a root of the
selection's event (`SelectMatches.firstAccepted_or_badAt` at `FalconERedraw.copyMatches`). -/
theorem firstAccepted_or_badAt_copy {e : program.Env interp} (hs : program.SourceSatAt e) :
    firstAccepted (fun v => decide (v < 61445)) (fun i => Bits.natOfBits (selSample e i)) 512 =
        some (fun j => Bits.natOfBits (selWord e j)) ∨
      (selBad e).BadAt (RealizedProgram.castElt (e.chal N.selectDeltaCopy 0)) := by
  have hsrc := FalconHBase.selectPreds (program := program)
  obtain ⟨hl, hin⟩ := FalconERedraw.copyRoute (program := program)
  rw [← selDeltaCopy_eq]
  exact FalconERedraw.copyMatches.firstAccepted_or_badAt FalconHBase.refsOrdered
    (selConsts.withDelta _) (by norm_num) (by decide) (by decide) hs
    (hs.holdsAt_of_lt (hsrc N.selectStart (by simp)).1 (hsrc N.selectStart (by simp)).2)
    (hs.holdsAt_of_lt (hsrc N.selectStep (by simp)).1 (hsrc N.selectStep (by simp)).2)
    (hs.holdsAt_of_lt (hsrc N.selectDone (by simp)).1 (hsrc N.selectDone (by simp)).2)
    (hs.holdsAt_of_lt hl hin)

/-- **The selection as a copy argument** at challenges `j 0 = h2p.select.delta` and
`j 1 = h2p.select#2.delta`: copy `i` is the source program, with the route of copy `i`; the event is
the selection's (`selBad`, degree `717`); the conclusion is that the selected words are the first
`512` samples below `61445`. -/
noncomputable def selCopyArgument (j : Fin 2 → ℕ) (hj0 : j 0 = N.selectDelta)
    (hj1 : j 1 = N.selectDeltaCopy) :
    CopyArgument program interp j (RealizedProgram.SelectShape.field program N.selShape) where
  Ok _ e := program.SourceSatAt e
  Concl e := firstAccepted (fun v => decide (v < 61445))
    (fun i => Bits.natOfBits (selSample e i)) 512 = some (fun j => Bits.natOfBits (selWord e j))
  ev := selBad
  deg := 717
  deg_le e := (selBad_deg e).le
  correct i e hs hnb := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · refine (firstAccepted_or_badAt hs).resolve_right fun hbad => hnb ?_
      rw [hj0, ← selDelta_eq]
      exact hbad
    · refine (firstAccepted_or_badAt_copy hs).resolve_right fun hbad => hnb ?_
      rw [hj1]
      exact hbad

/-! ## The events -/

variable (FH FA) in
/-- **The selection's event drawn twice**: at the redraw `h2p.select#2.delta` both draws are roots
of the selection's event; no event at any other challenge. -/
def redrawEvent (j : ℕ) (e : program.Env interp) : Prop :=
  j = N.selectDeltaCopy ∧ BothBadAt (selBad e) ![(N.selectDelta : ℕ), N.selectDeltaCopy] e

/-- **The challenge-use rule** (`RealizedProgram.ChallengeUseAt`): the event reads the committed
assignment, the first draw (of its phase, declared earlier) and the redraw. -/
theorem redrawEvent_use : ChallengeUseAt program interp (redrawEvent FH FA) := by
  intro j e e' h
  simp only [redrawEvent, bothBadAt_iff]
  rw [selBad_congr h.stmt h.asg]
  by_cases hj : j = N.selectDeltaCopy
  · subst hj
    have h0 := h.chal N.selectDelta
      (Or.inr ⟨selectDeltaCopy_phase.symm, FalconERedraw.copyOrder.le⟩)
    have h1 := h.chal N.selectDeltaCopy (Or.inr ⟨rfl, le_rfl⟩)
    simp [Fin.forall_fin_two, h0, h1]
  · simp [hj]

/-- **The events' probabilities over one draw**: at most `717/2^bits` at `h2p.select#2.delta`, the
redraw alone a root (`RealizedProgram.probUniform_badAt_setChal_le`); `0` elsewhere. -/
theorem redrawEvent_bound : ∀ j, program.IsSourceChal j → ∀ e : program.Env interp,
    Pr[c ← program.ChalVal interp j : redrawEvent FH FA j (e.setChal j c)] ≤
      redrawEps program FH j := by
  intro j _ e
  by_cases hj : j = N.selectDeltaCopy
  · subst hj
    obtain ⟨hsz, hsm, hf⟩ := selectDeltaCopy_full (program := program)
    refine (probUniform_mono fun c hc => ?_).trans
      ((probUniform_badAt_setChal_le hsz hsm (hf.trans selField.symm) (selBad e) e).trans ?_)
    · have := bothBadAt_iff.1 hc.2 1
      rwa [selBad_congr (e := e.setChal _ c) (e' := e) rfl rfl] at this
    · rw [selBad_deg, card_sel]
      simp [redrawEps]
  · have hno : ∀ c, ¬ redrawEvent FH FA j (e.setChal j c) := fun _ h => hj h.1
    simp [IOP.probUniform, hno]

/-! ## The phase bound -/

/-- **The selection's events of a phase within `Π_P₀`'s squared round errors**: over the phase's
challenges of the layout, some event of a source challenge of the phase occurs with probability at
most the sum of `roundError selectEpsSq` over the phase's challenges: both draws are roots with
probability at most `(717/2^bits)²` (`CopyArgument.probUniform_bothBadAt_le`), the error at
`h2p.select.delta` (`RealizedProgram.single_le_sum_chalError`). -/
theorem redrawEvent_phase_le (k : Fin program.phases) (x : program.Valuation interp)
    (a : program.Assignment interp) (r : (program.layout interp).Run) :
    Pr[c ← (program.layout interp).Ch k : ∃ j, program.IsSourceChal j ∧
        (program.challenge j).phase = k + 1 ∧
        redrawEvent FH FA j
          (program.envOf interp x (program.transcriptOf interp a (r.setChal k c)))] ≤
      ∑ jj : program.ChalAt k, program.chalError interp
        (program.roundError interp (selectEpsSq program FH)) jj.1 := by
  have hsrc0 := FalconHBase.isSourceChal_delta (program := program)
  have hsrc1 := FalconERedraw.isSourceChal_copy (program := program)
  have hsum := single_le_sum_chalError (I := interp) (selectEpsSq program FH) k hsrc0
  by_cases hk : (program.challenge N.selectDelta).phase = k + 1
  · rw [if_pos hk, selectEpsSq_delta] at hsum
    let jj : Fin 2 → program.ChalAt k :=
      ![⟨⟨_, hsrc0.1⟩, hk⟩, ⟨⟨_, hsrc1.1⟩, selectDeltaCopy_phase.trans hk⟩]
    have hne : jj 0 ≠ jj 1 := fun h => (FalconERedraw.copyOrder (program := program)).ne
      (congrArg (fun x : program.ChalAt k => (x.1 : ℕ)) h)
    have hjs : ∀ i, program.IsSourceChal ((jj i).1 : ℕ) := fun i => by
      fin_cases i
      exacts [hsrc0, hsrc1]
    have hj : ∀ i, program.IsFullScalarChal ((jj i).1 : ℕ)
        (RealizedProgram.SelectShape.field program N.selShape) := fun i => by
      obtain ⟨h0s, h0m, h0f⟩ := FalconHBase.chal0 (program := program)
      obtain ⟨h1s, h1m, h1f⟩ := selectDeltaCopy_full (program := program)
      fin_cases i
      · exact ⟨h0s, h0m, h0f.trans selField.symm⟩
      · exact ⟨h1s, h1m, h1f.trans selField.symm⟩
    let A := selCopyArgument (FH := FH) (FA := FA) (fun i => ((jj i).1 : ℕ)) rfl rfl
    have h := CopyArgument.probUniform_bothBadAt_le A hne hj
      (fun c => program.envOf interp x (program.transcriptOf interp a (r.setChal k c)))
      (fun c i h0 => envOf_transcriptOf_setChal x a r c (hjs i) h0)
      (fun c c' => selBad_congr rfl ((agreeOnSource_envOf_transcriptOf x a _).asg.trans
        (agreeOnSource_envOf_transcriptOf x a _).asg.symm))
    refine (probUniform_mono fun c hc => ?_).trans (h.trans ?_)
    · obtain ⟨j, -, -, rfl, hb⟩ := hc
      exact bothBadAt_iff.2 fun i => by
        fin_cases i
        exacts [bothBadAt_iff.1 hb 0, bothBadAt_iff.1 hb 1]
    · have hdeg : A.deg = 717 := rfl
      rw [hdeg, card_sel]
      exact_mod_cast hsum
  · have hno : ∀ c, ¬ ∃ j, program.IsSourceChal j ∧ (program.challenge j).phase = k + 1 ∧
        redrawEvent FH FA j
          (program.envOf interp x (program.transcriptOf interp a (r.setChal k c))) := by
      rintro c ⟨j, -, hj, rfl, -⟩
      exact hk (selectDeltaCopy_phase.symm.trans hj)
    simp [IOP.probUniform, hno]

end Copy

/-! ## Soundness -/

section Sound

variable {program : RealizedProgram} [N : FalconESecondDrawNames program] [FalconHBase program]
  [FalconERedraw program] {FH FA : RealizedProgram.FieldInterp} [HField FH]
  [FalconSelField program FH FA] [AReading FA] [FalconACore program]

set_option hygiene false in
local notation "interp" => RealizedProgram.falconInterpOf FH FA

/-- **The relation from the source program without an event**: where no event occurred one draw
is no root of the selection's event, so the selected words are the first accepted samples
(`CopyArgument.concl_of_not_bothBadAt` at `selCopyArgument`), and the composition gives the
relation (`mem_rel_of_firstAccepted`) given the hash view and the algebra. -/
theorem sound_of_redraws (hv : FalconHashView (program := program) (FH := FH) (FA := FA))
    (hA : AlgebraSound (program := program) (FH := FH) (FA := FA)) :
    ∀ e : program.Env interp, program.StatementOk interp e.stmt → program.SourceSatAt e →
      (∀ j, program.IsSourceChal j → ¬ redrawEvent FH FA j e) →
        (e.stmt, proj e.stmt e.asg) ∈ rel :=
  fun e hok hs hno => mem_rel_of_firstAccepted hv hok hs
    ((selCopyArgument (FH := FH) (FA := FA) ![(N.selectDelta : ℕ), N.selectDeltaCopy] rfl
      rfl).concl_of_not_bothBadAt (fun _ => hs)
      fun hb => hno _ FalconERedraw.isSourceChal_copy ⟨rfl, hb⟩)
    (hA e hs)

/-- **The state function of `Π_P₀`'s soundness** (`RealizedProgram.eventState`) at the relation,
the extractor's projection and the selection's events drawn twice, given the hash view and the
algebra. -/
abbrev redrawState (hv : FalconHashView (program := program) (FH := FH) (FA := FA))
    (hA : AlgebraSound (program := program) (FH := FH) (FA := FA)) :=
  program.eventState interp rel proj (redrawEvent FH FA) redrawEvent_use (sound_of_redraws hv hA)

/-- **The source program is sound at the squared errors** (`RealizedProgram.SourceSound`), given
the hash view and the algebra: round-by-round knowledge soundness of `Π_P₀` at the one-draw errors
(`RealizedProgram.rbr_of_events` at `redrawEvent_bound`), the selection's events of each phase
within `(717/2^bits)²` (`RealizedProgram.sourcePhaseBound_eventState` at `redrawEvent_phase_le`),
and no error at `γ_end`. -/
theorem sourceSound_of_redraws (hv : FalconHashView (program := program) (FH := FH) (FA := FA))
    (hA : AlgebraSound (program := program) (FH := FH) (FA := FA)) :
    program.SourceSound interp rel proj (redrawState hv hA)
      (program.roundError interp (selectEpsSq program FH)) :=
  ⟨⟨_, program.rbr_of_events interp rel proj (redrawEvent FH FA) (redrawEps program FH)
      redrawEvent_use redrawEvent_bound (sound_of_redraws hv hA),
      program.roundError_final interp _⟩,
    program.sourcePhaseBound_eventState interp rel proj (redrawEvent FH FA)
      (selectEpsSq program FH) redrawEvent_use (sound_of_redraws hv hA) redrawEvent_phase_le,
    program.roundError_final interp _⟩

end Sound

end GordieHowe.Falcon512
