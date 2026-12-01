-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.Frontend.Basic
public import GordieHoweCerts.Applications.MLDSA44.Frontend.SampleRedraw

@[expose] public section

/-!
# GordieHowe frontend: a native ML-DSA-44 ring program, SampleInBall drawn twice

A native ML-DSA-44 ring program whose native program draws SampleInBall's challenges twice
(`MLDSA44.MldsaHSecondDraw`, the V2 profile) holds the native program's second draw: its embedding
pairs the native copies `h2c.sample.select#2.route` and `h2c.sample.mem#2` with ring source
predicates (`MldsaRingEmbed.copyCorr`), and the native challenge `j` is the ring's challenge `j + base`
(`MldsaRingFront.chalSucc`). The source program's soundness then follows the route of
`GordieHoweCerts/Applications/MLDSA44/Emulated/Frontend/Redraw.lean`, with the ring's own events:

* **the events** (`ringRedrawEvent`): the selection's at `member.table.gamma`, the signature
  relation's at `signature.r`, and the native SampleInBall events drawn twice
  (`MLDSA44.redrawEvent`) at the ring's images of the native challenges, read through the renaming;
  the challenge-use rule (`ringRedrawEvent_use`) and their probabilities over one challenge
  (`ringRedrawEvent_bound`, errors `ringRedrawEps`);
* **the relation** (`sound_of_redraws`): where no event occurred, both native copies hold through
  the renaming (`copiesHold_pull`), so SampleInBall's conclusion holds
  (`MLDSA44.sampledAt_of_redraws`) and the composition gives the relation (`mem_rel_of_sampled`);
* **the phase bound** (`ringRedrawEvent_phase_le`): the events of a phase within `Π_P₀`'s round
  errors at the squared SampleInBall errors (`ringRedrawEpsSq`): the table's and the relation's
  events by their one-challenge bounds over the phase's tuple
  (`RealizedProgram.probUniform_phase_event_le`), SampleInBall's through the renaming
  (`MLDSA44.probUniform_redrawEvent_le` at `drawsVia_pull`), summed over the four challenges
  (`RealizedProgram.sum_le_sum_chalError`);
* **the source program's soundness** (`sourceSound`): round-by-round knowledge soundness of `Π_P₀`
  at the one-draw errors (`RealizedProgram.rbr_of_events`) and the phase bound at the squared errors
  (`RealizedProgram.SourceSound`);
* **the generated bounds** (`ringRedrawEpsSq_le_of_redrawOf_none`, `ringRedrawEpsSq_le_sq`): the
  obligations of `Configuration.SourceFront.eps_le_of_frac_sq`.
-/

namespace GordieHowe.MLDSA44.Ring.Native

open GordieHowe.Bits GordieHowe.Ring RealizedProgram IOP
open scoped NNReal ENNReal

/-! ## The names of the native program's second draw -/

/-- **The names of the native program's second draw** of a ring program
(`MLDSA44.MldsaNSecondDrawNames` at `MldsaRingEmbed.nat`): each ring program with a second draw
names its native program's generated names. -/
class MldsaRingRedrawNames (program : RealizedProgram) [MldsaRingEmbed program] where
  /-- The native program's names, with the second draw's. -/
  natSecond : MldsaNSecondDrawNames (MldsaRingEmbed.nat program)

/-- **The native program's second-draw names over the embedding's names**: the copies of
`MldsaRingRedrawNames.natSecond` over `MldsaRingEmbed.natNames`, so the native frontends of both
draws and the embedding read one names instance. `natSecond`'s own parent (`toMldsaNNames`) is
replaced by `MldsaRingEmbed.natNames` and read nowhere. -/
@[reducible] def ringRedrawNames (program : RealizedProgram) [MldsaRingEmbed program]
    [R : MldsaRingRedrawNames program] : MldsaNSecondDrawNames (MldsaRingEmbed.nat program) :=
  { R.natSecond with toMldsaNNames := MldsaRingEmbed.natNames }

attribute [instance] ringRedrawNames

section Facts

variable (program : RealizedProgram) [MldsaRingEmbed program] [MldsaRingRedrawNames program]

set_option hygiene false in
local notation "nat" => MldsaRingEmbed.nat program

set_option hygiene false in
local notation "σ" => MldsaRingEmbed.σ program

set_option hygiene false in
local notation "NN" => ringRedrawNames program

/-- **The program facts of SampleInBall's second draw at a ring program** (`MldsaHSecondDraw` at
the native program): the second draw's predicates are the memory check's copy and the route's
(each held by the ring program, `MldsaRingEmbed.copyCorr`). Each ring program with a second draw instantiates it from its
generated facts. -/
class MldsaRingRedraw : Prop extends MldsaHSecondDraw nat where
  /-- The second draw's predicates are the memory check's copy and the route's. -/
  secondDrawPreds_eq : (NN).secondDrawPreds = [(NN).memPermutationCopy, (NN).selectRouteCopy]

end Facts

set_option linter.unusedSectionVars false

variable {program : RealizedProgram} [RN : MldsaRingNNames program] [MldsaRingEmbed program]
  [MldsaRingRelation program]
  [MldsaRingStmt program] [TableSelect program] [MldsaRingFront program]
  [MLDSA44.Native.MldsaAAlgebra (MldsaRingEmbed.nat program)]
  [MldsaRingRedrawNames program] [MldsaRingRedraw program]
  {F0 FH : RealizedProgram.FieldInterp} [QField F0] [HField FH]
  [MLDSA44.MldsaHConsts (MldsaRingEmbed.nat program) FH]

set_option hygiene false in
local notation "interp" => RealizedProgram.mldsaInterpOf F0 FH

set_option hygiene false in
local notation "nat" => MldsaRingEmbed.nat program

set_option hygiene false in
local notation "σ" => MldsaRingEmbed.σ program

set_option hygiene false in
local notation "NN" => ringRedrawNames program

set_option hygiene false in
local notation "base" => (RN.nativeChallenges.base : ℕ)

/-! ## The copies -/

/-- **A held second-draw predicate holds through the renaming** where the ring source program
holds. -/
theorem holdsAt_secondDraw {e : program.Env interp} (hs : program.SourceSatAt e) {k : ℕ}
    (hk : k ∈ (NN).secondDrawPreds.map RealizedProgram.Id.val) :
    (nat).HoldsAt (pull e) ((nat).predicate k).body := by
  obtain ⟨hc, hl, hsrc⟩ := MldsaRingEmbed.copyCorr (program := program) k hk
  exact (holdsAt_pullEnv MldsaRingEmbed.embedding e hc).1 (hs.preds _ (predicate_mem hl) hsrc)

/-- **Both copies of SampleInBall's gadgets hold through the renaming** where the ring source
program holds. -/
theorem copiesHold_pull {e : program.Env interp} (hs : program.SourceSatAt e) :
    MLDSA44.CopiesHold (program := nat) (pull e) := by
  have h := MldsaRingRedraw.secondDrawPreds_eq (program := program)
  exact ⟨holdsAt_secondDraw hs (by rw [h]; simp), holdsAt_secondDraw hs (by rw [h]; simp)⟩

/-! ## The events -/

variable (F0 FH) in
/-- **The source program's events, SampleInBall drawn twice**: the selection's at
`member.table.gamma`, the signature relation's at `signature.r` (`relEvent`), and the native
SampleInBall events drawn twice (`MLDSA44.redrawEvent`) at the ring's challenge `j + base`, read in
the environment read as the native program's. -/
def ringRedrawEvent (j : ℕ) (e : program.Env interp) : Prop :=
  TableSelect.SelBad 0 j e ∨ (j = (RN.signatureRChal : ℕ) ∧ (relEvent e).BadAt (rOf e)) ∨
    ∃ j', j = j' + base ∧ MLDSA44.redrawEvent (program := nat) j' (pull e)

variable (program F0 FH) in
/-- **The events' errors over one challenge**: `5143/|F_q^m|` at `member.table.gamma`,
`2040/|F_q^m|` at `signature.r`, the native one-draw error of challenge `j` at the ring's challenge
`j + base` (`MLDSA44.sampleEpsOf` at the redraws: `264/2^bits`, `295/2^bits`, `0` elsewhere). -/
noncomputable def ringRedrawEps (j : ℕ) : ℝ≥0 :=
  if j = (RN.memberTableGamma : ℕ) then ((5143 : ℕ) : ℝ≥0) / Fintype.card (interp 0).K
  else if j = (RN.signatureRChal : ℕ) then ((2040 : ℕ) : ℝ≥0) / Fintype.card (interp 0).K
  else MLDSA44.sampleEpsOf (NN).sampleSelectDeltaCopy (NN).sampleMemDeltaCopy (HField.bits FH)
    (j - base)

variable (program F0 FH) in
/-- **The round errors, SampleInBall drawn twice**: `5143/|F_q^m|` at `member.table.gamma`,
`2040/|F_q^m|` at `signature.r`, SampleInBall's squared errors at the ring's challenge `j + base`
(`MLDSA44.sampleEpsSqOf`: `(264/2^bits)²` at `h2c.sample.select.delta`, `(295/2^bits)²` at
`h2c.sample.mem.delta`, `0` at the redraws). -/
noncomputable def ringRedrawEpsSq (j : ℕ) : ℝ≥0 :=
  if j = (RN.memberTableGamma : ℕ) then ((5143 : ℕ) : ℝ≥0) / Fintype.card (interp 0).K
  else if j = (RN.signatureRChal : ℕ) then ((2040 : ℕ) : ℝ≥0) / Fintype.card (interp 0).K
  else MLDSA44.sampleEpsSqOf (NN).sampleSelectDelta (NN).sampleMemDelta (HField.bits FH)
    (j - base)

/-- **The challenge-use rule** (`RealizedProgram.ChallengeUseAt`): the selection's
(`TableSelect.selBad_use`), the relation's, and the native one's through the renaming
(`MLDSA44.redrawEvent_use`, `eqUpTo_pull`). -/
theorem ringRedrawEvent_use : RealizedProgram.ChallengeUseAt program interp
    (ringRedrawEvent F0 FH) := by
  intro j e e' h
  unfold ringRedrawEvent
  refine or_congr (TableSelect.selBad_use (f := 0) j h) (or_congr ?_ ⟨?_, ?_⟩)
  · constructor <;> rintro ⟨rfl, hb⟩ <;> refine ⟨rfl, ?_⟩
    · have hr : rOf e = rOf e' := by unfold rOf; rw [h.chal _ (Or.inr ⟨rfl, le_refl _⟩)]
      rwa [← relEvent_congr h.stmt h.asg, ← hr]
    · have hr : rOf e = rOf e' := by unfold rOf; rw [h.chal _ (Or.inr ⟨rfl, le_refl _⟩)]
      rwa [relEvent_congr h.stmt h.asg, hr]
  all_goals rintro ⟨j', rfl, hj'⟩; refine ⟨j', rfl, ?_⟩
  · have h' : RealizedProgram.Env.EqUpTo ((σ).chal j') e e' := by
      rw [MldsaRingFront.chalSucc]; exact h
    exact (MLDSA44.redrawEvent_use (program := nat) j' (eqUpTo_pull h')).1 hj'
  · have h' : RealizedProgram.Env.EqUpTo ((σ).chal j') e e' := by
      rw [MldsaRingFront.chalSucc]; exact h
    exact (MLDSA44.redrawEvent_use (program := nat) j' (eqUpTo_pull h')).2 hj'

omit [QField F0] in
/-- **The events' probabilities over one challenge** (`RealizedProgram.rbr_of_events`' `hbound`):
at most `5143/|F_q^m|` at `member.table.gamma` (`TableSelect.selBad_bound`), `2040/|F_q^m|` at
`signature.r` (`RealizedProgram.probUniform_badAt_setChal_le`) and the native one-draw error at the
ring's challenge `j + base` (`MLDSA44.redrawEvent_bound`, through
`RealizedProgram.probUniform_pullEnv_setChal`). -/
theorem ringRedrawEvent_bound : ∀ j, program.IsSourceChal j → ∀ e : program.Env interp,
    Pr[c ← program.ChalVal interp j : ringRedrawEvent F0 FH j (e.setChal j c)] ≤
      (ringRedrawEps program F0 FH j : ℝ≥0∞) := by
  intro j hj e
  have hchal := (MldsaRingFront.shape (program := program)).2.1
  obtain ⟨-, hr0, hrlt⟩ := MldsaRingFront.chalR (program := program)
  have hglt := MldsaRingFront.gammaLt (program := program)
  rcases MldsaRingFront.chalCases j hj with rfl | rfl | ⟨j, rfl⟩
  · have hset : ∀ c, ringRedrawEvent F0 FH RN.memberTableGamma
        (e.setChal RN.memberTableGamma c) ↔
        TableSelect.SelBad 0 RN.memberTableGamma (e.setChal RN.memberTableGamma c) :=
      fun c => by
        unfold ringRedrawEvent
        refine ⟨fun h => ?_, .inl⟩
        rcases h with h | ⟨h, -⟩ | ⟨j', hj', -⟩
        · exact h
        · omega
        · omega
    simp only [hset]
    have h := TableSelect.selBad_bound (f := 0) domainField_shape e
    rw [hchal] at h
    unfold ringRedrawEps
    rw [if_pos rfl]
    rw [W_eq] at h
    exact h
  · have hset : ∀ c, ringRedrawEvent F0 FH RN.signatureRChal
        (e.setChal RN.signatureRChal c) ↔
        (relEvent e).BadAt (RealizedProgram.castElt
          ((e.setChal RN.signatureRChal c).chal RN.signatureRChal 0)) :=
      fun c => by
        unfold ringRedrawEvent TableSelect.SelBad
        rw [hchal, relEvent_congr (e := e.setChal _ c) (e' := e) rfl rfl]
        constructor
        · rintro (⟨h, -⟩ | ⟨-, h⟩ | ⟨j', hj', -⟩)
          · omega
          · exact h
          · omega
        · exact fun h => .inr (.inl ⟨rfl, h⟩)
    simp only [hset]
    unfold ringRedrawEps
    rw [if_neg hr0, if_pos rfl]
    obtain ⟨hsz, hsm⟩ := MldsaRandomPoint.chalR (program := program)
    refine (RealizedProgram.probUniform_badAt_setChal_le hsz hsm
      (MldsaRandomPoint.rPow (program := program)).chalField (relEvent e) e).trans ?_
    simp [relEvent, ChallengeEvent.prodNonzero]
  · have hnat := (MldsaRingFront.chalIff j).1 hj
    have hset : ∀ c, ringRedrawEvent F0 FH (j + base) (e.setChal (j + base) c) ↔
        MLDSA44.redrawEvent (program := nat) j (pull (e.setChal (j + base) c)) := fun c => by
      unfold ringRedrawEvent TableSelect.SelBad
      rw [hchal]
      constructor
      · rintro (⟨h, -⟩ | ⟨h, -⟩ | ⟨j', hj', h⟩)
        · omega
        · omega
        · obtain rfl : j' = j := by omega
          exact h
      · exact fun h => .inr (.inr ⟨j, rfl, h⟩)
    simp only [hset]
    unfold ringRedrawEps
    rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]
    obtain ⟨hsz', hsm', hsz, hsm, hf⟩ := MldsaRingFront.chalShape j hnat
    rw [← MldsaRingFront.chalSucc (program := program) j] at hsz' hsm' hf ⊢
    rw [RealizedProgram.probUniform_pullEnv_setChal hsz' hsm' hsz hsm hf
      (fun j' h => by rw [MldsaRingFront.chalSucc, MldsaRingFront.chalSucc] at h; omega)]
    exact MLDSA44.redrawEvent_bound (program := nat) j hnat (pull e)

/-! ## The relation -/

omit [QField F0] in
/-- **The native source challenges' events vanish where the ring's do**: the native event at `j`
is the ring's at `j + base` (`MldsaRingFront.chalIff`). -/
theorem not_redrawEvent_pull {e : program.Env interp}
    (hno : ∀ j, program.IsSourceChal j → ¬ ringRedrawEvent F0 FH j e) :
    ∀ j, (nat).IsSourceChal j → ¬ MLDSA44.redrawEvent (program := nat) j (pull e) :=
  fun j hj h => hno (j + base) ((MldsaRingFront.chalIff j).2 hj) (.inr (.inr ⟨j, rfl, h⟩))

/-- **The relation from the source program without an event** (`RealizedProgram.rbr_of_events`'
`hsound`), given the native frontend's hash view of domain `H`'s core: both native copies hold
through the renaming (`copiesHold_pull`), so where no event occurred SampleInBall's conclusion holds
(`MLDSA44.sampledAt_of_redraws`), and the composition gives the relation (`mem_rel_of_sampled`). -/
theorem sound_of_redraws (hv : MLDSA44.HashViewCore nat F0 FH) :
    ∀ e : program.Env interp, program.StatementOk interp e.stmt → program.SourceSatAt e →
      (∀ j, program.IsSourceChal j → ¬ ringRedrawEvent F0 FH j e) →
        (e.stmt, proj e.stmt e.asg) ∈ rel := by
  intro e _ hs hno
  exact mem_rel_of_sampled hv hs
    (fun h => hno RN.memberTableGamma MldsaRingFront.chal0 (.inl h))
    (fun h => hno _ (MldsaRingFront.chalR (program := program)).1 (.inr (.inl ⟨rfl, h⟩)))
    (MLDSA44.sampledAt_of_redraws (program := nat) (hSatCore hs) (copiesHold_pull hs)
      (not_redrawEvent_pull hno))

/-! ## The phase bound -/

omit [QField F0] in
/-- **The ring program reads SampleInBall's draws through the renaming** (`MLDSA44.DrawsVia` at the
challenge map `j ↦ j + base`): `pull` reads the statement and committed assignment only, the native
draw `j` is the ring's challenge `j + base` of the same field (`MldsaRingFront.chalSucc`,
`MldsaRingFront.chalShape`), one coordinate of domain `H`'s field drawn whole, and the redraws keep
their phases (`MldsaRingEmbed.chalPhase`) and order. -/
theorem drawsVia_pull :
    MLDSA44.DrawsVia nat (pull (program := program) (I := interp)) (· + base) := by
  have hsrc : ∀ j ∈ MLDSA44.sampleDraws nat, (nat).IsSourceChal j := by
    intro j hj
    simp only [MLDSA44.sampleDraws, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    · exact MLDSA44.isSourceChal_select
    · exact MLDSA44.isSourceChal_selectCopy
    · exact MLDSA44.isSourceChal_mem
    · exact MLDSA44.isSourceChal_memCopy
  have hfield : ∀ j ∈ MLDSA44.sampleDraws nat, (nat).chalField j = 1 := by
    intro j hj
    obtain ⟨-, -, hs, -, -, hm⟩ := MLDSA44.MldsaHSample.chalFacts (program := nat)
    obtain ⟨hcs, hcm⟩ := MLDSA44.MldsaHSecondDraw.copyChalFacts (program := nat)
    simp only [MLDSA44.sampleDraws, List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl | rfl | rfl
    exacts [hs, hcs.field, hm, hcm.field]
  refine ⟨fun e e' hs ha => ?_, fun e j hj => ?_, fun j hj => ?_, ?_, ?_⟩
  · constructor <;> simp only [pull, pullEnv, hs, ha]
  · obtain ⟨-, -, -, -, hf⟩ := MldsaRingFront.chalShape j (hsrc j hj)
    change (RealizedProgram.castElt (RealizedProgram.castElt (e.chal ((σ).chal j) 0)) :
      (interp 1).K) = _
    rw [MldsaRingFront.chalSucc]
    exact RealizedProgram.castElt_castElt_of_src hf _
  · obtain ⟨hsz, hsm, -, -, hf⟩ := MldsaRingFront.chalShape j (hsrc j hj)
    exact ⟨((MldsaRingFront.chalIff j).2 (hsrc j hj)).1, hsz, hsm, hf.trans (hfield j hj)⟩
  · obtain ⟨hp0, hp1⟩ := MLDSA44.MldsaHSecondDraw.copyPhase (program := nat)
    have hph : ∀ j, (program.challenge (j + base)).phase = ((nat).challenge j).phase := fun j => by
      rw [← MldsaRingFront.chalSucc (program := program) j]
      exact MldsaRingEmbed.chalPhase j
    exact ⟨by rw [hph, hph, hp0], by rw [hph, hph, hp1]⟩
  · obtain ⟨ho0, ho1⟩ := MLDSA44.MldsaHSecondDraw.copyOrder (program := nat)
    exact ⟨Nat.add_lt_add_right ho0 _, Nat.add_lt_add_right ho1 _⟩

/-- **The source events of a phase within `Π_P₀`'s round errors at the squared SampleInBall
errors**: over the phase's challenges of the layout, some event of a source challenge of the phase
occurs with probability at most the sum of `roundError ringRedrawEpsSq` over the phase's
challenges. The selection's and the relation's events are bounded over the tuple by their
one-challenge bounds (`RealizedProgram.probUniform_phase_event_le` at `ringRedrawEvent_bound`),
SampleInBall's through the renaming (`MLDSA44.probUniform_redrawEvent_le` at `drawsVia_pull`), and
the four terms are within the phase's round errors (`RealizedProgram.sum_le_sum_chalError`). -/
theorem ringRedrawEvent_phase_le (k : Fin program.phases) (x : program.Valuation interp)
    (a : program.Assignment interp) (r : (program.layout interp).Run) :
    Pr[c ← (program.layout interp).Ch k : ∃ j, program.IsSourceChal j ∧
        (program.challenge j).phase = k + 1 ∧
        ringRedrawEvent F0 FH j
          (program.envOf interp x (program.transcriptOf interp a (r.setChal k c)))] ≤
      ∑ jj : program.ChalAt k, program.chalError interp
        (program.roundError interp (ringRedrawEpsSq program F0 FH)) jj.1 := by
  classical
  set env := fun c : (program.layout interp).Ch k =>
    program.envOf interp x (program.transcriptOf interp a (r.setChal k c)) with henv
  have hchal := (MldsaRingFront.shape (program := program)).2.1
  obtain ⟨hr, hr0, hrlt⟩ := MldsaRingFront.chalR (program := program)
  have hg := MldsaRingFront.chal0 (program := program)
  have hglt := MldsaRingFront.gammaLt (program := program)
  have hne := MLDSA44.MldsaHSample.sampleDeltas_ne (program := nat)
  -- the selection's draws and the memory check's are the native source challenges `sel`, `mem`
  set sel := ((NN).sampleSelectDelta : ℕ)
  set mem := ((NN).sampleMemDelta : ℕ)
  have hsel : program.IsSourceChal (sel + base) :=
    (MldsaRingFront.chalIff _).2 MLDSA44.isSourceChal_select
  have hmem : program.IsSourceChal (mem + base) :=
    (MldsaRingFront.chalIff _).2 MLDSA44.isSourceChal_mem
  -- One event's part of the phase.
  have hone : ∀ j, program.IsSourceChal j →
      Pr[c ← (program.layout interp).Ch k :
        (program.challenge j).phase = k + 1 ∧ ringRedrawEvent F0 FH j (env c)] ≤
        ((if (program.challenge j).phase = k + 1 then ringRedrawEps program F0 FH j else 0 : ℝ≥0) :
          ℝ≥0∞) := by
    intro j hj
    split_ifs with hk
    · refine (probUniform_mono fun c hc => hc.2).trans ?_
      exact probUniform_phase_event_le (ringRedrawEvent F0 FH) ringRedrawEvent_use hj hk
        (ringRedrawEvent_bound j hj) x a r
    · refine (probUniform_mono (q := fun _ => False) fun c hc => (hk hc.1).elim).trans ?_
      simp [IOP.probUniform]
  have hst : ∀ c c' : (program.layout interp).Ch k, (env c).stmt = (env c').stmt ∧
      (env c).asg = (env c').asg :=
    fun c c' => ⟨rfl, (agreeOnSource_envOf_transcriptOf x a _).asg.trans
      (agreeOnSource_envOf_transcriptOf x a _).asg.symm⟩
  have hsam := MLDSA44.probUniform_redrawEvent_le drawsVia_pull env hst
    (fun c jj j hj hjj h0 => envOf_transcriptOf_setChal x a r c
      (hjj ▸ (MldsaRingFront.chalIff j).2 (by
        simp only [MLDSA44.sampleDraws, List.mem_cons, List.not_mem_nil, or_false] at hj
        rcases hj with rfl | rfl | rfl | rfl
        · exact MLDSA44.isSourceChal_select
        · exact MLDSA44.isSourceChal_selectCopy
        · exact MLDSA44.isSourceChal_mem
        · exact MLDSA44.isSourceChal_memCopy)) h0)
  -- The union over the three kinds of events.
  refine (probUniform_mono (q := fun c =>
      ((program.challenge RN.memberTableGamma).phase = k + 1 ∧
        ringRedrawEvent F0 FH RN.memberTableGamma (env c)) ∨
      ((program.challenge RN.signatureRChal).phase = k + 1 ∧
        ringRedrawEvent F0 FH RN.signatureRChal (env c)) ∨
      ∃ j, (program.challenge (j + base)).phase = k + 1 ∧
        MLDSA44.redrawEvent (program := nat) j (pull (env c))) fun c hc => ?_).trans
    ((probUniform_or_le_add (hone _ hg) (probUniform_or_le_add (hone _ hr) hsam)).trans ?_)
  · obtain ⟨j, -, hp, hev⟩ := hc
    rcases hev with hb | ⟨rfl, hb⟩ | ⟨j', rfl, hb⟩
    · have hj : j = RN.memberTableGamma := by rw [← hchal]; exact hb.1
      subst hj
      exact .inl ⟨hp, .inl hb⟩
    · exact .inr (.inl ⟨hp, .inr (.inl ⟨rfl, hb⟩)⟩)
    · exact .inr (.inr ⟨j', hp, hb⟩)
  -- The four terms are `ringRedrawEpsSq` at four distinct source challenges of the phase.
  have hval : ∀ {j : ℕ}, j ≠ RN.memberTableGamma → j ≠ RN.signatureRChal →
      ringRedrawEpsSq program F0 FH j =
        MLDSA44.sampleEpsSqOf (NN).sampleSelectDelta (NN).sampleMemDelta (HField.bits FH)
          (j - base) := fun h0 h1 => by
    unfold ringRedrawEpsSq
    rw [if_neg h0, if_neg h1]
  have hs1 : sel + base ≠ RN.memberTableGamma := by omega
  have hs2 : sel + base ≠ RN.signatureRChal := by omega
  have hm1 : mem + base ≠ RN.memberTableGamma := by omega
  have hm2 : mem + base ≠ RN.signatureRChal := by omega
  have hsm : sel + base ≠ mem + base := fun h => hne (by omega)
  have hS := sum_le_sum_chalError (I := interp) (ringRedrawEpsSq program F0 FH) k
    {(RN.memberTableGamma : ℕ), (RN.signatureRChal : ℕ), sel + base, mem + base} (by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl | rfl
      exacts [hg, hr, hsel, hmem])
  rw [Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h => hr0 h.symm, Ne.symm hs1, Ne.symm hm1⟩),
    Finset.sum_insert (by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨Ne.symm hs2, Ne.symm hm2⟩),
    Finset.sum_pair hsm] at hS
  have he0 : ringRedrawEps program F0 FH RN.memberTableGamma =
      ringRedrawEpsSq program F0 FH RN.memberTableGamma := by
    unfold ringRedrawEps ringRedrawEpsSq
    rw [if_pos rfl, if_pos rfl]
  have he1 : ringRedrawEps program F0 FH RN.signatureRChal =
      ringRedrawEpsSq program F0 FH RN.signatureRChal := by
    unfold ringRedrawEps ringRedrawEpsSq
    rw [if_neg hr0, if_neg hr0, if_pos rfl, if_pos rfl]
  have he2 : ringRedrawEpsSq program F0 FH (sel + base) = (264 / 2 ^ HField.bits FH : ℝ≥0) ^ 2 := by
    rw [hval hs1 hs2, Nat.add_sub_cancel, MLDSA44.sampleEpsSqOf, if_pos rfl]
  have he3 : ringRedrawEpsSq program F0 FH (mem + base) = (295 / 2 ^ HField.bits FH : ℝ≥0) ^ 2 := by
    rw [hval hm1 hm2, Nat.add_sub_cancel, MLDSA44.sampleEpsSqOf, if_neg (Ne.symm hne), if_pos rfl]
  rw [he2, he3] at hS
  rw [he0, he1]
  exact_mod_cast hS

/-! ## The source program's soundness -/

variable (F0 FH) in
/-- **The state function of `Π_P₀`'s soundness** (`RealizedProgram.eventState`) at the relation,
the extractor's projection and the events drawn twice, given the native frontend's hash view. -/
abbrev redrawState (hv : MLDSA44.HashViewCore nat F0 FH) :=
  program.eventState interp rel proj (ringRedrawEvent F0 FH) ringRedrawEvent_use
    (sound_of_redraws hv)

/-- **The source events' phase bound at the squared errors** (`RealizedProgram.SourcePhaseBound`,
`RealizedProgram.sourcePhaseBound_eventState` at `ringRedrawEvent_phase_le`). -/
theorem redrawPhaseBound (hv : MLDSA44.HashViewCore nat F0 FH) :
    program.SourcePhaseBound interp rel proj (redrawState F0 FH hv)
      (program.roundError interp (ringRedrawEpsSq program F0 FH)) :=
  program.sourcePhaseBound_eventState interp rel proj (ringRedrawEvent F0 FH)
    (ringRedrawEpsSq program F0 FH) ringRedrawEvent_use (sound_of_redraws hv)
    ringRedrawEvent_phase_le

/-- **Round-by-round knowledge soundness of `Π_P₀` at the one-draw errors**
(`RealizedProgram.rbr_of_events` at `ringRedrawEvent_bound`, errors `ringRedrawEps`). -/
theorem redraw_rbr_knowledge_soundness (hv : MLDSA44.HashViewCore nat F0 FH) :
    RBRKnowledgeSound rel (program.sourceVerifier interp) (program.sourceExtractor interp proj)
      (redrawState F0 FH hv) (program.roundError interp (ringRedrawEps program F0 FH)) :=
  program.rbr_of_events interp rel proj (ringRedrawEvent F0 FH) _ ringRedrawEvent_use
    ringRedrawEvent_bound (sound_of_redraws hv)

/-- **The source program is sound at the squared errors** (`RealizedProgram.SourceSound`):
round-by-round knowledge soundness at the one-draw errors (`redraw_rbr_knowledge_soundness`), the
events of each phase within the round errors at `ringRedrawEpsSq` (`redrawPhaseBound`), and no
error at `γ_end`. -/
theorem redrawSourceSound (hv : MLDSA44.HashViewCore nat F0 FH) :
    program.SourceSound interp rel proj (redrawState F0 FH hv)
      (program.roundError interp (ringRedrawEpsSq program F0 FH)) :=
  ⟨⟨_, redraw_rbr_knowledge_soundness hv, program.roundError_final interp _⟩,
    redrawPhaseBound hv, program.roundError_final interp _⟩

/-! ## The generated bounds -/

/-- **The squared errors vanish at the source challenges the program does not draw again, other
than the table's and the relation's**, when it draws SampleInBall's two challenges again
(`RealizedProgram.redrawOf`): such a challenge is the ring's image of a native challenge other than
SampleInBall's two. -/
theorem ringRedrawEpsSq_eq_zero_of_redrawOf_none
    (hsel : ∃ j', program.redrawOf ((NN).sampleSelectDelta + base) = some j')
    (hmem : ∃ j', program.redrawOf ((NN).sampleMemDelta + base) = some j') {j : ℕ}
    (hj : program.IsSourceChal j) (hr : program.redrawOf j = none)
    (h0 : j ≠ RN.memberTableGamma) (h1 : j ≠ RN.signatureRChal) :
    ringRedrawEpsSq program F0 FH j = 0 := by
  rcases MldsaRingFront.chalCases j hj with rfl | rfl | ⟨j, rfl⟩
  · exact absurd rfl h0
  · exact absurd rfl h1
  unfold ringRedrawEpsSq
  rw [if_neg h0, if_neg h1, Nat.add_sub_cancel, MLDSA44.sampleEpsSqOf]
  split_ifs with h2 h3
  · subst h2
    obtain ⟨j', h⟩ := hsel
    simp [h] at hr
  · subst h3
    obtain ⟨j', h⟩ := hmem
    simp [h] at hr
  · rfl

/-- **The squared errors at the challenges drawn again are within numerators `num` over the
challenge's field size, squared**, when the table's and the relation's challenges are not drawn
again, SampleInBall's two lie in domain `H`'s field (field `1`) and their numerators are at least
`264` and `295`. -/
theorem ringRedrawEpsSq_le_sq (hg : program.redrawOf RN.memberTableGamma = none)
    (hr : program.redrawOf RN.signatureRChal = none)
    (hselF : program.chalField ((NN).sampleSelectDelta + base) = 1)
    (hmemF : program.chalField ((NN).sampleMemDelta + base) = 1) {num : ℕ → ℕ}
    (hsel : 264 ≤ num ((NN).sampleSelectDelta + base))
    (hmem : 295 ≤ num ((NN).sampleMemDelta + base)) (j j' : ℕ) (hjs : program.IsSourceChal j)
    (hj : program.redrawOf j = some j') :
    ringRedrawEpsSq program F0 FH j ≤
      ((num j : ℝ≥0) / Fintype.card ((interp) (program.chalField j)).K) ^ 2 := by
  have h0 : j ≠ RN.memberTableGamma := fun h => by rw [h, hg] at hj; cases hj
  have h1 : j ≠ RN.signatureRChal := fun h => by rw [h, hr] at hj; cases hj
  rcases MldsaRingFront.chalCases j hjs with rfl | rfl | ⟨j, rfl⟩
  · exact absurd rfl h0
  · exact absurd rfl h1
  unfold ringRedrawEpsSq
  rw [if_neg h0, if_neg h1, Nat.add_sub_cancel, MLDSA44.sampleEpsSqOf]
  split_ifs with h2 h3
  · subst h2
    have hc : Fintype.card ((interp) (program.chalField ((NN).sampleSelectDelta + base))).K =
        2 ^ HField.bits FH := by rw [hselF]; exact HField.card
    rw [hc]
    push_cast
    gcongr
    exact_mod_cast hsel
  · subst h3
    have hc : Fintype.card ((interp) (program.chalField ((NN).sampleMemDelta + base))).K =
        2 ^ HField.bits FH := by rw [hmemF]; exact HField.card
    rw [hc]
    push_cast
    gcongr
    exact_mod_cast hmem
  · exact zero_le

end GordieHowe.MLDSA44.Ring.Native
