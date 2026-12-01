-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Frontend.Sample
public import GordieHowe.Language.Library.TableSelectDoubled
public import GordieHowe.Applications.MLDSA44.Names.Native

@[expose] public section

/-!
# GordieHowe frontend: SampleInBall drawn twice

A native ML-DSA program at the V2 profile draws SampleInBall's two challenges twice: the selection's
route and the memory check are checked at `h2c.sample.select.delta` and `h2c.sample.mem.delta`
(`sampleSelectDelta`, `sampleMemDelta`) and again, as the copies `h2c.sample.select#2.route` and
`h2c.sample.mem#2` (`selectRouteCopy`, `memPermutationCopy`), at their redraws
(`sampleSelectDeltaCopy`, `sampleMemDeltaCopy`), names of `MldsaNSecondDrawNames`. Each gadget is a
copy argument (`RealizedProgram.CopyArgument`):

* **the copy arguments** (`selCopyArgument`, `memCopyArgument`): where domain `H`'s core and copy
  `i` hold and challenge `i` is no root of the gadget's event (`selBadE`, `memBadE`), the gadget's
  conclusion holds (`acceptedCandidates_of_run`, `shuffles_or_bad`);
* **the events** (`redrawEvent`): at each redraw, both draws are roots of the gadget's event
  (`RealizedProgram.BothBadAt`); nothing at the first draws. Each reads the committed values and
  the draws up to its redraw (`redrawEvent_use`), with probability at most `264/2^bits` and
  `295/2^bits` over the redraw (`redrawEvent_bound`);
* **the phase bound** (`probUniform_redrawEvent_le`): over the uniform tuple of a phase's
  challenges of a program reading the draws through a map of environments (`DrawsVia`: the
  program itself, or an emulated program through its embedding), some event of the phase occurs
  with probability at most `(264/2^bits)²` plus `(295/2^bits)²` (`CopyArgument.comap`,
  `CopyArgument.probUniform_bothBadAt_le`);
* **the soundness** (`sampledAt_of_redraws`): where domain `H`'s core and both copies hold and no
  event occurred, the fixed-stream `SampleInBall` of the stream is H's decoded challenge.
-/

namespace GordieHowe.MLDSA44

open GordieHowe.Bits IOP RealizedProgram
open scoped NNReal ENNReal

/-- **The bodies of SampleInBall's second draw** (`MldsaNNames.secondDrawPreds`): each predicate
of the list is a selection route (`selectRouteLhs`) or a memory check (`memR`, `memW`) at some
value. A program with one draw has none (`MldsaHCopies.of_nil`); a program with a second draw has
them by `MldsaHSecondDraw.toCopies`. -/
class MldsaHCopies (program : RealizedProgram) [N : MldsaNNames program] : Prop where
  /-- Each predicate of `secondDrawPreds` is a route or a memory check at some value. -/
  copy_body : ∀ q ∈ N.secondDrawPreds,
    (∃ v t, (program.predicate q).body =
      .equal N.domainH (selectRouteLhs program v) (.leaf N.zeroH) t) ∨
    (∃ v t, (program.predicate q).body = .equal N.domainH
      (.add (.prod 295 (memR program v)) (.prod 295 (memW program v))) (.leaf N.zeroH) t)

/-- **A program with one draw has the bodies of the second** vacuously. -/
theorem MldsaHCopies.of_nil {program : RealizedProgram} [N : MldsaNNames program]
    (h : N.secondDrawPreds = []) : MldsaHCopies program :=
  ⟨fun q hq => by simp [h] at hq⟩

/-- **The program facts of SampleInBall's second draw** (`MldsaHSample` and), at the program's
names: the copies' delta values are the redraws, one coordinate of `GF(2^bits)` drawn whole, of the
first draws' phases and declared after them; the copies' bodies are the first copies' at the
copies' values (`selectRouteLhs`, `memR`, `memW`); and the redraws are source challenges. Each
program with a second draw instantiates it from its generated facts. -/
class MldsaHSecondDraw (program : RealizedProgram) [N : MldsaNSecondDrawNames program] : Prop
    extends MldsaHSample program where
  /-- `δ` of the selection's copy is the challenge `sampleSelectDeltaCopy`. -/
  selectDeltaCopy_kind : (program.value N.sampleSelectDeltaCopyValue).kind =
    .challenge N.sampleSelectDeltaCopy
  /-- The challenge `sampleSelectDeltaCopy` lies in the field of its value. -/
  selectDeltaCopy_field : program.chalField N.sampleSelectDeltaCopy =
    program.valueField N.sampleSelectDeltaCopyValue
  /-- `δ` of the memory check's copy is the challenge `sampleMemDeltaCopy`. -/
  memDeltaCopy_kind : (program.value N.sampleMemDeltaCopyValue).kind =
    .challenge N.sampleMemDeltaCopy
  /-- The challenge `sampleMemDeltaCopy` lies in the field of its value. -/
  memDeltaCopy_field : program.chalField N.sampleMemDeltaCopy =
    program.valueField N.sampleMemDeltaCopyValue
  /-- The body of `h2c.sample.select#2.route`: the route's at the copy's value. -/
  selectRouteCopy_body : ∃ t, (program.predicate N.selectRouteCopy).body = .equal N.domainH
    (selectRouteLhs program N.sampleSelectDeltaCopyValue) (.leaf N.zeroH) t
  /-- The body of `h2c.sample.mem#2`: the memory check's at the copy's value. -/
  memPermutationCopy_body : ∃ t, (program.predicate N.memPermutationCopy).body = .equal N.domainH
    (.add (.prod 295 (memR program N.sampleMemDeltaCopyValue))
      (.prod 295 (memW program N.sampleMemDeltaCopyValue))) (.leaf N.zeroH) t
  /-- `h2c.sample.select#2.delta` is a source challenge. -/
  selectDeltaCopy_mem : N.sampleSelectDeltaCopy ∈ N.sourceChallenges
  /-- `h2c.sample.mem#2.delta` is a source challenge. -/
  memDeltaCopy_mem : N.sampleMemDeltaCopy ∈ N.sourceChallenges
  /-- The redraws are one coordinate of `GF(2^bits)`, drawn whole. -/
  copyChalFacts : program.IsFullScalarChal N.sampleSelectDeltaCopy 1 ∧
    program.IsFullScalarChal N.sampleMemDeltaCopy 1
  /-- Each redraw is of its first draw's phase. -/
  copyPhase : (program.challenge N.sampleSelectDeltaCopy).phase =
      (program.challenge N.sampleSelectDelta).phase ∧
    (program.challenge N.sampleMemDeltaCopy).phase = (program.challenge N.sampleMemDelta).phase
  /-- Each redraw is declared after its first draw. -/
  copyOrder : (N.sampleSelectDelta : ℕ) < N.sampleSelectDeltaCopy ∧
    (N.sampleMemDelta : ℕ) < N.sampleMemDeltaCopy
  /-- The two redraws are distinct. -/
  copies_ne : (N.sampleSelectDeltaCopy : ℕ) ≠ N.sampleMemDeltaCopy

/-- **The second draw's predicates are a memory check and a route** (`MldsaHCopies`), where
`secondDrawPreds` lists the two copies. -/
theorem MldsaHSecondDraw.toCopies {program : RealizedProgram} [N : MldsaNSecondDrawNames program]
    [MldsaHSecondDraw program]
    (h : N.secondDrawPreds = [N.memPermutationCopy, N.selectRouteCopy]) : MldsaHCopies program := by
  refine ⟨fun q hq => ?_⟩
  rw [h, List.mem_cons, List.mem_singleton] at hq
  rcases hq with rfl | rfl
  · obtain ⟨t, ht⟩ := MldsaHSecondDraw.memPermutationCopy_body (program := program)
    exact Or.inr ⟨_, t, ht⟩
  · obtain ⟨t, ht⟩ := MldsaHSecondDraw.selectRouteCopy_body (program := program)
    exact Or.inl ⟨_, t, ht⟩

/-- **The round errors of SampleInBall's challenges drawn twice** over a field of `2^bits`
elements: `(264/2^bits)²` at `h2c.sample.select.delta` (the challenge `sel`), `(295/2^bits)²` at
`h2c.sample.mem.delta` (the challenge `mem`), `0` elsewhere (at the redraws among them). -/
noncomputable def sampleEpsSqOf (sel mem : ChalId) (bits j : ℕ) : ℝ≥0 :=
  if j = sel then (264 / 2 ^ bits) ^ 2 else if j = mem then (295 / 2 ^ bits) ^ 2 else 0

set_option linter.unusedSectionVars false

variable {program : RealizedProgram} [N : MldsaNSecondDrawNames program] [MldsaHSecondDraw program]
  {F0 FH : FieldInterp} [HField FH] [MldsaHConsts program FH]

set_option hygiene false in
local notation "interp" => mldsaInterpOf F0 FH

/-! ## The copy arguments -/

/-- **Both copies of SampleInBall's gadgets hold**: `h2c.sample.select#2.route` and
`h2c.sample.mem#2`. -/
structure CopiesHold (e : program.Env interp) : Prop where
  /-- The selection's copy holds. -/
  select : program.HoldsAt e (program.predicate N.selectRouteCopy).body
  /-- The memory check's copy holds. -/
  mem : program.HoldsAt e (program.predicate N.memPermutationCopy).body

/-- **The selection as a copy argument** at challenges `j 0 = sampleSelectDelta` and
`j 1 = sampleSelectDeltaCopy`: copy `i` is domain `H`'s core with the route `i`
(`h2c.sample.select.route`, `h2c.sample.select#2.route`); the event is the selection's (`selBadE`,
degree `264`); the conclusion is that the stream's accepted candidates are the selected bytes
(`acceptedCandidates_of_run`). -/
noncomputable def selCopyArgument (j : Fin 2 → ℕ) (hj0 : j 0 = N.sampleSelectDelta)
    (hj1 : j 1 = N.sampleSelectDeltaCopy) : CopyArgument program interp j 1 where
  Ok i e := HSatCore e ∧ program.HoldsAt e (program.predicate (![N.selectRoute,
    N.selectRouteCopy] i)).body
  Concl e := MLDSA44.acceptedCandidates mldsa44 (sibStream (program.reader e)) =
    some fun j => natOfBits (jBits (program.reader e) j)
  ev := selBadE
  deg := 264
  deg_le _ := le_rfl
  correct i e hok hnb := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · refine acceptedCandidates_of_run hok.1 (selectRun hok.1) ?_
      rw [selDelta_eq, ← hj0]
      exact hnb
    · refine acceptedCandidates_of_run hok.1 (selectRunAt hok.1 hok.2
        MldsaHSecondDraw.selectRouteCopy_body) ?_
      rw [evalE_leaf_challenge e MldsaHSecondDraw.selectDeltaCopy_kind
        MldsaHSecondDraw.selectDeltaCopy_field, ← hj1]
      exact hnb

/-- **The memory check as a copy argument** at challenges `j 0 = sampleMemDelta` and
`j 1 = sampleMemDeltaCopy`: copy `i` is domain `H`'s core with the memory check `i`
(`h2c.sample.mem`, `h2c.sample.mem#2`); the event is the memory check's (`memBadE`, degree `295`);
the conclusion is that the cells are the shuffle's (`shuffles_or_bad`). -/
noncomputable def memCopyArgument (j : Fin 2 → ℕ) (hj0 : j 0 = N.sampleMemDelta)
    (hj1 : j 1 = N.sampleMemDeltaCopy) : CopyArgument program interp j 1 where
  Ok i e := HSatCore e ∧ program.HoldsAt e (program.predicate (![N.memPermutation,
    N.memPermutationCopy] i)).body
  Concl e := (samM program F0 FH).Shuffles (samLowered e).base
  ev := memBadE
  deg := 295
  deg_le e := ((samM program F0 FH).bad_deg _).le
  correct i e hok hnb := by
    obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    · refine (shuffles_or_bad hok.1 hok.2 MldsaHShuffle.memPermutation_body).resolve_right ?_
      rw [memDelta_eq, ← hj0]
      exact hnb
    · refine (shuffles_or_bad hok.1 hok.2 MldsaHSecondDraw.memPermutationCopy_body).resolve_right ?_
      rw [memDelta, evalE_leaf_challenge e MldsaHSecondDraw.memDeltaCopy_kind
        MldsaHSecondDraw.memDeltaCopy_field, ← hj1]
      exact hnb

/-! ## The events -/

/-- **SampleInBall's events drawn twice**: at the redraw `h2c.sample.select#2.delta` both draws of
the selection are roots of its event, at `h2c.sample.mem#2.delta` both draws of the memory check
are roots of its event; no event at the first draws. -/
def redrawEvent (j : ℕ) (e : program.Env interp) : Prop :=
  (j = N.sampleSelectDeltaCopy ∧
      BothBadAt (selBadE e) ![(N.sampleSelectDelta : ℕ), N.sampleSelectDeltaCopy] e) ∨
    (j = N.sampleMemDeltaCopy ∧
      BothBadAt (memBadE e) ![(N.sampleMemDelta : ℕ), N.sampleMemDeltaCopy] e)

/-- **The challenge-use rule** (`RealizedProgram.ChallengeUseAt`): each event reads the committed
assignment, its first draw (of its phase, declared earlier) and its redraw. -/
theorem redrawEvent_use : ChallengeUseAt program interp redrawEvent := by
  intro j e e' h
  simp only [redrawEvent, bothBadAt_iff]
  rw [selBadE_congr h.stmt h.asg, memBadE_congr h.stmt h.asg]
  have hne := MldsaHSecondDraw.copies_ne (program := program)
  obtain ⟨hp0, hp1⟩ := MldsaHSecondDraw.copyPhase (program := program)
  obtain ⟨ho0, ho1⟩ := MldsaHSecondDraw.copyOrder (program := program)
  by_cases hj0 : j = N.sampleSelectDeltaCopy
  · subst hj0
    have h0 := h.chal N.sampleSelectDelta (Or.inr ⟨hp0.symm, ho0.le⟩)
    have h1 := h.chal N.sampleSelectDeltaCopy (Or.inr ⟨rfl, le_rfl⟩)
    simp [Fin.forall_fin_two, h0, h1, hne]
  · by_cases hj1 : j = N.sampleMemDeltaCopy
    · subst hj1
      have h0 := h.chal N.sampleMemDelta (Or.inr ⟨hp1.symm, ho1.le⟩)
      have h1 := h.chal N.sampleMemDeltaCopy (Or.inr ⟨rfl, le_rfl⟩)
      simp [Fin.forall_fin_two, h0, h1, Ne.symm hne]
    · simp [hj0, hj1]

/-- **The redraws are source challenges.** -/
theorem isSourceChal_selectCopy : program.IsSourceChal N.sampleSelectDeltaCopy :=
  isSourceChal_iff.2 (List.mem_map_of_mem MldsaHSecondDraw.selectDeltaCopy_mem)

/-- **The redraws are source challenges.** -/
theorem isSourceChal_memCopy : program.IsSourceChal N.sampleMemDeltaCopy :=
  isSourceChal_iff.2 (List.mem_map_of_mem MldsaHSecondDraw.memDeltaCopy_mem)

/-- **The events' probabilities over one challenge** (`RealizedProgram.rbr_of_events`' `hbound`):
at most `264/2^bits` at `h2c.sample.select#2.delta` and `295/2^bits` at `h2c.sample.mem#2.delta`,
the redraw alone a root (`RealizedProgram.probUniform_badAt_setChal_le`); `0` elsewhere. -/
theorem redrawEvent_bound : ∀ j, program.IsSourceChal j → ∀ e : program.Env interp,
    Pr[c ← program.ChalVal interp j : redrawEvent j (e.setChal j c)] ≤
      sampleEpsOf N.sampleSelectDeltaCopy N.sampleMemDeltaCopy (HField.bits FH) j := by
  intro j _ e
  have hne := MldsaHSecondDraw.copies_ne (program := program)
  obtain ⟨hs, hm⟩ := MldsaHSecondDraw.copyChalFacts (program := program)
  have hcard : Fintype.card (interp 1).K = 2 ^ HField.bits FH := HField.card
  by_cases h0 : j = N.sampleSelectDeltaCopy
  · subst h0
    refine (probUniform_mono fun c hc => ?_).trans
      ((probUniform_badAt_setChal_le hs.size hs.sampler hs.field (selBadE e) e).trans ?_)
    · rcases hc with ⟨-, hb⟩ | ⟨h, -⟩
      · have := bothBadAt_iff.1 hb 1
        rwa [selBadE_congr (e := e.setChal _ c) (e' := e) rfl rfl] at this
      · exact absurd h hne
    · rw [show (selBadE e).deg = 264 from rfl, hcard, sampleEpsOf_sel]
      norm_num
  by_cases h1 : j = N.sampleMemDeltaCopy
  · subst h1
    refine (probUniform_mono fun c hc => ?_).trans
      ((probUniform_badAt_setChal_le hm.size hm.sampler hm.field (memBadE e) e).trans ?_)
    · rcases hc with ⟨h, -⟩ | ⟨-, hb⟩
      · exact absurd h.symm hne
      · have := bothBadAt_iff.1 hb 1
        rwa [memBadE_congr (e := e.setChal _ c) (e' := e) rfl rfl] at this
    · rw [show (memBadE e).deg = 295 from (samM program F0 FH).bad_deg _, hcard, sampleEpsOf,
        if_neg (Ne.symm hne)]
      norm_num
  have hno : ∀ c, ¬ redrawEvent j (e.setChal j c) := fun c => by
    simp [redrawEvent, h0, h1]
  simp [IOP.probUniform, hno]

/-! ## The phase bound -/

/-- **Both draws of a gadget are roots, bounded over a phase's tuple**: at the two draws of a
copy argument `A` of a program `ir'` (`j 0`, `j 1`) of phase `k + 1`, in environments `env c` that
read both draws from the phase's tuple `c` and whose statement and committed assignment do not
depend on it, both are roots with probability at most `(deg/2^bits)²`. -/
theorem probUniform_bothBad_le {ir' : RealizedProgram} {k : Fin ir'.phases}
    {jj : Fin 2 → ir'.ChalAt k} (A : CopyArgument ir' interp (fun i => (jj i).1) 1)
    (hne : jj 0 ≠ jj 1) (hj : ∀ i, ir'.IsFullScalarChal (jj i).1 1)
    (hev : ∀ e e' : ir'.Env interp, e.stmt = e'.stmt → e.asg = e'.asg → A.ev e = A.ev e')
    (env : (∀ jj : ir'.ChalAt k, ir'.ChalVal interp jj.1) → ir'.Env interp)
    (hst : ∀ c c', (env c).stmt = (env c').stmt ∧ (env c).asg = (env c').asg)
    (hr : ∀ c i (h0 : 0 < (ir'.challenge (jj i).1).size),
      (env c).chal (jj i).1 0 = (interp (ir'.chalField (jj i).1)).samplerVal _ (c (jj i) ⟨0, h0⟩)) :
    Pr[c ← (∀ jj : ir'.ChalAt k, ir'.ChalVal interp jj.1) :
        BothBadAt (A.ev (env c)) (fun i => (jj i).1) (env c)] ≤
      (((A.deg / 2 ^ HField.bits FH : ℝ≥0) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
  have hcard : Fintype.card (interp 1).K = 2 ^ HField.bits FH := HField.card
  have h := CopyArgument.probUniform_bothBadAt_le A hne hj env hr
    (fun c c' => hev _ _ (hst c c').1 (hst c c').2)
  rw [hcard, Nat.cast_pow, Nat.cast_ofNat] at h
  exact h

variable (program) in
/-- **The four draws**: SampleInBall's challenges and their redraws. -/
def sampleDraws : List ℕ :=
  [N.sampleSelectDelta, N.sampleSelectDeltaCopy, N.sampleMemDelta, N.sampleMemDeltaCopy]

variable (program) in
/-- **SampleInBall's draws read through a map of environments** `π` from a program `ir'` (an
emulated or ring program reading the native program through its embedding), whose challenge `ρ j`
is the native challenge `j`: `π e`'s statement and committed assignment read only `e`'s; each of
the four draws `j` (`sampleDraws`) of `π e`, read in domain `H`'s field, is the challenge `ρ j` of
`e`; each `ρ j` is a challenge of `ir'`, one coordinate of domain `H`'s field drawn whole; each
redraw is of its first draw's phase in `ir'` and declared after it. -/
structure DrawsVia {ir' : RealizedProgram} (π : ir'.Env interp → program.Env interp) (ρ : ℕ → ℕ) :
    Prop where
  /-- `π e`'s statement and committed assignment read only `e`'s. -/
  congr : ∀ e e' : ir'.Env interp, e.stmt = e'.stmt → e.asg = e'.asg →
    (π e).stmt = (π e').stmt ∧ (π e).asg = (π e').asg
  /-- Each draw `j` of `π e` is the challenge `ρ j` of `e`. -/
  chal : ∀ e, ∀ j ∈ sampleDraws program,
    (castElt ((π e).chal j 0) : (interp 1).K) = castElt (e.chal (ρ j) 0)
  /-- Each `ρ j` is a challenge of `ir'`, one coordinate of domain `H`'s field drawn whole. -/
  full : ∀ j ∈ sampleDraws program, ρ j < ir'.challenges.length ∧ ir'.IsFullScalarChal (ρ j) 1
  /-- Each redraw is of its first draw's phase in `ir'`. -/
  copyPhase : (ir'.challenge (ρ N.sampleSelectDeltaCopy)).phase =
      (ir'.challenge (ρ N.sampleSelectDelta)).phase ∧
    (ir'.challenge (ρ N.sampleMemDeltaCopy)).phase = (ir'.challenge (ρ N.sampleMemDelta)).phase
  /-- Each redraw is declared after its first draw in `ir'`. -/
  copyOrder : ρ N.sampleSelectDelta < ρ N.sampleSelectDeltaCopy ∧
    ρ N.sampleMemDelta < ρ N.sampleMemDeltaCopy

/-- **SampleInBall's events of a phase, bounded, through a map of environments**: for a map `π`
from a program `ir'` reading SampleInBall's draws at the challenges `ρ j` (`DrawsVia`), over the
uniform tuple of phase `k + 1`'s challenges of `ir'`, in environments `env c` that read the four
draws from the tuple (`hr`) and whose statement and committed assignment do not depend on it
(`hst`), some event of a native challenge `j` whose challenge `ρ j` is of the phase occurs in
`π (env c)` with probability at most `(264/2^bits)²` if the selection's draws are of the phase, plus
`(295/2^bits)²` if the memory check's are: each gadget's copy argument read through `π`
(`CopyArgument.comap`) is bounded by `probUniform_bothBad_le`, and the union bound. -/
theorem probUniform_redrawEvent_le {ir' : RealizedProgram} {π : ir'.Env interp → program.Env interp}
    {ρ : ℕ → ℕ} (hπ : DrawsVia program π ρ) {k : Fin ir'.phases}
    (env : (∀ jj : ir'.ChalAt k, ir'.ChalVal interp jj.1) → ir'.Env interp)
    (hst : ∀ c c', (env c).stmt = (env c').stmt ∧ (env c).asg = (env c').asg)
    (hr : ∀ c (jj : ir'.ChalAt k), ∀ j ∈ sampleDraws program, (jj.1 : ℕ) = ρ j →
      ∀ h0 : 0 < (ir'.challenge jj.1).size,
        (env c).chal jj.1 0 = (interp (ir'.chalField jj.1)).samplerVal _ (c jj ⟨0, h0⟩)) :
    Pr[c ← (∀ jj : ir'.ChalAt k, ir'.ChalVal interp jj.1) :
        ∃ j, (ir'.challenge (ρ j)).phase = k + 1 ∧ redrawEvent j (π (env c))] ≤
      (((if (ir'.challenge (ρ N.sampleSelectDelta)).phase = k + 1 then
          (264 / 2 ^ HField.bits FH : ℝ≥0) ^ 2 else 0) +
        (if (ir'.challenge (ρ N.sampleMemDelta)).phase = k + 1 then
          (295 / 2 ^ HField.bits FH : ℝ≥0) ^ 2 else 0) : ℝ≥0) : ℝ≥0∞) := by
  obtain ⟨hp0, hp1⟩ := hπ.copyPhase
  obtain ⟨ho0, ho1⟩ := hπ.copyOrder
  refine (probUniform_mono fun c hc => ?_).trans (probUniform_or_le_add
    (p := fun c => (ir'.challenge (ρ N.sampleSelectDelta)).phase = k + 1 ∧
      BothBadAt (selBadE (π (env c))) ![(N.sampleSelectDelta : ℕ), N.sampleSelectDeltaCopy]
        (π (env c)))
    (q := fun c => (ir'.challenge (ρ N.sampleMemDelta)).phase = k + 1 ∧
      BothBadAt (memBadE (π (env c))) ![(N.sampleMemDelta : ℕ), N.sampleMemDeltaCopy]
        (π (env c)))
    ?_ ?_)
  · obtain ⟨j, hj, ⟨rfl, hb⟩ | ⟨rfl, hb⟩⟩ := hc
    · exact .inl ⟨hp0 ▸ hj, hb⟩
    · exact .inr ⟨hp1 ▸ hj, hb⟩
  · split_ifs with hk
    -- Both draws are challenges of the phase.
    · obtain ⟨hl0, hf0⟩ := hπ.full N.sampleSelectDelta (by simp [sampleDraws])
      obtain ⟨hl1, hf1⟩ := hπ.full N.sampleSelectDeltaCopy (by simp [sampleDraws])
      let nj : Fin 2 → ℕ := ![(N.sampleSelectDelta : ℕ), N.sampleSelectDeltaCopy]
      let jj : Fin 2 → ir'.ChalAt k := ![⟨⟨_, hl0⟩, hk⟩, ⟨⟨_, hl1⟩, hp0.trans hk⟩]
      have hne : jj 0 ≠ jj 1 := fun h => ho0.ne (congrArg (fun x : ir'.ChalAt k => (x.1 : ℕ)) h)
      have hjd : ∀ i, nj i ∈ sampleDraws program := fun i => by
        fin_cases i <;> simp [nj, sampleDraws]
      have hjρ : ∀ i, ((jj i).1 : ℕ) = ρ (nj i) := fun i => by fin_cases i <;> rfl
      have hπj : ∀ e i, (castElt ((π e).chal (nj i) 0) : (interp 1).K) =
          castElt (e.chal ((jj i).1 : ℕ) 0) := fun e i => by rw [hjρ]; exact hπ.chal e _ (hjd i)
      let A := (selCopyArgument (F0 := F0) nj rfl rfl).comap π hπj
      have h := probUniform_bothBad_le (F0 := F0) A hne
        (fun i => by fin_cases i; exacts [hf0, hf1])
        (fun e e' hs ha => by
          rw [CopyArgument.comap_ev, CopyArgument.comap_ev]
          exact selBadE_congr (hπ.congr e e' hs ha).1 (hπ.congr e e' hs ha).2)
        env hst (fun c i h0 => hr c (jj i) (nj i) (hjd i) (hjρ i) h0)
      refine (probUniform_mono fun c hc => (CopyArgument.bothBadAt_comap _ π hπj (env c)).2
        (bothBadAt_iff.2 fun i => by
          fin_cases i
          exacts [bothBadAt_iff.1 hc.2 0, bothBadAt_iff.1 hc.2 1])).trans (h.trans_eq ?_)
      simp [A, selCopyArgument]
    · refine (probUniform_mono (q := fun _ => False) fun c hc => (hk hc.1).elim).trans ?_
      simp [IOP.probUniform]
  · split_ifs with hk
    · obtain ⟨hl0, hf0⟩ := hπ.full N.sampleMemDelta (by simp [sampleDraws])
      obtain ⟨hl1, hf1⟩ := hπ.full N.sampleMemDeltaCopy (by simp [sampleDraws])
      let nj : Fin 2 → ℕ := ![(N.sampleMemDelta : ℕ), N.sampleMemDeltaCopy]
      let jj : Fin 2 → ir'.ChalAt k := ![⟨⟨_, hl0⟩, hk⟩, ⟨⟨_, hl1⟩, hp1.trans hk⟩]
      have hne : jj 0 ≠ jj 1 := fun h => ho1.ne (congrArg (fun x : ir'.ChalAt k => (x.1 : ℕ)) h)
      have hjd : ∀ i, nj i ∈ sampleDraws program := fun i => by
        fin_cases i <;> simp [nj, sampleDraws]
      have hjρ : ∀ i, ((jj i).1 : ℕ) = ρ (nj i) := fun i => by fin_cases i <;> rfl
      have hπj : ∀ e i, (castElt ((π e).chal (nj i) 0) : (interp 1).K) =
          castElt (e.chal ((jj i).1 : ℕ) 0) := fun e i => by rw [hjρ]; exact hπ.chal e _ (hjd i)
      let A := (memCopyArgument (F0 := F0) nj rfl rfl).comap π hπj
      have h := probUniform_bothBad_le (F0 := F0) A hne
        (fun i => by fin_cases i; exacts [hf0, hf1])
        (fun e e' hs ha => by
          rw [CopyArgument.comap_ev, CopyArgument.comap_ev]
          exact memBadE_congr (hπ.congr e e' hs ha).1 (hπ.congr e e' hs ha).2)
        env hst (fun c i h0 => hr c (jj i) (nj i) (hjd i) (hjρ i) h0)
      refine (probUniform_mono fun c hc => (CopyArgument.bothBadAt_comap _ π hπj (env c)).2
        (bothBadAt_iff.2 fun i => by
          fin_cases i
          exacts [bothBadAt_iff.1 hc.2 0, bothBadAt_iff.1 hc.2 1])).trans (h.trans_eq ?_)
      simp [A, memCopyArgument]
    · refine (probUniform_mono (q := fun _ => False) fun c hc => (hk hc.1).elim).trans ?_
      simp [IOP.probUniform]

/-! ## Soundness -/

/-- **SampleInBall's soundness drawn twice**: where domain `H`'s core and both copies hold
(`CopiesHold`) and no event occurred at the redraws, the fixed-stream `SampleInBall` of the stream
is H's decoded challenge, whose support and sign are bits: each gadget's conclusion holds at a
draw that is no root (`CopyArgument.concl_of_not_bothBadAt`), so `sampledAt_of` applies. -/
theorem sampledAt_of_redraws {e : program.Env interp} (hs : HSatCore e) (hc : CopiesHold e)
    (hno : ∀ j, program.IsSourceChal j → ¬ redrawEvent j e) : SampledAt (program.reader e) := by
  have hsel := (selCopyArgument (F0 := F0) ![(N.sampleSelectDelta : ℕ), N.sampleSelectDeltaCopy]
    rfl rfl).concl_of_not_bothBadAt (e := e)
    (fun i => by
      fin_cases i
      exacts [⟨hs, selectPred_holds hs (p := N.selectRoute) (by simp)⟩, ⟨hs, hc.select⟩])
    fun hb => hno _ isSourceChal_selectCopy (.inl ⟨rfl, hb⟩)
  have hmem := (memCopyArgument (F0 := F0) ![(N.sampleMemDelta : ℕ), N.sampleMemDeltaCopy]
    rfl rfl).concl_of_not_bothBadAt (e := e)
    (fun i => by
      fin_cases i
      exacts [⟨hs, memPred_holds hs (p := N.memPermutation) (by simp)⟩, ⟨hs, hc.mem⟩])
    fun hb => hno _ isSourceChal_memCopy (.inr ⟨rfl, hb⟩)
  exact sampledAt_of hs hsel hmem

end GordieHowe.MLDSA44
