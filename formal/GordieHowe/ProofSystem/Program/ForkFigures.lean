-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.FieldFJ
public import GordieHowe.ProofSystem.Program.Transcript.ReaderLoads
public import GordieHowe.ProofSystem.Program.ForkJoinMerge
public import GordieHowe.Foundations.ToMathlib.NNRealDyadic
public import GordieHowe.ProofSystem.Program.BCSFormat

@[expose] public section

/-!
# GordieHowe: the figures of a series–parallel transcript from the ready data

The figures a configuration's setting with merges is built from (rounds, leaves, queried columns,
branches, leaf bytes, loads), for the multi-circuit IOP with forked domains on the generic per-field
domain proofs (`GordieHowe.RealizedProgram.ProofSystem.fieldBranches`), stated through numbers of the domains' ready data
(`GordieHowe.RealizedProgram.FieldReady`) and of the program's circuits only. Those numbers are closed terms at a
configuration, so its figures are checked by `decide`.

* **The domain's numbers**: the join's opening test has the certificate's leaves `N` and opened
  columns (`fieldFork_N`, `fieldFork_t`); the
  circuits' shapes are the program's (`circW`, `circL`) under the circuits'
  correspondence (`CircuitsEnforce`, a field of the proof system proved from the GKR certificates;
  `shape_circAt`).
* **The size bounds** (`FitsOk`, decidable; `ForkFits.ofOk`): the arrays at most `Mx` elements, a
  GKR message and the opening test's writes within `2^20` bytes, the challenge reads at most `Lmax`
  (`ForkLoadNumbers` at the circuits' shapes); every domain's (`ForkNumbers`).
* **The transcript's facts** (`fieldForkTranscript_bounds`, `fieldForkTranscriptWith_bounds`)
  and the figures of the composite read through a map (`fieldIop_*`, `fieldIopWith_*`).
* **The rounds** (`forkRoundsAt`, `forkRoundsTotal`): every domain's branches and join from the
  circuits' shapes, and the composite's.
* **The leaves, the queries, the branches and the leaf bytes** of every domain.
-/

namespace GordieHowe.RealizedProgram.ProofSystem.IOP

open SPBCS.Configurations

variable {Stmt W : Type} {rel : Set (Stmt × W)}

/-- **The figures of a multi-circuit IOP with forked domains** a configuration on spBCS
states (`Configuration.Facts`): at most `rounds` rounds, trees of at
most `N` leaves, at most `nq` queried leaves, `kq` bounding the verifier's query count, `D` the
digests of one chain input with the final digests and the seeding's, and `pos` positions. -/
structure Figures (C : IOP Stmt W rel) (rounds N nq kq D pos : ℕ) : Prop where
  /-- The rounds. -/
  rounds_le : ∑ q : C.shape.term.Leaf, C.rounds q.label ≤ rounds
  /-- The leaves of every tree. -/
  leaves_le : ∀ d, (C.oracle d).nLeaves ≤ N
  /-- The queried leaves. -/
  queries_le : ∀ ch, (C.queryList ch).length ≤ nq
  /-- The verifier's query count. -/
  kq_ge : 2 * rounds + ∑ d, C.shape.nb d + nq * (1 + Nat.log 2 (2 * N)) ≤ kq
  /-- The digests of one chain input. -/
  digests_le : max 2 (SPBCS.ProofSystemTranscript.digests (C := C)) + C.merges.nJ + 1 ≤ D
  /-- The positions. -/
  pos_eq : ∑ d, (C.oracle d).nLeaves = pos

end GordieHowe.RealizedProgram.ProofSystem.IOP

namespace GordieHowe.RealizedProgram

open Export ProofSystem.PhaseLayout IOP GordieHowe.QROM GordieHowe.SPBCS SPBCS.Configurations
open scoped NNReal

/-! ## The numbers of one domain -/

section Domain

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams}
  (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) (R : ir.FieldReady I d P)

/-- **The size bounds of domain `d`'s forked proof, as numbers** (decidable): an array of `Mx`
elements fits, the arrays have at most `Mx` elements (`ForkSizesLe`), a GKR message fits, the
opening test's writes fit (`OpeningFig.writeBytes`, `commitWriteBytes`), its leaves have the
numbers' bound (`OpeningFig.leafOk`),
and the challenge reads have at most `Lmax` elements at the circuits' shapes (`ForkLoadNumbers` at
the pads' bound of the domain's GKR form, `gkrPadBound`). -/
def FitsOk (fb Mx Lmax : ℕ) : Prop :=
  9 + Mx * fb ≤ 2 ^ 20 ∧ ForkSizesLe R Mx ∧ 9 + 2 * fb ≤ 2 ^ 20 ∧
    R.cert.fig.writeBytes fb ≤ 2 ^ 20 ∧ R.cert.fig.commitWriteBytes fb ≤ 2 ^ 20 ∧
        R.cert.fig.leafOk = true ∧
    ForkLoadNumbers R (fun i => ir.gkrPadBound d i R.forms.gkr) (ir.circL d) Lmax

instance (fb Mx Lmax : ℕ) : Decidable (FitsOk R fb Mx Lmax) := by
  unfold FitsOk
  infer_instance

variable {src R} in
/-- **The size bounds of domain `d`'s forked proof from its numbers** (`FitsOk`), the circuits'
shapes given the circuits' correspondence `T` (`CircuitsEnforce`). -/
def ForkFits.ofOk (T : ir.CircuitsEnforce I src) (Mx Lmax : ℕ) (h : FitsOk R R.cod.fb Mx Lmax)
    (grants : ForkGrants := {}) : ForkFits src R where
  Mx := Mx
  mx := h.1
  sizes := h.2.1
  gkr := h.2.2.1
  writes := h.2.2.2.1
  commitWrites := h.2.2.2.2.1
  Lmax := Lmax
  loads := forkLoadSizesLe_of src R (fun _ => le_rfl) (fun _ => le_rfl)
    (fun i => (shape_circAt T i).outDim_le) h.2.2.2.2.2.2
  grants := grants

variable {src R} in
/-- **The reads other than the first combination's from their numbers** (`ForkRestNumbers` at the
circuits' shapes), given the circuits' correspondence `T` (`CircuitsEnforce`). -/
theorem forkRestSizesLe_ofOk (T : ir.CircuitsEnforce I src) {Lmax : ℕ}
    (h : ForkRestNumbers R (fun i => ir.gkrPadBound d i R.forms.gkr) (ir.circL d) Lmax) :
    ForkRestSizesLe src R Lmax :=
  forkRestSizesLe_of src R (fun _ => le_rfl) (fun _ => le_rfl)
    (fun i => (shape_circAt T i).outDim_le) h

/-- **The rounds of domain `d`'s branches and join at the circuits' shapes**: the covered
batches' (`forkBatchRounds`), every circuit's GKR moves' bound at the GKR form
(`GkrForm.movesWithin` at its width bound and layers), the join's at most `2 · #edges`, the
Frobenius response's moves (`forkFrobRows`) and the opening test's proof phase
(`OpeningFig.nProof`). -/
def forkRoundsAt : ℕ :=
  forkBatchRounds R + ∑ i, R.forms.gkr.movesWithin (ir.circW d i) (ir.circL d i) +
    (2 * R.rs.length + forkFrobRows R + R.cert.fig.nProof)

variable {src} in
/-- **The rounds of domain `d`'s branches and join** are at most `forkRoundsAt`, given the
circuits' correspondence `T` (`CircuitsEnforce`; `fieldForkShapeOf_rounds`,
`ShapeAtMost.movesAt_le`). -/
theorem fieldFork_rounds_le_at (T : ir.CircuitsEnforce I src) :
    ∑ b, (fieldForkShapeOf src R _ rfl).bn b + (fieldForkShapeOf src R _ rfl).jn ≤
      forkRoundsAt R :=
  (fieldForkShapeOf_rounds src R _ rfl).trans
    (Nat.add_le_add_right (Nat.add_le_add_left
      (Finset.sum_le_sum fun i _ => (shape_circAt T i).movesAt_le _) _) _)

end Domain

/-! ## The phases' errors as one fraction -/

/-- **A sum of fractions as one fraction**: `Σ nᵢ / dᵢ` as `(numerator, denominator)`, over the
product of the denominators. -/
def fracSum : List (ℕ × ℕ) → ℕ × ℕ
  | [] => (0, 1)
  | p :: L => (p.1 * (fracSum L).2 + (fracSum L).1 * p.2, p.2 * (fracSum L).2)

/-- **The sum of the fractions is `fracSum`'s**, every denominator positive. -/
theorem fracSum_eq : ∀ L : List (ℕ × ℕ), (∀ p ∈ L, 0 < p.2) →
    0 < (fracSum L).2 ∧ (L.map fun p => (p.1 : ℝ≥0) / p.2).sum = ((fracSum L).1 : ℝ≥0) / (fracSum L).2
  | [], _ => by simp [fracSum]
  | p :: L, h => by
    obtain ⟨hpos, hsum⟩ := fracSum_eq L fun q hq => h q (List.mem_cons_of_mem _ hq)
    have hp := h p List.mem_cons_self
    refine ⟨Nat.mul_pos hp hpos, ?_⟩
    rw [List.map_cons, List.sum_cons, hsum, fracSum]
    have hp' : (p.2 : ℝ≥0) ≠ 0 := by exact_mod_cast hp.ne'
    have hq' : ((fracSum L).2 : ℝ≥0) ≠ 0 := by exact_mod_cast hpos.ne'
    push_cast
    rw [div_add_div _ _ hp' hq']
    congr 1
    ring

section PhaseErrors

variable {ir : RealizedProgram} {I : Interp}

/-- **`Π_P₀`'s round error at the challenge round of a source challenge `j`** is `ε₀ j`. -/
theorem chalError_roundError (ε₀ : ℕ → ℝ≥0) (j : ℕ) :
    ir.chalError I (ir.roundError I ε₀) j = if ir.IsSourceChal j then ε₀ j else 0 := by
  unfold chalError
  split_ifs with h
  · unfold roundError
    rw [show ir.rounds.get (chalIdx (I := I) h).1 = .chal j from ir.get_pos _]
  · rfl

/-- **A phase's round errors bound one of its source challenges' errors**: for a source challenge
`j`, the sum of `Π_P₀`'s round errors over the challenges of phase `k + 1` is at least `ε₀ j` if `j`
is of the phase. -/
theorem single_le_sum_chalError (ε₀ : ℕ → ℝ≥0) (k : Fin ir.phases) {j : ℕ}
    (hj : ir.IsSourceChal j) :
    (if (ir.challenge j).phase = k + 1 then ε₀ j else 0) ≤
      ∑ jj : ir.ChalAt k, ir.chalError I (ir.roundError I ε₀) jj.1 := by
  split_ifs with hp
  · have hterm : ir.chalError I (ir.roundError I ε₀) (⟨⟨j, hj.1⟩, hp⟩ : ir.ChalAt k).1 = ε₀ j := by
      rw [chalError_roundError, if_pos hj]
    rw [← hterm]
    exact Finset.single_le_sum (f := fun jj : ir.ChalAt k =>
      ir.chalError I (ir.roundError I ε₀) jj.1) (fun _ _ => zero_le) (Finset.mem_univ _)
  · exact zero_le

/-- **A phase's round errors bound two of its source challenges' errors**: for distinct source
challenges `j`, `j'`, the sum of `Π_P₀`'s round errors over the challenges of phase `k + 1` is at
least `ε₀ j` if `j` is of the phase, plus `ε₀ j'` if `j'` is. -/
theorem pair_le_sum_chalError (ε₀ : ℕ → ℝ≥0) (k : Fin ir.phases) {j j' : ℕ}
    (hj : ir.IsSourceChal j) (hj' : ir.IsSourceChal j') (hne : j ≠ j') :
    (if (ir.challenge j).phase = k + 1 then ε₀ j else 0) +
        (if (ir.challenge j').phase = k + 1 then ε₀ j' else 0) ≤
      ∑ jj : ir.ChalAt k, ir.chalError I (ir.roundError I ε₀) jj.1 := by
  classical
  -- The term of a source challenge of the phase.
  have hterm : ∀ {m : ℕ} (hm : ir.IsSourceChal m) (hp : (ir.challenge m).phase = k + 1),
      ir.chalError I (ir.roundError I ε₀) (⟨⟨m, hm.1⟩, hp⟩ : ir.ChalAt k).1 = ε₀ m := by
    intro m hm hp
    rw [chalError_roundError, if_pos hm]
  have hone : ∀ {m : ℕ} (hm : ir.IsSourceChal m) (hp : (ir.challenge m).phase = k + 1),
      ε₀ m ≤ ∑ jj : ir.ChalAt k, ir.chalError I (ir.roundError I ε₀) jj.1 := by
    intro m hm hp
    simpa only [if_pos hp] using single_le_sum_chalError (I := I) ε₀ k hm
  by_cases hp : (ir.challenge j).phase = k + 1 <;> by_cases hp' : (ir.challenge j').phase = k + 1
  · rw [if_pos hp, if_pos hp']
    let a : ir.ChalAt k := ⟨⟨j, hj.1⟩, hp⟩
    let b : ir.ChalAt k := ⟨⟨j', hj'.1⟩, hp'⟩
    have hab : a ≠ b := fun h => hne (congrArg (fun x : ir.ChalAt k => (x.1 : ℕ)) h)
    calc ε₀ j + ε₀ j' = ∑ x ∈ ({a, b} : Finset (ir.ChalAt k)),
          ir.chalError I (ir.roundError I ε₀) x.1 := by
          rw [Finset.sum_pair hab, hterm hj hp, hterm hj' hp']
      _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · rw [if_pos hp, if_neg hp', add_zero]
    exact hone hj hp
  · rw [if_neg hp, if_pos hp', zero_add]
    exact hone hj' hp'
  · rw [if_neg hp, if_neg hp', add_zero]
    exact zero_le

/-- **A phase's round errors bound a set of its source challenges' errors**: for a finite set `s` of
source challenges, the sum over `s` of `ε₀ j` at the challenges of phase `k + 1` is at most the sum
of `Π_P₀`'s round errors over the challenges of that phase (the general form of
`pair_le_sum_chalError`). -/
theorem sum_le_sum_chalError (ε₀ : ℕ → ℝ≥0) (k : Fin ir.phases) (s : Finset ℕ)
    (hs : ∀ j ∈ s, ir.IsSourceChal j) :
    ∑ j ∈ s, (if (ir.challenge j).phase = k + 1 then ε₀ j else 0) ≤
      ∑ jj : ir.ChalAt k, ir.chalError I (ir.roundError I ε₀) jj.1 := by
  classical
  rw [← Finset.sum_filter]
  -- The challenges of `s` of the phase are the images of challenges of the phase.
  let T : Finset (ir.ChalAt k) := Finset.univ.filter fun jj => (jj.1 : ℕ) ∈ s
  have hT : ∑ jj ∈ T, ir.chalError I (ir.roundError I ε₀) jj.1 =
      ∑ j ∈ s.filter (fun j => (ir.challenge j).phase = k + 1), ε₀ j := by
    refine Finset.sum_bij (fun jj _ => (jj.1 : ℕ)) ?_ ?_ ?_ ?_
    · intro jj hjj
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hjj
      exact Finset.mem_filter.2 ⟨hjj, jj.2⟩
    · intro a _ b _ h
      exact Subtype.ext (Fin.ext h)
    · intro j hj
      obtain ⟨hjs, hp⟩ := Finset.mem_filter.1 hj
      exact ⟨⟨⟨j, (hs j hjs).1⟩, hp⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, hjs⟩, rfl⟩
    · intro jj hjj
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hjj
      rw [chalError_roundError, if_pos (hs _ hjj)]
  rw [← hT]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- **An event of one source challenge of a phase is bounded over the phase's tuple** by its
probability over that challenge: for events obeying the challenge-use rule (`huse`,
`ChallengeUseAt`), if the event of the source challenge `j` of phase `k + 1` has probability at
most `ε` over `j` in every environment (`hb`), then over the uniform tuple of the phase's
challenges it has probability at most `ε` in the environment of the layout's transcript. With the
tuple's other coordinates fixed, the environment is the one at the tuple with `j` set
(`envOf_transcriptOf_setChal`, `roundOf_setChal_update`), equal up to `j` to it
(`Env.EqUpTo`). -/
theorem probUniform_phase_event_le (ev : ℕ → ir.Env I → Prop) (huse : ChallengeUseAt ir I ev)
    {k : Fin ir.phases} {j : ℕ} (hj : ir.IsSourceChal j) (hk : (ir.challenge j).phase = k + 1)
    {ε : ℝ≥0} (hb : ∀ e : ir.Env I, Pr[c ← ir.ChalVal I j : ev j (e.setChal j c)] ≤ ε)
    (x : ir.Valuation I) (a : ir.Assignment I) (r : (ir.layout I).Run) :
    Pr[c ← (∀ jj : ir.ChalAt k, ir.ChalVal I jj.1) :
        ev j (ir.envOf I x (ir.transcriptOf I a (r.setChal k c)))] ≤ ε := by
  classical
  let jj : ir.ChalAt k := ⟨⟨j, hj.1⟩, hk⟩
  refine IOP.probUniform_pi_le_of_update (β := fun jj : ir.ChalAt k => ir.ChalVal I jj.1) jj _
    fun f => le_trans (le_of_eq ?_) (hb (ir.envOf I x (ir.transcriptOf I a (r.setChal k f))))
  -- The rounds other than `j`'s do not read the coordinate `jj`.
  have hrd : ∀ (v : ir.ChalVal I j) {rd : Round}, rd ≠ .chal j →
      ir.roundAt I (ir.transcriptOf I a (r.setChal k (Function.update f jj v))) rd =
        ir.roundAt I (ir.transcriptOf I a (r.setChal k f)) rd := by
    intro v rd hne
    rw [roundAt_transcriptOf, roundAt_transcriptOf,
      roundOf_setChal_update a r f jj v (f jj) hne, Function.update_eq_self]
  congr 1
  funext v
  refine propext (huse j ⟨rfl, ?_, fun j' _ => ?_, fun w _ => ?_, fun _ _ _ => rfl⟩)
  · exact congrArg (fun o => Option.getD o ⟨0, 0⟩) (hrd v (rd := .commit) (by simp))
  · funext i
    by_cases hjj : j' = j
    · subst hjj
      simp only [Env.setChal, Function.update_self]
      by_cases hi : i < (ir.challenge j').size
      · rw [dif_pos hi, envOf_transcriptOf_setChal x a r _ (jj := jj) hj hi, Function.update_self]
      · rw [dif_neg hi]
        simp only [envOf, roundAt_transcriptOf, if_pos (ir.chal_mem_rounds.2 hj), dif_neg hi]
    · rw [show ((ir.envOf I x (ir.transcriptOf I a (r.setChal k f))).setChal j v).chal j' =
          (ir.envOf I x (ir.transcriptOf I a (r.setChal k f))).chal j' from
          Function.update_of_ne hjj _ _]
      simp only [envOf, hrd v (show Round.chal j' ≠ .chal j from fun e => hjj (Round.chal.inj e))]
  · funext i
    simp only [Env.setChal, envOf, hrd v (show Round.late (ir.value w).phase ≠ .chal j from
      fun e => Round.noConfusion e)]

variable (ir I) in
/-- **The generated bound of the source error at `j`**: the generated fraction `src j`, and at a
challenge with a redraw its numerator over `|K| − U` squared (the term of `doubledSq`), `K` the
challenge's field and `U` the largest number of values the doubled challenges of its phase and
field avoid (`FigCheck.doubledU`). At a program with no doubled source challenge
(`NoDoubledSource`) every source challenge's bound is its generated fraction
(`sourceBound_of_none`). -/
noncomputable def sourceBound (src : ℕ → ℕ × ℕ) (j : ℕ) : ℝ≥0 :=
  match ir.redrawOf j with
  | none => ((src j).1 : ℝ≥0) / (src j).2
  | some _ => (((src j).1 : ℝ≥0) / (Fintype.card (I (ir.chalField j)).K -
      FigCheck.doubledU ir ((ir.challenge j).phase - 1) (ir.chalField j) : ℕ)) ^ 2

/-- **Without a redraw, the source bound is the generated fraction.** -/
theorem sourceBound_of_none {src : ℕ → ℕ × ℕ} {j : ℕ} (h : ir.redrawOf j = none) :
    ir.sourceBound I src j = ((src j).1 : ℝ≥0) / (src j).2 := by
  rw [sourceBound, h]

/-- **A zero numerator gives a zero source bound.** -/
theorem sourceBound_of_zero {src : ℕ → ℕ × ℕ} {j : ℕ} (h : (src j).1 = 0) :
    ir.sourceBound I src j = 0 := by
  unfold sourceBound
  split <;> simp [h]

variable (ir) in
/-- **The terms of phase `k + 1`'s figure as fractions** (`phaseFigure`): per challenge drawn once,
the source error `src j` of a source challenge and the realization's `Σ n / (c − tmax)` on
`c = cf f` field elements; no term for a doubled challenge or a redraw; per field `f` with a
doubled challenge in the phase, one unit `1 / cf f`. -/
def phaseTerms (cf : ℕ → ℕ) (src : ℕ → ℕ × ℕ) (k : Fin ir.phases) : List (ℕ × ℕ) :=
  ((ir.chalList k).flatMap fun j =>
    if FigCheck.inRedrawPairN ir j.1 = true then [] else
      (if ir.IsSourceChal j.1 then [src j.1] else []) ++
        [(((ir.realErrorTerms j.1).map Prod.fst).sum, cf (ir.chalField j.1) - ir.tmaxOf j.1)]) ++
    (FigCheck.doubledFields ir k).map fun f => (1, cf f)

variable (ir) in
/-- **Every phase's figure within `num / 2^e`, as numbers** (decidable): the redraws' check
(`FigCheck.doubledOkB`, the units' precondition), a redraw that is a source challenge has the
source error `0` (`FigCheck.redrawSourcesB`), and per phase the terms' denominators are positive
and their sum (`fracSum`) is within the dyadic. -/
structure PhaseErrorsOk (cf : ℕ → ℕ) (src : ℕ → ℕ × ℕ) (num e : ℕ) : Prop where
  /-- The redraws' check: the doubled challenges of a field and phase fit one unit. -/
  doubled : FigCheck.doubledOkB ir cf src = true
  /-- A redraw that is a source challenge has the source error `0`. -/
  redrawSources : FigCheck.redrawSourcesB ir src = true
  /-- Every phase's terms have positive denominators and sum to at most `num / 2^e`. -/
  phases : ∀ k, (∀ p ∈ ir.phaseTerms cf src k, 0 < p.2) ∧
    (fracSum (ir.phaseTerms cf src k)).1 * 2 ^ e ≤ num * (fracSum (ir.phaseTerms cf src k)).2

variable (ir) in
/-- **`PhaseErrorsOk` as one conjunction**, for its decision. -/
theorem phaseErrorsOk_iff (cf : ℕ → ℕ) (src : ℕ → ℕ × ℕ) (num e : ℕ) :
    ir.PhaseErrorsOk cf src num e ↔
      FigCheck.doubledOkB ir cf src = true ∧ FigCheck.redrawSourcesB ir src = true ∧
        ∀ k, (∀ p ∈ ir.phaseTerms cf src k, 0 < p.2) ∧
          (fracSum (ir.phaseTerms cf src k)).1 * 2 ^ e ≤
            num * (fracSum (ir.phaseTerms cf src k)).2 :=
  ⟨fun h => ⟨h.doubled, h.redrawSources, h.phases⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, h2, h3⟩⟩

instance (cf : ℕ → ℕ) (src : ℕ → ℕ × ℕ) (num e : ℕ) :
    Decidable (ir.PhaseErrorsOk cf src num e) :=
  decidable_of_iff _ (phaseErrorsOk_iff ir cf src num e).symm

/-- **Phase `k + 1`'s figure is at most `num / 2^e`** (`phaseFigure`): field `f` has `cf f`
elements, every source challenge's error `ε₀ j` is at most its source bound (`sourceBound`), and
the phase's terms have positive denominators and sum to at most `num / 2^e`. -/
theorem phaseFigure_le_at (ε₀ : ℕ → ℝ≥0) {cf : ℕ → ℕ} {src : ℕ → ℕ × ℕ} {num e : ℕ}
    (hcard : ∀ f, Fintype.card (I f).K = cf f)
    (hsrc : ∀ j, ir.IsSourceChal j → ε₀ j ≤ ir.sourceBound I src j)
    (k : Fin ir.phases) (hpos : ∀ p ∈ ir.phaseTerms cf src k, 0 < p.2)
    (hle : (fracSum (ir.phaseTerms cf src k)).1 * 2 ^ e ≤
      num * (fracSum (ir.phaseTerms cf src k)).2) :
    ir.phaseFigure I (ir.roundError I ε₀) k ≤ (num : ℝ≥0) / 2 ^ e := by
  obtain ⟨hden, hsum⟩ := fracSum_eq _ hpos
  have hl : ir.phaseFigure I (ir.roundError I ε₀) k =
      ((ir.chalList k).map fun j : ir.ChalAt k =>
        if FigCheck.inRedrawPairN ir j.1 = true then 0
        else ir.chalError I (ir.roundError I ε₀) j.1 + ir.realError I j.1).sum +
        ir.doubledUnits I k := by
    rw [phaseFigure, ← List.sum_toFinset _ (chalList_nodup k)]
    refine congrArg (· + _) ?_
    congr 1
    exact (Finset.eq_univ_of_forall fun j => List.mem_toFinset.2 (mem_chalList k j)).symm
  rw [hl]
  refine le_trans ?_ (hsum.le.trans ?_)
  · have key : ∀ (L : List (ir.ChalAt k)) (g : ir.ChalAt k → List (ℕ × ℕ)),
        ((L.flatMap g).map fun p => (p.1 : ℝ≥0) / p.2).sum =
          (L.map fun x => ((g x).map fun p => (p.1 : ℝ≥0) / p.2).sum).sum := by
      intro L g
      induction L with
      | nil => rfl
      | cons x L ih => rw [List.flatMap_cons, List.map_append, List.sum_append, ih]; rfl
    rw [phaseTerms, List.map_append, List.sum_append, key]
    refine add_le_add (List.sum_le_sum fun j _ => ?_) (le_of_eq ?_)
    · split_ifs with hd hj
      · simp
      · have hn : ir.redrawOf j.1 = none := by
          simp only [FigCheck.inRedrawPairN, Bool.or_eq_true, not_or, Bool.not_eq_true,
            Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hd
          exact hd.1
        rw [chalError_roundError, realError_eq hn, hcard, if_pos hj]
        simp only [List.singleton_append, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil, add_zero]
        exact add_le_add ((hsrc _ hj).trans_eq (sourceBound_of_none hn)) le_rfl
      · have hn : ir.redrawOf j.1 = none := by
          simp only [FigCheck.inRedrawPairN, Bool.or_eq_true, not_or, Bool.not_eq_true,
            Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hd
          exact hd.1
        rw [chalError_roundError, realError_eq hn, hcard, if_neg hj]
        simp
    · rw [doubledUnits, List.map_map]
      refine congrArg List.sum (List.map_congr_left fun f _ => ?_)
      simp only [Function.comp_apply, hcard, Nat.cast_one]
  · rw [div_le_div_iff₀ (by exact_mod_cast hden) (by positivity)]
    exact_mod_cast hle

/-- **Every phase's figure is at most `num / 2^e`** (`phaseFigure`): field `f` has `cf f`
elements, every source challenge's error `ε₀ j` is at most its source bound (`sourceBound`), and
the phases' terms pass `PhaseErrorsOk`. -/
theorem phaseFigure_le_of (ε₀ : ℕ → ℝ≥0) {cf : ℕ → ℕ} {src : ℕ → ℕ × ℕ} {num e : ℕ}
    (hcard : ∀ f, Fintype.card (I f).K = cf f)
    (hsrc : ∀ j, ir.IsSourceChal j → ε₀ j ≤ ir.sourceBound I src j)
    (h : ir.PhaseErrorsOk cf src num e) (k : Fin ir.phases) :
    ir.phaseFigure I (ir.roundError I ε₀) k ≤ (num : ℝ≥0) / 2 ^ e :=
  phaseFigure_le_at ε₀ hcard hsrc k (h.phases k).1 (h.phases k).2

end PhaseErrors

/-! ## The readers of the challenges' values -/

section Readers

/-- **The test of a sampler at a field reader `rd` on `c` field elements** (decidable): a sampler
is not of a node, and the lookup challenge of `[0, T)` leaves enough elements for `rd` repeated
until its value is outside the table values (`CReader.avoid`). -/
def samplerOk (rd : Load) (c : ℕ) : Sampler → Prop
  | .full => True
  | .node _ => False
  | .fieldMinusTables (.range T) => 2 * (rd.draws + 1) * 3 ^ rd.draws * T ≤ c
  | .fieldMinusTables (.packedRows _) => True
  | .fieldMinusTables (.union _ _) => True

instance (rd : Load) (c : ℕ) (s : Sampler) : Decidable (samplerOk rd c s) := by
  rcases s with _ | _ | (_ | _ | _) <;> unfold samplerOk <;> infer_instance

/-- **The reader of a sampler's values** at a reader `rd` of the field (`samplerOk` given): `rd`
itself for a whole element, packed rows or a union, and `rd` repeated until its value is outside the
values of `[0, T)` for the lookup challenge of `T` (`CReader.avoid`). -/
def samplerReader {F : FieldInterp} (rd : CReader F.K) :
    (s : Sampler) → samplerOk rd.load (Fintype.card F.K) s → CReader (F.SamplerTy s)
  | .full, _ => rd
  | .node _, h => h.elim
  | .fieldMinusTables (.range T), h => rd.avoid (Range.excluded F.K T)
      ((Nat.mul_le_mul_left _ (Range.card_excluded_le T)).trans h) (Configurations.excludedListing F.K T)
      ⟨T, Range.natCast_notMem_excluded T⟩
  | .fieldMinusTables (.packedRows _), _ => rd
  | .fieldMinusTables (.union _ _), _ => rd

/-- **The load of a sampler's reader**: `rd`'s, or for a lookup challenge two more draws of twice
the bytes (`CReader.avoid`). -/
def samplerLoad (rd : Load) : Sampler → Load
  | .fieldMinusTables (.range _) => ⟨rd.draws + 2, 2 * rd.bytes⟩
  | _ => rd

theorem samplerReader_load {F : FieldInterp} (rd : CReader F.K) (s : Sampler)
    (h : samplerOk rd.load (Fintype.card F.K) s) : (samplerReader rd s h).load = samplerLoad rd.load s := by
  rcases s with _ | _ | (_ | _ | _)
  · rfl
  · exact h.elim
  · rfl
  · rfl
  · rfl

variable {ir : RealizedProgram} {I : Interp}

variable (ir) in
/-- **The readers' test of a program** (decidable): every challenge's sampler passes `samplerOk` at
its field's reader `rd` on `cf` field elements. -/
def ReadersOk (rd : ℕ → Load) (cf : ℕ → ℕ) : Prop :=
  ∀ j : Fin ir.challenges.length, samplerOk (rd (ir.chalField j)) (cf (ir.chalField j))
    (ir.challenge j).sampler

instance (rd : ℕ → Load) (cf : ℕ → ℕ) : Decidable (ir.ReadersOk rd cf) := by
  unfold ReadersOk
  infer_instance

/-- **The readers of the challenges' values** at the fields' readers `rd` (`samplerReader`), on
fields of `cf f` elements passing `ReadersOk`. -/
def stdReaders (rd : ∀ f, CReader (I f).K) {cf : ℕ → ℕ} (hcard : ∀ f, Fintype.card (I f).K = cf f)
    (h : ir.ReadersOk (fun f => (rd f).load) cf) : SamplerReaders I ir := fun j =>
  samplerReader (rd (ir.chalField j)) (ir.challenge j).sampler ((hcard _).symm ▸ h j)

/-- **Every challenge's draws are within `L`** at the readers `stdReaders` when every challenge's
`samplerLoad` repeated `size` times is (decidable). -/
theorem chalLoad_stdReaders_le (rd : ∀ f, CReader (I f).K) {cf : ℕ → ℕ}
    (hcard : ∀ f, Fintype.card (I f).K = cf f) (h : ir.ReadersOk (fun f => (rd f).load) cf)
    {L : Load} (hL : ∀ j : Fin ir.challenges.length,
      ((samplerLoad (rd (ir.chalField j)).load (ir.challenge j).sampler).nsmul
        (ir.challenge j).size).draws ≤ L.draws ∧
      ((samplerLoad (rd (ir.chalField j)).load (ir.challenge j).sampler).nsmul
        (ir.challenge j).size).bytes ≤ L.bytes)
    (k : Fin ir.phases) (j : ir.ChalAt k) : ir.chalLoad (stdReaders rd hcard h) j.1 ≤ L := by
  unfold chalLoad stdReaders
  rw [samplerReader_load, Load.le_iff]
  exact hL j.1

end Readers

/-! ## The numbers of the domains -/

section Domains

variable {ir : RealizedProgram} {I : Interp} {P : ProofParams}

variable (R : ∀ d : Fin ir.domains.length, ir.FieldReady I d P)

/-- **The rounds of the composite at the circuits' shapes**: the commitment round, two commit
rounds per domain, two rounds per phase, and every domain's branches and join (`forkRoundsAt`). -/
def forkRoundsTotal : ℕ :=
  1 + (2 * ir.domains.length + 2 * ir.phases) + ∑ d, forkRoundsAt (R d)

/-- **The numbers of the forked domains of a configuration**: every domain's largest array `Mx`
and its largest challenge read `Lmax`, with their size bounds (`FitsOk`) at the domain's field codec
(`FieldReady.cod`). -/
structure ForkNumbers where
  /-- The largest array of domain `d`. -/
  Mx : Fin ir.domains.length → ℕ
  /-- The largest challenge read of domain `d`. -/
  Lmax : Fin ir.domains.length → ℕ
  /-- The size bounds. -/
  ok : ∀ d, FitsOk (R d) (R d).cod.fb (Mx d) (Lmax d)
  /-- The stream grants of domain `d`'s join (none by default). -/
  grants : Fin ir.domains.length → ForkGrants := fun _ => {}

variable {R} (Nm : ForkNumbers R)

/-- **The size bounds of every domain** (`ForkFits.ofOk`) given the circuits' correspondence `T`
(`CircuitsEnforce`). -/
def ForkNumbers.fits {src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c}
    (T : ir.CircuitsEnforce I src) (d : Fin ir.domains.length) : ForkFits src (R d) :=
  ForkFits.ofOk T (Nm.Mx d) (Nm.Lmax d) (Nm.ok d) (Nm.grants d)

/-- **The bytes of a serialized column of domain `d`** at `Lmax` reads
(`OpeningFig.leafBytesWithin`). -/
def ForkNumbers.leafBytes (d : Fin ir.domains.length) : ℕ :=
  (R d).cert.fig.leafBytesWithin (R d).cod.fb (Nm.Lmax d)

/-- **The bounds of a transcript's figures** (decidable): at most `2^8` domains of at most `2^8`
branches, columns of at most `2^40` bytes, at most `maxRounds` rounds, and fields' readers that
grant nothing. -/
def ForkNumbers.BoundsOk : Prop :=
  ir.domains.length ≤ 2 ^ 8 ∧ (∀ d : Fin ir.domains.length, ir.nBranch d (R d).Pk ≤ 2 ^ 8) ∧
    (∀ d, Nm.leafBytes d ≤ 2 ^ 40) ∧ forkRoundsTotal R ≤ maxRounds ∧
    ∀ d, (R d).cod.rd.grant = 0

instance : Decidable Nm.BoundsOk := by
  unfold ForkNumbers.BoundsOk
  infer_instance

variable (R) in
/-- **The figures of the composite as numbers** (decidable, `ProofSystem.IOP.Figures`). -/
def FiguresOk (rounds N nq kq D pos : ℕ) : Prop :=
  forkRoundsTotal R ≤ rounds ∧ (∀ d : Fin ir.domains.length, (R d).cert.fig.leaves ≤ N) ∧
    ∑ d, (R d).cert.fig.queries ≤ nq ∧
    2 * rounds + ∑ d : Fin ir.domains.length, ir.nBranch d (R d).Pk +
      nq * (1 + Nat.log 2 (2 * N)) ≤ kq ∧
    max 2 (forkRoundsTotal R * ir.domains.length) +
      (Finset.univ.sup fun d : Fin ir.domains.length => ir.nBranch d (R d).Pk) + 1 ≤ D ∧
    ∑ d, (R d).cert.fig.leaves = pos

instance (rounds N nq kq D pos : ℕ) :
    Decidable (FiguresOk R rounds N nq kq D pos) := by
  unfold FiguresOk
  infer_instance

end Domains

namespace ProofSystem

variable {P : ProofParams} {ir : RealizedProgram} {I : Interp} (B : ir.ProofSystem P I)
  {R : ∀ d : Fin ir.domains.length, ir.FieldReady I d P} {W : Type}
  {rel : Set (ir.Valuation I × W)}
  (Lw : Lowering (ir.layout I) (Constraint.guard (ir.stmtOk I) (Constraint.ofRel rel))
    (GordieHowe.Domain.lowered (B.withFieldProofs R).domains))

/-- **The composite on the generic per-field domain proofs** before its statement is read
(`FieldBranches.iopOf`). -/
abbrev fieldIopBase := (B.fieldBranches R).iopOf Lw

variable (R) in
/-- **The rounds of the composite** are at most `forkRoundsTotal` under the circuits'
correspondence (`CircuitsEnforce`; `IOP.sum_rounds`, `fieldFork_rounds_le_at`). -/
theorem fieldIopBase_rounds_le :
    ∑ q : (B.fieldIopBase (R := R) Lw).shape.term.Leaf, (B.fieldIopBase Lw).rounds q.label ≤
      forkRoundsTotal R := by
  rw [IOP.sum_rounds]
  have hnc : ∀ d, ((B.fieldIopBase (R := R) Lw).circuit d).nc = 2 := fun d =>
    nc_fieldForkShapeOf B.src (R d) _ rfl
  have happ : (B.fieldIopBase (R := R) Lw).app.n = 2 * ir.phases := rfl
  have h1 : ∑ d, ((B.fieldIopBase (R := R) Lw).circuit d).nc + (B.fieldIopBase (R := R) Lw).app.n =
      2 * ir.domains.length + 2 * ir.phases := by
    rw [Finset.sum_congr rfl fun d _ => hnc d, happ, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul, mul_comm]
    rfl
  have h2 : ∑ d, (∑ b, ((B.fieldIopBase (R := R) Lw).circuit d).bn b +
      ((B.fieldIopBase (R := R) Lw).circuit d).jn) ≤ ∑ d, forkRoundsAt (R d) :=
    Finset.sum_le_sum fun d _ => fieldFork_rounds_le_at (R d) B.enforce
  exact Nat.add_le_add (Nat.add_le_add_left h1.le 1) h2

variable {Stmt : Type} (f : Stmt → ir.Valuation I)

/-! ### The figures of the composite read through a map

The same facts for `fieldIop` (the statement read through `f`) and `fieldIopWith` (also checked
by `chk`): both keep the domains, their oracles and the application phase's rounds. -/

/-- **Domain `d`'s tree has the certificate's `N` leaves.** -/
theorem fieldIop_nLeaves (d : Fin ir.domains.length) :
    ((B.fieldIop R Lw f).oracle d).nLeaves = (R d).cert.fig.leaves :=
  nLeaves_fieldForkOracleOf B.src (R d) _ rfl

/-- **Domain `d`'s verdict reads the certificate's `nreq` columns.** -/
theorem fieldIop_queries (d : Fin ir.domains.length)
    (ch : ((B.fieldIop R Lw f).circuit d).join.Challenges) :
    (((B.fieldIop R Lw f).oracle d).queries ch).card = (R d).cert.fig.queries :=
  card_queries_fieldForkOracleOf B.src (R d) _ rfl ch

/-- **The queried leaves are at most the domains' opened columns.** -/
theorem fieldIop_queryList_le (ch) :
    ((B.fieldIop R Lw f).queryList ch).length ≤ ∑ d, (R d).cert.fig.queries :=
  (B.fieldIop R Lw f).length_queryList_le (fun d ch => (B.fieldIop_queries Lw f d ch).le) ch

/-- **The positions are the domains' columns.** -/
theorem fieldIop_pos :
    ∑ d, ((B.fieldIop R Lw f).oracle d).nLeaves = ∑ d, (R d).cert.fig.leaves :=
  Finset.sum_congr rfl fun d _ => B.fieldIop_nLeaves Lw f d

/-- **The verifier's query count** (as `Configuration.GrantedFacts.kq_ge` states it), from the
domains' branches (`nBranch`). -/
theorem fieldIop_kq_ge {r nq N kq : ℕ}
    (h : 2 * r + ∑ d : Fin ir.domains.length, ir.nBranch d (R d).Pk +
      nq * (1 + Nat.log 2 (2 * N)) ≤ kq) :
    2 * r + ∑ d, (B.fieldIop R Lw f).shape.nb d + nq * (1 + Nat.log 2 (2 * N)) ≤ kq := by
  rwa [show ∑ d, (B.fieldIop R Lw f).shape.nb d = ∑ d : Fin ir.domains.length, ir.nBranch d (R d).Pk
    from Finset.sum_congr rfl fun d _ => nb_fieldForkShapeOf B.src (R d) _ rfl]

/-- **Domain `d`'s tree has the certificate's `N` leaves** (with a statement check). -/
theorem fieldIopWith_nLeaves (chk : Stmt → Bool) (d : Fin ir.domains.length)
    :
    ((B.fieldIopWith R Lw f chk).oracle d).nLeaves = (R d).cert.fig.leaves :=
  nLeaves_fieldForkOracleOf B.src (R d) _ rfl

/-- **Domain `d`'s verdict reads the certificate's `nreq` columns** (with a statement check). -/
theorem fieldIopWith_queries (chk : Stmt → Bool) (d : Fin ir.domains.length)
   
    (ch : ((B.fieldIopWith R Lw f chk).circuit d).join.Challenges) :
    (((B.fieldIopWith R Lw f chk).oracle d).queries ch).card = (R d).cert.fig.queries :=
  card_queries_fieldForkOracleOf B.src (R d) _ rfl ch

/-- **The queried leaves are at most the domains' opened columns** (with a statement check). -/
theorem fieldIopWith_queryList_le (chk : Stmt → Bool) (ch) :
    ((B.fieldIopWith R Lw f chk).queryList ch).length ≤ ∑ d, (R d).cert.fig.queries :=
  (B.fieldIopWith R Lw f chk).length_queryList_le
    (fun d ch => (B.fieldIopWith_queries Lw f chk d ch).le) ch

/-- **The positions are the domains' columns** (with a statement check). -/
theorem fieldIopWith_pos (chk : Stmt → Bool) :
    ∑ d, ((B.fieldIopWith R Lw f chk).oracle d).nLeaves = ∑ d, (R d).cert.fig.leaves :=
  Finset.sum_congr rfl fun d _ => B.fieldIopWith_nLeaves Lw f chk d

/-- **The verifier's query count** (with a statement check). -/
theorem fieldIopWith_kq_ge (chk : Stmt → Bool) {r nq N kq : ℕ}
    (h : 2 * r + ∑ d : Fin ir.domains.length, ir.nBranch d (R d).Pk +
      nq * (1 + Nat.log 2 (2 * N)) ≤ kq) :
    2 * r + ∑ d, (B.fieldIopWith R Lw f chk).shape.nb d + nq * (1 + Nat.log 2 (2 * N)) ≤ kq := by
  rwa [show ∑ d, (B.fieldIopWith R Lw f chk).shape.nb d =
      ∑ d : Fin ir.domains.length, ir.nBranch d (R d).Pk
    from Finset.sum_congr rfl fun d _ => nb_fieldForkShapeOf B.src (R d) _ rfl]

/-- **The rounds of the composite read through `f`** are the composite's (`IOP.sum_rounds`). -/
theorem fieldIop_rounds_le :
    ∑ q : (B.fieldIop R Lw f).shape.term.Leaf, (B.fieldIop R Lw f).rounds q.label ≤
      forkRoundsTotal R := by
  have h := B.fieldIopBase_rounds_le R Lw
  rw [IOP.sum_rounds] at h ⊢
  exact h

/-- **The rounds of the composite read through `f` and checked** are the composite's. -/
theorem fieldIopWith_rounds_le (chk : Stmt → Bool) :
    ∑ q : (B.fieldIopWith R Lw f chk).shape.term.Leaf, (B.fieldIopWith R Lw f chk).rounds q.label ≤
      forkRoundsTotal R := by
  have h := B.fieldIopBase_rounds_le R Lw
  rw [IOP.sum_rounds] at h ⊢
  exact h

/-- **The digests of one chain input, the final digests and the seeding's** (as
`Configuration.GrantedFacts.digests_le` states it), from the rounds' bound (`fieldIop_rounds_le`). -/
theorem fieldIop_digests_le {D : ℕ}
    (h : max 2 (forkRoundsTotal R * ir.domains.length) +
      (Finset.univ.sup fun d : Fin ir.domains.length => ir.nBranch d (R d).Pk) + 1 ≤ D) :
    max 2 (ProofSystemTranscript.digests (C := B.fieldIop R Lw f)) +
      (B.fieldIop R Lw f).merges.nJ + 1 ≤ D := by
  rw [IOP.nJ_merges]
  refine le_trans ?_ h
  unfold ProofSystemTranscript.digests
  have hr := Nat.mul_le_mul_right ir.domains.length (B.fieldIop_rounds_le Lw f)
  have hnb : (Finset.univ.sup (B.fieldIop R Lw f).shape.nb) =
      Finset.univ.sup fun d : Fin ir.domains.length => ir.nBranch d (R d).Pk :=
    Finset.sup_congr rfl fun d _ => nb_fieldForkShapeOf B.src (R d) _ rfl
  rw [hnb]
  change max 2 (_ * ir.domains.length) + _ + 1 ≤ _
  omega

/-- **The digests of one chain input** (with a statement check; as `fieldIop_digests_le`). -/
theorem fieldIopWith_digests_le (chk : Stmt → Bool) {D : ℕ}
    (h : max 2 (forkRoundsTotal R * ir.domains.length) +
      (Finset.univ.sup fun d : Fin ir.domains.length => ir.nBranch d (R d).Pk) + 1 ≤ D) :
    max 2 (ProofSystemTranscript.digests (C := B.fieldIopWith R Lw f chk)) +
      (B.fieldIopWith R Lw f chk).merges.nJ + 1 ≤ D := by
  rw [IOP.nJ_merges]
  refine le_trans ?_ h
  unfold ProofSystemTranscript.digests
  have hr := Nat.mul_le_mul_right ir.domains.length (B.fieldIopWith_rounds_le Lw f chk)
  have hnb : (Finset.univ.sup (B.fieldIopWith R Lw f chk).shape.nb) =
      Finset.univ.sup fun d : Fin ir.domains.length => ir.nBranch d (R d).Pk :=
    Finset.sup_congr rfl fun d _ => nb_fieldForkShapeOf B.src (R d) _ rfl
  rw [hnb]
  change max 2 (_ * ir.domains.length) + _ + 1 ≤ _
  omega

/-- **The bytes of a serialized column of domain `d`** are at most `leafBytes`
(`length_ser_forkLeafCodecOf_le`, the opening test's figure within `Lmax`). -/
theorem forkLeaf_le_leafBytes (Nm : ForkNumbers R)
    (d : Fin ir.domains.length) (c : (fieldForkOracleOf B.src (R d) _ rfl).Leaf) :
    ((forkLeafCodecOf B.src (R d) (R d).cod.FB _ rfl).ser c).length ≤
      Nm.leafBytes d := by
  exact length_ser_forkLeafCodecOf_le B.src (R d) B.enforce
    (Nm.fits B.enforce d).loads.2.2.2.2.2.2.1 (Nm.ok d).2.2.2.2.2.1 (R d).cod.FB _ rfl c

/-- **The facts the setting is built from**, for the transcript on the generic per-field domain
proofs at the numbers `Nm` (`fieldForkTranscript`): the statement's writes, the label, the digest
length and the branch names given, the declared largest grant `mg` the plan's
(`fieldForkGrant`), the rest from `Nm.BoundsOk`. -/
theorem fieldForkTranscript_bounds (Nm : ForkNumbers R)
    {label : List Byte} {k : ℕ} {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIop R Lw f).m, Fin ((B.fieldIop R Lw f).circuit d).nb) → List Byte}
    {appWrites : SpecWrites (B.fieldIop R Lw f).app.spec (2 ^ 20)}
    {appReaders : SpecReaders (B.fieldIop R Lw f).app.spec}
    (hpre : ∀ x, (stmt.ser x).length ≤ 2 ^ 20) (hlabel : label.length ≤ 2 ^ 10)
    (hk : k ≤ 2 ^ 10) (hk0 : 0 < k) (hname : ∀ a, (name a).length ≤ 2 ^ 10)
    (hok : Nm.BoundsOk) {mg : ℕ} (hmg : mg = fieldForkGrant R Nm.grants appReaders) :
    (B.fieldForkTranscript R Lw f (Nm.fits B.enforce) label k stmt name appWrites
      appReaders mg).Bounds where
  pre_le := hpre
  label_le := hlabel
  k_le := hk
  k_pos := hk0
  leaf_le d c := (B.forkLeaf_le_leafBytes Nm d c).trans (hok.2.2.1 d)
  m_le := hok.1
  nb_le d := (nb_fieldForkShapeOf B.src (R d) _ rfl).trans_le (hok.2.1 d)
  name_le := hname
  n_le := (B.fieldIop_rounds_le Lw f).trans hok.2.2.2.1
  maxGrant_le := (B.sup_fieldForkTranscript_maxGrant R Lw f (Nm.fits B.enforce)
    hok.2.2.2.2).trans hmg.symm.le

/-- **The facts the setting is built from**, for the transcript of the composite read through `f`
and checked by `chk` (as `fieldForkTranscript_bounds`). -/
theorem fieldForkTranscriptWith_bounds (Nm : ForkNumbers R)
    (chk : Stmt → Bool) {label : List Byte} {k : ℕ} {stmt : Codec Stmt}
    {name : (Σ d : Fin (B.fieldIopWith R Lw f chk).m, Fin ((B.fieldIopWith R Lw f chk).circuit d).nb) →
      List Byte}
    {appWrites : SpecWrites (B.fieldIopWith R Lw f chk).app.spec (2 ^ 20)}
    {appReaders : SpecReaders (B.fieldIopWith R Lw f chk).app.spec}
    (hpre : ∀ x, (stmt.ser x).length ≤ 2 ^ 20) (hlabel : label.length ≤ 2 ^ 10)
    (hk : k ≤ 2 ^ 10) (hk0 : 0 < k) (hname : ∀ a, (name a).length ≤ 2 ^ 10)
    (hok : Nm.BoundsOk) {mg : ℕ} (hmg : mg = fieldForkGrant R Nm.grants appReaders) :
    (B.fieldForkTranscriptWith R Lw f (Nm.fits B.enforce) chk label k stmt name appWrites
      appReaders mg).Bounds where
  pre_le := hpre
  label_le := hlabel
  k_le := hk
  k_pos := hk0
  leaf_le d c := (B.forkLeaf_le_leafBytes Nm d c).trans (hok.2.2.1 d)
  m_le := hok.1
  nb_le d := (nb_fieldForkShapeOf B.src (R d) _ rfl).trans_le (hok.2.1 d)
  name_le := hname
  n_le := (B.fieldIopWith_rounds_le Lw f chk).trans hok.2.2.2.1
  maxGrant_le := (B.sup_fieldForkTranscriptWith_maxGrant R Lw f (Nm.fits B.enforce)
    hok.2.2.2.2).trans hmg.symm.le

/-- **The figures of the composite read through `f`** from their numbers (`FiguresOk`) under the
circuits' correspondence (`CircuitsEnforce`). -/
theorem fieldIop_figures {rounds N nq kq D pos : ℕ}
    (h : FiguresOk R rounds N nq kq D pos) : (B.fieldIop R Lw f).Figures rounds N nq kq D pos where
  rounds_le := (B.fieldIop_rounds_le Lw f).trans h.1
  leaves_le d := (B.fieldIop_nLeaves Lw f d).trans_le (h.2.1 d)
  queries_le ch := (B.fieldIop_queryList_le Lw f ch).trans h.2.2.1
  kq_ge := B.fieldIop_kq_ge Lw f h.2.2.2.1
  digests_le := B.fieldIop_digests_le Lw f h.2.2.2.2.1
  pos_eq := (B.fieldIop_pos Lw f).trans h.2.2.2.2.2

/-- **The figures of the composite read through `f` and checked** (as `fieldIop_figures`). -/
theorem fieldIopWith_figures (chk : Stmt → Bool)
    {rounds N nq kq D pos : ℕ} (h : FiguresOk R rounds N nq kq D pos) :
    (B.fieldIopWith R Lw f chk).Figures rounds N nq kq D pos where
  rounds_le := (B.fieldIopWith_rounds_le Lw f chk).trans h.1
  leaves_le d := (B.fieldIopWith_nLeaves Lw f chk d).trans_le (h.2.1 d)
  queries_le ch :=
    (B.fieldIopWith_queryList_le Lw f chk ch).trans h.2.2.1
  kq_ge := B.fieldIopWith_kq_ge Lw f chk h.2.2.2.1
  digests_le := B.fieldIopWith_digests_le Lw f chk h.2.2.2.2.1
  pos_eq := (B.fieldIopWith_pos Lw f chk).trans h.2.2.2.2.2

/-! ### The honest prover of the composite read through a map -/

variable {Inp : Type} {relH : Set (ir.Valuation I × Inp)}

/-- **The simulator data of the composite read through `f`**: the forked domains' simulators
(`fieldForkSims`) and the phased application phase's simulator at `Lw`
(`FieldBranches.simDataAt`), read through `f` (`IOP.SimData.comap`). -/
def fieldIopSimData : (B.fieldIop R Lw f).SimData :=
  ((B.fieldBranches R).simDataAt Lw (B.fieldForkSims R)).comap f

/-- **The simulator data of the composite read through `f` and checked by `chk`**
(`IOP.SimData.comapWith`). -/
def fieldIopWithSimData (chk : Stmt → Bool) : (B.fieldIopWith R Lw f chk).SimData :=
  ((B.fieldBranches R).simDataAt Lw (B.fieldForkSims R)).comapWith f chk

/-- **The honest prover of the composite read through `f`** at the strategy `H`: the honest prover at
`Lw` (`FieldBranches.honestAt`) on every domain's generic honest provers (`fieldHonestDomains`,
`fieldForkHonestDomains`), read through `f` (`IOP.Honest.comap`), at the proof system's `accept`. -/
noncomputable def fieldIopHonest
    (H : ir.HonestCore I relH) :
    (B.fieldIop R Lw f).Honest (B.fieldIopSimData Lw f) Inp {p | (f p.1, p.2) ∈ relH} :=
  ((B.fieldBranches R).honestAt Lw (B.fieldHonestDomains R) (B.fieldForkHonestDomains R) H).comap f

/-- **The honest prover of the composite read through `f` and checked by `chk`** (as
`fieldIopHonest`, `IOP.Honest.comapWith`). -/
noncomputable def fieldIopWithHonest (chk : Stmt → Bool)
    (H : ir.HonestCore I relH) :
    (B.fieldIopWith R Lw f chk).Honest (B.fieldIopWithSimData Lw f chk) Inp
      (checkedRel f chk relH) :=
  ((B.fieldBranches R).honestAt Lw (B.fieldHonestDomains R) (B.fieldForkHonestDomains R)
    H).comapWith f chk

end ProofSystem

end GordieHowe.RealizedProgram
