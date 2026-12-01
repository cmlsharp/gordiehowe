-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Realizations.Realize
public import GordieHoweNative.Language.RealizedProgram.Redraws

@[expose] public section

/-!
# The redraws of a realized program

A challenge `j` with a redraw `j'` (`RealizedProgram.redrawOf`, read from the program's `redraws`)
is drawn twice in its phase. This module states the conditions the events and the figures read:
the redraws are well formed (`RedrawsOk`: every redraw is drawn again as its challenge is,
`RedrawOk`; the source predicates' positive degrees at a doubled source challenge's redraw are
theirs at the challenge, `SourceRedrawCovered`) and a doubled lookup's polynomials are fixed
before its phase (`DoubledReadsEarly`), with their checks (`redrawsOk_of_B`, `doubledReadsEarly_of_B`), the case
without redraws, and the lookup polynomials' independence of both draws
(`groupEvent_setChal_of_readsEarly`).
-/

namespace GordieHowe.RealizedProgram

open Export

section

variable (ir : RealizedProgram)

/-- **Value `v` reads only what is fixed before phase `p`**: every read of its node. -/
def ReadsBeforePhase (p v : ℕ) : Prop := ∀ rd ∈ ir.nodeReads ir.fuel v, ir.ReadBeforePhase p rd

/-- **The doubled lookups read only what is fixed before their phase**: for every doubled
challenge `j` that is not a source challenge, every table at `j` and every group of it, the
values of its members' needles, of its histograms and of the table's rows read only what is fixed
before `j`'s phase. -/
def DoubledReadsEarly : Prop :=
  ∀ j, (ir.redrawOf j).isSome = true → FigCheck.isSourceChal ir j = false →
    ∀ t < ir.tables.length, ir.alphaOf t = j → ∀ g < ir.groupCountOf t,
      (∀ m ∈ ir.members t g, ∀ v ∈ ir.exprNodes (ir.needleExpr m.pred m.needle),
        ir.ReadsBeforePhase (ir.challenge j).phase v) ∧
      (∀ v ∈ ir.histValues t g, ir.ReadsBeforePhase (ir.challenge j).phase v) ∧
      ∀ v ∈ FigCheck.tableRowValues ir t, ir.ReadsBeforePhase (ir.challenge j).phase v

/-- **The redraws are read without ambiguity**: no challenge is redrawn twice, and both
challenges of each redraw are challenges of the program. -/
def RedrawsWf : Prop :=
  (ir.redraws.map Redraw.chal).Nodup ∧
    ∀ r ∈ ir.redraws, r.chal < ir.challenges.length ∧ r.second < ir.challenges.length

/-- **The source predicates' positive degrees at the redraw `j'` are theirs at `j`**, with
multiplicity (`FigCheck.sourceDegs`): the coverage the compiler checks for a doubled source
gadget. A copy's error at each draw is its polynomial's degree over `|K|`
(`CopyArgument.probUniform_bothBadAt_le`), so only degrees enter the squared bound. -/
def SourceRedrawCovered (j j' : ℕ) : Prop :=
  (FigCheck.sourceDegs ir j).Perm (FigCheck.sourceDegs ir j')

/-- **The redraws are well formed**: they are read without ambiguity (`RedrawsWf`); every redraw
`j'` of a challenge `j` is drawn again as `j` is (`RedrawOk`) and has no realization terms; a
doubled source challenge has the full sampler, is no table's challenge, has no realization terms,
its redraw is a source challenge, and the source predicates' positive degrees at the redraw are
theirs at the challenge (`SourceRedrawCovered`); a doubled lookup challenge is some table's
challenge and no MAC chunk is keyed at it (`macNumeratorsAt`). -/
structure RedrawsOk : Prop where
  /-- The redraws are read without ambiguity. -/
  wf : ir.RedrawsWf
  /-- Every redraw is drawn again as its challenge is. -/
  each : ∀ j < ir.challenges.length, ∀ j', ir.redrawOf j = some j' → ir.RedrawOk j j'
  /-- A doubled source challenge has the full sampler. -/
  sourceFull : ∀ j < ir.challenges.length, ∀ j', ir.redrawOf j = some j' →
    FigCheck.isSourceChal ir j = true → (ir.challenge j).sampler = .full
  /-- A doubled source challenge is no table's challenge. -/
  sourceNoTable : ∀ j < ir.challenges.length, ∀ j', ir.redrawOf j = some j' →
    FigCheck.isSourceChal ir j = true → ∀ t < ir.tables.length, ir.alphaOf t ≠ j
  /-- A doubled lookup challenge is some table's challenge. -/
  lookupTable : ∀ j < ir.challenges.length, ∀ j', ir.redrawOf j = some j' →
    FigCheck.isSourceChal ir j = false → ∃ t < ir.tables.length, ir.alphaOf t = j
  /-- No MAC chunk is keyed at a doubled lookup challenge. -/
  lookupNoMac : ∀ j < ir.challenges.length, ∀ j', ir.redrawOf j = some j' →
    FigCheck.isSourceChal ir j = false → ir.macNumeratorsAt j = []
  /-- A doubled source challenge has no realization terms. -/
  sourceNoRealTerm : ∀ j < ir.challenges.length, ∀ j', ir.redrawOf j = some j' →
    FigCheck.isSourceChal ir j = true → ir.realErrorTerms j = []
  /-- The redraw of a doubled source challenge is a source challenge. -/
  sourceRedrawRole : ∀ j < ir.challenges.length, ∀ j', ir.redrawOf j = some j' →
    FigCheck.isSourceChal ir j = true → FigCheck.isSourceChal ir j' = true
  /-- The source predicates' positive degrees at a doubled source challenge's redraw are theirs at
  the challenge. -/
  sourceCovered : ∀ j < ir.challenges.length, ∀ j', ir.redrawOf j = some j' →
    FigCheck.isSourceChal ir j = true → ir.SourceRedrawCovered j j'
  /-- A redraw has no realization terms. -/
  redrawNoRealTerm : ∀ j < ir.challenges.length, ∀ j', ir.redrawOf j = some j' →
    ir.realErrorTerms j' = []

/-- **No source challenge is doubled**: a source challenge has no redraw. -/
def NoDoubledSource : Prop :=
  ∀ j, ir.IsSourceChal j → ir.redrawOf j = none

end

section

variable {ir : RealizedProgram}

/-- **A read fixed before `j`'s phase is fixed before `j`** (a pad is fixed before every challenge,
`ReadBefore`). -/
theorem readBefore_of_readBeforePhase {j : ℕ} {rd : Read}
    (h : ir.ReadBeforePhase (ir.challenge j).phase rd) : ir.ReadBefore j rd := by
  cases rd with
  | chal c => exact ⟨fun hc => by subst hc; exact lt_irrefl _ h, Or.inl h⟩
  | late u => exact h
  | pad u => trivial
  | range r => exact h
  | rangePad r => trivial

/-- **A value read before `j`'s phase is read before `j`** (`ReadsBefore`). -/
theorem readsBefore_of_readsBeforePhase {j v : ℕ}
    (h : ir.ReadsBeforePhase (ir.challenge j).phase v) : ir.ReadsBefore j v :=
  fun rd hrd => readBefore_of_readBeforePhase (h rd hrd)

/-- **`readsBeforePhaseB` decides `ReadsBeforePhase`** (the reads table, `mem_readsT`). -/
theorem readsBeforePhaseB_iff (hwf : ir.WellFormed) (p v : ℕ) :
    ir.readsBeforePhaseB p v = true ↔ ir.ReadsBeforePhase p v := by
  simp only [readsBeforePhaseB, ReadsBeforePhase, List.all_eq_true, decide_eq_true_eq]
  exact forall_congr' fun rd => imp_congr_left (mem_readsT hwf v rd).symm

/-- **`FigCheck.doubledReadsEarlyB` decides `DoubledReadsEarly`.** -/
theorem doubledReadsEarly_of_B (hwf : ir.WellFormed)
    (h : FigCheck.doubledReadsEarlyB ir = true) : ir.DoubledReadsEarly := by
  intro j hRj hs t ht hj g hg
  subst hj
  have h1 := List.all_eq_true.1 h t (List.mem_range.2 ht)
  simp only [hRj, hs, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_or,
    List.all_eq_true, List.mem_range, Bool.and_eq_true] at h1
  obtain ⟨⟨hm, hh⟩, hr⟩ := h1 g hg
  exact ⟨fun m hm' v hv => (readsBeforePhaseB_iff hwf _ v).1 (hm m hm' v hv),
    fun v hv => (readsBeforePhaseB_iff hwf _ v).1 (hh v hv),
    fun v hv => (readsBeforePhaseB_iff hwf _ v).1 (hr v hv)⟩

/-- **`FigCheck.redrawsWfB` decides `RedrawsWf`.** -/
theorem redrawsWf_of_B (h : FigCheck.redrawsWfB ir = true) : ir.RedrawsWf := by
  simp only [FigCheck.redrawsWfB, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  exact ⟨h.1, h.2⟩

/-- **`FigCheck.redrawsOkB` decides `RedrawsOk`.** -/
theorem redrawsOk_of_B (h : FigCheck.redrawsOkB ir = true) : ir.RedrawsOk := by
  simp only [FigCheck.redrawsOkB, Bool.and_eq_true] at h
  have hat : ∀ j < ir.challenges.length, ∀ j', ir.redrawOf j = some j' →
      ((if FigCheck.isSourceChal ir j then
          decide ((ir.challenge j).sampler = .full) &&
            ((List.range ir.tables.length).all fun t => ir.alphaOf t != j) &&
            (ir.realErrorTerms j).isEmpty && FigCheck.isSourceChal ir j' &&
            (FigCheck.sourceDegs ir j).isPerm (FigCheck.sourceDegs ir j')
        else ((List.range ir.tables.length).any fun t => ir.alphaOf t == j) &&
          (ir.macNumeratorsAt j).isEmpty) = true ∧ (ir.realErrorTerms j').isEmpty = true) ∧
        ir.redrawOkB j j' = true := by
    intro j hj j' hR
    have h1 := List.all_eq_true.1 h.2 j (List.mem_range.2 hj)
    simp only [hR, Bool.and_eq_true] at h1
    exact h1
  have hsrc : ∀ j < ir.challenges.length, ∀ j', ir.redrawOf j = some j' →
      FigCheck.isSourceChal ir j = true →
        (ir.challenge j).sampler = .full ∧ (∀ t < ir.tables.length, ir.alphaOf t ≠ j) ∧
          ir.realErrorTerms j = [] ∧ FigCheck.isSourceChal ir j' = true ∧
            ir.SourceRedrawCovered j j' := by
    intro j hj j' hR hs
    have hc := (hat j hj j' hR).1.1
    simp only [hs, if_true, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range, bne_iff_ne, ne_eq, List.isEmpty_iff, List.isPerm_iff] at hc
    exact ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩
  have hlk : ∀ j < ir.challenges.length, ∀ j', ir.redrawOf j = some j' →
      FigCheck.isSourceChal ir j = false →
        (∃ t < ir.tables.length, ir.alphaOf t = j) ∧ ir.macNumeratorsAt j = [] := by
    intro j hj j' hR hs
    have hc := (hat j hj j' hR).1.1
    simp only [hs, Bool.false_eq_true, if_false, Bool.and_eq_true, List.any_eq_true,
      List.mem_range, beq_iff_eq, List.isEmpty_iff] at hc
    exact hc
  exact { wf := redrawsWf_of_B h.1
          each := fun j hj j' hR => (redrawOkB_iff j j').1 (hat j hj j' hR).2
          sourceFull := fun j hj j' hR hs => (hsrc j hj j' hR hs).1
          sourceNoTable := fun j hj j' hR hs => (hsrc j hj j' hR hs).2.1
          lookupTable := fun j hj j' hR hs => (hlk j hj j' hR hs).1
          lookupNoMac := fun j hj j' hR hs => (hlk j hj j' hR hs).2
          sourceNoRealTerm := fun j hj j' hR hs => (hsrc j hj j' hR hs).2.2.1
          sourceRedrawRole := fun j hj j' hR hs => (hsrc j hj j' hR hs).2.2.2.1
          sourceCovered := fun j hj j' hR hs => (hsrc j hj j' hR hs).2.2.2.2
          redrawNoRealTerm := fun j hj j' hR =>
            List.isEmpty_iff.1 (hat j hj j' hR).1.2 }

/-- **Setting a challenge leaves a value read before its phase unchanged.** -/
theorem reader_setChal_of_readsBeforePhase {I : Interp} {j v : ℕ}
    (hr : ir.ReadsBeforePhase (ir.challenge j).phase v) (e : ir.Env I) (c : ir.ChalVal I j) :
    ir.reader (e.setChal j c) v = ir.reader e v :=
  reader_setChal (readsBefore_of_readsBeforePhase hr) e c

/-- **A table's rows are the same in two readers that agree on the values they read**
(`FigCheck.tableRowValues`). -/
theorem tableRow_congr_of {I : Interp} {t : ℕ} {rd rd' : ir.Valuation I} (f : ℕ)
    (h : ∀ v ∈ FigCheck.tableRowValues ir t, rd v = rd' v) :
    ir.tableRow rd f t = ir.tableRow rd' f t := by
  funext j
  unfold tableRow
  split
  · rfl
  · rename_i cols hc
    rw [h _ (by simp [FigCheck.tableRowValues, hc])]
  · rename_i e' hc
    exact congrFun (evalE_congr fun v hv => h v (by simp [FigCheck.tableRowValues, hc, hv])) j

/-- **A group's lookup polynomial is the same in two readers that agree on its needles'
values, its histograms and its table's rows.** -/
theorem groupEvent_congr_of {I : Interp} {t g : ℕ} {rd rd' : ir.Valuation I} (f : ℕ)
    (hm : ∀ m ∈ ir.members t g, ∀ v ∈ ir.exprNodes (ir.needleExpr m.pred m.needle), rd v = rd' v)
    (hh : ∀ v ∈ ir.histValues t g, rd v = rd' v)
    (hr : ∀ v ∈ FigCheck.tableRowValues ir t, rd v = rd' v) :
    ir.groupEvent rd f t g = ir.groupEvent rd' f t g := by
  simp only [groupEvent, staticHist, lateHist]
  rw [groupNeedles_congr hm,
    histRead_congr fun v hv => hh v (List.mem_append_left _ hv),
    histRead_congr fun v hv => hh v (List.mem_append_right _ hv),
    tableRow_congr_of f hr]

/-- **A doubled lookup's polynomial does not read its phase's challenges** (`DoubledReadsEarly`):
setting a challenge `j₂` of the phase of the doubled lookup challenge `j` leaves the polynomial of
every group of a table at `j` unchanged. -/
theorem groupEvent_setChal_of_readsEarly {I : Interp} (hrd : ir.DoubledReadsEarly) {j t g j₂ : ℕ}
    (hRj : (ir.redrawOf j).isSome = true) (hs : FigCheck.isSourceChal ir j = false)
    (ht : t < ir.tables.length) (hat : ir.alphaOf t = j) (hg : g < ir.groupCountOf t)
    (hp : (ir.challenge j₂).phase = (ir.challenge j).phase) (f : ℕ) (e : ir.Env I)
    (c : ir.ChalVal I j₂) :
    ir.groupEvent (ir.reader (e.setChal j₂ c)) f t g = ir.groupEvent (ir.reader e) f t g := by
  obtain ⟨hm, hh, hr⟩ := hrd j hRj hs t ht hat g hg
  rw [← hp] at hm hh hr
  exact groupEvent_congr_of f
    (fun m hm' v hv => reader_setChal_of_readsBeforePhase (hm m hm' v hv) e c)
    (fun v hv => reader_setChal_of_readsBeforePhase (hh v hv) e c)
    (fun v hv => reader_setChal_of_readsBeforePhase (hr v hv) e c)

/-- **`FigCheck.isSourceChal` decides `IsSourceChal`.** -/
theorem FigCheck.isSourceChal_eq (ir : RealizedProgram) (j : ℕ) :
    FigCheck.isSourceChal ir j = decide (ir.IsSourceChal j) := by
  simp only [FigCheck.isSourceChal, IsSourceChal]
  by_cases h1 : j < ir.challenges.length <;> by_cases h2 : 1 ≤ (ir.challenge j).phase <;>
    by_cases h3 : (ir.challenge j).phase ≤ ir.phases <;> simp [h1, h2, h3]

/-- **A challenge's redraw is read from a redraw pair of the program.** -/
theorem redrawOf_mem {j j' : ℕ} (h : ir.redrawOf j = some j') : (j, j') ∈ ir.redraws := by
  obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 h
  have hj := List.find?_some hr
  simp only [beq_iff_eq] at hj
  have hm := List.mem_of_find?_eq_some hr
  rw [← hj]
  exact hm

/-- **No source challenge is doubled** when no redraw's challenge is a source challenge
(`FigCheck.doubledSourcesB`). -/
theorem noDoubledSource_of (h : FigCheck.doubledSourcesB ir = false) : ir.NoDoubledSource := by
  intro j hj
  cases hr : ir.redrawOf j with
  | none => rfl
  | some j' =>
    have hall := List.any_eq_false.1 h _ (redrawOf_mem hr)
    rw [FigCheck.isSourceChal_eq] at hall
    exact absurd (decide_eq_true hj) hall

/-- **The challenges of phase `k + 1` have no repetition** (`FigCheck.chalsOf`). -/
theorem FigCheck.chalsOf_nodup (ir : RealizedProgram) (k : ℕ) : (FigCheck.chalsOf ir k).Nodup :=
  List.nodup_range.filter _

/-- **A sum over the challenges of phase `k + 1` is the sum over `FigCheck.chalsOf`.** -/
theorem sum_chalAt_eq_sum_chalsOf {M : Type*} [AddCommMonoid M] (k : Fin ir.phases)
    (h : ℕ → M) : ∑ jj : ir.ChalAt k, h jj.1 = ((FigCheck.chalsOf ir k).map h).sum := by
  classical
  rw [← List.sum_toFinset _ (FigCheck.chalsOf_nodup ir k)]
  refine Finset.sum_bij (fun jj _ => (jj.1 : ℕ)) (fun jj _ => ?_) (fun a _ b _ hab => ?_)
    (fun j hj => ?_) fun _ _ => rfl
  · simp only [List.mem_toFinset, FigCheck.chalsOf, List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨jj.1.2, jj.2⟩
  · exact Subtype.ext (Fin.ext hab)
  · simp only [List.mem_toFinset, FigCheck.chalsOf, List.mem_filter, List.mem_range,
      beq_iff_eq] at hj
    exact ⟨⟨⟨j, hj.1⟩, hj.2⟩, Finset.mem_univ _, rfl⟩

/-- **Every redraw pair is read by `redrawOf`** when no challenge is redrawn twice
(`RedrawsWf`). -/
theorem redrawOf_of_mem (hwf : ir.RedrawsWf) {r : Redraw} (h : r ∈ ir.redraws) :
    ir.redrawOf r.chal = some r.second := by
  obtain ⟨p, hp⟩ : ∃ p, ir.redraws.find? (fun q => q.chal == r.chal) = some p := by
    cases hf : ir.redraws.find? (fun q => q.chal == r.chal) with
    | none => exact absurd (List.find?_eq_none.1 hf r h) (by simp)
    | some p => exact ⟨p, rfl⟩
  have hpc : p.chal = r.chal := by simpa using List.find?_some hp
  have hpm := List.mem_of_find?_eq_some hp
  have hpr : p = r := List.inj_on_of_nodup_map hwf.1 hpm h hpc
  simp only [redrawOf, hp, Option.map_some, hpr]

/-- **A program without redraws draws every challenge once.** -/
theorem redrawOf_of_nil (h : ir.redraws = []) (j : ℕ) : ir.redrawOf j = none := by
  simp [redrawOf, h]

/-- **Without redraws, the redraws are well formed.** -/
theorem redrawsOkB_of_nil (h : ir.redraws = []) : FigCheck.redrawsOkB ir = true := by
  simp [FigCheck.redrawsOkB, FigCheck.redrawsWfB, redrawOf_of_nil h, h]

/-- **Without redraws, the doubled lookups' reads pass.** -/
theorem doubledReadsEarlyB_of_nil (h : ir.redraws = []) :
    FigCheck.doubledReadsEarlyB ir = true := by
  simp [FigCheck.doubledReadsEarlyB, redrawOf_of_nil h]

end

end GordieHowe.RealizedProgram
