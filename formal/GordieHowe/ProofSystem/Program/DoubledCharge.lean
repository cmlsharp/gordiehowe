-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.Errors
public import GordieHowe.ProofSystem.Program.ForkFigures
public import GordieHowe.Language.RealizedProgram.RealizationValid
public import GordieHowe.Language.Realizations.CommittedLookupDoubled
public import GordieHowe.Language.Realizations.Redraws
public import GordieHowe.Foundations.ToMathlib.ListFoldrMax
public import GordieHowe.Foundations.ToMathlib.List

public section

/-!
# Doubled challenges: one rounded unit per field and phase

A challenge `j` with a redraw (`RealizedProgram.redrawOf`, read from the program's `redraws`) is
drawn twice in its phase, at `j` and at its redraw, a second challenge of one coordinate: a source
challenge whose gadget is checked at both, or a lookup challenge whose groups are checked at both.
The doubled challenges of a phase and field share one unit `1/|K|` (`doubledUnits`) under the
check `(Σ N)² + 2U ≤ |K|` over their one-draw numerators (`FigCheck.doubledOkB`).

- `realError_le_doubledSq`: a doubled lookup challenge's error (the sum of its terms' squares,
  `realError`) is within its one-draw bound squared over `|K| − U` (`doubledSq`).
- `doubled_le_doubledUnits`: the doubled challenges' errors are within the phase's units, under a
  hypothesis on the doubled source challenges' round errors.
- `phaseError_le_phaseFigure`: a phase's error is within its figure (`phaseFigure`), and
  `phaseError_le_phaseFigure_of_ok` at the round errors of `Π_P₀` under the figures' check
  (`PhaseErrorsOk`), with `chalError_le_doubledSq` for a doubled source challenge within its
  source bound.
- Without redraws (`ir.redraws = []`): the check passes.
-/

namespace GordieHowe.RealizedProgram

open Export IOP
open scoped NNReal ENNReal

section

variable (ir : RealizedProgram) (I : Interp)

/-- **The one-draw error of a doubled challenge squared**: its numerator over `|K| − U`, `U` the
largest number of values the field's doubled challenges of the phase avoid. -/
noncomputable def doubledSq (src : ℕ → ℕ × ℕ) (k f j : ℕ) : ℝ≥0 :=
  ((FigCheck.chalNum ir src j : ℝ≥0) / (Fintype.card (I f).K - FigCheck.doubledU ir k f : ℕ)) ^ 2

end

section

variable {ir : RealizedProgram} {I : Interp}

/-- **Without redraws, the redraws' check passes.** -/
theorem doubledOkB_of_nil (h : ir.redraws = []) (cf : ℕ → ℕ) (src : ℕ → ℕ × ℕ) :
    FigCheck.doubledOkB ir cf src = true := by
  simp [FigCheck.doubledOkB, FigCheck.doubledFields, redrawOf_of_nil h]

/-- **At a doubled lookup challenge the error is within its one-draw bound squared**: under the
check (`FigCheck.doubledOkB` at the fields' sizes), the sum of the squares of `j`'s error terms
(`realError`) is at most the square of their sum over `|K| − U` (`doubledSq`), `U` the largest
number of values the field's doubled challenges of the phase avoid (`FigCheck.doubledU`). -/
theorem realError_le_doubledSq {src : ℕ → ℕ × ℕ}
    (hok : FigCheck.doubledOkB ir (fun f => Fintype.card (I f).K) src = true) {k : Fin ir.phases}
    {f j : ℕ} (hj : j ∈ FigCheck.doubledChals ir k f) (hs : FigCheck.isSourceChal ir j = false) :
    ir.realError I j ≤ ir.doubledSq I src k f j := by
  have hjD := List.mem_filter.1 hj
  simp only [Bool.and_eq_true, beq_iff_eq] at hjD
  obtain ⟨hjc, hsome, hf⟩ := hjD
  obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 hsome
  have hsnd : ∀ nu ∈ ir.realErrorTerms j, nu.2 = ir.tmaxOf j := by
    intro nu hnu
    simp only [realErrorTerms, List.mem_append, List.mem_map] at hnu
    rcases hnu with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  set L := (ir.realErrorTerms j).map Prod.fst with hL
  have hnum : FigCheck.chalNum ir src j = L.sum := by
    simp only [FigCheck.chalNum, hs, Bool.false_eq_true, if_false, zero_add, hL]
  have hre : ir.realError I j =
      (L.map fun n : ℕ => ((n : ℝ≥0) / (Fintype.card (I f).K - ir.tmaxOf j : ℕ)) ^ 2).sum := by
    rw [realError_of_redraw hj', hL, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun nu hnu => ?_)
    simp only [Function.comp_apply, hsnd nu hnu, hf]
  rw [hre, doubledSq, hnum]
  by_cases h0 : L.sum = 0
  · have hz : ∀ n ∈ L, n = 0 := fun n hn => Nat.eq_zero_of_le_zero
      (h0 ▸ List.le_sum_of_mem hn)
    have hmap : (L.map fun n : ℕ => ((n : ℝ≥0) / (Fintype.card (I f).K - ir.tmaxOf j : ℕ)) ^ 2) =
        L.map fun _ => 0 := List.map_congr_left fun n hn => by simp [hz n hn]
    rw [hmap, h0]
    simp
  · have hfm : f ∈ FigCheck.doubledFields ir k := by
      refine List.mem_eraseDups.2 (List.mem_filterMap.2 ⟨j, hjc, ?_⟩)
      rw [hj', Option.map_some, hf]
    have hchk : (FigCheck.doubledNums ir src k f).sum ^ 2 + 2 * FigCheck.doubledU ir k f ≤
        Fintype.card (I f).K := by
      simp only [FigCheck.doubledOkB, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
      exact hok k k.2 f hfm
    have hN : 1 ≤ (FigCheck.doubledNums ir src k f).sum := by
      have hmem : FigCheck.chalNum ir src j ∈ FigCheck.doubledNums ir src k f :=
        List.mem_map.2 ⟨j, hj, rfl⟩
      have hle := List.le_sum_of_mem hmem
      rw [hnum] at hle
      omega
    have hsq : 1 ≤ (FigCheck.doubledNums ir src k f).sum ^ 2 := Nat.one_le_pow _ _ hN
    have htU : ir.tmaxOf j ≤ FigCheck.doubledU ir k f :=
      List.le_foldr_max_of_mem (List.mem_map.2 ⟨j, hj, rfl⟩)
    have hD0 : (0 : ℝ≥0) < (Fintype.card (I f).K - FigCheck.doubledU ir k f : ℕ) :=
      Nat.cast_pos.2 (by omega)
    have hDle : ((Fintype.card (I f).K - FigCheck.doubledU ir k f : ℕ) : ℝ≥0) ≤
        (Fintype.card (I f).K - ir.tmaxOf j : ℕ) :=
      Nat.cast_le.2 (by omega)
    refine (List.sum_le_sum fun n _ => pow_le_pow_left₀ zero_le
      (div_le_div_of_nonneg_left zero_le hD0 hDle) 2).trans
      (Range.sum_map_sq_le_sq_sum L _)

/-- **The doubled challenges' errors are within the phase's units**: under the check
(`FigCheck.doubledOkB` at the fields' sizes) and the hypothesis `hε` that the error of every
doubled source challenge is at most its squared one-draw error, the sum over the fields with a
doubled challenge of the doubled source challenges' round errors and the doubled lookups' squared
errors is at most the phase's units (sum of squares at most the squared sum,
`Range.sum_map_sq_le_sq_sum`, then `Range.sq_div_card_sub_le`). -/
theorem doubled_le_doubledUnits {src : ℕ → ℕ × ℕ} {ε : (ir.sourceSpec I).ChallengeIdx → ℝ≥0}
    (hok : FigCheck.doubledOkB ir (fun f => Fintype.card (I f).K) src = true)
    (k : Fin ir.phases)
    (hε : ∀ f, ∀ j ∈ FigCheck.doubledChals ir k f, FigCheck.isSourceChal ir j = true →
      ir.chalError I ε j ≤ ir.doubledSq I src k f j) :
    ((FigCheck.doubledFields ir k).map fun f => ((FigCheck.doubledChals ir k f).map fun j =>
        (if FigCheck.isSourceChal ir j then ir.chalError I ε j else ir.doubledSq I src k f j)).sum
      ).sum ≤ ir.doubledUnits I k := by
  unfold doubledUnits
  refine List.sum_le_sum fun f hf => ?_
  have hchk : (FigCheck.doubledNums ir src k f).sum ^ 2 + 2 * FigCheck.doubledU ir k f ≤
      Fintype.card (I f).K := by
    simp only [FigCheck.doubledOkB, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
    exact hok k k.2 f hf
  have h2 := (Range.sum_map_sq_le_sq_sum (FigCheck.doubledNums ir src k f)
    ((Fintype.card (I f).K - FigCheck.doubledU ir k f : ℕ) : ℝ≥0)).trans
    (Range.sq_div_card_sub_le hchk)
  refine le_trans ?_ h2
  rw [FigCheck.doubledNums, List.map_map]
  refine List.sum_le_sum fun j hj => ?_
  simp only [Function.comp_apply]
  split_ifs with hs
  · exact hε f j hj hs
  · exact le_rfl

/-- **A phase's error is at most its figure** (`phaseFigure`): the redraws are well formed, the
redraws' check passes on fields of `cf f` elements, every doubled source challenge's round error
is at most its one-draw bound squared (`doubledSq`) and every redraw's round error is `0`, so the
doubled challenges' errors, the squared `realError` at a doubled lookup included
(`realError_le_doubledSq`), fit the phase's units (`doubled_le_doubledUnits`), and a redraw has
no realization error (`RedrawsOk.redrawNoRealTerm`). -/
theorem phaseError_le_phaseFigure (hR : ir.RedrawsOk) {cf : ℕ → ℕ} {src : ℕ → ℕ × ℕ}
    {ε : (ir.sourceSpec I).ChallengeIdx → ℝ≥0} (hok : FigCheck.doubledOkB ir cf src = true)
    (hcard : ∀ f, Fintype.card (I f).K = cf f) (k : Fin ir.phases)
    (hε : ∀ f, ∀ j ∈ FigCheck.doubledChals ir k f, FigCheck.isSourceChal ir j = true →
      ir.chalError I ε j ≤ ir.doubledSq I src k f j)
    (hε0 : ∀ j j', ir.redrawOf j = some j' → ir.chalError I ε j' = 0) :
    ir.phaseError I ε k ≤ ir.phaseFigure I ε k := by
  classical
  have hok' : FigCheck.doubledOkB ir (fun f => Fintype.card (I f).K) src = true := by
    rw [show (fun f => Fintype.card (I f).K) = cf from funext hcard]
    exact hok
  set G : ℕ → ℝ≥0 := fun j => ir.chalError I ε j + ir.realError I j with hG
  set D : ℕ → Bool := FigCheck.inRedrawPairN ir with hD
  -- a redraw has no error
  have hRz : ∀ j, (ir.redrawOf j).isSome = false → FigCheck.isRedrawN ir j = true → G j = 0 := by
    intro j _ hr
    obtain ⟨r, hrm, rfl⟩ : ∃ r ∈ ir.redraws, r.second = j := by
      simpa [FigCheck.isRedrawN] using hr
    have hro := redrawOf_of_mem hR.wf hrm
    show ir.chalError I ε r.second + ir.realError I r.second = 0
    rw [hε0 _ _ hro, realError_of_nil (hR.redrawNoRealTerm _ (hR.wf.2 r hrm).1 _ hro), add_zero]
  have hE : ir.phaseError I ε k = ((FigCheck.chalsOf ir k).map G).sum := by
    rw [phaseError]
    exact sum_chalAt_eq_sum_chalsOf k G
  have hF : ir.phaseFigure I ε k =
      ((FigCheck.chalsOf ir k).map fun j => if D j = true then 0 else G j).sum +
        ir.doubledUnits I k := by
    rw [phaseFigure]
    exact congrArg (· + _) (sum_chalAt_eq_sum_chalsOf k fun j => if D j = true then 0 else G j)
  rw [hE, hF]
  have hsplit : ((FigCheck.chalsOf ir k).map G).sum =
      ((FigCheck.chalsOf ir k).map fun j => if D j = true then 0 else G j).sum +
        ((FigCheck.chalsOf ir k).map fun j => if D j = true then G j else 0).sum := by
    rw [← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
    split_ifs <;> simp
  rw [hsplit]
  refine add_le_add le_rfl ?_
  -- the doubled challenges, by field
  have hle : ((FigCheck.chalsOf ir k).map fun j => if D j = true then G j else 0).sum ≤
      (((FigCheck.chalsOf ir k).filter fun j => (ir.redrawOf j).isSome).map G).sum := by
    induction FigCheck.chalsOf ir k with
    | nil => simp
    | cons a L ih =>
      simp only [List.map_cons, List.sum_cons, List.filter_cons]
      by_cases h1 : (ir.redrawOf a).isSome = true
      · simp only [h1, hD, FigCheck.inRedrawPairN, Bool.true_or, if_true, List.map_cons,
          List.sum_cons]
        exact add_le_add le_rfl ih
      · have h1' : (ir.redrawOf a).isSome = false := by simpa using h1
        by_cases h2 : FigCheck.isRedrawN ir a = true
        · simp only [h1', hD, FigCheck.inRedrawPairN, Bool.false_or, h2, if_true,
            Bool.false_eq_true, if_false, hRz a h1' h2, zero_add]
          exact ih
        · simp only [h1', hD, FigCheck.inRedrawPairN, Bool.false_or, h2, Bool.false_eq_true,
            if_false, zero_add]
          exact ih
  refine hle.trans ((List.sum_map_filter_le_sum_fibres (FigCheck.chalsOf_nodup ir k) _
    ir.chalField G (F := FigCheck.doubledFields ir k) fun j hj hs => ?_).trans ?_)
  · obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 hs
    exact List.mem_eraseDups.2 (List.mem_filterMap.2 ⟨j, hj, by rw [hj', Option.map_some]⟩)
  refine le_trans (List.sum_le_sum fun f _ => List.sum_le_sum fun j hj => ?_)
    (doubled_le_doubledUnits hok' k hε)
  have hjD : j ∈ FigCheck.doubledChals ir k f := hj
  have hjl : j < ir.challenges.length := by
    have := (List.mem_filter.1 hjD).1
    simp only [FigCheck.chalsOf, List.mem_filter, List.mem_range] at this
    exact this.1
  have hsome : (ir.redrawOf j).isSome = true := by
    have h := (List.mem_filter.1 hjD).2
    simp only [Bool.and_eq_true] at h
    exact h.1
  obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 hsome
  show ir.chalError I ε j + ir.realError I j ≤ _
  cases hs : FigCheck.isSourceChal ir j
  · have hns : ¬ ir.IsSourceChal j := by
      rw [FigCheck.isSourceChal_eq] at hs
      exact of_decide_eq_false hs
    rw [chalError_of_not hns, zero_add, if_neg (by simp)]
    exact realError_le_doubledSq hok' hjD hs
  · rw [realError_of_nil (hR.sourceNoRealTerm j hjl j' hj' hs), add_zero, if_pos rfl]

/-- **A source error within its generated fraction is within its source bound** when no source
challenge is doubled: the bound is then the fraction (`sourceBound_of_none`). -/
theorem le_sourceBound_of_noDoubled (hno : ir.NoDoubledSource) {src : ℕ → ℕ × ℕ} {x : ℝ≥0}
    {j : ℕ} (hj : ir.IsSourceChal j) (hx : x ≤ ((src j).1 : ℝ≥0) / (src j).2) :
    x ≤ ir.sourceBound I src j := by
  rw [sourceBound_of_none (hno j hj)]
  exact hx

/-- **A doubled challenge avoids fewer values than its field has**: at a source challenge `j` with
a redraw, under the redraws' check (`FigCheck.doubledOkB`, `(Σ N)² + 2U ≤ |K|` at `j`'s phase and
field) the largest number `U` of values the field's doubled challenges of the phase avoid is
below `|K|`. -/
theorem doubledU_lt_card {cf : ℕ → ℕ} {src : ℕ → ℕ × ℕ} (hok : FigCheck.doubledOkB ir cf src = true)
    (hcard : ∀ f, Fintype.card (I f).K = cf f) {j j' : ℕ} (hj : ir.IsSourceChal j)
    (hr : ir.redrawOf j = some j') :
    FigCheck.doubledU ir ((ir.challenge j).phase - 1) (ir.chalField j) <
      Fintype.card (I (ir.chalField j)).K := by
  obtain ⟨hjl, h1, hp, -⟩ := hj
  have hjc : j ∈ FigCheck.chalsOf ir ((ir.challenge j).phase - 1) := by
    simp only [FigCheck.chalsOf, List.mem_filter, List.mem_range, beq_iff_eq]
    exact ⟨hjl, by omega⟩
  have hfd : ir.chalField j ∈ FigCheck.doubledFields ir ((ir.challenge j).phase - 1) :=
    List.mem_eraseDups.2 (List.mem_filterMap.2 ⟨j, hjc, by rw [hr, Option.map_some]⟩)
  simp only [FigCheck.doubledOkB, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hok
  have hle := hok _ (by omega) _ hfd
  have hpos : 0 < Fintype.card (I (ir.chalField j)).K := Fintype.card_pos
  rw [hcard] at hpos ⊢
  omega

/-- **A source error within its squared one-draw fraction is within its source bound** at a
doubled source challenge `j`: the fraction `(src j).1 / |K|` squared is at most the source bound
(`sourceBound`, the numerator over `|K| − U` squared), since `U < |K|` (`doubledU_lt_card`). -/
theorem le_sourceBound_of_doubled {cf : ℕ → ℕ} {src : ℕ → ℕ × ℕ}
    (hok : FigCheck.doubledOkB ir cf src = true) (hcard : ∀ f, Fintype.card (I f).K = cf f)
    {j j' : ℕ} (hj : ir.IsSourceChal j) (hr : ir.redrawOf j = some j') {x : ℝ≥0}
    (hx : x ≤ (((src j).1 : ℝ≥0) / Fintype.card (I (ir.chalField j)).K) ^ 2) :
    x ≤ ir.sourceBound I src j := by
  have hU := doubledU_lt_card hok hcard hj hr
  have hpos : (0 : ℝ≥0) < ((Fintype.card (I (ir.chalField j)).K -
      FigCheck.doubledU ir ((ir.challenge j).phase - 1) (ir.chalField j) : ℕ) : ℝ≥0) := by
    exact_mod_cast Nat.sub_pos_of_lt hU
  simp only [sourceBound, hr]
  refine hx.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
  gcongr
  exact_mod_cast Nat.sub_le _ _

/-- **The source error of a doubled source challenge is within its term of the unit charge**: at a
source challenge `j` of phase `k + 1` and field `f` with a redraw, an error `ε₀ j` within its
source bound (`sourceBound`) is within `doubledSq`, since a doubled source challenge has no
realization terms (`RedrawsOk.sourceNoRealTerm`). -/
theorem chalError_le_doubledSq (hR : ir.RedrawsOk) {src : ℕ → ℕ × ℕ} (ε₀ : ℕ → ℝ≥0)
    (hsrc : ∀ j, ir.IsSourceChal j → ε₀ j ≤ ir.sourceBound I src j) {k f j : ℕ}
    (hj : j ∈ FigCheck.doubledChals ir k f) (hs : FigCheck.isSourceChal ir j = true) :
    ir.chalError I (ir.roundError I ε₀) j ≤ ir.doubledSq I src k f j := by
  obtain ⟨hjc, hd⟩ := List.mem_filter.1 hj
  simp only [Bool.and_eq_true, beq_iff_eq] at hd
  obtain ⟨hsome, rfl⟩ := hd
  obtain ⟨j', hj'⟩ := Option.isSome_iff_exists.1 hsome
  simp only [FigCheck.chalsOf, List.mem_filter, List.mem_range, beq_iff_eq] at hjc
  have hsj : ir.IsSourceChal j := by
    rw [FigCheck.isSourceChal_eq] at hs
    exact of_decide_eq_true hs
  rw [chalError_roundError, if_pos hsj]
  refine (hsrc j hsj).trans_eq ?_
  rw [sourceBound, hj', doubledSq, FigCheck.chalNum, if_pos hs,
    hR.sourceNoRealTerm j hjc.1 j' hj' hs, hjc.2]
  simp

/-- **A phase's error is at most its figure at the round errors of `Π_P₀`** under the figures'
check (`PhaseErrorsOk`): the redraws are well formed, field `f` has `cf f` elements and every
source challenge's error `ε₀ j` is within its source bound (`sourceBound`): a doubled source
challenge's within its term of the unit charge (`chalError_le_doubledSq`), and a redraw that is a
source challenge has the source error `0` (`FigCheck.redrawSourcesB`), so its round error is `0`
(`phaseError_le_phaseFigure`). -/
theorem phaseError_le_phaseFigure_of_ok (hR : ir.RedrawsOk) {cf : ℕ → ℕ} {src : ℕ → ℕ × ℕ}
    {num e : ℕ} (h : ir.PhaseErrorsOk cf src num e) (hcard : ∀ f, Fintype.card (I f).K = cf f)
    (ε₀ : ℕ → ℝ≥0) (hsrc : ∀ j, ir.IsSourceChal j → ε₀ j ≤ ir.sourceBound I src j)
    (k : Fin ir.phases) :
    ir.phaseError I (ir.roundError I ε₀) k ≤ ir.phaseFigure I (ir.roundError I ε₀) k := by
  refine phaseError_le_phaseFigure hR h.doubled hcard k
    (fun f j hj hs => chalError_le_doubledSq hR ε₀ hsrc hj hs) fun j j' hj => ?_
  rw [chalError_roundError]
  split_ifs with hs
  · have h0 := List.all_eq_true.1 h.redrawSources _ (redrawOf_mem hj)
    have hs' : FigCheck.isSourceChal ir j' = true := by
      rw [FigCheck.isSourceChal_eq]
      exact decide_eq_true hs
    simp only [Redraw.second, hs', Bool.not_true, Bool.false_or, beq_iff_eq] at h0
    exact le_antisymm ((hsrc j' hs).trans_eq (sourceBound_of_zero h0)) zero_le
  · rfl

end

end GordieHowe.RealizedProgram
