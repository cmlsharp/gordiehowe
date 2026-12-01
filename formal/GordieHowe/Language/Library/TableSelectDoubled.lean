-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Library.TableSelect
public import GordieHowe.Language.Realizations.SelectionCheck
public import GordieHowe.Foundations.Probability.UniformProduct

public section

/-!
# A source gadget checked at two challenges

A doubled source gadget is the gadget's predicates twice: copy `i : Fin 2` reads challenge `j i`,
two challenges of one coordinate each. `CopyArgument` is the single-draw argument at both: where
copy `i` holds and its challenge is not a root of the gadget's polynomial (`ev`), the gadget's
conclusion holds. Its bad event is that both challenges are roots (`BothBadAt`):

- `CopyArgument.concl_of_not_bothBadAt`: both copies hold and not both challenges are roots: the
  conclusion (the single-draw argument at the good challenge).
- `CopyArgument.probUniform_bothBadAt_le`: at two distinct full scalar challenges of one phase
  (`IsFullScalarChal`), read from one uniform tuple of the phase's challenges, both are roots with
  probability at most `(deg/|K|)²` (`probUniform_pi_and_le`).

The table selection (`TableSelect`) is the worked instance: its two copies are the checked
selections at copies `0` and `1` (`TableSelect.ofCheck`), and `TableSelect.copyArgument` is the
selection's argument in this form.
-/

namespace GordieHowe.RealizedProgram

open Export IOP
open scoped NNReal ENNReal

section

variable (ir : RealizedProgram) (I : Interp)

/-- **Challenge `j` is a full scalar challenge of field `f`**: one coordinate, drawn from the whole
field `f`. -/
structure IsFullScalarChal (j f : ℕ) : Prop where
  /-- One coordinate. -/
  size : (ir.challenge j).size = 1
  /-- Drawn from the whole field. -/
  sampler : (ir.challenge j).sampler = .full
  /-- Of field `f`. -/
  field : ir.chalField j = f

variable {ir I} in
/-- **The challenges `j i` are all roots of `ev`** in the environment `e`, read in the field `f` at
their coordinate `0`. -/
def BothBadAt {f : ℕ} (ev : ChallengeEvent (I f).K) (j : Fin 2 → ℕ) (e : ir.Env I) : Prop :=
  ∀ i, ev.BadAt (castElt (e.chal (j i) 0))

variable {ir I} in
/-- **Both challenges are roots**, unfolded. -/
theorem bothBadAt_iff {f : ℕ} {ev : ChallengeEvent (I f).K} {j : Fin 2 → ℕ} {e : ir.Env I} :
    BothBadAt ev j e ↔ ∀ i, ev.BadAt (castElt (e.chal (j i) 0)) :=
  Iff.rfl

/-- **The single-draw argument of a source gadget at challenges `j 0` and `j 1`**: its event's
polynomial `ev e` in field `f`, of degree at most `deg`; where copy `i` holds and `j i` is not a
root, the conclusion holds. -/
structure CopyArgument (j : Fin 2 → ℕ) (f : ℕ) where
  /-- Copy `i` of the gadget's predicates holds. -/
  Ok : Fin 2 → ir.Env I → Prop
  /-- The gadget's conclusion. -/
  Concl : ir.Env I → Prop
  /-- The gadget's polynomial. -/
  ev : ir.Env I → ChallengeEvent (I f).K
  /-- A degree bound. -/
  deg : ℕ
  /-- The polynomial has degree at most `deg`. -/
  deg_le : ∀ e, (ev e).deg ≤ deg
  /-- The single-draw argument at each copy. -/
  correct : ∀ i e, Ok i e → ¬ (ev e).BadAt (castElt (e.chal (j i) 0)) → Concl e

end

namespace CopyArgument

variable {ir : RealizedProgram} {I : Interp} {f : ℕ}

/-- **Both copies hold and not both challenges are roots: the conclusion.** -/
theorem concl_of_not_bothBadAt {j : Fin 2 → ℕ} (A : CopyArgument ir I j f) {e : ir.Env I}
    (hok : ∀ i, A.Ok i e) (hn : ¬ BothBadAt (A.ev e) j e) : A.Concl e := by
  obtain ⟨i, hi⟩ := not_forall.1 hn
  exact A.correct i e (hok i) hi

/-- **A copy argument read through a map of environments**: a copy argument `A` of a program `ir`
at challenges `j`, read in the environments `π e` of another program `ir'` whose challenges `j' i`
are `ir`'s challenges `j i` in `π e` (`hπ`), is a copy argument of `ir'` at `j'` (an emulated
program reading a native program's gadget through its embedding). -/
def comap {ir' : RealizedProgram} {j : Fin 2 → ℕ} {j' : Fin 2 → ℕ} (A : CopyArgument ir I j f)
    (π : ir'.Env I → ir.Env I)
    (hπ : ∀ e i, (castElt ((π e).chal (j i) 0) : (I f).K) = castElt (e.chal (j' i) 0)) :
    CopyArgument ir' I j' f where
  Ok i e := A.Ok i (π e)
  Concl e := A.Concl (π e)
  ev e := A.ev (π e)
  deg := A.deg
  deg_le e := A.deg_le (π e)
  correct i e hok hnb := A.correct i (π e) hok (by rwa [hπ])

/-- **The polynomial through the map** is the polynomial at the mapped environment. -/
@[simp] theorem comap_ev {ir' : RealizedProgram} {j : Fin 2 → ℕ} {j' : Fin 2 → ℕ}
    (A : CopyArgument ir I j f) (π : ir'.Env I → ir.Env I)
    (hπ : ∀ e i, (castElt ((π e).chal (j i) 0) : (I f).K) = castElt (e.chal (j' i) 0))
    (e : ir'.Env I) : (A.comap π hπ).ev e = A.ev (π e) := by
  simp only [comap]

/-- **The degree bound through the map** is the degree bound. -/
@[simp] theorem comap_deg {ir' : RealizedProgram} {j : Fin 2 → ℕ} {j' : Fin 2 → ℕ}
    (A : CopyArgument ir I j f) (π : ir'.Env I → ir.Env I)
    (hπ : ∀ e i, (castElt ((π e).chal (j i) 0) : (I f).K) = castElt (e.chal (j' i) 0)) :
    (A.comap π hπ).deg = A.deg := by
  simp only [comap]

/-- **Both draws are roots through the map** exactly when they are in the mapped environment. -/
theorem bothBadAt_comap {ir' : RealizedProgram} {j : Fin 2 → ℕ} {j' : Fin 2 → ℕ}
    (A : CopyArgument ir I j f) (π : ir'.Env I → ir.Env I)
    (hπ : ∀ e i, (castElt ((π e).chal (j i) 0) : (I f).K) = castElt (e.chal (j' i) 0))
    (e : ir'.Env I) :
    BothBadAt ((A.comap π hπ).ev e) j' e ↔ BothBadAt (A.ev (π e)) j (π e) := by
  simp only [BothBadAt, comap, hπ]

/-- **Both challenges are roots, bounded**: at two distinct full scalar challenges `j 0 ≠ j 1` of
phase `k + 1` in the field `f`, in environments `env c` that read both challenges from the phase's
tuple `c` (`hr`) and whose polynomial does not depend on the tuple (`hev`), both challenges are
roots with probability at most `(deg/|K|)²`. -/
theorem probUniform_bothBadAt_le {k : Fin ir.phases} {j : Fin 2 → ir.ChalAt k}
    (A : CopyArgument ir I (fun i => (j i).1) f) (hne : j 0 ≠ j 1)
    (hj : ∀ i, ir.IsFullScalarChal (j i).1 f)
    (env : (∀ jj : ir.ChalAt k, ir.ChalVal I jj.1) → ir.Env I)
    (hr : ∀ c i (h0 : 0 < (ir.challenge (j i).1).size),
      (env c).chal (j i).1 0 = (I (ir.chalField (j i).1)).samplerVal _ (c (j i) ⟨0, h0⟩))
    (hev : ∀ c c', A.ev (env c) = A.ev (env c')) :
    Pr[c ← (∀ jj : ir.ChalAt k, ir.ChalVal I jj.1) :
        BothBadAt (A.ev (env c)) (fun i => (j i).1) (env c)] ≤
      (((A.deg / Fintype.card (I f).K : ℝ≥0) ^ 2 : ℝ≥0) : ℝ≥0∞) := by
  let c₀ : ∀ jj : ir.ChalAt k, ir.ChalVal I jj.1 := fun _ _ => default
  have h0 : ∀ i, 0 < (ir.challenge (j i).1).size := fun i => by rw [(hj i).size]; omega
  have hr : ∀ c i, (env c).chal (j i).1 0 = _ := fun c i => hr c i (h0 i)
  have hboth : ∀ c, BothBadAt (A.ev (env c)) (fun i => (j i).1) (env c) ↔
      (A.ev (env c₀)).BadAt (castElt ((I (ir.chalField (j 0).1)).samplerVal _
          (c (j 0) ⟨0, h0 0⟩))) ∧
        (A.ev (env c₀)).BadAt (castElt ((I (ir.chalField (j 1).1)).samplerVal _
          (c (j 1) ⟨0, h0 1⟩))) := by
    intro c
    simp only [BothBadAt, Fin.forall_fin_two, hev c c₀, hr]
  simp only [hboth]
  have hdeg : (((A.ev (env c₀)).deg / Fintype.card (I f).K : ℝ≥0) : ℝ≥0∞) ≤
      ((A.deg / Fintype.card (I f).K : ℝ≥0) : ℝ≥0∞) :=
    ENNReal.coe_le_coe.2 (div_le_div_of_nonneg_right (Nat.cast_le.2 (A.deg_le _)) zero_le)
  have hb : ∀ i, Pr[x ← ir.ChalVal I (j i).1 : (A.ev (env c₀)).BadAt
      (castElt ((I (ir.chalField (j i).1)).samplerVal _ (x ⟨0, h0 i⟩)))] ≤
      ((A.deg / Fintype.card (I f).K : ℝ≥0) : ℝ≥0∞) := fun i => by
    have h := probUniform_badAt_setChal_le (hj i).size (hj i).sampler (hj i).field
      (A.ev (env c₀)) (env c₀)
    simp only [setChal_chal_zero (env c₀) _ (h0 i)] at h
    exact h.trans hdeg
  rw [sq]
  exact probUniform_pi_and_le («X» := fun jj : ir.ChalAt k => ir.ChalVal I jj.1) hne (hb 0) (hb 1)

end CopyArgument

namespace TableSelect

variable {program : RealizedProgram} {I : Interp} {f : ℕ} (hwf : program.WellFormed)
  {t : TableShape} (h₀ : t.selectB program 0 = true) (h₁ : t.selectB program 1 = true)

/-- **The two copies' polynomials are equal**: both copies read the table's shared identifiers. -/
theorem selEvent_ofCheck_one (e : program.Env I) :
    @selEvent program (ofCheck hwf 1 h₁) I f e = @selEvent program (ofCheck hwf 0 h₀) I f e :=
  rfl

/-- **The table selection's argument as a copy argument**: copy `c` is the checked selection at
copy `c` (`TableSelect.ofCheck`), its predicates `Preds`, its challenge (`TableShape.copy`); the
polynomial `selEvent`; the conclusion that the record is the selected row's image
(`record_eq_of_not_bad` at each copy). -/
noncomputable def copyArgument [SelectField (I f) t.mOne] (hf : program.domainField t.dom = f) :
    CopyArgument program I
      ![(t.copy ⟨0, t.lt_of_selectB h₀⟩).chal, (t.copy ⟨1, t.lt_of_selectB h₁⟩).chal] f where
  Ok i e := if i = 0 then @Preds program (ofCheck hwf 0 h₀) I e
    else @Preds program (ofCheck hwf 1 h₁) I e
  Concl e := ∀ c < mapWidth t.map,
    @recOf program (ofCheck hwf 0 h₀) I f e c = @mapOf program (ofCheck hwf 0 h₀) I f e c
  ev := @selEvent program (ofCheck hwf 0 h₀) I f
  deg := mapWidth t.map - 1
  deg_le _ := le_rfl
  correct i e hok hev c hc := by
    fin_cases i
    · exact @record_eq_of_not_bad program (ofCheck hwf 0 h₀) I f ‹_› hf e (by simpa using hok)
        (fun h => hev h.2) c hc
    · exact @record_eq_of_not_bad program (ofCheck hwf 1 h₁) I f ‹_› hf e (by simpa using hok)
        (fun h => hev h.2) c hc

end TableSelect

end GordieHowe.RealizedProgram
