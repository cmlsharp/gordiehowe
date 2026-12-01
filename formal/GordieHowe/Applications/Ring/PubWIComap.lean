-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.AnonCoupling
public import GordieHowe.Model.NARG.WitnessIndist

@[expose] public section

/-!
# Witness indistinguishability with public outputs from the choice-count form

`PubWI` (`GordieHowe/Applications/Ring/AnonCoupling.lean`) of a proof law read through a statement
map, from the choice-count witness indistinguishability `NARG.WitnessIndistinguishable` of the
proof law (`GordieHowe/Model/NARG/WitnessIndist.lean`), over any finite oracle.

- `replayVia`, `replayVia_succ_snoc`: the history of public values and proofs recomputed from the
  proofs, for two-witness choices of statements read through `σ`.
- `mapChoice`, `toWIAdversaryVia`: the choices read through `σ` and `ι'`, and the adversary of the
  choice-count form that recomputes the history.
- `map_wiRun_replayVia`: its experiment, with the history recomputed, is the experiment with public
  outputs.
- `PubWI.of_witnessIndistinguishable_comap`: the transfer.
-/

namespace GordieHowe.Ring

open scoped ENNReal NNReal BigOperators

section Comap

variable {Ω : Type} [Fintype Ω] [Nonempty Ω] {X₀ W₀ Proof : Type} {X W Pub : Type} (σ : X → X₀)
  (ι' : X → W → W₀)
  (pubOf : X → Pub) {Q : ℕ}

omit [Fintype Ω] [Nonempty Ω] in
/-- **The history recomputed from the proofs**, for two-witness choices of statements `X` read
through `σ`, with the public values of the chosen statements. -/
def replayVia (F : (j : Fin Q) → Ω → PubHist Pub Proof j →
    Option (NARG.WIChoice X W)) :
    (j : ℕ) → j ≤ Q → Ω → (Fin j → Proof) →
      PubHist Pub Proof j
  | 0, _, _, _ => Fin.elim0
  | j + 1, hj, h, πs =>
    Fin.snoc (α := fun _ => Option (Pub × Proof)) (replayVia F j (by omega) h (Fin.init πs))
      ((F ⟨j, by omega⟩ h (replayVia F j (by omega) h (Fin.init πs))).map fun c =>
        (pubOf c.stmt, πs (Fin.last j)))

omit [Fintype Ω] [Nonempty Ω] in
/-- **The recomputed history after one more proof** extends the recomputed history by the round of
that proof. -/
theorem replayVia_succ_snoc (F : (j : Fin Q) → Ω →
    PubHist Pub Proof j → Option (NARG.WIChoice X W)) (j : ℕ) (hj : j + 1 ≤ Q)
    (h : Ω) (πs : Fin j → Proof) (π : Proof) :
    replayVia pubOf F (j + 1) hj h (Fin.snoc (α := fun _ => Proof) πs π) =
      Fin.snoc (α := fun _ => Option (Pub × Proof)) (replayVia pubOf F j (by omega) h πs)
        ((F ⟨j, by omega⟩ h (replayVia pubOf F j (by omega) h πs)).map fun c =>
          (pubOf c.stmt, π)) := by
  rw [replayVia, Fin.init_snoc, Fin.snoc_last]

/-- A two-witness choice read through `σ` and `ι'`. -/
def mapChoice (c : NARG.WIChoice X W) : NARG.WIChoice X₀ W₀ :=
  ⟨σ c.stmt, ι' c.stmt c.wit₀, ι' c.stmt c.wit₁⟩

omit [Fintype Ω] [Nonempty Ω] in
/-- **The witness-indistinguishability adversary of the proof law** from two-witness choices of
statements `X`: the choices read through `σ` and `ι'`, from the history recomputed from the proofs,
with the choice `c₀` for the refused rounds. -/
def toWIAdversaryVia [DecidableEq X₀] [DecidableEq W₀] {rel₀ : Set (X₀ × W₀)}
    (F : (j : Fin Q) → Ω → PubHist Pub Proof j →
      Option (NARG.WIChoice X W)) (S : Finset (NARG.WIChoice X W))
    (hS : ∀ c ∈ S, ((mapChoice σ ι' c).stmt, (mapChoice σ ι' c).wit₀) ∈ rel₀ ∧
      ((mapChoice σ ι' c).stmt, (mapChoice σ ι' c).wit₁) ∈ rel₀)
    {c₀ : NARG.WIChoice X W} (hc₀ : c₀ ∈ S) (hF : ∀ j h hist c, F j h hist = some c → c ∈ S) :
    NARG.WIAdversaryOf Ω Proof rel₀ Q where
  choices := S.image (mapChoice σ ι')
  admissible c hc := by
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.1 hc
    exact hS c' hc'
  choose j h πs := mapChoice σ ι' ((F j h (replayVia pubOf F j j.2.le h πs)).getD c₀)
  choose_mem j h πs := by
    refine Finset.mem_image_of_mem _ ?_
    cases hc : F j h (replayVia pubOf F j j.2.le h πs) with
    | none => exact hc₀
    | some c => exact hF _ _ _ _ hc

variable (law : Ω → X₀ → W₀ → PMF Proof)

/-- **The witness-indistinguishability experiment with its history recomputed** is the experiment
with public outputs of the selector, the proofs of statements `σ x` with witnesses `ι' x w`. -/
theorem map_wiRun_replayVia [DecidableEq X₀] [DecidableEq W₀] {rel₀ : Set (X₀ × W₀)}
    {F : (j : Fin Q) → Ω → PubHist Pub Proof j →
      Option (NARG.WIChoice X W)} {S : Finset (NARG.WIChoice X W)}
    {hS : ∀ c ∈ S, ((mapChoice σ ι' c).stmt, (mapChoice σ ι' c).wit₀) ∈ rel₀ ∧
      ((mapChoice σ ι' c).stmt, (mapChoice σ ι' c).wit₁) ∈ rel₀}
    {c₀ : NARG.WIChoice X W} {hc₀ : c₀ ∈ S} {hF : ∀ j h hist c, F j h hist = some c → c ∈ S}
    (bs : ℕ → Bool) :
    ∀ j (hj : j ≤ Q), (NARG.wiRun law
        (toWIAdversaryVia σ ι' pubOf F S hS hc₀ hF) bs j hj).map
        (fun s => (s.1, replayVia pubOf F j hj s.1 s.2)) =
      pubRun (fun h x w => law h (σ x) (ι' x w)) pubOf (wiSelector F bs) j hj
  | 0, _ => by
    rw [NARG.wiRun, pubRun, PMF.map_comp]
    congr 1
  | j + 1, hj => by
    rw [NARG.wiRun, pubRun, ← map_wiRun_replayVia (hS := hS) (hc₀ := hc₀) (hF := hF) bs j
      (by omega), PMF.map_bind, PMF.bind_map]
    congr 1
    funext s
    simp only [Function.comp_apply, NARG.wiStep, pubStep, PMF.map_comp, wiSelector,
      toWIAdversaryVia]
    simp only [Function.comp_def, replayVia_succ_snoc]
    cases hc : F ⟨j, by omega⟩ s.1 (replayVia pubOf F j (by omega) s.1 s.2) with
    | none =>
      simp only [Option.map_none, Option.getD_none, roundLaw, PMF.pure_map]
      exact PMF.map_const _ _
    | some c =>
      simp only [Option.map_some, Option.getD_some, roundLaw, PMF.map_comp, Function.comp_def,
        mapChoice]
      congr 1
      · cases bs j <;> rfl

/-- **Witness indistinguishability with public outputs through a statement map, from the
choice-count form**: if the proof law `law` is witness indistinguishable for `rel₀` at error `wi`
(`NARG.WitnessIndistinguishable`, `wi` nonnegative), proofs of statements `σ x` with witnesses
`ι' x w` have witness indistinguishability with the public values `pubOf` of the statements `x` at
error `wi`, for every relation `rel` that `σ` and `ι'` map into `rel₀` (`hrel`): the adversary of
the choice-count form recomputes the history of public values from the proofs (`replayVia`). -/
theorem PubWI.of_witnessIndistinguishable_comap {rel₀ : Set (X₀ × W₀)} {wi : ℕ → ℝ}
    (hwi : NARG.WitnessIndistinguishable law rel₀ wi) (hwi0 : ∀ c, 0 ≤ wi c) {rel : Set (X × W)}
    (hrel : ∀ x w, (x, w) ∈ rel → (σ x, ι' x w) ∈ rel₀) :
    PubWI (fun h x w => law h (σ x) (ι' x w)) pubOf rel wi := by
  classical
  intro Q c F S hc hS hF U
  have hS' : ∀ c ∈ S, ((mapChoice σ ι' c).stmt, (mapChoice σ ι' c).wit₀) ∈ rel₀ ∧
      ((mapChoice σ ι' c).stmt, (mapChoice σ ι' c).wit₁) ∈ rel₀ := fun c hc =>
    ⟨hrel _ _ (hS c hc).1, hrel _ _ (hS c hc).2⟩
  rcases S.eq_empty_or_nonempty with hS0 | ⟨c₀, hc₀⟩
  · have hnone : ∀ j h hist, F j h hist = none := fun j h hist => by
      cases hcF : F j h hist with
      | none => rfl
      | some c => exact absurd (hF j h hist c hcF) (by simp [hS0])
    have hsel : wiSelector F (fun _ => false) = wiSelector F fun _ => true := by
      funext j h hist
      simp [wiSelector, hnone]
    rw [hsel]
    unfold GordieHowe.gameAdvantage GordieHowe.advantage
    rw [sub_self, abs_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (hwi0 _)
  rw [← map_wiRun_replayVia σ ι' pubOf law (hS := hS') (hc₀ := hc₀) (hF := hF),
    ← map_wiRun_replayVia σ ι' pubOf law (hS := hS') (hc₀ := hc₀) (hF := hF)]
  have hadv := hwi Q c (toWIAdversaryVia σ ι' pubOf F S hS' hc₀ hF)
    (Finset.card_image_le.trans hc) (fun h πs => U h (replayVia pubOf F Q le_rfl h πs))
  unfold NARG.wiAdvantageWith NARG.wiGameWith at hadv
  unfold GordieHowe.gameAdvantage at hadv ⊢
  simp only [PMF.toOuterMeasure_map_apply] at ⊢
  exact hadv


end Comap

end GordieHowe.Ring
