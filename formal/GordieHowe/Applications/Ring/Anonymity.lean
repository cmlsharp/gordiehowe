-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.Scheme
public import GordieHowe.Model.NARG.WitnessIndist
public import GordieHowe.Foundations.ToMathlib.PMFCoupling
public import GordieHowe.Headline

@[expose] public section

/-!
# Rounds with public outputs

Rounds in which a signer outputs a public value and a proof drawn from a proof law (the law of a
proof at an oracle, a statement and a witness), or refuses. The anonymity hypothesis `PubWI` of the
ring signatures (`AnonCoupling.lean`) and the anonymity game of the model
(`GordieHowe/Model/RingSignature/Anonymity.lean`) are stated with these rounds.

- `PubHist`, `roundLaw`, `pubStep`, `pubRun`: the history of public values and proofs, one round,
  and the run of `Q` rounds against a selector of the statements and witnesses.
- `tvDist_pubRun_le`: two runs whose selectors agree except on a bad event are within its
  probability (identical until bad).
- `PMF.sum_toReal_uniformOfFintype_mul`: a sum weighted by the uniform law is the average.
-/

namespace GordieHowe.Ring

open IOP GordieHowe.QROM
open scoped NNReal ENNReal BigOperators

/-! ### Rounds with public outputs -/

section PubRun

variable {Ω X W Pub Pf : Type} [Fintype Ω] [Nonempty Ω] (law : Ω → X → W → PMF Pf)
  (pubOf : X → Pub) {Q : ℕ}

/-- The history after `j` rounds: the public value and the proof of each round, or `none` (the
refusal `⊥`) for a refused round. -/
abbrev PubHist (Pub Pf : Type) (j : ℕ) : Type := Fin j → Option (Pub × Pf)

/-- **A selector**: in round `j`, from the oracle and the history, the statement and the witness
proved, or `none` when the round is refused. -/
abbrev Selector (Ω X W Pub Pf : Type) (Q : ℕ) : Type :=
  (j : Fin Q) → Ω → PubHist Pub Pf j → Option (X × W)

/-- **The output of a round** at the oracle `h`: for a selected statement and witness, the
statement's public value and a proof from `law`; for a refused round, `none`. -/
noncomputable def roundLaw (h : Ω) : Option (X × W) → PMF (Option (Pub × Pf))
  | none => PMF.pure none
  | some xw => (law h xw.1 xw.2).map fun π => some (pubOf xw.1, π)

variable (sel : Selector Ω X W Pub Pf Q)

/-- Round `j` with the selector `sel`: the output of the round (`roundLaw`) appended to the
history. -/
noncomputable def pubStep (j : Fin Q) (s : Ω × PubHist Pub Pf j) : PMF (Ω × PubHist Pub Pf (j + 1)) :=
  (roundLaw law pubOf s.1 (sel j s.1 s.2)).map fun r =>
    (s.1, Fin.snoc (α := fun _ => Option (Pub × Pf)) s.2 r)

/-- The experiment after `j` rounds: the oracle uniform, then the rounds. -/
noncomputable def pubRun : (j : ℕ) → j ≤ Q → PMF (Ω × PubHist Pub Pf j)
  | 0, _ => (PMF.uniformOfFintype Ω).map fun h => (h, Fin.elim0)
  | j + 1, hj => (pubRun j (by omega)).bind (pubStep law pubOf sel ⟨j, by omega⟩)

variable {law pubOf}

/-- Two selectors that agree before round `j` give the same experiment after `j` rounds. -/
theorem pubRun_congr {sel sel' : Selector Ω X W Pub Pf Q} :
    ∀ j (hj : j ≤ Q), (∀ i : Fin Q, i.1 < j → sel i = sel' i) →
      pubRun law pubOf sel j hj = pubRun law pubOf sel' j hj
  | 0, _, _ => rfl
  | j + 1, hj, h => by
    rw [pubRun, pubRun, pubRun_congr j (by omega) fun i hi => h i (by omega)]
    congr 1
    funext s
    rw [pubStep, pubStep, h ⟨j, by omega⟩ (by simp)]

/-- The probability that two selectors select differently in round `i`, in the experiment of the
first. -/
noncomputable def selectDiffProb (sel sel' : Selector Ω X W Pub Pf Q) (i : Fin Q) : ℝ :=
  ((pubRun law pubOf sel i.1 i.2.le).toOuterMeasure {s | sel i s.1 s.2 ≠ sel' i s.1 s.2}).toReal

/-- **Identical until bad**: two selectors give experiments at most the sum, over the rounds, of
the probability that they select differently in that round apart. -/
theorem tvDist_pubRun_le (sel sel' : Selector Ω X W Pub Pf Q) :
    ∀ j (hj : j ≤ Q), PMF.tvDist (pubRun law pubOf sel j hj) (pubRun law pubOf sel' j hj) ≤
      ∑ i : Fin j, selectDiffProb (law := law) (pubOf := pubOf) sel sel' (Fin.castLE hj i)
  | 0, _ => by simp [pubRun]
  | j + 1, hj => by
    rw [Fin.sum_univ_castSucc]
    have hstep : PMF.tvDist ((pubRun law pubOf sel j (by omega)).bind
        (pubStep law pubOf sel ⟨j, by omega⟩)) ((pubRun law pubOf sel j (by omega)).bind
        (pubStep law pubOf sel' ⟨j, by omega⟩)) ≤
        selectDiffProb (law := law) (pubOf := pubOf) sel sel' ⟨j, by omega⟩ := by
      refine (PMF.tvDist_bind_le_toOuterMeasure_ne _ _ _).trans ?_
      refine ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
        (PMF.toOuterMeasure_apply_le_one _ _)) (PMF.toOuterMeasure_mono _ ?_)
      intro s hs he
      exact hs.1 (by simp only [pubStep]; rw [he])
    have hih := tvDist_pubRun_le sel sel' j (by omega)
    have hlast : Fin.castLE hj (Fin.last j) = ⟨j, by omega⟩ := rfl
    have hcast : ∀ i : Fin j, Fin.castLE hj i.castSucc = Fin.castLE (by omega) i := fun _ => rfl
    rw [hlast]
    simp only [hcast]
    rw [pubRun, pubRun]
    refine (PMF.tvDist_triangle _ ((pubRun law pubOf sel j (by omega)).bind
      (pubStep law pubOf sel' ⟨j, by omega⟩)) _).trans ?_
    exact (add_le_add hstep ((PMF.tvDist_bind_right_le _ _ _).trans hih)).trans_eq (add_comm _ _)

end PubRun

/-! ### A uniform average -/

/-- A sum weighted by the uniform law is the average. -/
theorem _root_.PMF.sum_toReal_uniformOfFintype_mul {α : Type*} [Fintype α] [Nonempty α]
    (f : α → ℝ) : ∑ x, (PMF.uniformOfFintype α x).toReal * f x = 𝔼 x, f x := by
  simp only [PMF.toReal_uniformOfFintype_apply, Fintype.expect_eq_sum_div_card]
  rw [← Finset.mul_sum, div_eq_inv_mul]

end GordieHowe.Ring
