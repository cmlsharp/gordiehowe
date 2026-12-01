-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Realizations.MAC
public import GordieHoweNative.Language.RealizedProgram
public import GordieHowe.Foundations.Probability.LinearFormCount
public import GordieHowe.Foundations.Probability.ChallengeEventCount
public import GordieHowe.Headline

public section

/-!
# The two key forms of the shared-witness MAC

A MAC over `k` chunks weights chunk `c` by a key coordinate `r[c]`. Under the form `powers` the
weights are the ladder `r[c] = κ₀^(c+1)` of one uniform key `κ₀` (`MAC.ladder`); under the form
`independent` they are `k` independent uniform keys `r[c] = κ_c`, one challenge of `k`
coordinates (`MacKeyForm.keyVec`, over the form's key coordinates `Fin (F.keySize k)`).

- `MAC.binding_independent`: agreement of the masked MACs at a key vector `r` forces agreement of
  chunks and pads, or the nonzero affine form `(P_H − P_A) + Σ_c r_c (X_H[c] − X_A[c])` vanishes
  at `r` (`MAC.IndependentBad`).
- `MAC.probUniform_independentBad_le`: that event has probability at most `1/|K|` at a uniform
  key vector.
- Over the two sides of a MAC (`MacSides`: per operand its chunks and its pad):
  `MacKeyForm.binding`, both forms at once, gives agreeing sides (`MacSides.Agree`) from both
  sides' checks (`MacSides.CheckAt`) or the form's bad event `MacKeyForm.Bad`, whose probability
  at uniform key coordinates is at most the numerator `MacKeyForm.numerator` (`k` for `powers`,
  `1` for `independent`) over `|K|` (`MacKeyForm.probUniform_bad_le`).
-/

namespace GordieHowe

open IOP
open scoped NNReal ENNReal

namespace MAC

variable {K : Type} [Field K]

/-- **The bad event of independent keys** at the key vector `r`: the chunks differ and the affine
form `(P_H − P_A) + Σ_c r_c (X_H[c] − X_A[c])` vanishes at `r`. -/
def IndependentBad {k : ℕ} (XH XA : Fin k → K) (PH PA : K) (r : Fin k → K) : Prop :=
  XH ≠ XA ∧ (PH - PA) + ∑ c, r c * (XH c - XA c) = 0

/-- **Binding under independent keys**: if the masked MACs of two chunk vectors with pads agree at
the key vector `r`, their chunks and pads agree, or `r` is a zero of the nonzero affine form
(`IndependentBad`). -/
theorem binding_independent {k : ℕ} {r : Fin k → K} {XH XA : Fin k → K} {PH PA : K}
    (h : sharedWitnessMAC XH r + PH = sharedWitnessMAC XA r + PA) :
    (XH = XA ∧ PH = PA) ∨ IndependentBad XH XA PH PA r := by
  have hz : (PH - PA) + ∑ c, r c * (XH c - XA c) = 0 := by
    have h' : (sharedWitnessMAC XH r + PH) - (sharedWitnessMAC XA r + PA) = 0 := sub_eq_zero.2 h
    rw [← h']
    simp only [sharedWitnessMAC, mul_sub, Finset.sum_sub_distrib]
    simp only [mul_comm (r _)]
    ring
  by_cases hX : XH = XA
  · subst hX
    left
    refine ⟨rfl, sub_eq_zero.1 ?_⟩
    simpa using hz
  · exact Or.inr ⟨hX, hz⟩

/-- **The bad event of independent keys has probability at most `1/|K|`** at a uniform key
vector: the affine form has the nonzero coefficient vector `X_H − X_A`. -/
theorem probUniform_independentBad_le [Fintype K] [DecidableEq K] {k : ℕ}
    (XH XA : Fin k → K) (PH PA : K) :
    Pr[r ← (Fin k → K) : IndependentBad XH XA PH PA r] ≤
      ((1 / Fintype.card K : ℝ≥0) : ℝ≥0∞) := by
  classical
  by_cases hX : XH = XA
  · have hempty : ∀ r, ¬ IndependentBad XH XA PH PA r := fun _ h => h.1 hX
    simp only [hempty]
    rw [← card_le_iff_probUniform_le]
    simp
  · obtain ⟨c₀, hc₀⟩ := Function.ne_iff.mp hX
    have hd : (fun c => XH c - XA c) c₀ ≠ 0 := sub_ne_zero.2 hc₀
    have hle : Pr[r ← (Fin k → K) : IndependentBad XH XA PH PA r] ≤
        Pr[r ← (Fin k → K) : (PH - PA) + ∑ c, r c * (XH c - XA c) = 0] :=
      MeasureTheory.measure_mono fun _ h => h.2
    refine hle.trans ?_
    rw [← card_le_iff_probUniform_le]
    exact card_affine_le (PH - PA) (fun c => XH c - XA c) c₀ hd

end MAC

/-- **The two sides of a MAC over `k` chunks**: per operand, its chunks and its pad. -/
structure MacSides (K : Type) (k : ℕ) where
  /-- The chunks of the `x` side. -/
  xChunks : Fin k → K
  /-- The chunks of the `y` side. -/
  yChunks : Fin k → K
  /-- The pad of the `x` side. -/
  xPad : K
  /-- The pad of the `y` side. -/
  yPad : K

namespace MacSides

variable {K : Type} [Field K] {k : ℕ}

/-- **The sides agree**: equal chunks and equal pads. -/
structure Agree (s : MacSides K k) : Prop where
  /-- The chunks agree. -/
  chunks : s.xChunks = s.yChunks
  /-- The pads agree. -/
  pads : s.xPad = s.yPad

/-- **Both sides' checks give the target `T`** at the weights `r`: each side's masked MAC is
`T`. -/
structure CheckAt (s : MacSides K k) (r : Fin k → K) (T : K) : Prop where
  /-- The `x` side's check. -/
  x : MAC.sharedWitnessMAC s.xChunks r + s.xPad = T
  /-- The `y` side's check. -/
  y : MAC.sharedWitnessMAC s.yChunks r + s.yPad = T

end MacSides

namespace MacKeyForm

variable {K : Type} [Field K]

/-- **The weights of a MAC over `k` chunks** at the key coordinates `κ` of the form: the ladder
`κ₀^(c+1)` of the one coordinate for `powers` (`MAC.ladder`), the `k` coordinates for
`independent`. -/
@[expose] def keyVec : (F : MacKeyForm) → (k : ℕ) → (Fin (F.keySize k) → K) → Fin k → K
  | .powers, k, κ => MAC.ladder k (κ ⟨0, Nat.one_pos⟩)
  | .independent, _, κ => κ

/-- **The bad event of a key form** at the sides `s` and the key coordinates `κ`: the one
coordinate a root of the binding polynomial for `powers` (`MAC.bindingEvent`), the coordinates a
zero of the affine form for `independent` (`MAC.IndependentBad`). -/
@[expose] def Bad : (F : MacKeyForm) → {k : ℕ} → MacSides K k → (Fin (F.keySize k) → K) → Prop
  | .powers, _, s, κ =>
      (MAC.bindingEvent s.xChunks s.yChunks s.xPad s.yPad).BadAt (κ ⟨0, Nat.one_pos⟩)
  | .independent, _, s, κ => MAC.IndependentBad s.xChunks s.yChunks s.xPad s.yPad κ

@[simp] theorem numerator_powers (k : ℕ) : MacKeyForm.powers.numerator k = k := rfl

@[simp] theorem numerator_independent (k : ℕ) : MacKeyForm.independent.numerator k = 1 := rfl

/-- **Checks that give one target agree, or the key is bad**, at every key form: both sides'
checks at the form's weights give agreeing sides or the form's bad event (`MAC.binding`,
`MAC.binding_independent`). -/
theorem binding (F : MacKeyForm) {k : ℕ} {s : MacSides K k} {κ : Fin (F.keySize k) → K} {T : K}
    (h : s.CheckAt (F.keyVec k κ) T) : s.Agree ∨ F.Bad s κ := by
  cases F with
  | powers =>
    rcases MAC.binding (h.x.trans h.y.symm) with ⟨hc, hp⟩ | hb
    · exact Or.inl ⟨hc, hp⟩
    · exact Or.inr hb
  | independent =>
    rcases MAC.binding_independent (h.x.trans h.y.symm) with ⟨hc, hp⟩ | hb
    · exact Or.inl ⟨hc, hp⟩
    · exact Or.inr hb

/-- **A bad key has probability at most the key form's numerator over the field** (paper lemma
on the MAC, part 2, at every key form): `k/|K|` at power keys (`MAC.bindingEvent` has degree at
most `k`), `1/|K|` at independent keys (`MAC.probUniform_independentBad_le`). -/
@[headline]
theorem probUniform_bad_le (F : MacKeyForm) [Fintype K] [DecidableEq K] {k : ℕ}
    (s : MacSides K k) :
    Pr[κ ← (Fin (F.keySize k) → K) : F.Bad s κ] ≤
      ((F.numerator k / Fintype.card K : ℝ≥0) : ℝ≥0∞) := by
  classical
  cases F with
  | powers =>
    set ev := MAC.bindingEvent s.xChunks s.yChunks s.xPad s.yPad
    have hcard : (Finset.univ.filter fun κ : Fin 1 → K => ev.BadAt (κ ⟨0, Nat.one_pos⟩)).card =
        (Finset.univ.filter ev.BadAt).card :=
      Finset.card_bij (fun κ _ => κ ⟨0, Nat.one_pos⟩) (fun κ hκ => by simpa using hκ)
        (fun a _ b _ hab => funext fun i => by rwa [Subsingleton.elim i ⟨0, Nat.one_pos⟩])
        (fun x hx => ⟨fun _ => x, by simpa using hx, rfl⟩)
    change Pr[κ ← (Fin 1 → K) : ev.BadAt (κ ⟨0, Nat.one_pos⟩)] ≤
      ((ev.deg / Fintype.card K : ℝ≥0) : ℝ≥0∞)
    rw [← card_le_iff_probUniform_le, hcard]
    simpa using ev.card_filter_badAt_le
  | independent =>
    rw [numerator_independent, Nat.cast_one]
    exact MAC.probUniform_independentBad_le (K := K) s.xChunks s.yChunks s.xPad s.yPad

end MacKeyForm

end GordieHowe
