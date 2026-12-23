-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Configuration.ZKBits
public import GordieHowe.Applications.Configuration.Sealed

@[expose] public section

/-!
# The knowledge-soundness figures of a configuration under spBCS

The paper's bit security of an error bound `err(t)` against adversaries with `t` hash queries is
`λ(err) = min over t ≥ 1 of log₂ (t / min(1, err(t)))` (`sec:eval-params`), so `λ(err) ≥ λ` holds
exactly when `min(1, err(t)) ≤ t · 2^-λ` for every `t ≥ 1`. The extraction errors of a
configuration are `extractionErrorROM C t` (at most `knowledgeErrorROMAtFigures (t + kq)`,
`extractionErrorROM_le_atFigures`) and `extractionErrorQROM C t` (at most
`knowledgeErrorQROMAtFigures (t + kq)`, `extractionErrorQROM_le_atFigures`), the errors of
`knowledge_soundness_rom_at`, `soundness_rom_at`, `knowledge_soundness_qrom_at` and
`soundness_qrom_at` against `t`-query adversaries (the first at most the paper's `errks^C(t)`, the
second at most the paper's `errks(t)`, both charging the verifier's `kq` queries with the
adversary's).
This module bounds them in that form:

* `GordieHowe.Configuration.knowledgeBudgetROM`,
  `GordieHowe.Configuration.knowledgeBudgetQROM`: the per-query budgets of the errors below a
  query count `U` at least `2^λ`, at a bound `m` on the domains;
* `GordieHowe.Configuration.SoundnessBits.knowledgeErrorROM_le_bits`,
  `GordieHowe.Configuration.SoundnessBits.knowledgeErrorQROM_le_bits`: if `2^λ ≤ U` and the budget
  at `U` is at most `2^-λ`, then the extraction errors `extractionErrorROM C` (when the proof
  system's IOP has at most `m` domains) and `extractionErrorQROM C` (when the configuration bounds
  the domains by `m`, through `extractionErrorQROMAtFigures_le_bits`) have bit security at least
  `λ`
  (`GordieHowe.Configuration.BitSecurityAtLeast`: `min(1, err t) ≤ t · 2^-λ` for every `t ≥ 1`).
  Above `2^λ` queries the bound `t · 2^-λ` exceeds `1`; below, the error divided by `t` is at most
  the budget;
* `GordieHowe.Configuration.knowledgeBudgetROM_le_two_rpow`,
  `GordieHowe.Configuration.knowledgeBudgetQROM_le_two_rpow`: the budget below `2^s` from its
  value at the figures (`ReadsFigures`, and for the classical budget the configuration's `errorSum`)
  bounded by a dyadic ratio `M / 2^E`;
* at a sealed configuration, the classical extraction error is `Sealed.extractionErrorROM C t`
  and the classical simulation-extraction error at the figures
  `Sealed.simExtractionErrorROMAtFigures tq Q`, both the sealed error
  `knowledgeErrorROMSealed`, at `kq` and `kq + 1` verifier queries:
  `GordieHowe.Configuration.sealedKnowledgeBudgetROM`, its per-query budget below `U` queries;
  `GordieHowe.Configuration.SoundnessBits.knowledgeErrorROMSealed_le_bits`,
  `GordieHowe.Configuration.SoundnessBits.sealedExtractionErrorROM_le_bits` and
  `GordieHowe.Configuration.SoundnessBits.sealedSimExtractionErrorROMAtFigures_le_bits`, their bit
  security from the budget; `GordieHowe.Configuration.sealedKnowledgeBudgetROM_le_two_rpow`, the
  budget at the figures.
* `GordieHowe.Configuration.SoundnessBits.simExtractionErrorQROMAtFigures_le_bits`: the QROM
  simulation-extraction error at the figures without proof queries,
  `simExtractionErrorQROMAtFigures t 0`, is at most `knowledgeErrorQROMAtFigures (t + kq)`
  (`GordieHowe.Configuration.Common.simExtractionErrorQROMAtFigures_zero_le`), so it has the same
  bit security from the same budget.
-/

namespace GordieHowe.Configuration

open GordieHowe.SPBCS GordieHowe.QROM
open scoped NNReal ENNReal

/-- **Bit security at least `lam`** (paper `sec:eval-params`): for every `t ≥ 1` hash queries,
`min(1, err t) ≤ t · 2^-lam`, that is, the paper's `λ(err) = min over t ≥ 1 of
log₂ (t / min(1, err t))` is at least `lam`. -/
def BitSecurityAtLeast (err : ℕ → ℝ≥0∞) (lam : ℝ) : Prop :=
  ∀ t, 1 ≤ t → (min 1 (err t)).toReal ≤ t * 2 ^ (-lam)

/-- **Bit security is inherited by a smaller error.** -/
theorem BitSecurityAtLeast.mono {err err' : ℕ → ℝ≥0∞} {lam : ℝ} (h : BitSecurityAtLeast err' lam)
    (hle : ∀ t, err t ≤ err' t) : BitSecurityAtLeast err lam := fun t ht =>
  (ENNReal.toReal_mono (min_le_left _ _ |>.trans_lt ENNReal.one_lt_top).ne
    (min_le_min le_rfl (hle t))).trans (h t ht)

/-- **Bit security at least `lam'` is bit security at least any smaller `lam`.** -/
theorem BitSecurityAtLeast.mono_figure {err : ℕ → ℝ≥0∞} {lam lam' : ℝ}
    (h : BitSecurityAtLeast err lam') (hl : lam ≤ lam') : BitSecurityAtLeast err lam :=
  fun t ht => (h t ht).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hl)) (Nat.cast_nonneg t))

section

variable (R : Configuration)

/-- **The classical knowledge budget below `U` queries**, at a bound `m` on the
domains: `(2 · errorMax + errorSum)/2^errorExp + (1 + kq)(max 2 m + 1)(U + kq)/2^(8k)`. For
`1 ≤ t ≤ U`, `extractionErrorROM C t ≤ t ·` this budget when the proof system's IOP has at
most `m` domains (`knowledgeErrorROM_le_bits`). -/
noncomputable def knowledgeBudgetROM (U m : ℕ) : ℝ :=
  (2 * (R.errorMax : ℝ) + R.errorSum) / 2 ^ R.errorExp +
    (1 + R.kq) * ((max 2 m + 1) * (U + R.kq)) / 2 ^ (8 * R.k)

/-- **The sealed classical knowledge budget below `U` queries**, at a bound `m` on the domains
and `kq` verifier queries: `errorMax/2^errorExp + ((max 2 m + 1)(U + 2 kq + kq²) + 2 kq)/2^(8k + 1)`.
For `1 ≤ t ≤ U`, `knowledgeErrorROMSealed k t kq m (errorMax/2^errorExp) ≤ t ·` this budget
(`knowledgeErrorROMSealed_le_bits`): `2 C(t + kq, 2) ≤ (t + kq)² ≤ t (U + 2 kq + kq²)` and
`kq ≤ t kq`. The sealed extraction error is at `kq` (`sealedExtractionErrorROM_le_bits`), the
sealed simulation-extraction error at `kq + 1` (`sealedSimExtractionErrorROMAtFigures_le_bits`). -/
noncomputable def sealedKnowledgeBudgetROM (U m kq : ℕ) : ℝ :=
  (R.errorMax : ℝ) / 2 ^ R.errorExp +
    ((max 2 m + 1) * (U + 2 * kq + kq ^ 2) + 2 * kq) / 2 ^ (8 * R.k + 1)

/-- **The quantum knowledge budget below `U` queries**, at a bound `m` on the domains:
`2^9/2^(4k) + 6 (U + 2 kq + kq²) (errorMax/2^errorExp + (max 2 m + 1)(U + kq)/2^(8k))`. For
`1 ≤ t ≤ U`, `knowledgeErrorQROMAtFigures (t + kq) ≤ t ·` this budget when the configuration bounds
the domains by `m` (`extractionErrorQROMAtFigures_le_bits`). -/
noncomputable def knowledgeBudgetQROM (U m : ℕ) : ℝ :=
  2 ^ 9 / 2 ^ (4 * R.k) + 6 * (U + 2 * R.kq + R.kq ^ 2) *
    ((R.errorMax : ℝ) / 2 ^ R.errorExp + ((max 2 m + 1 : ℕ) : ℝ) * (U + R.kq) / 2 ^ (8 * R.k))

end

namespace Common

variable (R : Configuration) (F : R.GrantedFacts)

/-- **The quantum knowledge error at the figures as a real number**:
`2^9/2^(4k) + 6 T² (errorMax/2^errorExp + (max 2 domains + 1) T/2^(8k))`. -/
theorem knowledgeErrorQROMAtFigures_toReal (T : ℕ) :
    (knowledgeErrorQROMAtFigures R F T).toReal =
      2 ^ 9 / 2 ^ (4 * R.k) + 6 * (T : ℝ) ^ 2 *
        ((R.errorMax : ℝ) / 2 ^ R.errorExp + ((max 2 R.domains + 1) * T : ℕ) / 2 ^ (8 * R.k)) := by
  have h1 : (2 : ℝ≥0∞) ^ 9 / 2 ^ (4 * R.k) ≠ ⊤ :=
    ENNReal.div_ne_top (by simp) (by positivity)
  have h2 : (((R.errorMax : ℝ≥0) / 2 ^ R.errorExp : ℝ≥0) : ℝ≥0∞) +
      (((max 2 R.domains + 1) * T : ℕ) : ℝ≥0∞) / 2 ^ (8 * R.k) ≠ ⊤ :=
    ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top,
      ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)⟩
  rw [knowledgeErrorQROMAtFigures, ENNReal.toReal_add h1
      (ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) h2),
    ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_add ENNReal.coe_ne_top
      (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)),
    ENNReal.toReal_div, ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.toReal_natCast,
    ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast,
    ENNReal.toReal_ofNat, ENNReal.toReal_ofNat, NNReal.coe_div, NNReal.coe_pow,
    NNReal.coe_natCast, NNReal.coe_ofNat]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_ofNat]

/-- The quantum knowledge error at the figures is finite. -/
theorem knowledgeErrorQROMAtFigures_ne_top (T : ℕ) : knowledgeErrorQROMAtFigures R F T ≠ ⊤ :=
  ENNReal.add_ne_top.2 ⟨ENNReal.div_ne_top (by simp) (by positivity),
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (by simp) (by simp))
      (ENNReal.add_ne_top.2 ⟨ENNReal.coe_ne_top,
        ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by positivity)⟩)⟩

/-- **The QROM simulation-extraction error at the figures without proof queries is at most the
quantum knowledge error at the figures at `t + kq` queries**: at `Q = 0` both have `t + kq`
queries in all, and `2 √(kq/2^(8k)) ≤ 2^9/2^(4k)` since `kq ≤ 2^16` (`GrantedFacts.kq_le`). -/
theorem simExtractionErrorQROMAtFigures_zero_le (t : ℕ) :
    simExtractionErrorQROMAtFigures R F t 0 ≤ knowledgeErrorQROMAtFigures R F (t + R.kq) := by
  simp only [simExtractionErrorQROMAtFigures, knowledgeErrorQROMAtFigures, zero_mul, add_zero]
  refine add_le_add ?_ le_rfl
  have hsq : ((R.kq : ℕ) : ℝ≥0∞) / 2 ^ (8 * R.k) ≤ (2 ^ 8 / 2 ^ (4 * R.k)) ^ 2 := by
    calc ((R.kq : ℕ) : ℝ≥0∞) / 2 ^ (8 * R.k)
        ≤ 2 ^ 16 / 2 ^ (8 * R.k) := ENNReal.div_le_div_right (by exact_mod_cast F.kq_le) _
      _ = (2 ^ 8 / 2 ^ (4 * R.k)) ^ 2 := by
          rw [div_eq_mul_inv, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← pow_mul, ← pow_mul]
          congr 3
          ring
  calc 2 * esqrt (((R.kq : ℕ) : ℝ≥0∞) / 2 ^ (8 * R.k))
      ≤ 2 * (2 ^ 8 / 2 ^ (4 * R.k)) := by
        gcongr
        exact esqrt_le_of_le_sq hsq
    _ = 2 ^ 9 / 2 ^ (4 * R.k) := by
        rw [← mul_div_assoc, ← pow_succ']

end Common

namespace SoundnessBits

open Common

variable (R : Configuration) (F : R.GrantedFacts)

/-- **Below `2^λ` queries**: if `1 ≤ t`, `t · 2^-λ < 1` and `2^λ ≤ U`, then `t ≤ U`. -/
theorem le_of_mul_two_rpow_lt {lam : ℝ} {U t : ℕ} (hU : (2 : ℝ) ^ lam ≤ U)
    (h : (t : ℝ) * 2 ^ (-lam) < 1) : (t : ℝ) ≤ U := by
  have h2 : (t : ℝ) * 2 ^ (-lam) * 2 ^ lam = t := by
    rw [mul_assoc, ← Real.rpow_add zero_lt_two, neg_add_cancel, Real.rpow_zero, mul_one]
  have h3 : (t : ℝ) < 2 ^ lam := by
    have := mul_lt_mul_of_pos_right h (by positivity : (0 : ℝ) < 2 ^ lam)
    rwa [h2, one_mul] at this
  exact h3.le.trans hU

/-- **The bit security of knowledge soundness in the ROM** (the errors of
`knowledge_soundness_rom_at` and `soundness_rom_at`): if the proof system's IOP has at most `m`
domains, `λ · 100 = e`, `2^e ≤ U^100` and the budget at `U` and `m` is at most `2^-λ`, then
for every `t ≥ 1` hash queries, `min(1, extractionErrorROM C t) ≤ t · 2^-λ`: below `2^λ`
queries, `t · errorMax + errorSum + errorMax ≤ t (2 · errorMax + errorSum)` and
`(t + kq)² ≤ t (1 + kq)(U + kq)`. -/
theorem knowledgeErrorROM_le_bits (C : R.ProofSystem) {U e m : ℕ} {lam : ℝ}
    (hm : (R.iop C).m ≤ m) (hs : lam * 100 = e) (hU : 2 ^ e ≤ U ^ 100)
    (hB : R.knowledgeBudgetROM U m ≤ 2 ^ (-lam)) :
    BitSecurityAtLeast (extractionErrorROM R F C) lam := by
  intro t ht
  have hmono : extractionErrorROM R F C t ≤ SPBCS.knowledgeErrorROMTyped R.k t R.kq m
      ((R.errorMax : ℝ≥0) / 2 ^ R.errorExp) ((R.errorSum : ℝ≥0) / 2 ^ R.errorExp) :=
    knowledgeErrorROMTyped_mono hm le_rfl le_rfl
  have hfin := knowledgeErrorROMTyped_ne_top R.k t R.kq m
    ((R.errorMax : ℝ≥0) / 2 ^ R.errorExp) ((R.errorSum : ℝ≥0) / 2 ^ R.errorExp)
  rcases le_or_gt 1 ((t : ℝ) * 2 ^ (-lam)) with h1 | h1
  · exact (ENNReal.toReal_mono ENNReal.one_ne_top (min_le_left _ _)).trans (by simpa using h1)
  have htU := le_of_mul_two_rpow_lt (two_rpow_le_of_le_pow (by norm_num) (by exact_mod_cast hs)
    hU) h1
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  refine (ENNReal.toReal_mono (ne_top_of_le_ne_top hfin hmono) (min_le_right _ _)).trans ?_
  refine (ENNReal.toReal_mono hfin hmono).trans ?_
  rw [knowledgeErrorROMTyped_toReal]
  have hK : (0 : ℝ) ≤ R.kq := Nat.cast_nonneg _
  set a : ℝ := (R.errorMax : ℝ) / 2 ^ R.errorExp with ha
  set s : ℝ := (R.errorSum : ℝ) / 2 ^ R.errorExp with hs'
  have ha0 : 0 ≤ a := by positivity
  have hs0 : 0 ≤ s := by positivity
  have hround :
      (t : ℝ) * a + s + a ≤ t * ((2 * (R.errorMax : ℝ) + R.errorSum) / 2 ^ R.errorExp) := by
    have : (2 * (R.errorMax : ℝ) + R.errorSum) / 2 ^ R.errorExp = 2 * a + s := by
      rw [ha, hs']; ring
    rw [this]
    nlinarith
  have hc0 : (0 : ℝ) ≤ (max 2 m + 1 : ℕ) := Nat.cast_nonneg _
  have hcoll : ((t + R.kq : ℕ) : ℝ) * ((((max 2 m + 1) * (t + R.kq) : ℕ) : ℝ) / 2 ^ (8 * R.k)) ≤
      t * ((1 + R.kq) * ((max 2 m + 1) * (U + R.kq)) / 2 ^ (8 * R.k)) := by
    push_cast
    rw [← mul_div_assoc, ← mul_div_assoc]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have h1' : ((t : ℝ) + R.kq) ≤ t * (1 + R.kq) := by nlinarith
    have h2' : ((t : ℝ) + R.kq) ≤ U + R.kq := by linarith
    calc ((t : ℝ) + R.kq) * ((max 2 (m : ℝ) + 1) * (t + R.kq))
        = (max 2 (m : ℝ) + 1) * ((t + R.kq) * (t + R.kq)) := by ring
      _ ≤ (max 2 (m : ℝ) + 1) * ((t * (1 + R.kq)) * (U + R.kq)) := by gcongr
      _ = t * ((1 + R.kq) * ((max 2 (m : ℝ) + 1) * (U + R.kq))) := by ring
  calc (t : ℝ) * (((R.errorMax : ℝ≥0) / 2 ^ R.errorExp : ℝ≥0) : ℝ) +
        (((R.errorSum : ℝ≥0) / 2 ^ R.errorExp : ℝ≥0) : ℝ) +
        (((R.errorMax : ℝ≥0) / 2 ^ R.errorExp : ℝ≥0) : ℝ) +
        ((t + R.kq : ℕ) : ℝ) * ((((max 2 m + 1) * (t + R.kq) : ℕ) : ℝ) / 2 ^ (8 * R.k))
      = (t * a + s + a) + ((t + R.kq : ℕ) : ℝ) *
          ((((max 2 m + 1) * (t + R.kq) : ℕ) : ℝ) / 2 ^ (8 * R.k)) := by
        simp [ha, hs']
    _ ≤ t * ((2 * (R.errorMax : ℝ) + R.errorSum) / 2 ^ R.errorExp) +
          t * ((1 + R.kq) * ((max 2 m + 1) * (U + R.kq)) / 2 ^ (8 * R.k)) :=
        add_le_add hround hcoll
    _ = t * R.knowledgeBudgetROM U m := by rw [knowledgeBudgetROM]; ring
    _ ≤ t * 2 ^ (-lam) := mul_le_mul_of_nonneg_left hB (by positivity)

/-- **The bit security of the sealed knowledge error at `kq` verifier queries**: if
`λ · 100 = e`, `2^e ≤ U^100` and the sealed budget at `U`, `m` and `kq` is at most `2^-λ`, then for
every `t ≥ 1` hash queries, `min(1, knowledgeErrorROMSealed k t kq m (errorMax/2^errorExp)) ≤
t · 2^-λ`: below `2^λ` queries, `2 C(t + kq, 2) ≤ t (U + 2 kq + kq²)` and `kq ≤ t kq`. -/
theorem knowledgeErrorROMSealed_le_bits {U e m kq : ℕ} {lam : ℝ} (hs : lam * 100 = e)
    (hU : 2 ^ e ≤ U ^ 100) (hB : R.sealedKnowledgeBudgetROM U m kq ≤ 2 ^ (-lam)) :
    BitSecurityAtLeast
      (fun t => knowledgeErrorROMSealed R.k t kq m ((R.errorMax : ℝ≥0) / 2 ^ R.errorExp)) lam := by
  intro t ht
  have hfin := knowledgeErrorROMSealed_ne_top R.k t kq m ((R.errorMax : ℝ≥0) / 2 ^ R.errorExp)
  rcases le_or_gt 1 ((t : ℝ) * 2 ^ (-lam)) with h1 | h1
  · exact (ENNReal.toReal_mono ENNReal.one_ne_top (min_le_left _ _)).trans (by simpa using h1)
  have htU := le_of_mul_two_rpow_lt (two_rpow_le_of_le_pow (by norm_num) (by exact_mod_cast hs)
    hU) h1
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  refine (ENNReal.toReal_mono hfin (min_le_right _ _)).trans ?_
  rw [knowledgeErrorROMSealed_toReal, Nat.cast_mul]
  have hK : (0 : ℝ) ≤ kq := Nat.cast_nonneg _
  have hP : (0 : ℝ) < 2 ^ (8 * R.k) := by positivity
  have hD : (0 : ℝ) ≤ ((max 2 m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hc : (2 : ℝ) * ((t + kq).choose 2 : ℕ) ≤ t * (U + 2 * kq + kq ^ 2) := by
    have h2 : 2 * (t + kq).choose 2 ≤ (t + kq) * (t + kq) := by
      rw [Nat.choose_two_right]
      exact (Nat.mul_div_le _ 2).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
    have h2' : (2 : ℝ) * ((t + kq).choose 2 : ℕ) ≤ ((t : ℝ) + kq) * (t + kq) := by
      exact_mod_cast h2
    nlinarith [mul_le_mul_of_nonneg_left htU (by positivity : (0 : ℝ) ≤ t),
      mul_le_mul_of_nonneg_right ht1 (sq_nonneg (kq : ℝ))]
  have hcoll : (((max 2 m + 1 : ℕ) : ℝ) * ((t + kq).choose 2 : ℕ)) / 2 ^ (8 * R.k) +
      (kq : ℝ) / 2 ^ (8 * R.k) ≤
        t * ((((max 2 m + 1 : ℕ) : ℝ) * (U + 2 * kq + kq ^ 2) + 2 * kq) /
          2 ^ (8 * R.k + 1)) := by
    rw [← add_div, pow_succ, ← mul_div_assoc, div_le_div_iff₀ hP (by positivity)]
    have h1' := mul_le_mul_of_nonneg_left hc hD
    have h2' : (kq : ℝ) ≤ t * kq := le_mul_of_one_le_left hK ht1
    have key : (((max 2 m + 1 : ℕ) : ℝ) * ((t + kq).choose 2 : ℕ) + kq) * 2 ≤
        t * (((max 2 m + 1 : ℕ) : ℝ) * (U + 2 * kq + kq ^ 2) + 2 * kq) := by
      linarith
    calc _ = (2 : ℝ) ^ (8 * R.k) * ((((max 2 m + 1 : ℕ) : ℝ) * ((t + kq).choose 2 : ℕ) +
          kq) * 2) := by ring
      _ ≤ (2 : ℝ) ^ (8 * R.k) *
          (t * (((max 2 m + 1 : ℕ) : ℝ) * (U + 2 * kq + kq ^ 2) + 2 * kq)) :=
        mul_le_mul_of_nonneg_left key hP.le
      _ = _ := by ring
  have hcoe : (((R.errorMax : ℝ≥0) / 2 ^ R.errorExp : ℝ≥0) : ℝ) =
      (R.errorMax : ℝ) / 2 ^ R.errorExp := by simp
  rw [hcoe, add_assoc]
  calc (t : ℝ) * ((R.errorMax : ℝ) / 2 ^ R.errorExp) +
        ((((max 2 m + 1 : ℕ) : ℝ) * ((t + kq).choose 2 : ℕ)) / 2 ^ (8 * R.k) +
          (kq : ℝ) / 2 ^ (8 * R.k))
      ≤ t * ((R.errorMax : ℝ) / 2 ^ R.errorExp) +
          t * ((((max 2 m + 1 : ℕ) : ℝ) * (U + 2 * kq + kq ^ 2) + 2 * kq) /
            2 ^ (8 * R.k + 1)) := add_le_add le_rfl hcoll
    _ = t * R.sealedKnowledgeBudgetROM U m kq := by
        rw [sealedKnowledgeBudgetROM]
        push_cast
        ring
    _ ≤ t * 2 ^ (-lam) := mul_le_mul_of_nonneg_left hB (by positivity)

/-- **The bit security of knowledge soundness of a sealed argument in the ROM** (the errors of
`knowledge_soundness_rom_at` and `soundness_rom_at` at the sealed argument): if the proof system's
IOP has at most `m` domains, `λ · 100 = e`, `2^e ≤ U^100` and the sealed budget at `U`, `m` and
`kq` is at most `2^-λ`, then for every `t ≥ 1` hash queries,
`min(1, Sealed.extractionErrorROM C t) ≤ t · 2^-λ` (`knowledgeErrorROMSealed_le_bits`). -/
theorem sealedExtractionErrorROM_le_bits (C : R.ProofSystem) {U e m : ℕ} {lam : ℝ}
    (hm : (R.iop C).m ≤ m) (hs : lam * 100 = e) (hU : 2 ^ e ≤ U ^ 100)
    (hB : R.sealedKnowledgeBudgetROM U m R.kq ≤ 2 ^ (-lam)) :
    BitSecurityAtLeast (Sealed.extractionErrorROM R C) lam :=
  (knowledgeErrorROMSealed_le_bits R hs hU hB).mono fun _ => knowledgeErrorROMSealed_mono hm le_rfl

/-- **The bit security of weak online simulation extractability of a sealed argument in the ROM
at the configuration's figures** (the error of `weak_online_simulation_extractability_rom_at_figures`
at the sealed argument, `Sealed.simExtractionErrorROMAtFigures tq Q`, which reads only
`t = tq + Q q̄`, `q̄ = simQueriesBound`; it is stated at `Q = 0`, `t = tq`): if the configuration
bounds the domains by `m` (`hm`), `λ · 100 = e`, `2^e ≤ U^100` and the sealed budget at `U`, `m`
and `kq + 1` is at most `2^-λ`, then for every `t ≥ 1` hash queries,
`min(1, Sealed.simExtractionErrorROMAtFigures t 0) ≤ t · 2^-λ`
(`knowledgeErrorROMSealed_le_bits`). -/
theorem sealedSimExtractionErrorROMAtFigures_le_bits {U e m : ℕ} {lam : ℝ} (hm : R.domains ≤ m)
    (hs : lam * 100 = e) (hU : 2 ^ e ≤ U ^ 100)
    (hB : R.sealedKnowledgeBudgetROM U m (R.kq + 1) ≤ 2 ^ (-lam)) :
    BitSecurityAtLeast (fun t => Sealed.simExtractionErrorROMAtFigures R F t 0) lam :=
  (knowledgeErrorROMSealed_le_bits R hs hU hB).mono fun t => by
    simp only [Sealed.simExtractionErrorROMAtFigures, zero_mul, add_zero]
    exact knowledgeErrorROMSealed_mono hm le_rfl

/-- **The bit security of the paper's quantum extraction error**: if the configuration bounds the
domains by `m` (`hm`), `λ · 100 = e`, `2^e ≤ U^100` and the quantum budget at `U` and `m` is at
most `2^-λ`, then for every `t ≥ 1` hash queries,
`min(1, knowledgeErrorQROMAtFigures (t + kq)) ≤ t · 2^-λ`: the paper's `λ(errks)` is at least
`λ`. -/
theorem extractionErrorQROMAtFigures_le_bits {U e m : ℕ} {lam : ℝ} (hm : R.domains ≤ m)
    (hs : lam * 100 = e) (hU : 2 ^ e ≤ U ^ 100) (hB : R.knowledgeBudgetQROM U m ≤ 2 ^ (-lam)) :
    BitSecurityAtLeast (extractionErrorQROMAtFigures R F) lam := by
  intro t ht
  show (min 1 (knowledgeErrorQROMAtFigures R F (t + R.kq))).toReal ≤ t * 2 ^ (-lam)
  rw [ENNReal.toReal_min ENNReal.one_ne_top (knowledgeErrorQROMAtFigures_ne_top R F _),
    ENNReal.toReal_one, knowledgeErrorQROMAtFigures_toReal]
  rcases le_or_gt 1 ((t : ℝ) * 2 ^ (-lam)) with h1 | h1
  · exact (min_le_left _ _).trans h1
  refine (min_le_right _ _).trans ?_
  have htU := le_of_mul_two_rpow_lt (two_rpow_le_of_le_pow (by norm_num) (by exact_mod_cast hs)
    hU) h1
  have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hK : (0 : ℝ) ≤ R.kq := Nat.cast_nonneg _
  have hc : ((max 2 R.domains + 1 : ℕ) : ℝ) ≤ ((max 2 m + 1 : ℕ) : ℝ) := by
    have : max 2 R.domains + 1 ≤ max 2 m + 1 := by omega
    exact_mod_cast this
  have hi : (R.errorMax : ℝ) / 2 ^ R.errorExp +
      (((max 2 R.domains + 1) * (t + R.kq) : ℕ) : ℝ) / 2 ^ (8 * R.k) ≤
      (R.errorMax : ℝ) / 2 ^ R.errorExp + ((max 2 m + 1 : ℕ) : ℝ) * (U + R.kq) / 2 ^ (8 * R.k) := by
    rw [Nat.cast_mul]
    gcongr
    push_cast
    linarith
  have hi0 : (0 : ℝ) ≤ (R.errorMax : ℝ) / 2 ^ R.errorExp +
      (((max 2 R.domains + 1) * (t + R.kq) : ℕ) : ℝ) / 2 ^ (8 * R.k) := by positivity
  have hT : ((t + R.kq : ℕ) : ℝ) ^ 2 ≤ t * (U + 2 * R.kq + R.kq ^ 2) := by
    push_cast
    nlinarith
  have hA : (2 : ℝ) ^ 9 / 2 ^ (4 * R.k) ≤ t * (2 ^ 9 / 2 ^ (4 * R.k)) :=
    le_mul_of_one_le_left (by positivity) ht1
  calc (2 : ℝ) ^ 9 / 2 ^ (4 * R.k) + 6 * ((t + R.kq : ℕ) : ℝ) ^ 2 *
        ((R.errorMax : ℝ) / 2 ^ R.errorExp +
          (((max 2 R.domains + 1) * (t + R.kq) : ℕ) : ℝ) / 2 ^ (8 * R.k))
      ≤ t * (2 ^ 9 / 2 ^ (4 * R.k)) + 6 * (t * (U + 2 * R.kq + R.kq ^ 2)) *
        ((R.errorMax : ℝ) / 2 ^ R.errorExp +
          ((max 2 m + 1 : ℕ) : ℝ) * (U + R.kq) / 2 ^ (8 * R.k)) := by
        gcongr
    _ = t * R.knowledgeBudgetQROM U m := by
        rw [knowledgeBudgetQROM]
        ring
    _ ≤ t * 2 ^ (-lam) := mul_le_mul_of_nonneg_left hB (by positivity)

/-- **The bit security of knowledge soundness in the QROM** (the errors of
`knowledge_soundness_qrom_at` and `soundness_qrom_at`): under the hypotheses of
`extractionErrorQROMAtFigures_le_bits`, the extraction error `extractionErrorQROM C` of the proof
system `C`, at most the paper's `errks(t)` (`extractionErrorQROM_le_atFigures`), has bit security
at least `λ`. -/
theorem knowledgeErrorQROM_le_bits (C : R.ProofSystem) {U e m : ℕ} {lam : ℝ}
    (hm : R.domains ≤ m) (hs : lam * 100 = e) (hU : 2 ^ e ≤ U ^ 100)
    (hB : R.knowledgeBudgetQROM U m ≤ 2 ^ (-lam)) :
    BitSecurityAtLeast (extractionErrorQROM R F C) lam :=
  (extractionErrorQROMAtFigures_le_bits R F hm hs hU hB).mono
    (extractionErrorQROM_le_atFigures R F C)

/-- **The bit security of weak online simulation extractability in the QROM at the
configuration's figures** (the error of `weak_online_simulation_extractability_qrom_at_figures`,
`simExtractionErrorQROMAtFigures tq Q`, stated at `Q = 0`, `t = tq`): under the hypotheses of
`extractionErrorQROMAtFigures_le_bits`, for every `t ≥ 1` hash queries,
`min(1, simExtractionErrorQROMAtFigures t 0) ≤ t · 2^-λ`
(`simExtractionErrorQROMAtFigures_zero_le`). -/
theorem simExtractionErrorQROMAtFigures_le_bits {U e m : ℕ} {lam : ℝ} (hm : R.domains ≤ m)
    (hs : lam * 100 = e) (hU : 2 ^ e ≤ U ^ 100) (hB : R.knowledgeBudgetQROM U m ≤ 2 ^ (-lam)) :
    BitSecurityAtLeast (fun t => simExtractionErrorQROMAtFigures R F t 0) lam :=
  (extractionErrorQROMAtFigures_le_bits R F hm hs hU hB).mono
    (simExtractionErrorQROMAtFigures_zero_le R F)

end SoundnessBits

section Numerals

variable {R : Configuration} {kS : ℕ} {f : RealizedProgram.ProgramFigures}

/-- **The classical knowledge budget below a real power of two**, from its value at the
figures `f` (`ReadsFigures`) and the configuration's `errorSum = es`, bounded by a dyadic ratio
`M / 2^E`, with `s · 100 = −e` and `M^100 · 2^e ≤ (2^E)^100` (`real_le_two_rpow_of_le_ratio`). -/
theorem knowledgeBudgetROM_le_two_rpow (hR : R.ReadsFigures kS f) {es : ℕ}
    (hes : R.errorSum = es) {U m M E e : ℕ} {s : ℝ}
    (hs : s * 100 = -(e : ℝ))
    (hx : (2 * (f.errorMax : ℝ) + es) / 2 ^ f.errorExp +
      (1 + f.kq) * ((max 2 m + 1) * (U + f.kq)) / 2 ^ (8 * f.k) ≤ M / 2 ^ E)
    (h : M ^ 100 * 2 ^ e ≤ (2 ^ E) ^ 100) : R.knowledgeBudgetROM U m ≤ 2 ^ s := by
  refine real_le_two_rpow_of_le_ratio (n := 100) (by norm_num) (by exact_mod_cast hs) ?_ h
  rw [knowledgeBudgetROM, hR.kq_eq, hR.errorMax_eq, hR.errorExp_eq, hR.k_eq, hes]
  exact hx

/-- **The sealed classical knowledge budget below a real power of two**, from its value at the
figures `f` (`ReadsFigures`) bounded by a dyadic ratio `M / 2^E`, with `s · 100 = −e` and
`M^100 · 2^e ≤ (2^E)^100` (`real_le_two_rpow_of_le_ratio`). -/
theorem sealedKnowledgeBudgetROM_le_two_rpow (hR : R.ReadsFigures kS f) {U m j M E e : ℕ}
    {s : ℝ} (hs : s * 100 = -(e : ℝ))
    (hx : (f.errorMax : ℝ) / 2 ^ f.errorExp +
      ((max 2 m + 1) * (U + 2 * (f.kq + j) + (f.kq + j) ^ 2) + 2 * (f.kq + j)) /
        2 ^ (8 * f.k + 1) ≤ M / 2 ^ E)
    (h : M ^ 100 * 2 ^ e ≤ (2 ^ E) ^ 100) : R.sealedKnowledgeBudgetROM U m (R.kq + j) ≤ 2 ^ s := by
  refine real_le_two_rpow_of_le_ratio (n := 100) (by norm_num) (by exact_mod_cast hs) ?_ h
  rw [sealedKnowledgeBudgetROM, hR.kq_eq, hR.errorMax_eq, hR.errorExp_eq, hR.k_eq]
  exact_mod_cast hx

/-- **The quantum knowledge budget below a real power of two**, from its value at the figures
`f` (`ReadsFigures`) bounded by a dyadic ratio `M / 2^E`, with `s · 100 = −e` and
`M^100 · 2^e ≤ (2^E)^100` (`real_le_two_rpow_of_le_ratio`). -/
theorem knowledgeBudgetQROM_le_two_rpow (hR : R.ReadsFigures kS f) {U m M E e : ℕ} {s : ℝ}
    (hs : s * 100 = -(e : ℝ))
    (hx : 2 ^ 9 / 2 ^ (4 * f.k) + 6 * (U + 2 * f.kq + f.kq ^ 2) *
      ((f.errorMax : ℝ) / 2 ^ f.errorExp + ((max 2 m + 1 : ℕ) : ℝ) * (U + f.kq) / 2 ^ (8 * f.k)) ≤
        M / 2 ^ E)
    (h : M ^ 100 * 2 ^ e ≤ (2 ^ E) ^ 100) : R.knowledgeBudgetQROM U m ≤ 2 ^ s := by
  refine real_le_two_rpow_of_le_ratio (n := 100) (by norm_num) (by exact_mod_cast hs) ?_ h
  rw [knowledgeBudgetQROM, hR.kq_eq, hR.errorMax_eq, hR.errorExp_eq, hR.k_eq]
  exact hx

end Numerals

end GordieHowe.Configuration
