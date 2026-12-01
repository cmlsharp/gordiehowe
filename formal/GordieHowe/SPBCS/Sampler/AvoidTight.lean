-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.Sampler.Avoid

@[expose] public section

/-!
# The reader avoiding a small set, with a tight load

`CReader.avoidTight` is the reader of `CReader.avoid` (the field reader `r` repeated until its
value is outside `U`) with the load `⟨D + 1, b + 1⟩` in place of `⟨D + 2, 2 b⟩`, where `D` and
`b` are `r`'s draws and bytes, under the side condition `2 (D + 1) (2 b + 3) ^ D |U| ≤ |C|`.

The generating-function bound: write `g = geomPgf z b`, `G = geomPgf z (b + 1)` and
`ρ = |U| / |C|`. On `z ^ (b + 1) < 2`, `g ≤ G` and `g ≤ 2 b + 1` (`geomPgf_le_of_pow_succ`);
the retry's generating function is at most `(1 − ρ) g ^ D / (1 − ρ g ^ D)`, and that is at most
`G ^ (D + 1)` when `ρ (G g ^ D − 1) ≤ G − 1`, which follows from
`G g ^ D − 1 ≤ (G − 1) (D + 2) (2 b + 3) ^ D` (`avoidTight_pgf_arith`). The failure probability is
at most `D 2^-t / (1 − ρ) + ρ ^ t ≤ (D + 1) 2^-t` when `ρ ≤ 1 / (2 (D + 1))`.
-/

namespace GordieHowe.SPBCS

/-- **The geometric bound at `b` bytes is at most `2 b + 1`** when `z ^ (b + 1) < 2`: with
`w = z ^ b`, `w z − 1 ≤ (b + 1) w (z − 1)` gives `(b + 1) w ≤ b w z + 1 < 2 b + 1`. -/
theorem geomPgf_le_of_pow_succ {z : ℝ} (hz : 1 ≤ z) {b : ℕ} (hzb : z ^ (b + 1) < 2) :
    geomPgf z b ≤ 2 * b + 1 := by
  have hk := pow_succ_sub_one_le hz b
  have hs : z ^ (b + 1) = z ^ b * z := pow_succ z b
  have hw1 : 1 ≤ z ^ b := one_le_pow₀ hz
  have hwz : z ^ b * z < 2 := hs ▸ hzb
  have hb : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hlin : ((b : ℝ) + 1) * z ^ b ≤ b * (z ^ b * z) + 1 := by
    rw [hs] at hk
    nlinarith
  have hbw : (b : ℝ) * (z ^ b * z) ≤ b * 2 := mul_le_mul_of_nonneg_left hwz.le hb
  have hw : ((b : ℝ) + 1) * z ^ b ≤ 2 * b + 1 := by linarith
  have hw2 : z ^ b < 2 := by nlinarith
  unfold geomPgf
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- **The arithmetic of `avoidTight`'s generating function**: with `1 ≤ g ≤ M`, `g ≤ G`,
`H = g ^ D`, `ρ · 2 (D + 1) M ^ D ≤ 1` and `ρ H < 1`, the bound of `Reader.pgf_retry_le` is at
most `G ^ (D + 1)`. -/
theorem avoidTight_pgf_arith {g G H ρ M : ℝ} {D : ℕ} (hg1 : 1 ≤ g) (hgM : g ≤ M) (hgG : g ≤ G)
    (hH : H = g ^ D) (hρ0 : 0 ≤ ρ) (hρ : ρ * (2 * (D + 1) * M ^ D) ≤ 1) (hρH : ρ * H < 1) :
    (1 - ρ) * H / (1 - ρ * H) ≤ G ^ (D + 1) := by
  have hG1 : 1 ≤ G := hg1.trans hgG
  have hM1 : 1 ≤ M := hg1.trans hgM
  have hH1 : 1 ≤ H := hH ▸ one_le_pow₀ hg1
  have hgMD : g ^ D ≤ M ^ D := pow_le_pow_left₀ (by linarith) hgM D
  have hHM : H ≤ M ^ D := hH ▸ hgMD
  have hHG : H ≤ G ^ D := hH ▸ pow_le_pow_left₀ (by linarith) hgG D
  have hMD : (1 : ℝ) ≤ M ^ D := one_le_pow₀ hM1
  have hpos : 0 < 1 - ρ * H := by linarith
  have hD0 : (0 : ℝ) ≤ (D : ℝ) + 1 := by positivity
  have hHg : H ≤ g ^ (D + 1) := by
    rw [hH]
    exact pow_le_pow_right₀ hg1 (by omega)
  have hk := pow_succ_sub_one_le hg1 D
  have e1 : ((D : ℝ) + 1) * g ^ D ≤ ((D : ℝ) + 1) * M ^ D := mul_le_mul_of_nonneg_left hgMD hD0
  have e2 : ((D : ℝ) + 1) * g ^ D * (g - 1) ≤ ((D : ℝ) + 1) * M ^ D * (G - 1) :=
    mul_le_mul e1 (by linarith) (by linarith) (mul_nonneg hD0 (by linarith))
  have hH1' : H - 1 ≤ ((D : ℝ) + 1) * M ^ D * (G - 1) := by linarith
  have e4 : (G - 1) * H ≤ (G - 1) * M ^ D := mul_le_mul_of_nonneg_left hHM (by linarith)
  have e5 : G * H - 1 ≤ (G - 1) * (((D : ℝ) + 2) * M ^ D) := by
    have h3 : G * H - 1 = (G - 1) * H + (H - 1) := by ring
    have h4 : (G - 1) * (((D : ℝ) + 2) * M ^ D) =
        (G - 1) * M ^ D + ((D : ℝ) + 1) * M ^ D * (G - 1) := by ring
    linarith
  have e6 : ρ * (((D : ℝ) + 2) * M ^ D) ≤ 1 := by
    have h5 : ((D : ℝ) + 2) * M ^ D ≤ 2 * ((D : ℝ) + 1) * M ^ D :=
      mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    have h6 := mul_le_mul_of_nonneg_left h5 hρ0
    linarith
  have key : ρ * (G * H - 1) ≤ G - 1 :=
    calc ρ * (G * H - 1) ≤ ρ * ((G - 1) * (((D : ℝ) + 2) * M ^ D)) :=
          mul_le_mul_of_nonneg_left e5 hρ0
      _ = (G - 1) * (ρ * (((D : ℝ) + 2) * M ^ D)) := by ring
      _ ≤ (G - 1) * 1 := mul_le_mul_of_nonneg_left e6 (by linarith)
      _ = G - 1 := mul_one _
  have hGD : G * H ≤ G ^ (D + 1) := by
    rw [pow_succ, mul_comm (G ^ D) G]
    exact mul_le_mul_of_nonneg_left hHG (by linarith)
  have hkH := mul_le_mul_of_nonneg_left key (by linarith : (0 : ℝ) ≤ H)
  have hmain : (1 - ρ) * H ≤ G * H * (1 - ρ * H) := by
    have h7 : G * H * (1 - ρ * H) - (1 - ρ) * H = H * (G - 1) - H * (ρ * (G * H - 1)) := by ring
    linarith
  rw [div_le_iff₀ hpos]
  calc (1 - ρ) * H ≤ G * H * (1 - ρ * H) := hmain
    _ ≤ G ^ (D + 1) * (1 - ρ * H) := mul_le_mul_of_nonneg_right hGD hpos.le

/-- **The arithmetic of `avoidTight`'s failure bound**: with `0 ≤ ρ`, `ρ · 2 (D + 1) ≤ 1` and
`0 < t`, the bound `D 2^-t / (1 − ρ) + ρ ^ t` of `Reader.pfail_retry_le` is at most
`(D + 1) 2^-t`. -/
theorem avoidTight_pfail_arith {ρ : ℝ} {D t : ℕ} (hρ0 : 0 ≤ ρ) (hρD : ρ * (2 * (D + 1)) ≤ 1)
    (ht : 0 < t) : (D : ℝ) * (1 / 2) ^ t / (1 - ρ) + ρ ^ t ≤ ((D + 1 : ℕ) : ℝ) * (1 / 2) ^ t := by
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
  have hρh : ρ ≤ 1 / 2 := by
    have h2 : ρ * 2 ≤ ρ * (2 * (D + 1)) := mul_le_mul_of_nonneg_left (by linarith) hρ0
    linarith
  have hx : (0 : ℝ) < (1 / 2) ^ t := by positivity
  have hpow : ρ ^ t ≤ 2 * ρ * (1 / 2) ^ t := by
    obtain ⟨s, rfl⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    have hs : ρ ^ s ≤ (1 / 2) ^ s := pow_le_pow_left₀ hρ0 hρh s
    calc ρ ^ (s + 1) = ρ ^ s * ρ := pow_succ ρ s
      _ ≤ (1 / 2) ^ s * ρ := mul_le_mul_of_nonneg_right hs hρ0
      _ = 2 * ρ * (1 / 2) ^ (s + 1) := by ring
  have hE : (D : ℝ) ≤ (D + 1 - 2 * ρ) * (1 - ρ) := by
    rcases Nat.eq_zero_or_pos D with h0 | hD1
    · have h0' : (D : ℝ) = 0 := by exact_mod_cast h0
      rw [h0']
      exact mul_nonneg (by linarith) (by linarith)
    · have h1 : (1 : ℝ) ≤ D := by exact_mod_cast hD1
      have h2 : ρ * (D + 3) ≤ ρ * (2 * (D + 1)) := mul_le_mul_of_nonneg_left (by linarith) hρ0
      have h3 : ((D : ℝ) + 1 - 2 * ρ) * (1 - ρ) = D + (1 - ρ * (D + 3)) + 2 * (ρ * ρ) := by
        ring
      linarith [mul_nonneg hρ0 hρ0]
  have hdiv : (D : ℝ) * (1 / 2) ^ t / (1 - ρ) ≤ (D + 1 - 2 * ρ) * (1 / 2) ^ t := by
    rw [div_le_iff₀ (by linarith)]
    calc (D : ℝ) * (1 / 2) ^ t ≤ ((D + 1 - 2 * ρ) * (1 - ρ)) * (1 / 2) ^ t :=
          mul_le_mul_of_nonneg_right hE hx.le
      _ = (D + 1 - 2 * ρ) * (1 / 2) ^ t * (1 - ρ) := by ring
  push_cast
  have h4 : ((D : ℝ) + 1) * (1 / 2) ^ t =
      (D + 1 - 2 * ρ) * (1 / 2) ^ t + 2 * ρ * (1 / 2) ^ t := by ring
  linarith

namespace CReader

variable {C : Type} [Fintype C] [DecidableEq C]

/-- **The side condition of the tight load** implies that of `CReader.avoid`:
`3 ^ D ≤ (2 b + 3) ^ D`. -/
theorem avoid_hU_of_tight (r : CReader C) (U : Finset C)
    (hU : 2 * (r.load.draws + 1) * (2 * r.load.bytes + 3) ^ r.load.draws * U.card ≤
      Fintype.card C) :
    2 * (r.load.draws + 1) * 3 ^ r.load.draws * U.card ≤ Fintype.card C := by
  refine le_trans ?_ hU
  gcongr
  omega

/-- **The reader avoiding `U`, with the load `⟨D + 1, b + 1⟩`**: `CReader.avoid`'s reader,
unranking and default, under `2 (D + 1) (2 b + 3) ^ D |U| ≤ |C|`.

Against `CReader.avoid` (load `⟨D + 2, 2 b⟩` under `2 (D + 1) 3 ^ D |U| ≤ |C|`): this side
condition asks the excluded set to be smaller by the factor `((2 b + 3) / 3) ^ D`, and the load
reads one byte more per attempt in place of twice the bytes, with one draw fewer. For one or two
excluded field elements of a large field both conditions hold and this load is the smaller; a
large excluded set (the lookup challenge's table values) may meet only `avoid`'s. -/
def avoidTight (r : CReader C) (U : Finset C)
    (hU : 2 * (r.load.draws + 1) * (2 * r.load.bytes + 3) ^ r.load.draws * U.card ≤
      Fintype.card C) (Ul : U.Listing)
    (d : {x : C // x ∉ U}) : CReader {x : C // x ∉ U} where
  R t := (r.R t).retry (avoidMap U) t
  uniform t := by
    classical
    exact uniform_classical ((r.uniform' t).retry (fun b b' => by
      rw [card_avoidMap_some, card_avoidMap_some]) t)
  load := ⟨r.load.draws + 1, r.load.bytes + 1⟩
  pgf_le {z} hz hzb t := by
    set D := r.load.draws
    set b := r.load.bytes
    have hzb1 : z ^ (b + 1) < 2 := hzb
    have hzb' : z ^ b < 2 := lt_of_le_of_lt (pow_le_pow_right₀ hz (by omega)) hzb1
    have hg1 := one_le_geomPgf hz hzb'
    set g := geomPgf z b
    have hgM : g ≤ (2 * b + 3 : ℕ) := by
      have := geomPgf_le_of_pow_succ hz hzb1
      push_cast
      linarith
    have hgG : g ≤ geomPgf z (b + 1) := geomPgf_mono hz (by omega) hzb1
    set M : ℝ := ((2 * b + 3 : ℕ) : ℝ)
    have hM1 : (1 : ℝ) ≤ M := by simp only [M]; norm_cast; omega
    have hH1 : 1 ≤ g ^ D := one_le_pow₀ hg1
    have hMD : (1 : ℝ) ≤ M ^ D := one_le_pow₀ hM1
    have hK : (0 : ℝ) < 2 * (D + 1) * M ^ D := by positivity
    set ρ : ℝ := 1 / (2 * (D + 1) * M ^ D)
    have hρ0 : 0 ≤ ρ := by positivity
    have hρK : ρ * (2 * (D + 1) * M ^ D) = 1 := by simp only [ρ]; field_simp
    have hρH : ρ * g ^ D < 1 := by
      have h3 : ρ * g ^ D ≤ ρ * M ^ D :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hgM D) hρ0
      have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
      have h4 : ρ * M ^ D * 2 ≤ ρ * M ^ D * (2 * (D + 1)) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have h5 : ρ * M ^ D * (2 * (D + 1)) = 1 := by linear_combination hρK
      linarith
    have hρ : ((Finset.univ.filter fun a => avoidMap U a = none).card : ℝ) ≤
        ρ * Fintype.card C := by
      rw [card_avoidMap_none]
      have hU' : (2 * (D + 1) * M ^ D * U.card : ℝ) ≤ Fintype.card C := by
        simp only [M]
        exact_mod_cast hU
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hK]
      linarith
    refine (Reader.pgf_retry_le (r.uniform' t) _ hz (r.pgf_le hz hzb' t) hH1 hρ hρH t).trans ?_
    exact avoidTight_pgf_arith hg1 hgM hgG rfl hρ0 hρK.le hρH
  pfail_le t := by
    set D := r.load.draws
    set b := r.load.bytes
    set M : ℝ := ((2 * b + 3 : ℕ) : ℝ)
    have hM1 : (1 : ℝ) ≤ M := by simp only [M]; norm_cast; omega
    have hMD : (1 : ℝ) ≤ M ^ D := one_le_pow₀ hM1
    have hK : (0 : ℝ) < 2 * (D + 1) * M ^ D := by positivity
    set ρ : ℝ := 1 / (2 * (D + 1) * M ^ D)
    have hρ0 : 0 ≤ ρ := by positivity
    have hρK : ρ * (2 * (D + 1) * M ^ D) = 1 := by simp only [ρ]; field_simp
    have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg _
    have hρD : ρ * (2 * (D + 1)) ≤ 1 :=
      calc ρ * (2 * (D + 1)) ≤ ρ * (2 * (D + 1)) * M ^ D :=
            le_mul_of_one_le_right (by positivity) hMD
        _ = 1 := by linear_combination hρK
    have hρ : ((Finset.univ.filter fun a => avoidMap U a = none).card : ℝ) ≤
        ρ * Fintype.card C := by
      rw [card_avoidMap_none]
      have hU' : (2 * (D + 1) * M ^ D * U.card : ℝ) ≤ Fintype.card C := by
        simp only [M]
        exact_mod_cast hU
      rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hK]
      linarith
    show ((r.R t).retry (avoidMap U) t).pfail ≤ ((D + 1 : ℕ) : ℝ) * (1 / 2) ^ t
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · have := Reader.pfail_le_one ((r.R 0).retry (avoidMap U) 0)
      rw [pow_zero, mul_one]
      push_cast
      linarith
    · have hρ1 : ρ < 1 := by
        have h2 : ρ * 2 ≤ ρ * (2 * (D + 1)) := mul_le_mul_of_nonneg_left (by linarith) hρ0
        linarith
      exact (Reader.pfail_retry_le (r.uniform' t) _ (r.pfail_le t) hρ hρ0 hρ1 t).trans
        (avoidTight_pfail_arith hρ0 hρD ht)
  unrank t := (r.unrank t).retry (avoidRetryData U Ul) t
  default := d
  grant := r.grant

/-- The tight reader's load. -/
@[simp] theorem avoidTight_load (r : CReader C) (U : Finset C) (hU) (Ul : U.Listing) (d) :
    (r.avoidTight U hU Ul d).load = ⟨r.load.draws + 1, r.load.bytes + 1⟩ := rfl

/-- The tight reader grants what `r` grants. -/
@[simp] theorem avoidTight_grant (r : CReader C) (U : Finset C) (hU) (Ul : U.Listing) (d) :
    (r.avoidTight U hU Ul d).grant = r.grant := rfl

/-- **The tight reader reads as `CReader.avoid`**: the same reader at every attempt bound. -/
theorem avoidTight_R (r : CReader C) (U : Finset C) (hU) (Ul : U.Listing) (d) :
    (r.avoidTight U hU Ul d).R = (r.avoid U (avoid_hU_of_tight r U hU) Ul d).R := rfl

end CReader

end GordieHowe.SPBCS
