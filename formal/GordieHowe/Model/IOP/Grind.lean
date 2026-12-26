-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.ENNReal.Inv

/-!
# Grinding: the test bytes, the test, the nonce and the failure probability

A **ground point** of `w` bits (`lib/random/transcript.h:159-176`, `BasicTranscript::ground` at
`:400`): the prover
writes a nonce of `nb` bytes, and the challenge point that opens after the write reads its first
`grindTestBytes w = ⌈w/8⌉` stream bytes `g` before its challenges. The point passes when the first
`w` bits of `g` are zero, the most significant bit of `g[0]` first (`GrindOk`, the C++
`grind_ok`). At `w = 0` the test reads no byte and always passes.

* `GrindBytes w`, `Nonce nb`: the test bytes and the nonce, as byte strings.
* `GrindOk w g`: the test; `grindZeroBits w i` is the number of leading bits of byte `i` it
  requires to be zero.
* `card_grindOk`: the passing strings are a `2^-w` fraction of all,
  `#{g | GrindOk w g} · 2^w = 256^⌈w/8⌉`.
* `nonceOf nb j`: the counter `j` as `nb` bytes, little-endian (the C++ `nonce_of`).
* `grindFailure w nb`: `(1 − 2^-w)^(2^(8 nb))`, the probability that `2^(8 nb)` independent
  uniform test strings all fail, the honest search's failure probability at a ground point.
-/

@[expose] public section

namespace GordieHowe.IOP

open scoped ENNReal

/-! ## The test bytes and the nonce -/

/-- **The test bytes of a ground point of `w` bits**: `⌈w/8⌉` (`lib/random/transcript.h:180`, `grind_test_bytes`). -/
@[reducible] def grindTestBytes (w : ℕ) : ℕ := (w + 7) / 8

/-- **The test bytes `g`** of a ground point of `w` bits: `grindTestBytes w` bytes. -/
abbrev GrindBytes (w : ℕ) : Type := Fin (grindTestBytes w) → Fin 256

/-- **A nonce of `nb` bytes.** -/
abbrev Nonce (nb : ℕ) : Type := Fin nb → Fin 256

/-! ## The test -/

/-- **The leading bits of byte `i` the test at `w` bits requires to be zero**: `min 8 (w − 8 i)`. -/
def grindZeroBits (w i : ℕ) : ℕ := min 8 (w - 8 * i)

theorem grindZeroBits_le (w i : ℕ) : grindZeroBits w i ≤ 8 := min_le_left _ _

/-- **The test of a ground point of `w` bits**: the first `w` bits of `g` are zero, the most
significant bit of `g[0]` first; byte `i` is below `2^(8 − grindZeroBits w i)`
(`lib/random/transcript.h:184`, `grind_ok`). -/
def GrindOk (w : ℕ) (g : GrindBytes w) : Prop :=
  ∀ i, (g i : ℕ) < 2 ^ (8 - grindZeroBits w i)

instance (w : ℕ) : DecidablePred (GrindOk w) := fun g => by
  unfold GrindOk
  infer_instance

/-- **At `w = 0` the test always passes.** -/
theorem grindOk_zero (g : GrindBytes 0) : GrindOk 0 g := fun i => i.elim0

/-- The zero bits of the test bytes sum to `w`. -/
theorem sum_grindZeroBits (w : ℕ) :
    ∑ i : Fin (grindTestBytes w), grindZeroBits w i = w := by
  rw [Fin.sum_univ_eq_sum_range (fun i => grindZeroBits w i)]
  suffices h : ∀ m w, grindTestBytes w = m → ∑ i ∈ Finset.range m, grindZeroBits w i = w from
    h _ w rfl
  intro m
  induction m with
  | zero =>
    intro w hw
    simp only [grindTestBytes] at hw
    simp only [Finset.range_zero, Finset.sum_empty]
    omega
  | succ m ih =>
    intro w hw
    rw [Finset.sum_range_succ']
    simp only [grindTestBytes] at hw
    rcases Nat.lt_or_ge w 8 with h8 | h8
    · have hm : m = 0 := by omega
      subst hm
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, grindZeroBits]
      omega
    · have hs : ∀ i ∈ Finset.range m, grindZeroBits w (i + 1) = grindZeroBits (w - 8) i := by
        intro i _
        simp only [grindZeroBits]
        congr 1
        omega
      rw [Finset.sum_congr rfl hs, ih (w - 8) (by simp only [grindTestBytes]; omega)]
      simp only [grindZeroBits]
      omega

/-- The test bytes number `256^⌈w/8⌉`. -/
theorem card_grindBytes (w : ℕ) : Fintype.card (GrindBytes w) = 256 ^ grindTestBytes w := by
  simp

/-- The passing test strings are the functions with byte `i` below `2^(8 − grindZeroBits w i)`. -/
def grindOkEquiv (w : ℕ) :
    {g : GrindBytes w // GrindOk w g} ≃ ((i : Fin (grindTestBytes w)) →
      Fin (2 ^ (8 - grindZeroBits w i))) where
  toFun g i := ⟨g.1 i, g.2 i⟩
  invFun f := ⟨fun i => ⟨f i, (f i).2.trans_le
      (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _))⟩, fun i => (f i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The passing test strings are a `2^-w` fraction of all**:
`#{g | GrindOk w g} · 2^w = 256^⌈w/8⌉`. -/
theorem card_grindOk (w : ℕ) :
    Fintype.card {g : GrindBytes w // GrindOk w g} * 2 ^ w = Fintype.card (GrindBytes w) := by
  rw [Fintype.card_congr (grindOkEquiv w), Fintype.card_pi, card_grindBytes]
  simp only [Fintype.card_fin]
  calc (∏ i : Fin (grindTestBytes w), 2 ^ (8 - grindZeroBits w i)) * 2 ^ w
      = (∏ i : Fin (grindTestBytes w), 2 ^ (8 - grindZeroBits w i)) *
          ∏ i : Fin (grindTestBytes w), 2 ^ grindZeroBits w i := by
        congr 1
        rw [Finset.prod_pow_eq_pow_sum, sum_grindZeroBits]
    _ = ∏ _i : Fin (grindTestBytes w), 256 := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [← pow_add, Nat.sub_add_cancel (grindZeroBits_le _ _)]
        norm_num
    _ = 256 ^ grindTestBytes w := by simp

/-! ## The nonce of a counter -/

/-- **The nonce of counter `j`**: `j` as `nb` bytes, little-endian (byte `i` is
`⌊j / 256^i⌋ mod 256`; `lib/random/transcript.h:440`, `nonce_of` in `BasicTranscript::grind`). -/
def nonceOf (nb j : ℕ) : Nonce nb := fun i => ⟨j / 256 ^ (i : ℕ) % 256, Nat.mod_lt _ (by norm_num)⟩

/-! ## The failure probability -/

/-- **The failure probability of the honest search at a ground point** of `w` bits with a nonce
of `nb` bytes: `(1 − 2^-w)^(2^(8 nb))`, the probability that `2^(8 nb)` independent uniform test
strings all fail (`card_grindOk`; `lib/random/transcript.h:192-216`, `grind_failure_log2`). -/
noncomputable def grindFailure (w nb : ℕ) : ℝ≥0∞ := (1 - (2 ^ w)⁻¹) ^ (2 ^ (8 * nb))

/-- **No grind, no failure**: at `w = 0` the failure probability is `0`. -/
theorem grindFailure_zero (nb : ℕ) : grindFailure 0 nb = 0 := by
  simp [grindFailure]

end GordieHowe.IOP
