-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Foundations.Fields.GF2_128Relative
public import GordieHowe.Foundations.Fields.GF2_256Selection

@[expose] public section

/-!
# Powers of an element, checked in the spread representation

A list of codes `[1, c₁, c₂, …]` is the list of powers `g^0, g^1, g^2, …` when each code is the
previous one times `g`. `BinarySpread.Exec.powChainB` checks that with the spread product
(`Exec.mul`: one `Nat.mul` and two folds per step), and `Exec.powChainB_spec` reads a passing list
as the powers under any map `φ` on which the spread product reads as the product. For `GF(2¹²⁸)`
and `GF(2²⁵⁶)` this gives the powers of the subfield generator from one kernel evaluation of the
chain (`gf2_128SubfieldGen_pow_of_chain`, `gf2_256SubfieldGen_pow_of_chain`), in place of
evaluating `gfMul`'s bit-serial product `j` times for each `j`.
-/

namespace GordieHowe

open BinarySpread

namespace BinarySpread

/-- **Each code is the previous one times `g`**, from `a`, checked with the spread product
(`Exec.mul`); every code below `2^n`. -/
def Exec.mulChainB (E : Exec) (g : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | a, b :: rest =>
    Nat.blt b (2 ^ E.n) && E.mul (E.ofBits a) (E.ofBits g) == E.ofBits b && E.mulChainB g b rest

/-- **The codes of the powers `g^0, g^1, …`**: `1`, then each code the previous one times `g`
(`mulChainB`), with `1` and `g` below `2^n`. -/
def Exec.powChainB (E : Exec) (g : ℕ) : List ℕ → Bool
  | [] => true
  | a :: rest => a == 1 && Nat.blt 1 (2 ^ E.n) && Nat.blt g (2 ^ E.n) && E.mulChainB g 1 rest

/-- **A checked chain of products reads as powers**: when the spread product reads as the product
under `φ` (`hmul`), code `j` of a chain from `a` reads as `φ a * φ g ^ (j + 1)`. -/
theorem Exec.mulChainB_spec {M : Type*} [Monoid M] (E : Exec) (φ : ℕ → M)
    (hmul : ∀ a b c, a < 2 ^ E.n → b < 2 ^ E.n → c < 2 ^ E.n →
      E.mul (E.ofBits a) (E.ofBits b) = E.ofBits c → φ a * φ b = φ c)
    {g : ℕ} (hg : g < 2 ^ E.n) :
    ∀ (L : List ℕ) (a : ℕ), a < 2 ^ E.n → E.mulChainB g a L = true →
      ∀ j < L.length, φ (L.getD j 0) = φ a * φ g ^ (j + 1)
  | [], _, _, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | b :: rest, a, ha, h, j, hj => by
    simp only [mulChainB, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
    obtain ⟨⟨hb, hab⟩, hr⟩ := h
    have hstep := hmul a g b ha hg hb hab
    cases j with
    | zero =>
      rw [List.getD_cons_zero, zero_add, pow_one]
      exact hstep.symm
    | succ k =>
      rw [List.getD_cons_succ,
        Exec.mulChainB_spec E φ hmul hg rest b hb hr k (by simpa using hj), ← hstep, mul_assoc,
        ← pow_succ']

/-- **A checked chain of powers reads as the powers of `g`**: when the spread product reads as
the product under `φ` (`hmul`) and `φ 1 = 1`, code `j` of a list passing `powChainB` reads as
`φ g ^ j`. -/
theorem Exec.powChainB_spec {M : Type*} [Monoid M] (E : Exec) (φ : ℕ → M)
    (hmul : ∀ a b c, a < 2 ^ E.n → b < 2 ^ E.n → c < 2 ^ E.n →
      E.mul (E.ofBits a) (E.ofBits b) = E.ofBits c → φ a * φ b = φ c)
    (h1 : φ 1 = 1) {g : ℕ} {L : List ℕ} (h : E.powChainB g L = true) :
    ∀ j < L.length, φ (L.getD j 0) = φ g ^ j := by
  cases L with
  | nil => exact fun j hj => absurd hj (Nat.not_lt_zero _)
  | cons a rest =>
    simp only [powChainB, Bool.and_eq_true, Nat.blt_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨rfl, h1n⟩, hg⟩, hr⟩ := h
    intro j hj
    cases j with
    | zero => rw [List.getD_cons_zero, pow_zero, h1]
    | succ k =>
      rw [List.getD_cons_succ, E.mulChainB_spec φ hmul hg rest 1 h1n hr k (by simpa using hj), h1,
        one_mul]

end BinarySpread

/-! ## `GF(2¹²⁸)` -/

/-- **A spread product reads as the product** in `GF(2¹²⁸)` (`gf2_128Val_ofBits`). -/
theorem gf2_128OfNat_mul_of_spread {a b c : ℕ}
    (h : gf2_128Exec.mul (gf2_128Exec.ofBits a) (gf2_128Exec.ofBits b) = gf2_128Exec.ofBits c) :
    gf2_128OfNat a * gf2_128OfNat b = gf2_128OfNat c := by
  apply gf2_128ToSpec.injective
  rw [map_mul, ← gf2_128Val_ofBits, ← gf2_128Val_ofBits, ← gf2_128Val_ofBits, ← h,
    gf2_128Rep.val_mul (Rep.canon_ofBits _) (Rep.canon_ofBits _)]

/-- The subfield generator is the code of `gf2_128SubfieldGenBV`. -/
theorem gf2_128OfNat_subfieldGenBV :
    gf2_128OfNat gf2_128SubfieldGenBV.toNat = gf2_128SubfieldGen := by
  rw [← gf2_128OfBitVec_subfieldGenBV, gf2_128OfNat, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **The powers of the subfield generator of `GF(2¹²⁸)` from a checked chain**
(`BinarySpread.Exec.powChainB`): code `j < n` of the list of length `n` is `g^j`. -/
theorem gf2_128SubfieldGen_pow_of_chain {L : List ℕ} {n : ℕ} (hn : L.length = n)
    (h : gf2_128Exec.powChainB gf2_128SubfieldGenBV.toNat L = true) :
    ∀ j < n, gf2_128OfNat (L.getD j 0) = gf2_128SubfieldGen ^ j := by
  subst hn
  rw [← gf2_128OfNat_subfieldGenBV]
  exact gf2_128Exec.powChainB_spec gf2_128OfNat (fun _ _ _ _ _ _ h => gf2_128OfNat_mul_of_spread h)
    gf2_128OfNat_one h

/-! ## `GF(2²⁵⁶)` -/

/-- The subfield generator is the code `gf2_256SubfieldGenN`. -/
theorem gf2_256OfNat_subfieldGenN : gf2_256OfNat gf2_256SubfieldGenN = gf2_256SubfieldGen :=
  (gf2_256Val_ofBits _).symm.trans gf2_256Val_subfieldGen

/-- **The powers of the subfield generator of `GF(2²⁵⁶)` from a checked chain**
(`BinarySpread.Exec.powChainB`, `gf2_256OfNat_mul_of_spread`): code `j < n` of the list of length
`n` is `g^j`. -/
theorem gf2_256SubfieldGen_pow_of_chain {L : List ℕ} {n : ℕ} (hn : L.length = n)
    (h : gf2_256Exec.powChainB gf2_256SubfieldGenN L = true) :
    ∀ j < n, gf2_256OfNat (L.getD j 0) = gf2_256SubfieldGen ^ j := by
  subst hn
  rw [← gf2_256OfNat_subfieldGenN]
  exact gf2_256Exec.powChainB_spec gf2_256OfNat (fun _ _ _ _ _ _ h => gf2_256OfNat_mul_of_spread h)
    gf2_256OfNat_one h

end GordieHowe
