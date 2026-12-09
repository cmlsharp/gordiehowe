-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.WalletBlockBytes
public import GordieHowe.ProofSystem.Folding.SwitchExtraClaims
public import GordieHowe.Foundations.Algebra.QuadraticSystem

@[expose] public section

/-!
# Cross-field packet openings as code-switch claims

Each raw bit has a public address on its field's first table. Booleanity
is a quadratic constraint. The two statement-dependent affine checks are
the actual types consumed by the switch, including the target sign and
the two-dimensional row addressing. Their soundness uses the two decoded
messages chosen before the reconciliation challenge.
-/

namespace GordieHowe.Folding.WalletBitClaims

open GKRClaims SwitchLink WalletBitEquality
open scoped Classical

variable {m k : ℕ} {K : Type} [Field K]

def bits [DecidableEq K] (loc : Cell m → Coordinate k) (M : Message K k 16) : Bits m :=
  fun j i => decide (assignment M (loc (j,i)) = 1)

noncomputable def boolean (K : Type) [Field K] (loc : Cell m → Coordinate k) :
    QuadraticSystem K (Coordinate k) where
  Eq := Cell m
  polynomial z := MvPolynomial.X (loc z) * (MvPolynomial.X (loc z) - 1)
  degree z := by
    apply (MvPolynomial.totalDegree_mul _ _).trans
    have hs := MvPolynomial.totalDegree_sub (MvPolynomial.X (loc z) :
      MvPolynomial (Coordinate k) K) 1
    simp at hs ⊢
    omega

theorem read_bits [DecidableEq K] (loc : Cell m → Coordinate k) (M : Message K k 16)
    (hb : (boolean K loc).Holds (assignment M)) :
    assignment M ∘ loc = cells K (bits loc M) := by
  funext z
  have he := hb z
  simp only [boolean, map_mul, map_sub, MvPolynomial.eval_X, map_one] at he
  rcases mul_eq_zero.mp he with hz | ho
  · simp [bits, cells, Function.comp_apply, hz]
  · simp [bits, cells, Function.comp_apply, sub_eq_zero.mp ho]

noncomputable def odd (r : GF2_256) (s : Counts m) (loc : Cell m → Coordinate k)
    (t : Fin 256) : Claim GoldilocksExt4 k 16 :=
  ofAffine ((oddForm r t).rename loc - AffineForm.ofConst ((s t).val : GoldilocksExt4))

noncomputable def binary (r : GF2_256) (s : Counts m) (loc : Cell m → Coordinate k)
    (_ : Fin 1) : Claim GF2_256 k 16 :=
  ofAffine ((binaryForm r).rename loc - AffineForm.ofConst (digest s))

theorem odd_iff (r : GF2_256) (s : Counts m) (loc : Cell m → Coordinate k)
    (M : Message GoldilocksExt4 k 16) (t : Fin 256)
    (hb : (boolean GoldilocksExt4 loc).Holds (assignment M)) :
    (odd r s loc t).Holds M ↔
      (oddForm r t).eval (cells GoldilocksExt4 (bits loc M)) = ((s t).val : GoldilocksExt4) := by
  rw [odd, holds_ofAffine, AffineForm.eval_sub, AffineForm.eval_ofConst, AffineForm.eval_rename,
    read_bits loc M hb, sub_eq_zero]

theorem binary_iff (r : GF2_256) (s : Counts m) (loc : Cell m → Coordinate k)
    (M : Message GF2_256 k 16) (hb : (boolean GF2_256 loc).Holds (assignment M)) :
    (binary r s loc 0).Holds M ↔
      (binaryForm r).eval (cells GF2_256 (bits loc M)) = digest s := by
  rw [binary, holds_ofAffine, AffineForm.eval_sub, AffineForm.eval_ofConst, AffineForm.eval_rename,
    read_bits loc M hb, sub_eq_zero]

variable {kA kH : ℕ} (aLoc : Cell m → Coordinate kA) (hLoc : Cell m → Coordinate kH)
  (A : Message GoldilocksExt4 kA 16) (H : Message GF2_256 kH 16)

def Opened (r : GF2_256) (s : Counts m) : Prop :=
  (∀ t, (odd r s aLoc t).Holds A) ∧ (binary r s hLoc 0).Holds H

theorem opened_iff (ha : (boolean GoldilocksExt4 aLoc).Holds (assignment A))
    (hh : (boolean GF2_256 hLoc).Holds (assignment H)) (r : GF2_256) (s : Counts m) :
    Opened aLoc hLoc A H r s ↔ Checks r (bits aLoc A) (bits hLoc H) s := by
  simp only [Opened, Checks, odd_iff r s aLoc A _ ha, binary_iff r s hLoc H hh]

/-- For fixed decodes, a prover can choose all the counts after seeing
the point. These concrete affine openings still detect any differing bit. -/
theorem mismatch_count (size : m * 256 < pGold)
    (ha : (boolean GoldilocksExt4 aLoc).Holds (assignment A))
    (hh : (boolean GF2_256 hLoc).Holds (assignment H)) (hne : bits aLoc A ≠ bits hLoc H) :
    (Finset.univ.filter fun r => ∃ s, Opened aLoc hLoc A H r s).card ≤ m - 1 := by
  simpa only [opened_iff aLoc hLoc A H ha hh] using
    WalletBitEquality.mismatch_count size (bits aLoc A) (bits hLoc H) hne

end GordieHowe.Folding.WalletBitClaims
