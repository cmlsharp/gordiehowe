-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.Terminal
public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.SelectorFree
public import GordieHowe.ProofSystem.GKR.EvalTableFold

@[expose] public section

/-!
# The selector-free rounds on operand tables

The rounds of a batch on `k` operand tables `T : Fin (2 ^ m) → Fin k → K` (the operands at the skip
challenge), for a relation `R` of degree at most two. The claim before a round is
`tableClaim R m ρ T = Σ_b eq(ρ, b) R(T b)`, bit `j` of `b` paired with `ρ j`. A round binds bit `0`:
the true round polynomial `tableRound R ρ T = Σ_j eq(ρ_{>0}, j) R(T[2j] + X (T[2j+1] − T[2j]))`,
by its coefficients (`roundC0`, `roundC1` from `cross`, `roundC2` from `top`), satisfies

* `(sfRule ρ_0).read (tableRound R ρ T) = tableClaim R (m + 1) ρ T` (`read_tableRound`), and
* `(tableRound R ρ T).eval z = tableClaim R m (Fin.tail ρ) (foldTables z T)` (`eval_tableRound`),

with `foldTables z T` the multilinear fold of the low bit of every operand table (`foldLowMle`).
-/

namespace GordieHowe.BatchedZerocheck.Linear

open Polynomial Sumcheck GKR.ClaimEvaluation
open IOP (evenIdx oddIdx sum_pairs sum_pow_zero')

variable {K : Type} [Field K] {k : ℕ} (R : Sumcheck.FieldSkip.MonoRelation K k 2)

/-- **The claim on operand tables**: `Σ_b eq(ρ, b) R(T b)`. -/
def tableClaim (m : ℕ) (ρ : Fin m → K) (T : Fin (2 ^ m) → Fin k → K) : K :=
  ∑ b, PackedClaim.eqPt ρ b.val * R.eval (T b)

/-- **The multilinear fold of the low bit** of every operand table at `z`. -/
def foldTables {m : ℕ} (z : K) (T : Fin (2 ^ (m + 1)) → Fin k → K) : Fin (2 ^ m) → Fin k → K :=
  fun j l => foldLowMle z (fun b => T b l) j

/-- The constant coefficient of a round on the operand tables. -/
def roundC0 {m : ℕ} (ρ : Fin (m + 1) → K) (T : Fin (2 ^ (m + 1)) → Fin k → K) : K :=
  ∑ i : Fin (2 ^ m), PackedClaim.eqPt (Fin.tail ρ) i.val * R.eval (T (evenIdx i))

/-- The linear coefficient of a round on the operand tables (`cross` against the tables'
difference, weighted by `eq(ρ_{>0}, ·)`). -/
def roundC1 {m : ℕ} (ρ : Fin (m + 1) → K) (T : Fin (2 ^ (m + 1)) → Fin k → K) : K :=
  ∑ i : Fin (2 ^ m), PackedClaim.eqPt (Fin.tail ρ) i.val *
    cross R (T (evenIdx i)) (T (oddIdx i) - T (evenIdx i))

/-- The quadratic coefficient of a round on the operand tables (`top` of the tables'
difference, weighted by `eq(ρ_{>0}, ·)`). -/
def roundC2 {m : ℕ} (ρ : Fin (m + 1) → K) (T : Fin (2 ^ (m + 1)) → Fin k → K) : K :=
  ∑ i : Fin (2 ^ m), PackedClaim.eqPt (Fin.tail ρ) i.val * top R (T (oddIdx i) - T (evenIdx i))

/-- **The true round polynomial** on the operand tables. -/
noncomputable def tableRound {m : ℕ} (ρ : Fin (m + 1) → K) (T : Fin (2 ^ (m + 1)) → Fin k → K) :
    K[X] :=
  C (roundC0 R ρ T) + C (roundC1 R ρ T) * X + C (roundC2 R ρ T) * X ^ 2

/-- The true round polynomial has degree at most two. -/
theorem natDegree_tableRound_le {m : ℕ} (ρ : Fin (m + 1) → K)
    (T : Fin (2 ^ (m + 1)) → Fin k → K) : (tableRound R ρ T).natDegree ≤ 2 := by
  unfold tableRound
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
  · rw [natDegree_C]
    norm_num
  · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X]; norm_num)
  · exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow])

/-- The true round polynomial at `z`: the weighted relation on the tables' line through the
pair at `z`. -/
theorem eval_tableRound_line {m : ℕ} (ρ : Fin (m + 1) → K) (T : Fin (2 ^ (m + 1)) → Fin k → K)
    (z : K) : (tableRound R ρ T).eval z = ∑ i : Fin (2 ^ m), PackedClaim.eqPt (Fin.tail ρ) i.val *
      R.eval (T (evenIdx i) + z • (T (oddIdx i) - T (evenIdx i))) := by
  simp only [tableRound, roundC0, roundC1, roundC2, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [quadAlong_monoRelation R _ _ z]
  ring

/-- **The true claim is read back from the true round.** -/
theorem read_tableRound {m : ℕ} (ρ : Fin (m + 1) → K) (T : Fin (2 ^ (m + 1)) → Fin k → K) :
    (sfRule (ρ 0)).read (tableRound R ρ T) = tableClaim R (m + 1) ρ T := by
  rw [sfRule_read, eval_tableRound_line, eval_tableRound_line, tableClaim, sum_pairs,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : T (evenIdx i) + (0 : K) • (T (oddIdx i) - T (evenIdx i)) = T (evenIdx i) := by
    simp
  have h1 : T (evenIdx i) + (1 : K) • (T (oddIdx i) - T (evenIdx i)) = T (oddIdx i) := by
    simp
  rw [h0, h1, eqPt_evenIdx, eqPt_oddIdx]
  ring

/-- **The true round at the challenge is the claim on the folded tables** (point 5). -/
theorem eval_tableRound {m : ℕ} (ρ : Fin (m + 1) → K) (T : Fin (2 ^ (m + 1)) → Fin k → K)
    (z : K) : (tableRound R ρ T).eval z = tableClaim R m (Fin.tail ρ) (foldTables z T) := by
  rw [eval_tableRound_line, tableClaim]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  funext l
  simp only [foldTables, foldLowMle, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- The claim on tables of one entry is the relation at that entry. -/
theorem tableClaim_zero (ρ : Fin 0 → K) (T : Fin (2 ^ 0) → Fin k → K) :
    tableClaim R 0 ρ T = R.eval (T ⟨0, Nat.two_pow_pos 0⟩) := by
  rw [tableClaim, sum_pow_zero']
  simp [PackedClaim.eqPt]

end GordieHowe.BatchedZerocheck.Linear
