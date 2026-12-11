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
challenge), for a relation `R` of degree at most `D`. The claim before a round is
`tableClaim R m ρ T = Σ_b eq(ρ, b) R(T b)`, bit `j` of `b` paired with `ρ j`. A round binds bit `0`:
the true round polynomial `tableRound R ρ T = Σ_j eq(ρ_{>0}, j) R(T[2j] + X (T[2j+1] − T[2j]))`,
the weighted sum of the relation along each pair's line (`alongPoly`), of degree at most `D`
(`natDegree_tableRound_le`), satisfies

* `(sfRule ρ_0).read (tableRound R ρ T) = tableClaim R (m + 1) ρ T` (`read_tableRound`), and
* `(tableRound R ρ T).eval z = tableClaim R m (Fin.tail ρ) (foldTables z T)` (`eval_tableRound`),

with `foldTables z T` the multilinear fold of the low bit of every operand table (`foldLowMle`).
The honest round message is its coefficients `1, …, D` (`roundMsg`, `roundMsg_eq`), which update
the claim read off it to its value (`sfStep_coeff`).
-/

namespace GordieHowe.BatchedZerocheck.Linear

open Polynomial Sumcheck GKR.ClaimEvaluation
open IOP (evenIdx oddIdx sum_pairs sum_pow_zero')

variable {K : Type} [Field K] {k : ℕ}

variable {D : ℕ} (R : Sumcheck.FieldSkip.MonoRelation K k D)

/-- **The claim on operand tables**: `Σ_b eq(ρ, b) R(T b)`. -/
def tableClaim (m : ℕ) (ρ : Fin m → K) (T : Fin (2 ^ m) → Fin k → K) : K :=
  ∑ b, PackedClaim.eqPt ρ b.val * R.eval (T b)

/-- **The multilinear fold of the low bit** of every operand table at `z`. -/
def foldTables {m : ℕ} (z : K) (T : Fin (2 ^ (m + 1)) → Fin k → K) : Fin (2 ^ m) → Fin k → K :=
  fun j l => foldLowMle z (fun b => T b l) j

/-- The claim on tables of one entry is the relation at that entry. -/
theorem tableClaim_zero (ρ : Fin 0 → K) (T : Fin (2 ^ 0) → Fin k → K) :
    tableClaim R 0 ρ T = R.eval (T ⟨0, Nat.two_pow_pos 0⟩) := by
  rw [tableClaim, sum_pow_zero']
  simp [PackedClaim.eqPt]

/-- **The true round polynomial** on the operand tables: per pair of rows its weight
`eq(ρ_{>0}, ·)` times the relation along the line through the pair (`alongPoly`). -/
noncomputable def tableRound {m : ℕ} (ρ : Fin (m + 1) → K) (T : Fin (2 ^ (m + 1)) → Fin k → K) :
    K[X] :=
  ∑ i : Fin (2 ^ m), C (PackedClaim.eqPt (Fin.tail ρ) i.val) *
    alongPoly R (T (evenIdx i)) (T (oddIdx i) - T (evenIdx i))

/-- **The honest round message**: the true round polynomial's coefficients `1, …, D`, per pair of
rows its weight times the coefficients along the line through the pair (`lineCoeff`). -/
def roundMsg {m : ℕ} (ρ : Fin (m + 1) → K) (T : Fin (2 ^ (m + 1)) → Fin k → K) : Fin D → K :=
  fun d => ∑ i : Fin (2 ^ m), PackedClaim.eqPt (Fin.tail ρ) i.val *
    lineCoeff R (T (evenIdx i)) (T (oddIdx i) - T (evenIdx i)) (d.val + 1)

/-- The honest round message is the true round polynomial's coefficients `1, …, D`. -/
theorem roundMsg_eq {m : ℕ} (ρ : Fin (m + 1) → K) (T : Fin (2 ^ (m + 1)) → Fin k → K) :
    roundMsg R ρ T = fun d : Fin D => (tableRound R ρ T).coeff (d.val + 1) := by
  funext d
  simp only [roundMsg, tableRound, finsetSum_coeff, coeff_C_mul, coeff_alongPoly]

/-- The true round polynomial has degree at most `D`. -/
theorem natDegree_tableRound_le {m : ℕ} (ρ : Fin (m + 1) → K)
    (T : Fin (2 ^ (m + 1)) → Fin k → K) : (tableRound R ρ T).natDegree ≤ D :=
  natDegree_sum_le_of_forall_le _ _ fun _ _ =>
    (natDegree_C_mul_le _ _).trans (natDegree_alongPoly_le R _ _)

/-- The true round polynomial at `z`: the weighted relation on the tables' line
through the pair at `z`. -/
theorem eval_tableRound_line {m : ℕ} (ρ : Fin (m + 1) → K) (T : Fin (2 ^ (m + 1)) → Fin k → K)
    (z : K) : (tableRound R ρ T).eval z = ∑ i : Fin (2 ^ m),
      PackedClaim.eqPt (Fin.tail ρ) i.val *
        R.eval (T (evenIdx i) + z • (T (oddIdx i) - T (evenIdx i))) := by
  simp only [tableRound, eval_finsetSum, eval_mul, eval_C, eval_alongPoly]

/-- **The true claim is read back from the true round.** -/
theorem read_tableRound {m : ℕ} (ρ : Fin (m + 1) → K) (T : Fin (2 ^ (m + 1)) → Fin k → K) :
    (sfRule (D := D) (ρ 0)).read (tableRound R ρ T) = tableClaim R (m + 1) ρ T := by
  rw [sfRule_read, eval_tableRound_line, eval_tableRound_line, tableClaim, sum_pairs,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h0 : T (evenIdx i) + (0 : K) • (T (oddIdx i) - T (evenIdx i)) = T (evenIdx i) := by
    simp
  have h1 : T (evenIdx i) + (1 : K) • (T (oddIdx i) - T (evenIdx i)) = T (oddIdx i) := by
    simp
  rw [h0, h1, eqPt_evenIdx, eqPt_oddIdx]
  ring

/-- **The true round at the challenge is the claim on the folded tables.** -/
theorem eval_tableRound {m : ℕ} (ρ : Fin (m + 1) → K) (T : Fin (2 ^ (m + 1)) → Fin k → K)
    (z : K) : (tableRound R ρ T).eval z = tableClaim R m (Fin.tail ρ) (foldTables z T) := by
  rw [eval_tableRound_line, tableClaim]
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 2
  funext l
  simp only [foldTables, foldLowMle, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring


end GordieHowe.BatchedZerocheck.Linear
