-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.PolyTest.Decode
public import GordieHowe.ProofSystem.Ligero.Preparation
public import GordieHowe.ProofSystem.FieldProof.MaskedRowReduction

@[expose] public section

/-!
# Decoded rows and extracted cells of the polynomial opening test

The rows of a tableau decoded on a column set `U` with up to `s` errors (`decodedPolys`, of degree
`< k`), the cells read from them at a placement (`extractCells`, computable, equal to the
placement's readout of the decoded polynomials: `extractCells_eq`), and the cells of polynomial rows
satisfying the prepared linear system satisfying the affine rows (`rowsHold_of_formSystem`).
-/

namespace GordieHowe.PolyTest

open Polynomial
open scoped NNReal
open RSCode.BerlekampWelch (evalCoeffs ofCoeffs)

variable {F : Type} [Field F] {N R : ℕ} {C : RSCode F N}
  {P : Ligero.Tableau.Parameters (R := R) (nQ := 0) C} {ι Q : Type}

/-- **The decoded row polynomials**: each row of the tableau `tab` decoded on `U` with up to `s`
errors, `0` where a row does not decode. -/
noncomputable def decodedPolys [DecidableEq F] (C : RSCode F N) (s : ℕ) (U : Finset (Fin N))
    {M : ℕ} (tab : RSCode.Matrix F M N) : Fin M → F[X] :=
  fun r => (decodeOn C s U (tab r)).elim 0 ofCoeffs

/-- The decoded row polynomials have degree `< k`. -/
theorem degree_decodedPolys_lt [DecidableEq F] (C : RSCode F N) (s : ℕ) (U : Finset (Fin N))
    {M : ℕ} (tab : RSCode.Matrix F M N) (r : Fin M) :
    (decodedPolys C s U tab r).degree < C.k := by
  unfold decodedPolys
  cases decodeOn C s U (tab r) with
  | none => exact (Polynomial.degree_zero).trans_lt (WithBot.bot_lt_coe _)
  | some c => exact RSCode.BerlekampWelch.degree_ofCoeffs_lt c

/-- **The cells read from the decoded rows**: each cell's row of `tab` decoded on `U` with up to
`s` errors, evaluated at the cell's message node; `0` for a row that does not decode.

Running time: `R + 1` decodings on at most `N` points, each `O(N³)` field operations, stored
once; each cell is one evaluation of degree `< k`. This running time is argued here, not proved in
Lean. -/
def extractCells [DecidableEq F] (A : Ligero.Preparation.Placement C P ι Q) (s : ℕ)
    (U : Finset (Fin N)) (tab : RSCode.Matrix F (R + 1) N) : ι → F :=
  let rows := Vector.ofFn fun r => decodeOn C s U (tab r)
  fun i => match rows.get (A.source i).1 with
    | some c => evalCoeffs c (P.nodes (A.source i).2)
    | none => 0

/-- **The extracted cells are the placed cells of the decoded row polynomials.** -/
theorem extractCells_eq [DecidableEq F] (A : Ligero.Preparation.Placement C P ι Q) (s : ℕ)
    (U : Finset (Fin N)) (tab : RSCode.Matrix F (R + 1) N) :
    extractCells A s U tab = A.sourceReadout (decodedPolys C s U tab) := by
  funext i
  have hg : (Vector.ofFn fun r => decodeOn C s U (tab r)).get (A.source i).1 =
      decodeOn C s U (tab (A.source i).1) := by
    simp [Vector.get]
    rfl
  rw [extractCells]
  dsimp only
  rw [hg]
  simp only [Ligero.Preparation.Placement.sourceReadout, decodedPolys]
  cases decodeOn C s U (tab (A.source i).1) with
  | none => simp
  | some c => simp [RSCode.BerlekampWelch.eval_ofCoeffs]

/-- **Rows of polynomials satisfying the prepared linear system** of the affine rows `rows` give
cells, read at the placement, on which `rows` and the products hold. -/
theorem rowsHold_of_formSystem [Fintype ι] [Fintype Q] {Lin : Type} [Fintype Lin] {nL : ℕ}
    (A : Ligero.Preparation.Placement C P ι Q) (products : Ligero.Routing.ProductLayout ι Q)
    (index : Fin nL ≃ Ligero.Routing.PreparedRow Lin Q) (rows : Lin → AffineForm F ι)
    {fs : Fin (R + 1) → F[X]}
    (h : Ligero.Tableau.Holds C P (Ligero.Preparation.formSystem A products index rows) fs) :
    RowsHold rows products (A.sourceReadout fs) := by
  rw [rowsHold_iff]
  refine Ligero.Preparation.holds_source A products _
    (fun l => (rows l).totalDegree_toMvPolynomial_le) index _ ?_
  rw [← Ligero.Preparation.formSystem_eq]
  exact h

/-- **The column error of the polynomial opening test** at block length `N`, dimension `k`, batching
degree `s`, cutoff `a`, `t` queried columns, `w` grind bits of the column point and `np` prefix
cells: `(a − 1)_t` accepted queries when fewer than `a` columns pass every check, and, when the
prefix is nonempty, `(k − 1 + s)_t` when a prefix row is outside the subfield, over the `(N)_t`
queries, times the `2^-w` fraction of test bytes that pass the column point's grind test
(`IOP.card_grindOk_and_le`; the C++ column point is ground at `LigeroMode::grind_bits`,
`lib/ligero/ligero_verifier.h:521-524`). -/
noncomputable def columnErrorOf (N k s a t w np : ℕ) : ℝ≥0 :=
  ((a - 1).descFactorial t + (if np = 0 then 0 else (k - 1 + s).descFactorial t) : ℝ≥0) /
    (N.descFactorial t * 2 ^ w)

/-- **Grinding divides the column error by `2^w`**: the column error at `w` grind bits is the
error without grinding over `2^w`. -/
theorem columnErrorOf_eq_div (N k s a t w np : ℕ) :
    columnErrorOf N k s a t w np = columnErrorOf N k s a t 0 np / 2 ^ w := by
  rw [columnErrorOf, columnErrorOf, pow_zero, mul_one, div_div]

end GordieHowe.PolyTest
