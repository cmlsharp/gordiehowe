-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.PartCharges
public import GordieHoweNative.ProofSystem.Zerocheck.LinearTerminal.Charges
public import GordieHoweNative.Language.ProofForms
public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.Batch

@[expose] public section

/-!
# The round charges of a batch under the linear terminal

The errors of a batch under the linear terminal (`BatchedZerocheck.Linear.errorLin`), in
transcript order: the zerocheck point's (`pointCharges`: `n / |K|` at `ρ` in one move, `1 / |K|` at
each coordinate), `D (w − 1) / |K|` at `r_s`, `D / |K|` at each of the `n`
rounds, `D / |Ch|` at the terminal challenge and `1 / |K|` at `u`. They are within the diagonal
charges of that list (`bounds_errorLin`, `chargesLin`). As fractions on a field of `q`
elements with `qc` terminal challenges (`fracsLin`), with values the charges (`map_fracsLin`).
The batch has `2 n + 5 + (D − 1)` moves after the point's (`roundsLin`, `lengthLin_eq`); a batch's
phase at either terminal has `movesAt t D n` moves.
-/

namespace GordieHowe.BatchedZerocheck.Linear

open IOP IOP.ProtocolSpec IOP.PartCharges
open HashCircuit.Skip (altIndex)
open GordieHowe.RealizedProgram (BatchPoint)
open scoped NNReal

variable (K Ch : Type) [Fintype K] [Fintype Ch] (D w n k : ℕ) (pt : BatchPoint)

/-- **The charges of the zerocheck point of `n` coordinates in the form `pt`**: `n / |K|` for the
point in one move, `1 / |K|` for each coordinate. -/
noncomputable def pointCharges : BatchPoint → List ℝ≥0
  | .oneMessage => [(n : ℝ≥0) / Fintype.card K]
  | .coordinates => List.replicate n (1 / Fintype.card K)

/-- **The point's errors are within its charges.** -/
theorem bounds_pointError [Field K] :
    (pt : BatchPoint) → (diag (pointCharges K n pt)).Bounds (pointError K n pt)
  | .oneMessage => bounds_verifier (Fin n → K) ((n : ℝ≥0) / Fintype.card K)
  | .coordinates => bounds_const (coordIndex K n) (1 / Fintype.card K)

/-- **The charges of a batch under the linear terminal** of degree `D` with its zerocheck point in
the form `pt`: the point's (`pointCharges`), `D (w − 1) / |K|`, `n` copies of `D / |K|`, `D / |Ch|`
and `1 / |K|`. -/
noncomputable def chargesLin : PartCharges ℝ≥0 :=
  diag (pointCharges K n pt ++ ((D * (w - 1) : ℕ) : ℝ≥0) / Fintype.card K ::
    (List.replicate n ((D : ℝ≥0) / Fintype.card K) ++
      [((D : ℝ≥0) / Fintype.card Ch), (1 / Fintype.card K : ℝ≥0)]))

/-- **The errors of a batch under the linear terminal are within its charges.** -/
theorem bounds_errorLin [Field K] :
    (chargesLin K Ch D w n pt).Bounds (errorLin K Ch D w n k pt) :=
  (bounds_pointError K n pt).append
    ((bounds_none (fun _ : (one .P_to_V (Fin ((D - 1) * (w - 1)) → K)).ChallengeIdx =>
        (0 : ℝ≥0))).append
      ((bounds_verifier K (((D * (w - 1) : ℕ) : ℝ≥0) / Fintype.card K)).append
        ((bounds_const (altIndex (Fin D → K) K n) ((D : ℝ≥0) / Fintype.card K)).append
          ((bounds_none (fun _ : (msgMoves K (D - 1)).ChallengeIdx => (0 : ℝ≥0))).append
            ((bounds_verifier Ch ((D : ℝ≥0) / Fintype.card Ch)).append
              ((bounds_none (fun _ : (one .P_to_V (Fin k → K)).ChallengeIdx =>
                  (0 : ℝ≥0))).append
                (bounds_verifier (Fin k → K) (1 / Fintype.card K))))))))

/-- **The fractions have the charges as values.** -/
theorem map_fracsLin {q qc : ℕ} (hq : Fintype.card K = q) (hqc : Fintype.card Ch = qc) :
    (fracsLin q qc D w n pt).map Frac.val = chargesLin K Ch D w n pt := by
  subst hq hqc
  cases pt <;>
  simp only [fracsLin, chargesLin, pointFracs, pointCharges, map_diag, List.map_cons,
    List.map_append, List.map_replicate, List.map_nil, Frac.val, Nat.cast_ofNat, Nat.cast_one]

/-- The batch's protocol has `roundsLin D n pt` moves. -/
theorem lengthLin_eq : lengthLin D n pt = roundsLin D n pt := by
  cases pt <;> simp only [roundsLin, pointMoves, lengthLin, pointLength, roundLength_eq,
    coordLength_eq] <;> ring

end GordieHowe.BatchedZerocheck.Linear
