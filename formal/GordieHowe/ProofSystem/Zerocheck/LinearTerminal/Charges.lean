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
each coordinate), `2 (w − 1) / |K|` at `r_s`, `2 / |K|` at each of the `n`
rounds, `2 / |Ch|` at the terminal challenge and `1 / |K|` at `u`. They are within the diagonal
charges of that list (`bounds_errorLin`, `chargesLin`). As fractions on a field of `q`
elements with `qc` terminal challenges (`fracsLin`), with values the charges (`map_fracsLin`).
The batch has `2 n + 6` moves after the point's (`roundsLin`, `lengthLin_eq`); a batch's phase at
either terminal has `movesAt t n` moves.
-/

namespace GordieHowe.BatchedZerocheck.Linear

open IOP IOP.ProtocolSpec IOP.PartCharges
open GordieHowe.RealizedProgram (BatchPoint)
open scoped NNReal

variable (K Ch : Type) [Fintype K] [Fintype Ch] (w n k : ℕ) (pt : BatchPoint)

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

/-- **The charges of a batch under the linear terminal** with its zerocheck point in the form
`pt`: the point's (`pointCharges`), `2 (w − 1) / |K|`, `n` copies of `2 / |K|`, `2 / |Ch|` and
`1 / |K|`. -/
noncomputable def chargesLin : PartCharges ℝ≥0 :=
  diag (pointCharges K n pt ++ ((2 * (w - 1) : ℕ) : ℝ≥0) / Fintype.card K ::
    (List.replicate n (2 / Fintype.card K : ℝ≥0) ++
      [(2 / Fintype.card Ch : ℝ≥0), (1 / Fintype.card K : ℝ≥0)]))

/-- **The errors of a batch under the linear terminal are within its charges.** -/
theorem bounds_errorLin [Field K] : (chargesLin K Ch w n pt).Bounds (errorLin K Ch w n k pt) :=
  (bounds_pointError K n pt).append
    ((bounds_none (fun _ : (one .P_to_V (Fin ((2 - 1) * (w - 1)) → K)).ChallengeIdx =>
        (0 : ℝ≥0))).append
      ((bounds_verifier K (((2 * (w - 1) : ℕ) : ℝ≥0) / Fintype.card K)).append
        ((bounds_const (roundIndex K n) (2 / Fintype.card K)).append
          ((bounds_none (fun _ : (one .P_to_V K).ChallengeIdx => (0 : ℝ≥0))).append
            ((bounds_verifier Ch (2 / Fintype.card Ch)).append
              ((bounds_none (fun _ : (one .P_to_V (Fin k → K)).ChallengeIdx =>
                  (0 : ℝ≥0))).append
                (bounds_verifier (Fin k → K) (1 / Fintype.card K))))))))

/-- **The fractions have the charges as values.** -/
theorem map_fracsLin {q qc : ℕ} (hq : Fintype.card K = q) (hqc : Fintype.card Ch = qc) :
    (fracsLin q qc w n pt).map Frac.val = chargesLin K Ch w n pt := by
  subst hq hqc
  cases pt <;>
  simp only [fracsLin, chargesLin, pointFracs, pointCharges, map_diag, List.map_cons,
    List.map_append, List.map_replicate, List.map_nil, Frac.val, Nat.cast_ofNat, Nat.cast_one]

/-- The batch's protocol has `roundsLin n pt` moves. -/
theorem lengthLin_eq : lengthLin n pt = roundsLin n pt := by
  cases pt <;> simp only [roundsLin, pointMoves, lengthLin, pointLength, roundLength_eq,
    coordLength_eq] <;> ring

end GordieHowe.BatchedZerocheck.Linear
