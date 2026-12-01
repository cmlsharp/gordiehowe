-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.RingSwitching.Frobenius.Events
public import GordieHowe.ProofSystem.FieldProof.MaskedReduction
public import GordieHowe.Model.IOP.PhaseReduction

@[expose] public section

/-!
# The Frobenius response as a masked reduction

`GordieHowe.Frobenius.response` is the Frobenius response (`lib/gordiehowe/compiler/tree_zk.h`,
`TreeRows::frobenius`) on the cells `ι`: one verifier point of `n` field elements `δ`, one prover
message `RESP`, the two affine rows on the cells (`linRow`, `sqRow`), no product rows
(`Q := Empty`) and no claims. The relation it reduces is `ChainsAt`: the `n` squaring relations
on the cells, given as pairs of cells (`FrobCells`).

* `sound`: a round-by-round reduction from `ChainsAt` to the rows, with the error `1/|K|` at the
  point (`error`): the phase reduction `chRed` at the point (in: `ChainsAt`, out: `Star`, bad:
  `FrobBad`, `card_frobBad_le`), then `passRed` at the response (out: `FrobRows`,
  `frobRows_star`).

The reduction states no hypothesis on the committed cell `b`.
-/

namespace GordieHowe.Frobenius

open IOP IOP.ProtocolSpec
open scoped NNReal

/-- **The cells of the Frobenius response**: the source `x_i` and the square `y_i` of each of the
`n` squaring relations, the mask `r` and its claimed square `b`. -/
structure FrobCells (ι : Type) (n : ℕ) where
  /-- The source cell `x_i` of relation `i`. -/
  src : Fin n → ι
  /-- The square cell `y_i` of relation `i`. -/
  tgt : Fin n → ι
  /-- The mask cell `r`. -/
  mask : ι
  /-- The cell `b`, honestly `r ^ 2`. -/
  maskSq : ι

namespace FrobCells

variable {ι : Type} {n : ℕ}

/-- **The mask cells are fresh**: `r` and `b` are distinct and are neither a source nor a square
cell. It is what lets cells commit an honest input together with any mask pair
(`exists_frobCommits`), the mask cell being no relation cell; soundness does not use it. -/
def Fresh (C : FrobCells ι n) : Prop :=
  C.mask ≠ C.maskSq ∧ ∀ i, C.src i ≠ C.mask ∧ C.src i ≠ C.maskSq ∧ C.tgt i ≠ C.mask ∧
    C.tgt i ≠ C.maskSq

variable {K : Type} [Field K]

/-- **The squaring relations hold on the cells `x`.** -/
def ChainsAt (C : FrobCells ι n) (x : ι → K) : Prop :=
  Chains (fun i => x (C.src i)) fun i => x (C.tgt i)

end FrobCells

variable {K ι : Type} [Field K] [Fintype ι] {n : ℕ}

/-- **The number of moves of the Frobenius response**: the point's and the response's. -/
abbrev length : ℕ := 1 + 1

/-- **The protocol of the Frobenius response**: the point `δ ∈ K ^ n`, then the response. -/
@[reducible] def frobSpec (K : Type) (n : ℕ) : ProtocolSpec length :=
  one .V_to_P (Fin n → K) ++ one .P_to_V K

/-- **The linear row** `r + Σ_i δ_i x_i − RESP` on the cells. -/
def linRow (C : FrobCells ι n) (δ : Fin n → K) (resp : K) : AffineForm K ι :=
  AffineForm.var C.mask + AffineForm.sumFin (fun i => δ i • AffineForm.var (C.src i)) -
    AffineForm.ofConst resp

/-- **The squared row** `b + Σ_i δ_i ^ 2 y_i − RESP ^ 2` on the cells. -/
def sqRow (C : FrobCells ι n) (δ : Fin n → K) (resp : K) : AffineForm K ι :=
  AffineForm.var C.maskSq + AffineForm.sumFin (fun i => δ i ^ 2 • AffineForm.var (C.tgt i)) -
    AffineForm.ofConst (resp ^ 2)

/-- **The two rows at the challenge `δ` and the response `resp`.** -/
def rows (C : FrobCells ι n) (δ : Fin n → K) (resp : K) : Fin 2 → AffineForm K ι :=
  ![linRow C δ resp, sqRow C δ resp]

/-- **The rows hold on the cells exactly when `FrobRows` holds** on their values. -/
theorem forall_rows_eval_iff (C : FrobCells ι n) (δ : Fin n → K) (resp : K) (x : ι → K) :
    (∀ l, (rows C δ resp l).eval x = 0) ↔
      FrobRows (x C.mask) (x C.maskSq) (fun i => x (C.src i)) (fun i => x (C.tgt i)) δ resp := by
  simp only [Fin.forall_fin_two, rows, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, linRow, sqRow, AffineForm.eval_sub, AffineForm.eval_add,
    AffineForm.eval_sumFin, AffineForm.eval_smul, AffineForm.eval_var, AffineForm.eval_ofConst,
    sub_eq_zero, FrobRows]

variable [Fintype K] [DecidableEq K]

/-- **The Frobenius response as a masked reduction**: the point `δ`, the response, the two rows
on the cells, no product rows and no claims.

Running time: the verifier's rows, `O(n)` field operations. This running time is argued here, not
proved in Lean. -/
def response {Pub Wit Z : Type} {cells : Wit → ι → K} (C : FrobCells ι n) :
    FieldProof.MaskedReduction K ι Pub Wit cells Z 0 where
  n := 1 + 1
  spec := frobSpec K n
  Lin := Fin 2
  linear _ tr := rows C (oneValue tr.left) (oneValue tr.right)
  Q := Empty
  products := ⟨Empty.elim⟩
  claims _ _ i := i.elim0

/-- **The errors of the Frobenius response**: `1/|K|` at the point, none at the response. -/
noncomputable def error (K : Type) [Fintype K] (n : ℕ) : (frobSpec K n).ChallengeIdx → ℝ≥0 :=
  appendError (fun _ => 1 / Fintype.card K) fun _ => 0

/-- The errors of the Frobenius response sum to `1/|K|`. -/
theorem sum_error : ∑ i, error K n i = 1 / Fintype.card K := by
  refine (sum_appendError (P₁ := one .V_to_P (Fin n → K)) (P₂ := one .P_to_V K) _ _).trans ?_
  rw [Fintype.sum_equiv (IOP.verifierIndex (Fin n → K)) _
    (fun _ => (1 : ℝ≥0) / Fintype.card K) fun _ => rfl]
  simp

variable {Pub Wit Z : Type} {cells : Wit → ι → K}

/-- **The output of the Frobenius response holds** exactly when the two rows hold on the cells,
at every level. -/
theorem outHolds_response_iff (C : FrobCells ι n) (view : (ι → K) → Z → K) (p : Pub)
    (tr : (frobSpec K n).Transcript (Fin.last (1 + 1))) (x : ι → K) :
    (response (Pub := Pub) (cells := cells) (Z := Z) C).OutHolds view p tr x ↔
      FrobRows (x C.mask) (x C.maskSq) (fun i => x (C.src i)) (fun i => x (C.tgt i))
        (oneValue tr.left) (oneValue tr.right) :=
  ⟨fun h => (forall_rows_eval_iff C _ _ x).mp h.rows.linear,
    fun h => ⟨⟨(forall_rows_eval_iff C _ _ x).mpr h, fun q => q.elim⟩, fun i => i.elim0⟩⟩

/-- **Soundness of the Frobenius response** in characteristic 2: a round-by-round reduction from
the squaring relations on the committed cells (`ChainsAt`) to the two rows, with the error
`1/|K|` at the point (`error`). The point is one phase reduction (`chRed`, bad event `FrobBad`,
`card_frobBad_le`), the response another with no event (`passRed`, `frobRows_star`).

Running time: not an algorithm (a reduction of claims). -/
noncomputable def sound [CharP K 2] (C : FrobCells ι n) (view : (ι → K) → Z → K) :
    (response (Pub := Pub) (cells := cells) (Z := Z) C).Sound view
      (fun _ w => C.ChainsAt (cells w)) (error K n) where
  reduction :=
    (chRed (Ch := Fin n → K) (Ctx := FieldProof.MaskedRowReduction.Instance Pub Wit)
      (1 / Fintype.card K)
      (fun c => C.ChainsAt (cells c.wit))
      (fun c δ => Star (cells c.wit C.mask) (cells c.wit C.maskSq)
        (fun i => cells c.wit (C.src i)) (fun i => cells c.wit (C.tgt i)) δ)
      (fun c δ => FrobBad (cells c.wit C.mask) (cells c.wit C.maskSq)
        (fun i => cells c.wit (C.src i)) (fun i => cells c.wit (C.tgt i)) δ)
      (fun _ inst => @card_frobBad_le _ _ _ _ _ _ _ _ _ _ inst)
      (fun _ _ h => chains_or_frobBad_of_star h)).seq
    (passRed (one .P_to_V K) (fun _ => 0)
      (fun c => Star (cells c.ctx.wit C.mask) (cells c.ctx.wit C.maskSq)
        (fun i => cells c.ctx.wit (C.src i)) (fun i => cells c.ctx.wit (C.tgt i))
        (oneValue c.transcript))
      (fun c tr => FrobRows (cells c.ctx.wit C.mask) (cells c.ctx.wit C.maskSq)
        (fun i => cells c.ctx.wit (C.src i)) (fun i => cells c.ctx.wit (C.tgt i))
        (oneValue c.transcript) (oneValue tr))
      (fun _ _ h => frobRows_star h))
    (fun _ _ h => h)
  claim_iff _ _ := Iff.rfl
  claimOut_iff p w tr := (outHolds_response_iff C view p tr (cells w)).symm

end GordieHowe.Frobenius
