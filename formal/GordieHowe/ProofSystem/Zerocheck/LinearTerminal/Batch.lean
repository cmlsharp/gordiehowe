-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.Point
public import GordieHowe.ProofSystem.Zerocheck.SkipBatch
public import GordieHowe.ProofSystem.GKR.ScheduleFintype

@[expose] public section

/-!
# The batch under the linear terminal

One batch with the linear terminal and the selector-free claim (`lib/gordiehowe/compiler/batch.h`,
`BatchKernel::reduce`; `field_skip.h`, `MaskedFieldSkip` with `linear_terminal`, `selector_free`)
for ONE relation `R` of degree at most `D` on `k` operands (`MonoRelation K k D`), as a masked
reduction (`maskedReductionLin`) with no product rows (`Q := Empty`).

Moves (`phaseLin`):

| Move | Sender | Value | error |
|---|---|---|---|
| `ρ ∈ K^n` | verifier | zerocheck point (`pointSpec`) | `pointError` |
| skip message | prover | `(D − 1)(w − 1)` masked values | |
| `r_s ∈ K` | verifier | skip challenge | `D(w − 1)/|K|` (`rEvent`) |
| round `i` | prover, verifier | `q_1, …, q_D` masked, then `s_i` | `D/|K|` (`sfRule`) |
| `d` | prover | `E_k(x, p) − p_{D,k}`, one per move, `D − 1` moves | |
| `r ∈ Ch` | verifier | terminal challenge, `e : Ch ↪ K` | `D/|Ch|` (`LinBad`) |
| `m` | prover | `x + r p` | |
| `u ∈ K^k` | verifier | opening scalars | `1/|K|` (`OpenBad`) |

The zerocheck point is drawn in one move (error `n/|K|`) or one coordinate per move (error
`1/|K|` per coordinate).

Not modelled: a merged batch (`parts > 1`: the statement takes one relation, so no `batch.gamma`)
and the prefixed claim form. The bit phase replaces the opening claim (`openingClaimLin`, pad scale
`r`) as in the existing batch; `p_top` does not occur in it.
-/

namespace GordieHowe.BatchedZerocheck.Linear

open IOP IOP.ProtocolSpec IOP.CausalTranscript GKR.Schedule GKR.ClaimEvaluation
  Sumcheck.FieldSkip
open HashCircuit.Skip (alt alt_fintype alt_decidableEq alt_nonempty alt_challengeInhabited)
open GordieHowe.RealizedProgram (BatchPoint)
open scoped NNReal

/-! ### The phase and its errors -/

section Phase

variable (K Ch : Type) (D w n k : ℕ) (pt : BatchPoint)

/-- The number of moves of the batch under the linear terminal of degree `D` with the point in the
form `pt`. -/
abbrev lengthLin : ℕ :=
  pointLength n pt + (1 + (1 + (roundLength n + (coordLength (D - 1) + (1 + (1 + 1))))))

/-- **The batch under the linear terminal** of degree `D` with the zerocheck point in the form
`pt`: the point `ρ` (`pointSpec`), the skip message of `(D − 1)(w − 1)` values, `r_s`, the `n`
rounds of `D` coefficients, the `D − 1` values `d` one per move (`msgMoves`, the C++
`write_middles`), the terminal challenge `r ∈ Ch`, the `k`
masked operands, then `u`. With no rounds (`n = 0`)
the point in one move is the challenge of type `Fin 0 → K`, which has one value (error `0`), and
the point by coordinates has no move. -/
def phaseLin : ProtocolSpec (lengthLin D n pt) :=
  pointSpec K n pt ++ (one .P_to_V (Fin ((D - 1) * (w - 1)) → K) ++
    (one .V_to_P K ++ (alt (Fin D → K) K n ++ (msgMoves K (D - 1) ++ (one .V_to_P Ch ++
      (one .P_to_V (Fin k → K) ++ one .V_to_P (Fin k → K)))))))

variable {K Ch}

/-- The challenge types of the phase are finite. -/
instance phaseLin_fintype [Fintype K] [Fintype Ch] :
    ∀ i : (phaseLin K Ch D w n k pt).ChallengeIdx,
      Fintype ((phaseLin K Ch D w n k pt).Challenge i) :=
  appendFintype (pointSpec_fintype K n pt) (appendFintype one_fintype (appendFintype one_fintype
    (appendFintype (alt_fintype (Fin D → K) K n) (appendFintype (msgMoves_fintype K (D - 1))
      (appendFintype one_fintype
      (appendFintype one_fintype one_fintype))))))

/-- The challenge types of the phase have decidable equality. -/
instance phaseLin_decidableEq [DecidableEq K] [DecidableEq Ch] :
    ∀ i : (phaseLin K Ch D w n k pt).ChallengeIdx,
      DecidableEq ((phaseLin K Ch D w n k pt).Challenge i) :=
  @append_challenge_decidableEq _ _ _ _ (pointSpec_decidableEq K n pt)
    (@append_challenge_decidableEq _ _ _ _ one_decidableEq
      (@append_challenge_decidableEq _ _ _ _ one_decidableEq
        (@append_challenge_decidableEq _ _ _ _ (alt_decidableEq (Fin D → K) K n)
          (@append_challenge_decidableEq _ _ _ _ (msgMoves_decidableEq K (D - 1))
            (@append_challenge_decidableEq _ _ _ _ one_decidableEq
              (@append_challenge_decidableEq _ _ _ _ one_decidableEq one_decidableEq))))))

/-- The challenge types of the phase are nonempty. -/
instance phaseLin_nonempty [Field K] [Nonempty Ch] :
    ∀ i : (phaseLin K Ch D w n k pt).ChallengeIdx,
      Nonempty ((phaseLin K Ch D w n k pt).Challenge i) :=
  haveI : Nonempty K := ⟨0⟩
  @append_challenge_nonempty _ _ _ _ (pointSpec_nonempty K n pt)
    (@append_challenge_nonempty _ _ _ _ one_nonempty
      (@append_challenge_nonempty _ _ _ _ one_nonempty
        (@append_challenge_nonempty _ _ _ _ (alt_nonempty (Fin D → K) K n)
          (@append_challenge_nonempty _ _ _ _ (msgMoves_challengeNonempty K (D - 1))
            (@append_challenge_nonempty _ _ _ _ one_nonempty
              (@append_challenge_nonempty _ _ _ _ one_nonempty one_nonempty))))))

/-- The default challenges of the phase. -/
instance phaseLin_inhabited [Field K] [Inhabited Ch] :
    ∀ i : (phaseLin K Ch D w n k pt).ChallengeIdx,
      Inhabited ((phaseLin K Ch D w n k pt).Challenge i) :=
  @append_challenge_inhabited _ _ _ _ (pointSpec_inhabited K n pt)
    (@append_challenge_inhabited _ _ _ _ one_P_to_V_inhabited
      (@append_challenge_inhabited _ _ _ _ inferInstance
        (@append_challenge_inhabited _ _ _ _ (alt_challengeInhabited (Fin D → K) K n)
          (@append_challenge_inhabited _ _ _ _ (msgMoves_challengeInhabited K (D - 1))
            (@append_challenge_inhabited _ _ _ _ inferInstance
              (@append_challenge_inhabited _ _ _ _ one_P_to_V_inhabited
                inferInstance))))))

/-- The message types of the phase are finite. -/
instance phaseLin_typeFintype [Fintype K] [Fintype Ch] :
    ∀ i, Fintype ((phaseLin K Ch D w n k pt).Type i) :=
  @ProtocolSpec.appendTypeFintype _ _ _ _ (pointSpec_typeFintype K n pt)
    (@ProtocolSpec.appendTypeFintype _ _ _ _ one_typeFintype
      (@ProtocolSpec.appendTypeFintype _ _ _ _ one_typeFintype
        (@ProtocolSpec.appendTypeFintype _ _ _ _ (alt_typeFintype n)
          (@ProtocolSpec.appendTypeFintype _ _ _ _ (msgMoves_typeFintype K (D - 1))
            (@ProtocolSpec.appendTypeFintype _ _ _ _ one_typeFintype
              (@ProtocolSpec.appendTypeFintype _ _ _ _ one_typeFintype one_typeFintype))))))

/-- The message types of the phase are nonempty. -/
instance phaseLin_typeNonempty [Field K] [Nonempty Ch] :
    ∀ i, Nonempty ((phaseLin K Ch D w n k pt).Type i) :=
  haveI : Nonempty K := ⟨0⟩
  @ProtocolSpec.appendTypeNonempty _ _ _ _ (pointSpec_typeNonempty K n pt)
    (@ProtocolSpec.appendTypeNonempty _ _ _ _ one_typeNonempty
      (@ProtocolSpec.appendTypeNonempty _ _ _ _ one_typeNonempty
        (@ProtocolSpec.appendTypeNonempty _ _ _ _ (alt_typeNonempty n)
          (@ProtocolSpec.appendTypeNonempty _ _ _ _ (msgMoves_typeNonempty K (D - 1))
            (@ProtocolSpec.appendTypeNonempty _ _ _ _ one_typeNonempty
              (@ProtocolSpec.appendTypeNonempty _ _ _ _ one_typeNonempty one_typeNonempty))))))

variable (K Ch)

/-- **The errors of the batch under the linear terminal**, per challenge, for a relation of
degree at most `D`: the point's (`pointError`: `n/|K|` at `ρ` in one move, `1/|K|` at each
coordinate); the degree over the field size at the skip and at each selector-free round,
`D(w − 1)/|K|` at `r_s` and `D/|K|` at each `s_i`; `D/|Ch|` at the terminal challenge (a nonzero
polynomial of degree at most `D` in `r`); `1/|K|` at `u`; `0` at the prover moves, which have no
challenge. -/
noncomputable def errorLin [Fintype K] [Fintype Ch] :
    (phaseLin K Ch D w n k pt).ChallengeIdx → ℝ≥0 :=
  appendError (pointError K n pt) (appendError (fun _ => 0)
    (appendError (fun _ => ((D * (w - 1) : ℕ) : ℝ≥0) / Fintype.card K)
      (appendError (fun _ => (D : ℝ≥0) / Fintype.card K) (appendError (fun _ => 0)
        (appendError (fun _ => (D : ℝ≥0) / Fintype.card Ch) (appendError (fun _ => 0)
          fun _ => 1 / Fintype.card K))))))

/-- A full transcript of the phase. -/
abbrev FullLin := (phaseLin K Ch D w n k pt).Transcript (Fin.last (lengthLin D n pt))

variable {K Ch D w n k pt}

/-- The zerocheck point. -/
def rhoOf (tr : FullLin K Ch D w n k pt) : Fin n → K := pointOf pt tr.left
/-- The sent skip values. -/
def skipOf (tr : FullLin K Ch D w n k pt) : Fin ((D - 1) * (w - 1)) → K := oneValue tr.right.left
/-- The skip challenge. -/
def rsOf (tr : FullLin K Ch D w n k pt) : K := oneValue tr.right.right.left
/-- The rounds' part of the transcript. -/
def roundsOf (tr : FullLin K Ch D w n k pt) :
    (alt (Fin D → K) K n).Transcript (Fin.last (roundLength n)) :=
  tr.right.right.right.left
/-- The sent `d`. -/
def dOf (tr : FullLin K Ch D w n k pt) : Fin (D - 1) → K :=
  msgMovesOf (D - 1) tr.right.right.right.right.left
/-- The terminal challenge. -/
def rOf (tr : FullLin K Ch D w n k pt) : Ch := oneValue tr.right.right.right.right.right.left
/-- The sent masked operands. -/
def mOf (tr : FullLin K Ch D w n k pt) : Fin k → K :=
  oneValue tr.right.right.right.right.right.right.left
/-- The opening scalars. -/
def uOf (tr : FullLin K Ch D w n k pt) : Fin k → K :=
  oneValue tr.right.right.right.right.right.right.right

/-- **The round messages**, round `0` first. -/
def roundsMsgs {M F : Type} : (m : ℕ) → (alt M F m).Transcript (Fin.last (roundLength m)) →
    Fin m → M
  | 0, _ => Fin.elim0
  | m + 1, tr => Fin.cons (oneValue tr.left) (roundsMsgs m tr.right.right)

/-- **The round challenges**, round `0` first. -/
def roundsChs {M F : Type} : (m : ℕ) → (alt M F m).Transcript (Fin.last (roundLength m)) →
    Fin m → F
  | 0, _ => Fin.elim0
  | m + 1, tr => Fin.cons (oneValue tr.right.left) (roundsChs m tr.right.right)

end Phase

/-! ### The cells and the rows -/

section Rows

variable {K : Type} [Field K] {Ch : Type} (e : Ch ↪ K) {ι V Pub : Type} {D w n k : ℕ}
  (dom : SkipPoints K w D)

/-- **The committed cells of a batch's pads under the linear terminal** (`MaskedFieldSkip::Layout`):
the skip pads, `D` per round, the `k` operand pads, the `D − 1` masks `p_D` of `d`, and the
unconstrained `p_top`. -/
structure PadCellsLin (ι : Type) (D w n k : ℕ) where
  /-- The pad of each skip value. -/
  skip : Fin ((D - 1) * (w - 1)) → ι
  /-- The pads of each round's `D` coefficients. -/
  rounds : Fin n → Fin D → ι
  /-- The operand pads `p_j`. -/
  terminal : Fin k → ι
  /-- The masks `p_{D,k}` of `d` (`middle_pad`). -/
  pD : Fin (D - 1) → ι
  /-- The top cell (`top_pad`), `Q_D(p)` for an honest prover, under no constraint. -/
  pTop : ι

/-- **The pads' selector-free claim** as an affine form on the cells: the skip pads at the skip
challenge's Lagrange weights, then `Σ_i Σ_d (s_i^d − ρ_i) P_{i,d}`. -/
def padClaimForm (pc : PadCellsLin ι D w n k) (ρ : Fin n → K) (rs : K) (s : Fin n → K) :
    AffineForm K ι :=
  BatchedZerocheck.skipClaimForm dom rfl pc.skip rs +
    AffineForm.sumFin fun i : Fin n => AffineForm.sumFin fun d : Fin D =>
      (s i ^ (d.val + 1) - ρ i) • AffineForm.var (pc.rounds i d)

/-- **The sent selector-free claim** after the rounds: the skip claim of the sent skip values, then
`sfStep` per round. -/
def sentClaim {pt : BatchPoint} (tr : FullLin K Ch D w n k pt) : K :=
  sfClaims (dom.skipClaim (skipOf tr) (rsOf tr)) (rhoOf tr) (roundsMsgs n (roundsOf tr))
    (roundsChs n (roundsOf tr)) (Fin.last n)

variable (R : MonoRelation K k D)

/-- **The terminal row** (`rows_of`, selector-free; `linear_check`):
`c − Q(m) + Σ_k r^k (d_k + p_{D,k}) + r^D p_top = 0`, with `c` the sent claim minus the pads'
claim. -/
def terminalRowLin {pt : BatchPoint} (pc : PadCellsLin ι D w n k)
    (tr : FullLin K Ch D w n k pt) : AffineForm K ι :=
  AffineForm.ofConst (sentClaim dom tr - R.eval (mOf tr) +
      ∑ j : Fin (D - 1), e (rOf tr) ^ (j.val + 1) * dOf tr j) -
    padClaimForm dom pc (rhoOf tr) (rsOf tr) (roundsChs n (roundsOf tr)) +
    AffineForm.sumFin (fun j : Fin (D - 1) => e (rOf tr) ^ (j.val + 1) • AffineForm.var (pc.pD j)) +
    e (rOf tr) ^ D • AffineForm.var pc.pTop

/-- **The opening claim** on the logical coordinates (`opening_row` with `pad_scale = r`):
`Σ_j u_j (m_j − r P_j)` minus the operand map's adjoint at `(s, r_s, u)`. The bit phase takes this
claim as its input claim in place of the row. -/
def openingClaimLin {pt : BatchPoint} (M : OperandMap dom Pub V n k)
    (pc : PadCellsLin ι D w n k) (Lv : Level K ι V) (p : Pub) (tr : FullLin K Ch D w n k pt) :
    AffineForm K V :=
  AffineForm.sumFin (fun j => uOf tr j • (AffineForm.ofConst (mOf tr j) -
      e (rOf tr) • AffineForm.var (Lv.cell (pc.terminal j)))) -
    M.adjoint p (roundsChs n (roundsOf tr)) (rsOf tr) (uOf tr)

variable [Fintype ι] [Fintype K] [DecidableEq K] [Fintype Ch] [DecidableEq Ch] [Inhabited Ch]
  (Pub)

/-- **The batch under the linear terminal as a masked reduction**: the phase, the terminal row on
the cells, no product rows, and the opening claim on the logical coordinates.

Running time: the verifier's rows, linear in the batch's messages and the operand map's adjoint.
This running time is argued here, not proved in Lean. -/
def maskedReductionLin (pt : BatchPoint) (M : OperandMap dom Pub V n k)
    (pc : PadCellsLin ι D w n k) (Lv : Level K ι V) :
    FieldProof.MaskedReduction K ι Pub (ι → K) id V 1 where
  n := lengthLin D n pt
  spec := phaseLin K Ch D w n k pt
  Lin := Unit
  linear _ tr _ := terminalRowLin e dom R pc tr
  Q := Empty
  products := ⟨Empty.elim⟩
  claims p tr _ := openingClaimLin e dom M pc Lv p tr

/-- The message types of the batch are finite. -/
instance maskedReductionLin_typeFintype (pt : BatchPoint) (M : OperandMap dom Pub V n k)
    (pc : PadCellsLin ι D w n k) (Lv : Level K ι V) :
    ∀ i, Fintype ((maskedReductionLin e Pub dom R pt M pc Lv).spec.Type i) :=
  phaseLin_typeFintype D w n k pt

/-- The message types of the batch are nonempty. -/
instance maskedReductionLin_typeNonempty (pt : BatchPoint) (M : OperandMap dom Pub V n k)
    (pc : PadCellsLin ι D w n k) (Lv : Level K ι V) :
    ∀ i, Nonempty ((maskedReductionLin e Pub dom R pt M pc Lv).spec.Type i) :=
  phaseLin_typeNonempty D w n k pt

variable {Pub}

/-- **The relation the batch proves** on the cells at public input `p`: the relation on every
instance of the operands of the logical assignment. No condition on the pads: `p_top` is under
no constraint. -/
def SatLin (M : OperandMap dom Pub V n k) (Lv : Level K ι V) (p : Pub) (x : ι → K) : Prop :=
  ∀ row c, R.eval (M.ops p (Lv.view x) row c) = 0

end Rows

end GordieHowe.BatchedZerocheck.Linear
