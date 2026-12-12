-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.Sound
public import GordieHowe.Model.IOP.ValueFamily
public import GordieHowe.ProofSystem.FieldProof.UniformSim

@[expose] public section

/-!
# The honest batch under the linear terminal

The honest prover of `MaskedFieldSkip::prove` with the linear terminal as a causal transcript
family on the operands and the free pads (`FreeLin`: the skip pads, the rounds' pads, the operand
pads `p` and the masks `p_D`; `p_top` is the determined cell `top R p`):

* the skip values at the skip domain's extra points (`zeroEval`) plus their pads;
* each selector-free round sends its `D` coefficients (`roundMsg`) plus their pads and folds
  every operand table at its challenge in the multilinear basis (`sfRoundsProver`);
* the terminal sends `d = E(x, p) − p_D` (`cross`, `D − 1` values), and after `r` the masked
  operands `x + r p` (`termLinProver`), `x` the folded tables.

Completeness (`outHolds_honestLin`) holds at every challenge. The family is a value family in
the free pads for nonzero terminal challenges (`valuesBijective_honestLin`, the shear
`(p, p_D) ↦ (E(x, p) − p_D, p)` and `p ↦ x + r p`), so the honest prover at the zero operands is a
simulator (`simLin`) and the batch is perfectly hiding (`hvzkLin`).
-/

namespace GordieHowe.BatchedZerocheck.Linear

open IOP IOP.ProtocolSpec IOP.CausalTranscript GKR.Schedule GKR.ClaimEvaluation Sumcheck
  Sumcheck.FieldSkip
open HashCircuit.Skip (alt)
open GordieHowe.RealizedProgram (BatchPoint)
open scoped NNReal

variable {K : Type} [Field K] {Ch : Type} (e : Ch ↪ K) {D w n k : ℕ} (R : MonoRelation K k D)

/-- **The free pads**: the skip pads, the rounds' pads, and `(p, p_D)`. `p_top` is determined:
`top R p`. -/
abbrev FreeLin (K : Type) (D w n k : ℕ) :=
  (Fin ((D - 1) * (w - 1)) → K) × (Fin n → Fin D → K) × ((Fin k → K) × (Fin (D - 1) → K))

/-- **The honest selector-free rounds** on the operand tables `T` with the rounds' pads `s`: each
round sends its `D` coefficients plus their pads and folds every operand table at its challenge
(the multilinear fold of the low bit, `foldTables`).

Running time: per round a pass over the `k` tables (`lineCoeff` and folds), linear in their
size. This running time is argued here, not proved in Lean. -/
def sfRoundsProver : (m : ℕ) → (Fin m → K) → (Fin (2 ^ m) → Fin k → K) →
    (Fin m → Fin D → K) → CausalTranscript (alt (Fin D → K) K m)
  | 0, _, _, _ => empty _
  | m + 1, ρ, T, s =>
    (msgT (roundMsg R ρ T + s 0)).append fun _ =>
      (chT K).append fun tz => sfRoundsProver m (Fin.tail ρ) (foldTables (oneValue tz) T)
        (Fin.tail s)

/-- **The honest linear terminal after `d`**: the challenge, the masked operands `x + r p`, then
`u`.

Running time: `k` products. This running time is argued here, not proved in Lean. -/
def termLinAfter (x p : Fin k → K) :
    CausalTranscript (one .V_to_P Ch ++ (one .P_to_V (Fin k → K) ++ one .V_to_P (Fin k → K))) :=
  (chT Ch).append fun tr => (msgT (x + e (oneValue tr) • p)).append fun _ => chT (Fin k → K)

/-- **The honest linear terminal** on the true terminal `x` with the pads `(p, p_D)`: `d = E(x, p)
− p_D`, then `termLinAfter`.

Running time: one `cross` and `k` products. This running time is argued here, not proved in
Lean. -/
def termLinProver (x : Fin k → K) (pp : (Fin k → K) × (Fin (D - 1) → K)) :
    CausalTranscript (msgMoves K (D - 1) ++ (one .V_to_P Ch ++
      (one .P_to_V (Fin k → K) ++ one .V_to_P (Fin k → K)))) :=
  (msgMovesT (D - 1) (cross R x pp.1 - pp.2)).append fun _ => termLinAfter e x pp.1

variable (dom : SkipPoints K w D) (pt : BatchPoint)

/-- The honest skip values at the skip domain's extra points, by field operations:
`S(p) = Σ_b eq(ρ, b) R(Σ_z L_z(p) ops(b, z))` (`MaskedFieldSkip::prove`). -/
def skipValues (ops : Operands K w n k) (ρ : Fin n → K) : Fin ((D - 1) * (w - 1)) → K :=
  fun j => ∑ b : Fin (2 ^ n), PackedClaim.eqPt ρ b.val *
    R.eval (fun l => dom.interpEval (fun z => ops b z l) (dom.point (Sum.inr j)))

/-- The honest skip values are the zerocheck polynomial's values at the extra points. -/
theorem skipValues_eq (ops : Operands K w n k) (ρ : Fin n → K) (j : Fin ((D - 1) * (w - 1))) :
    skipValues R dom ops ρ j = zeroEval R.toRelation ops dom ρ (dom.point (Sum.inr j)) := by
  simp only [skipValues, zeroEval, MonoRelation.eval_toRelation]

/-- **The honest batch under the linear terminal** on the operands `ops` with the free pads `v`:
the skip values plus their pads, the selector-free rounds on the operand tables at `r_s`, and the
linear terminal on the folded tables.

Running time: the skip values, the rounds and the terminal: linear in the operands. This running
time is argued here, not proved in Lean. -/
def honestLin (ops : Operands K w n k) (v : FreeLin K D w n k) :
    CausalTranscript (phaseLin K Ch D w n k pt) :=
  (pointT K n pt).append fun tρ =>
    (msgT (skipValues R dom ops (pointOf pt tρ) + v.1)).append fun _ =>
    (chT K).append fun trs =>
      (sfRoundsProver R n (pointOf pt tρ) (skipTables dom ops (oneValue trs)) v.2.1).append
        fun trr => termLinProver e R (fun l => foldAllMle n (roundsChs n trr)
          (fun b => skipTables dom ops (oneValue trs) b l)) v.2.2

/-! ### Value families -/

/-- **The honest rounds are a value family** in their pads. -/
theorem valuesBijective_sfRoundsProver : (m : ℕ) → (ρ : Fin m → K) →
    (T : Fin (2 ^ m) → Fin k → K) →
    ValuesBijective fun s : Fin m → Fin D → K => sfRoundsProver R m ρ T s
  | 0, _, _ =>
    ((valuesBijective_empty (alt (Fin D → K) K 0)).comp_equiv
      { toFun := fun _ => (), invFun := fun _ i => i.elim0,
        left_inv := fun _ => funext fun i => i.elim0, right_inv := fun _ => rfl }).congr
      fun _ _ => rfl
  | m + 1, ρ, T => by
    have h := valuesBijective_appendDep
      (fun q : Fin D → K => msgT (Equiv.addLeft (roundMsg R ρ T) q))
      (fun _ s => (chT K).append fun tz =>
        sfRoundsProver R m (Fin.tail ρ) (foldTables (oneValue tz) T) s)
      (valuesBijective_oneMessage_equiv _)
      fun _ => valuesBijective_oneChallenge_appendDep _ fun tz =>
        valuesBijective_sfRoundsProver m _ _
    exact (h.comp_equiv (Fin.consEquiv fun _ : Fin (m + 1) => Fin D → K).symm).congr
      fun _ _ => rfl

variable {e} in
/-- **The honest terminal is a value family** in its pads, for nonzero terminal challenges. -/
theorem valuesBijective_termLinProver (he : ∀ c, e c ≠ 0) (x : Fin k → K) :
    ValuesBijective fun pp : (Fin k → K) × (Fin (D - 1) → K) => termLinProver e R x pp := by
  let shear : (Fin k → K) × (Fin (D - 1) → K) ≃ (Fin (D - 1) → K) × (Fin k → K) :=
    { toFun := fun pp => (cross R x pp.1 - pp.2, pp.1)
      invFun := fun q => (q.2, cross R x q.2 - q.1)
      left_inv := fun pp => by simp
      right_inv := fun q => by simp }
  have hm : ∀ tr : (one .V_to_P Ch).Transcript (Fin.last 1),
      ValuesBijective fun p : Fin k → K =>
        (msgT (x + e (oneValue tr) • p)).append fun _ => chT (Fin k → K) := fun tr => by
    let sc : (Fin k → K) ≃ (Fin k → K) :=
      { toFun := fun p => x + e (oneValue tr) • p
        invFun := fun m => (e (oneValue tr))⁻¹ • (m - x)
        left_inv := fun p => by
          funext j
          simp [mul_comm, he (oneValue tr)]
        right_inv := fun m => by
          funext j
          simp [mul_inv_cancel_left₀ (he (oneValue tr))] }
    have h := valuesBijective_appendDep (fun p : Fin k → K => msgT (sc p))
      (fun _ (_ : Unit) => chT (Fin k → K)) (valuesBijective_oneMessage_equiv sc)
      fun _ => valuesBijective_chT _
    exact (h.comp_equiv (Equiv.prodPUnit (Fin k → K)).symm).congr fun _ _ => rfl
  have h := valuesBijective_appendDep (fun d : Fin (D - 1) → K => msgMovesT (D - 1) d)
    (fun _ p => termLinAfter e x p) (valuesBijective_msgMovesT (D - 1))
    fun _ => valuesBijective_oneChallenge_appendDep _ hm
  exact (h.comp_equiv shear).congr fun _ _ => rfl

variable {e} in
/-- **The honest batch is a value family** in its free pads, for nonzero terminal challenges. -/
theorem valuesBijective_honestLin (he : ∀ c, e c ≠ 0) (ops : Operands K w n k) :
    ValuesBijective fun v : FreeLin K D w n k => honestLin e R dom pt ops v := by
  refine valuesBijective_pointT_appendDep pt _ fun tρ => ?_
  have h := valuesBijective_appendDep
    (fun sk : Fin ((D - 1) * (w - 1)) → K =>
      msgT (Equiv.addLeft (skipValues R dom ops (pointOf pt tρ)) sk))
    (fun _ (q : (Fin n → Fin D → K) × ((Fin k → K) × (Fin (D - 1) → K))) =>
      (chT K).append fun trs =>
      (sfRoundsProver R n (pointOf pt tρ) (skipTables dom ops (oneValue trs)) q.1).append
        fun trr => termLinProver e R (fun l => foldAllMle n (roundsChs n trr)
          (fun b => skipTables dom ops (oneValue trs) b l)) q.2)
    (valuesBijective_oneMessage_equiv _)
    fun _ => valuesBijective_oneChallenge_appendDep _ fun trs =>
      valuesBijective_appendDep _ _ (valuesBijective_sfRoundsProver R n _ _)
        fun _ => valuesBijective_termLinProver R he _
  exact h.congr fun _ _ => rfl

/-! ### Completeness -/

/-- The selector-free update from the claim read off a round polynomial is its value. -/
theorem sfStep_read_tableRound {m : ℕ} (ρ : Fin (m + 1) → K) (T : Fin (2 ^ (m + 1)) → Fin k → K)
    (z : K) : sfStep (ρ 0) z ((sfRule (D := D) (ρ 0)).read (tableRound R ρ T))
      (roundMsg R ρ T) = (tableRound R ρ T).eval z := by
  rw [roundMsg_eq]
  exact sfStep_coeff _ _ (natDegree_tableRound_le R ρ T)

/-- **The honest rounds take the true claim to the relation at the folded tables.** -/
theorem tableRoundsOut_sfRoundsProver : (m : ℕ) → (ρ : Fin m → K) →
    (T : Fin (2 ^ m) → Fin k → K) → (s : Fin m → Fin D → K) → (c : K) →
    c = tableClaim R m ρ T → (ch : (alt (Fin D → K) K m).Challenges) →
    tableRoundsOut R m ρ T s c ((sfRoundsProver R m ρ T s).transcript ch)
  | 0, ρ, T, s, c, hc, ch => by
    rw [tableRoundsOut, ← tableClaim_zero R ρ T]
    exact hc
  | m + 1, ρ, T, s, c, hc, ch => by
    have h2 : ((sfRoundsProver R (m + 1) ρ T s).transcript ch).right =
        ((chT K).append fun tz => sfRoundsProver R m (Fin.tail ρ)
          (foldTables (oneValue tz) T) (Fin.tail s)).transcript ch.right :=
      append_right _ _ ch
    have h1 : ((sfRoundsProver R (m + 1) ρ T s).transcript ch).left =
        (msgT (roundMsg R ρ T + s 0)).transcript ch.left :=
      append_left _ _ ch
    have h3 : ((sfRoundsProver R (m + 1) ρ T s).transcript ch).right.left =
        (chT K).transcript ch.right.left := by
      rw [h2]
      exact append_left _ _ _
    have h4 : ((sfRoundsProver R (m + 1) ρ T s).transcript ch).right.right =
        (sfRoundsProver R m (Fin.tail ρ) (foldTables (oneValue ((chT K).transcript ch.right.left))
          T) (Fin.tail s)).transcript ch.right.right := by
      rw [h2]
      exact append_right _ _ _
    rw [tableRoundsOut, h4, h3, h1]
    refine tableRoundsOut_sfRoundsProver m _ _ _ _ ?_ _
    have he : effMsg (oneValue ((msgT (roundMsg R ρ T + s 0)).transcript ch.left)) (s 0) =
        roundMsg R ρ T :=
      add_sub_cancel_right _ _
    rw [he, hc, ← read_tableRound R ρ T, sfStep_read_tableRound, eval_tableRound]

/-- **The honest skip values' claim is the claim on the operand tables**, when the relation
holds. -/
theorem skipClaim_skipValues [NeZero D] (ops : Operands K w n k) (hz : Holds R.toRelation ops)
    (ρ : Fin n → K) (rs : K) :
    dom.skipClaim (skipValues R dom ops ρ) rs = tableClaim R n ρ (skipTables dom ops rs) := by
  rw [tableClaim_skipTables]
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw
    rw [← zeroEval_eq]
    simp only [SkipPoints.skipClaim, zeroEval, SkipPoints.interpEval, Finset.univ_eq_empty,
      Finset.sum_empty]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    rw [show (fun _ : Fin k => (0 : K)) = 0 from rfl, R.toRelation.eval_zero_Q, mul_zero]
  · have : NeZero w := ⟨by omega⟩
    rw [show skipValues R dom ops ρ = (honest R.toRelation ops dom ⟨ρ, rs, fun _ => 0,
      fun _ => 0⟩).skip from funext (skipValues_eq R dom ops ρ), dom.skipClaim_eq,
      skipPoly_honest R.toRelation ops dom hz]

variable {ι V Pub : Type} [NeZero D] [Fintype ι] [Fintype K] [DecidableEq K] [Fintype Ch]
  [DecidableEq Ch] [Inhabited Ch]

/-- **The cells commit the logical assignment and the batch's pads**: the pad cells hold the free
pads, `p_top` holds `top R p`, and the operands of the logical assignment are the honest
assignment's. -/
structure CommitsLin (M : OperandMap dom Pub V n k) (pc : PadCellsLin ι D w n k)
    (Lv : Level K ι V) (p : Pub) (z : V → K) (v : FreeLin K D w n k) (x : ι → K) : Prop where
  /-- The skip pads. -/
  skip : ∀ j, x (pc.skip j) = v.1 j
  /-- The rounds' pads. -/
  rounds : ∀ i d, x (pc.rounds i d) = v.2.1 i d
  /-- The operand pads. -/
  terminal : ∀ j, x (pc.terminal j) = v.2.2.1 j
  /-- The masks of `d`. -/
  pD : ∀ j, x (pc.pD j) = v.2.2.2 j
  /-- The top cell (`fill_pads`). -/
  pTop : x pc.pTop = top R v.2.2.1
  /-- The operands are the honest assignment's. -/
  ops : M.ops p (Lv.view x) = M.ops p z

/-- **Completeness**: on a logical assignment whose operands satisfy the relation, with cells that
commit it and the pads, the honest transcript's output holds, at every challenge (`r = 0`
included). -/
theorem outHolds_honestLin (M : OperandMap dom Pub V n k) (pc : PadCellsLin ι D w n k)
    (Lv : Level K ι V) (p : Pub) (z : V → K) (hz : ∀ row c, R.eval (M.ops p z row c) = 0)
    (v : FreeLin K D w n k) (x : ι → K) (hx : CommitsLin R dom M pc Lv p z v x)
    (ch : (phaseLin K Ch D w n k pt).Challenges) :
    (maskedReductionLin e Pub dom R pt M pc Lv).OutHolds Lv.view p
      ((honestLin e R dom pt (M.ops p z) v).transcript ch) x := by
  set ops := M.ops p z
  set tr := (honestLin e R dom pt ops v).transcript ch
  have hH : Holds R.toRelation ops := (MonoRelation.holds_toRelation_iff R ops).mpr hz
  set ρ := pointOf pt ((pointT K n pt).transcript ch.left)
  set rs := oneValue ((chT K).transcript ch.right.right.left)
  set T := skipTables dom ops rs
  set trr := (sfRoundsProver R n ρ T v.2.1).transcript ch.right.right.right.left
  set xt : Fin k → K := fun l => foldAllMle n (roundsChs n trr) (fun b => T b l)
  set r := e (oneValue ((chT Ch).transcript ch.right.right.right.right.right.left))
  have e0 : tr.left = (pointT K n pt).transcript ch.left := append_left _ _ ch
  have e1 : tr.right = ((msgT (skipValues R dom ops ρ + v.1)).append fun _ =>
      (chT K).append fun trs =>
        (sfRoundsProver R n ρ (skipTables dom ops (oneValue trs)) v.2.1).append fun trr =>
          termLinProver e R (fun l => foldAllMle n (roundsChs n trr)
            (fun b => skipTables dom ops (oneValue trs) b l)) v.2.2).transcript ch.right :=
    append_right _ _ ch
  have e1l : tr.right.left = (msgT (skipValues R dom ops ρ + v.1)).transcript ch.right.left := by
    rw [e1]
    exact append_left _ _ _
  have e2 : tr.right.right = ((chT K).append fun trs =>
      (sfRoundsProver R n ρ (skipTables dom ops (oneValue trs)) v.2.1).append fun trr =>
        termLinProver e R (fun l => foldAllMle n (roundsChs n trr)
          (fun b => skipTables dom ops (oneValue trs) b l)) v.2.2).transcript ch.right.right := by
    rw [e1]
    exact append_right _ _ _
  have e2l : tr.right.right.left = (chT K).transcript ch.right.right.left := by
    rw [e2]
    exact append_left _ _ _
  have e3 : tr.right.right.right = ((sfRoundsProver R n ρ T v.2.1).append fun trr =>
      termLinProver e R (fun l => foldAllMle n (roundsChs n trr) (fun b => T b l))
        v.2.2).transcript ch.right.right.right := by
    rw [e2]
    exact append_right _ _ _
  have e3l : tr.right.right.right.left = trr := by
    rw [e3]
    exact append_left _ _ _
  have e4 : tr.right.right.right.right =
      (termLinProver e R xt v.2.2).transcript ch.right.right.right.right := by
    rw [e3]
    exact append_right _ _ _
  have e4l : tr.right.right.right.right.left =
      (msgMovesT (D - 1) (cross R xt v.2.2.1 - v.2.2.2)).transcript
        ch.right.right.right.right.left := by
    rw [e4]
    exact append_left _ _ _
  have e5 : tr.right.right.right.right.right =
      (termLinAfter e xt v.2.2.1).transcript ch.right.right.right.right.right := by
    rw [e4]
    exact append_right _ _ _
  have e5l : tr.right.right.right.right.right.left =
      (chT Ch).transcript ch.right.right.right.right.right.left := by
    rw [e5]
    exact append_left _ _ _
  have e6 : tr.right.right.right.right.right.right =
      ((msgT (xt + r • v.2.2.1)).append fun _ => chT (Fin k → K)).transcript
        ch.right.right.right.right.right.right := by
    rw [e5]
    exact append_right _ _ _
  have e6l : tr.right.right.right.right.right.right.left =
      (msgT (xt + r • v.2.2.1)).transcript ch.right.right.right.right.right.right.left := by
    rw [e6]
    exact append_left _ _ _
  have hρ : rhoOf tr = ρ := congrArg (pointOf pt) e0
  have hskip : skipOf tr = skipValues R dom ops ρ + v.1 := congrArg oneValue e1l
  have hrs : rsOf tr = rs := congrArg oneValue e2l
  have hrounds : roundsOf tr = trr := e3l
  have hd : dOf tr = cross R xt v.2.2.1 - v.2.2.2 :=
    (congrArg (msgMovesOf (D - 1)) e4l).trans (msgMovesOf_msgMovesT _ _ _)
  have hr : e (rOf tr) = r := congrArg (fun t => e (oneValue t)) e5l
  have hm : mOf tr = xt + r • v.2.2.1 := congrArg oneValue e6l
  have hxt : (fun l => evalTable (fun b => T b l) (roundsChs n trr)) = xt := by
    funext l
    exact (foldAllMle_eq _ _ _).symm
  have hpads : (fun i d => x (pc.rounds i d)) = v.2.1 :=
    funext fun i => funext fun d => hx.rounds i d
  have hsk : skipOf tr - (fun j => x (pc.skip j)) = skipValues R dom ops ρ := by
    rw [hskip]
    funext j
    simp [hx.skip j]
  have hcn : sentClaim dom tr -
      (padClaimForm dom pc (rhoOf tr) (rsOf tr) (roundsChs n (roundsOf tr))).eval x =
      R.eval xt := by
    rw [sentClaim_sub_padClaim, hsk, hpads, hρ, hrs, hrounds, ← hxt]
    refine (tableRoundsOut_iff R n _ _ _ _ _).mp ?_
    exact tableRoundsOut_sfRoundsProver R n ρ T v.2.1 _ (skipClaim_skipValues R dom ops hH ρ rs)
      ch.right.right.right.left
  have hq := eval_add_smul_eq R (NeZero.ne D) xt v.2.2.1 r
  refine ⟨⟨fun _ => ?_, fun q => q.elim⟩, fun _ => ?_⟩
  · show (terminalRowLin e dom R pc tr).eval x = 0
    simp only [terminalRowLin, AffineForm.eval_add, AffineForm.eval_sub,
      AffineForm.eval_ofConst, AffineForm.eval_smul, AffineForm.eval_var, AffineForm.eval_sumFin]
    rw [hr, hd, hm, hx.pTop, hq]
    simp only [hx.pD, Pi.sub_apply]
    have hsum : ∑ j : Fin (D - 1), r ^ (j.val + 1) * (cross R xt v.2.2.1 j - v.2.2.2 j) +
        ∑ j : Fin (D - 1), r ^ (j.val + 1) * v.2.2.2 j =
          ∑ j : Fin (D - 1), r ^ (j.val + 1) * cross R xt v.2.2.1 j := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linear_combination hcn + hsum
  · show (openingClaimLin e dom M pc Lv p tr).eval (Lv.view x) = 0
    simp only [openingClaimLin, AffineForm.eval_sub, AffineForm.eval_sumFin,
      AffineForm.eval_smul, AffineForm.eval_ofConst, AffineForm.eval_var, Lv.view_cell,
      M.eval_adjoint, batch]
    rw [hx.ops, trueTerminal_eq, hrs, hrounds, hr, hm, hxt]
    simp only [hx.terminal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_right,
      sub_self]

/-- **The simulator**: the honest prover at the zero operands.

Running time: that of `honestLin` on zero operands. This running time is argued here, not proved
in Lean. -/
def simLin (M : OperandMap dom Pub V n k) (pc : PadCellsLin ι D w n k) (Lv : Level K ι V) :
    (maskedReductionLin e Pub dom R pt M pc Lv).Sim where
  SimCoins := FreeLin K D w n k
  sim _ ch v := (honestLin e R dom pt 0 v).transcript ch

/-- **The honest batch under the linear terminal**: the prover on a logical assignment whose
operands satisfy the relation, with uniform free pads, simulated by `simLin` for terminal
challenges outside zero (`he` on the honest record only). -/
def maskedHonestLin (he : ∀ c, e c ≠ 0) (M : OperandMap dom Pub V n k)
    (pc : PadCellsLin ι D w n k) (Lv : Level K ι V) :
    (maskedReductionLin e Pub dom R pt M pc Lv).Honest Lv.view (V → K)
      (fun p z => ∀ row c, R.eval (M.ops p z row c) = 0) (simLin e R dom pt M pc Lv) where
  Pads := FreeLin K D w n k
  prover p z v := honestLin e R dom pt (M.ops p z) v
  Commits p z v x := CommitsLin R dom M pc Lv p z v x
  complete p z hz v x hx ch := outHolds_honestLin e R dom pt M pc Lv p z hz v x hx ch
  identDistrib _ _ ch := identDistrib_of_valuesBijective
    (valuesBijective_honestLin R dom pt he _) (valuesBijective_honestLin R dom pt he 0) ch

/-- **The batch under the linear terminal is honest-verifier zero knowledge with error `0`** with
respect to the uniform simulator, for terminal challenges outside zero. -/
theorem hvzkLin (he : ∀ c, e c ≠ 0) (M : OperandMap dom Pub V n k) (pc : PadCellsLin ι D w n k)
    (Lv : Level K ι V) : (maskedHonestLin e R dom pt he M pc Lv).UniformHVZK :=
  FieldProof.MaskedReduction.Honest.SimBijective.uniformHVZK fun _ =>
    valuesBijective_honestLin R dom pt he 0

end GordieHowe.BatchedZerocheck.Linear
