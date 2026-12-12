-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.Batch
public import GordieHowe.Model.IOP.PhaseReduction

@[expose] public section

/-!
# Soundness of the batch under the linear terminal

`maskedSoundLin`: the batch under the linear terminal (`maskedReductionLin`) is a round-by-round
reduction from the relation on the operands to its output, assembled phase by phase
(`ClaimReduction.seq`) with the states of the table below. With `ops` the operands of the
logical assignment, `x` the cells, effective values the sent values minus their pads:

| Move | Phase | Claim before | Claim after | Bad event | Error |
|---|---|---|---|---|---|
| `ρ` | `pointRed` | the relation holds | `S` vanishes on the skip domain | below | `pointError` |
| skip | `passRed` | | | | `0` |
| `r_s` | `chRed` | | `c₀ = Σ_b eq(ρ, b) R(T b)` | `rEvent` | `D(w−1)/|K|` |
| round `i` | `passRed`, `chRed` | `c_i = tableClaim` | the same, folded | `sfRule.Bad` | `D/|K|` |
| `d` | `passRed` | `c_n = R(x)` | | | `0` |
| `r` | `chRed` | | `TermAt` | `LinBad` | `D/|Ch|` |
| `m` | `passRed` | | `TermMsg` | | `0` |
| `u` | `chRed` | | `OpenOut` | `OpenBad` | `1/|K|` |

Here `S` is the zerocheck's polynomial `zeroPoly`, `T` the operand tables at `r_s`, `x` the true
terminal (the operands' multilinear extensions at `(s, r_s)`), and `OpenOut` is the terminal row
and the opening claim. No hypothesis on `e`: `r = 0` is never a bad terminal challenge. The
point's bad event is `rhoEvent` for the point in one move, and one per coordinate (`coordsRed`)
for the coordinates.
-/

namespace GordieHowe.BatchedZerocheck.Linear

open IOP IOP.ProtocolSpec GKR.Schedule GKR.ClaimEvaluation Sumcheck Sumcheck.FieldSkip
open HashCircuit.Skip (alt)
open GordieHowe.RealizedProgram (BatchPoint)
open scoped NNReal

variable {K : Type} [Field K] {k : ℕ}

/-! ### The selector-free rounds as a claim reduction -/

section Rounds

variable {D : ℕ} (R : MonoRelation K k D)

/-- The effective coefficients: the sent ones minus their pads. -/
def effMsg (q P : Fin D → K) : Fin D → K := q - P

/-- **The running claim after the rounds**, from the incoming effective claim `c`, with the
rounds' pad values `P`. -/
def sfRoundsVal : (m : ℕ) → (Fin m → K) → (Fin m → Fin D → K) → K →
    (alt (Fin D → K) K m).Transcript (Fin.last (roundLength m)) → K
  | 0, _, _, c, _ => c
  | m + 1, ρ, P, c, tr =>
    sfRoundsVal m (Fin.tail ρ) (Fin.tail P)
      (sfStep (ρ 0) (oneValue tr.right.left) c (effMsg (oneValue tr.left) (P 0))) tr.right.right

/-- **The output claim of the rounds**: the running claim is the relation at the folded tables,
round by round. -/
def tableRoundsOut : (m : ℕ) → (Fin m → K) → (Fin (2 ^ m) → Fin k → K) → (Fin m → Fin D → K) →
    K → (alt (Fin D → K) K m).Transcript (Fin.last (roundLength m)) → Prop
  | 0, _, T, _, c, _ => c = R.eval (T ⟨0, Nat.two_pow_pos 0⟩)
  | m + 1, ρ, T, P, c, tr =>
    tableRoundsOut m (Fin.tail ρ) (foldTables (oneValue tr.right.left) T) (Fin.tail P)
      (sfStep (ρ 0) (oneValue tr.right.left) c (effMsg (oneValue tr.left) (P 0))) tr.right.right

/-- **The output claim of the rounds** in closed form: the running claim is the relation at the
operands' multilinear extensions at the challenges. -/
theorem tableRoundsOut_iff : (m : ℕ) → (ρ : Fin m → K) → (T : Fin (2 ^ m) → Fin k → K) →
    (P : Fin m → Fin D → K) → (c : K) →
    (tr : (alt (Fin D → K) K m).Transcript (Fin.last (roundLength m))) →
    (tableRoundsOut R m ρ T P c tr ↔ sfRoundsVal m ρ P c tr =
      R.eval fun l => evalTable (fun b => T b l) (roundsChs m tr))
  | 0, _, T, _, _, tr => by
    rw [tableRoundsOut, sfRoundsVal]
    have h : (fun l => evalTable (fun b => T b l) (roundsChs 0 tr)) =
        T ⟨0, Nat.two_pow_pos 0⟩ := by
      funext l
      rw [← foldAllMle_eq, foldAllMle]
    rw [h]
  | m + 1, ρ, T, P, c, tr => by
    rw [tableRoundsOut, sfRoundsVal, tableRoundsOut_iff m]
    have h : (fun l => evalTable (fun b => foldTables (oneValue tr.right.left) T b l)
        (roundsChs m tr.right.right)) =
        fun l => evalTable (fun b => T b l) (roundsChs (m + 1) tr) := by
      funext l
      rw [evalTable_foldLowMle (fun b => T b l)]
      simp only [roundsChs, Fin.cons_zero, Fin.tail_cons, foldTables]
    rw [h]

variable [Fintype K] [DecidableEq K]

/-- **The selector-free rounds as a claim reduction**, with the properties of its claims: the
input claim gives `cl = tableClaim`, and `tableRoundsOut` gives the output claim; `D/|K|` per
round (`Rule.card_bad_le_of_natDegree_le`).

Running time: not an algorithm (a reduction of claims). -/
noncomputable def tableRoundsRed : (m : ℕ) → {Ctx : Type} → (ρ : Ctx → Fin m → K) →
    (T : Ctx → Fin (2 ^ m) → Fin k → K) → (P : Ctx → Fin m → Fin D → K) → (cl : Ctx → K) →
    {Rd : ClaimReduction (alt (Fin D → K) K m) Ctx (fun _ => (D : ℝ≥0) / Fintype.card K) //
      (∀ c, Rd.claim c → cl c = tableClaim R m (ρ c) (T c)) ∧
        ∀ c tr, tableRoundsOut R m (ρ c) (T c) (P c) (cl c) tr → Rd.claimOut c tr}
  | 0, _, ρ, T, P, cl =>
    ⟨passRed (alt (Fin D → K) K 0) _ (fun c => cl c = tableClaim R 0 (ρ c) (T c))
      (fun c tr => tableRoundsOut R 0 (ρ c) (T c) (P c) (cl c) tr)
      (fun c tr h => by rw [tableClaim_zero]; exact h), fun _ h => h, fun _ _ h => h⟩
  | m + 1, Ctx, ρ, T, P, cl =>
    let msg : AppendContext Ctx (one .P_to_V (Fin D → K)) → Fin D → K := fun c1 =>
      effMsg (oneValue c1.transcript) (P c1.ctx 0)
    let R₃ := tableRoundsRed m
      (Ctx := AppendContext (AppendContext Ctx (one .P_to_V (Fin D → K))) (one .V_to_P K))
      (fun c2 => Fin.tail (ρ c2.ctx.ctx))
      (fun c2 => foldTables (oneValue c2.transcript) (T c2.ctx.ctx))
      (fun c2 => Fin.tail (P c2.ctx.ctx))
      (fun c2 => sfStep (ρ c2.ctx.ctx 0) (oneValue c2.transcript) (cl c2.ctx.ctx) (msg c2.ctx))
    let R₂ : ClaimReduction (one .V_to_P K) (AppendContext Ctx (one .P_to_V (Fin D → K)))
        fun _ => (D : ℝ≥0) / Fintype.card K :=
      chRed ((D : ℝ≥0) / Fintype.card K)
        (fun c1 => cl c1.ctx = tableClaim R (m + 1) (ρ c1.ctx) (T c1.ctx))
        (fun c1 z => sfStep (ρ c1.ctx 0) z (cl c1.ctx) (msg c1) =
          tableClaim R m (Fin.tail (ρ c1.ctx)) (foldTables z (T c1.ctx)))
        (fun c1 z => (sfRule (D := D) (ρ c1.ctx 0)).Bad (tableRound R (ρ c1.ctx) (T c1.ctx))
          (cl c1.ctx) (msg c1) z)
        (fun c1 inst => @Rule.card_bad_le_of_natDegree_le K (Fin D → K) _ D
          (sfRule (ρ c1.ctx 0)) K _ (Function.Embedding.refl K)
          (tableRound R (ρ c1.ctx) (T c1.ctx)) (natDegree_tableRound_le R _ _) (cl c1.ctx)
          (msg c1) inst)
        fun c1 z h => by
          by_cases hc : cl c1.ctx =
              (sfRule (D := D) (ρ c1.ctx 0)).read (tableRound R (ρ c1.ctx) (T c1.ctx))
          · exact Or.inl (hc.trans (read_tableRound R _ _))
          · refine Or.inr ⟨hc, ?_⟩
            show (gImp (ρ c1.ctx 0) (cl c1.ctx) (msg c1)).eval z = _
            rw [eval_gImp, h, eval_tableRound]
    let R₁ : ClaimReduction (one .P_to_V (Fin D → K)) Ctx fun _ => 0 :=
      passRed (one .P_to_V (Fin D → K)) _ (fun c => cl c = tableClaim R (m + 1) (ρ c) (T c))
        (fun c _ => cl c = tableClaim R (m + 1) (ρ c) (T c)) fun _ _ h => h
    ⟨monoRed (R₁.seq (R₂.seq R₃.1 fun c1 tr h => R₃.2.1 ⟨c1, tr⟩ h) fun _ _ h => h) _
        (appendError_le (fun _ => zero_le) (appendError_le (fun _ => le_rfl) fun _ => le_rfl)),
      fun _ h => h, fun c tr h => R₃.2.2 ⟨⟨c, tr.left⟩, tr.right.left⟩ tr.right.right h⟩

end Rounds

/-! ### The claims' values -/

section Values

variable {D : ℕ}

/-- The weighted coefficients of one selector-free round: `Σ_d (s^d − ρ) q_d`. -/
def roundTerm (ρ s : K) (q : Fin D → K) : K := ∑ d, (s ^ (d.val + 1) - ρ) * q d

/-- The selector-free update adds the round's weighted coefficients to the claim. -/
theorem sfStep_eq (ρ s c : K) (q : Fin D → K) : sfStep ρ s c q = c + roundTerm ρ s q := rfl

/-- The weighted coefficients are linear in the coefficients. -/
theorem roundTerm_sub (ρ s : K) (q P : Fin D → K) :
    roundTerm ρ s (q - P) = roundTerm ρ s q - roundTerm ρ s P := by
  simp only [roundTerm, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

/-- **The running claim after the rounds in closed form.** -/
theorem sfRoundsVal_eq : (m : ℕ) → (ρ : Fin m → K) → (P : Fin m → Fin D → K) → (c : K) →
    (tr : (alt (Fin D → K) K m).Transcript (Fin.last (roundLength m))) →
    sfRoundsVal m ρ P c tr = c + ∑ i, roundTerm (ρ i) (roundsChs m tr i)
      (effMsg (roundsMsgs m tr i) (P i))
  | 0, _, _, _, _ => by simp [sfRoundsVal]
  | m + 1, ρ, P, c, tr => by
    rw [sfRoundsVal, sfRoundsVal_eq m, Fin.sum_univ_succ, sfStep_eq]
    simp only [roundsChs, roundsMsgs, Fin.cons_zero, Fin.cons_succ, Fin.tail]
    ring

/-- **The selector-free claims in closed form.** -/
theorem sfClaims_last {n : ℕ} (init : K) (ρ : Fin n → K) (q : Fin n → Fin D → K)
    (s : Fin n → K) :
    sfClaims init ρ q s (Fin.last n) = init + ∑ i, roundTerm (ρ i) (s i) (q i) := by
  have h : ∀ j : Fin (n + 1), sfClaims init ρ q s j =
      init + ∑ i : Fin n, if i.val < j.val then roundTerm (ρ i) (s i) (q i) else 0 := by
    intro j
    induction j using Fin.induction with
    | zero => simp [sfClaims]
    | succ i ih =>
      have hs : sfClaims init ρ q s i.succ = sfStep (ρ i) (s i) (sfClaims init ρ q s i.castSucc)
          (q i) := by
        simp only [sfClaims, Fin.induction_succ]
      rw [hs, ih, sfStep_eq, add_assoc]
      congr 1
      have hsplit : ∀ v : Fin n, (if v.val < i.succ.val then roundTerm (ρ v) (s v) (q v) else 0) =
          (if v.val < i.castSucc.val then roundTerm (ρ v) (s v) (q v) else 0) +
            if v = i then roundTerm (ρ v) (s v) (q v) else 0 := fun v => by
        simp only [Fin.val_succ, Fin.val_castSucc]
        by_cases h1 : v = i
        · subst h1
          simp
        · have h2 : v.val ≠ i.val := fun h => h1 (Fin.ext h)
          by_cases h3 : v.val < i.val
          · simp [h1, h3, show v.val < i.val + 1 by omega]
          · simp [h1, h3, show ¬ v.val < i.val + 1 by omega]
      rw [Finset.sum_congr rfl fun v _ => hsplit v, Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
  rw [h]
  simp

end Values

/-! ### The batch as a claim reduction -/

section Batch

variable {Ch : Type} (e : Ch ↪ K) {ι V Pub : Type} {D w n : ℕ} (dom : SkipPoints K w D)
  (R : MonoRelation K k D)

/-- The operand tables at the skip challenge `r_s`. -/
def skipTables (ops : Operands K w n k) (rs : K) : Fin (2 ^ n) → Fin k → K :=
  fun b l => dom.interpEval (fun z => ops b z l) rs

/-- **The claim on the operand tables at `r_s` is the zerocheck's polynomial at `r_s`.** -/
theorem tableClaim_skipTables (ops : Operands K w n k) (ρ : Fin n → K) (rs : K) :
    tableClaim R n ρ (skipTables dom ops rs) = (zeroPoly R.toRelation ops dom ρ).eval rs := by
  rw [← zeroEval_eq, zeroEval, tableClaim]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [MonoRelation.eval_toRelation]
  rfl

/-- **The true terminal is the operand tables' extension at the challenges.** -/
theorem trueTerminal_eq (ops : Operands K w n k) (s : Fin n → K) (rs : K) :
    trueTerminal ops dom s rs = fun l => evalTable (fun b => skipTables dom ops rs b l) s := by
  funext l
  simp only [trueTerminal, opEval, skipTables, SkipPoints.eval_interp]

/-- The skip claim is linear in the skip values. -/
theorem skipClaim_sub (a b : Fin ((D - 1) * (w - 1)) → K) (r : K) :
    dom.skipClaim (a - b) r = dom.skipClaim a r - dom.skipClaim b r := by
  simp only [SkipPoints.skipClaim, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

/-- **The pads' claim's value**: the skip claim of the skip pads and the rounds' pads weighted as
the rounds' coefficients. -/
theorem eval_padClaimForm (pc : PadCellsLin ι D w n k) (ρ : Fin n → K) (rs : K)
    (s : Fin n → K) (x : ι → K) :
    (padClaimForm dom pc ρ rs s).eval x = dom.skipClaim (fun j => x (pc.skip j)) rs +
      ∑ i, roundTerm (ρ i) (s i) (fun d => x (pc.rounds i d)) := by
  simp only [padClaimForm, skipClaimForm, roundTerm, AffineForm.eval_add, AffineForm.eval_sumFin,
    AffineForm.eval_smul, AffineForm.eval_var, Fin.cast_eq_self, SkipPoints.skipClaim]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **The claim at the cells after the rounds**: the sent claim minus the pads' claim is the
running claim of the effective values. -/
theorem sentClaim_sub_padClaim {pt : BatchPoint} (pc : PadCellsLin ι D w n k)
    (tr : FullLin K Ch D w n k pt) (x : ι → K) :
    sentClaim dom tr -
        (padClaimForm dom pc (rhoOf tr) (rsOf tr) (roundsChs n (roundsOf tr))).eval x =
      sfRoundsVal n (rhoOf tr) (fun i d => x (pc.rounds i d))
        (dom.skipClaim (skipOf tr - fun j => x (pc.skip j)) (rsOf tr)) (roundsOf tr) := by
  have ht : ∀ i, roundTerm (rhoOf tr i) (roundsChs n (roundsOf tr) i)
      (effMsg (roundsMsgs n (roundsOf tr) i) (fun d => x (pc.rounds i d))) =
      roundTerm (rhoOf tr i) (roundsChs n (roundsOf tr) i) (roundsMsgs n (roundsOf tr) i) -
      roundTerm (rhoOf tr i) (roundsChs n (roundsOf tr) i) (fun d => x (pc.rounds i d)) :=
    fun i => roundTerm_sub _ _ _ _
  unfold sentClaim
  rw [eval_padClaimForm, sfRoundsVal_eq, sfClaims_last, skipClaim_sub,
    Finset.sum_congr rfl fun i _ => ht i, Finset.sum_sub_distrib]
  ring

/-- The skip event's count: degree `D(w − 1)` over the field size. -/
theorem card_rEvent_le [NeZero D] [Fintype K] [DecidableEq K] (ops : Operands K w n k)
    (ρ : Fin n → K) (skip : Fin ((D - 1) * (w - 1)) → K)
    (inst : DecidablePred fun rs : K => (rEvent R.toRelation ops dom ρ skip).BadAt rs) :
    ((Finset.univ.filter fun rs : K => (rEvent R.toRelation ops dom ρ skip).BadAt rs).card :
        ℝ≥0) ≤ (((D * (w - 1) : ℕ) : ℝ≥0) / Fintype.card K) * Fintype.card K := by
  classical
  convert (rEvent R.toRelation ops dom ρ skip).card_filter_badAt_le using 3
  · ext rs
    simp
  · rfl

/-- **The state after `r_s` gives the state after `ρ` or the skip event.** -/
theorem zero_or_rEvent [NeZero D] (ops : Operands K w n k) (ρ : Fin n → K)
    (skip : Fin ((D - 1) * (w - 1)) → K) (rs : K)
    (h : dom.skipClaim skip rs = (zeroPoly R.toRelation ops dom ρ).eval rs) :
    (∀ t, (zeroPoly R.toRelation ops dom ρ).eval (dom.pt t) = 0) ∨
      (rEvent R.toRelation ops dom ρ skip).BadAt rs := by
  by_cases hP : zeroPoly R.toRelation ops dom ρ - dom.skipPoly skip = 0
  · refine Or.inl fun t => ?_
    rw [sub_eq_zero.mp hP, dom.skipPoly_eval_pt]
  · refine Or.inr ⟨hP, ?_⟩
    change (zeroPoly R.toRelation ops dom ρ - dom.skipPoly skip).eval rs = 0
    rw [Polynomial.eval_sub, ← h, dom.skipClaim_eq, sub_self]

end Batch

/-! ### The assembly -/

section Assembly

/-- The context after `ρ`. -/
abbrev Ctx1 (K Pub ι : Type) (n : ℕ) (pt : BatchPoint) :=
  AppendContext (FieldProof.MaskedRowReduction.Instance Pub (ι → K)) (pointSpec K n pt)
/-- The context after the skip message. -/
abbrev Ctx2 (K Pub ι : Type) (D w n : ℕ) (pt : BatchPoint) :=
  AppendContext (Ctx1 K Pub ι n pt) (one .P_to_V (Fin ((D - 1) * (w - 1)) → K))
/-- The context after `r_s`. -/
abbrev Ctx3 (K Pub ι : Type) (D w n : ℕ) (pt : BatchPoint) :=
  AppendContext (Ctx2 K Pub ι D w n pt) (one .V_to_P K)
/-- The context after the rounds. -/
abbrev Ctx4 (K Pub ι : Type) (D w n : ℕ) (pt : BatchPoint) :=
  AppendContext (Ctx3 K Pub ι D w n pt) (alt (Fin D → K) K n)
/-- The context after `d`. -/
abbrev Ctx5 (K Pub ι : Type) (D w n : ℕ) (pt : BatchPoint) :=
  AppendContext (Ctx4 K Pub ι D w n pt) (msgMoves K (D - 1))
/-- The context after the terminal challenge. -/
abbrev Ctx6 (K Ch Pub ι : Type) (D w n : ℕ) (pt : BatchPoint) :=
  AppendContext (Ctx5 K Pub ι D w n pt) (one .V_to_P Ch)
/-- The context after `m`. -/
abbrev Ctx7 (K Ch Pub ι : Type) (D w n k : ℕ) (pt : BatchPoint) :=
  AppendContext (Ctx6 K Ch Pub ι D w n pt) (one .P_to_V (Fin k → K))

variable {Ch Pub ι : Type} {D w n : ℕ} [NeZero D] [Fintype ι] [Fintype K] [DecidableEq K]
  [Fintype Ch] [DecidableEq Ch] [Inhabited Ch] (e : Ch ↪ K) {V : Type} (dom : SkipPoints K w D)
  (R : MonoRelation K k D) {pt : BatchPoint}
  (M : OperandMap dom Pub V n k) (pc : PadCellsLin ι D w n k) (Lv : Level K ι V)

/-- The operands of the logical assignment. -/
def opsOf (c : FieldProof.MaskedRowReduction.Instance Pub (ι → K)) : Operands K w n k :=
  M.ops c.pub (Lv.view c.wit)

/-- The effective skip values: the sent ones minus their pads. -/
def skipEffOf (c : Ctx2 K Pub ι D w n pt) : Fin ((D - 1) * (w - 1)) → K :=
  fun j => oneValue c.transcript j - c.ctx.ctx.wit (pc.skip j)

/-- The claim after `r_s`: the skip claim of the effective skip values. -/
def cl0Of (c : Ctx3 K Pub ι D w n pt) : K :=
  dom.skipClaim (skipEffOf pc c.ctx) (oneValue c.transcript)

/-- The operand tables at `r_s`. -/
def tablesOf (c : Ctx3 K Pub ι D w n pt) : Fin (2 ^ n) → Fin k → K :=
  skipTables dom (opsOf dom M Lv c.ctx.ctx.ctx) (oneValue c.transcript)

/-- The rounds' pad values. -/
def roundPadsOf (c : Ctx3 K Pub ι D w n pt) : Fin n → Fin D → K :=
  fun i d => c.ctx.ctx.ctx.wit (pc.rounds i d)

/-- The claim after the rounds. -/
def clnOf (c : Ctx4 K Pub ι D w n pt) : K :=
  sfRoundsVal n (pointOf pt c.ctx.ctx.ctx.transcript) (roundPadsOf pc c.ctx) (cl0Of dom pc c.ctx)
    c.transcript

/-- The true terminal: the operand tables' extensions at the challenges. -/
def xOf (c : Ctx4 K Pub ι D w n pt) : Fin k → K :=
  fun l => evalTable (fun b => tablesOf dom M Lv c.ctx b l) (roundsChs n c.transcript)

/-- The operand pads. -/
def padsOf (c : Ctx4 K Pub ι D w n pt) : Fin k → K := fun j => c.ctx.ctx.ctx.ctx.wit (pc.terminal j)

/-- The masks of `d`. -/
def pDOf (c : Ctx4 K Pub ι D w n pt) : Fin (D - 1) → K := fun j => c.ctx.ctx.ctx.ctx.wit (pc.pD j)

/-- The top cell. -/
def pTopOf (c : Ctx4 K Pub ι D w n pt) : K := c.ctx.ctx.ctx.ctx.wit pc.pTop

variable (pt) in
/-- **The batch under the linear terminal as one claim reduction** from the relation on the
operands, phase by phase, with the properties of its claims.

Running time: not an algorithm (a reduction of claims). -/
noncomputable def soundRedLin :
    {Rd : ClaimReduction (phaseLin K Ch D w n k pt)
        (FieldProof.MaskedRowReduction.Instance Pub (ι → K)) (errorLin K Ch D w n k pt) //
      (∀ c, Rd.claim c ↔ Holds R.toRelation (opsOf dom M Lv c)) ∧
        ∀ c tr, (maskedReductionLin e Pub dom R pt M pc Lv).OutHolds Lv.view c.pub tr c.wit →
          Rd.claimOut c tr} :=
  let Z : Ctx1 K Pub ι n pt → Prop := fun c1 =>
    ∀ t, (zeroPoly R.toRelation (opsOf dom M Lv c1.ctx) dom (pointOf pt c1.transcript)).eval
      (dom.pt t) = 0
  let Ru : ClaimReduction (one .V_to_P (Fin k → K)) (Ctx7 K Ch Pub ι D w n k pt)
      fun _ => 1 / Fintype.card K :=
    chRed (1 / Fintype.card K)
      (fun c7 => TermMsg D R.eval (clnOf dom pc c7.ctx.ctx.ctx) (xOf dom M Lv c7.ctx.ctx.ctx)
        (padsOf pc c7.ctx.ctx.ctx) (msgMovesOf (D - 1) c7.ctx.ctx.transcript)
        (pDOf pc c7.ctx.ctx.ctx) (pTopOf pc c7.ctx.ctx.ctx) (e (oneValue c7.ctx.transcript)) (oneValue c7.transcript))
      (fun c7 u => OpenOut D R.eval (clnOf dom pc c7.ctx.ctx.ctx) (xOf dom M Lv c7.ctx.ctx.ctx)
        (padsOf pc c7.ctx.ctx.ctx) (msgMovesOf (D - 1) c7.ctx.ctx.transcript)
        (pDOf pc c7.ctx.ctx.ctx) (pTopOf pc c7.ctx.ctx.ctx) (e (oneValue c7.ctx.transcript)) (oneValue c7.transcript) u)
      (fun c7 u => OpenBad (fun j => oneValue c7.transcript j -
        e (oneValue c7.ctx.transcript) * padsOf pc c7.ctx.ctx.ctx j -
          xOf dom M Lv c7.ctx.ctx.ctx j) u)
      (fun c7 inst => @card_openBad_le K _ k _ _ _ inst)
      fun c7 u h => openOut_cases h
  let Rm : ClaimReduction (one .P_to_V (Fin k → K)) (Ctx6 K Ch Pub ι D w n pt) fun _ => 0 :=
    passRed (one .P_to_V (Fin k → K)) _
      (fun c6 => TermAt D R.eval (clnOf dom pc c6.ctx.ctx) (xOf dom M Lv c6.ctx.ctx)
        (padsOf pc c6.ctx.ctx) (msgMovesOf (D - 1) c6.ctx.transcript) (pDOf pc c6.ctx.ctx)
        (pTopOf pc c6.ctx.ctx) (e (oneValue c6.transcript)))
      (fun c6 tr => TermMsg D R.eval (clnOf dom pc c6.ctx.ctx) (xOf dom M Lv c6.ctx.ctx)
        (padsOf pc c6.ctx.ctx) (msgMovesOf (D - 1) c6.ctx.transcript) (pDOf pc c6.ctx.ctx)
        (pTopOf pc c6.ctx.ctx) (e (oneValue c6.transcript)) (oneValue tr))
      fun _ _ h => termMsg_termAt h
  let Rr : ClaimReduction (one .V_to_P Ch) (Ctx5 K Pub ι D w n pt)
      fun _ => (D : ℝ≥0) / Fintype.card Ch :=
    chRed ((D : ℝ≥0) / Fintype.card Ch)
      (fun c5 => clnOf dom pc c5.ctx = R.eval (xOf dom M Lv c5.ctx))
      (fun c5 r => TermAt D R.eval (clnOf dom pc c5.ctx) (xOf dom M Lv c5.ctx)
        (padsOf pc c5.ctx) (msgMovesOf (D - 1) c5.transcript) (pDOf pc c5.ctx) (pTopOf pc c5.ctx)
        (e r))
      (fun c5 r => LinBad D R.eval (clnOf dom pc c5.ctx) (xOf dom M Lv c5.ctx)
        (padsOf pc c5.ctx) (msgMovesOf (D - 1) c5.transcript) (pDOf pc c5.ctx) (pTopOf pc c5.ctx)
        (e r))
      (fun c5 inst => @card_linBad_le K _ k D Ch _ e (NeZero.ne D) _ _ _ _
        (polyAlong_monoRelation R (xOf dom M Lv c5.ctx) (padsOf pc c5.ctx)) _ _ _ _ inst)
      fun _ _ h => termAt_cases h
  let Rd : ClaimReduction (msgMoves K (D - 1)) (Ctx4 K Pub ι D w n pt) fun _ => 0 :=
    passRed (msgMoves K (D - 1)) _ (fun c4 => clnOf dom pc c4 = R.eval (xOf dom M Lv c4))
      (fun c4 _ => clnOf dom pc c4 = R.eval (xOf dom M Lv c4)) fun _ _ h => h
  let Rrd := tableRoundsRed R n (Ctx := Ctx3 K Pub ι D w n pt)
    (fun c3 => pointOf pt c3.ctx.ctx.transcript) (tablesOf dom M Lv) (roundPadsOf pc)
    (cl0Of dom pc)
  let R3 : ClaimReduction (one .V_to_P K) (Ctx2 K Pub ι D w n pt)
      fun _ => ((D * (w - 1) : ℕ) : ℝ≥0) / Fintype.card K :=
    chRed (((D * (w - 1) : ℕ) : ℝ≥0) / Fintype.card K) (fun c2 => Z c2.ctx)
      (fun c2 rs => dom.skipClaim (skipEffOf pc c2) rs =
        tableClaim R n (pointOf pt c2.ctx.transcript)
          (skipTables dom (opsOf dom M Lv c2.ctx.ctx) rs))
      (fun c2 rs => (rEvent R.toRelation (opsOf dom M Lv c2.ctx.ctx) dom
        (pointOf pt c2.ctx.transcript) (skipEffOf pc c2)).BadAt rs)
      (fun c2 inst => card_rEvent_le dom R _ _ _ inst)
      fun c2 rs h => zero_or_rEvent dom R _ _ _ _ (h.trans (tableClaim_skipTables dom R _ _ _))
  let R2 : ClaimReduction (one .P_to_V (Fin ((D - 1) * (w - 1)) → K)) (Ctx1 K Pub ι n pt)
      fun _ => 0 :=
    passRed _ _ Z (fun c1 _ => Z c1) fun _ _ h => h
  let R1 := pointRed dom R (opsOf dom M Lv) pt
  let Rt := R1.red.seq (R2.seq (R3.seq (Rrd.1.seq (Rd.seq (Rr.seq (Rm.seq Ru
      (fun _ _ h => h)) (fun _ _ h => h)) (fun _ _ h => h))
      (fun c3 tr h => Rrd.2.2 c3 tr ((tableRoundsOut_iff R n _ _ _ _ tr).mpr h)))
      (fun c2 tr h => Rrd.2.1 ⟨c2, tr⟩ h)) (fun _ _ h => h)) (fun c tr h => (R1.out_iff c tr).mpr h)
  ⟨Rt.strengthenOut
      (fun c tr => (maskedReductionLin e Pub dom R pt M pc Lv).OutHolds Lv.view c.pub tr c.wit)
      (by
        intro c tr h
        let C4 : Ctx4 K Pub ι D w n pt :=
          ⟨⟨⟨⟨c, tr.left⟩, tr.right.left⟩, tr.right.right.left⟩, tr.right.right.right.left⟩
        have hrow : (terminalRowLin e dom R pc tr).eval c.wit = 0 := h.rows.linear ()
        have hcl : (openingClaimLin e dom M pc Lv c.pub tr).eval (Lv.view c.wit) = 0 :=
          h.claims 0
        have hc : clnOf dom pc C4 = sentClaim dom tr -
            (padClaimForm dom pc (rhoOf tr) (rsOf tr) (roundsChs n (roundsOf tr))).eval
              c.wit := by
          exact (sentClaim_sub_padClaim dom pc tr c.wit).symm
        have hx : xOf dom M Lv C4 = trueTerminal (M.ops c.pub (Lv.view c.wit)) dom
            (roundsChs n (roundsOf tr)) (rsOf tr) :=
          (trueTerminal_eq dom _ _ _).symm
        refine ⟨?_, ?_⟩
        · show clnOf dom pc C4 = R.eval (mOf tr) -
            midTerms D (e (rOf tr)) (dOf tr) (fun j => c.wit (pc.pD j)) -
            e (rOf tr) ^ D * c.wit pc.pTop
          rw [hc]
          simp only [terminalRowLin, AffineForm.eval_add, AffineForm.eval_sub,
            AffineForm.eval_ofConst, AffineForm.eval_smul, AffineForm.eval_var,
            AffineForm.eval_sumFin] at hrow
          simp only [midTerms, mul_add, Finset.sum_add_distrib]
          linear_combination hrow
        · show ∑ j, uOf tr j * (mOf tr j - e (rOf tr) * c.wit (pc.terminal j)) =
            ∑ j, uOf tr j * xOf dom M Lv C4 j
          rw [hx]
          simp only [openingClaimLin, AffineForm.eval_sub, AffineForm.eval_sumFin,
            AffineForm.eval_smul, AffineForm.eval_ofConst, AffineForm.eval_var, Lv.view_cell,
            M.eval_adjoint, batch] at hcl
          linear_combination hcl),
    R1.claim_iff, fun _ _ h => h⟩

variable (pt) in
/-- **Soundness of the batch under the linear terminal**: a round-by-round reduction from the
relation on the operands to the output, with the errors `errorLin` (`pointError`, `D(w − 1)/|K|`,
`D/|K|` per round, `D/|Ch|`, `1/|K|`), assembled as `soundRedLin`. No hypothesis on `e`: `r = 0` is
never a bad terminal challenge.

Running time: not an algorithm (a reduction of claims). -/
noncomputable def maskedSoundLin :
    (maskedReductionLin e Pub dom R pt M pc Lv).Sound Lv.view (SatLin dom R M Lv)
      (errorLin K Ch D w n k pt) :=
  let Rd := soundRedLin e dom R pt M pc Lv
  { reduction := Rd.1.weakenClaim (fun c => SatLin dom R M Lv c.pub c.wit)
      fun c h => (MonoRelation.holds_toRelation_iff R _).mp ((Rd.2.1 c).mp h)
    claim_iff := fun _ _ => Iff.rfl
    claimOut_iff := fun _ _ _ => Iff.rfl }

end Assembly

end GordieHowe.BatchedZerocheck.Linear
