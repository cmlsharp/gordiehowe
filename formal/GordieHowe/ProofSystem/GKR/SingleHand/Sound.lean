-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.GKR.SingleHand.Rows
public import GordieHowe.ProofSystem.GKR.SingleHand.Events
public import GordieHowe.ProofSystem.GKR.SingleHand.Fold
public import GordieHowe.ProofSystem.GKR.SingleHand.LayerSum
public import GordieHowe.Model.IOP.PhaseReduction

@[expose] public section

/-!
# Soundness of the single-hand GKR, phase by phase

For a fixed witness (the cells `x`, hence the pads and the circuit's values), the single-hand
GKR is a sequence of phases, each a claim reduction (`ClaimReduction.seq`):

* the rounds (`roundsRed`): the claim `C = Σ_l q[l] W[l]` reduces to `C_r = A* B*`, the folded
  tables' product (`roundsOut`), at `2/|F|` per round (`Rule.card_bad_le` of `shRule`);
* a layer (`layerRed`): its weights point (a caller's count), the rounds, the cross message, the
  terminal challenge (`2/|Ch|`, `card_terminalBad_le`) and the terminal pair; the claim of the
  point reduces to the terminal row and the two claims handed down being right (`CarryOK`);
* the later layers and the last `alpha` (`tailRed`, by recursion on the circuit), with the
  per-term assertions of each layer at its weights point (`card_pointBad_le`) and the input claim
  at the last `alpha` (`card_alphaBad_le`);
* the whole protocol (`soundRed`), from the per-term relation, with the first weights point's
  count `card_weightsBad_le`.
-/

namespace GordieHowe.GKR.SingleHand

open GordieHowe.Sumcheck

open IOP IOP.ProtocolSpec GKR.Schedule
open scoped NNReal

section Values

variable {F ι : Type} [Field F]

/-- **The running claim's value after the rounds**, from the incoming value `c`, with the rounds'
pad values `s`. -/
def roundsVal : (k : ℕ) → (Fin k → F × F) → F →
    (rounds F k).Transcript (Fin.last (roundLength k)) → F
  | 0, _, c, _ => c
  | k + 1, s, c, tr =>
    roundsVal k (fun j => s j.succ)
      (shUpdate c ((oneValue tr.left).1 + (s 0).1, (oneValue tr.left).2 + (s 0).2)
        (oneValue tr.right.left)) tr.right.right

/-- The value of one round's update. -/
theorem roundUpdate_eval (C : AffineForm F ι) (m : F × F) (s : ι × ι) (z : F) (x : ι → F) :
    (roundUpdate C m s z).eval x = shUpdate (C.eval x) (m.1 + x s.1, m.2 + x s.2) z := by
  simp only [roundUpdate, shUpdate, AffineForm.eval_add, AffineForm.eval_smul,
    AffineForm.eval_ofConst, AffineForm.eval_var]

/-- **The value of the running claim after the rounds.** -/
theorem roundsClaim_eval : (k : ℕ) → (s : Fin k → ι × ι) → (C : AffineForm F ι) →
    (tr : (rounds F k).Transcript (Fin.last (roundLength k))) → (x : ι → F) →
    (roundsClaim k s C tr).eval x = roundsVal k (fun j => (x (s j).1, x (s j).2)) (C.eval x) tr
  | 0, _, _, _, _ => rfl
  | k + 1, s, C, tr, x => by
    rw [roundsClaim, roundsVal, roundsClaim_eval k, roundUpdate_eval]

/-- **The output claim of the rounds**: the running claim's value is the product of the folded
tables, round by round. -/
def roundsOut : (k : ℕ) → (Fin (2 ^ k) → F) → (Fin (2 ^ k) → F) → (Fin k → F × F) → F →
    (rounds F k).Transcript (Fin.last (roundLength k)) → Prop
  | 0, q, w, _, c, _ => c = q ⟨0, Nat.two_pow_pos 0⟩ * w ⟨0, Nat.two_pow_pos 0⟩
  | k + 1, q, w, s, c, tr =>
    roundsOut k (foldLow (oneValue tr.right.left) q) (foldLow (oneValue tr.right.left) w)
      (fun j => s j.succ)
      (shUpdate c ((oneValue tr.left).1 + (s 0).1, (oneValue tr.left).2 + (s 0).2)
        (oneValue tr.right.left)) tr.right.right

/-- **The output claim of the rounds** in closed form. -/
theorem roundsOut_iff : (k : ℕ) → (q w : Fin (2 ^ k) → F) → (s : Fin k → F × F) → (c : F) →
    (tr : (rounds F k).Transcript (Fin.last (roundLength k))) →
    (roundsOut k q w s c tr ↔ roundsVal k s c tr =
      foldAll k (roundsChallenges k tr) q * foldAll k (roundsChallenges k tr) w)
  | 0, _, _, _, _, _ => Iff.rfl
  | k + 1, q, w, s, c, tr => by
    rw [roundsOut, roundsVal, roundsOut_iff k]
    simp only [roundsChallenges, foldAll, Fin.tail_cons, Fin.cons_zero]

/-- **The two claims handed down are right**: `c_A` is `Σ mm W` and `c_B` is `Σ qr W` at the
cells `x`. -/
def CarryOK {n : ℕ} (x : ι → F) (W : Fin n → F) (k : Carry F ι n) : Prop :=
  k.cA.eval x = ∑ i, k.mm i * W i ∧ k.cB.eval x = ∑ i, k.qr i * W i

/-- **The input claim's data is right**: the input weights against the input are the claimed
value at the cells. -/
def FinalOK {n : ℕ} (x : ι → F) (u : Fin n → F) (fin : Final F ι n) : Prop :=
  ∑ y, fin.weights y * u y = fin.value.eval x

end Values

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

/-! ### The rounds -/

/-- **The rounds as a claim reduction**, with the properties of its claims: the input claim gives
`cl = Σ q w`, and `roundsOut` gives the output claim.

Running time: not an algorithm (a reduction of claims). -/
noncomputable def roundsRed : (k : ℕ) → {Ctx : Type} → (q w : Ctx → Fin (2 ^ k) → F) →
    (s : Ctx → Fin k → F × F) → (cl : Ctx → F) →
    {R : ClaimReduction (rounds F k) Ctx (fun _ => 2 / Fintype.card F) //
      (∀ c, R.claim c → cl c = ∑ m, q c m * w c m) ∧
        ∀ c tr, roundsOut k (q c) (w c) (s c) (cl c) tr → R.claimOut c tr}
  | 0, _, q, w, s, cl =>
    ⟨passRed (rounds F 0) _ (fun c => cl c = ∑ m, q c m * w c m)
      (fun c tr => roundsOut 0 (q c) (w c) (s c) (cl c) tr)
      (fun c tr h => by rw [sum_pow_zero']; exact h), fun _ h => h, fun _ _ h => h⟩
  | k + 1, Ctx, q, w, s, cl =>
    let msg : AppendContext Ctx (one .P_to_V (F × F)) → F × F := fun c1 =>
      ((oneValue c1.transcript).1 + (s c1.ctx 0).1, (oneValue c1.transcript).2 + (s c1.ctx 0).2)
    let R₃ := roundsRed k
      (Ctx := AppendContext (AppendContext Ctx (one .P_to_V (F × F))) (one .V_to_P F))
      (fun c2 => foldLow (oneValue c2.transcript) (q c2.ctx.ctx))
      (fun c2 => foldLow (oneValue c2.transcript) (w c2.ctx.ctx))
      (fun c2 j => s c2.ctx.ctx j.succ)
      (fun c2 => shUpdate (cl c2.ctx.ctx) (msg c2.ctx) (oneValue c2.transcript))
    let R₂ : ClaimReduction (one .V_to_P F) (AppendContext Ctx (one .P_to_V (F × F)))
        fun _ => 2 / Fintype.card F :=
      chRed (2 / Fintype.card F) (fun c1 => cl c1.ctx = ∑ m, q c1.ctx m * w c1.ctx m)
        (fun c1 z => shUpdate (cl c1.ctx) (msg c1) z =
          ∑ i, foldLow z (q c1.ctx) i * foldLow z (w c1.ctx) i)
        (fun c1 z => (shRule F).Bad (pairPoly (q c1.ctx) (w c1.ctx)) (cl c1.ctx) (msg c1) z)
        (fun c1 inst => @Rule.card_bad_le F (F × F) _ (shRule F) F _ (Function.Embedding.refl F)
          (pairPoly (q c1.ctx) (w c1.ctx)) (natDegree_pairPoly _ _) (cl c1.ctx) (msg c1) inst)
        fun c1 z h => by
          by_cases hc : cl c1.ctx = (shRule F).read (pairPoly (q c1.ctx) (w c1.ctx))
          · exact Or.inl (hc.trans (read_pairPoly _ _))
          · exact Or.inr ⟨hc, by rw [eval_shRule_resp, h, eval_pairPoly]⟩
    let R₁ : ClaimReduction (one .P_to_V (F × F)) Ctx fun _ => 0 :=
      passRed (one .P_to_V (F × F)) _ (fun c => cl c = ∑ m, q c m * w c m)
        (fun c _ => cl c = ∑ m, q c m * w c m) fun _ _ h => h
    ⟨monoRed (R₁.seq (R₂.seq R₃.1 fun c1 tr h => R₃.2.1 ⟨c1, tr⟩ h) fun _ _ h => h) _
        (appendError_le (fun _ => zero_le) (appendError_le (fun _ => le_rfl) fun _ => le_rfl)),
      fun _ h => h, fun c tr h => R₃.2.2 ⟨⟨c, tr.left⟩, tr.right.left⟩ tr.right.right h⟩

/-! ### One layer -/

variable {ι Ch : Type} [Fintype Ch] (e : Ch ↪ F)

/-- **The output claim of a layer**: its terminal row holds at the cells and the two claims it
hands down are right, for the weights `w` of its point. -/
def LayerOut {Wt : Type} {o b T : ℕ} (Q : GKR.Layer F (2 ^ o) (2 ^ b) T)
    (pd : Fin (layerPads b) → ι) (x : ι → F) (W : Fin (2 ^ b) → F)
    (aOf : Wt → Fin (2 ^ o) → F) (rhoOf : Wt → Fin (assertCount Q) → F)
    (cOf : Wt → AffineForm F ι)
    (tr : (layerPhase F Ch Wt b).Transcript (Fin.last (layerLength b))) : Prop :=
  (layerStep e Q (aOf (oneValue tr.left)) (rhoOf (oneValue tr.left))
      (cOf (oneValue tr.left)) pd tr).1.eval x = 0 ∧
    CarryOK x W (layerStep e Q (aOf (oneValue tr.left)) (rhoOf (oneValue tr.left))
      (cOf (oneValue tr.left)) pd tr).2

/-- **One layer as a claim reduction**: the claim `claim0` of its weights point (reduced, at the
point's bad event `bad0`, to the rounds' claim `C = Σ_l q[l] W[l]`), then the rounds, the cross
message, the terminal challenge and the terminal pair, to the layer's output claim.

Running time: not an algorithm (a reduction of claims). -/
noncomputable def layerRed {Ctx Wt : Type} [Fintype Wt] {o b T : ℕ}
    (Q : GKR.Layer F (2 ^ o) (2 ^ b) T) (pd : Fin (layerPads b) → ι) (x : Ctx → ι → F)
    (W : Ctx → Fin (2 ^ b) → F) (aOf : Ctx → Wt → Fin (2 ^ o) → F)
    (rhoOf : Ctx → Wt → Fin (assertCount Q) → F) (cOf : Ctx → Wt → AffineForm F ι)
    (δ : ℝ≥0) (claim0 : Ctx → Prop) (bad0 : Ctx → Wt → Prop)
    (hcount0 : ∀ c (_ : DecidablePred (bad0 c)),
      ((Finset.univ.filter (bad0 c)).card : ℝ≥0) ≤ δ * Fintype.card Wt)
    (hsound0 : ∀ c w, (cOf c w).eval (x c) =
      ∑ l, boundTable Q (aOf c w) (rhoOf c w) (W c) l * W c l → claim0 c ∨ bad0 c w) :
    ClaimReduction (layerPhase F Ch Wt b) Ctx (layerError δ b) :=
  let wt : AppendContext Ctx (one .V_to_P Wt) → Wt := fun c1 => oneValue c1.transcript
  let qOf : AppendContext Ctx (one .V_to_P Wt) → Fin (2 ^ b) → F := fun c1 =>
    boundTable Q (aOf c1.ctx (wt c1)) (rhoOf c1.ctx (wt c1)) (W c1.ctx)
  let sp : AppendContext Ctx (one .V_to_P Wt) → Fin b → F × F := fun c1 j =>
    (x c1.ctx (pd (slotS0 j)), x c1.ctx (pd (slotS1 j)))
  let cl : AppendContext Ctx (one .V_to_P Wt) → F := fun c1 =>
    (cOf c1.ctx (wt c1)).eval (x c1.ctx)
  let Rrd := roundsRed b qOf (fun c1 => W c1.ctx) sp cl
  let Cr : AppendContext (AppendContext Ctx (one .V_to_P Wt)) (rounds F b) → F := fun c2 =>
    roundsVal b (sp c2.ctx) (cl c2.ctx) c2.transcript
  let As : AppendContext (AppendContext Ctx (one .V_to_P Wt)) (rounds F b) → F := fun c2 =>
    foldAll b (roundsChallenges b c2.transcript) (W c2.ctx.ctx)
  let Bs : AppendContext (AppendContext Ctx (one .V_to_P Wt)) (rounds F b) → F := fun c2 =>
    foldAll b (roundsChallenges b c2.transcript) (qOf c2.ctx)
  let pv : AppendContext (AppendContext Ctx (one .V_to_P Wt)) (rounds F b) →
      Fin (layerPads b) → F := fun c2 k => x c2.ctx.ctx (pd k)
  let outR : AppendContext (AppendContext (AppendContext Ctx (one .V_to_P Wt)) (rounds F b))
      (one .P_to_V F) → Ch → Prop := fun c3 r =>
    Cr c3.ctx + e r * (oneValue c3.transcript + pv c3.ctx (slotD b)) +
        e r ^ 2 * pv c3.ctx (slotAB b) -
      (As c3.ctx + e r * pv c3.ctx (slotA b)) * (Bs c3.ctx + e r * pv c3.ctx (slotB b)) = 0
  let Rr := chRed (2 / Fintype.card Ch) (fun c3 => Cr c3.ctx = As c3.ctx * Bs c3.ctx) outR
    (fun c3 r => TerminalBad (Cr c3.ctx) (As c3.ctx) (Bs c3.ctx) (oneValue c3.transcript)
      (pv c3.ctx (slotA b)) (pv c3.ctx (slotB b)) (pv c3.ctx (slotAB b)) (pv c3.ctx (slotD b))
      (e r))
    (fun c3 inst => @card_terminalBad_le F _ Ch _ e _ _ _ _ _ _ _ _ inst)
    fun c3 r h => by
      by_cases hc : Cr c3.ctx = As c3.ctx * Bs c3.ctx
      · exact Or.inl hc
      · exact Or.inr ⟨hc, h⟩
  let Rm := passRed (one .P_to_V (F × F)) (fun _ => 0)
    (fun c4 => outR c4.ctx (oneValue c4.transcript))
    (fun c4 tr =>
      Cr c4.ctx.ctx + e (oneValue c4.transcript) *
          (oneValue c4.ctx.transcript + pv c4.ctx.ctx (slotD b)) +
          e (oneValue c4.transcript) ^ 2 * pv c4.ctx.ctx (slotAB b) -
          (oneValue tr).1 * (oneValue tr).2 = 0 ∧
        (oneValue tr).1 - e (oneValue c4.transcript) * pv c4.ctx.ctx (slotA b) = As c4.ctx.ctx ∧
        (oneValue tr).2 - e (oneValue c4.transcript) * pv c4.ctx.ctx (slotB b) = Bs c4.ctx.ctx)
    fun c4 tr h => by
      obtain ⟨h1, h2, h3⟩ := h
      show outR c4.ctx (oneValue c4.transcript)
      simp only [outR]
      linear_combination h1 + (oneValue tr).2 * h2 +
        (As c4.ctx.ctx + e (oneValue c4.transcript) * pv c4.ctx.ctx (slotA b)) * h3
  let Rd := passRed (one .P_to_V F) (fun _ => 0) (fun c2 => Cr c2 = As c2 * Bs c2)
    (fun c2 _ => Cr c2 = As c2 * Bs c2) fun _ _ h => h
  let Rpt := chRed δ claim0
    (fun c w => (cOf c w).eval (x c) =
      ∑ l, boundTable Q (aOf c w) (rhoOf c w) (W c) l * W c l) bad0 hcount0 hsound0
  let R : ClaimReduction (layerPhase F Ch Wt b) Ctx (layerError δ b) :=
    Rpt.seq (Rrd.1.seq (Rd.seq (Rr.seq Rm (by intro _ _ h; exact h)) fun _ _ h => h)
        (by intro c1 tr h; exact Rrd.2.2 c1 tr ((roundsOut_iff _ _ _ _ _ _).mpr
          (Eq.trans h (mul_comm _ _)))))
      fun c tr h => Rrd.2.1 ⟨c, tr⟩ h
  R.strengthenOut (fun c tr => LayerOut e Q pd (x c) (W c) (aOf c) (rhoOf c) (cOf c) tr)
    fun c tr h => by
      obtain ⟨hrow, hA, hB⟩ := h
      simp only [layerStep, terminalRow, AffineForm.eval_sub, AffineForm.eval_add,
        AffineForm.eval_smul, AffineForm.eval_ofConst, AffineForm.eval_var,
        roundsClaim_eval] at hrow hA hB
      refine And.intro ?_ (And.intro ?_ ?_)
      · dsimp only [As, Bs, Cr, pv, qOf, sp, cl, wt]
        linear_combination hrow
      · dsimp only [As, Bs, Cr, pv, qOf, sp, cl, wt]
        rw [foldAll_eq]
        linear_combination hA
      · dsimp only [As, Bs, Cr, pv, qOf, sp, cl, wt]
        rw [foldAll_eq, sum_monomial_boundTable]
        linear_combination hB

/-- The input claim of a layer is its point's claim. -/
theorem layerRed_claim {Ctx Wt : Type} [Fintype Wt] {o b T : ℕ}
    (Q : GKR.Layer F (2 ^ o) (2 ^ b) T) (pd : Fin (layerPads b) → ι) (x : Ctx → ι → F)
    (W : Ctx → Fin (2 ^ b) → F) (aOf : Ctx → Wt → Fin (2 ^ o) → F)
    (rhoOf : Ctx → Wt → Fin (assertCount Q) → F) (cOf : Ctx → Wt → AffineForm F ι)
    (δ : ℝ≥0) (claim0 : Ctx → Prop) (bad0 : Ctx → Wt → Prop) (hcount0) (hsound0) (c : Ctx) :
    (layerRed e Q pd x W aOf rhoOf cOf δ claim0 bad0 hcount0 hsound0).claim c ↔ claim0 c :=
  Iff.rfl

/-- The output claim of a layer is `LayerOut`. -/
theorem layerRed_claimOut {Ctx Wt : Type} [Fintype Wt] {o b T : ℕ}
    (Q : GKR.Layer F (2 ^ o) (2 ^ b) T) (pd : Fin (layerPads b) → ι) (x : Ctx → ι → F)
    (W : Ctx → Fin (2 ^ b) → F) (aOf : Ctx → Wt → Fin (2 ^ o) → F)
    (rhoOf : Ctx → Wt → Fin (assertCount Q) → F) (cOf : Ctx → Wt → AffineForm F ι)
    (δ : ℝ≥0) (claim0 : Ctx → Prop) (bad0 : Ctx → Wt → Prop) (hcount0) (hsound0) (c : Ctx)
    (tr : (layerPhase F Ch Wt b).Transcript (Fin.last (layerLength b))) :
    (layerRed e Q pd x W aOf rhoOf cOf δ claim0 bad0 hcount0 hsound0).claimOut c tr ↔
      LayerOut e Q pd (x c) (W c) (aOf c) (rhoOf c) (cOf c) tr :=
  Iff.rfl

/-! ### The later layers -/

/-- **The claim of the later layers**: the two claims handed down to the circuit's outputs are
right, and every assertion term's product vanishes. -/
def TailClaim {d : ℕ} (C : GKR.Circuit F d) (x : ι → F) (u : Fin (2 ^ C.inputDim) → F)
    (k : Carry F ι (2 ^ d)) : Prop :=
  CarryOK x (C.eval u) k ∧ AssertionTermsHold C u

/-- **The output claim of the later layers**: their terminal rows hold and the input claim's data
is right. -/
def TailOut {d : ℕ} (C : GKR.Circuit F d) (pad : Fin (padsOf C) → ι) (x : ι → F)
    (u : Fin (2 ^ C.inputDim) → F) (k : Carry F ι (2 ^ d))
    (tr : (tailSpec F Ch C).Transcript (Fin.last (tailLength F C))) : Prop :=
  (∀ l, ((tailRows e C pad k tr).1 l).eval x = 0) ∧ FinalOK x u (tailRows e C pad k tr).2

omit [Fintype F] [DecidableEq F] in
/-- A weighted sum against the next weights splits at `alpha`. -/
theorem sum_nextWeights {n : ℕ} (mm qr V : Fin n → F) (alpha : F) :
    ∑ i, nextWeights mm qr alpha i * V i = ∑ i, mm i * V i + alpha * ∑ i, qr i * V i := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [nextWeights]
  ring

/-- **The later layers and the last `alpha` as a claim reduction**, by recursion on the circuit,
with the properties of its claims (`TailClaim`, `TailOut`).

Running time: not an algorithm (a reduction of claims). -/
noncomputable def tailRed : {d : ℕ} → (C : GKR.Circuit F d) → {Ctx : Type} → (x : Ctx → ι → F) →
    (u : Ctx → Fin (2 ^ C.inputDim) → F) → (pad : Fin (padsOf C) → ι) →
    (carry : Ctx → Carry F ι (2 ^ d)) →
    {R : ClaimReduction (tailSpec F Ch C) Ctx (tailError C) //
      (∀ c, R.claim c → TailClaim C (x c) (u c) (carry c)) ∧
        ∀ c tr, TailOut e C pad (x c) (u c) (carry c) tr → R.claimOut c tr}
  | _, .input d, Ctx, x, u, _, carry =>
    let eA : Ctx → F := fun c => ∑ i, (carry c).mm i * u c i - (carry c).cA.eval (x c)
    let eB : Ctx → F := fun c => ∑ i, (carry c).qr i * u c i - (carry c).cB.eval (x c)
    ⟨chRed (1 / Fintype.card F) (fun c => TailClaim (.input d) (x c) (u c) (carry c))
        (fun c alpha => ∑ y, nextWeights (carry c).mm (carry c).qr alpha y * u c y =
          ((carry c).cA + alpha • (carry c).cB).eval (x c))
        (fun c alpha => AlphaBad (eA c) (eB c) alpha)
        (fun c inst => @card_alphaBad_le F _ _ _ (eA c) (eB c) inst)
        (fun c alpha h => by
          simp only [AffineForm.eval_add, AffineForm.eval_smul] at h
          have hs := sum_nextWeights (carry c).mm (carry c).qr (u c) alpha
          by_cases hz : eA c = 0 ∧ eB c = 0
          · refine Or.inl (And.intro (And.intro ?_ ?_) trivial)
            · exact (sub_eq_zero.mp hz.1).symm
            · exact (sub_eq_zero.mp hz.2).symm
          · refine Or.inr (And.intro (not_and_or.mp hz) ?_)
            simp only [eA, eB]
            linear_combination h - hs),
      fun _ h => h, fun _ _ h => And.right h⟩
  | _, .layer (inDim := b) Q tail, Ctx, x, u, pad, carry =>
    let L := layerRed (Wt := PointWeights F (assertCount Q)) e Q (pad ∘ Fin.castAdd _) x
      (fun c => tail.eval (u c)) (fun c w => nextWeights (carry c).mm (carry c).qr w.alpha)
      (fun _ w => w.rho) (fun c w => (carry c).cA + w.alpha • (carry c).cB) (2 / Fintype.card F)
      (fun c => CarryOK (x c) (GKR.Circuit.output Q (tail.eval (u c))) (carry c) ∧
        ∀ t, (Q t).coefficient = 0 → GKR.Layer.product Q (tail.eval (u c)) t = 0)
      (fun c w => PointBad
        (∑ i, (carry c).mm i * GKR.Circuit.output Q (tail.eval (u c)) i -
          (carry c).cA.eval (x c))
        (∑ i, (carry c).qr i * GKR.Circuit.output Q (tail.eval (u c)) i -
          (carry c).cB.eval (x c))
        (assertErr Q (tail.eval (u c))) w)
      (fun c inst => @card_pointBad_le F _ _ _ _ _ _ _ inst)
      (fun c w h => by
        rw [sum_boundTable, sum_nextWeights] at h
        simp only [AffineForm.eval_add, AffineForm.eval_smul] at h
        by_cases hz : (∑ i, (carry c).mm i * GKR.Circuit.output Q (tail.eval (u c)) i -
            (carry c).cA.eval (x c) = 0 ∧
          ∑ i, (carry c).qr i * GKR.Circuit.output Q (tail.eval (u c)) i -
            (carry c).cB.eval (x c) = 0) ∧ ∀ k, assertErr Q (tail.eval (u c)) k = 0
        · refine Or.inl (And.intro (And.intro ?_ ?_) ((assertErr_eq_zero_iff _ _).mp hz.2))
          · exact (sub_eq_zero.mp hz.1.1).symm
          · exact (sub_eq_zero.mp hz.1.2).symm
        · refine Or.inr (And.intro ?_ ?_)
          · rcases not_and_or.mp hz with h1 | h1
            · rcases not_and_or.mp h1 with h2 | h2
              · exact Or.inl h2
              · exact Or.inr (Or.inl h2)
            · push Not at h1
              exact Or.inr (Or.inr h1)
          · linear_combination -h)
    let carry' : AppendContext Ctx (layerPhase F Ch (PointWeights F (assertCount Q)) b) →
        Carry F ι (2 ^ b) := fun c' =>
      (layerStep e Q
        (nextWeights (carry c'.ctx).mm (carry c'.ctx).qr (oneValue c'.transcript.left).alpha)
        (oneValue c'.transcript.left).rho
        ((carry c'.ctx).cA + (oneValue c'.transcript.left).alpha • (carry c'.ctx).cB)
        (pad ∘ Fin.castAdd _) c'.transcript).2
    let row : AppendContext Ctx (layerPhase F Ch (PointWeights F (assertCount Q)) b) → Prop :=
      fun c' =>
        (layerStep e Q
          (nextWeights (carry c'.ctx).mm (carry c'.ctx).qr (oneValue c'.transcript.left).alpha)
          (oneValue c'.transcript.left).rho
          ((carry c'.ctx).cA + (oneValue c'.transcript.left).alpha • (carry c'.ctx).cB)
          (pad ∘ Fin.castAdd _) c'.transcript).1.eval (x c'.ctx) = 0
    let Rt := tailRed tail (fun c' => x c'.ctx) (fun c' => u c'.ctx) (pad ∘ Fin.natAdd _) carry'
    ⟨(L.andConst fun c => AssertionTermsHold tail (u c)).seq (Rt.1.andConst row)
        (by
          intro c tr h
          exact And.intro (And.intro (And.right h) (And.left (Rt.2.1 ⟨c, tr⟩ (And.left h))))
            (And.right (Rt.2.1 ⟨c, tr⟩ (And.left h)))),
      fun c h => And.intro (And.left (And.left h))
        ((assertionTermsHold_layer Q tail (u c)).mpr
          (And.intro (And.right (And.left h)) (And.right h))),
      fun c tr h => by
        refine And.intro (Rt.2.2 ⟨c, tr.left⟩ tr.right (And.intro (fun l => ?_) ?_)) ?_
        · exact And.left h l.succ
        · exact And.right h
        · exact And.left h ⟨0, Nat.succ_pos _⟩⟩

end GordieHowe.GKR.SingleHand
