-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.GKR.SingleHand.Prover
public import GordieHowe.ProofSystem.GKR.SingleHand.Sound

@[expose] public section

/-!
# Completeness of the honest single-hand prover

On a circuit input satisfying the per-term relation, with cells that carry the pads (the free
pads and `p_AB = p_A p_B`), the honest transcript makes every terminal row hold and the input
claim's data right:

* the honest rounds take the claim `Σ q W` to the product of the folded tables
  (`roundsVal_roundsProver`);
* a layer whose incoming claim is its rounds' sum ends in its output claim `LayerOut`
  (`layerOut_layerProver`);
* the later layers from right claims end in `TailOut` (`tailOut_tailProver`).
-/

namespace GordieHowe.GKR.SingleHand

open IOP IOP.ProtocolSpec GKR.Schedule IOP.CausalTranscript

section Transcripts

/-- The value of a one-message transcript is its message. -/
@[simp] theorem oneValue_msgT {Msg : Type} (m : Msg) (ch : (one .P_to_V Msg).Challenges) :
    oneValue ((msgT m).transcript ch) = m :=
  rfl

end Transcripts

variable {F ι : Type} [Field F]

/-- **The update of an honest round**: from the sum of the tables' products, the update with
the round polynomial's coefficients is the sum of the folded tables' products. -/
theorem shUpdate_pair {k : ℕ} (q w : Fin (2 ^ (k + 1)) → F) (z : F) :
    shUpdate (∑ m, q m * w m) (pairC0 q w, pairC1 q w) z =
      ∑ i, foldLow z q i * foldLow z w i := by
  rw [← eval_pairPoly, sum_pairs, Finset.sum_add_distrib]
  simp only [shUpdate, pairPoly, pairC0, pairC1, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  ring

/-- The first move of an honest round is its masked coefficients. -/
theorem roundsProver_succ_left {k : ℕ} (q w : Fin (2 ^ (k + 1)) → F) (s : Fin (k + 1) → F × F)
    (ch : (rounds F (k + 1)).Challenges) :
    ((roundsProver (k + 1) q w s).transcript ch).left =
      (msgT (pairC0 q w - (s 0).1, pairC1 q w - (s 0).2)).transcript ch.left :=
  append_left _ _ ch

/-- The moves after an honest round's message are the rest of the rounds. -/
theorem roundsProver_succ_right {k : ℕ} (q w : Fin (2 ^ (k + 1)) → F) (s : Fin (k + 1) → F × F)
    (ch : (rounds F (k + 1)).Challenges) :
    ((roundsProver (k + 1) q w s).transcript ch).right =
      (roundsAfter k (roundsProver k) q w (Fin.tail s)).transcript ch.right :=
  append_right _ _ ch

/-- The first move of the rest of the rounds is the challenge. -/
theorem roundsAfter_left {k : ℕ}
    (rec : (Fin (2 ^ k) → F) → (Fin (2 ^ k) → F) → (Fin k → F × F) → CausalTranscript (rounds F k))
    (q w : Fin (2 ^ (k + 1)) → F) (s : Fin k → F × F)
    (ch : (one .V_to_P F ++ rounds F k).Challenges) :
    ((roundsAfter k rec q w s).transcript ch).left = (chT F).transcript ch.left :=
  append_left _ _ ch

/-- After the challenge, the rounds run on the tables folded at it. -/
theorem roundsAfter_right {k : ℕ}
    (rec : (Fin (2 ^ k) → F) → (Fin (2 ^ k) → F) → (Fin k → F × F) → CausalTranscript (rounds F k))
    (q w : Fin (2 ^ (k + 1)) → F) (s : Fin k → F × F)
    (ch : (one .V_to_P F ++ rounds F k).Challenges) :
    ((roundsAfter k rec q w s).transcript ch).right =
      (rec (foldLow (oneValue ((chT F).transcript ch.left)) q)
        (foldLow (oneValue ((chT F).transcript ch.left)) w) s).transcript ch.right :=
  append_right _ _ ch

/-- **The honest rounds take the claim `Σ q w` to the product of the folded tables.** -/
theorem roundsVal_roundsProver : (k : ℕ) → (q w : Fin (2 ^ k) → F) → (s : Fin k → F × F) →
    (ch : (rounds F k).Challenges) →
    roundsVal k s (∑ m, q m * w m) ((roundsProver k q w s).transcript ch) =
      foldAll k (roundsChallenges k ((roundsProver k q w s).transcript ch)) q *
        foldAll k (roundsChallenges k ((roundsProver k q w s).transcript ch)) w
  | 0, q, w, s, ch => by
    simp only [roundsVal, foldAll]
    exact sum_pow_zero' _
  | k + 1, q, w, s, ch => by
    rw [roundsVal, roundsChallenges, foldAll, roundsProver_succ_left, roundsProver_succ_right,
      roundsAfter_left, roundsAfter_right, oneValue_msgT]
    simp only [sub_add_cancel, Fin.tail_cons, Fin.cons_zero]
    rw [shUpdate_pair]
    exact roundsVal_roundsProver k _ _ _ _

/-! ### The pads of a layer -/

/-- The pad `s₀` of round `j` from the free pads. -/
@[simp] theorem layerPadValues_slotS0 {b : ℕ} (v : Fin (layerFree b) → F) (j : Fin b) :
    layerPadValues b v (slotS0 j) = v (freeS0 j) := by
  have h : 2 * j.val < 2 * b + 2 := by omega
  simp [layerPadValues, slotS0, freeS0, h]

/-- The pad `s₁` of round `j` from the free pads. -/
@[simp] theorem layerPadValues_slotS1 {b : ℕ} (v : Fin (layerFree b) → F) (j : Fin b) :
    layerPadValues b v (slotS1 j) = v (freeS1 j) := by
  have h : 2 * j.val + 1 < 2 * b + 2 := by omega
  simp [layerPadValues, slotS1, freeS1, h]

/-- The pad `p_A` from the free pads. -/
@[simp] theorem layerPadValues_slotA {b : ℕ} (v : Fin (layerFree b) → F) :
    layerPadValues b v (slotA b) = v (freeA b) := by
  have h : 2 * b < 2 * b + 2 := by omega
  simp [layerPadValues, slotA, freeA, h]

/-- The pad `p_B` from the free pads. -/
@[simp] theorem layerPadValues_slotB {b : ℕ} (v : Fin (layerFree b) → F) :
    layerPadValues b v (slotB b) = v (freeB b) := by
  have h : 2 * b + 1 < 2 * b + 2 := by omega
  simp [layerPadValues, slotB, freeB, h]

/-- The pad `p_AB` is the product of `p_A` and `p_B`. -/
@[simp] theorem layerPadValues_slotAB {b : ℕ} (v : Fin (layerFree b) → F) :
    layerPadValues b v (slotAB b) = v (freeA b) * v (freeB b) := by
  simp [layerPadValues, slotAB, freeA, freeB]

/-- The pad `p_D` from the free pads. -/
@[simp] theorem layerPadValues_slotD {b : ℕ} (v : Fin (layerFree b) → F) :
    layerPadValues b v (slotD b) = v (freeD b) := by
  have h1 : ¬ 2 * b + 3 < 2 * b + 2 := by omega
  have h2 : 2 * b + 3 ≠ 2 * b + 2 := by omega
  simp [layerPadValues, slotD, freeD, h1]

/-! ### A layer -/

variable [DecidableEq F] {Ch : Type} (e : Ch ↪ F)

/-- The first move of an honest layer is its weights point. -/
theorem layerProver_left {Wt : Type} {o b T : ℕ} (Q : GKR.Layer F (2 ^ o) (2 ^ b) T)
    (aOf : Wt → Fin (2 ^ o) → F) (rhoOf : Wt → Fin (assertCount Q) → F) (W : Fin (2 ^ b) → F)
    (v : Fin (layerFree b) → F) (ch : (layerPhase F Ch Wt b).Challenges) :
    ((layerProver e Q aOf rhoOf W v).transcript ch).left = (chT Wt).transcript ch.left :=
  append_left (chT Wt) (fun tw => layerAfter e (boundTable Q (aOf (oneValue tw))
    (rhoOf (oneValue tw)) W) W (layerSplit F b v)) ch

/-- After its weights point, an honest layer runs its rounds and terminal. -/
theorem layerProver_right {Wt : Type} {o b T : ℕ} (Q : GKR.Layer F (2 ^ o) (2 ^ b) T)
    (aOf : Wt → Fin (2 ^ o) → F) (rhoOf : Wt → Fin (assertCount Q) → F) (W : Fin (2 ^ b) → F)
    (v : Fin (layerFree b) → F) (ch : (layerPhase F Ch Wt b).Challenges) :
    ((layerProver e Q aOf rhoOf W v).transcript ch).right =
      (layerAfter e (boundTable Q (aOf (oneValue ((chT Wt).transcript ch.left)))
        (rhoOf (oneValue ((chT Wt).transcript ch.left))) W) W (layerSplit F b v)).transcript
        ch.right :=
  append_right (chT Wt) (fun tw => layerAfter e (boundTable Q (aOf (oneValue tw))
    (rhoOf (oneValue tw)) W) W (layerSplit F b v)) ch

omit [DecidableEq F] in
/-- The rounds of an honest layer. -/
theorem layerAfter_left {b : ℕ} (q W : Fin (2 ^ b) → F) (p : (Fin b → F × F) × F × (F × F))
    (ch : (rounds F b ++ (one .P_to_V F ++ (one .V_to_P Ch ++ one .P_to_V (F × F)))).Challenges) :
    ((layerAfter e q W p).transcript ch).left = (roundsProver b q W p.1).transcript ch.left :=
  append_left _ _ ch

omit [DecidableEq F] in
/-- The terminal of an honest layer, on the folded tables. -/
theorem layerAfter_right {b : ℕ} (q W : Fin (2 ^ b) → F) (p : (Fin b → F × F) × F × (F × F))
    (ch : (rounds F b ++ (one .P_to_V F ++ (one .V_to_P Ch ++ one .P_to_V (F × F)))).Challenges) :
    ((layerAfter e q W p).transcript ch).right =
      (termProver e
        (foldAll b (roundsChallenges b ((roundsProver b q W p.1).transcript ch.left)) W)
        (foldAll b (roundsChallenges b ((roundsProver b q W p.1).transcript ch.left)) q)
        p.2).transcript ch.right :=
  append_right _ _ ch

omit [DecidableEq F] in
/-- The cross message of an honest terminal. -/
theorem termProver_left (A B : F) (q : F × (F × F))
    (ch : (one .P_to_V F ++ (one .V_to_P Ch ++ one .P_to_V (F × F))).Challenges) :
    ((termProver e A B q).transcript ch).left =
      (msgT (A * q.2.2 + B * q.2.1 - q.1)).transcript ch.left :=
  append_left _ _ ch

omit [DecidableEq F] in
/-- After the cross message, the challenge and the pair. -/
theorem termProver_right (A B : F) (q : F × (F × F))
    (ch : (one .P_to_V F ++ (one .V_to_P Ch ++ one .P_to_V (F × F))).Challenges) :
    ((termProver e A B q).transcript ch).right = (termAfter e A B q.2).transcript ch.right :=
  append_right _ _ ch

omit [DecidableEq F] in
/-- The terminal challenge. -/
theorem termAfter_left (A B : F) (pp : F × F)
    (ch : (one .V_to_P Ch ++ one .P_to_V (F × F)).Challenges) :
    ((termAfter e A B pp).transcript ch).left = (chT Ch).transcript ch.left :=
  append_left _ _ ch

omit [DecidableEq F] in
/-- The terminal pair. -/
theorem termAfter_right (A B : F) (pp : F × F)
    (ch : (one .V_to_P Ch ++ one .P_to_V (F × F)).Challenges) :
    ((termAfter e A B pp).transcript ch).right =
      (msgT (A + e (oneValue ((chT Ch).transcript ch.left)) * pp.1,
        B + e (oneValue ((chT Ch).transcript ch.left)) * pp.2)).transcript ch.right :=
  append_right _ _ ch

/-- **The honest layer ends in its output claim** when its incoming claim is its rounds' sum and
the cells carry its pads. -/
theorem layerOut_layerProver {Wt : Type} {o b T : ℕ} (Q : GKR.Layer F (2 ^ o) (2 ^ b) T)
    (pd : Fin (layerPads b) → ι) (x : ι → F) (W : Fin (2 ^ b) → F)
    (aOf : Wt → Fin (2 ^ o) → F) (rhoOf : Wt → Fin (assertCount Q) → F)
    (cOf : Wt → AffineForm F ι) (v : Fin (layerFree b) → F)
    (hpd : ∀ k, x (pd k) = layerPadValues b v k)
    (hcl : ∀ w, (cOf w).eval x = ∑ l, boundTable Q (aOf w) (rhoOf w) W l * W l)
    (ch : (layerPhase F Ch Wt b).Challenges) :
    LayerOut e Q pd x W aOf rhoOf cOf ((layerProver e Q aOf rhoOf W v).transcript ch) := by
  simp only [LayerOut, layerStep, CarryOK, terminalRow, AffineForm.eval_sub, AffineForm.eval_add,
    AffineForm.eval_smul, AffineForm.eval_ofConst, AffineForm.eval_var, roundsClaim_eval, hpd,
    layerPadValues_slotS0, layerPadValues_slotS1, layerPadValues_slotA,
    layerPadValues_slotB, layerPadValues_slotAB, layerPadValues_slotD, hcl]
  simp only [layerProver_left, layerProver_right, layerAfter_left, layerAfter_right,
    termProver_left, termProver_right, termAfter_left, termAfter_right, oneValue_msgT]
  simp only [layerSplit, Equiv.coe_fn_mk]
  rw [roundsVal_roundsProver]
  refine ⟨by ring, ?_, ?_⟩
  · rw [foldAll_eq]
    ring
  · rw [foldAll_eq, sum_monomial_boundTable]
    ring


/-! ### The later layers -/

/-- The first phase of the honest later layers is the layer's prover. -/
theorem tailProver_layer_left {o b T : ℕ} (Q : GKR.Layer F (2 ^ o) (2 ^ b) T)
    (tail : GKR.Circuit F b) (u : Fin (2 ^ tail.inputDim) → F) (mm qr : Fin (2 ^ o) → F)
    (v : Fin (layerFree b + freeOf tail) → F)
    (ch : (layerPhase F Ch (PointWeights F (assertCount Q)) b ++ tailSpec F Ch tail).Challenges) :
    ((tailProver e (.layer Q tail) u mm qr v).transcript ch).left =
      (layerProver e Q (fun w => nextWeights mm qr w.alpha) (fun w => w.rho) (tail.eval u)
        (appendSplit F (layerFree b) (freeOf tail) v).1).transcript ch.left := by
  show ((tailLayer e Q (tailProver e tail u) u mm qr v).transcript ch).left = _
  exact append_left _ _ ch

/-- After the layer, the honest later layers continue from its monomial weights and other-hand
table. -/
theorem tailProver_layer_right {o b T : ℕ} (Q : GKR.Layer F (2 ^ o) (2 ^ b) T)
    (tail : GKR.Circuit F b) (u : Fin (2 ^ tail.inputDim) → F) (mm qr : Fin (2 ^ o) → F)
    (v : Fin (layerFree b + freeOf tail) → F)
    (ch : (layerPhase F Ch (PointWeights F (assertCount Q)) b ++ tailSpec F Ch tail).Challenges) :
    ((tailProver e (.layer Q tail) u mm qr v).transcript ch).right =
      (tailProver e tail u
        (monomial (roundsChallenges b ((layerProver e Q (fun w => nextWeights mm qr w.alpha)
          (fun w => w.rho) (tail.eval u)
          (appendSplit F (layerFree b) (freeOf tail) v).1).transcript ch.left).right.left))
        (otherTable Q (nextWeights mm qr (oneValue ((layerProver e Q
            (fun w => nextWeights mm qr w.alpha) (fun w => w.rho) (tail.eval u)
            (appendSplit F (layerFree b) (freeOf tail) v).1).transcript ch.left).left).alpha)
          (oneValue ((layerProver e Q (fun w => nextWeights mm qr w.alpha) (fun w => w.rho)
            (tail.eval u) (appendSplit F (layerFree b) (freeOf tail) v).1).transcript
              ch.left).left).rho
          (monomial (roundsChallenges b ((layerProver e Q (fun w => nextWeights mm qr w.alpha)
            (fun w => w.rho) (tail.eval u)
            (appendSplit F (layerFree b) (freeOf tail) v).1).transcript ch.left).right.left)))
        (appendSplit F (layerFree b) (freeOf tail) v).2).transcript ch.right := by
  show ((tailLayer e Q (tailProver e tail u) u mm qr v).transcript ch).right = _
  exact append_right _ _ ch

/-- **The honest later layers end in their output claim** from right claims handed down, on an
input satisfying the per-term relation, with cells that carry their pads. -/
theorem tailOut_tailProver {d : ℕ} (C : GKR.Circuit F d) :
    ∀ (pad : Fin (padsOf C) → ι) (x : ι → F) (u : Fin (2 ^ C.inputDim) → F)
      (carry : Carry F ι (2 ^ d)) (v : Fin (freeOf C) → F),
      (∀ k, x (pad k) = padValues C v k) → CarryOK x (C.eval u) carry →
      AssertionTermsHold C u → ∀ ch,
      TailOut e C pad x u carry
        ((tailProver e C u carry.mm carry.qr v).transcript ch) := by
  induction C with
  | input d =>
    intro pad x u carry v _ hc _ ch
    refine ⟨fun l => l.elim0, ?_⟩
    simp only [FinalOK, tailRows, AffineForm.eval_add, AffineForm.eval_smul]
    rw [hc.1, hc.2]
    exact sum_nextWeights _ _ _ _
  | @layer o b T Q tail ih =>
    intro pad x u carry v hp hc hA ch
    obtain ⟨hA1, hA2⟩ := (assertionTermsHold_layer Q tail u).mp hA
    have hL := layerOut_layerProver e Q (pad ∘ Fin.castAdd _) x (tail.eval u)
      (fun w => nextWeights carry.mm carry.qr w.alpha) (fun w => w.rho)
      (fun w => carry.cA + w.alpha • carry.cB) (appendSplit F (layerFree b) (freeOf tail) v).1
      (fun k => (hp _).trans (Fin.append_left _ _ k))
      (fun w => by
        rw [sum_boundTable, sum_nextWeights]
        have h0 := (assertErr_eq_zero_iff Q (tail.eval u)).mpr hA1
        simp only [h0, mul_zero, Finset.sum_const_zero, add_zero, AffineForm.eval_add,
          AffineForm.eval_smul]
        rw [hc.1, hc.2]
        rfl)
      ch.left
    have hT := ih (pad ∘ Fin.natAdd _) x u _ (appendSplit F (layerFree b) (freeOf tail) v).2
      (fun k => (hp _).trans (Fin.append_right _ _ k)) hL.2 hA2 ch.right
    show (∀ l, ((tailRows e (.layer Q tail) pad carry _).1 l).eval x = 0) ∧ FinalOK x u _
    rw [tailRows]
    erw [tailProver_layer_left, tailProver_layer_right]
    refine ⟨fun l => Fin.cases ?_ (fun l => ?_) l, hT.2⟩
    · exact hL.1
    · exact hT.1 l

end GordieHowe.GKR.SingleHand
