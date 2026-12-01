-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.GKR.SingleHand.Layer
public import GordieHowe.ProofSystem.GKR.SourceInput
public import GordieHowe.Foundations.Algebra.AffineForm

@[expose] public section

/-!
# The verifier's rows of the single-hand GKR

The rows the verifier defers to the commitment (`lib/zk/zk_single_hand.h`). Each layer of input
dimension `b` has `layerPads b = 2 b + 4` pads, in the order `(s₀, s₁)` per round, then `p_A`,
`p_B`, `p_AB`, `p_D` (`slotS0` … `slotD`); `2 b + 3` of them are free (`layerFree`), and `p_AB`
holds `p_A p_B` (`layerPadValues`). The running claim is an affine form on the pads:

* round: `C ← z² C + (1 − z²)(m₀ + s₀) + z (m₁ + s₁)` (`roundUpdate`);
* terminal row: `C + r (d + p_D) + r² p_AB − m_A m_B = 0` (`terminalRow`);
* the next layer's claims `m_A − r p_A` and `m_B − r p_B` (`Carry`), combined by `alpha`;
* after the last layer the input claim `Σ a_y X_y − (c_A + alpha c_B) = 0` (`inputClaim`).

Every row is affine: `m_A m_B` is a product of sent values, `p_AB` has the public coefficient `r²`.
-/

namespace GordieHowe.GKR.SingleHand

open IOP IOP.ProtocolSpec GKR.Schedule

variable {F ι : Type} [Field F]

/-! ### Pads -/

/-- **The pads of a layer** of input dimension `b`. -/
def layerPads (b : ℕ) : ℕ := 2 * b + 4

/-- **The free pads of a layer**: all but `p_AB`. -/
def layerFree (b : ℕ) : ℕ := 2 * b + 3

/-- The pad `s₀` of round `j`. -/
def slotS0 {b : ℕ} (j : Fin b) : Fin (layerPads b) := ⟨2 * j.val, by unfold layerPads; omega⟩

/-- The pad `s₁` of round `j`. -/
def slotS1 {b : ℕ} (j : Fin b) : Fin (layerPads b) := ⟨2 * j.val + 1, by unfold layerPads; omega⟩

/-- The pad `p_A`. -/
def slotA (b : ℕ) : Fin (layerPads b) := ⟨2 * b, by unfold layerPads; omega⟩

/-- The pad `p_B`. -/
def slotB (b : ℕ) : Fin (layerPads b) := ⟨2 * b + 1, by unfold layerPads; omega⟩

/-- The pad `p_AB`. -/
def slotAB (b : ℕ) : Fin (layerPads b) := ⟨2 * b + 2, by unfold layerPads; omega⟩

/-- The pad `p_D`. -/
def slotD (b : ℕ) : Fin (layerPads b) := ⟨2 * b + 3, by unfold layerPads; omega⟩

/-- **A layer's pads from its free pads**: the rounds' pads, `p_A`, `p_B` as given,
`p_AB = p_A p_B`, then `p_D` (the last free pad). -/
def layerPadValues (b : ℕ) (v : Fin (layerFree b) → F) : Fin (layerPads b) → F := fun k =>
  if h : k.val < 2 * b + 2 then v ⟨k.val, by unfold layerFree; omega⟩
  else if k.val = 2 * b + 2 then
    v ⟨2 * b, by unfold layerFree; omega⟩ * v ⟨2 * b + 1, by unfold layerFree; omega⟩
  else v ⟨2 * b + 2, by unfold layerFree; omega⟩

/-- **The pads of the layers of a circuit.** -/
def padsOf {d : ℕ} : GKR.Circuit F d → ℕ
  | .input _ => 0
  | .layer (inDim := b) _ tail => layerPads b + padsOf tail

/-- **The free pads of the layers of a circuit.** -/
def freeOf {d : ℕ} : GKR.Circuit F d → ℕ
  | .input _ => 0
  | .layer (inDim := b) _ tail => layerFree b + freeOf tail

/-- **The pads of the layers of a circuit from their free pads**, layer after layer. -/
def padValues : {d : ℕ} → (C : GKR.Circuit F d) → (Fin (freeOf C) → F) → Fin (padsOf C) → F
  | _, .input _, _ => fun k => k.elim0
  | _, .layer (inDim := b) _ tail, v =>
    Fin.append (layerPadValues b (v ∘ Fin.castAdd _)) (padValues tail (v ∘ Fin.natAdd _))

/-- **The pads of the single-hand GKR** of a layered circuit. -/
def _root_.GordieHowe.GKR.LayeredCircuit.shPads {d : ℕ} (S : LayeredCircuit F d) : ℕ :=
  layerPads S.inDim + padsOf S.tail

/-- **The free pads of the single-hand GKR** of a layered circuit. -/
def _root_.GordieHowe.GKR.LayeredCircuit.shFree {d : ℕ} (S : LayeredCircuit F d) : ℕ :=
  layerFree S.inDim + freeOf S.tail

/-- **The pads of a circuit of widths at most `w`**: at most `2 w + 4` per layer. -/
theorem padsOf_le {d : ℕ} (C : GKR.Circuit F d) {w : ℕ} (h : CircuitBudget.WidthsAtMost C w) :
    padsOf C ≤ C.depth * (2 * w + 4) := by
  induction C with
  | input => simp [padsOf]
  | layer Q tail ih =>
    obtain ⟨hi, ht⟩ := h
    have := ih ht
    simp only [padsOf, layerPads, GKR.Circuit.depth]
    nlinarith

/-- **The single-hand pads of a source circuit of bounded shape**: at most
`depth · (2 · width + 4)`. -/
theorem _root_.GordieHowe.GKR.LayeredCircuit.ShapeAtMost.shPads_le {d : ℕ}
    {S : LayeredCircuit F d} {width depth : ℕ} (h : S.ShapeAtMost width depth) :
    S.shPads ≤ depth * (2 * width + 4) :=
  (padsOf_le S.circuit h.widths).trans (Nat.mul_le_mul_right _ h.depth_le)

/-- **The pads of the single-hand GKR from its free pads.** -/
def _root_.GordieHowe.GKR.LayeredCircuit.shPadValues {d : ℕ} (S : LayeredCircuit F d)
    (v : Fin S.shFree → F) : Fin S.shPads → F :=
  Fin.append (layerPadValues S.inDim (v ∘ Fin.castAdd _)) (padValues S.tail (v ∘ Fin.natAdd _))

/-! ### The running claim -/

/-- **One round's update of the running claim**, with the masked message `m`, the round's pads
`s` and the challenge `z`: `z² C + (1 − z²)(m₀ + s₀) + z (m₁ + s₁)`. -/
def roundUpdate (C : AffineForm F ι) (m : F × F) (s : ι × ι) (z : F) : AffineForm F ι :=
  (z ^ 2) • C + (1 - z ^ 2) • (AffineForm.ofConst m.1 + AffineForm.var s.1) +
    z • (AffineForm.ofConst m.2 + AffineForm.var s.2)

/-- **The running claim after the rounds**, from the incoming claim, with the rounds' pads. -/
def roundsClaim : (k : ℕ) → (Fin k → ι × ι) → AffineForm F ι →
    (rounds F k).Transcript (Fin.last (roundLength k)) → AffineForm F ι
  | 0, _, C, _ => C
  | k + 1, s, C, tr =>
    roundsClaim k (fun j => s j.succ)
      (roundUpdate C (oneValue tr.left) (s 0) (oneValue tr.right.left)) tr.right.right

/-- **The terminal row** `C + r (d + p_D) + r² p_AB − m_A m_B`. -/
def terminalRow (C : AffineForm F ι) (r d mA mB : F) (pD pAB : ι) : AffineForm F ι :=
  C + r • (AffineForm.ofConst d + AffineForm.var pD) + (r ^ 2) • AffineForm.var pAB -
    AffineForm.ofConst (mA * mB)

/-- **What a layer hands to the next**: the monomial weights and the other-hand table over the
layer's inputs, and the two claims `m_A − r p_A`, `m_B − r p_B` as affine forms on the pads. -/
structure Carry (F ι : Type) (n : ℕ) where
  /-- The monomial weights of the round challenges. -/
  mm : Fin n → F
  /-- The other-hand table. -/
  qr : Fin n → F
  /-- The claim on `<mm, W>`. -/
  cA : AffineForm F ι
  /-- The claim on `<qr, W>`. -/
  cB : AffineForm F ι

/-- **The input claim's data**: the weights of the circuit inputs and the pads' part. -/
structure Final (F ι : Type) (n : ℕ) where
  /-- The input weights. -/
  weights : Fin n → F
  /-- The claimed value, an affine form on the pads. -/
  value : AffineForm F ι

variable [DecidableEq F] {Ch : Type}

/-- **One layer's verifier step**, from its start weights `a`, assertion weights `rho` and
incoming claim `C`, with its pads `pd` and terminal challenges embedded by `e`: the terminal row
and what the layer hands to the next. -/
def layerStep {Wt : Type} (e : Ch ↪ F) {o b T : ℕ}
    (Q : GKR.Layer F (2 ^ o) (2 ^ b) T) (a : Fin (2 ^ o) → F) (rho : Fin (assertCount Q) → F)
    (C : AffineForm F ι) (pd : Fin (layerPads b) → ι)
    (tr : (layerPhase F Ch Wt b).Transcript (Fin.last (layerLength b))) :
    AffineForm F ι × Carry F ι (2 ^ b) :=
  let rest := tr.right
  let z := roundsChallenges b rest.left
  let Cr := roundsClaim b (fun j => (pd (slotS0 j), pd (slotS1 j))) C rest.left
  let dm := oneValue rest.right.left
  let r := e (oneValue rest.right.right.left)
  let m := oneValue rest.right.right.right
  let mm := monomial z
  (terminalRow Cr r dm m.1 m.2 (pd (slotD b)) (pd (slotAB b)),
    { mm := mm
      qr := otherTable Q a rho mm
      cA := AffineForm.ofConst m.1 - r • AffineForm.var (pd (slotA b))
      cB := AffineForm.ofConst m.2 - r • AffineForm.var (pd (slotB b)) })

/-- **The later layers' rows and the input claim's data**, from the carry of the layer above. -/
def tailRows (e : Ch ↪ F) : {d : ℕ} → (C : GKR.Circuit F d) →
    (Fin (padsOf C) → ι) → Carry F ι (2 ^ d) →
    (tailSpec F Ch C).Transcript (Fin.last (tailLength F C)) →
    (Fin C.depth → AffineForm F ι) × Final F ι (2 ^ C.inputDim)
  | _, .input _, _, k, tr =>
    let alpha := oneValue tr
    (Fin.elim0, ⟨nextWeights k.mm k.qr alpha, k.cA + alpha • k.cB⟩)
  | _, .layer Q tail, pad, k, tr =>
    let w := oneValue tr.left.left
    let step := layerStep e Q (nextWeights k.mm k.qr w.alpha) w.rho
      (k.cA + w.alpha • k.cB) (pad ∘ Fin.castAdd _) tr.left
    let rest := tailRows e tail (pad ∘ Fin.natAdd _) step.2 tr.right
    (Fin.cons step.1 rest.1, rest.2)

variable {Out : Type} [Fintype Out]

/-- **The rows and the input claim's data of the single-hand GKR** on a full transcript: the
first layer's weights are the output weights placed by `outIdx`, its incoming claim `0`. -/
def readout (e : Ch ↪ F) {d : ℕ} (S : LayeredCircuit F d)
    (outIdx : Out ↪ Fin (2 ^ S.outDim)) (pad : Fin S.shPads → ι)
    (tr : (spec F Ch Out S).Transcript (Fin.last (length F S))) :
    (Fin S.circuit.depth → AffineForm F ι) × Final F ι (2 ^ S.tail.inputDim) :=
  let w := oneValue tr.left.left
  let a : Fin (2 ^ S.outDim) → F := fun g => ∑ o, if outIdx o = g then w.out o else 0
  let step := layerStep e S.layer a w.rho 0 (pad ∘ Fin.castAdd _) tr.left
  let rest := tailRows e S.tail (pad ∘ Fin.natAdd _) step.2 tr.right
  (Fin.cons step.1 rest.1, rest.2)

/-- **The input claim** on the logical coordinates `Z`: the input forms weighted by the input
weights, minus the claimed value with its pads renamed by `cell`. -/
def inputClaim {Z Pub : Type} {d : ℕ} (S : LayeredCircuit F d)
    (I : SourceInput.InputForms F Z Pub d) (cell : ι → Z) (p : Pub)
    (fin : Final F ι (2 ^ S.tail.inputDim)) : AffineForm F Z :=
  AffineForm.sumFin (fun y => fin.weights y • I.form p (S.inputIndex y)) -
    AffineForm.rename cell fin.value

end GordieHowe.GKR.SingleHand
