-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.GKR.SingleHand.Rows
public import GordieHowe.ProofSystem.GKR.SingleHand.Fold
public import GordieHowe.Model.IOP.CompletenessAppend
public import GordieHowe.Model.IOP.UniformTranscript
public import GordieHowe.Model.IOP.ValueFamily

@[expose] public section

/-!
# The honest single-hand prover

The honest prover of `lib/sumcheck/single_hand.h` (`prove`) as a causal transcript family on the
circuit's input `u` and the free pads `v` (`layerFree b = 2 b + 3` per layer: `(s₀, s₁)` per round,
`p_A`, `p_B`, `p_D`; `p_AB` is never sent):

* a round sends the pair `(c₀ − s₀, c₁ − s₁)` of the round polynomial's coefficients
  (`pairC0`, `pairC1`) and folds both tables at the challenge (`roundsProver`);
* the terminal sends `d = A p_B + B p_A − p_D` and, after `r`, `(A + r p_A, B + r p_B)` with
  `A`, `B` the folded tables (`termProver`, `termPair`);
* a layer is its weights point, its rounds and its terminal (`layerProverS`, on the free pads
  split by `layerSplit`; `layerProver`);
* the later layers continue from the monomial weights and the other-hand table of the
  layer above (`tailProver`); `shProver` is the whole protocol.

Each family is a value family in the free pads when the terminal challenges are nonzero
(`valuesBijective_shProver`): every prover message is a free pad moved by a bijection that
depends only on the transcript before it.
-/

namespace GordieHowe.GKR.SingleHand

open IOP IOP.ProtocolSpec GKR.Schedule IOP.CausalTranscript

/-! ### Splitting free pads -/

/-- **A pad vector on `Fin (a + b)`** as its two parts. -/
def appendSplit (F : Type) (a b : ℕ) : (Fin (a + b) → F) ≃ (Fin a → F) × (Fin b → F) where
  toFun v := (v ∘ Fin.castAdd b, v ∘ Fin.natAdd a)
  invFun p := Fin.append p.1 p.2
  left_inv _ := Fin.append_castAdd_natAdd
  right_inv _ := Prod.ext (funext fun i => Fin.append_left _ _ i)
    (funext fun i => Fin.append_right _ _ i)

/-- **A vector on `Fin (k + 1)`** as its first entry and the rest. -/
def consSplit (β : Type) (k : ℕ) : (Fin (k + 1) → β) ≃ β × (Fin k → β) where
  toFun s := (s 0, Fin.tail s)
  invFun p := Fin.cons p.1 p.2
  left_inv s := Fin.cons_self_tail s
  right_inv p := by simp

/-- **A vector on `Fin 0`** is no data. -/
def finZeroSplit (β : Type) : (Fin 0 → β) ≃ Unit where
  toFun _ := ()
  invFun _ := fun i => i.elim0
  left_inv _ := funext fun i => i.elim0
  right_inv _ := rfl

/-- The free pad `s₀` of round `j`. -/
def freeS0 {b : ℕ} (j : Fin b) : Fin (layerFree b) := ⟨2 * j.val, by unfold layerFree; omega⟩

/-- The free pad `s₁` of round `j`. -/
def freeS1 {b : ℕ} (j : Fin b) : Fin (layerFree b) :=
  ⟨2 * j.val + 1, by unfold layerFree; omega⟩

/-- The free pad `p_A`. -/
def freeA (b : ℕ) : Fin (layerFree b) := ⟨2 * b, by unfold layerFree; omega⟩

/-- The free pad `p_B`. -/
def freeB (b : ℕ) : Fin (layerFree b) := ⟨2 * b + 1, by unfold layerFree; omega⟩

/-- The free pad `p_D`. -/
def freeD (b : ℕ) : Fin (layerFree b) := ⟨2 * b + 2, by unfold layerFree; omega⟩

/-- **A layer's free pads** as the rounds' pairs, `p_D` and the pair `(p_A, p_B)`. -/
def layerSplit (F : Type) (b : ℕ) :
    (Fin (layerFree b) → F) ≃ (Fin b → F × F) × F × (F × F) where
  toFun v := (fun j => (v (freeS0 j), v (freeS1 j)), v (freeD b), (v (freeA b), v (freeB b)))
  invFun p := fun k =>
    if h : k.val < 2 * b then
      (if k.val % 2 = 0 then (p.1 ⟨k.val / 2, by omega⟩).1 else (p.1 ⟨k.val / 2, by omega⟩).2)
    else if k.val = 2 * b then p.2.2.1 else if k.val = 2 * b + 1 then p.2.2.2 else p.2.1
  left_inv v := by
    funext k
    have hk := k.isLt
    unfold layerFree at hk
    dsimp only
    split_ifs with h1 h2 h3 h4 <;>
      exact congrArg v (Fin.ext (by simp only [freeS0, freeS1, freeA, freeB, freeD]; omega))
  right_inv p := by
    obtain ⟨sv, pD, pA, pB⟩ := p
    have a1 : ∀ j : Fin b, 2 * j.val < 2 * b := fun j => by omega
    have a2 : ∀ j : Fin b, 2 * j.val + 1 < 2 * b := fun j => by omega
    have a3 : ∀ j : Fin b, (2 * j.val + 1) % 2 ≠ 0 := fun j => by omega
    have a4 : ∀ j : Fin b, (2 * j.val + 1) / 2 = j.val := fun j => by omega
    have a5 : ¬ 2 * b + 2 < 2 * b := by omega
    have a6 : 2 * b + 2 ≠ 2 * b := by omega
    have a7 : 2 * b + 2 ≠ 2 * b + 1 := by omega
    have a8 : ¬ 2 * b + 1 < 2 * b := by omega
    have a9 : 2 * b + 1 ≠ 2 * b := by omega
    simp [freeS0, freeS1, freeA, freeB, freeD, a1, a2, a4, a5, a8]

/-! ### The provers -/

variable {F : Type} [Field F]

/-- The constant coefficient of the round polynomial of two tables. -/
def pairC0 {k : ℕ} (q w : Fin (2 ^ (k + 1)) → F) : F := ∑ i, q (evenIdx i) * w (evenIdx i)

/-- The linear coefficient of the round polynomial of two tables. -/
def pairC1 {k : ℕ} (q w : Fin (2 ^ (k + 1)) → F) : F :=
  ∑ i, (q (evenIdx i) * w (oddIdx i) + q (oddIdx i) * w (evenIdx i))

/-- **The rest of the honest rounds after a round's message**: its challenge, then the rounds
on the tables folded at it.

Running time: that of `roundsProver` on the folded tables. This running time is argued here,
not proved in Lean. -/
def roundsAfter (k : ℕ) (rec : (Fin (2 ^ k) → F) → (Fin (2 ^ k) → F) → (Fin k → F × F) →
    CausalTranscript (rounds F k)) (q w : Fin (2 ^ (k + 1)) → F) (s : Fin k → F × F) :
    CausalTranscript (one .V_to_P F ++ rounds F k) :=
  (chT F).append fun tz => rec (foldLow (oneValue tz) q) (foldLow (oneValue tz) w) s

/-- **The honest rounds** on the tables `q`, `w` with the rounds' pads `s`: each round sends the
masked coefficients and folds both tables at its challenge.

Running time: per round a pass over the two tables (sums and folds), linear in their size. This
running time is argued here, not proved in Lean. -/
def roundsProver : (k : ℕ) → (Fin (2 ^ k) → F) → (Fin (2 ^ k) → F) → (Fin k → F × F) →
    CausalTranscript (rounds F k)
  | 0, _, _, _ => empty _
  | k + 1, q, w, s =>
    (msgT (pairC0 q w - (s 0).1, pairC1 q w - (s 0).2)).append fun _ =>
      roundsAfter k (roundsProver k) q w (Fin.tail s)

variable [DecidableEq F] {Ch : Type} (e : Ch ↪ F)

/-- **The honest terminal pair** `(A + r p_A, B + r p_B)`.

Running time: two products. This running time is argued here, not proved in Lean. -/
def termPair (A B : F) (tr : (one .V_to_P Ch).Transcript (Fin.last 1)) (pp : F × F) :
    CausalTranscript (one .P_to_V (F × F)) :=
  msgT (A + e (oneValue tr) * pp.1, B + e (oneValue tr) * pp.2)

/-- **The honest terminal after its cross message `d`**: the challenge, then the pair.

Running time: that of `termPair`. This running time is argued here, not proved in Lean. -/
def termAfter (A B : F) (pp : F × F) :
    CausalTranscript (one .V_to_P Ch ++ one .P_to_V (F × F)) :=
  (chT Ch).append fun tr => termPair e A B tr pp

/-- **The honest terminal** with the folded tables `A`, `B` and the pads `(p_D, (p_A, p_B))`: the
cross message `d = A p_B + B p_A − p_D`, the challenge and the pair.

Running time: constant. This running time is argued here, not proved in Lean. -/
def termProver (A B : F) (q : F × (F × F)) :
    CausalTranscript (one .P_to_V F ++ (one .V_to_P Ch ++ one .P_to_V (F × F))) :=
  (msgT (A * q.2.2 + B * q.2.1 - q.1)).append fun _ => termAfter e A B q.2

/-- **The honest layer after its weights point**: the rounds on the bound-hand table and the
wires, then the terminal on the folded tables.

Running time: that of the rounds and the terminal. This running time is argued here, not proved
in Lean. -/
def layerAfter {b : ℕ} (q W : Fin (2 ^ b) → F) (p : (Fin b → F × F) × F × (F × F)) :
    CausalTranscript (rounds F b ++ (one .P_to_V F ++ (one .V_to_P Ch ++ one .P_to_V (F × F)))) :=
  (roundsProver b q W p.1).append fun trr =>
    termProver e (foldAll b (roundsChallenges b trr) W) (foldAll b (roundsChallenges b trr) q) p.2

/-- **The honest layer** on its wire values `W`, with the free pads split as the rounds' pairs,
`p_D` and `(p_A, p_B)`.

Running time: the bound-hand pass, the rounds and the terminal: linear in the layer's terms and
wires. This running time is argued here, not proved in Lean. -/
def layerProverS {Wt : Type} {o b T : ℕ} (Q : GKR.Layer F (2 ^ o) (2 ^ b) T)
    (aOf : Wt → Fin (2 ^ o) → F) (rhoOf : Wt → Fin (assertCount Q) → F) (W : Fin (2 ^ b) → F)
    (p : (Fin b → F × F) × F × (F × F)) : CausalTranscript (layerPhase F Ch Wt b) :=
  (chT Wt).append fun tw =>
    layerAfter e (boundTable Q (aOf (oneValue tw)) (rhoOf (oneValue tw)) W) W p

/-- **The honest layer** on its free pads.

Running time: that of `layerProverS`. This running time is argued here, not proved in Lean. -/
def layerProver {Wt : Type} {o b T : ℕ} (Q : GKR.Layer F (2 ^ o) (2 ^ b) T)
    (aOf : Wt → Fin (2 ^ o) → F) (rhoOf : Wt → Fin (assertCount Q) → F) (W : Fin (2 ^ b) → F)
    (v : Fin (layerFree b) → F) : CausalTranscript (layerPhase F Ch Wt b) :=
  layerProverS e Q aOf rhoOf W (layerSplit F b v)

/-- **One honest later layer and what follows it**: the layer's prover on the first part of the
free pads, then `rec` (the prover of the layers below) from the layer's monomial weights and
other-hand table on the rest.

Running time: that of the layer's prover, the other-hand pass and `rec`. This running time is
argued here, not proved in Lean. -/
def tailLayer {o b T : ℕ} (Q : GKR.Layer F (2 ^ o) (2 ^ b) T) {tail : GKR.Circuit F b}
    (rec : (Fin (2 ^ b) → F) → (Fin (2 ^ b) → F) → (Fin (freeOf tail) → F) →
      CausalTranscript (tailSpec F Ch tail))
    (u : Fin (2 ^ tail.inputDim) → F) (mm qr : Fin (2 ^ o) → F)
    (v : Fin (layerFree b + freeOf tail) → F) :
    CausalTranscript (layerPhase F Ch (PointWeights F (assertCount Q)) b ++ tailSpec F Ch tail) :=
  (layerProver e Q (fun w => nextWeights mm qr w.alpha) (fun w => w.rho) (tail.eval u)
    (appendSplit F (layerFree b) (freeOf tail) v).1).append fun tr =>
    rec (monomial (roundsChallenges b tr.right.left))
      (otherTable Q (nextWeights mm qr (oneValue tr.left).alpha) (oneValue tr.left).rho
        (monomial (roundsChallenges b tr.right.left)))
      (appendSplit F (layerFree b) (freeOf tail) v).2

/-- **The honest later layers and last `alpha`**, from the monomial weights `mm` and the
other-hand table `qr` of the layer above.

Running time: that of the layers' provers and the other-hand passes. This running time is
argued here, not proved in Lean. -/
def tailProver : {d : ℕ} → (C : GKR.Circuit F d) → (Fin (2 ^ C.inputDim) → F) →
    (Fin (2 ^ d) → F) → (Fin (2 ^ d) → F) → (Fin (freeOf C) → F) →
    CausalTranscript (tailSpec F Ch C)
  | _, .input _, _, _, _, _ => chT F
  | _, .layer Q tail, u, mm, qr, v => tailLayer e Q (tailProver tail u) u mm qr v

variable {Out : Type} [Fintype Out]

/-- **The honest single-hand prover** on the circuit's input `u` and the free pads `v`.

Running time: that of the layers' provers: linear in the circuit's terms and wires per layer.
This running time is argued here, not proved in Lean. -/
def shProver {d : ℕ} (S : LayeredCircuit F d) (outIdx : Out ↪ Fin (2 ^ S.outDim))
    (u : Fin (2 ^ S.tail.inputDim) → F) (v : Fin S.shFree → F) :
    CausalTranscript (spec F Ch Out S) :=
  (layerProver e S.layer (fun w g => ∑ o, if outIdx o = g then w.out o else 0) (fun w => w.rho)
    (S.tail.eval u) (appendSplit F (layerFree S.inDim) (freeOf S.tail) v).1).append fun tr =>
    tailProver e S.tail u (monomial (roundsChallenges S.inDim tr.right.left))
      (otherTable S.layer (fun g => ∑ o, if outIdx o = g then (oneValue tr.left).out o else 0)
        (oneValue tr.left).rho
        (monomial (roundsChallenges S.inDim tr.right.left)))
      (appendSplit F (layerFree S.inDim) (freeOf S.tail) v).2

/-! ### Value families -/

omit [DecidableEq F] in
/-- **The honest rounds are a value family** in their pads. -/
theorem valuesBijective_roundsProver : (k : ℕ) → (q w : Fin (2 ^ k) → F) →
    ValuesBijective fun s : Fin k → F × F => roundsProver k q w s
  | 0, _, _ =>
    (((valuesBijective_empty (rounds F 0)).comp_equiv (finZeroSplit (F × F)))).congr
      fun _ _ => rfl
  | k + 1, q, w => by
    have h := valuesBijective_appendDep
      (fun m : F × F => msgT ((Equiv.subLeft (pairC0 q w)).prodCongr
        (Equiv.subLeft (pairC1 q w)) m))
      (fun _ s => roundsAfter k (roundsProver k) q w s)
      (valuesBijective_oneMessage_equiv _)
      fun _ => valuesBijective_oneChallenge_appendDep _ fun tz =>
        valuesBijective_roundsProver k _ _
    exact (h.comp_equiv (consSplit (F × F) k)).congr fun _ _ => rfl

variable {e}

omit [DecidableEq F] in
/-- **The honest terminal is a value family** in its pads, for nonzero terminal challenges. -/
theorem valuesBijective_termProver (he : ∀ c, e c ≠ 0) (A B : F) :
    ValuesBijective fun q : F × (F × F) => termProver e A B q := by
  let shear : F × (F × F) ≃ F × (F × F) :=
    { toFun := fun q => (A * q.2.2 + B * q.2.1 - q.1, q.2)
      invFun := fun q => (A * q.2.2 + B * q.2.1 - q.1, q.2)
      left_inv := fun q => by simp
      right_inv := fun q => by simp }
  have h := valuesBijective_appendDep (fun d : F => msgT (Equiv.refl F d))
    (fun _ pp => termAfter e A B pp) (valuesBijective_oneMessage_equiv _)
    fun _ => valuesBijective_oneChallenge_appendDep _ fun tr =>
      valuesBijective_oneMessage_equiv
        (((Equiv.mulLeft₀ _ (he (oneValue tr))).trans (Equiv.addLeft A)).prodCongr
          ((Equiv.mulLeft₀ _ (he (oneValue tr))).trans (Equiv.addLeft B)))
  exact (h.comp_equiv shear).congr fun _ _ => rfl

/-- **The honest layer is a value family** in its free pads, for nonzero terminal challenges. -/
theorem valuesBijective_layerProver (he : ∀ c, e c ≠ 0) {Wt : Type} {o b T : ℕ}
    (Q : GKR.Layer F (2 ^ o) (2 ^ b) T) (aOf : Wt → Fin (2 ^ o) → F)
    (rhoOf : Wt → Fin (assertCount Q) → F) (W : Fin (2 ^ b) → F) :
    ValuesBijective fun v => layerProver e Q aOf rhoOf W v := by
  have hS : ValuesBijective fun p : (Fin b → F × F) × F × (F × F) =>
      layerProverS e Q aOf rhoOf W p :=
    valuesBijective_oneChallenge_appendDep
      (fun tw p => layerAfter e (boundTable Q (aOf (oneValue tw)) (rhoOf (oneValue tw)) W)
        W p)
      fun tw => valuesBijective_appendDep (roundsProver b _ W)
        (fun trr p2 => termProver e (foldAll b (roundsChallenges b trr) W)
          (foldAll b (roundsChallenges b trr)
            (boundTable Q (aOf (oneValue tw)) (rhoOf (oneValue tw)) W)) p2)
        (valuesBijective_roundsProver b _ _) fun _ => valuesBijective_termProver he _ _
  exact (hS.comp_equiv (layerSplit F b)).congr fun _ _ => rfl

/-- **The honest later layers are a value family** in their free pads. -/
theorem valuesBijective_tailProver (he : ∀ c, e c ≠ 0) {d : ℕ} (C : GKR.Circuit F d) :
    ∀ (u : Fin (2 ^ C.inputDim) → F) (mm qr : Fin (2 ^ d) → F),
      ValuesBijective fun v => tailProver e C u mm qr v := by
  induction C with
  | input d =>
    intro u mm qr
    exact ((valuesBijective_chT F).comp_equiv (finZeroSplit F)).congr fun _ _ => rfl
  | @layer o b T Q tail ih =>
    intro u mm qr
    have h1 := valuesBijective_layerProver (Wt := PointWeights F (assertCount Q)) he Q
      (fun w => nextWeights mm qr w.alpha) (fun w => w.rho) (tail.eval u)
    have h2 : ∀ tr : (layerPhase F Ch (PointWeights F (assertCount Q)) b).Transcript
        (Fin.last (layerLength b)),
        ValuesBijective fun v₂ => tailProver e tail u
          (monomial (roundsChallenges b tr.right.left))
          (otherTable Q (nextWeights mm qr (oneValue tr.left).alpha) (oneValue tr.left).rho
            (monomial (roundsChallenges b tr.right.left))) v₂ :=
      fun tr => ih u _ _
    have h3 := valuesBijective_appendDep _ _ h1 h2
    exact h3.comp_equiv (appendSplit F (layerFree b) (freeOf tail))

/-- **The honest single-hand prover is a value family** in its free pads. -/
theorem valuesBijective_shProver (he : ∀ c, e c ≠ 0) {d : ℕ} (S : LayeredCircuit F d)
    (outIdx : Out ↪ Fin (2 ^ S.outDim)) (u : Fin (2 ^ S.tail.inputDim) → F) :
    ValuesBijective fun v => shProver e S outIdx u v := by
  have h1 := valuesBijective_layerProver (Wt := FirstWeights F Out (assertCount S.layer)) he
    S.layer (fun w g => ∑ o, if outIdx o = g then w.out o else 0) (fun w => w.rho) (S.tail.eval u)
  have h2 : ∀ tr : (layerPhase F Ch (FirstWeights F Out (assertCount S.layer))
      S.inDim).Transcript (Fin.last (layerLength S.inDim)),
      ValuesBijective fun v₂ => tailProver e S.tail u
        (monomial (roundsChallenges S.inDim tr.right.left))
        (otherTable S.layer (fun g => ∑ o, if outIdx o = g then (oneValue tr.left).out o else 0)
          (oneValue tr.left).rho (monomial (roundsChallenges S.inDim tr.right.left))) v₂ :=
    fun tr => valuesBijective_tailProver he S.tail u _ _
  have h3 := valuesBijective_appendDep _ _ h1 h2
  have h4 := h3.comp_equiv (appendSplit F (layerFree S.inDim) (freeOf S.tail))
  exact h4

end GordieHowe.GKR.SingleHand
