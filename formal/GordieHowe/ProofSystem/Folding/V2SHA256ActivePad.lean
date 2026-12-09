-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletCryptoNativeSlots

@[expose] public section

/-! Public-capacity, private-length SHA-256 close routing. -/

namespace GordieHowe.Folding.V2SHA256ActivePad

open GordieHowe.QROM V2WalletHash V2SHA256GateCore
open scoped Classical

def closeBlocks (L : ℕ) : ℕ := (L + 72) / 64

theorem closeBlocks_pad (msg : List Byte) :
    closeBlocks msg.length = (SHA256.pad msg).length / 64 := by
  simp only [closeBlocks, SHA256.pad, List.length_append, List.length_cons,
    List.length_nil, List.length_replicate, List.length_map,
    List.length_finRange]
  omega

theorem closeBlocks_mono {L C : ℕ} (h : L ≤ C) :
    closeBlocks L ≤ closeBlocks C := by
  unfold closeBlocks
  exact Nat.div_le_div_right (by omega)

/-- `alive k` means byte `k` belongs to the private message. `stop k`
marks the unique byte immediately after the message. -/
abbrev MarkerCell (C : ℕ) := (Fin (C + 2)) ⊕ (Fin (C + 1))
def aliveCell {C : ℕ} (k : Fin (C + 2)) : MarkerCell C := .inl k
def stopCell {C : ℕ} (k : Fin (C + 1)) : MarkerCell C := .inr k

noncomputable def markerCircuit (K : Type) [Field K] (C : ℕ) :
    QuadraticSystem K (MarkerCell C) where
  Eq := (Fin (C + 2)) ⊕ (Fin (C + 1)) ⊕ (Fin (C + 1)) ⊕
    (Fin (C + 1)) ⊕ Unit ⊕ Unit
  polynomial
    | .inl k =>
        MvPolynomial.X (aliveCell k) * MvPolynomial.X (aliveCell k) -
          MvPolynomial.X (aliveCell k)
    | .inr (.inl k) =>
        MvPolynomial.X (stopCell k) * MvPolynomial.X (stopCell k) -
          MvPolynomial.X (stopCell k)
    | .inr (.inr (.inl k)) =>
        MvPolynomial.X (aliveCell ⟨k.val + 1, by have := k.isLt; omega⟩) -
          MvPolynomial.X (aliveCell ⟨k.val, by have := k.isLt; omega⟩) +
          MvPolynomial.X (stopCell k)
    | .inr (.inr (.inr (.inl k))) =>
        MvPolynomial.X (aliveCell ⟨k.val, by have := k.isLt; omega⟩) *
          MvPolynomial.X (stopCell k) - MvPolynomial.X (stopCell k)
    | .inr (.inr (.inr (.inr (.inl _)))) =>
        MvPolynomial.X (aliveCell 0) - 1
    | .inr (.inr (.inr (.inr (.inr _)))) =>
        MvPolynomial.X (aliveCell ⟨C + 1, by omega⟩)
  degree z := by
    cases z with
    | inl k =>
      dsimp
      exact (MvPolynomial.totalDegree_sub _ _).trans
        ((max_le_iff).mpr ⟨(MvPolynomial.totalDegree_mul _ _).trans (by simp), by simp⟩)
    | inr z =>
      cases z with
      | inl k =>
        dsimp
        exact (MvPolynomial.totalDegree_sub _ _).trans
          ((max_le_iff).mpr ⟨(MvPolynomial.totalDegree_mul _ _).trans (by simp), by simp⟩)
      | inr z =>
        cases z with
        | inl k =>
          dsimp
          exact (MvPolynomial.totalDegree_add _ _).trans
            ((max_le_iff).mpr ⟨(MvPolynomial.totalDegree_sub _ _).trans (by simp), by simp⟩)
        | inr z =>
          cases z with
          | inl k =>
            dsimp
            exact (MvPolynomial.totalDegree_sub _ _).trans
              ((max_le_iff).mpr ⟨(MvPolynomial.totalDegree_mul _ _).trans (by simp), by simp⟩)
          | inr z =>
            cases z with
            | inl _ =>
              dsimp
              exact (MvPolynomial.totalDegree_sub _ _).trans (by simp)
            | inr _ => simp

def honestMarker {K : Type} [Field K] (C L : ℕ) (hL : L ≤ C) :
    MarkerCell C → K
  | .inl k => boolVal (k.val ≤ L)
  | .inr k => boolVal (k.val = L)

theorem marker_honest {K : Type} [Field K] (C L : ℕ) (hL : L ≤ C) :
    (markerCircuit K C).Holds (honestMarker C L hL) := by
  intro z
  rcases z with k | k | k | k | _ | _
  · by_cases h : k.val ≤ L <;>
      simp [markerCircuit, honestMarker, aliveCell, stopCell, boolVal, h]
  · by_cases h : k.val = L <;>
      simp [markerCircuit, honestMarker, aliveCell, stopCell, boolVal, h]
  · simp only [markerCircuit, MvPolynomial.eval_add,
      MvPolynomial.eval_sub, MvPolynomial.eval_X]
    by_cases hlt : k.val < L
    · have h1 : k.val ≤ L := by omega
      have h2 : k.val + 1 ≤ L := by omega
      simp [honestMarker, aliveCell, stopCell, boolVal, h1, h2,
        show k.val ≠ L by omega]
    · by_cases heq : k.val = L
      · have h1 : k.val ≤ L := by omega
        have h2 : ¬ k.val + 1 ≤ L := by omega
        simp [honestMarker, aliveCell, stopCell, boolVal, h1, h2, heq]
      · have h1 : ¬ k.val ≤ L := by omega
        have h2 : ¬ k.val + 1 ≤ L := by omega
        simp [honestMarker, aliveCell, stopCell, boolVal, h1, h2, heq]
  · by_cases h : k.val = L
    · have hk : k.val ≤ L := by omega
      simp [markerCircuit, honestMarker, aliveCell, stopCell, boolVal, h, hk]
    · simp [markerCircuit, honestMarker, aliveCell, stopCell, boolVal, h]
  · simp [markerCircuit, honestMarker, aliveCell, boolVal]
  · simp [markerCircuit, honestMarker, aliveCell, boolVal,
      show ¬ C + 1 ≤ L by omega]

/-- When the packet length selector marks the actual private length, the
recurrence forces every prefix-alive bit. This is independent of field
characteristic. -/
theorem marker_alive_of_stops {K : Type} [Field K]
    (C L : ℕ) (hL : L ≤ C) (a : MarkerCell C → K)
    (h : (markerCircuit K C).Holds a)
    (hstop : ∀ k : Fin (C + 1), a (stopCell k) = boolVal (k.val = L))
    (k : Fin (C + 2)) :
    a (aliveCell k) = boolVal (k.val ≤ L) := by
  have hbase : a (aliveCell (⟨0, by omega⟩ : Fin (C + 2))) = 1 := by
    have heq := h (.inr (.inr (.inr (.inr (.inl ())))) )
    simp only [markerCircuit, MvPolynomial.eval_sub,
      MvPolynomial.eval_X, map_one] at heq
    exact sub_eq_zero.mp heq
  have hrec (n : Fin (C + 1)) :
      a (aliveCell ⟨n.val + 1, by have := n.isLt; omega⟩) -
        a (aliveCell ⟨n.val, by have := n.isLt; omega⟩) +
        a (stopCell n) = 0 := by
    have heq := h (.inr (.inr (.inl n)))
    simpa only [markerCircuit, MvPolynomial.eval_add,
      MvPolynomial.eval_sub, MvPolynomial.eval_X] using heq
  have hall (n : ℕ) (hn : n ≤ C + 1) :
      a (aliveCell ⟨n, by omega⟩) = boolVal (n ≤ L) := by
    induction n with
    | zero => simpa [boolVal] using hbase
    | succ n ih =>
      have hn' : n ≤ C + 1 := by omega
      have hlt : n < C + 1 := by omega
      have hr := hrec ⟨n, hlt⟩
      have hstep : a (aliveCell ⟨n + 1, by omega⟩) =
          a (aliveCell ⟨n, by omega⟩) - a (stopCell ⟨n, hlt⟩) := by
        linear_combination hr
      rw [hstep, ih hn', hstop ⟨n, hlt⟩]
      by_cases hnL : n < L
      · have hnow : n ≤ L := by omega
        have hnext : n + 1 ≤ L := by omega
        have hneq : n ≠ L := by omega
        simp [boolVal, hnow, hnext, hneq]
      · by_cases heq : n = L
        · have hnow : n ≤ L := by omega
          have hnext : ¬ n + 1 ≤ L := by omega
          simp [boolVal, hnow, hnext, heq]
        · have hnow : ¬ n ≤ L := by omega
          have hnext : ¬ n + 1 ≤ L := by omega
          simp [boolVal, hnow, hnext, heq]
  exact hall k.val (by have := k.isLt; omega)

/-- A private-length pad input: marker cells and `C` selected message bytes. -/
abbrev PadInput (C : ℕ) := MarkerCell C ⊕ (Fin C × Fin 8)

def markerInput {C : ℕ} (z : MarkerCell C) : PadInput C := .inl z
def messageInput {C : ℕ} (z : Fin C × Fin 8) : PadInput C := .inr z

def honestBits (C L : ℕ) (hL : L ≤ C) (msg : Fin C → Byte) : PadInput C → Bool
  | .inl (.inl k) => k.val ≤ L
  | .inl (.inr k) => k.val = L
  | .inr (k, j) => (BitVec.ofNat 8 (msg k).val).getLsbD j.val

def bor {ι : Type} (x y : Gate ι) : Gate ι :=
  .inv (.band (.inv x) (.inv y))

theorem eval_bor {ι : Type} (bits : ι → Bool) (x y : Gate ι) :
    (bor x y).eval bits = (x.eval bits || y.eval bits) := by
  simp [bor, Gate.eval]

/-- A sparse constant pad bit: only lengths whose native padding has a one
at this position contribute a marker gate. -/
def constantGate (C k : ℕ) (j : Fin 8) : List (Fin (C + 1)) → Gate (PadInput C)
  | [] => .zero
  | L :: rest =>
      bor (if (BitVec.ofNat 8 ((SHA256.pad (List.replicate L.val 0)).getD k 0).val).getLsbD j.val
        then .input (markerInput (stopCell L)) else .zero)
        (constantGate C k j rest)

def constantBit (L k : ℕ) (j : Fin 8) : Bool :=
  (BitVec.ofNat 8 ((SHA256.pad (List.replicate L 0)).getD k 0).val).getLsbD j.val

theorem constantGate_eval (C L k : ℕ) (hL : L ≤ C)
    (msg : Fin C → Byte) (j : Fin 8) (ls : List (Fin (C + 1))) :
    (constantGate C k j ls).eval (honestBits C L hL msg) =
      ls.any (fun z => (z.val == L) && constantBit z.val k j) := by
  induction ls with
  | nil => simp [constantGate, Gate.eval]
  | cons z zs ih =>
    simp only [constantGate, eval_bor, ih, List.any_cons]
    by_cases hb : constantBit z.val k j = true
    · simp [constantBit] at hb
      simp [hb, Gate.eval, honestBits, markerInput, stopCell,
        constantBit, beq_iff_eq, Bool.and_comm]
      all_goals by_cases heq : z.val = L <;> simp [heq]
    · have hz : constantBit z.val k j = false := Bool.eq_false_iff.mpr hb
      simp [constantBit] at hz
      simp [hz, Gate.eval, honestBits, markerInput, stopCell,
        constantBit, beq_iff_eq]

theorem finRange_any_selected (C L : ℕ) (hL : L ≤ C)
    (f : Fin (C + 1) → Bool) :
    (List.finRange (C + 1)).any (fun z => (z.val == L) && f z) =
      f ⟨L, by omega⟩ := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨z, hz, heq, hf⟩
    have hz : z = (⟨L, by omega⟩ : Fin (C + 1)) := Fin.ext heq
    simpa only [hz] using hf
  · intro hf
    exact ⟨⟨L, by omega⟩, List.mem_finRange _, rfl, hf⟩

theorem constantGate_eval_selected (C L k : ℕ) (hL : L ≤ C)
    (msg : Fin C → Byte) (j : Fin 8) :
    (constantGate C k j (List.finRange (C + 1))).eval (honestBits C L hL msg) =
      constantBit L k j := by
  rw [constantGate_eval, finRange_any_selected C L hL]

theorem constantBit_prefix_zero (L k : ℕ) (j : Fin 8) (hk : k < L) :
    constantBit L k j = false := by
  have hbyte : (SHA256.pad (List.replicate L 0)).getD k 0 = 0 := by
    have hk' : k < (SHA256.pad (List.replicate L 0)).length := by
      simp [SHA256.pad]; omega
    rw [List.getD_eq_getElem _ _ hk']
    simp [SHA256.pad, List.getElem_append, hk]
  simp only [constantBit, hbyte]
  simp

def padGate (C : ℕ) (k : Fin (64 * closeBlocks C)) (j : Fin 8) :
    Gate (PadInput C) :=
  let messagePart := if h : k.val < C then
    Gate.band
      (.input (markerInput (aliveCell ⟨k.val + 1, by omega⟩)))
      (.input (messageInput (⟨k.val, h⟩, j)))
    else .zero
  .bxor messagePart (constantGate C k.val j (List.finRange (C + 1)))

theorem padGate_eval_honest (C L : ℕ) (hL : L ≤ C)
    (msg : Fin C → Byte) (k : Fin (64 * closeBlocks C)) (j : Fin 8) :
    (padGate C k j).eval (honestBits C L hL msg) =
      if hk : k.val < L then
        (BitVec.ofNat 8 (msg ⟨k.val, by omega⟩).val).getLsbD j.val
      else constantBit L k.val j := by
  unfold padGate
  rw [Gate.eval, constantGate_eval_selected]
  by_cases hC : k.val < C
  · simp only [dif_pos hC, Gate.eval, honestBits, markerInput,
      aliveCell, messageInput]
    by_cases hL' : k.val < L
    · have hnext : k.val + 1 ≤ L := by omega
      rw [constantBit_prefix_zero L k.val j hL']
      simp [hL', hnext]
    · have hnext : ¬ k.val + 1 ≤ L := by omega
      simp [hL', hnext]
  · have hL' : ¬ k.val < L := by omega
    simp [hC, hL', Gate.eval]

def selectedMessage (C L : ℕ) (hL : L ≤ C)
    (msg : Fin C → Byte) : List Byte :=
  V2WalletCryptoTape.message msg (fun i : Fin L => ⟨i.val, by have := i.isLt; omega⟩)

theorem selectedMessage_length (C L : ℕ) (hL : L ≤ C)
    (msg : Fin C → Byte) : (selectedMessage C L hL msg).length = L := by
  simp [selectedMessage, V2WalletCryptoTape.message]

/-- For every byte consumed by the active native SHA close, the fixed-capacity
gate computes the exact FIPS padded input bit, including the encoded length. -/
theorem padGate_eval_native (C L : ℕ) (hL : L ≤ C)
    (msg : Fin C → Byte) (k : Fin (64 * closeBlocks C)) (j : Fin 8)
    (hk : k.val < (SHA256.pad (selectedMessage C L hL msg)).length) :
    (padGate C k j).eval (honestBits C L hL msg) =
      (BitVec.ofNat 8
        ((SHA256.pad (selectedMessage C L hL msg))[k.val]).val).getLsbD j.val := by
  let address : Fin L → Fin C := fun i => ⟨i.val, by have := i.isLt; omega⟩
  have htemplate : (padGate C k j).eval (honestBits C L hL msg) =
      (BitVec.ofNat 8
        (V2WalletCryptoTape.templateByte msg address k.val).val).getLsbD j.val := by
    rw [padGate_eval_honest]
    by_cases hkl : k.val < L
    · simp only [dif_pos hkl, V2WalletCryptoTape.templateByte, address]
    · simp only [dif_neg hkl, V2WalletCryptoTape.templateByte]
      rfl
  rw [htemplate]
  exact congrArg (fun x : Byte => (BitVec.ofNat 8 x.val).getLsbD j.val)
    (V2WalletCryptoTape.templateByte_native msg address k.val hk)

noncomputable irreducible_def padRoots (C : ℕ) :
    Finset (Gate (PadInput C)) :=
  Finset.univ.image (fun z : Fin (64 * closeBlocks C) × Fin 8 => padGate C z.1 z.2)

noncomputable def padCircuit (K : Type) [Field K] (C : ℕ) :
    QuadraticSystem K (Option (V2FiniteGateDAG.Cell (padRoots C))) :=
  V2FiniteGateDAG.circuit (K := K) (padRoots C)

theorem padCircuit_honest {K : Type} [Field K]
    (C L : ℕ) (hL : L ≤ C) (msg : Fin C → Byte) :
    (padCircuit K C).Holds
      (V2FiniteGateDAG.honest (padRoots C) (honestBits C L hL msg)) :=
  V2FiniteGateDAG.honest_holds (padRoots C) (honestBits C L hL msg)

end GordieHowe.Folding.V2SHA256ActivePad
