-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256BlockBudget

@[expose] public section

/-! Private-length SHA close bytes from shared physical packet cells. -/

namespace GordieHowe.Folding.V2WalletCryptoActivePacket

open GordieHowe.QROM V2WalletHash V2SHA256GateCore
open scoped Classical

abbrev Cell (S C : ℕ) :=
  (V2SHA256ActiveTrace.SelectedCell C ⊕ (Fin S × Fin 8)) ⊕ Fin (C + 1)

def shaCell {S C : ℕ} (z : V2SHA256ActiveTrace.SelectedCell C) : Cell S C :=
  .inl (.inl z)
def tapeCell {S C : ℕ} (z : Fin S × Fin 8) : Cell S C := .inl (.inr z)
def lengthCell {S C : ℕ} (z : Fin (C + 1)) : Cell S C := .inr z

noncomputable def sourceCell {S C : ℕ} (z : V2SHA256ActivePad.PadInput C) : Cell S C :=
  shaCell (V2SHA256ActiveTrace.coreCell
    (V2FiniteGateDAG.embed (V2SHA256ActiveTrace.roots C) (.input z)))

def digestCell {S C : ℕ} (i : Fin 32) (j : Fin 8) : Cell S C :=
  shaCell (V2SHA256ActiveTrace.digestCell (i, j))

noncomputable def messageLink (K : Type) [Field K] (S C : ℕ)
    (address : Fin C → Fin S) : QuadraticSystem K (Cell S C) where
  Eq := Fin C × Fin 8
  polynomial z := MvPolynomial.X (sourceCell (.inr z)) -
    MvPolynomial.X (tapeCell (address z.1, z.2))
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

noncomputable def lengthLink (K : Type) [Field K] (S C : ℕ) :
    QuadraticSystem K (Cell S C) where
  Eq := Fin (C + 1)
  polynomial z := MvPolynomial.X
    (sourceCell (.inl (V2SHA256ActivePad.stopCell z))) -
    MvPolynomial.X (lengthCell z)
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

/-- The byte address map is fixed by the ordered wallet tape, while the
active length is a committed selector. No circuit constant depends on it. -/
noncomputable def circuit (K : Type) [Field K] (S C : ℕ)
    (address : Fin C → Fin S) : QuadraticSystem K (Cell S C) :=
  (((V2SHA256ActiveTrace.selectedCircuit K C).rename shaCell).and
    (messageLink K S C address)).and (lengthLink K S C)

theorem parts {K : Type} [Field K] (S C : ℕ)
    (address : Fin C → Fin S) (a : Cell S C → K)
    (h : (circuit K S C address).Holds a) :
    ((V2SHA256ActiveTrace.selectedCircuit K C).Holds (a ∘ shaCell) ∧
      (messageLink K S C address).Holds a) ∧
      (lengthLink K S C).Holds a := by
  simpa only [circuit, QuadraticSystem.holds_and,
    QuadraticSystem.holds_rename] using h

theorem decide_boolVal {K : Type} [Field K] (b : Bool) :
    decide ((boolVal b : K) = 1) = b := by
  cases b <;> simp [boolVal]

/-- Physical tape cells and the private native length force all input bits
of the active SHA trace, including the derived alive markers. -/
theorem source_bits {K : Type} [Field K]
    (S C L : ℕ) (hL : L ≤ C)
    (address : Fin C → Fin S) (packet : Fin S → Byte)
    (a : Cell S C → K) (h : (circuit K S C address).Holds a)
    (hslot : ∀ z : Fin S × Fin 8,
      a (tapeCell z) =
        boolVal ((BitVec.ofNat 8 (packet z.1).val).getLsbD z.2.val))
    (hlength : ∀ z : Fin (C + 1),
      a (lengthCell z) = boolVal (z.val = L)) :
    inputBits (((a ∘ shaCell) ∘ V2SHA256ActiveTrace.coreCell) ∘
      V2FiniteGateDAG.embed (V2SHA256ActiveTrace.roots C)) =
      V2SHA256ActivePad.honestBits C L hL (packet ∘ address) := by
  have hp := parts S C address a h
  have hstop (z : Fin (C + 1)) :
      (a ∘ shaCell ∘ V2SHA256ActiveTrace.markerCell)
        (V2SHA256ActivePad.stopCell z) = boolVal (z.val = L) := by
    have heq := hp.2 z
    simp only [lengthLink, MvPolynomial.eval_sub, MvPolynomial.eval_X] at heq
    exact (sub_eq_zero.mp heq).trans (hlength z)
  have hmarker := (V2SHA256ActiveTrace.selected_parts C
    (a ∘ shaCell) hp.1.1).1.2
  have halive (z : Fin (C + 2)) :
      (a ∘ shaCell ∘ V2SHA256ActiveTrace.markerCell)
        (V2SHA256ActivePad.aliveCell z) = boolVal (z.val ≤ L) :=
    V2SHA256ActivePad.marker_alive_of_stops C L hL
      (a ∘ shaCell ∘ V2SHA256ActiveTrace.markerCell) hmarker hstop z
  funext z
  cases z with
  | inl marker =>
    cases marker with
    | inl k =>
      have hv := halive k
      change decide (a (sourceCell (.inl (V2SHA256ActivePad.aliveCell k))) = 1) = _
      change a (sourceCell (.inl (V2SHA256ActivePad.aliveCell k))) =
        boolVal (k.val ≤ L) at hv
      rw [hv]
      exact decide_boolVal (k.val ≤ L)
    | inr k =>
      have hv := hstop k
      change decide (a (sourceCell (.inl (V2SHA256ActivePad.stopCell k))) = 1) = _
      change a (sourceCell (.inl (V2SHA256ActivePad.stopCell k))) =
        boolVal (k.val = L) at hv
      rw [hv]
      exact decide_boolVal (k.val = L)
  | inr z =>
    obtain ⟨k, j⟩ := z
    have heq := hp.1.2 (k, j)
    simp only [messageLink, MvPolynomial.eval_sub, MvPolynomial.eval_X] at heq
    have hv := (sub_eq_zero.mp heq).trans (hslot (address k, j))
    change decide (a (sourceCell (.inr (k, j))) = 1) = _
    rw [hv]
    exact decide_boolVal _

theorem sound_digest_bit {K : Type} [Field K]
    (S C L : ℕ) (hL : L ≤ C)
    (address : Fin C → Fin S) (packet : Fin S → Byte)
    (a : Cell S C → K) (h : (circuit K S C address).Holds a)
    (hslot : ∀ z : Fin S × Fin 8,
      a (tapeCell z) =
        boolVal ((BitVec.ofNat 8 (packet z.1).val).getLsbD z.2.val))
    (hlength : ∀ z : Fin (C + 1),
      a (lengthCell z) = boolVal (z.val = L))
    (i : Fin 32) (j : Fin 8) :
    a (digestCell i j) =
      boolVal ((BitVec.ofNat 8
        (SHA256.digest (V2SHA256ActivePad.selectedMessage C L hL
          (packet ∘ address)) i).val).getLsbD j.val) := by
  have hp := parts S C address a h
  exact V2SHA256ActiveTrace.selected_sound_native C L hL
    (packet ∘ address) (a ∘ shaCell) hp.1.1
    (source_bits S C L hL address packet a h hslot hlength) i j

noncomputable def honest {K : Type} [Field K]
    (S C L : ℕ) (hL : L ≤ C)
    (address : Fin C → Fin S) (packet : Fin S → Byte) : Cell S C → K
  | .inl (.inl z) => V2SHA256ActiveTrace.honestSelected C L hL (packet ∘ address) z
  | .inl (.inr (k, j)) =>
      boolVal ((BitVec.ofNat 8 (packet k).val).getLsbD j.val)
  | .inr z => boolVal (z.val = L)

theorem honest_holds {K : Type} [Field K]
    (S C L : ℕ) (hL : L ≤ C)
    (address : Fin C → Fin S) (packet : Fin S → Byte) :
    (circuit K S C address).Holds (honest S C L hL address packet) := by
  have hc : (V2SHA256ActiveTrace.selectedCircuit K C).Holds
      (honest S C L hL address packet ∘ shaCell) :=
    V2SHA256ActiveTrace.honestSelected_holds C L hL (packet ∘ address)
  have hm : (messageLink K S C address).Holds
      (honest S C L hL address packet) := by
    intro ⟨k, j⟩
    simp only [messageLink, MvPolynomial.eval_sub, MvPolynomial.eval_X]
    apply sub_eq_zero.mpr
    have hx : honest (K := K) S C L hL address packet (sourceCell (.inr (k, j))) =
        boolVal ((BitVec.ofNat 8 (packet (address k)).val).getLsbD j.val) := by
      simp only [sourceCell, shaCell, honest,
        V2SHA256ActiveTrace.coreCell, V2SHA256ActiveTrace.honestSelected]
      rw [V2FiniteGateDAG.honest_embed _ _ _
        (V2FiniteGateDAG.input_mem _ _)]
      rfl
    exact hx
  have hl : (lengthLink K S C).Holds
      (honest S C L hL address packet) := by
    intro k
    simp only [lengthLink, MvPolynomial.eval_sub, MvPolynomial.eval_X]
    apply sub_eq_zero.mpr
    have hx : honest (K := K) S C L hL address packet
        (sourceCell (.inl (V2SHA256ActivePad.stopCell k))) =
        boolVal (k.val = L) := by
      simp only [sourceCell, shaCell, honest,
        V2SHA256ActiveTrace.coreCell, V2SHA256ActiveTrace.honestSelected]
      rw [V2FiniteGateDAG.honest_embed _ _ _
        (V2FiniteGateDAG.input_mem _ _)]
      rfl
    exact hx
  simpa only [circuit, QuadraticSystem.holds_and,
    QuadraticSystem.holds_rename] using
      (show ((V2SHA256ActiveTrace.selectedCircuit K C).Holds
        (honest S C L hL address packet ∘ shaCell) ∧
        (messageLink K S C address).Holds
          (honest S C L hL address packet)) ∧
        (lengthLink K S C).Holds
          (honest S C L hL address packet) from ⟨⟨hc, hm⟩, hl⟩)

end GordieHowe.Folding.V2WalletCryptoActivePacket
