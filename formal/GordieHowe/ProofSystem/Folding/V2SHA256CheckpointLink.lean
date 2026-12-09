-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256ActiveTrace
public import GordieHowe.ProofSystem.Folding.V2SHA256Continuation

@[expose] public section

/-! A SHA continuation consumes a midstate produced by the same circuit. -/

namespace GordieHowe.Folding.V2SHA256CheckpointLink

open GordieHowe.QROM V2WalletHash V2SHA256GateCore V2SHA256WordGates
open V2SHA256FlatCompress V2SHA256RoundGates
open scoped Classical

abbrev ParentCell (C : ℕ) :=
  Option (V2FiniteGateDAG.Cell (V2SHA256ActiveTrace.roots C))
abbrev ChildCell (n : ℕ) :=
  Option (V2FiniteGateDAG.Cell (V2SHA256Continuation.roots n))
abbrev Cell (C n : ℕ) := ParentCell C ⊕ ChildCell n

noncomputable def parentBit (C n : ℕ)
    (q : Fin (V2SHA256ActivePad.closeBlocks C + 1))
    (w : Fin 8) (j : Fin 32) : Cell C n :=
  .inl (V2FiniteGateDAG.embed (V2SHA256ActiveTrace.roots C)
    (V2SHA256ActiveTrace.checkpointGate C q w j))

noncomputable def childBit (C n : ℕ) (w : Fin 8) (j : Fin 32) : Cell C n :=
  .inr (V2FiniteGateDAG.embed (V2SHA256Continuation.roots n)
    (.input (.inl (w, j))))

/-- These 256 linear equations are the physical fork-state wires. -/
noncomputable def linkSystem (K : Type) [Field K] (C n : ℕ)
    (q : Fin (V2SHA256ActivePad.closeBlocks C + 1)) :
    QuadraticSystem K (Cell C n) where
  Eq := Fin 8 × Fin 32
  polynomial z := MvPolynomial.X (parentBit C n q z.1 z.2) -
    MvPolynomial.X (childBit C n z.1 z.2)
  degree _ := by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    simp

noncomputable def circuit (K : Type) [Field K] (C n : ℕ)
    (q : Fin (V2SHA256ActivePad.closeBlocks C + 1)) :
    QuadraticSystem K (Cell C n) :=
  (((V2SHA256ActiveTrace.circuit K C).rename Sum.inl).and
    ((V2SHA256Continuation.circuit K n).rename Sum.inr)).and
    (linkSystem K C n q)

theorem circuit_parts {K : Type} [Field K] (C n : ℕ)
    (q : Fin (V2SHA256ActivePad.closeBlocks C + 1))
    (a : Cell C n → K) (h : (circuit K C n q).Holds a) :
    (V2SHA256ActiveTrace.circuit K C).Holds (a ∘ Sum.inl) ∧
    (V2SHA256Continuation.circuit K n).Holds (a ∘ Sum.inr) ∧
    (linkSystem K C n q).Holds a := by
  have ht := (show
    ((V2SHA256ActiveTrace.circuit K C).Holds (a ∘ Sum.inl) ∧
      (V2SHA256Continuation.circuit K n).Holds (a ∘ Sum.inr)) ∧
      (linkSystem K C n q).Holds a from by
        simpa only [circuit, QuadraticSystem.holds_and,
          QuadraticSystem.holds_rename] using h)
  exact ⟨ht.1.1, ht.1.2, ht.2⟩

theorem linked_bits {K : Type} [Field K] (C n : ℕ)
    (q : Fin (V2SHA256ActivePad.closeBlocks C + 1))
    (a : Cell C n → K) (h : (linkSystem K C n q).Holds a)
    (w : Fin 8) (j : Fin 32) :
    a (parentBit C n q w j) = a (childBit C n w j) := by
  change ∀ z : Fin 8 × Fin 32,
    MvPolynomial.eval a ((linkSystem K C n q).polynomial z) = 0 at h
  have hz := h (w, j)
  simpa only [linkSystem, MvPolynomial.eval_sub, MvPolynomial.eval_X,
    sub_eq_zero] using hz

theorem child_start_native {K : Type} [Field K]
    (C L n : ℕ) (hL : L ≤ C) (msg : Fin C → Byte)
    (q : Fin (V2SHA256ActivePad.closeBlocks C + 1))
    (hq : q.val ≤ V2SHA256ActivePad.closeBlocks L)
    (a : Cell C n → K) (h : (circuit K C n q).Holds a)
    (hsource : inputBits
      ((a ∘ Sum.inl) ∘ V2FiniteGateDAG.embed (V2SHA256ActiveTrace.roots C)) =
      V2SHA256ActivePad.honestBits C L hL msg) :
    evalState
      (inputBits ((a ∘ Sum.inr) ∘
        V2FiniteGateDAG.embed (V2SHA256Continuation.roots n)))
      (V2SHA256Continuation.startWords n) =
      V2SHA256Midstate.prefixState
        (SHA256.pad (V2SHA256ActivePad.selectedMessage C L hL msg)).toArray q.val := by
  obtain ⟨hparent, _, hlink⟩ := circuit_parts C n q a h
  apply V2SHA256Continuation.evalState_startWords_native
  intro w j
  have hp := V2SHA256ActiveTrace.circuit_sound_checkpoint C L hL msg q hq
    (a ∘ Sum.inl) hparent hsource w j
  have heq := linked_bits C n q a hlink w j
  have hc : (a ∘ Sum.inr)
      (V2FiniteGateDAG.embed (V2SHA256Continuation.roots n)
        (.input (.inl (w, j)))) =
      boolVal ((stateWord
        (V2SHA256Midstate.prefixState
          (SHA256.pad (V2SHA256ActivePad.selectedMessage C L hL msg)).toArray q.val)
        w).toBitVec.getLsbD j.val) := by
    exact heq.symm.trans hp
  unfold inputBits
  simp only [Function.comp_apply]
  simp only [Function.comp_apply] at hc
  cases hb : (stateWord
    (V2SHA256Midstate.prefixState
      (SHA256.pad (V2SHA256ActivePad.selectedMessage C L hL msg)).toArray q.val)
    w).toBitVec.getLsbD j.val <;>
    simp only [BitVec.getLsbD_eq_getElem j.isLt] at hb <;>
    simp [hb, boolVal] at hc ⊢ <;>
    simp [hc]

/-- The linked fork computes the native digest from its parent's committed
checkpoint and the exact canonical padded suffix bytes. In particular, the
parent midstate is supplied by 256 equations in `circuit`, rather than by an
unconstrained child witness. The suffix-byte source is the packet-tape link
to be supplied by the caller. -/
theorem child_digest_native {K : Type} [Field K]
    (C L : ℕ) (hL : L ≤ C) (msg : Fin C → Byte)
    (q : Fin (V2SHA256ActivePad.closeBlocks C + 1))
    (hq : q.val ≤ V2SHA256ActivePad.closeBlocks L)
    (a : Cell C
      ((SHA256.pad (V2SHA256ActivePad.selectedMessage C L hL msg)).toArray.size / 64 - q.val) → K)
    (h : (circuit K C
      ((SHA256.pad (V2SHA256ActivePad.selectedMessage C L hL msg)).toArray.size / 64 - q.val)
      q).Holds a)
    (hsource : inputBits
      ((a ∘ Sum.inl) ∘ V2FiniteGateDAG.embed (V2SHA256ActiveTrace.roots C)) =
      V2SHA256ActivePad.honestBits C L hL msg)
    (hbytes : ∀ b : Fin ((SHA256.pad
        (V2SHA256ActivePad.selectedMessage C L hL msg)).toArray.size / 64 - q.val),
      ∀ off : Fin 64, ∀ j : Fin 8,
      inputBits ((a ∘ Sum.inr) ∘ V2FiniteGateDAG.embed
        (V2SHA256Continuation.roots
          ((SHA256.pad (V2SHA256ActivePad.selectedMessage C L hL msg)).toArray.size / 64 - q.val)))
        (.inr (b, off, j)) =
      (BitVec.ofNat 8
        (((SHA256.pad (V2SHA256ActivePad.selectedMessage C L hL msg)).toArray)[64 *
          (q.val + b.val) + off.val]'(by
            have := b.isLt; have := off.isLt; omega)).val).getLsbD j.val)
    (i : Fin 32) (j : Fin 8) :
    a (.inr (V2FiniteGateDAG.embed
      (V2SHA256Continuation.roots
        ((SHA256.pad (V2SHA256ActivePad.selectedMessage C L hL msg)).toArray.size / 64 - q.val))
      (V2SHA256Continuation.outputGate
        ((SHA256.pad (V2SHA256ActivePad.selectedMessage C L hL msg)).toArray.size / 64 - q.val)
        i j))) =
      boolVal ((BitVec.ofNat 8
        (SHA256.digest (V2SHA256ActivePad.selectedMessage C L hL msg) i).val).getLsbD j.val) := by
  let short := V2SHA256ActivePad.selectedMessage C L hL msg
  let p := (SHA256.pad short).toArray
  let n := p.size / 64 - q.val
  obtain ⟨_, hchild, _⟩ := circuit_parts C n q a h
  have hqpad : q.val ≤ p.size / 64 := by
    have hb := V2SHA256ActivePad.closeBlocks_pad short
    rw [V2SHA256ActivePad.selectedMessage_length] at hb
    simpa only [p, List.size_toArray, ← hb] using hq
  have hstart := child_start_native C L n hL msg q hq a h hsource
  have hblocks (b : Fin n) :
      V2SHA256AdvanceGates.evalWindow
        (inputBits ((a ∘ Sum.inr) ∘ V2FiniteGateDAG.embed
          (V2SHA256Continuation.roots n)))
        (V2SHA256Continuation.blockWords n b) =
      SHA256.wordAt p ⟨q.val + b.val, by have := b.isLt; omega⟩ :=
    V2SHA256Continuation.evalWindow_blockWords_native_of_bytes p q.val hqpad
      (inputBits ((a ∘ Sum.inr) ∘ V2FiniteGateDAG.embed
        (V2SHA256Continuation.roots n))) hbytes b
  exact V2SHA256Continuation.sound_native_digest_bit short q.val hqpad
    (a ∘ Sum.inr) hchild hstart hblocks i j

end GordieHowe.Folding.V2SHA256CheckpointLink
