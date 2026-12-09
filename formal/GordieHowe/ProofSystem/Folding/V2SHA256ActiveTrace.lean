-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256ActivePad

@[expose] public section

/-! One fixed SHA-256 DAG with a state after every possible close block. -/

namespace GordieHowe.Folding.V2SHA256ActiveTrace

open GordieHowe.QROM V2WalletHash V2SHA256GateCore
open V2SHA256WordGates V2SHA256RoundGates V2SHA256AdvanceGates
  V2SHA256FlatCompress V2SHA256BytePacking
open scoped Classical

def initialWords (C : ℕ) : Words (V2SHA256ActivePad.PadInput C) :=
  ⟨V2SHA256FlatDigest.constWord SHA256.iv.a,
   V2SHA256FlatDigest.constWord SHA256.iv.b,
   V2SHA256FlatDigest.constWord SHA256.iv.c,
   V2SHA256FlatDigest.constWord SHA256.iv.d,
   V2SHA256FlatDigest.constWord SHA256.iv.e,
   V2SHA256FlatDigest.constWord SHA256.iv.f,
   V2SHA256FlatDigest.constWord SHA256.iv.g,
   V2SHA256FlatDigest.constWord SHA256.iv.h⟩

theorem evalState_initialWords (C : ℕ)
    (bits : V2SHA256ActivePad.PadInput C → Bool) :
    evalState bits (initialWords C) = SHA256.iv := by
  simp [initialWords, evalState, V2SHA256FlatDigest.evalBV_constWord]

def byteWires (C : ℕ) (b : Fin (V2SHA256ActivePad.closeBlocks C))
    (i : Fin 16) : ByteWires (V2SHA256ActivePad.PadInput C) :=
  fun off j => V2SHA256ActivePad.padGate C
    ⟨64 * b.val + 4 * i.val + off.val,
      by have := b.isLt; have := i.isLt; have := off.isLt; omega⟩ j

def blockWords (C : ℕ) (b : Fin (V2SHA256ActivePad.closeBlocks C)) :
    Window (V2SHA256ActivePad.PadInput C) :=
  fun i => packedWord (byteWires C b i)

def stateAfter (C : ℕ) (t : Fin (V2SHA256ActivePad.closeBlocks C + 1)) :
    Words (V2SHA256ActivePad.PadInput C) :=
  (List.finRange t.val).foldl
    (fun state b => compressWords state (blockWords C
      ⟨b.val, by have := b.isLt; have := t.isLt; omega⟩))
    (initialWords C)

def closeState (C : ℕ) (L : Fin (C + 1)) :
    Words (V2SHA256ActivePad.PadInput C) :=
  stateAfter C ⟨V2SHA256ActivePad.closeBlocks L.val,
    by
      have hL : L.val ≤ C := by have := L.isLt; omega
      have := V2SHA256ActivePad.closeBlocks_mono hL
      omega⟩

def outputGate (C : ℕ) (L : Fin (C + 1)) (i : Fin 32) (j : Fin 8) :
    Gate (V2SHA256ActivePad.PadInput C) :=
  V2SHA256OutputPacking.digestGate (closeState C L) i j

/-- Every complete-block SHA state is exposed as a committed producer cell
for later challenge-point branches. -/
def checkpointGate (C : ℕ)
    (b : Fin (V2SHA256ActivePad.closeBlocks C + 1))
    (w : Fin 8) (j : Fin 32) : Gate (V2SHA256ActivePad.PadInput C) :=
  outWord (stateAfter C b) w j

noncomputable irreducible_def roots (C : ℕ) :
    Finset (Gate (V2SHA256ActivePad.PadInput C)) :=
  (Finset.univ.image (fun z : Fin (C + 1) × Fin 32 × Fin 8 =>
    outputGate C z.1 z.2.1 z.2.2)) ∪
  (Finset.univ.image (fun z :
      Fin (V2SHA256ActivePad.closeBlocks C + 1) × Fin 8 × Fin 32 =>
    checkpointGate C z.1 z.2.1 z.2.2))

noncomputable def circuit (K : Type) [Field K] (C : ℕ) :
    QuadraticSystem K (Option (V2FiniteGateDAG.Cell (roots C))) :=
  V2FiniteGateDAG.circuit (K := K) (roots C)

theorem honest_holds {K : Type} [Field K] (C L : ℕ) (hL : L ≤ C)
    (msg : Fin C → Byte) :
    (circuit K C).Holds
      (V2FiniteGateDAG.honest (roots C)
        (V2SHA256ActivePad.honestBits C L hL msg)) :=
  V2FiniteGateDAG.honest_holds (roots C)
    (V2SHA256ActivePad.honestBits C L hL msg)

theorem evalState_stateAfter (C : ℕ)
    (bits : V2SHA256ActivePad.PadInput C → Bool)
    (t : Fin (V2SHA256ActivePad.closeBlocks C + 1)) :
    evalState bits (stateAfter C t) =
      (List.finRange t.val).foldl
        (fun s b => SHA256.compress s
          (evalWindow bits (blockWords C
            ⟨b.val, by have := b.isLt; have := t.isLt; omega⟩))) SHA256.iv := by
  have hfold (ls : List (Fin t.val))
      (state : Words (V2SHA256ActivePad.PadInput C)) :
      evalState bits
        (ls.foldl (fun state b => compressWords state
          (blockWords C ⟨b.val, by have := b.isLt; have := t.isLt; omega⟩)) state) =
        ls.foldl (fun s b => SHA256.compress s
          (evalWindow bits (blockWords C
            ⟨b.val, by have := b.isLt; have := t.isLt; omega⟩)))
          (evalState bits state) := by
    induction ls generalizing state with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.foldl_cons]
      rw [ih, evalState_compressWords]
  exact (hfold (List.finRange t.val) (initialWords C)).trans
    (by rw [evalState_initialWords])

/-- Each active block's sixteen symbolic words are the native big-endian
SHA words from the selected, exactly padded private-length message. -/
theorem evalWindow_blockWords_native (C L : ℕ) (hL : L ≤ C)
    (msg : Fin C → Byte) (b : Fin (V2SHA256ActivePad.closeBlocks L)) :
    evalWindow (V2SHA256ActivePad.honestBits C L hL msg)
      (blockWords C (Fin.castLE (V2SHA256ActivePad.closeBlocks_mono hL) b)) =
      SHA256.wordAt
        (SHA256.pad (V2SHA256ActivePad.selectedMessage C L hL msg)).toArray
        ⟨b.val, by
          rw [List.size_toArray, ← V2SHA256ActivePad.closeBlocks_pad,
            V2SHA256ActivePad.selectedMessage_length]
          exact b.isLt⟩ := by
  let p := (SHA256.pad (V2SHA256ActivePad.selectedMessage C L hL msg)).toArray
  let B : Fin (V2SHA256ActivePad.closeBlocks C) :=
    Fin.castLE (V2SHA256ActivePad.closeBlocks_mono hL) b
  let N : Fin (p.size / 64) := ⟨b.val, by
    rw [List.size_toArray, ← V2SHA256ActivePad.closeBlocks_pad,
      V2SHA256ActivePad.selectedMessage_length]
    exact b.isLt⟩
  funext i
  apply UInt32.toBitVec_inj.mp
  have hbyte (r : Fin 4) (j : Fin 8) :
      (byteWires C B i r j).eval (V2SHA256ActivePad.honestBits C L hL msg) =
        nativeByteBits p N i (r, j) := by
    let k : Fin (64 * V2SHA256ActivePad.closeBlocks C) :=
      ⟨64 * B.val + 4 * i.val + r.val,
        by have := B.isLt; have := i.isLt; have := r.isLt; omega⟩
    have hk : k.val < (SHA256.pad
        (V2SHA256ActivePad.selectedMessage C L hL msg)).length := by
      have hblock := b.isLt
      have hi := i.isLt
      have hr := r.isLt
      have hmultiple := SHA256.pad_multiple
        (V2SHA256ActivePad.selectedMessage C L hL msg)
      have hblocks := V2SHA256ActivePad.closeBlocks_pad
        (V2SHA256ActivePad.selectedMessage C L hL msg)
      have hmsglen := V2SHA256ActivePad.selectedMessage_length C L hL msg
      rw [hmsglen] at hblocks
      have hpadlen : (SHA256.pad
          (V2SHA256ActivePad.selectedMessage C L hL msg)).length =
          64 * V2SHA256ActivePad.closeBlocks L := by omega
      dsimp [k, B]
      omega
    have hg := V2SHA256ActivePad.padGate_eval_native C L hL msg k j hk
    simpa [byteWires, k, B, N, nativeByteBits, byteAt, p,
      List.getElem_toArray, Fin.castLE] using hg
  have hpoint (j : Fin 32) :
      (blockWords C B i j).eval (V2SHA256ActivePad.honestBits C L hL msg) =
      (packedWord (fun r t => Gate.input (r, t)) j).eval
        (nativeByteBits p N i) := by
    simp only [blockWords, packedWord]
    split_ifs <;> simp only [Gate.eval] <;> exact hbyte _ _
  have hw : evalBV (V2SHA256ActivePad.honestBits C L hL msg)
      (blockWords C B i) =
      evalBV (nativeByteBits p N i)
        (packedWord (fun r t => Gate.input (r, t))) := by
    apply BitVec.eq_of_getLsbD_eq
    intro z hz
    change (evalBV (V2SHA256ActivePad.honestBits C L hL msg)
      (blockWords C B i)).getLsbD (⟨z, hz⟩ : Fin 32).val =
      (evalBV (nativeByteBits p N i)
        (packedWord (fun r t => Gate.input (r, t)))).getLsbD
          (⟨z, hz⟩ : Fin 32).val
    rw [evalBV_bit, evalBV_bit]
    exact hpoint ⟨z, hz⟩
  change evalBV (V2SHA256ActivePad.honestBits C L hL msg)
    (blockWords C B i) = (SHA256.wordAt p N i).toBitVec
  rw [hw, packedWord_native]

theorem evalState_closeState_native (C L : ℕ) (hL : L ≤ C)
    (msg : Fin C → Byte) :
    evalState (V2SHA256ActivePad.honestBits C L hL msg)
      (closeState C ⟨L, by omega⟩) =
      (List.finRange (V2SHA256ActivePad.closeBlocks L)).foldl
        (fun s b => SHA256.compress s
          (SHA256.wordAt
            (SHA256.pad (V2SHA256ActivePad.selectedMessage C L hL msg)).toArray
            ⟨b.val, by
              rw [List.size_toArray, ← V2SHA256ActivePad.closeBlocks_pad,
                V2SHA256ActivePad.selectedMessage_length]
              exact b.isLt⟩)) SHA256.iv := by
  unfold closeState
  rw [evalState_stateAfter]
  have hstep (s : SHA256.State) (b : Fin (V2SHA256ActivePad.closeBlocks L)) :
      SHA256.compress s
        (evalWindow (V2SHA256ActivePad.honestBits C L hL msg)
          (blockWords C ⟨b.val, by
            have := b.isLt
            have := V2SHA256ActivePad.closeBlocks_mono hL
            omega⟩)) =
      SHA256.compress s
        (SHA256.wordAt
          (SHA256.pad (V2SHA256ActivePad.selectedMessage C L hL msg)).toArray
          ⟨b.val, by
            rw [List.size_toArray, ← V2SHA256ActivePad.closeBlocks_pad,
              V2SHA256ActivePad.selectedMessage_length]
            exact b.isLt⟩) := by
    exact congrArg (SHA256.compress s)
      (by simpa only [Fin.castLE] using
        evalWindow_blockWords_native C L hL msg b)
  simp only [hstep]

theorem finRange_take_cast (N q : ℕ) (hq : q ≤ N) :
    (List.finRange N).take q =
      (List.finRange q).map (fun b : Fin q => Fin.castLE hq b) := by
  apply List.ext_getElem
  · simp [hq]
  · intro n h₁ h₂
    simp only [List.getElem_take, List.getElem_map, List.getElem_finRange]
    apply Fin.ext
    rfl

set_option maxHeartbeats 2000000 in
/-- The producer state at a common complete-block checkpoint agrees with
the native raw SHA midstate, before any close padding is applied. -/
theorem evalState_checkpoint_native (C L : ℕ) (hL : L ≤ C)
    (msg : Fin C → Byte)
    (q : Fin (V2SHA256ActivePad.closeBlocks C + 1))
    (hq : q.val ≤ V2SHA256ActivePad.closeBlocks L) :
    evalState (V2SHA256ActivePad.honestBits C L hL msg)
      (stateAfter C q) =
      V2SHA256Midstate.prefixState
        (SHA256.pad (V2SHA256ActivePad.selectedMessage C L hL msg)).toArray q.val := by
  let p := (SHA256.pad (V2SHA256ActivePad.selectedMessage C L hL msg)).toArray
  have hqp : q.val ≤ p.size / 64 := by
    have hb := V2SHA256ActivePad.closeBlocks_pad
      (V2SHA256ActivePad.selectedMessage C L hL msg)
    rw [V2SHA256ActivePad.selectedMessage_length] at hb
    simpa only [p, List.size_toArray, ← hb] using hq
  rw [evalState_stateAfter]
  unfold V2SHA256Midstate.prefixState
  rw [finRange_take_cast (p.size / 64) q.val hqp, List.foldl_map]
  have hstep (s : SHA256.State) (b : Fin q.val) :
      SHA256.compress s
        (evalWindow (V2SHA256ActivePad.honestBits C L hL msg)
          (blockWords C ⟨b.val, by have := b.isLt; have := q.isLt; omega⟩)) =
      V2SHA256Midstate.step p s (Fin.castLE hqp b) := by
    let bL : Fin (V2SHA256ActivePad.closeBlocks L) :=
      Fin.castLE hq b
    have hw := evalWindow_blockWords_native C L hL msg bL
    have hb : (Fin.castLE (V2SHA256ActivePad.closeBlocks_mono hL) bL) =
        (⟨b.val, by have := b.isLt; have := q.isLt; omega⟩ :
          Fin (V2SHA256ActivePad.closeBlocks C)) := by
      apply Fin.ext
      simp [bL, Fin.castLE]
    have hn : (⟨bL.val, by
          rw [List.size_toArray, ← V2SHA256ActivePad.closeBlocks_pad,
            V2SHA256ActivePad.selectedMessage_length]
          exact bL.isLt⟩ : Fin (p.size / 64)) = Fin.castLE hqp b := by
      apply Fin.ext
      simp [bL, Fin.castLE]
    rw [hb, hn] at hw
    exact congrArg (SHA256.compress s) hw
  simp only [hstep]
  rfl

theorem checkpointGate_eval_native (C L : ℕ) (hL : L ≤ C)
    (msg : Fin C → Byte)
    (q : Fin (V2SHA256ActivePad.closeBlocks C + 1))
    (hq : q.val ≤ V2SHA256ActivePad.closeBlocks L)
    (w : Fin 8) (j : Fin 32) :
    (checkpointGate C q w j).eval
      (V2SHA256ActivePad.honestBits C L hL msg) =
      (stateWord
        (V2SHA256Midstate.prefixState
          (SHA256.pad (V2SHA256ActivePad.selectedMessage C L hL msg)).toArray q.val)
        w).toBitVec.getLsbD j.val := by
  have hb := evalBV_bit (V2SHA256ActivePad.honestBits C L hL msg)
    (outWord (stateAfter C q) w) j
  have hw := evalState_outWord (V2SHA256ActivePad.honestBits C L hL msg)
    (stateAfter C q) w
  change (outWord (stateAfter C q) w j).eval
    (V2SHA256ActivePad.honestBits C L hL msg) = _
  rw [← hb, ← hw, evalState_checkpoint_native C L hL msg q hq]

theorem circuit_sound_checkpoint {K : Type} [Field K]
    (C L : ℕ) (hL : L ≤ C) (msg : Fin C → Byte)
    (q : Fin (V2SHA256ActivePad.closeBlocks C + 1))
    (hq : q.val ≤ V2SHA256ActivePad.closeBlocks L)
    (a : Option (V2FiniteGateDAG.Cell (roots C)) → K)
    (h : (circuit K C).Holds a)
    (hsource : inputBits (a ∘ V2FiniteGateDAG.embed (roots C)) =
      V2SHA256ActivePad.honestBits C L hL msg)
    (w : Fin 8) (j : Fin 32) :
    a (V2FiniteGateDAG.embed (roots C) (checkpointGate C q w j)) =
      boolVal ((stateWord
        (V2SHA256Midstate.prefixState
          (SHA256.pad (V2SHA256ActivePad.selectedMessage C L hL msg)).toArray q.val)
        w).toBitVec.getLsbD j.val) := by
  have hr : checkpointGate C q w j ∈ roots C := by
    rw [roots]
    exact Finset.mem_union_right _ (Finset.mem_image.mpr
      ⟨(q, w, j), Finset.mem_univ _, rfl⟩)
  rw [V2FiniteGateDAG.sound (roots C) a h _ hr, hsource]
  exact congrArg boolVal (checkpointGate_eval_native C L hL msg q hq w j)

theorem outputGate_eval_native (C L : ℕ) (hL : L ≤ C)
    (msg : Fin C → Byte) (i : Fin 32) (j : Fin 8) :
    (outputGate C ⟨L, by omega⟩ i j).eval
      (V2SHA256ActivePad.honestBits C L hL msg) =
      (BitVec.ofNat 8
        (SHA256.digest (V2SHA256ActivePad.selectedMessage C L hL msg) i).val).getLsbD j.val := by
  rw [outputGate, V2SHA256OutputPacking.digestGate_eval,
    evalState_closeState_native]
  let short := V2SHA256ActivePad.selectedMessage C L hL msg
  have hnative := V2SHA256FlatDigest.native_digest short
  rw [V2SHA256FlatDigest.evalState_symbolicState_native] at hnative
  rw [hnative]
  have hlen : short.length = L := V2SHA256ActivePad.selectedMessage_length C L hL msg
  have hblocks := V2SHA256ActivePad.closeBlocks_pad short
  rw [hlen] at hblocks
  have hsize : (SHA256.pad short).toArray.size / 64 =
      V2SHA256ActivePad.closeBlocks L := by
    simpa only [List.size_toArray] using hblocks.symm
  have hlist : (List.finRange ((SHA256.pad short).toArray.size / 64)) =
      (List.finRange (V2SHA256ActivePad.closeBlocks L)).map
        (fun b => Fin.cast hsize.symm b) := by
    apply List.ext_getElem
    · simpa only [List.length_finRange, List.length_map,
        List.size_toArray] using hblocks.symm
    · intro n hn₁ hn₂
      simp only [List.getElem_map, List.getElem_finRange]
      apply Fin.ext
      rfl
  rw [hlist, List.foldl_map]
  rfl

/-- A single public-capacity DAG contains every possible private close
state. If its input bits are the committed packet bytes and valid length
markers, the selected candidate is the native SHA-256 digest. -/
theorem circuit_sound_native {K : Type} [Field K]
    (C L : ℕ) (hL : L ≤ C) (msg : Fin C → Byte)
    (a : Option (V2FiniteGateDAG.Cell (roots C)) → K)
    (h : (circuit K C).Holds a)
    (hsource : inputBits (a ∘ V2FiniteGateDAG.embed (roots C)) =
      V2SHA256ActivePad.honestBits C L hL msg)
    (i : Fin 32) (j : Fin 8) :
    a (V2FiniteGateDAG.embed (roots C)
      (outputGate C ⟨L, by omega⟩ i j)) =
      boolVal ((BitVec.ofNat 8
        (SHA256.digest (V2SHA256ActivePad.selectedMessage C L hL msg) i).val).getLsbD j.val) := by
  have hr : outputGate C ⟨L, by omega⟩ i j ∈ roots C := by
    rw [roots]
    exact Finset.mem_union_left _ (Finset.mem_image.mpr
      ⟨(⟨L, by omega⟩, i, j), Finset.mem_univ _, rfl⟩)
  rw [V2FiniteGateDAG.sound (roots C) a h _ hr, hsource]
  exact congrArg boolVal (outputGate_eval_native C L hL msg i j)

abbrev SelectedCell (C : ℕ) :=
  Option (V2FiniteGateDAG.Cell (roots C)) ⊕ (Fin 32 × Fin 8)

def coreCell {C : ℕ}
    (z : Option (V2FiniteGateDAG.Cell (roots C))) : SelectedCell C := .inl z
def digestCell {C : ℕ} (z : Fin 32 × Fin 8) : SelectedCell C := .inr z

noncomputable def markerCell {C : ℕ}
    (z : V2SHA256ActivePad.MarkerCell C) : SelectedCell C :=
  coreCell (V2FiniteGateDAG.embed (roots C) (.input (.inl z)))

noncomputable def candidateCell {C : ℕ}
    (L : Fin (C + 1)) (i : Fin 32) (j : Fin 8) : SelectedCell C :=
  coreCell (V2FiniteGateDAG.embed (roots C) (outputGate C L i j))

/-- Exactly 256 quadratic equations select the SHA state at the private
active length, from all candidate close states in the same fixed DAG. -/
noncomputable def selectSystem (K : Type) [Field K] (C : ℕ) :
    QuadraticSystem K (SelectedCell C) where
  Eq := Fin 32 × Fin 8
  polynomial z := MvPolynomial.X (digestCell z) -
    ∑ L : Fin (C + 1),
      MvPolynomial.X (markerCell (V2SHA256ActivePad.stopCell L)) *
        MvPolynomial.X (candidateCell L z.1 z.2)
  degree z := by
    apply (MvPolynomial.totalDegree_sub _ _).trans
    apply (max_le_iff).mpr
    constructor
    · simp
    · apply MvPolynomial.totalDegree_finsetSum_le
      intro L hL
      exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

noncomputable def selectedCircuit (K : Type) [Field K] (C : ℕ) :
    QuadraticSystem K (SelectedCell C) :=
  ((circuit K C).rename coreCell).and
    ((V2SHA256ActivePad.markerCircuit K C).rename markerCell) |>.and
    (selectSystem K C)

theorem selected_parts {K : Type} [Field K] (C : ℕ)
    (a : SelectedCell C → K)
    (h : (selectedCircuit K C).Holds a) :
    ((circuit K C).Holds (a ∘ coreCell) ∧
      (V2SHA256ActivePad.markerCircuit K C).Holds (a ∘ markerCell)) ∧
      (selectSystem K C).Holds a := by
  simpa only [selectedCircuit, QuadraticSystem.holds_and,
    QuadraticSystem.holds_rename] using h

/-- One-hot active-length markers make the selected bit exactly the
corresponding candidate digest bit. The marker circuit constrains these
markers; the packet parser supplies the actual private length `L`. -/
theorem selected_bit {K : Type} [Field K] (C L : ℕ) (hL : L ≤ C)
    (a : SelectedCell C → K)
    (h : (selectSystem K C).Holds a)
    (hstop : ∀ t : Fin (C + 1),
      a (markerCell (V2SHA256ActivePad.stopCell t)) = boolVal (t.val = L))
    (i : Fin 32) (j : Fin 8) :
    a (digestCell (i, j)) = a (candidateCell ⟨L, by omega⟩ i j) := by
  have hs := h (i, j)
  simp only [selectSystem, MvPolynomial.eval_sub, MvPolynomial.eval_X,
    map_sum, MvPolynomial.eval_mul] at hs
  have hsum : (∑ t : Fin (C + 1),
      a (markerCell (V2SHA256ActivePad.stopCell t)) *
        a (candidateCell t i j)) =
        a (candidateCell ⟨L, by omega⟩ i j) := by
    rw [Finset.sum_eq_single ⟨L, by omega⟩]
    · rw [hstop]
      simp [boolVal]
    · intro t ht hne
      have hneq : t.val ≠ L := by
        intro heq
        apply hne
        exact Fin.ext heq
      rw [hstop]
      simp [boolVal, hneq]
    · simp
  exact (sub_eq_zero.mp hs).trans hsum

theorem selected_sound_native {K : Type} [Field K]
    (C L : ℕ) (hL : L ≤ C) (msg : Fin C → Byte)
    (a : SelectedCell C → K)
    (h : (selectedCircuit K C).Holds a)
    (hsource : inputBits ((a ∘ coreCell) ∘ V2FiniteGateDAG.embed (roots C)) =
      V2SHA256ActivePad.honestBits C L hL msg)
    (i : Fin 32) (j : Fin 8) :
    a (digestCell (i, j)) =
      boolVal ((BitVec.ofNat 8
        (SHA256.digest (V2SHA256ActivePad.selectedMessage C L hL msg) i).val).getLsbD j.val) := by
  have hp := selected_parts C a h
  have hstop (t : Fin (C + 1)) :
      a (markerCell (V2SHA256ActivePad.stopCell t)) = boolVal (t.val = L) := by
    let x := a (markerCell (V2SHA256ActivePad.stopCell t))
    have heq := hp.1.2 (.inr (.inl t))
    simp only [V2SHA256ActivePad.markerCircuit, MvPolynomial.eval_sub,
      MvPolynomial.eval_mul, MvPolynomial.eval_X] at heq
    have hmul : x * (x - 1) = 0 := by
      calc
        x * (x - 1) = x * x - x := by ring
        _ = 0 := heq
    have hbool : x = 0 ∨ x = 1 := by
      rcases mul_eq_zero.mp hmul with hzero | hone
      · exact Or.inl hzero
      · exact Or.inr (sub_eq_zero.mp hone)
    by_cases ht : t.val = L
    · have hone : x = 1 := by
        by_contra hne
        have hb := congrFun hsource (.inl (V2SHA256ActivePad.stopCell t))
        simp [inputBits, Function.comp_apply, x, markerCell,
          V2SHA256ActivePad.honestBits, V2SHA256ActivePad.stopCell,
          ht, hne] at hb
        exact hne (of_decide_eq_true hb)
      simpa [boolVal, ht, x] using hone
    · have hne : x ≠ 1 := by
        intro hone
        have hb := congrFun hsource (.inl (V2SHA256ActivePad.stopCell t))
        simp [inputBits, Function.comp_apply, x, markerCell,
          V2SHA256ActivePad.honestBits, V2SHA256ActivePad.stopCell,
          ht, hone] at hb
        exact (of_decide_eq_false hb) hone
      rcases hbool with hzero | hone
      · simpa [boolVal, ht, x] using hzero
      · exact False.elim (hne hone)
  rw [selected_bit C L hL a hp.2 hstop i j]
  exact circuit_sound_native C L hL msg (a ∘ coreCell) hp.1.1 hsource i j

noncomputable def honestSelected {K : Type} [Field K]
    (C L : ℕ) (hL : L ≤ C) (msg : Fin C → Byte) : SelectedCell C → K
  | .inl z => V2FiniteGateDAG.honest (roots C)
      (V2SHA256ActivePad.honestBits C L hL msg) z
  | .inr (i, j) => boolVal ((BitVec.ofNat 8
      (SHA256.digest (V2SHA256ActivePad.selectedMessage C L hL msg) i).val).getLsbD j.val)

theorem honestSelected_holds {K : Type} [Field K]
    (C L : ℕ) (hL : L ≤ C) (msg : Fin C → Byte) :
    (selectedCircuit K C).Holds (honestSelected C L hL msg) := by
  let a : SelectedCell C → K := honestSelected C L hL msg
  have hc : (circuit K C).Holds (a ∘ coreCell) := honest_holds C L hL msg
  have hmarker_eq : (a ∘ markerCell) =
      V2SHA256ActivePad.honestMarker C L hL := by
    funext z
    cases z with
    | inl k =>
      simp only [Function.comp_apply, markerCell, coreCell, a, honestSelected]
      rw [V2FiniteGateDAG.honest_embed _ _ _
        (V2FiniteGateDAG.input_mem _ _)]
      rfl
    | inr k =>
      simp only [Function.comp_apply, markerCell, coreCell, a, honestSelected]
      rw [V2FiniteGateDAG.honest_embed _ _ _
        (V2FiniteGateDAG.input_mem _ _)]
      rfl
  have hm : (V2SHA256ActivePad.markerCircuit K C).Holds
      (a ∘ markerCell) := by
    rw [hmarker_eq]
    exact V2SHA256ActivePad.marker_honest C L hL
  have hstop (t : Fin (C + 1)) :
      a (markerCell (V2SHA256ActivePad.stopCell t)) = boolVal (t.val = L) := by
    have hz := congrFun hmarker_eq (V2SHA256ActivePad.stopCell t)
    simpa only [Function.comp_apply, V2SHA256ActivePad.honestMarker,
      V2SHA256ActivePad.stopCell] using hz
  have hs : (selectSystem K C).Holds a := by
    intro ⟨i, j⟩
    simp only [selectSystem, MvPolynomial.eval_sub,
      MvPolynomial.eval_X, map_sum, MvPolynomial.eval_mul]
    apply sub_eq_zero.mpr
    have hsum : (∑ t : Fin (C + 1),
        a (markerCell (V2SHA256ActivePad.stopCell t)) *
          a (candidateCell t i j)) =
          a (candidateCell ⟨L, by omega⟩ i j) := by
      rw [Finset.sum_eq_single ⟨L, by omega⟩]
      · rw [hstop]
        simp [boolVal]
      · intro t ht hne
        have hneq : t.val ≠ L := by
          intro heq
          apply hne
          exact Fin.ext heq
        rw [hstop]
        simp [boolVal, hneq]
      · simp
    rw [hsum]
    have hsource : inputBits ((a ∘ coreCell) ∘ V2FiniteGateDAG.embed (roots C)) =
        V2SHA256ActivePad.honestBits C L hL msg := by
      exact V2FiniteGateDAG.inputBits_honest (roots C)
        (V2SHA256ActivePad.honestBits C L hL msg)
    have hout := circuit_sound_native C L hL msg (a ∘ coreCell)
      hc hsource i j
    change boolVal ((BitVec.ofNat 8
      (SHA256.digest (V2SHA256ActivePad.selectedMessage C L hL msg) i).val).getLsbD j.val) =
      a (candidateCell ⟨L, by omega⟩ i j)
    exact hout.symm
  simpa only [selectedCircuit, QuadraticSystem.holds_and,
    QuadraticSystem.holds_rename] using
      (show ((circuit K C).Holds (a ∘ coreCell) ∧
        (V2SHA256ActivePad.markerCircuit K C).Holds (a ∘ markerCell)) ∧
        (selectSystem K C).Holds a from ⟨⟨hc, hm⟩, hs⟩)

end GordieHowe.Folding.V2SHA256ActiveTrace
