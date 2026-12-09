-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256Midstate
public import GordieHowe.ProofSystem.Folding.V2FiniteGateDAG

@[expose] public section

/-! A fixed-size finite quadratic SHA-256 continuation from shared midstate. -/

namespace GordieHowe.Folding.V2SHA256Continuation

open V2WalletHash GordieHowe.QROM
open V2SHA256GateCore V2SHA256WordGates V2SHA256RoundGates
open V2SHA256AdvanceGates V2SHA256FlatCompress
open scoped Classical

/-- The first 256 bits are a shared SHA midstate. Later source bits are
`n` complete 64-byte blocks, including any FIPS close padding block. -/
abbrev Source (n : ℕ) := (Fin 8 × Fin 32) ⊕ (Fin n × Fin 64 × Fin 8)

def startWord (n : ℕ) (w : Fin 8) : Word (Source n) :=
  fun j => .input (.inl (w, j))

def startWords (n : ℕ) : Words (Source n) :=
  ⟨startWord n 0, startWord n 1, startWord n 2, startWord n 3,
    startWord n 4, startWord n 5, startWord n 6, startWord n 7⟩

theorem evalBV_startWord (n : ℕ) (bits : Source n → Bool)
    (s : SHA256.State)
    (hbits : ∀ w : Fin 8, ∀ j : Fin 32,
      bits (.inl (w, j)) = (stateWord s w).toBitVec.getLsbD j.val)
    (w : Fin 8) :
    evalBV bits (startWord n w) = (stateWord s w).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  change (evalBV bits (startWord n w)).getLsbD (⟨k, hk⟩ : Fin 32).val =
    (stateWord s w).toBitVec.getLsbD (⟨k, hk⟩ : Fin 32).val
  rw [evalBV_bit]
  exact hbits w ⟨k, hk⟩

theorem evalState_startWords_native (n : ℕ) (bits : Source n → Bool)
    (s : SHA256.State)
    (hbits : ∀ w : Fin 8, ∀ j : Fin 32,
      bits (.inl (w, j)) = (stateWord s w).toBitVec.getLsbD j.val) :
    evalState bits (startWords n) = s := by
  cases s with
  | mk a b c d e f g h =>
    simp only [evalState, startWords, evalBV_startWord n bits
      ⟨a, b, c, d, e, f, g, h⟩ hbits]
    rfl

def byteWires (n : ℕ) (b : Fin n) (i : Fin 16) :
    V2SHA256BytePacking.ByteWires (Source n) :=
  fun q j => .input (.inr (b, ⟨4 * i.val + q.val,
    by have := i.isLt; have := q.isLt; omega⟩, j))

def blockWords (n : ℕ) (b : Fin n) : Window (Source n) :=
  fun i => V2SHA256BytePacking.packedWord (byteWires n b i)

def symbolicState (n : ℕ) : Words (Source n) :=
  (List.finRange n).foldl
    (fun state b => compressWords state (blockWords n b)) (startWords n)

theorem evalState_symbolicState (n : ℕ) (bits : Source n → Bool) :
    evalState bits (symbolicState n) =
      (List.finRange n).foldl
        (fun s b => SHA256.compress s (evalWindow bits (blockWords n b)))
        (evalState bits (startWords n)) := by
  have hfold (l : List (Fin n)) (s : Words (Source n)) :
      evalState bits
        (l.foldl (fun state b => compressWords state (blockWords n b)) s) =
        l.foldl (fun state b => SHA256.compress state
          (evalWindow bits (blockWords n b))) (evalState bits s) := by
    induction l generalizing s with
    | nil => rfl
    | cons b bs ih =>
      simp only [List.foldl_cons]
      rw [ih, evalState_compressWords]
  exact hfold (List.finRange n) (startWords n)

def outputGate (n : ℕ) (i : Fin 32) (j : Fin 8) : Gate (Source n) :=
  V2SHA256OutputPacking.digestGate (symbolicState n) i j

noncomputable irreducible_def roots (n : ℕ) : Finset (Gate (Source n)) :=
  Finset.univ.image (fun z : Fin 32 × Fin 8 => outputGate n z.1 z.2)

noncomputable def circuit (K : Type) [Field K] (n : ℕ) :
    QuadraticSystem K (Option (V2FiniteGateDAG.Cell (roots n))) :=
  V2FiniteGateDAG.circuit (K := K) (roots n)

theorem source_bit_count (n : ℕ) : Fintype.card (Source n) = 256 + 512 * n := by
  simp [Source]
  omega

theorem honest_holds {K : Type} [Field K]
    (n : ℕ) (bits : Source n → Bool) :
    (circuit K n).Holds (V2FiniteGateDAG.honest (roots n) bits) :=
  V2FiniteGateDAG.honest_holds (roots n) bits

/-- A satisfying continuation DAG extracts the exact native compression
of the committed 256-bit midstate and `n` committed 64-byte blocks. -/
theorem sound_bit {K : Type} [Field K] (n : ℕ)
    (a : Option (V2FiniteGateDAG.Cell (roots n)) → K)
    (h : (circuit K n).Holds a) (i : Fin 32) (j : Fin 8) :
    a (V2FiniteGateDAG.embed (roots n) (outputGate n i j)) =
      boolVal ((BitVec.ofNat 8
        (V2SHA256TwoBlock.stateDigest
          ((List.finRange n).foldl
            (fun s b => SHA256.compress s
              (evalWindow (inputBits (a ∘ V2FiniteGateDAG.embed (roots n)))
                (blockWords n b)))
            (evalState (inputBits (a ∘ V2FiniteGateDAG.embed (roots n)))
              (startWords n))) i).val).getLsbD j.val) := by
  have hr : outputGate n i j ∈ roots n := by
    rw [roots]
    exact Finset.mem_image.mpr ⟨(i, j), Finset.mem_univ _, rfl⟩
  rw [V2FiniteGateDAG.sound (roots n) a h _ hr]
  rw [outputGate, V2SHA256OutputPacking.digestGate_eval,
    evalState_symbolicState]

/-- A continuation from a shared committed midstate and the exact padded
suffix blocks computes the native SHA-256 digest. The circuit has only
`N - q` compression blocks, where `q` blocks were already committed. -/
theorem sound_native_digest_bit {K : Type} [Field K]
    (msg : List Byte) (q : ℕ)
    (hq : q ≤ (SHA256.pad msg).toArray.size / 64)
    (a : Option (V2FiniteGateDAG.Cell
      (roots ((SHA256.pad msg).toArray.size / 64 - q))) → K)
    (h : (circuit K ((SHA256.pad msg).toArray.size / 64 - q)).Holds a)
    (hstart : evalState
      (inputBits (a ∘ V2FiniteGateDAG.embed
        (roots ((SHA256.pad msg).toArray.size / 64 - q))))
      (startWords ((SHA256.pad msg).toArray.size / 64 - q)) =
        V2SHA256Midstate.prefixState (SHA256.pad msg).toArray q)
    (hblocks : ∀ b : Fin ((SHA256.pad msg).toArray.size / 64 - q),
      evalWindow
        (inputBits (a ∘ V2FiniteGateDAG.embed
          (roots ((SHA256.pad msg).toArray.size / 64 - q))))
        (blockWords ((SHA256.pad msg).toArray.size / 64 - q) b) =
      SHA256.wordAt (SHA256.pad msg).toArray
        ⟨q + b.val, by have := b.isLt; omega⟩)
    (i : Fin 32) (j : Fin 8) :
    a (V2FiniteGateDAG.embed
      (roots ((SHA256.pad msg).toArray.size / 64 - q))
      (outputGate ((SHA256.pad msg).toArray.size / 64 - q) i j)) =
      boolVal ((BitVec.ofNat 8 (SHA256.digest msg i).val).getLsbD j.val) := by
  let p := (SHA256.pad msg).toArray
  let n := p.size / 64 - q
  let bits : Source n → Bool :=
    inputBits (a ∘ V2FiniteGateDAG.embed (roots n))
  have hcont :
      (List.finRange n).foldl
        (fun s b => SHA256.compress s (evalWindow bits (blockWords n b)))
        (evalState bits (startWords n)) =
      V2SHA256Midstate.continueState p q
        (V2SHA256Midstate.prefixState p q) := by
    rw [V2SHA256Midstate.continueState,
      V2SHA256Midstate.finRange_drop_eq (p.size / 64) q hq,
      List.foldl_map]
    have hstep :
        (fun s b => SHA256.compress s (evalWindow bits (blockWords n b))) =
        (fun s b => V2SHA256Midstate.step p s
          ⟨q + b.val, by have := b.isLt; omega⟩) := by
      funext s b
      exact congrArg (SHA256.compress s) (hblocks b)
    rw [hstart]
    rw [hstep]
  rw [sound_bit n a h i j]
  rw [hcont]
  rw [← V2SHA256Midstate.digest_from_midstate msg q]

/-- Canonical big-endian packing turns byte-bit source bindings into the
`wordAt` obligations of `sound_native_digest_bit`. -/
theorem evalWindow_blockWords_native_of_bytes
    (p : Array Byte) (q : ℕ) (hq : q ≤ p.size / 64)
    (bits : Source (p.size / 64 - q) → Bool)
    (hbytes : ∀ b : Fin (p.size / 64 - q), ∀ off : Fin 64, ∀ j : Fin 8,
      bits (.inr (b, off, j)) =
        (BitVec.ofNat 8
          (p[64 * (q + b.val) + off.val]'(by
            have := b.isLt; have := off.isLt; omega)).val).getLsbD j.val)
    (b : Fin (p.size / 64 - q)) :
    evalWindow bits (blockWords (p.size / 64 - q) b) =
      SHA256.wordAt p ⟨q + b.val, by have := b.isLt; omega⟩ := by
  funext i
  apply UInt32.toBitVec_inj.mp
  let B : Fin (p.size / 64) := ⟨q + b.val, by have := b.isLt; omega⟩
  have hbyte (r : Fin 4) (j : Fin 8) :
      (byteWires (p.size / 64 - q) b i r j).eval bits =
      V2SHA256BytePacking.nativeByteBits p B i (r, j) := by
    simp only [byteWires, Gate.eval, V2SHA256BytePacking.nativeByteBits,
      V2SHA256BytePacking.byteAt]
    have hs := hbytes b ⟨4 * i.val + r.val,
      by have := i.isLt; have := r.isLt; omega⟩ j
    have hidx : 64 * (q + b.val) + (4 * i.val + r.val) =
        64 * B.val + 4 * i.val + r.val := by dsimp [B]; omega
    simpa only [hidx] using hs
  have hpoint (j : Fin 32) :
      (blockWords (p.size / 64 - q) b i j).eval bits =
      (V2SHA256BytePacking.packedWord
        (fun r t => Gate.input (r, t)) j).eval
          (V2SHA256BytePacking.nativeByteBits p B i) := by
    simp only [blockWords, V2SHA256BytePacking.packedWord]
    split_ifs <;> simp only [Gate.eval] <;> exact hbyte _ _
  have hw : evalBV bits (blockWords (p.size / 64 - q) b i) =
      evalBV (V2SHA256BytePacking.nativeByteBits p B i)
        (V2SHA256BytePacking.packedWord
          (fun r t => Gate.input (r, t))) := by
    apply BitVec.eq_of_getLsbD_eq
    intro z hz
    change (evalBV bits (blockWords (p.size / 64 - q) b i)).getLsbD
      (⟨z, hz⟩ : Fin 32).val =
      (evalBV (V2SHA256BytePacking.nativeByteBits p B i)
        (V2SHA256BytePacking.packedWord
          (fun r t => Gate.input (r, t)))).getLsbD (⟨z, hz⟩ : Fin 32).val
    rw [evalBV_bit, evalBV_bit]
    exact hpoint ⟨z, hz⟩
  change evalBV bits (blockWords (p.size / 64 - q) b i) =
    (SHA256.wordAt p B i).toBitVec
  rw [hw, V2SHA256BytePacking.packedWord_native]

/-- The outer packet circuit only needs to bind 256 midstate bits and the
canonical bits of later padded bytes. Those bindings imply the exact SHA
digest without rehashing earlier transcript blocks. -/
theorem sound_native_digest_of_byte_bits {K : Type} [Field K]
    (msg : List Byte) (q : ℕ)
    (hq : q ≤ (SHA256.pad msg).toArray.size / 64)
    (a : Option (V2FiniteGateDAG.Cell
      (roots ((SHA256.pad msg).toArray.size / 64 - q))) → K)
    (h : (circuit K ((SHA256.pad msg).toArray.size / 64 - q)).Holds a)
    (hmid : ∀ w : Fin 8, ∀ j : Fin 32,
      inputBits (a ∘ V2FiniteGateDAG.embed
        (roots ((SHA256.pad msg).toArray.size / 64 - q))) (.inl (w, j)) =
        (V2SHA256RoundGates.stateWord
          (V2SHA256Midstate.prefixState (SHA256.pad msg).toArray q) w).toBitVec.getLsbD j.val)
    (hbytes : ∀ b : Fin ((SHA256.pad msg).toArray.size / 64 - q),
      ∀ off : Fin 64, ∀ j : Fin 8,
      inputBits (a ∘ V2FiniteGateDAG.embed
        (roots ((SHA256.pad msg).toArray.size / 64 - q)))
        (.inr (b, off, j)) =
        (BitVec.ofNat 8
          ((SHA256.pad msg).toArray[64 * (q + b.val) + off.val]'(by
            have := b.isLt; have := off.isLt; omega)).val).getLsbD j.val)
    (i : Fin 32) (j : Fin 8) :
    a (V2FiniteGateDAG.embed
      (roots ((SHA256.pad msg).toArray.size / 64 - q))
      (outputGate ((SHA256.pad msg).toArray.size / 64 - q) i j)) =
      boolVal ((BitVec.ofNat 8 (SHA256.digest msg i).val).getLsbD j.val) := by
  apply sound_native_digest_bit msg q hq a h
  · exact evalState_startWords_native _ _ _ hmid
  · exact evalWindow_blockWords_native_of_bytes
      (SHA256.pad msg).toArray q hq _ hbytes

end GordieHowe.Folding.V2SHA256Continuation
