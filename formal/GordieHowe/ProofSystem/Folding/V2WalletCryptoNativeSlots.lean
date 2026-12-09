-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletCryptoTape
public import GordieHowe.ProofSystem.Folding.V2WalletWireNativeTranscript

@[expose] public section

/-! Concrete selected slots for a native signed-wallet challenge point. -/

namespace GordieHowe.Folding.V2WalletCryptoNativeSlots

open GordieHowe.QROM V2WalletHash V2SHA256GateCore
open V2WalletWireNativeTranscript
open scoped Classical

def seedAddress (L : ℕ) (i : Fin 32) : Fin (32 + L) :=
  ⟨i.val, by have := i.isLt; omega⟩

def prefixAddress (L : ℕ) (i : Fin L) : Fin (32 + L) :=
  ⟨32 + i.val, by have := i.isLt; omega⟩

/-- Local physical row: seed bytes, then the exact typed pref bytes.
Each position is one byte of one committed packet/tape cell. -/
def slotTape {L : ℕ} (seed : FiatShamirSalt 32)
    (pref : Fin L → Byte) (i : Fin (32 + L)) : Byte :=
  if h : i.val < 32 then seed ⟨i.val, h⟩
  else pref ⟨i.val - 32, by have := i.isLt; omega⟩

theorem seed_slotTape {L : ℕ} (seed : FiatShamirSalt 32)
    (pref : Fin L → Byte) (i : Fin 32) :
    slotTape seed pref (seedAddress L i) = seed i := by
  simp [slotTape, seedAddress, i.isLt]

theorem prefix_slotTape {L : ℕ} (seed : FiatShamirSalt 32)
    (pref : Fin L → Byte) (i : Fin L) :
    slotTape seed pref (prefixAddress L i) = pref i := by
  simp [slotTape, prefixAddress, show ¬ 32 + i.val < 32 by omega,
    Nat.add_sub_cancel_left]

theorem message_slotTape {L : ℕ} (seed : FiatShamirSalt 32)
    (pref : Fin L → Byte) :
    V2WalletCryptoTape.message (slotTape seed pref) (prefixAddress L) =
      List.ofFn pref := by
  unfold V2WalletCryptoTape.message
  congr 1
  funext i
  exact prefix_slotTape seed pref i

def bytes {L : ℕ} (before : List Byte) (h : before.length = L) : Fin L → Byte :=
  fun i => before[i.val]'(by rw [h]; exact i.isLt)

theorem ofFn_bytes (before : List Byte) :
    List.ofFn (bytes before rfl) = before := by
  exact List.ofFn_getElem

/-- The actual seed and selected native transcript bytes occupy fixed
addresses. No hash input byte or seed byte is a witness-dependent constant. -/
theorem sound_closePoint {K : Type} [Field K]
    (before : List Byte) (seed : FiatShamirSalt 32) (q : ℕ)
    (hq : q ≤ (V2WalletCryptoTape.zeroPad before.length).length / 64)
    (a : V2WalletCryptoTape.Cell (32 + before.length) before.length q 32 → K)
    (h : (V2WalletCryptoTape.circuit K (32 + before.length)
      before.length q 32 (prefixAddress before.length)
      (seedAddress before.length)).Holds a)
    (hslot : ∀ z : Fin (32 + before.length) × Fin 8,
      a (V2WalletCryptoTape.tapeCell z) =
        boolVal ((BitVec.ofNat 8
          (slotTape seed (bytes before rfl) z.1).val).getLsbD z.2.val))
    (hmid : ∀ w : Fin 8, ∀ j : Fin 32,
      inputBits (((a ∘ V2WalletCryptoTape.innerCell) ∘
          V2WalletCryptoIncremental.shaCell) ∘
        V2FiniteGateDAG.embed
          (V2SHA256Continuation.roots
            (V2WalletCryptoTape.remaining before.length q)))
        (.inl (w, j)) =
      (V2SHA256RoundGates.stateWord
        (V2SHA256Midstate.prefixState (SHA256.pad before).toArray q) w).toBitVec.getLsbD j.val)
    (i : Fin 32) (j : Fin 8) :
    a (V2WalletCryptoTape.outputCell i j) =
      boolVal ((BitVec.ofNat 8
        ((closePoint seed before)[9 + i.val]'(by
          rw [V2WalletCryptoPacket.closePoint_length]; have := i.isLt; omega)).val).getLsbD j.val) := by
  have hmsg : V2WalletCryptoTape.message
      (slotTape seed (bytes before rfl)) (prefixAddress before.length) = before := by
    rw [message_slotTape, ofFn_bytes]
  have hseed : slotTape seed (bytes before rfl) ∘ seedAddress before.length = seed := by
    funext z
    exact seed_slotTape seed (bytes before rfl) z
  have hout := V2WalletCryptoTape.sound_bit (32 + before.length) before.length
    q 32 (prefixAddress before.length) (seedAddress before.length)
    (slotTape seed (bytes before rfl)) hq a h hslot
    (by simpa only [hmsg] using hmid) i j
  rw [hmsg, hseed] at hout
  rw [V2WalletCryptoPacket.closePoint_challenge]
  exact hout

end GordieHowe.Folding.V2WalletCryptoNativeSlots
