-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAGenericFeed
public import GordieHowe.ProofSystem.Folding.V2SHA256BytePacking

@[expose] public section

namespace GordieHowe.Folding.AggregateNativeSHAGenericInput

open AggregateNativeSHASchedule AggregateNativeSHAGenericSchedule
open AggregateNativeSHAWordRefine V2WalletHash

theorem messageWord_wire (slot : ℕ → Wire) (block : ℕ)
    (word : Fin 16) (q : Fin 32) :
    ((messageWordsFrom slot block)[word.val]!)[q.val]! =
      slot (512*block + 32*word.val + 8*(3-q.val/8)+q.val%8) := by
  simp [messageWordsFrom]

theorem messageWord_eq_reference (slot : ℕ → Wire)
    (p : Array GordieHowe.QROM.Byte) (block : Fin (p.size/64))
    (v : ℕ → GF2_256)
    (hslot : ∀ z : Fin (8*p.size),
      AggregateNativeSHAEmitter.extractedBits v (slot z.val) =
        (BitVec.ofNat 8 p[z.val/8].val).getLsbD (z.val%8))
    (word : Fin 16) :
    wireBV v (arrayWire ((messageWordsFrom slot block.val)[word.val]!)) =
      (SHA256.wordAt p block word).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let q : Fin 32 := ⟨j,hj⟩
  change (wireBV v (arrayWire
    ((messageWordsFrom slot block.val)[word.val]!))).getLsbD q.val = _
  rw [wireBV, wordBV_bit]
  change AggregateNativeSHAEmitter.extractedBits v
    (((messageWordsFrom slot block.val)[word.val]!)[q.val]!) = _
  rw [messageWord_wire]
  let z : Fin (8*p.size) :=
    ⟨512*block.val + 32*word.val + 8*(3-q.val/8)+q.val%8, by
      have hb := block.isLt
      have hw := word.isLt
      have hq := q.isLt
      omega⟩
  have hs := hslot z
  change AggregateNativeSHAEmitter.extractedBits v (slot z.val) = _ at hs
  rw [hs]
  rw [V2SHA256BytePacking.wordAt_append]
  have hbidx :
      (512*block.val + 32*word.val + 8*(3-q.val/8)+q.val%8)/8 =
        64*block.val + 4*word.val + (3-q.val/8) := by omega
  have hrem :
      (512*block.val + 32*word.val + 8*(3-q.val/8)+q.val%8)%8 =
        q.val%8 := by omega
  simp only [z, Fin.val_mk, hbidx, hrem]
  simp only [BitVec.getLsbD_append]
  interval_cases j <;>
    simp [q, V2SHA256BytePacking.byteAt]

end GordieHowe.Folding.AggregateNativeSHAGenericInput
