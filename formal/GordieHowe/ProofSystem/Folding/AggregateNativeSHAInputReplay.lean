-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAFeedReplay
public import GordieHowe.ProofSystem.Folding.AggregateNativeSHABuffer

@[expose] public section

namespace GordieHowe.Folding.AggregateNativeSHAInputReplay

open AggregateNativeSHAWordRefine

theorem lit_bits (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (q : Bool) :
    AggregateNativeSHAEmitter.extractedBits v
      (AggregateNativeSHASchedule.lit q) = q := by
  cases q <;>
    simp [AggregateNativeSHASchedule.lit,
      AggregateNativeSHAEmitter.extractedBits, hone, hzero]

theorem constant_bit (v : ℕ → GF2_256)
    (hone : v 0 = 1) (hzero : v 1 = 0)
    (n : ℕ) (i : Fin 32) :
    bitsOf v (arrayWire (AggregateNativeSHASchedule.constant n)) i =
      Nat.testBit n i.val := by
  simp [bitsOf, arrayWire, AggregateNativeSHASchedule.constant,
    lit_bits v hone hzero]

theorem constant_word (v : ℕ → GF2_256)
    (hone : v 0 = 1) (hzero : v 1 = 0) (n : ℕ) :
    wireBV v (arrayWire (AggregateNativeSHASchedule.constant n)) =
      BitVec.ofNat 32 n := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let i : Fin 32 := ⟨j,hj⟩
  change (wireBV v (arrayWire (AggregateNativeSHASchedule.constant n))).getLsbD i.val =
    (BitVec.ofNat 32 n).getLsbD i.val
  rw [wireBV, wordBV_bit, BitVec.getLsbD_ofNat]
  simpa [i, hj] using constant_bit v hone hzero n i

theorem initialState_words (v : ℕ → GF2_256)
    (hone : v 0 = 1) (hzero : v 1 = 0) :
    AggregateNativeSHARoundReplay.recordedStateBV v
      AggregateNativeSHASchedule.initialState =
      let s := V2WalletHash.SHA256.iv
      #[BitVec.ofNat 32 s.a.toNat, BitVec.ofNat 32 s.b.toNat,
        BitVec.ofNat 32 s.c.toNat, BitVec.ofNat 32 s.d.toNat,
        BitVec.ofNat 32 s.e.toNat, BitVec.ofNat 32 s.f.toNat,
        BitVec.ofNat 32 s.g.toNat, BitVec.ofNat 32 s.h.toNat] := by
  simp [AggregateNativeSHARoundReplay.recordedStateBV,
    AggregateNativeSHASchedule.initialState, constant_word v hone hzero]

theorem round_constant_word (t : AggregateNativeSHATrace.Trace)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (j : ℕ) (hj : j < AggregateNativeSHASchedule.replay.2.rounds.size) :
    let r := AggregateNativeSHASchedule.replay.2.rounds[j]
    wireBV v (arrayWire r.constant) =
      BitVec.ofNat 32
        ((V2WalletHash.SHA256.constants.get (Fin.ofNat 64 r.index)).toNat) := by
  have hl := AggregateNativeSHASchedule.allCheck_round_layout t hall j hj
  rcases hl with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,⟨hconst,_⟩⟩
  dsimp only
  rw [hconst]
  exact constant_word v hone hzero _

def rightByteBits (v : ℕ → GF2_256) (byte : Fin 32) : List Bool :=
  List.ofFn (fun bit : Fin 8 =>
    AggregateNativeSHAEmitter.extractedBits v (2 + 8*byte.val + bit.val))

def rightByte (v : ℕ → GF2_256) (byte : Fin 32) : Fin 256 :=
  Fin.ofNat 256 (BitVec.ofBoolListLE (rightByteBits v byte)).toNat

def rightDigest (v : ℕ → GF2_256) : GordieHowe.QROM.Digest 32 :=
  rightByte v

theorem rightByte_bit (v : ℕ → GF2_256) (byte : Fin 32) (bit : Fin 8) :
    (rightByte v byte).val.testBit bit.val =
      AggregateNativeSHAEmitter.extractedBits v (2 + 8*byte.val + bit.val) := by
  have hlen : (rightByteBits v byte).length = 8 := by
    simp [rightByteBits]
  have hlt : (BitVec.ofBoolListLE (rightByteBits v byte)).toNat < 256 := by
    have h := (BitVec.ofBoolListLE (rightByteBits v byte)).isLt
    simpa [hlen] using h
  simp only [rightByte, Fin.val_ofNat]
  rw [Nat.mod_eq_of_lt hlt]
  change (BitVec.ofBoolListLE (rightByteBits v byte)).getLsbD bit.val = _
  rw [BitVec.getLsbD_ofBoolListLE]
  fin_cases bit <;> simp [rightByteBits]

theorem msgSlot_right_payload (v : ℕ → GF2_256) (p : ℕ)
    (hlo : 33 ≤ p / 8) (hhi : p / 8 ≤ 64) :
    AggregateNativeSHAEmitter.extractedBits v
      (AggregateNativeSHASchedule.msgSlot p) =
      (rightByte v ⟨p/8-33, by omega⟩).val.testBit (p%8) := by
  rw [rightByte_bit v ⟨p/8-33, by omega⟩ ⟨p%8, by omega⟩]
  simp [AggregateNativeSHASchedule.msgSlot,
    show p / 8 ≠ 0 by omega,
    show ¬ p / 8 ≤ 32 by omega, hhi]

theorem msgSlot_left_payload (v : ℕ → GF2_256)
    (hone : v 0 = 1) (hzero : v 1 = 0) (p : ℕ)
    (hlo : 1 ≤ p / 8) (hhi : p / 8 ≤ 32) :
    AggregateNativeSHAEmitter.extractedBits v
      (AggregateNativeSHASchedule.msgSlot p) =
      (AggregateNativeSHASchedule.fixtureLeft
        ⟨p/8-1, by omega⟩).val.testBit (p%8) := by
  rw [show AggregateNativeSHASchedule.msgSlot p =
      AggregateNativeSHASchedule.lit ((p/8-1).testBit (p%8)) by
        simp [AggregateNativeSHASchedule.msgSlot,
          show p / 8 ≠ 0 by omega, hhi]]
  rw [lit_bits v hone hzero]
  simp [AggregateNativeSHASchedule.fixtureLeft, Nat.mod_eq_of_lt (show p/8-1 < 256 by omega)]

theorem msgSlot_tag (v : ℕ → GF2_256)
    (hone : v 0 = 1) (hzero : v 1 = 0) (p : ℕ) (h : p / 8 = 0) :
    AggregateNativeSHAEmitter.extractedBits v
      (AggregateNativeSHASchedule.msgSlot p) = Nat.testBit 2 (p%8) := by
  simp [AggregateNativeSHASchedule.msgSlot, h, lit_bits v hone hzero]

theorem msgSlot_delimiter (v : ℕ → GF2_256)
    (hone : v 0 = 1) (hzero : v 1 = 0) (p : ℕ) (h : p / 8 = 65) :
    AggregateNativeSHAEmitter.extractedBits v
      (AggregateNativeSHASchedule.msgSlot p) = Nat.testBit 128 (p%8) := by
  simp [AggregateNativeSHASchedule.msgSlot, h, lit_bits v hone hzero]

theorem msgSlot_length_hi (v : ℕ → GF2_256)
    (hone : v 0 = 1) (hzero : v 1 = 0) (p : ℕ) (h : p / 8 = 126) :
    AggregateNativeSHAEmitter.extractedBits v
      (AggregateNativeSHASchedule.msgSlot p) = Nat.testBit 2 (p%8) := by
  simp [AggregateNativeSHASchedule.msgSlot, h, lit_bits v hone hzero]

theorem msgSlot_length_lo (v : ℕ → GF2_256)
    (hone : v 0 = 1) (hzero : v 1 = 0) (p : ℕ) (h : p / 8 = 127) :
    AggregateNativeSHAEmitter.extractedBits v
      (AggregateNativeSHASchedule.msgSlot p) = Nat.testBit 8 (p%8) := by
  simp [AggregateNativeSHASchedule.msgSlot, h, lit_bits v hone hzero]

theorem msgSlot_zero_pad (v : ℕ → GF2_256)
    (hzero : v 1 = 0) (p : ℕ)
    (hlo : 66 ≤ p / 8) (hhi : p / 8 ≤ 125) :
    AggregateNativeSHAEmitter.extractedBits v
      (AggregateNativeSHASchedule.msgSlot p) = false := by
  have hslot : AggregateNativeSHASchedule.msgSlot p = 1 := by
    simp [AggregateNativeSHASchedule.msgSlot,
      show p / 8 ≠ 0 by omega,
      show ¬ p / 8 ≤ 32 by omega,
      show ¬ p / 8 ≤ 64 by omega,
      show p / 8 ≠ 65 by omega,
      show p / 8 ≠ 126 by omega,
      show p / 8 ≠ 127 by omega]
  simp [hslot, AggregateNativeSHAEmitter.extractedBits, hzero]

theorem cppBit_right_payload (v : ℕ → GF2_256) (i : Fin 1024)
    (hlo : 33 ≤ i.val / 8) (hhi : i.val / 8 ≤ 64) :
    AggregateNativeSHABuffer.cppBit
      AggregateNativeSHASchedule.fixtureLeft (rightDigest v) i =
      (rightByte v ⟨i.val/8-33, by omega⟩).val.testBit (i.val%8) := by
  have aux (b : ℕ) (hb : i.val / 8 = b) (hlo' : 33 ≤ b) (hhi' : b ≤ 64) :
      AggregateNativeSHABuffer.cppBit
        AggregateNativeSHASchedule.fixtureLeft (rightDigest v) i =
        (rightByte v ⟨b-33, by omega⟩).val.testBit (i.val%8) := by
    interval_cases b <;>
      simp [AggregateNativeSHABuffer.cppBit, AggregateNativeSHABuffer.cppBytes,
        rightDigest, hb]
  exact aux (i.val/8) rfl hlo hhi

theorem cppBit_left_payload (v : ℕ → GF2_256) (i : Fin 1024)
    (hlo : 1 ≤ i.val / 8) (hhi : i.val / 8 ≤ 32) :
    AggregateNativeSHABuffer.cppBit
      AggregateNativeSHASchedule.fixtureLeft (rightDigest v) i =
      (AggregateNativeSHASchedule.fixtureLeft
        ⟨i.val/8-1, by omega⟩).val.testBit (i.val%8) := by
  have aux (b : ℕ) (hb : i.val / 8 = b) (hlo' : 1 ≤ b) (hhi' : b ≤ 32) :
      AggregateNativeSHABuffer.cppBit
        AggregateNativeSHASchedule.fixtureLeft (rightDigest v) i =
        (AggregateNativeSHASchedule.fixtureLeft
          ⟨b-1, by omega⟩).val.testBit (i.val%8) := by
    interval_cases b <;>
      simp [AggregateNativeSHABuffer.cppBit, AggregateNativeSHABuffer.cppBytes,
        hb]
  exact aux (i.val/8) rfl hlo hhi

theorem cppBit_tag (v : ℕ → GF2_256) (i : Fin 1024)
    (h : i.val / 8 = 0) :
    AggregateNativeSHABuffer.cppBit
      AggregateNativeSHASchedule.fixtureLeft (rightDigest v) i =
      Nat.testBit 2 (i.val%8) := by
  simp [AggregateNativeSHABuffer.cppBit, AggregateNativeSHABuffer.cppBytes, h]

theorem cppBit_delimiter (v : ℕ → GF2_256) (i : Fin 1024)
    (h : i.val / 8 = 65) :
    AggregateNativeSHABuffer.cppBit
      AggregateNativeSHASchedule.fixtureLeft (rightDigest v) i =
      Nat.testBit 128 (i.val%8) := by
  simp [AggregateNativeSHABuffer.cppBit, AggregateNativeSHABuffer.cppBytes, h]

theorem cppBit_length_hi (v : ℕ → GF2_256) (i : Fin 1024)
    (h : i.val / 8 = 126) :
    AggregateNativeSHABuffer.cppBit
      AggregateNativeSHASchedule.fixtureLeft (rightDigest v) i =
      Nat.testBit 2 (i.val%8) := by
  simp [AggregateNativeSHABuffer.cppBit, AggregateNativeSHABuffer.cppBytes, h]

theorem cppBit_length_lo (v : ℕ → GF2_256) (i : Fin 1024)
    (h : i.val / 8 = 127) :
    AggregateNativeSHABuffer.cppBit
      AggregateNativeSHASchedule.fixtureLeft (rightDigest v) i =
      Nat.testBit 8 (i.val%8) := by
  simp [AggregateNativeSHABuffer.cppBit, AggregateNativeSHABuffer.cppBytes, h]

theorem cppBit_zero_pad (v : ℕ → GF2_256) (i : Fin 1024)
    (hlo : 66 ≤ i.val / 8) (hhi : i.val / 8 ≤ 125) :
    AggregateNativeSHABuffer.cppBit
      AggregateNativeSHASchedule.fixtureLeft (rightDigest v) i = false := by
  have aux (b : ℕ) (hb : i.val / 8 = b) (hlo' : 66 ≤ b) (hhi' : b ≤ 125) :
      AggregateNativeSHABuffer.cppBit
        AggregateNativeSHASchedule.fixtureLeft (rightDigest v) i = false := by
    interval_cases b <;>
      simp [AggregateNativeSHABuffer.cppBit, AggregateNativeSHABuffer.cppBytes, hb]
  exact aux (i.val/8) rfl hlo hhi

theorem msgSlot_cppBit (v : ℕ → GF2_256)
    (hone : v 0 = 1) (hzero : v 1 = 0) (i : Fin 1024) :
    AggregateNativeSHAEmitter.extractedBits v
      (AggregateNativeSHASchedule.msgSlot i.val) =
      AggregateNativeSHABuffer.cppBit
        AggregateNativeSHASchedule.fixtureLeft (rightDigest v) i := by
  have hb : i.val / 8 < 128 := by
    have hi := i.isLt
    omega
  by_cases h0 : i.val / 8 = 0
  · exact (msgSlot_tag v hone hzero i.val h0).trans (cppBit_tag v i h0).symm
  by_cases hleft : i.val / 8 ≤ 32
  · have hlo : 1 ≤ i.val / 8 := by omega
    exact (msgSlot_left_payload v hone hzero i.val hlo hleft).trans
      (cppBit_left_payload v i hlo hleft).symm
  by_cases hright : i.val / 8 ≤ 64
  · have hlo : 33 ≤ i.val / 8 := by omega
    exact (msgSlot_right_payload v i.val hlo hright).trans
      (cppBit_right_payload v i hlo hright).symm
  by_cases h65 : i.val / 8 = 65
  · exact (msgSlot_delimiter v hone hzero i.val h65).trans
      (cppBit_delimiter v i h65).symm
  by_cases hmid : i.val / 8 ≤ 125
  · have hlo : 66 ≤ i.val / 8 := by omega
    exact (msgSlot_zero_pad v hzero i.val hlo hmid).trans
      (cppBit_zero_pad v i hlo hmid).symm
  by_cases h126 : i.val / 8 = 126
  · exact (msgSlot_length_hi v hone hzero i.val h126).trans
      (cppBit_length_hi v i h126).symm
  have h127 : i.val / 8 = 127 := by omega
  exact (msgSlot_length_lo v hone hzero i.val h127).trans
    (cppBit_length_lo v i h127).symm

theorem messageWord_wire (block : Fin 2) (word : Fin 16) (q : Fin 32) :
    ((AggregateNativeSHASchedule.messageWords block.val)[word.val]!)[q.val]! =
      AggregateNativeSHASchedule.msgSlot
        (AggregateNativeSHAParent.wordBitIndex block word q).val := by
  simp [AggregateNativeSHASchedule.messageWords,
    AggregateNativeSHAParent.wordBitIndex]

theorem messageWord_bit (v : ℕ → GF2_256)
    (hone : v 0 = 1) (hzero : v 1 = 0)
    (block : Fin 2) (word : Fin 16) (q : Fin 32) :
    bitsOf v (arrayWire
      ((AggregateNativeSHASchedule.messageWords block.val)[word.val]!)) q =
      (V2WalletHash.SHA256.wordAt
        (V2WalletHash.SHA256.pad
          (AggregateNativeSHAParent.message AggregateNativeSHASchedule.fixtureLeft
            (rightDigest v))).toArray
        (Fin.cast (by
          have h : (V2WalletHash.SHA256.pad
            (AggregateNativeSHAParent.message AggregateNativeSHASchedule.fixtureLeft
              (rightDigest v))).toArray.size / 64 = 2 := by
            rw [← AggregateNativeSHAParent.padded_eq_reference]
            simp [AggregateNativeSHAParent.padded_length]
          exact h.symm) block) word).toBitVec.getLsbD q.val := by
  change AggregateNativeSHAEmitter.extractedBits v
    (((AggregateNativeSHASchedule.messageWords block.val)[word.val]!)[q.val]!) = _
  rw [messageWord_wire, msgSlot_cppBit v hone hzero]
  exact AggregateNativeSHABuffer.cppBit_wordAt
    AggregateNativeSHASchedule.fixtureLeft (rightDigest v) block word q

def referenceWord (v : ℕ → GF2_256) (block : Fin 2)
    (word : Fin 16) : BitVec 32 :=
  (V2WalletHash.SHA256.wordAt
    (V2WalletHash.SHA256.pad
      (AggregateNativeSHAParent.message AggregateNativeSHASchedule.fixtureLeft
        (rightDigest v))).toArray
    (Fin.cast (by
      have h : (V2WalletHash.SHA256.pad
        (AggregateNativeSHAParent.message AggregateNativeSHASchedule.fixtureLeft
          (rightDigest v))).toArray.size / 64 = 2 := by
        rw [← AggregateNativeSHAParent.padded_eq_reference]
        simp [AggregateNativeSHAParent.padded_length]
      exact h.symm) block) word).toBitVec

theorem messageWord_eq_reference (v : ℕ → GF2_256)
    (hone : v 0 = 1) (hzero : v 1 = 0)
    (block : Fin 2) (word : Fin 16) :
    wireBV v (arrayWire
      ((AggregateNativeSHASchedule.messageWords block.val)[word.val]!)) =
      referenceWord v block word := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let q : Fin 32 := ⟨j,hj⟩
  change (wireBV v (arrayWire
      ((AggregateNativeSHASchedule.messageWords block.val)[word.val]!))).getLsbD q.val =
    (referenceWord v block word).getLsbD q.val
  rw [wireBV, wordBV_bit]
  simpa [referenceWord] using messageWord_bit v hone hzero block word q

theorem physical_initial_schedule_word (t : AggregateNativeSHATrace.Trace)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (block : Fin 2) (word : Fin 16) :
    wireBV v (arrayWire
      (AggregateNativeSHASchedule.replay.2.rounds[64*block.val+word.val]!).word) =
      referenceWord v block word := by
  have hj : 64*block.val+word.val < 128 := by
    have hb := block.isLt
    have hw := word.isLt
    omega
  have hmod : (64*block.val+word.val) % 64 = word.val := by
    have hw := word.isLt
    omega
  have hdiv : (64*block.val+word.val) / 64 = block.val := by
    have hw := word.isLt
    omega
  have hword := AggregateNativeSHASchedule.allCheck_round_initial_word_bang
    t hall ⟨64*block.val+word.val,hj⟩ (by simpa [hmod] using word.isLt)
  simp only [hmod, hdiv] at hword
  rw [hword]
  exact messageWord_eq_reference v hone hzero block word

end GordieHowe.Folding.AggregateNativeSHAInputReplay
