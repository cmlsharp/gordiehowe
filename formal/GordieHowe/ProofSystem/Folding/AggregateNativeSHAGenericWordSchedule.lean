-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAGenericInput
public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAGenericExpansion
public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAWordSchedule

@[expose] public section

namespace GordieHowe.Folding.AggregateNativeSHAGenericWordSchedule

open AggregateNativeSHASchedule AggregateNativeSHAGenericSchedule
open AggregateNativeSHAGenericInput AggregateNativeSHAWordRefine
open AggregateNativeSHAExpansionRefine

theorem helper_index (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (h : helperCheck slot n b = true) :
    b.rounds.size = 64*n ∧ b.expansions.size = 48*n ∧
    b.feeds.size = n ∧
    (n = 0 ∨ (b.rounds[0]!).input = initialState) ∧
    (∀ i : Fin (64*n),
      (b.rounds[i.val]!).block = i.val/64 ∧
      (b.rounds[i.val]!).index = i.val%64) ∧
    (∀ i : Fin (64*n-1), i.val%64 < 63 →
      (b.rounds[i.val+1]!).input = (b.rounds[i.val]!).output) ∧
    (∀ i : Fin (48*n),
      let k := (i.val/48)*64+16+i.val%48
      let e := b.expansions[i.val]!
      e.block = i.val/48 ∧ e.index = 16+i.val%48 ∧
      (b.rounds[k]!).word = e.out ∧
      e.w16 = (b.rounds[k-16]!).word ∧
      e.w15 = (b.rounds[k-15]!).word ∧
      e.w7 = (b.rounds[k-7]!).word ∧
      e.w2 = (b.rounds[k-2]!).word) ∧
    (∀ i : Fin n,
      let feed := b.feeds[i.val]!
      feed.block = i.val ∧
      feed.input = (if i.val = 0 then initialState
        else (b.feeds[i.val-1]!).out) ∧
      (b.rounds[64*i.val]!).input = feed.input ∧
      feed.pre = (b.rounds[64*i.val+63]!).output) := by
  have hd : decide (b.rounds.size = 64*n ∧
      b.expansions.size = 48*n ∧ b.feeds.size = n ∧
      (n = 0 ∨ (b.rounds[0]!).input = initialState) ∧
      (∀ i : Fin (64*n),
        (b.rounds[i.val]!).block = i.val/64 ∧
        (b.rounds[i.val]!).index = i.val%64) ∧
      (∀ i : Fin (64*n-1), i.val%64 < 63 →
        (b.rounds[i.val+1]!).input = (b.rounds[i.val]!).output) ∧
      (∀ i : Fin (48*n),
        let k := (i.val/48)*64+16+i.val%48
        let e := b.expansions[i.val]!
        e.block = i.val/48 ∧ e.index = 16+i.val%48 ∧
        (b.rounds[k]!).word = e.out ∧
        e.w16 = (b.rounds[k-16]!).word ∧
        e.w15 = (b.rounds[k-15]!).word ∧
        e.w7 = (b.rounds[k-7]!).word ∧
        e.w2 = (b.rounds[k-2]!).word) ∧
      (∀ i : Fin n,
        let feed := b.feeds[i.val]!
        feed.block = i.val ∧
        feed.input = (if i.val = 0 then initialState
          else (b.feeds[i.val-1]!).out) ∧
        (b.rounds[64*i.val]!).input = feed.input ∧
        feed.pre = (b.rounds[64*i.val+63]!).output)) = true := by
    simp only [helperCheck, Bool.and_eq_true] at h
    tauto
  simpa only [decide_eq_true_eq] using hd

def physicalWord (b : Builder) (v : ℕ → GF2_256)
    (block t : ℕ) : BitVec 32 :=
  wireBV v (arrayWire (b.rounds[64*block+t]!).word)

theorem initial_word (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (h : helperCheck slot n b = true) (v : ℕ → GF2_256)
    (p : Array GordieHowe.QROM.Byte) (block : Fin n)
    (hp : p.size / 64 = n)
    (hslot : ∀ z : Fin (8*p.size),
      AggregateNativeSHAEmitter.extractedBits v (slot z.val) =
        (BitVec.ofNat 8 p[z.val/8].val).getLsbD (z.val%8))
    (word : Fin 16) :
    physicalWord b v block.val word.val =
      (V2WalletHash.SHA256.wordAt p (Fin.cast hp.symm block) word).toBitVec := by
  have hf := helper_index slot n b h
  have hk : 64*block.val+word.val < b.rounds.size := by
    rw [hf.1]
    have hb := block.isLt
    have hw := word.isLt
    omega
  have horder := hf.2.2.2.2.1
    ⟨64*block.val+word.val, by have hb := block.isLt; have hw := word.isLt; omega⟩
  have hdiv : (64*block.val+word.val)/64 = block.val := by
    have hw := word.isLt; omega
  have hmod : (64*block.val+word.val)%64 = word.val := by
    have hw := word.isLt; omega
  rw [hdiv, hmod] at horder
  have hbang : b.rounds[64*block.val+word.val] =
      b.rounds[64*block.val+word.val]! := by
    rw [Array.getElem_eq_getD default, Array.getElem!_eq_getD]
  have hl := AggregateNativeSHAGenericRefine.helper_round_layout
    slot n b h (64*block.val+word.val) hk
  rcases hl with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,⟨_,hinput⟩⟩
  have hw := hinput (by rw [hbang, horder.2]; exact word.isLt)
  rw [hbang] at hw
  rw [horder.1, horder.2] at hw
  change physicalWord b v block.val word.val = _
  simp only [physicalWord, hw]
  simpa only [Fin.cast] using
    messageWord_eq_reference slot p (Fin.cast hp.symm block) v hslot word

theorem expanded_word (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hnormal : b.normalCheckAll = true)
    (hcalls : b.callsCheck t = true)
    (hhelper : helperCheck slot n b = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (block : Fin n) (k : ℕ) (hlo : 16 ≤ k) (hhi : k < 64) :
    physicalWord b v block.val k =
      (physicalWord b v block.val (k-16) +
        smallSigma0 (physicalWord b v block.val (k-15))) +
      (physicalWord b v block.val (k-7) +
        smallSigma1 (physicalWord b v block.val (k-2))) := by
  let j := 48*block.val + (k-16)
  have hf := helper_index slot n b hhelper
  have hj : j < b.expansions.size := by
    rw [hf.2.1]
    have hb := block.isLt
    dsimp [j]
    omega
  let e := b.expansions[j]!
  have hsemantic := expansion_eq_reference v _
    (AggregateNativeSHAGenericExpansion.expansion_rows slot n b t
      htrace hnormal hcalls hhelper v hone hzero hbase hrows j hj)
  have hdiv : j/48 = block.val := by
    have hk := hhi
    dsimp [j]
    omega
  have hmod : j%48 = k-16 := by
    dsimp [j]
    omega
  have hshape := hf.2.2.2.2.2.2.1
    ⟨j, by have hb := block.isLt; dsimp [j]; omega⟩
  dsimp only at hshape
  rw [hdiv, hmod] at hshape
  rcases hshape with ⟨_,_,hw,h16,h15,h7,h2⟩
  have hk : block.val*64+16+(k-16) = 64*block.val+k := by omega
  have hk16 : (block.val*64+16+(k-16))-16 = 64*block.val+(k-16) := by omega
  have hk15 : (block.val*64+16+(k-16))-15 = 64*block.val+(k-15) := by omega
  have hk7 : (block.val*64+16+(k-16))-7 = 64*block.val+(k-7) := by omega
  have hk2 : (block.val*64+16+(k-16))-2 = 64*block.val+(k-2) := by omega
  simp only [AggregateNativeSHAExpansionReplay.wires] at hsemantic
  have hbang : b.expansions[j] = b.expansions[j]! := by
    rw [Array.getElem_eq_getD default, Array.getElem!_eq_getD]
  rw [hbang] at hsemantic
  rw [← hw, h16, h15, h7, h2] at hsemantic
  rw [hk16,hk15,hk7,hk2,hk] at hsemantic
  exact hsemantic

structure ScheduleSpec (p : Array GordieHowe.QROM.Byte)
    (block : Fin (p.size/64)) (W : ℕ → BitVec 32) : Prop where
  initial : ∀ k : Fin 16,
    W k.val = (V2WalletHash.SHA256.wordAt p block k).toBitVec
  expanded : ∀ k, 16 ≤ k → k < 64 →
    W k = (W (k-16) + smallSigma0 (W (k-15))) +
      (W (k-7) + smallSigma1 (W (k-2)))

theorem physical_schedule (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hnormal : b.normalCheckAll = true)
    (hcalls : b.callsCheck t = true)
    (hhelper : helperCheck slot n b = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (p : Array GordieHowe.QROM.Byte) (hp : p.size/64 = n)
    (hslot : ∀ z : Fin (8*p.size),
      AggregateNativeSHAEmitter.extractedBits v (slot z.val) =
        (BitVec.ofNat 8 p[z.val/8].val).getLsbD (z.val%8))
    (block : Fin (p.size/64)) :
    ScheduleSpec p block (physicalWord b v (Fin.cast hp block).val) := by
  constructor
  · intro k
    have hi := initial_word slot n b hhelper v p (Fin.cast hp block)
      hp hslot k
    simpa only [Fin.cast, Fin.val_mk] using hi
  · intro k hlo hhi
    exact expanded_word slot n b t htrace hnormal hcalls hhelper
      v hone hzero hbase hrows (Fin.cast hp block) k hlo hhi

theorem ScheduleSpec.eq_on (p : Array GordieHowe.QROM.Byte)
    (block : Fin (p.size/64)) (W X : ℕ → BitVec 32)
    (hW : ScheduleSpec p block W) (hX : ScheduleSpec p block X) :
    ∀ k < 64, W k = X k := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
      intro hk
      by_cases hsmall : k < 16
      · rw [hW.initial ⟨k,hsmall⟩, hX.initial ⟨k,hsmall⟩]
      · have hlarge : 16 ≤ k := by omega
        rw [hW.expanded k hlarge hk, hX.expanded k hlarge hk]
        rw [ih (k-16) (by omega) (by omega),
          ih (k-15) (by omega) (by omega),
          ih (k-7) (by omega) (by omega),
          ih (k-2) (by omega) (by omega)]

end GordieHowe.Folding.AggregateNativeSHAGenericWordSchedule
