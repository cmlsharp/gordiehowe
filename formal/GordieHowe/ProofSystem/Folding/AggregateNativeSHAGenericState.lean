-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAGenericWindow

@[expose] public section

namespace GordieHowe.Folding.AggregateNativeSHAGenericState

open AggregateNativeSHASchedule AggregateNativeSHAGenericSchedule
open AggregateNativeSHAGenericWordSchedule
open AggregateNativeSHAGenericRefine
open AggregateNativeSHAWordRefine AggregateNativeSHARoundRefine
open AggregateNativeSHARoundReplay AggregateNativeSHAExpansionRefine

def roundAt (b : Builder) (block t : ℕ) : RoundWires :=
  wires (b.rounds[64*block+t]!) b

theorem constant_word (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (h : helperCheck slot n b = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (block : Fin n) (round : Fin 64) :
    wireBV v (roundAt b block.val round.val).k =
      (V2WalletHash.SHA256.constants.get round).toBitVec := by
  have hf := helper_index slot n b h
  have hj : 64*block.val+round.val < b.rounds.size := by
    rw [hf.1]
    have hb := block.isLt
    have hr := round.isLt
    omega
  have hl := helper_round_layout slot n b h (64*block.val+round.val) hj
  rcases hl with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,_,⟨hconst,_⟩⟩
  have hbang : b.rounds[64*block.val+round.val] =
      b.rounds[64*block.val+round.val]! := by
    rw [Array.getElem_eq_getD default, Array.getElem!_eq_getD]
  rw [hbang] at hconst
  have horder := hf.2.2.2.2.1
    ⟨64*block.val+round.val,
      by have hb := block.isLt; have hr := round.isLt; omega⟩
  have hmod : (64*block.val+round.val)%64 = round.val := by
    have hr := round.isLt; omega
  rw [hmod] at horder
  rw [horder.2] at hconst
  have hfin : (Fin.ofNat 64 round.val) = round := by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt round.isLt]
  rw [hfin] at hconst
  change wireBV v (arrayWire (b.rounds[64*block.val+round.val]!).constant) = _
  rw [hconst]
  simpa [roundAt, wires] using AggregateNativeSHAInputReplay.constant_word
    v hone hzero (V2WalletHash.SHA256.constants.get round).toNat

theorem outputBV_wires (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (h : helperCheck slot n b = true)
    (v : ℕ → GF2_256) (j : ℕ) (hj : j < b.rounds.size) :
    outputBV v (wires (b.rounds[j]!) b) =
      recordedStateBV v (b.rounds[j]!).output := by
  have hl := helper_round_layout slot n b h j hj
  have hbang : b.rounds[j] = b.rounds[j]! := by
    rw [Array.getElem_eq_getD default, Array.getElem!_eq_getD]
  rw [hbang] at hl
  rcases hl with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,⟨hout,_⟩⟩
  rw [hout]
  simp [outputBV, recordedStateBV, wires]

def physicalState (b : Builder) (v : ℕ → GF2_256)
    (block t : ℕ) : Array (BitVec 32) :=
  if t < 64 then inputBV v (roundAt b block t)
  else outputBV v (roundAt b block 63)

theorem physicalState_zero (b : Builder) (v : ℕ → GF2_256)
    (block : ℕ) :
    physicalState b v block 0 = inputBV v (roundAt b block 0) := by
  simp [physicalState]

theorem physicalState_succ (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (h : helperCheck slot n b = true)
    (v : ℕ → GF2_256) (block : Fin n)
    (t : ℕ) (ht : t < 64) :
    physicalState b v block.val (t+1) =
      outputBV v (roundAt b block.val t) := by
  by_cases hnext : t+1 < 64
  · have hf := helper_index slot n b h
    have hj : 64*block.val+t < 64*n-1 := by
      have hb := block.isLt
      omega
    have hmod : (64*block.val+t)%64 < 63 := by omega
    have hlink := hf.2.2.2.2.2.1 ⟨64*block.val+t,hj⟩ hmod
    have hcur : 64*block.val+t < b.rounds.size := by
      rw [hf.1]
      have hb := block.isLt
      omega
    rw [physicalState, if_pos hnext]
    change inputBV v (wires (b.rounds[64*block.val+(t+1)]!) b) =
      outputBV v (wires (b.rounds[64*block.val+t]!) b)
    rw [AggregateNativeSHARoundReplay.inputBV_wires,
      outputBV_wires slot n b h v _ hcur]
    simpa only [Nat.add_assoc] using
      congrArg (recordedStateBV v) hlink
  · have ht63 : t = 63 := by omega
    subst t
    simp [physicalState, roundAt]

def referenceState (p : Array GordieHowe.QROM.Byte)
    (block : Fin (p.size/64))
    (initial : V2WalletHash.SHA256.State) :
    ℕ → V2WalletHash.SHA256.State
  | 0 => initial
  | t+1 => V2WalletHash.SHA256.round
      (referenceState p block initial t)
      (AggregateNativeSHAGenericWindow.referenceWindow p block t 0)
      (V2WalletHash.SHA256.constants.get (Fin.ofNat 64 t))

theorem physicalState_eq_referenceState (slot : ℕ → Wire)
    (n : ℕ) (b : Builder) (trace : AggregateNativeSHATrace.Trace)
    (htrace : trace.shapeCheck = true)
    (hnormal : b.normalCheckAll = true)
    (hcalls : b.callsCheck trace = true)
    (hhelper : helperCheck slot n b = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < trace.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin trace.gateCount,
      AggregateNativeSHAEmitter.termSum v (trace.row i.val) = 0)
    (p : Array GordieHowe.QROM.Byte) (hp : p.size/64 = n)
    (hslot : ∀ z : Fin (8*p.size),
      AggregateNativeSHAEmitter.extractedBits v (slot z.val) =
        (BitVec.ofNat 8 p[z.val/8].val).getLsbD (z.val%8))
    (block : Fin (p.size/64))
    (initial : V2WalletHash.SHA256.State)
    (hinitial : physicalState b v (Fin.cast hp block).val 0 =
      AggregateNativeSHAStateRefine.stateBV initial) :
    ∀ k ≤ 64,
      physicalState b v (Fin.cast hp block).val k =
        AggregateNativeSHAStateRefine.stateBV
          (referenceState p block initial k) := by
  intro k
  induction k with
  | zero => simpa [referenceState] using hinitial
  | succ k ih =>
      intro hk
      have hk' : k < 64 := by omega
      have hf := helper_index slot n b hhelper
      have hj : 64*(Fin.cast hp block).val+k < b.rounds.size := by
        rw [hf.1]
        have hb := (Fin.cast hp block).isLt
        omega
      have hr := AggregateNativeSHAGenericRound.round_rows
        slot n b trace htrace hnormal hcalls hhelper
        v hone hzero hbase hrows _ hj
      have hbang : b.rounds[64*(Fin.cast hp block).val+k] =
          b.rounds[64*(Fin.cast hp block).val+k]! := by
        rw [Array.getElem_eq_getD default, Array.getElem!_eq_getD]
      rw [hbang] at hr
      have hround := round_eq_reference v
        (roundAt b (Fin.cast hp block).val k)
        (by simpa [roundAt] using hr)
      have hstep : outputBV v (roundAt b (Fin.cast hp block).val k) =
          stepBV (inputBV v (roundAt b (Fin.cast hp block).val k))
            (wireBV v (roundAt b (Fin.cast hp block).val k).word)
            (wireBV v (roundAt b (Fin.cast hp block).val k).k) := by
        simpa [stepBV, inputBV] using hround
      have hstate : inputBV v (roundAt b (Fin.cast hp block).val k) =
          AggregateNativeSHAStateRefine.stateBV
            (referenceState p block initial k) := by
        simpa [physicalState, hk'] using ih (by omega)
      rw [physicalState_succ slot n b hhelper v
        (Fin.cast hp block) k hk', hstep, hstate]
      have hw := AggregateNativeSHAGenericWindow.physical_word_eq_reference
        slot n b trace htrace hnormal hcalls hhelper
        v hone hzero hbase hrows p hp hslot block ⟨k,hk'⟩
      have hc := constant_word slot n b hhelper v hone hzero
        (Fin.cast hp block) ⟨k,hk'⟩
      change wireBV v (roundAt b (Fin.cast hp block).val k).word = _ at hw
      rw [hw, hc]
      have hfin : (Fin.ofNat 64 k) = (⟨k,hk'⟩ : Fin 64) := by
        apply Fin.ext
        simp [Nat.mod_eq_of_lt hk']
      change stepBV _ _ _ = AggregateNativeSHAStateRefine.stateBV
        (V2WalletHash.SHA256.round (referenceState p block initial k)
          (AggregateNativeSHAGenericWindow.referenceWindow p block k 0)
          (V2WalletHash.SHA256.constants.get (Fin.ofNat 64 k)))
      rw [hfin]
      exact AggregateNativeSHAStateRefine.stepBV_eq_reference
        (referenceState p block initial k)
        (AggregateNativeSHAGenericWindow.referenceWindow p block k 0)
        (V2WalletHash.SHA256.constants.get ⟨k,hk'⟩)

theorem referencePair_fold (p : Array GordieHowe.QROM.Byte)
    (block : Fin (p.size/64))
    (initial : V2WalletHash.SHA256.State) (k : ℕ) (hk : k ≤ 64) :
    (((List.range k).map (Fin.ofNat 64)).foldl
      AggregateNativeSHABlockRefine.referencePairStep
      (initial, Vector.ofFn
        (AggregateNativeSHAGenericWindow.referenceWords p block))) =
      (referenceState p block initial k,
       Vector.ofFn (AggregateNativeSHAGenericWindow.referenceWindow p block k)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hk' : k ≤ 64 := by omega
      rw [List.range_succ, List.map_append, List.foldl_append]
      simp only [List.map_singleton, ih hk', List.foldl_cons, List.foldl_nil]
      simp only [AggregateNativeSHABlockRefine.referencePairStep,
        referenceState, AggregateNativeSHAGenericWindow.referenceWindow]
      have hget :
          (Vector.ofFn (AggregateNativeSHAGenericWindow.referenceWindow p block k)).get =
          AggregateNativeSHAGenericWindow.referenceWindow p block k := by
        funext i
        simp
      rw [hget]

theorem referenceState_compress (p : Array GordieHowe.QROM.Byte)
    (block : Fin (p.size/64))
    (initial : V2WalletHash.SHA256.State) :
    V2WalletHash.SHA256.compress initial
      (AggregateNativeSHAGenericWindow.referenceWords p block) =
      AggregateNativeSHABlockRefine.feedState initial
        (referenceState p block initial 64) := by
  have hfin : List.finRange 64 =
      (List.range 64).map (Fin.ofNat 64) := by decide
  change AggregateNativeSHABlockRefine.feedState initial
    (((List.finRange 64).foldl
      AggregateNativeSHABlockRefine.referencePairStep
      (initial, Vector.ofFn
        (AggregateNativeSHAGenericWindow.referenceWords p block))).1) = _
  rw [hfin, referencePair_fold p block initial 64 (by omega)]

set_option maxHeartbeats 1000000 in
theorem physical_compress (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (trace : AggregateNativeSHATrace.Trace)
    (htrace : trace.shapeCheck = true)
    (hnormal : b.normalCheckAll = true)
    (hcalls : b.callsCheck trace = true)
    (hhelper : helperCheck slot n b = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < trace.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin trace.gateCount,
      AggregateNativeSHAEmitter.termSum v (trace.row i.val) = 0)
    (p : Array GordieHowe.QROM.Byte) (hp : p.size/64 = n)
    (hslot : ∀ z : Fin (8*p.size),
      AggregateNativeSHAEmitter.extractedBits v (slot z.val) =
        (BitVec.ofNat 8 p[z.val/8].val).getLsbD (z.val%8))
    (block : Fin (p.size/64))
    (initial : V2WalletHash.SHA256.State)
    (hinitial : physicalState b v (Fin.cast hp block).val 0 =
      AggregateNativeSHAStateRefine.stateBV initial) :
    recordedStateBV v (b.feeds[(Fin.cast hp block).val]!).out =
      AggregateNativeSHAStateRefine.stateBV
        (V2WalletHash.SHA256.compress initial
          (AggregateNativeSHAGenericWindow.referenceWords p block)) := by
  let j := (Fin.cast hp block).val
  let fj : Fin n := Fin.cast hp block
  have hf := helper_index slot n b hhelper
  have hfeed := hf.2.2.2.2.2.2.2 fj
  dsimp only at hfeed
  have hfeedCount : j < b.feeds.size := by
    rw [hf.2.2.1]
    exact fj.isLt
  have hin : recordedStateBV v (b.feeds[j]!).input =
      AggregateNativeSHAStateRefine.stateBV initial := by
    rw [← hfeed.2.2.1]
    simpa [physicalState_zero, roundAt, j, fj,
      AggregateNativeSHARoundReplay.inputBV_wires] using hinitial
  have hround : 64*j+63 < b.rounds.size := by
    rw [hf.1]
    have hb := fj.isLt
    omega
  have hpre : recordedStateBV v (b.feeds[j]!).pre =
      AggregateNativeSHAStateRefine.stateBV
        (referenceState p block initial 64) := by
    rw [hfeed.2.2.2]
    rw [← outputBV_wires slot n b hhelper v _ hround]
    have hend := physicalState_eq_referenceState slot n b trace
      htrace hnormal hcalls hhelper v hone hzero hbase hrows
      p hp hslot block initial hinitial 64 (by omega)
    simpa [physicalState, roundAt, j] using hend
  have hfbang : b.feeds[j] = b.feeds[j]! := by
    rw [Array.getElem_eq_getD default, Array.getElem!_eq_getD]
  rw [← hfbang] at hin hpre
  have hv := AggregateNativeSHAGenericFeed.feed_state slot n b trace
    htrace hnormal hcalls hhelper v hone hzero hbase hrows
    j hfeedCount initial (referenceState p block initial 64) hin hpre
  rw [referenceState_compress]
  simpa only [hfbang, j] using hv

def referencePrefix (p : Array GordieHowe.QROM.Byte) (k : ℕ) :
    V2WalletHash.SHA256.State :=
  ((List.finRange (p.size/64)).take k).foldl
    (fun s j => V2WalletHash.SHA256.compress s
      (V2WalletHash.SHA256.wordAt p j)) V2WalletHash.SHA256.iv

theorem referencePrefix_zero (p : Array GordieHowe.QROM.Byte) :
    referencePrefix p 0 = V2WalletHash.SHA256.iv := rfl

theorem referencePrefix_succ (p : Array GordieHowe.QROM.Byte)
    (j : ℕ) (hj : j < p.size/64) :
    referencePrefix p (j+1) =
      V2WalletHash.SHA256.compress (referencePrefix p j)
        (AggregateNativeSHAGenericWindow.referenceWords p ⟨j,hj⟩) := by
  unfold referencePrefix
  have hlist : j < (List.finRange (p.size/64)).length := by simpa using hj
  rw [← List.take_concat_get' _ j hlist]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  simp [AggregateNativeSHAGenericWindow.referenceWords]

theorem physical_initial_iv (slot : ℕ → Wire) (n : ℕ)
    (b : Builder) (h : helperCheck slot n b = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hn : 0 < n) :
    physicalState b v 0 0 =
      AggregateNativeSHAStateRefine.stateBV V2WalletHash.SHA256.iv := by
  have hf := helper_index slot n b h
  have hroot : (b.rounds[0]!).input = initialState := by
    rcases hf.2.2.2.1 with hz | hr
    · omega
    · exact hr
  rw [physicalState_zero]
  change recordedStateBV v (b.rounds[0]!).input = _
  rw [hroot]
  simpa [AggregateNativeSHAStateRefine.stateBV] using
    AggregateNativeSHAInputReplay.initialState_words v hone hzero

theorem physical_initial_previous (slot : ℕ → Wire) (n : ℕ)
    (b : Builder) (h : helperCheck slot n b = true)
    (v : ℕ → GF2_256) (j : Fin n) (hj : 0 < j.val) :
    physicalState b v j.val 0 =
      recordedStateBV v (b.feeds[j.val-1]!).out := by
  have hf := helper_index slot n b h
  have hfeed := hf.2.2.2.2.2.2.2 j
  rw [physicalState_zero]
  change recordedStateBV v (b.rounds[64*j.val]!).input = _
  rw [hfeed.2.2.1, hfeed.2.1]
  simp [show j.val ≠ 0 by omega]

set_option maxHeartbeats 1000000 in
theorem physical_prefix (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (trace : AggregateNativeSHATrace.Trace)
    (htrace : trace.shapeCheck = true)
    (hnormal : b.normalCheckAll = true)
    (hcalls : b.callsCheck trace = true)
    (hhelper : helperCheck slot n b = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < trace.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin trace.gateCount,
      AggregateNativeSHAEmitter.termSum v (trace.row i.val) = 0)
    (p : Array GordieHowe.QROM.Byte) (hp : p.size/64 = n)
    (hn : 0 < n)
    (hslot : ∀ z : Fin (8*p.size),
      AggregateNativeSHAEmitter.extractedBits v (slot z.val) =
        (BitVec.ofNat 8 p[z.val/8].val).getLsbD (z.val%8)) :
    ∀ j, (hj : j < n) →
      recordedStateBV v (b.feeds[j]!).out =
        AggregateNativeSHAStateRefine.stateBV
          (referencePrefix p (j+1)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
      intro hj
      let block : Fin (p.size/64) := ⟨j, by omega⟩
      have hinitial : physicalState b v (Fin.cast hp block).val 0 =
          AggregateNativeSHAStateRefine.stateBV
            (referencePrefix p j) := by
        by_cases hz : j = 0
        · subst j
          simpa only [Fin.cast, Fin.val_mk, referencePrefix_zero] using
            physical_initial_iv slot n b hhelper v hone hzero hn
        · have hprev := ih (j-1) (by omega) (by omega)
          have hlink := physical_initial_previous slot n b hhelper v
            (Fin.cast hp block) (by dsimp [block]; omega)
          rw [hlink]
          have hj1 : j-1+1=j := by omega
          simpa only [Fin.cast, Fin.val_mk, hj1] using hprev
      have hcomp := physical_compress slot n b trace htrace hnormal
        hcalls hhelper v hone hzero hbase hrows p hp hslot
        block (referencePrefix p j) hinitial
      have hs := referencePrefix_succ p j (by omega)
      rw [hs]
      simpa only [Fin.cast, Fin.val_mk] using hcomp

end GordieHowe.Folding.AggregateNativeSHAGenericState
