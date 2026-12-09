-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAWindow
public import Batteries.Data.Vector.Lemmas
public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAComplete
public import GordieHowe.ProofSystem.Folding.V2SHA256OutputPacking

@[expose] public section

namespace GordieHowe.Folding.AggregateNativeSHABlockRefine

open AggregateNativeSHAWordRefine AggregateNativeSHARoundRefine
  AggregateNativeSHARoundReplay AggregateNativeSHAExpansionRefine
  AggregateNativeSHAWordSchedule AggregateNativeSHAWindow

def roundAt (block : Fin 2) (t : ℕ) : RoundWires :=
  AggregateNativeSHARoundReplay.wires
    (AggregateNativeSHASchedule.replay.2.rounds[64*block.val+t]!)
    AggregateNativeSHASchedule.replay.2

theorem round_word_eq_referenceWindow (trace : AggregateNativeSHATrace.Trace)
    (htrace : trace.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck trace = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < trace.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin trace.gateCount,
      AggregateNativeSHAEmitter.termSum v (trace.row i.val) = 0)
    (block : Fin 2) (t : ℕ) (ht : t < 64) :
    wireBV v (roundAt block t).word =
      (referenceWindow v block t 0).toBitVec := by
  have hs := physical_schedule_spec trace htrace hall v hone hzero hbase hrows block
  have hw := congrFun (window_eq_referenceWindow v block
    (physicalWord v block) hs t (by omega)) (0 : Fin 16)
  rw [window_head _ t ht] at hw
  simpa [roundAt, physicalWord,
    AggregateNativeSHAExpansionReplay.physicalWordNat,
    AggregateNativeSHARoundReplay.wires, wordWindowBV] using hw

theorem round_constant_eq_reference (trace : AggregateNativeSHATrace.Trace)
    (hall : AggregateNativeSHASchedule.allCheck trace = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (block : Fin 2) (t : ℕ) (ht : t < 64) :
    wireBV v (roundAt block t).k =
      (V2WalletHash.SHA256.constants.get ⟨t,ht⟩).toBitVec := by
  let j := 64*block.val+t
  have hj128 : j < 128 := by
    have hb := block.isLt
    dsimp [j]
    omega
  have hcount := AggregateNativeSHASchedule.allCheck_round_count trace hall
  have hj : j < AggregateNativeSHASchedule.replay.2.rounds.size := by
    rw [hcount]
    exact hj128
  have hc := AggregateNativeSHAInputReplay.round_constant_word
    trace hall v hone hzero j hj
  have hb : AggregateNativeSHASchedule.replay.2.rounds[j] =
      AggregateNativeSHASchedule.replay.2.rounds[j]! := by
    rw [Array.getElem_eq_getD default, Array.getElem!_eq_getD]
  dsimp only at hc
  rw [hb] at hc
  have horder := AggregateNativeSHASchedule.allCheck_round_order
    trace hall ⟨j,hj128⟩
  have hmod : j % 64 = t := by
    dsimp [j]
    omega
  rw [horder.2, hmod] at hc
  have hfin : (Fin.ofNat 64 t) = (⟨t,ht⟩ : Fin 64) := by
    apply Fin.ext
    simp [Nat.mod_eq_of_lt ht]
  rw [hfin] at hc
  simpa [roundAt, AggregateNativeSHARoundReplay.wires] using hc

def physicalState (v : ℕ → GF2_256) (block : Fin 2) (t : ℕ) :
    Array (BitVec 32) :=
  if t < 64 then inputBV v (roundAt block t)
  else outputBV v (roundAt block 63)

theorem physicalState_zero (v : ℕ → GF2_256) (block : Fin 2) :
    physicalState v block 0 = inputBV v (roundAt block 0) := by
  simp [physicalState]

theorem physicalState_succ (trace : AggregateNativeSHATrace.Trace)
    (hall : AggregateNativeSHASchedule.allCheck trace = true)
    (v : ℕ → GF2_256) (block : Fin 2) (t : ℕ) (ht : t < 64) :
    physicalState v block (t+1) = outputBV v (roundAt block t) := by
  by_cases hnext : t+1 < 64
  · have hj : 64*block.val+t < 127 := by
      have hb := block.isLt
      omega
    have hmod : (64*block.val+t)%64 < 63 := by
      have hb := block.isLt
      omega
    have hl := AggregateNativeSHARoundReplay.physical_round_next
      trace hall v ⟨64*block.val+t,hj⟩ hmod
    simpa [physicalState, hnext, roundAt, Nat.add_assoc] using hl.symm
  · have ht63 : t = 63 := by omega
    subst t
    simp [physicalState, roundAt]

def referenceState (v : ℕ → GF2_256) (block : Fin 2)
    (initial : V2WalletHash.SHA256.State) : ℕ → V2WalletHash.SHA256.State
  | 0 => initial
  | t + 1 => V2WalletHash.SHA256.round (referenceState v block initial t)
      (referenceWindow v block t 0)
      (V2WalletHash.SHA256.constants.get (Fin.ofNat 64 t))

theorem physicalState_eq_referenceState (trace : AggregateNativeSHATrace.Trace)
    (htrace : trace.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck trace = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < trace.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin trace.gateCount,
      AggregateNativeSHAEmitter.termSum v (trace.row i.val) = 0)
    (block : Fin 2) (initial : V2WalletHash.SHA256.State)
    (hinitial : physicalState v block 0 =
      AggregateNativeSHAStateRefine.stateBV initial) :
    ∀ t : ℕ, t ≤ 64 →
      physicalState v block t =
        AggregateNativeSHAStateRefine.stateBV
          (referenceState v block initial t) := by
  intro t
  induction t with
  | zero => simpa [referenceState] using hinitial
  | succ t ih =>
      intro ht
      have ht' : t < 64 := by omega
      have hcount := AggregateNativeSHASchedule.allCheck_round_count trace hall
      have hj : 64*block.val+t < AggregateNativeSHASchedule.replay.2.rounds.size := by
        rw [hcount]
        have hb := block.isLt
        omega
      have hr := AggregateNativeSHARoundReplay.round_rows_bang
        trace htrace hall v hone hzero hbase hrows (64*block.val+t) hj
      have hround := round_eq_reference v (roundAt block t)
        (by simpa [roundAt] using hr)
      have hstep : outputBV v (roundAt block t) =
          stepBV (inputBV v (roundAt block t))
            (wireBV v (roundAt block t).word)
            (wireBV v (roundAt block t).k) := by
        simpa [stepBV, inputBV] using hround
      have hstate : inputBV v (roundAt block t) =
          AggregateNativeSHAStateRefine.stateBV
            (referenceState v block initial t) := by
        simpa [physicalState, ht'] using ih (by omega)
      rw [physicalState_succ trace hall v block t ht', hstep, hstate]
      rw [round_word_eq_referenceWindow trace htrace hall v hone hzero
        hbase hrows block t ht',
        round_constant_eq_reference trace hall v hone hzero block t ht']
      have hfin : (Fin.ofNat 64 t) = (⟨t,ht'⟩ : Fin 64) := by
        apply Fin.ext
        simp [Nat.mod_eq_of_lt ht']
      change stepBV _ _ _ = AggregateNativeSHAStateRefine.stateBV
        (V2WalletHash.SHA256.round (referenceState v block initial t)
          (referenceWindow v block t 0)
          (V2WalletHash.SHA256.constants.get (Fin.ofNat 64 t)))
      rw [hfin]
      exact AggregateNativeSHAStateRefine.stepBV_eq_reference
        (referenceState v block initial t)
        (referenceWindow v block t 0)
        (V2WalletHash.SHA256.constants.get ⟨t,ht'⟩)

def referencePairStep
    (p : V2WalletHash.SHA256.State × Vector UInt32 16) (r : Fin 64) :
    V2WalletHash.SHA256.State × Vector UInt32 16 :=
  (V2WalletHash.SHA256.round p.1 (p.2.get 0)
    (V2WalletHash.SHA256.constants.get r),
   Vector.ofFn (V2WalletHash.SHA256.advance p.2.get r))

theorem referencePair_fold (v : ℕ → GF2_256) (block : Fin 2)
    (initial : V2WalletHash.SHA256.State) (n : ℕ) (hn : n ≤ 64) :
    (((List.range n).map (Fin.ofNat 64)).foldl referencePairStep
      (initial, Vector.ofFn (referenceWords v block))) =
      (referenceState v block initial n,
       Vector.ofFn (referenceWindow v block n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      have hn' : n ≤ 64 := by omega
      rw [List.range_succ, List.map_append, List.foldl_append]
      simp only [List.map_singleton, ih hn', List.foldl_cons, List.foldl_nil]
      simp only [referencePairStep, referenceState, referenceWindow]
      have hget : (Vector.ofFn (referenceWindow v block n)).get =
          referenceWindow v block n := by
        funext i
        simp
      rw [hget]

def feedState (initial out : V2WalletHash.SHA256.State) :
    V2WalletHash.SHA256.State :=
  ⟨initial.a + out.a, initial.b + out.b,
   initial.c + out.c, initial.d + out.d,
   initial.e + out.e, initial.f + out.f,
   initial.g + out.g, initial.h + out.h⟩

theorem referenceState_compress (v : ℕ → GF2_256) (block : Fin 2)
    (initial : V2WalletHash.SHA256.State) :
    V2WalletHash.SHA256.compress initial (referenceWords v block) =
      feedState initial (referenceState v block initial 64) := by
  have hfin : List.finRange 64 =
      (List.range 64).map (Fin.ofNat 64) := by decide
  change feedState initial
    (((List.finRange 64).foldl referencePairStep
      (initial, Vector.ofFn (referenceWords v block))).1) = _
  rw [hfin, referencePair_fold v block initial 64 (by omega)]

theorem physical_initial_iv (trace : AggregateNativeSHATrace.Trace)
    (hall : AggregateNativeSHASchedule.allCheck trace = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0) :
    physicalState v 0 0 =
      AggregateNativeSHAStateRefine.stateBV V2WalletHash.SHA256.iv := by
  have hroot := (AggregateNativeSHASchedule.allCheck_feed_chain trace hall).2.2.2.2.1
  rw [physicalState_zero]
  change AggregateNativeSHARoundReplay.recordedStateBV v
    (AggregateNativeSHASchedule.replay.2.rounds[0]!).input = _
  rw [hroot]
  simpa [AggregateNativeSHAStateRefine.stateBV] using
    AggregateNativeSHAInputReplay.initialState_words v hone hzero

theorem physical_feed_state (trace : AggregateNativeSHATrace.Trace)
    (htrace : trace.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck trace = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < trace.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin trace.gateCount,
      AggregateNativeSHAEmitter.termSum v (trace.row i.val) = 0)
    (j : ℕ) (hj : j < AggregateNativeSHASchedule.replay.2.feeds.size)
    (initial out : V2WalletHash.SHA256.State)
    (hin : AggregateNativeSHARoundReplay.recordedStateBV v
      (AggregateNativeSHASchedule.replay.2.feeds[j]).input =
        AggregateNativeSHAStateRefine.stateBV initial)
    (hpre : AggregateNativeSHARoundReplay.recordedStateBV v
      (AggregateNativeSHASchedule.replay.2.feeds[j]).pre =
        AggregateNativeSHAStateRefine.stateBV out) :
    AggregateNativeSHARoundReplay.recordedStateBV v
      (AggregateNativeSHASchedule.replay.2.feeds[j]).out =
        AggregateNativeSHAStateRefine.stateBV (feedState initial out) := by
  apply Array.ext
  · simp [AggregateNativeSHARoundReplay.recordedStateBV,
      AggregateNativeSHAStateRefine.stateBV]
  · intro i hi
    have hi8 : i < 8 := by
      simpa [AggregateNativeSHARoundReplay.recordedStateBV] using hi
    let fi : Fin 8 := ⟨i, hi8⟩
    have hf := AggregateNativeSHAFeedReplay.feed_word_eq_reference
      trace htrace hall v hone hzero hbase hrows j hj fi
    have hin_i := congrArg (fun a : Array (BitVec 32) => a[i]!) hin
    have hpre_i := congrArg (fun a : Array (BitVec 32) => a[i]!) hpre
    interval_cases i <;>
      simp_all [fi, AggregateNativeSHARoundReplay.recordedStateBV,
        AggregateNativeSHAStateRefine.stateBV, feedState,
        UInt32.toBitVec_add]
    all_goals exact add_comm _ _

theorem physical_first_compress (trace : AggregateNativeSHATrace.Trace)
    (htrace : trace.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck trace = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < trace.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin trace.gateCount,
      AggregateNativeSHAEmitter.termSum v (trace.row i.val) = 0) :
    AggregateNativeSHARoundReplay.recordedStateBV v
      (AggregateNativeSHASchedule.replay.2.feeds[0]!).out =
        AggregateNativeSHAStateRefine.stateBV
          (V2WalletHash.SHA256.compress V2WalletHash.SHA256.iv
            (referenceWords v 0)) := by
  obtain ⟨hcount, _, _, hinput, _, hpre, _, _, _⟩ :=
    AggregateNativeSHASchedule.allCheck_feed_chain trace hall
  have hb : AggregateNativeSHASchedule.replay.2.feeds[0] =
      AggregateNativeSHASchedule.replay.2.feeds[0]! := by
    rw [Array.getElem_eq_getD default, Array.getElem!_eq_getD]
  rw [← hb] at hinput hpre
  have hinit := physical_initial_iv trace hall v hone hzero
  have hend := physicalState_eq_referenceState trace htrace hall
    v hone hzero hbase hrows 0 V2WalletHash.SHA256.iv hinit 64 (by omega)
  have hin : AggregateNativeSHARoundReplay.recordedStateBV v
      (AggregateNativeSHASchedule.replay.2.feeds[0]).input =
        AggregateNativeSHAStateRefine.stateBV V2WalletHash.SHA256.iv := by
    rw [hinput]
    simpa [AggregateNativeSHAStateRefine.stateBV] using
      AggregateNativeSHAInputReplay.initialState_words v hone hzero
  have hpre' : AggregateNativeSHARoundReplay.recordedStateBV v
      (AggregateNativeSHASchedule.replay.2.feeds[0]).pre =
        AggregateNativeSHAStateRefine.stateBV
          (referenceState v 0 V2WalletHash.SHA256.iv 64) := by
    have hround : 63 < AggregateNativeSHASchedule.replay.2.rounds.size := by
      rw [AggregateNativeSHASchedule.allCheck_round_count trace hall]
      omega
    have hl := AggregateNativeSHASchedule.allCheck_round_layout
      trace hall 63 hround
    rw [hpre]
    have hbround : AggregateNativeSHASchedule.replay.2.rounds[63] =
        AggregateNativeSHASchedule.replay.2.rounds[63]! := by
      rw [Array.getElem_eq_getD default, Array.getElem!_eq_getD]
    rw [← hbround]
    rw [← AggregateNativeSHARoundReplay.outputBV_wires v _ _ hl]
    rw [hbround]
    simpa [physicalState, roundAt] using hend
  have hfeed := physical_feed_state trace htrace hall v hone hzero
    hbase hrows 0 (by omega) V2WalletHash.SHA256.iv
    (referenceState v 0 V2WalletHash.SHA256.iv 64) hin hpre'
  rw [referenceState_compress]
  simpa [Array.getElem_eq_getD default, Array.getElem!_eq_getD] using hfeed

theorem physical_second_initial (trace : AggregateNativeSHATrace.Trace)
    (htrace : trace.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck trace = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < trace.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin trace.gateCount,
      AggregateNativeSHAEmitter.termSum v (trace.row i.val) = 0) :
    physicalState v 1 0 =
      AggregateNativeSHAStateRefine.stateBV
        (V2WalletHash.SHA256.compress V2WalletHash.SHA256.iv
          (referenceWords v 0)) := by
  have hchain := AggregateNativeSHASchedule.allCheck_feed_chain trace hall
  have hlink := hchain.2.2.2.2.2.2.2.1
  rw [physicalState_zero]
  change AggregateNativeSHARoundReplay.recordedStateBV v
    (AggregateNativeSHASchedule.replay.2.rounds[64]!).input = _
  rw [hlink]
  exact physical_first_compress trace htrace hall v hone hzero hbase hrows

theorem physical_second_compress (trace : AggregateNativeSHATrace.Trace)
    (htrace : trace.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck trace = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < trace.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin trace.gateCount,
      AggregateNativeSHAEmitter.termSum v (trace.row i.val) = 0) :
    AggregateNativeSHARoundReplay.recordedStateBV v
      (AggregateNativeSHASchedule.replay.2.feeds[1]!).out =
        AggregateNativeSHAStateRefine.stateBV
          (V2WalletHash.SHA256.compress
            (V2WalletHash.SHA256.compress V2WalletHash.SHA256.iv
              (referenceWords v 0)) (referenceWords v 1)) := by
  let first := V2WalletHash.SHA256.compress V2WalletHash.SHA256.iv
    (referenceWords v 0)
  obtain ⟨hcount, _, _, _, _, _, hinput, _, hpre⟩ :=
    AggregateNativeSHASchedule.allCheck_feed_chain trace hall
  have hb : AggregateNativeSHASchedule.replay.2.feeds[1] =
      AggregateNativeSHASchedule.replay.2.feeds[1]! := by
    rw [Array.getElem_eq_getD default, Array.getElem!_eq_getD]
  rw [← hb] at hinput hpre
  have hinit := physical_second_initial trace htrace hall
    v hone hzero hbase hrows
  have hend := physicalState_eq_referenceState trace htrace hall
    v hone hzero hbase hrows 1 first (by simpa [first] using hinit)
      64 (by omega)
  have hin : AggregateNativeSHARoundReplay.recordedStateBV v
      (AggregateNativeSHASchedule.replay.2.feeds[1]).input =
        AggregateNativeSHAStateRefine.stateBV first := by
    rw [hinput]
    simpa [first, Array.getElem_eq_getD default,
      Array.getElem!_eq_getD] using
      physical_first_compress trace htrace hall v hone hzero hbase hrows
  have hpre' : AggregateNativeSHARoundReplay.recordedStateBV v
      (AggregateNativeSHASchedule.replay.2.feeds[1]).pre =
        AggregateNativeSHAStateRefine.stateBV
          (referenceState v 1 first 64) := by
    have hround : 127 < AggregateNativeSHASchedule.replay.2.rounds.size := by
      rw [AggregateNativeSHASchedule.allCheck_round_count trace hall]
      omega
    have hl := AggregateNativeSHASchedule.allCheck_round_layout
      trace hall 127 hround
    rw [hpre]
    have hbround : AggregateNativeSHASchedule.replay.2.rounds[127] =
        AggregateNativeSHASchedule.replay.2.rounds[127]! := by
      rw [Array.getElem_eq_getD default, Array.getElem!_eq_getD]
    rw [← hbround]
    rw [← AggregateNativeSHARoundReplay.outputBV_wires v _ _ hl]
    rw [hbround]
    simpa [physicalState, roundAt] using hend
  have hfeed := physical_feed_state trace htrace hall v hone hzero
    hbase hrows 1 (by omega) first (referenceState v 1 first 64)
    hin hpre'
  rw [referenceState_compress]
  simpa [first, Array.getElem_eq_getD default,
    Array.getElem!_eq_getD] using hfeed

theorem referenceWords_first (v : ℕ → GF2_256) :
    referenceWords v 0 = AggregateNativeSHAComplete.firstWords
      AggregateNativeSHASchedule.fixtureLeft
      (AggregateNativeSHAInputReplay.rightDigest v) := by
  rfl

theorem referenceWords_second (v : ℕ → GF2_256) :
    referenceWords v 1 = AggregateNativeSHAComplete.secondWords
      AggregateNativeSHASchedule.fixtureLeft
      (AggregateNativeSHAInputReplay.rightDigest v) := by
  rfl

theorem physical_parent_state (trace : AggregateNativeSHATrace.Trace)
    (htrace : trace.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck trace = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < trace.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin trace.gateCount,
      AggregateNativeSHAEmitter.termSum v (trace.row i.val) = 0) :
    AggregateNativeSHARoundReplay.recordedStateBV v
      (AggregateNativeSHASchedule.replay.2.feeds[1]!).out =
        AggregateNativeSHAStateRefine.stateBV
          (AggregateNativeSHAComplete.twoBlockState
            AggregateNativeSHASchedule.fixtureLeft
            (AggregateNativeSHAInputReplay.rightDigest v)) := by
  rw [AggregateNativeSHAComplete.twoBlockState_eq_reference]
  rw [← referenceWords_first, ← referenceWords_second]
  exact physical_second_compress trace htrace hall v hone hzero hbase hrows

theorem recordedStateBV_get (v : ℕ → GF2_256)
    (words : Array AggregateNativeSHASchedule.Word) (i : Fin 8) :
    (AggregateNativeSHARoundReplay.recordedStateBV v words)[i.val]! =
      wireBV v (arrayWire (words[i.val]!)) := by
  fin_cases i <;> rfl

theorem stateBV_get (s : V2WalletHash.SHA256.State) (i : Fin 8) :
    (AggregateNativeSHAStateRefine.stateBV s)[i.val]! =
      (V2SHA256RoundGates.stateWord s i).toBitVec := by
  fin_cases i <;> rfl

theorem complete_stateDigest_eq (s : V2WalletHash.SHA256.State) :
    AggregateNativeSHAComplete.stateDigest s =
      V2SHA256TwoBlock.stateDigest s := by
  rfl

theorem physical_parent_bit (trace : AggregateNativeSHATrace.Trace)
    (htrace : trace.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck trace = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < trace.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin trace.gateCount,
      AggregateNativeSHAEmitter.termSum v (trace.row i.val) = 0)
    (i : Fin 256) :
    AggregateNativeSHAEmitter.extractedBits v
      (AggregateNativeSHASchedule.replay.1[i.val]!) =
      (BitVec.ofNat 8
        ((AggregateNativeSHAParent.parent
          AggregateNativeSHASchedule.fixtureLeft
          (AggregateNativeSHAInputReplay.rightDigest v))
          ⟨i.val/8, by have hi := i.isLt; omega⟩).val).getLsbD
        (i.val%8) := by
  let s := AggregateNativeSHAComplete.twoBlockState
    AggregateNativeSHASchedule.fixtureLeft
    (AggregateNativeSHAInputReplay.rightDigest v)
  let wi : Fin 8 := ⟨i.val/32, by have hi := i.isLt; omega⟩
  let byte : Fin 32 := ⟨i.val/8, by have hi := i.isLt; omega⟩
  let bj : Fin 8 := ⟨i.val%8, Nat.mod_lt _ (by decide)⟩
  let bit : Fin 32 :=
    ⟨8*(3-(i.val/8)%4)+i.val%8, by
      have hi := i.isLt
      omega⟩
  have hs := physical_parent_state trace htrace hall v hone hzero hbase hrows
  have hword := congrArg (fun a : Array (BitVec 32) => a[wi.val]!) hs
  rw [recordedStateBV_get, stateBV_get] at hword
  have hbit := congrArg (fun x : BitVec 32 => x.getLsbD bit.val) hword
  simp only [wireBV, wordBV_bit, bitsOf, arrayWire] at hbit
  change AggregateNativeSHAEmitter.extractedBits v
    (((AggregateNativeSHASchedule.replay.2.feeds[1]!).out[wi.val]!)[bit.val]!) =
      (V2SHA256RoundGates.stateWord s wi).toBitVec.getLsbD bit.val at hbit
  have hp := V2SHA256OutputPacking.stateDigest_bit s byte bj
  rw [← complete_stateDigest_eq, ← AggregateNativeSHAComplete.parent_eq_twoBlock] at hp
  have hwi : (⟨byte.val/4, by have hb := byte.isLt; omega⟩ : Fin 8) = wi := by
    apply Fin.ext
    dsimp [byte, wi]
    omega
  rw [hwi] at hp
  change (BitVec.ofNat 8
    ((AggregateNativeSHAParent.parent
      AggregateNativeSHASchedule.fixtureLeft
      (AggregateNativeSHAInputReplay.rightDigest v)) byte).val).getLsbD bj.val =
      (V2SHA256RoundGates.stateWord s wi).toBitVec.getLsbD bit.val at hp
  have hw := AggregateNativeSHASchedule.allCheck_final_wire trace hall i
  rw [hw]
  simpa [wi, byte, bj, bit] using hbit.trans hp.symm

def physicalDigestBits (v : ℕ → GF2_256) (byte : Fin 32) : List Bool :=
  List.ofFn (fun bit : Fin 8 =>
    AggregateNativeSHAEmitter.extractedBits v
      (AggregateNativeSHASchedule.replay.1[8*byte.val+bit.val]!))

def physicalDigest (v : ℕ → GF2_256) : GordieHowe.QROM.Digest 32 :=
  fun byte => Fin.ofNat 256
    (BitVec.ofBoolListLE (physicalDigestBits v byte)).toNat

theorem physicalDigest_eq_parent (trace : AggregateNativeSHATrace.Trace)
    (htrace : trace.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck trace = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < trace.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin trace.gateCount,
      AggregateNativeSHAEmitter.termSum v (trace.row i.val) = 0) :
    physicalDigest v = AggregateNativeSHAParent.parent
      AggregateNativeSHASchedule.fixtureLeft
      (AggregateNativeSHAInputReplay.rightDigest v) := by
  funext byte
  let want := AggregateNativeSHAParent.parent
    AggregateNativeSHASchedule.fixtureLeft
    (AggregateNativeSHAInputReplay.rightDigest v) byte
  have hbits : BitVec.ofBoolListLE (physicalDigestBits v byte) =
      BitVec.ofNat 8 want.val := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hj8 : j < 8 := by
      simpa [physicalDigestBits] using hj
    let bit : Fin 8 := ⟨j,hj8⟩
    have hi : 8*byte.val+bit.val < 256 := by
      have hb := byte.isLt
      have hj' := bit.isLt
      omega
    have hp := physical_parent_bit trace htrace hall v hone hzero
      hbase hrows ⟨8*byte.val+bit.val,hi⟩
    rw [BitVec.getLsbD_ofBoolListLE]
    have hget : (physicalDigestBits v byte).getD j false =
        AggregateNativeSHAEmitter.extractedBits v
          (AggregateNativeSHASchedule.replay.1[8*byte.val+j]!) := by
      have hj7 : j ≤ 7 := by omega
      interval_cases j <;> simp [physicalDigestBits]
    rw [hget]
    have hdiv : (8*byte.val+j)/8 = byte.val := by omega
    have hmod : (8*byte.val+j)%8 = j := by omega
    change AggregateNativeSHAEmitter.extractedBits v
      (AggregateNativeSHASchedule.replay.1[8*byte.val+j]!) =
      (BitVec.ofNat 8 want.val).getLsbD j
    simpa [bit, want, hdiv, hmod, BitVec.getLsbD_ofNat] using hp
  change Fin.ofNat 256 (BitVec.ofBoolListLE
    (physicalDigestBits v byte)).toNat = want
  rw [hbits]
  apply Fin.ext
  change (BitVec.ofNat 8 want.val).toNat % 256 = want.val
  simp [Nat.mod_eq_of_lt want.isLt]

end GordieHowe.Folding.AggregateNativeSHABlockRefine
