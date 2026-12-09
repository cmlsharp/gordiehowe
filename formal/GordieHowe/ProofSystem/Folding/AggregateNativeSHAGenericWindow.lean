-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAGenericWordSchedule
public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAWindow

@[expose] public section

namespace GordieHowe.Folding.AggregateNativeSHAGenericWindow

open AggregateNativeSHAGenericWordSchedule AggregateNativeSHAWindow
open AggregateNativeSHAExpansionRefine
open AggregateNativeSHASchedule

theorem window_tail (p : Array GordieHowe.QROM.Byte)
    (block : Fin (p.size/64)) (W : ℕ → BitVec 32)
    (hW : AggregateNativeSHAGenericWordSchedule.ScheduleSpec p block W)
    (t : ℕ) (ht : t < 64) :
    window W (t+1) 15 =
      if t < 48 then
        (window W t 0 + smallSigma0 (window W t 1)) +
          (window W t 9 + smallSigma1 (window W t 14))
      else 0 := by
  by_cases h48 : t < 48
  · have h16 : 16 ≤ t+16 := by omega
    have h64 : t+16 < 64 := by omega
    simp only [h48, ↓reduceIte]
    change (if t+1+15 < 64 then W (t+1+15) else 0) = _
    rw [show t+1+15 = t+16 by omega]
    simp only [if_pos h64]
    rw [hW.expanded (t+16) h16 h64]
    simp [window, show t < 64 by omega, show t+1 < 64 by omega,
      show t+9 < 64 by omega, show t+14 < 64 by omega]
  · have h64 : ¬ t+16 < 64 := by omega
    simp [window, h48, h64]

theorem window_advance (p : Array GordieHowe.QROM.Byte)
    (block : Fin (p.size/64)) (W : ℕ → BitVec 32)
    (hW : AggregateNativeSHAGenericWordSchedule.ScheduleSpec p block W)
    (t : ℕ) (ht : t < 64) :
    window W (t+1) = advanceBV (window W t) t := by
  funext i
  fin_cases i <;>
    simp [advanceBV, Fin.snoc, AggregateNativeSHAWindow.window_shift,
      window_tail p block W hW t ht, window,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  simpa [window] using window_tail p block W hW t ht

def referenceWords (p : Array GordieHowe.QROM.Byte)
    (block : Fin (p.size/64)) : Fin 16 → UInt32 :=
  V2WalletHash.SHA256.wordAt p block

def referenceWindow (p : Array GordieHowe.QROM.Byte)
    (block : Fin (p.size/64)) : ℕ → Fin 16 → UInt32
  | 0 => referenceWords p block
  | t+1 => V2WalletHash.SHA256.advance (referenceWindow p block t)
      (Fin.ofNat 64 t)

theorem window_initial (p : Array GordieHowe.QROM.Byte)
    (block : Fin (p.size/64)) (W : ℕ → BitVec 32)
    (hW : AggregateNativeSHAGenericWordSchedule.ScheduleSpec p block W) :
    window W 0 = wordWindowBV (referenceWords p block) := by
  funext i
  rw [window, if_pos (by have hi := i.isLt; omega)]
  simp only [Nat.zero_add]
  rw [hW.initial i]
  rfl

theorem window_eq_referenceWindow (p : Array GordieHowe.QROM.Byte)
    (block : Fin (p.size/64)) (W : ℕ → BitVec 32)
    (hW : AggregateNativeSHAGenericWordSchedule.ScheduleSpec p block W)
    (t : ℕ) (ht : t ≤ 64) :
    window W t = wordWindowBV (referenceWindow p block t) := by
  induction t with
  | zero => exact window_initial p block W hW
  | succ t ih =>
      have ht' : t < 64 := by omega
      rw [window_advance p block W hW t ht', ih (by omega)]
      have hfin : (Fin.ofNat 64 t).val = t := by
        simp [Fin.val_ofNat, Nat.mod_eq_of_lt ht']
      conv_lhs => arg 2; rw [← hfin]
      rw [AggregateNativeSHAWindow.advanceBV_eq_reference
        (referenceWindow p block t) (Fin.ofNat 64 t)]
      rfl

theorem physical_word_eq_reference (slot : ℕ → Wire) (n : ℕ)
    (b : Builder) (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hnormal : b.normalCheckAll = true)
    (hcalls : b.callsCheck t = true)
    (hhelper : AggregateNativeSHAGenericSchedule.helperCheck slot n b = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (p : Array GordieHowe.QROM.Byte) (hp : p.size/64 = n)
    (hslot : ∀ z : Fin (8*p.size),
      AggregateNativeSHAEmitter.extractedBits v (slot z.val) =
        (BitVec.ofNat 8 p[z.val/8].val).getLsbD (z.val%8))
    (block : Fin (p.size/64)) (round : Fin 64) :
    AggregateNativeSHAGenericWordSchedule.physicalWord b v
      (Fin.cast hp block).val round.val =
      (referenceWindow p block round.val 0).toBitVec := by
  let W := AggregateNativeSHAGenericWordSchedule.physicalWord b v
    (Fin.cast hp block).val
  have hs := physical_schedule slot n b t htrace hnormal hcalls hhelper
    v hone hzero hbase hrows p hp hslot block
  have h := congrFun (window_eq_referenceWindow p block W hs round.val
    (by have := round.isLt; omega)) (0 : Fin 16)
  simpa [W, AggregateNativeSHAWindow.window_head,
    AggregateNativeSHAWindow.wordWindowBV] using h

end GordieHowe.Folding.AggregateNativeSHAGenericWindow
