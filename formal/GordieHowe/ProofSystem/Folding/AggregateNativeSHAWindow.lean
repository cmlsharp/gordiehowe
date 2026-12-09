-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAWordSchedule

@[expose] public section

namespace GordieHowe.Folding.AggregateNativeSHAWindow

open AggregateNativeSHAWordSchedule AggregateNativeSHAExpansionRefine

def window (W : ℕ → BitVec 32) (t : ℕ) (i : Fin 16) : BitVec 32 :=
  if t + i.val < 64 then W (t + i.val) else 0

theorem window_head (W : ℕ → BitVec 32) (t : ℕ) (ht : t < 64) :
    window W t 0 = W t := by
  simp [window, ht]

theorem window_shift (W : ℕ → BitVec 32) (t : ℕ) (i : Fin 15) :
    window W (t+1) ⟨i.val, by have hi := i.isLt; omega⟩ =
      window W t ⟨i.val+1, by have hi := i.isLt; omega⟩ := by
  simp [window, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]

theorem window_tail (v : ℕ → GF2_256) (block : Fin 2)
    (W : ℕ → BitVec 32) (hW : ScheduleSpec v block W)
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

def advanceBV (w : Fin 16 → BitVec 32) (t : ℕ) : Fin 16 → BitVec 32 :=
  Fin.snoc (fun i => w i.succ)
    (if t < 48 then
      (w 0 + smallSigma0 (w 1)) + (w 9 + smallSigma1 (w 14))
    else 0)

theorem window_advance (v : ℕ → GF2_256) (block : Fin 2)
    (W : ℕ → BitVec 32) (hW : ScheduleSpec v block W)
    (t : ℕ) (ht : t < 64) :
    window W (t+1) = advanceBV (window W t) t := by
  funext i
  fin_cases i <;>
    simp [advanceBV, Fin.snoc, window_shift,
      window_tail v block W hW t ht, window,
      Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
  simpa [window] using window_tail v block W hW t ht

def wordWindowBV (w : Fin 16 → UInt32) : Fin 16 → BitVec 32 :=
  fun i => (w i).toBitVec

theorem advanceBV_eq_reference (w : Fin 16 → UInt32) (r : Fin 64) :
    advanceBV (wordWindowBV w) r.val =
      wordWindowBV (V2WalletHash.SHA256.advance w r) := by
  funext i
  fin_cases i <;>
    simp [advanceBV, wordWindowBV, V2WalletHash.SHA256.advance,
      Fin.snoc, AggregateNativeSHAStateRefine.smallSigma0_eq_reference,
      AggregateNativeSHAStateRefine.smallSigma1_eq_reference,
      BitVec.add_assoc, V2WalletHash.SHA256.rotate,
      BitVec.rotateRight_def]
  split_ifs <;> simp [UInt32.add_assoc, BitVec.add_assoc]

def referenceWords (v : ℕ → GF2_256) (block : Fin 2) : Fin 16 → UInt32 :=
  V2WalletHash.SHA256.wordAt
    (V2WalletHash.SHA256.pad
      (AggregateNativeSHAParent.message AggregateNativeSHASchedule.fixtureLeft
        (AggregateNativeSHAInputReplay.rightDigest v))).toArray
    (Fin.cast (by
      have h : (V2WalletHash.SHA256.pad
        (AggregateNativeSHAParent.message AggregateNativeSHASchedule.fixtureLeft
          (AggregateNativeSHAInputReplay.rightDigest v))).toArray.size / 64 = 2 := by
        rw [← AggregateNativeSHAParent.padded_eq_reference]
        simp [AggregateNativeSHAParent.padded_length]
      exact h.symm) block)

theorem referenceWord_eq (v : ℕ → GF2_256) (block : Fin 2) (i : Fin 16) :
    AggregateNativeSHAInputReplay.referenceWord v block i =
      (referenceWords v block i).toBitVec := rfl

theorem window_initial (v : ℕ → GF2_256) (block : Fin 2)
    (W : ℕ → BitVec 32) (hW : ScheduleSpec v block W) :
    window W 0 = wordWindowBV (referenceWords v block) := by
  funext i
  rw [window, if_pos (by have hi := i.isLt; omega)]
  simp only [Nat.zero_add]
  rw [hW.initial i.val i.isLt]
  rfl

def referenceWindow (v : ℕ → GF2_256) (block : Fin 2) :
    ℕ → Fin 16 → UInt32
  | 0 => referenceWords v block
  | t + 1 => V2WalletHash.SHA256.advance (referenceWindow v block t)
      (Fin.ofNat 64 t)

theorem window_eq_referenceWindow (v : ℕ → GF2_256) (block : Fin 2)
    (W : ℕ → BitVec 32) (hW : ScheduleSpec v block W)
    (t : ℕ) (ht : t ≤ 64) :
    window W t = wordWindowBV (referenceWindow v block t) := by
  induction t with
  | zero => exact window_initial v block W hW
  | succ t ih =>
      have ht' : t < 64 := by omega
      rw [window_advance v block W hW t ht', ih (by omega)]
      have hfin : (Fin.ofNat 64 t).val = t := by
        simp [Fin.val_ofNat, Nat.mod_eq_of_lt ht']
      conv_lhs => arg 2; rw [← hfin]
      rw [advanceBV_eq_reference (referenceWindow v block t) (Fin.ofNat 64 t)]
      rfl

end GordieHowe.Folding.AggregateNativeSHAWindow
