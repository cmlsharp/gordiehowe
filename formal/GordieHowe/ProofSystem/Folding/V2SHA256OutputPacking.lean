-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256BytePacking
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! Canonical big-endian copying of SHA state words to digest bytes. -/

namespace GordieHowe.Folding.V2SHA256OutputPacking

open V2WalletHash GordieHowe.QROM
open V2SHA256RoundGates V2SHA256WordGates V2SHA256GateCore

theorem extractByte (x : UInt32) (off : Fin 4) (j : Fin 8) :
    ((x >>> (8 * (3 - off.val)).toUInt32).toUInt8.toBitVec).getLsbD j.val =
      x.toBitVec.getLsbD (8 * (3 - off.val) + j.val) := by
  fin_cases off <;>
    simp [UInt32.toBitVec_toUInt8, BitVec.getLsbD_ushiftRight]

private theorem byteFin (x : UInt8) :
    BitVec.ofNat 8 x.toFin.val = x.toBitVec := by
  change BitVec.ofNat 8 x.toBitVec.toNat = x.toBitVec
  rw [BitVec.ofNat_toNat]
  rfl

theorem stateDigest_bit (s : SHA256.State) (i : Fin 32) (j : Fin 8) :
    (BitVec.ofNat 8 (V2SHA256TwoBlock.stateDigest s i).val).getLsbD j.val =
      (stateWord s ⟨i.val / 4, by have := i.isLt; omega⟩).toBitVec.getLsbD
        (8 * (3 - i.val % 4) + j.val) := by
  unfold V2SHA256TwoBlock.stateDigest
  rw [byteFin]
  exact extractByte (stateWord s ⟨i.val / 4, by have := i.isLt; omega⟩)
    ⟨i.val % 4, Nat.mod_lt _ (by decide)⟩ j

/-- The output digest byte bits are another pure wire permutation of the
eight final SHA state words; no byte decoder predicate is needed. -/
def digestGate {ι : Type} (out : Words ι) (i : Fin 32) (j : Fin 8) : Gate ι :=
  outWord out ⟨i.val / 4, by have := i.isLt; omega⟩
    ⟨8 * (3 - i.val % 4) + j.val,
      by have := i.isLt; have := j.isLt; omega⟩

theorem digestGate_eval {ι : Type} (bits : ι → Bool)
    (out : Words ι) (i : Fin 32) (j : Fin 8) :
    (digestGate out i j).eval bits =
      (BitVec.ofNat 8 (V2SHA256TwoBlock.stateDigest (evalState bits out) i).val).getLsbD
        j.val := by
  let wi : Fin 8 := ⟨i.val / 4, by have := i.isLt; omega⟩
  let bj : Fin 32 := ⟨8 * (3 - i.val % 4) + j.val,
    by have := i.isLt; have := j.isLt; omega⟩
  have hb := evalBV_bit bits (outWord out wi) bj
  have hw := evalState_outWord bits out wi
  have hd := stateDigest_bit (evalState bits out) i j
  change (outWord out wi bj).eval bits = _
  rw [← hb]
  rw [← hw]
  exact hd.symm

end GordieHowe.Folding.V2SHA256OutputPacking
