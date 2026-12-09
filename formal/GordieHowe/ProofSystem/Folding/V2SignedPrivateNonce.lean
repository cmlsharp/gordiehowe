-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedPrivateOuter
public import GordieHowe.ProofSystem.Folding.V2SignedSurrogate
public import GordieHowe.ProofSystem.Folding.WalletBlockReader

@[expose] public section

/-!
# Physical nonce slots of the compact signed H backend

The compact wire omits 64 bytes for each selected H leaf. The 512 Boolean
cells per leaf reconstruct those bytes at the exact native packet offset.
The H component's nonce array begins 28,496 bytes after its section start.
-/

namespace GordieHowe.Folding.V2SignedPrivateNonce

open GordieHowe.Folding.V2WalletWirePublicLayout
open GordieHowe.Folding.V2SignedSurrogate

abbrev Byte := GordieHowe.QROM.Byte

def nonceStart (c : Controls) : ℕ := c.hStart + 28496

/-- C++ `nonce_bit` advances by 512 after every selected claim, including
claims in preceding lanes. Slot 0 is the constant-one input cell. -/
def nonceCellSlot (precedingClaims : ℕ) (j : ℕ) (bit : Fin 512) : ℕ :=
  1 + 512 * (precedingClaims + j) + bit.val

def packedNonces (hidden : ℕ) (bits : Fin (512 * hidden) → Bool) :
    Fin (64 * hidden) → Byte :=
  fun k => WalletBlockReader.packByte fun b : Fin 8 =>
    bits ⟨8 * k.val + b.val, by
      have hk := k.isLt
      have hb := b.isLt
      omega⟩

theorem packedNonces_bit (hidden : ℕ) (bits : Fin (512 * hidden) → Bool)
    (k : Fin (64 * hidden)) (b : Fin 8) :
    (BitVec.ofFin (w := 8) (packedNonces hidden bits k)).getLsbD b.val =
      bits ⟨8 * k.val + b.val, by
        have hk := k.isLt
        have hb := b.isLt
        omega⟩ := by
  exact WalletBlockReader.read_packByte _ b

/-- Reinsert supplied private nonce bits in the public surrogate packet.
The list length and every byte outside the nonce interval are preserved. -/
def fillNonces (c : Controls) (hidden : ℕ)
    (bits : Fin (512 * hidden) → Bool) (surrogate : List Byte) : List Byte :=
  List.ofFn fun i : Fin surrogate.length =>
    if h : nonceStart c ≤ i.val ∧ i.val < nonceStart c + 64 * hidden then
      packedNonces hidden bits ⟨i.val - nonceStart c, by omega⟩
    else surrogate[i.val]

theorem fillNonces_length (c : Controls) (hidden : ℕ)
    (bits : Fin (512 * hidden) → Bool) (surrogate : List Byte) :
    (fillNonces c hidden bits surrogate).length = surrogate.length := by
  simp [fillNonces]

theorem fillNonces_at (c : Controls) (hidden : ℕ)
    (bits : Fin (512 * hidden) → Bool) (surrogate : List Byte)
    (k : Fin (64 * hidden))
    (hpos : nonceStart c + k.val < surrogate.length) :
    (fillNonces c hidden bits surrogate)[nonceStart c + k.val]'(by
      rw [fillNonces_length]; exact hpos) = packedNonces hidden bits k := by
  have hstart : nonceStart c ≤ nonceStart c + k.val := by omega
  have hend : nonceStart c + k.val < nonceStart c + 64 * hidden := by
    have := k.isLt
    omega
  simp [fillNonces, hstart, hend]

theorem fillNonces_outside (c : Controls) (hidden : ℕ)
    (bits : Fin (512 * hidden) → Bool) (surrogate : List Byte)
    (i : Fin surrogate.length)
    (hout : i.val < nonceStart c ∨ nonceStart c + 64 * hidden ≤ i.val) :
    (fillNonces c hidden bits surrogate)[i.val]'(by
      rw [fillNonces_length]; exact i.isLt) = surrogate[i.val] := by
  have hn : ¬ (nonceStart c ≤ i.val ∧ i.val < nonceStart c + 64 * hidden) := by
    omega
  simp [fillNonces, hn]

theorem fillNonces_bit (c : Controls) (hidden : ℕ)
    (bits : Fin (512 * hidden) → Bool) (surrogate : List Byte)
    (k : Fin (64 * hidden)) (b : Fin 8)
    (hpos : nonceStart c + k.val < surrogate.length) :
    (BitVec.ofFin (w := 8)
      ((fillNonces c hidden bits surrogate)[nonceStart c + k.val]'(by
        rw [fillNonces_length]; exact hpos))).getLsbD b.val =
      bits ⟨8 * k.val + b.val, by
        have hk := k.isLt
        have hb := b.isLt
        omega⟩ := by
  rw [fillNonces_at c hidden bits surrogate k hpos]
  exact packedNonces_bit hidden bits k b

/-- The complete typed H nonce array for `V2SignedFreshCompletion.completeH`:
selected claims receive the newly extracted bits, and the rest retain the
public surrogate's original typed nonce bytes. -/
def nonceVector (hidden : ℕ) (hhidden : hidden ≤ 34)
    (base : Fin (34 * 64) → Byte)
    (bits : Fin (512 * hidden) → Bool) : Fin (34 * 64) → Byte :=
  fun i => if hi : i.val < 64 * hidden then
    packedNonces hidden bits ⟨i.val, hi⟩
  else base i

theorem nonceVector_selected (hidden : ℕ) (hhidden : hidden ≤ 34)
    (base : Fin (34 * 64) → Byte)
    (bits : Fin (512 * hidden) → Bool)
    (j : Fin 34) (hj : j.val < hidden) (k : Fin 64) :
    nonceVector hidden hhidden base bits
      ⟨64 * j.val + k.val, by have := j.isLt; have := k.isLt; omega⟩ =
    packedNonces hidden bits
      ⟨64 * j.val + k.val, by have := hj; have := k.isLt; omega⟩ := by
  simp [nonceVector, show 64 * j.val + k.val < 64 * hidden by
    have := k.isLt
    omega]

theorem nonceVector_unselected (hidden : ℕ) (hhidden : hidden ≤ 34)
    (base : Fin (34 * 64) → Byte)
    (bits : Fin (512 * hidden) → Bool)
    (j : Fin 34) (hj : hidden ≤ j.val) (k : Fin 64) :
    nonceVector hidden hhidden base bits
      ⟨64 * j.val + k.val, by have := j.isLt; have := k.isLt; omega⟩ =
    base ⟨64 * j.val + k.val, by have := j.isLt; have := k.isLt; omega⟩ := by
  simp [nonceVector, show ¬ 64 * j.val + k.val < 64 * hidden by omega]

theorem nonceVector_selected_bit (hidden : ℕ) (hhidden : hidden ≤ 34)
    (base : Fin (34 * 64) → Byte)
    (bits : Fin (512 * hidden) → Bool)
    (j : Fin 34) (hj : j.val < hidden) (k : Fin 64) (b : Fin 8) :
    (BitVec.ofFin (w := 8)
      (nonceVector hidden hhidden base bits
        ⟨64 * j.val + k.val, by have := j.isLt; have := k.isLt; omega⟩)).getLsbD b.val =
    bits ⟨512 * j.val + 8 * k.val + b.val, by
      have := hj
      have := k.isLt
      have := b.isLt
      omega⟩ := by
  rw [nonceVector_selected hidden hhidden base bits j hj k,
    packedNonces_bit]
  congr 1
  apply Fin.ext
  simp only [Fin.val_mk]
  omega

end GordieHowe.Folding.V2SignedPrivateNonce
