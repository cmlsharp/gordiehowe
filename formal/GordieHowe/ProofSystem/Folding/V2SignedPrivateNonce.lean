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

end GordieHowe.Folding.V2SignedPrivateNonce
