-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAGates
public import GordieHowe.ProofSystem.Folding.V2WalletHash

@[expose] public section

/-!
# Native two-block tagged Merkle parent message

The native builder hashes tag `0x02`, then two 32-byte digests. At 65 bytes,
SHA-256 padding occupies exactly two 64-byte blocks and ends with the
big-endian bit length 520 (`0x0000000000000208`).
-/

namespace GordieHowe.Folding.AggregateNativeSHAParent

open GordieHowe.QROM GordieHowe.SPBCS

def message (left right : Digest 32) : List Byte :=
  (2 : Byte) :: List.ofFn left ++ List.ofFn right

theorem message_length (left right : Digest 32) : (message left right).length = 65 := by
  simp [message]

def padded (left right : Digest 32) : List Byte :=
  message left right ++ [(128 : Byte)] ++ List.replicate 54 (0 : Byte) ++
    ([0,0,0,0,0,0,2,8] : List Byte)

theorem padded_eq_reference (left right : Digest 32) :
    padded left right = V2WalletHash.SHA256.pad (message left right) := by
  simp [padded, V2WalletHash.SHA256.pad, message_length]
  decide

theorem padded_length (left right : Digest 32) : (padded left right).length = 128 := by
  simp [padded, message_length]

def parent (left right : Digest 32) : Digest 32 :=
  V2WalletHash.SHA256.digest (message left right)

theorem parent_eq_reference (left right : Digest 32) :
    parent left right = (V2WalletHash.oracle (kN := 0) (kS := 0)
      (cap := 0) (extra := 0) (.node left right)).digest := by
  rfl

/-- Bit `i` of the little-endian native word reads byte `3-i/8` of the
big-endian SHA word, then bit `i%8` within that byte. This is the index in
`AggregateMerklePath::parent` when it loads its 16 words per block. -/
def wordBitIndex (block : Fin 2) (word : Fin 16) (i : Fin 32) : Fin 1024 :=
  ⟨512 * block.val + 32 * word.val + 8 * (3 - i.val / 8) + i.val % 8,
    by have hb := block.isLt; have hw := word.isLt; have hi := i.isLt; omega⟩

theorem wordBitIndex_byte (block : Fin 2) (word : Fin 16) (i : Fin 32) :
    (wordBitIndex block word i).val / 8 =
      64 * block.val + 4 * word.val + (3 - i.val / 8) := by
  have hi := i.isLt
  simp only [wordBitIndex]
  omega

theorem wordBitIndex_bit (block : Fin 2) (word : Fin 16) (i : Fin 32) :
    (wordBitIndex block word i).val % 8 = i.val % 8 := by
  simp only [wordBitIndex]
  omega

/-- The native output permutation restores the big-endian bytes of each
little-endian 32-bit state word. -/
def digestWord (i : Fin 256) : Fin 8 :=
  ⟨i.val / 32, by have hi := i.isLt; omega⟩

def digestBit (i : Fin 256) : Fin 32 :=
  ⟨8 * (3 - (i.val / 8) % 4) + i.val % 8,
    by have hi := i.isLt; omega⟩

theorem digestBit_byte (i : Fin 256) :
    (digestBit i).val / 8 = 3 - (i.val / 8) % 4 := by
  simp only [digestBit]
  omega

theorem digestBit_low (i : Fin 256) :
    (digestBit i).val % 8 = i.val % 8 := by
  simp only [digestBit]
  omega


end GordieHowe.Folding.AggregateNativeSHAParent
