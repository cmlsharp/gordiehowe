-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAComplete
public import GordieHowe.ProofSystem.Folding.V2SHA256BytePacking

@[expose] public section

/-!
# The native parent builder's 1024-bit input buffer

The C++ builder initializes two zero-filled blocks, writes the role tag,
two digest payloads, the SHA-256 delimiter, and finally the 520-bit length.
-/

namespace GordieHowe.Folding.AggregateNativeSHABuffer

open GordieHowe.QROM GordieHowe.SPBCS
open AggregateNativeSHAParent

def paddedByte (left right : Digest 32) (i : Fin 128) : Byte :=
  (padded left right)[i.val]'(by rw [padded_length]; exact i.isLt)

theorem byte_tag (left right : Digest 32) : paddedByte left right 0 = 2 := by
  simp [paddedByte, padded, message]

def cppBytes (left right : Digest 32) : List Byte :=
  [2] ++ List.ofFn left ++ List.ofFn right ++ [128] ++
    List.replicate 54 0 ++ [0,0,0,0,0,0,2,8]

theorem cppBytes_eq_padded (left right : Digest 32) :
    cppBytes left right = padded left right := by
  simp [cppBytes, padded, message, List.append_assoc]

/-- `msg` is zero-initialized before the byte writes. Each native bit is the
little-endian bit of the corresponding final buffer byte. -/
def cppBit (left right : Digest 32) (i : Fin 1024) : Bool :=
  ((cppBytes left right)[i.val / 8]'(by
    rw [cppBytes_eq_padded, padded_length]
    have hi := i.isLt
    omega)).val.testBit (i.val % 8)

theorem cppBit_eq_padded (left right : Digest 32) (i : Fin 1024) :
    cppBit left right i =
      (paddedByte left right ⟨i.val / 8, by have hi := i.isLt; omega⟩).val.testBit
        (i.val % 8) := by
  simp [cppBit, paddedByte, cppBytes_eq_padded]

theorem cppBit_eq_referenceByte (left right : Digest 32) (i : Fin 1024) :
    cppBit left right i =
      (BitVec.ofNat 8
        ((V2WalletHash.SHA256.pad (message left right)).toArray[i.val / 8]'(by
          have hi := i.isLt
          rw [← padded_eq_reference]
          simp [padded_length]
          omega)).val).getLsbD (i.val % 8) := by
  have hp : cppBytes left right = V2WalletHash.SHA256.pad (message left right) :=
    (cppBytes_eq_padded left right).trans (padded_eq_reference left right)
  simp only [cppBit, hp, List.getElem_toArray]
  rw [BitVec.getLsbD_ofNat]
  have hi : i.val % 8 < 8 := Nat.mod_lt _ (by decide)
  simp [hi]

theorem cppBit_wordByte (left right : Digest 32)
    (block : Fin 2) (word : Fin 16) (q : Fin 32) :
    cppBit left right (wordBitIndex block word q) =
      (BitVec.ofNat 8
        (V2SHA256BytePacking.byteAt
          (V2WalletHash.SHA256.pad (message left right)).toArray
          (Fin.cast (by
            have h : (V2WalletHash.SHA256.pad (message left right)).toArray.size / 64 = 2 := by
              rw [← padded_eq_reference]
              simp [padded_length]
            exact h.symm) block)
          word ⟨3 - q.val / 8, by have hq := q.isLt; omega⟩).val).getLsbD
            (q.val % 8) := by
  rw [cppBit_eq_referenceByte]
  simp only [wordBitIndex_byte, wordBitIndex_bit]
  rfl

theorem byteAt_wordBit (p : Array Byte) (block : Fin (p.size / 64))
    (word : Fin 16) (q : Fin 32) :
    (BitVec.ofNat 8
      (V2SHA256BytePacking.byteAt p block word
        ⟨3 - q.val / 8, by have hq := q.isLt; omega⟩).val).getLsbD
          (q.val % 8) =
      (V2WalletHash.SHA256.wordAt p block word).toBitVec.getLsbD q.val := by
  rw [V2SHA256BytePacking.wordAt_append]
  simp only [BitVec.getLsbD_append]
  fin_cases q <;> simp

theorem cppBit_wordAt (left right : Digest 32)
    (block : Fin 2) (word : Fin 16) (q : Fin 32) :
    cppBit left right (wordBitIndex block word q) =
      (V2WalletHash.SHA256.wordAt
        (V2WalletHash.SHA256.pad (message left right)).toArray
        (Fin.cast (by
          have h : (V2WalletHash.SHA256.pad (message left right)).toArray.size / 64 = 2 := by
            rw [← padded_eq_reference]
            simp [padded_length]
          exact h.symm) block) word).toBitVec.getLsbD q.val := by
  rw [cppBit_wordByte]
  exact byteAt_wordBit _ _ _ _

theorem byte_delimiter (left right : Digest 32) :
    paddedByte left right ⟨65, by omega⟩ = 128 := by
  simp [paddedByte, padded, message]

theorem byte_length_hi (left right : Digest 32) :
    paddedByte left right ⟨126, by omega⟩ = 2 ∧
    paddedByte left right ⟨127, by omega⟩ = 8 := by
  simp [paddedByte, padded, message]

end GordieHowe.Folding.AggregateNativeSHABuffer
