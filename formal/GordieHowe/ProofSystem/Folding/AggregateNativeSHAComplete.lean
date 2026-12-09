-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHARound

@[expose] public section

/-!
# Two-block native Merkle parent at the word level

The input is exactly `0x02 || left || right` followed by SHA-256's
520-bit-length padding. The two blocks use the native addition tree and
rolling schedule, each proved equivalent to the reference compressor.
-/

namespace GordieHowe.Folding.AggregateNativeSHAComplete

open GordieHowe.QROM GordieHowe.SPBCS
open AggregateNativeSHAParent AggregateNativeSHARound V2WalletHash

def firstWords (left right : Digest 32) : Fin 16 → UInt32 :=
  SHA256.wordAt (SHA256.pad (message left right)).toArray
    ⟨0, by rw [← padded_eq_reference]; simp [padded_length]⟩

def secondWords (left right : Digest 32) : Fin 16 → UInt32 :=
  SHA256.wordAt (SHA256.pad (message left right)).toArray
    ⟨1, by rw [← padded_eq_reference]; simp [padded_length]⟩

def twoBlockState (left right : Digest 32) : SHA256.State :=
  nativeCompress (nativeCompress SHA256.iv (firstWords left right))
    (secondWords left right)

theorem twoBlockState_eq_reference (left right : Digest 32) :
    twoBlockState left right =
      SHA256.compress (SHA256.compress SHA256.iv (firstWords left right))
        (secondWords left right) := by
  simp [twoBlockState, nativeCompress_eq_reference]

def stateDigest (s : SHA256.State) : Digest 32 :=
  let words : Vector UInt32 8 := ⟨#[s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h], rfl⟩
  fun i => ((words.get ⟨i.val / 4, by have hi := i.isLt; omega⟩ >>>
    (8 * (3-i.val%4)).toUInt32).toUInt8).toFin

theorem foldl_finRange_two {α : Type} {n : ℕ} (hn : n = 2)
    (f : α → Fin n → α) (a : α) :
    (List.finRange n).foldl f a =
      f (f a (Fin.cast hn.symm 0)) (Fin.cast hn.symm 1) := by
  subst n
  rfl

theorem digest_state (msg : List Byte) :
    SHA256.digest msg = stateDigest
      ((List.finRange ((SHA256.pad msg).toArray.size / 64)).foldl
        (fun s b => SHA256.compress s (SHA256.wordAt (SHA256.pad msg).toArray b))
        SHA256.iv) := by
  rfl

theorem parent_eq_twoBlock (left right : Digest 32) :
    AggregateNativeSHAParent.parent left right =
      stateDigest (twoBlockState left right) := by
  rw [AggregateNativeSHAParent.parent, digest_state]
  have hsize : (SHA256.pad (message left right)).toArray.size / 64 = 2 := by
    rw [← padded_eq_reference]
    simp [padded_length]
  rw [foldl_finRange_two hsize]
  rw [twoBlockState_eq_reference]
  rfl

end GordieHowe.Folding.AggregateNativeSHAComplete
