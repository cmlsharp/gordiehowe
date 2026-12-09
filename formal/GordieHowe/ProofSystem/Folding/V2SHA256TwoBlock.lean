-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256NodeInput
public import GordieHowe.ProofSystem.Folding.V2SHA256CompressTrace
public import GordieHowe.ProofSystem.Folding.V2SHA256FeedforwardGates

@[expose] public section

/-! Exact two-block specialization of the wallet's SHA-256 digest. -/

namespace GordieHowe.Folding.V2SHA256TwoBlock

open V2WalletHash GordieHowe.QROM
open V2SHA256CompressTrace

def stateDigest (s : SHA256.State) : Digest 32 :=
  let words : Vector UInt32 8 := ⟨#[s.a, s.b, s.c, s.d, s.e, s.f, s.g, s.h], rfl⟩
  fun i => ((words.get ⟨i.val / 4, by have := i.isLt; omega⟩ >>>
    (8 * (3-i.val%4)).toUInt32).toUInt8).toFin

private theorem foldl_two {α : Type} {n : Nat} (f : α → Fin n → α)
    (x : α) (h : n = 2) :
    (List.finRange n).foldl f x =
      f (f x (Fin.cast h.symm 0)) (Fin.cast h.symm 1) := by
  cases h
  rfl

theorem digest_two_blocks (msg : List Byte)
    (h : (SHA256.pad msg).toArray.size / 64 = 2) :
    SHA256.digest msg =
      stateDigest (SHA256.compress
        (SHA256.compress SHA256.iv
          (SHA256.wordAt (SHA256.pad msg).toArray (Fin.cast h.symm 0)))
        (SHA256.wordAt (SHA256.pad msg).toArray (Fin.cast h.symm 1))) := by
  unfold SHA256.digest
  dsimp only
  change stateDigest
    ((List.finRange ((SHA256.pad msg).toArray.size / 64)).foldl
      (fun acc b => SHA256.compress acc (SHA256.wordAt (SHA256.pad msg).toArray b))
      SHA256.iv) = _
  rw [foldl_two _ _ h]

def nodeBlock0 (left right : Digest 32) :
    Fin ((SHA256.pad (V2SHA256NodeInput.message left right)).toArray.size / 64) :=
  ⟨0, by rw [V2SHA256NodeInput.padded_blocks]; decide⟩

def nodeBlock1 (left right : Digest 32) :
    Fin ((SHA256.pad (V2SHA256NodeInput.message left right)).toArray.size / 64) :=
  ⟨1, by rw [V2SHA256NodeInput.padded_blocks]; decide⟩

structure NodeTrace (K : Type) [Field K] (left right : Digest 32) where
  first : Trace K SHA256.iv
    (SHA256.wordAt (SHA256.pad (V2SHA256NodeInput.message left right)).toArray
      (nodeBlock0 left right))
  second : Trace K (feedforward SHA256.iv (first.frame 64).1)
    (SHA256.wordAt (SHA256.pad (V2SHA256NodeInput.message left right)).toArray
      (nodeBlock1 left right))

/-- The two-block Merkle circuit has an honest quadratic witness for every
pair of 32-byte child digests. -/
noncomputable def honestNodeTrace (K : Type) [Field K]
    (left right : Digest 32) : NodeTrace K left right := by
  let first : Trace K SHA256.iv
      (SHA256.wordAt (SHA256.pad (V2SHA256NodeInput.message left right)).toArray
        (nodeBlock0 left right)) := honestTrace SHA256.iv _
  exact ⟨first, honestTrace (feedforward SHA256.iv (first.frame 64).1) _⟩

/-- Two linked compression traces compute the digest of the actual V2 Merkle
node role `0x02 || left || right`. -/
theorem NodeTrace.digest_eq {K : Type} [Field K]
    {left right : Digest 32} (t : NodeTrace K left right) :
    (V2WalletHash.oracle (kN := 0) (kS := 0) (cap := 0) (extra := 0)
      (.node left right)).digest =
      stateDigest (feedforward
        (feedforward SHA256.iv (t.first.frame 64).1)
        (t.second.frame 64).1) := by
  rw [V2SHA256NodeInput.oracle_node_digest]
  rw [digest_two_blocks _ (V2SHA256NodeInput.padded_blocks left right)]
  have h0 := t.first.compress_eq
  have h1 := t.second.compress_eq
  change SHA256.compress SHA256.iv
      (SHA256.wordAt (SHA256.pad (V2SHA256NodeInput.message left right)).toArray
        (Fin.cast (V2SHA256NodeInput.padded_blocks left right).symm 0)) =
      feedforward SHA256.iv (t.first.frame 64).1 at h0
  change SHA256.compress (feedforward SHA256.iv (t.first.frame 64).1)
      (SHA256.wordAt (SHA256.pad (V2SHA256NodeInput.message left right)).toArray
        (Fin.cast (V2SHA256NodeInput.padded_blocks left right).symm 1)) =
      feedforward (feedforward SHA256.iv (t.first.frame 64).1)
        (t.second.frame 64).1 at h1
  rw [h0, h1]

end GordieHowe.Folding.V2SHA256TwoBlock
