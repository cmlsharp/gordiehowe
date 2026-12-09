-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256TwoBlock

@[expose] public section

/-!
# Padded SHA-256 digest as a sequence of checked compression circuits

The message bytes and FIPS padding determine the `wordAt` inputs. Each
block has a complete quadratic round/schedule trace, and consecutive
blocks are linked by the compression feedforward state. This works for
the Merkle roles and for arbitrary typed transcript byte sequences.
-/

namespace GordieHowe.Folding.V2SHA256DigestTrace

open V2WalletHash V2SHA256CompressTrace GordieHowe.SPBCS GordieHowe.QROM

abbrev blockCount (msg : List Byte) : Nat :=
  (SHA256.pad msg).toArray.size / 64

structure Trace (K : Type) [Field K] (msg : List Byte) where
  state : Fin (blockCount msg + 1) → SHA256.State
  initial : state 0 = SHA256.iv
  block : ∀ b : Fin (blockCount msg),
    V2SHA256CompressTrace.Trace K (state b.castSucc)
      (SHA256.wordAt (SHA256.pad msg).toArray b)
  next : ∀ b : Fin (blockCount msg),
    state b.succ = feedforward (state b.castSucc) ((block b).frame 64).1

variable {K : Type} [Field K] {msg : List Byte}

theorem Trace.step (t : Trace K msg) (b : Fin (blockCount msg)) :
    SHA256.compress (t.state b.castSucc)
      (SHA256.wordAt (SHA256.pad msg).toArray b) = t.state b.succ := by
  rw [(t.block b).compress_eq, t.next]

theorem Trace.foldPrefix (t : Trace K msg) (i : Nat)
    (hi : i ≤ blockCount msg) :
    (List.finRange i).foldl
      (fun state (b : Fin i) =>
        SHA256.compress state
          (SHA256.wordAt (SHA256.pad msg).toArray
            ⟨b.val, lt_of_lt_of_le b.isLt hi⟩))
      SHA256.iv = t.state ⟨i, by omega⟩ := by
  induction i with
  | zero => simpa using t.initial.symm
  | succ i ih =>
    have hi' : i ≤ blockCount msg := by omega
    rw [List.finRange_succ_last, List.foldl_append]
    simp only [List.foldl_map, List.foldl_cons, List.foldl_nil]
    change SHA256.compress
      ((List.finRange i).foldl
        (fun state (b : Fin i) =>
          SHA256.compress state
            (SHA256.wordAt (SHA256.pad msg).toArray
              ⟨b.val, lt_of_lt_of_le b.isLt hi'⟩))
        SHA256.iv)
      (SHA256.wordAt (SHA256.pad msg).toArray
        ⟨i, Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi⟩) =
      t.state ⟨i + 1, by omega⟩
    rw [ih hi']
    have hs := t.step (⟨i, Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi⟩ :
      Fin (blockCount msg))
    change SHA256.compress (t.state ⟨i, by omega⟩)
      (SHA256.wordAt (SHA256.pad msg).toArray
        ⟨i, Nat.lt_of_lt_of_le (Nat.lt_succ_self i) hi⟩) =
        t.state ⟨i + 1, by omega⟩ at hs
    exact hs

/-- Any linked quadratic block witnesses force the exact FIPS SHA-256
digest of the original byte list, including padding and big-endian output. -/
theorem Trace.digest_eq (t : Trace K msg) :
    SHA256.digest msg =
      V2SHA256TwoBlock.stateDigest (t.state (Fin.last (blockCount msg))) := by
  unfold SHA256.digest
  dsimp only
  change V2SHA256TwoBlock.stateDigest
    ((List.finRange (blockCount msg)).foldl
      (fun state b => SHA256.compress state
        (SHA256.wordAt (SHA256.pad msg).toArray b)) SHA256.iv) = _
  have h := t.foldPrefix (blockCount msg) (le_refl _)
  simpa only [Fin.last, Fin.mk.injEq] using congrArg V2SHA256TwoBlock.stateDigest h

def nativeStates (msg : List Byte) :
    Fin (blockCount msg + 1) → SHA256.State := fun i =>
  (List.finRange i.val).foldl
    (fun state (b : Fin i.val) => SHA256.compress state
      (SHA256.wordAt (SHA256.pad msg).toArray
        ⟨b.val, lt_of_lt_of_le b.isLt (Nat.le_of_lt_succ i.isLt)⟩))
    SHA256.iv

theorem nativeStates_step (msg : List Byte) (b : Fin (blockCount msg)) :
    nativeStates msg b.succ = SHA256.compress (nativeStates msg b.castSucc)
      (SHA256.wordAt (SHA256.pad msg).toArray b) := by
  simp only [nativeStates, Fin.val_succ, Fin.val_castSucc]
  rw [List.finRange_succ_last, List.foldl_append]
  simp only [List.foldl_map, List.foldl_cons, List.foldl_nil]
  rfl

/-- Every padded byte string has a complete honest digest witness, with one
linked quadratic compression trace for each SHA-256 block. -/
noncomputable def honestTrace (K : Type) [Field K] (msg : List Byte) :
    Trace K msg where
  state := nativeStates msg
  initial := rfl
  block := by
    intro b
    exact V2SHA256CompressTrace.honestTrace
      (nativeStates msg b.castSucc) (SHA256.wordAt (SHA256.pad msg).toArray b)
  next := by
    intro b
    rw [nativeStates_step]
    exact (V2SHA256CompressTrace.honestTrace (K := K)
      (nativeStates msg b.castSucc)
      (SHA256.wordAt (SHA256.pad msg).toArray b)).compress_eq

end GordieHowe.Folding.V2SHA256DigestTrace
