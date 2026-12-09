-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256FlatDigest

@[expose] public section

/-! Reusable SHA-256 midsates for growing native transcript prefixes. -/

namespace GordieHowe.Folding.V2SHA256Midstate

open V2WalletHash GordieHowe.QROM

def step (p : Array Byte) (s : SHA256.State)
    (b : Fin (p.size / 64)) : SHA256.State :=
  SHA256.compress s (SHA256.wordAt p b)

/-- The native state after `q` complete padded blocks. The same state can be
shared by every later transcript prefix whose first `q` blocks agree. -/
def prefixState (p : Array Byte) (q : ℕ) : SHA256.State :=
  ((List.finRange (p.size / 64)).take q).foldl (step p) SHA256.iv

def continueState (p : Array Byte) (q : ℕ)
    (s : SHA256.State) : SHA256.State :=
  ((List.finRange (p.size / 64)).drop q).foldl (step p) s

theorem fold_split (p : Array Byte) (q : ℕ) :
    (List.finRange (p.size / 64)).foldl (step p) SHA256.iv =
      continueState p q (prefixState p q) := by
  unfold prefixState continueState
  conv_lhs => rw [← List.take_append_drop q (List.finRange (p.size / 64))]
  rw [List.foldl_append]

/-- Native FIPS padding is applied once at close. All already complete
prefix blocks can be reused; only the remaining blocks need compression. -/
theorem digest_from_midstate (msg : List Byte) (q : ℕ) :
    SHA256.digest msg =
      V2SHA256TwoBlock.stateDigest
        (continueState (SHA256.pad msg).toArray q
          (prefixState (SHA256.pad msg).toArray q)) := by
  rw [V2SHA256FlatDigest.native_digest,
    V2SHA256FlatDigest.evalState_symbolicState_native]
  exact congrArg V2SHA256TwoBlock.stateDigest
    (fold_split (SHA256.pad msg).toArray q)

theorem prefixState_succ (p : Array Byte) (q : ℕ)
    (hq : q < p.size / 64) :
    prefixState p (q + 1) =
      step p (prefixState p q) ⟨q, hq⟩ := by
  unfold prefixState
  rw [List.take_succ_eq_append_getElem (by
    simp only [List.length_finRange]; exact hq)]
  simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
  congr 1
  apply Fin.ext
  simp

/-- Two growing transcript prefixes may reuse one committed midstate when
their first `q` complete 64-byte blocks have the same decoded words. -/
theorem prefixState_eq_of_blocks (p p' : Array Byte) (q : ℕ)
    (hp : q ≤ p.size / 64) (hp' : q ≤ p'.size / 64)
    (hwords : ∀ b : Fin q,
      SHA256.wordAt p (Fin.castLE hp b) =
        SHA256.wordAt p' (Fin.castLE hp' b)) :
    prefixState p q = prefixState p' q := by
  induction q with
  | zero => rfl
  | succ q ih =>
    have hq : q < p.size / 64 := by omega
    have hq' : q < p'.size / 64 := by omega
    rw [prefixState_succ p q hq, prefixState_succ p' q hq']
    have hprev : prefixState p q = prefixState p' q := by
      apply ih (by omega) (by omega)
      intro b
      have hb := hwords (Fin.castLE (Nat.le_succ q) b)
      simpa only [Fin.castLE, Fin.val_mk] using hb
    rw [hprev]
    have hlast := hwords (Fin.last q)
    simpa only [step, Fin.castLE, Fin.last] using congrArg
      (SHA256.compress (prefixState p' q)) hlast

theorem finRange_drop_eq (N q : ℕ) (hq : q ≤ N) :
    (List.finRange N).drop q =
      (List.finRange (N - q)).map
        (fun b : Fin (N - q) => (⟨q + b.val, by have := b.isLt; omega⟩ : Fin N)) := by
  apply List.ext_getElem
  · simp [hq]
  · intro i h₁ h₂
    simp only [List.getElem_drop, List.getElem_map, List.getElem_finRange]
    apply Fin.ext
    simp

end GordieHowe.Folding.V2SHA256Midstate
