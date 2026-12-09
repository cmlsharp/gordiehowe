-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SHA256Continuation
public import GordieHowe.ProofSystem.Folding.V2WalletCryptoPacket

@[expose] public section

/-! Fixed-shape SHA midstate continuation followed by the native wallet cSHAKE. -/

namespace GordieHowe.Folding.V2WalletCryptoIncremental

open GordieHowe.QROM V2WalletHash V2SHA256GateCore
open scoped Classical

abbrev ShaCell (n : ℕ) :=
  Option (V2FiniteGateDAG.Cell (V2SHA256Continuation.roots n))
abbrev XofCell (m : ℕ) :=
  Option (V2FiniteGateDAG.Cell (V2CSHAKEFixed.roots m))
abbrev SeedCell := Fin 32 × Fin 8
abbrev Cell (n m : ℕ) := (ShaCell n ⊕ XofCell m) ⊕ SeedCell

def shaCell {n m : ℕ} (z : ShaCell n) : Cell n m := .inl (.inl z)
def xofCell {n m : ℕ} (z : XofCell m) : Cell n m := .inl (.inr z)
def seedCell {n m : ℕ} (z : SeedCell) : Cell n m := .inr z

noncomputable def shaSourceCell {n m : ℕ} (z : V2SHA256Continuation.Source n) : Cell n m :=
  shaCell (V2FiniteGateDAG.embed (V2SHA256Continuation.roots n) (.input z))

noncomputable def shaDigestCell {n m : ℕ} (i : Fin 32) (j : Fin 8) : Cell n m :=
  shaCell (V2FiniteGateDAG.embed (V2SHA256Continuation.roots n)
    (V2SHA256Continuation.outputGate n i j))

noncomputable def xofSourceCell {n m : ℕ} (z : V2CSHAKEFixed.Source) : Cell n m :=
  xofCell (V2FiniteGateDAG.embed (V2CSHAKEFixed.roots m) (.input z))

noncomputable def xofOutputCell {n m : ℕ} (i : Fin m) (j : Fin 8) : Cell n m :=
  xofCell (V2FiniteGateDAG.embed (V2CSHAKEFixed.roots m)
    (V2CSHAKEFixed.outputGate i j))

noncomputable def keyLink (K : Type) [Field K] (n m : ℕ) :
    QuadraticSystem K (Cell n m) where
  Eq := Fin 32 × Fin 8
  polynomial z := MvPolynomial.X (xofSourceCell (⟨z.1.val, by omega⟩, z.2)) -
    MvPolynomial.X (shaDigestCell z.1 z.2)
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

noncomputable def seedLink (K : Type) [Field K] (n m : ℕ) :
    QuadraticSystem K (Cell n m) where
  Eq := Fin 32 × Fin 8
  polynomial z := MvPolynomial.X (xofSourceCell (⟨32 + z.1.val, by omega⟩, z.2)) -
    MvPolynomial.X (seedCell z)
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

/-- The shape depends only on public block count `n` and requested XOF bytes `m`.
All SHA midstate, suffix block, and seed bits remain private source cells. -/
noncomputable def circuit (K : Type) [Field K] (n m : ℕ) :
    QuadraticSystem K (Cell n m) :=
  (((V2SHA256Continuation.circuit K n).rename shaCell).and
    ((V2CSHAKEFixed.circuit K m).rename xofCell)).and
    (keyLink K n m) |>.and (seedLink K n m)

theorem parts {K : Type} [Field K] (n m : ℕ) (a : Cell n m → K)
    (h : (circuit K n m).Holds a) :
    (((V2SHA256Continuation.circuit K n).Holds (a ∘ shaCell) ∧
      (V2CSHAKEFixed.circuit K m).Holds (a ∘ xofCell)) ∧
      (keyLink K n m).Holds a) ∧
      (seedLink K n m).Holds a := by
  simpa only [circuit, QuadraticSystem.holds_and,
    QuadraticSystem.holds_rename] using h

theorem source_bit_count (n : ℕ) :
    Fintype.card (V2SHA256Continuation.Source n) +
      Fintype.card V2CSHAKEFixed.Source + Fintype.card SeedCell =
        1024 + 512 * n := by
  rw [V2SHA256Continuation.source_bit_count, V2CSHAKEFixed.source_bit_count]
  simp [SeedCell]
  omega

def nativeShaBits (msg : List Byte) (q : ℕ) :
    V2SHA256Continuation.Source ((SHA256.pad msg).toArray.size / 64 - q) → Bool
  | .inl (w, j) =>
      (V2SHA256RoundGates.stateWord
        (V2SHA256Midstate.prefixState (SHA256.pad msg).toArray q) w).toBitVec.getLsbD j.val
  | .inr (b, off, j) =>
      (BitVec.ofNat 8
        ((SHA256.pad msg).toArray[64 * (q + b.val) + off.val]'(by
          have := b.isLt; have := off.isLt; omega)).val).getLsbD j.val

noncomputable def honest {K : Type} [Field K]
    (msg : List Byte) (seed : FiatShamirSalt 32) (q m : ℕ) :
    Cell ((SHA256.pad msg).toArray.size / 64 - q) m → K
  | .inl (.inl z) =>
      V2FiniteGateDAG.honest
        (V2SHA256Continuation.roots ((SHA256.pad msg).toArray.size / 64 - q))
        (nativeShaBits msg q) z
  | .inl (.inr z) =>
      V2FiniteGateDAG.honest (V2CSHAKEFixed.roots m)
        (V2CSHAKEFixed.walletSourceBits (SHA256.digest msg) seed) z
  | .inr z =>
      boolVal ((BitVec.ofNat 8 (seed z.1).val).getLsbD z.2.val)

theorem honest_holds {K : Type} [Field K]
    (msg : List Byte) (seed : FiatShamirSalt 32) (q m : ℕ)
    (hq : q ≤ (SHA256.pad msg).toArray.size / 64) :
    (circuit K ((SHA256.pad msg).toArray.size / 64 - q) m).Holds
      (honest msg seed q m) := by
  let n := (SHA256.pad msg).toArray.size / 64 - q
  have hs : (V2SHA256Continuation.circuit K n).Holds
      (honest msg seed q m ∘ shaCell) :=
    V2SHA256Continuation.honest_holds n (nativeShaBits msg q)
  have hx : (V2CSHAKEFixed.circuit K m).Holds
      (honest msg seed q m ∘ xofCell) :=
    V2CSHAKEFixed.wallet_honest_holds m (SHA256.digest msg) seed
  have hk : (keyLink K n m).Holds (honest msg seed q m) := by
    intro ⟨i, j⟩
    simp only [keyLink, MvPolynomial.eval_sub, MvPolynomial.eval_X]
    apply sub_eq_zero.mpr
    have hleft : honest (K := K) msg seed q m
        (xofSourceCell (⟨i.val, by omega⟩, j)) =
        boolVal ((BitVec.ofNat 8 (SHA256.digest msg i).val).getLsbD j.val) := by
      simp only [xofSourceCell, xofCell, honest]
      rw [V2FiniteGateDAG.honest_embed _ _ _
        (V2FiniteGateDAG.input_mem _ _)]
      simp only [V2SHA256GateCore.honest, Gate.eval]
      rw [V2WalletCryptoPacket.walletSourceBits_key]
    have hright := V2SHA256Continuation.sound_native_digest_of_byte_bits
      msg q hq (honest (K := K) msg seed q m ∘ shaCell) hs
      (by
        intro w t
        simp [inputBits, Function.comp_apply, shaCell, honest,
          V2FiniteGateDAG.embed, V2FiniteGateDAG.honest,
          V2FiniteGateDAG.input_mem, V2SHA256GateCore.honest,
          Gate.eval, nativeShaBits, boolVal])
      (by
        intro b off t
        simp [inputBits, Function.comp_apply, shaCell, honest,
          V2FiniteGateDAG.embed, V2FiniteGateDAG.honest,
          V2FiniteGateDAG.input_mem, V2SHA256GateCore.honest,
          Gate.eval, nativeShaBits, boolVal]) i j
    exact hleft.trans hright.symm
  have ht : (seedLink K n m).Holds (honest msg seed q m) := by
    intro ⟨i, j⟩
    simp only [seedLink, MvPolynomial.eval_sub, MvPolynomial.eval_X]
    apply sub_eq_zero.mpr
    have hleft : honest (K := K) msg seed q m
        (xofSourceCell (⟨32 + i.val, by omega⟩, j)) =
        boolVal ((BitVec.ofNat 8 (seed i).val).getLsbD j.val) := by
      simp only [xofSourceCell, xofCell, honest]
      rw [V2FiniteGateDAG.honest_embed _ _ _
        (V2FiniteGateDAG.input_mem _ _)]
      simp only [V2SHA256GateCore.honest, Gate.eval]
      rw [V2WalletCryptoPacket.walletSourceBits_salt]
    exact hleft
  simpa only [circuit, QuadraticSystem.holds_and,
    QuadraticSystem.holds_rename] using
    (show (((V2SHA256Continuation.circuit K n).Holds
      (honest msg seed q m ∘ shaCell) ∧
      (V2CSHAKEFixed.circuit K m).Holds (honest msg seed q m ∘ xofCell)) ∧
      (keyLink K n m).Holds (honest msg seed q m)) ∧
      (seedLink K n m).Holds (honest msg seed q m) from
        ⟨⟨⟨hs, hx⟩, hk⟩, ht⟩)

theorem sound_bit {K : Type} [Field K]
    (msg : List Byte) (seed : FiatShamirSalt 32) (q m : ℕ)
    (hq : q ≤ (SHA256.pad msg).toArray.size / 64)
    (a : Cell ((SHA256.pad msg).toArray.size / 64 - q) m → K)
    (h : (circuit K ((SHA256.pad msg).toArray.size / 64 - q) m).Holds a)
    (hmid : ∀ w : Fin 8, ∀ j : Fin 32,
      inputBits ((a ∘ shaCell) ∘ V2FiniteGateDAG.embed
        (V2SHA256Continuation.roots ((SHA256.pad msg).toArray.size / 64 - q)))
        (.inl (w, j)) =
      (V2SHA256RoundGates.stateWord
        (V2SHA256Midstate.prefixState (SHA256.pad msg).toArray q) w).toBitVec.getLsbD j.val)
    (hbytes : ∀ b : Fin ((SHA256.pad msg).toArray.size / 64 - q),
      ∀ off : Fin 64, ∀ j : Fin 8,
      inputBits ((a ∘ shaCell) ∘ V2FiniteGateDAG.embed
        (V2SHA256Continuation.roots ((SHA256.pad msg).toArray.size / 64 - q)))
        (.inr (b, off, j)) =
      (BitVec.ofNat 8
        ((SHA256.pad msg).toArray[64 * (q + b.val) + off.val]'(by
          have := b.isLt; have := off.isLt; omega)).val).getLsbD j.val)
    (hseed : ∀ z : SeedCell,
      a (seedCell z) =
        boolVal ((BitVec.ofNat 8 (seed z.1).val).getLsbD z.2.val))
    (i : Fin m) (j : Fin 8) :
    a (xofOutputCell i j) =
      boolVal ((BitVec.ofNat 8
        (fsXof (m := m) (SHA256.digest msg) seed i).val).getLsbD j.val) := by
  let n := (SHA256.pad msg).toArray.size / 64 - q
  have hp := parts n m a h
  have hkey (k : Fin 32) (t : Fin 8) :
      a (xofSourceCell (⟨k.val, by omega⟩, t)) =
        boolVal ((BitVec.ofNat 8 (SHA256.digest msg k).val).getLsbD t.val) := by
    have hk := hp.1.2 (k, t)
    simp only [keyLink, MvPolynomial.eval_sub, MvPolynomial.eval_X] at hk
    exact (sub_eq_zero.mp hk).trans
      (V2SHA256Continuation.sound_native_digest_of_byte_bits msg q hq
        (a ∘ shaCell) hp.1.1.1 hmid hbytes k t)
  have hsalt (k : Fin 32) (t : Fin 8) :
      a (xofSourceCell (⟨32 + k.val, by omega⟩, t)) =
        boolVal ((BitVec.ofNat 8 (seed k).val).getLsbD t.val) := by
    have hk := hp.2 (k, t)
    simp only [seedLink, MvPolynomial.eval_sub, MvPolynomial.eval_X] at hk
    exact (sub_eq_zero.mp hk).trans (hseed (k, t))
  have hsource :
      inputBits ((a ∘ xofCell) ∘ V2FiniteGateDAG.embed (V2CSHAKEFixed.roots m)) =
        V2CSHAKEFixed.walletSourceBits (SHA256.digest msg) seed := by
    funext z
    obtain ⟨k, t⟩ := z
    change decide (a (xofSourceCell (k, t)) = 1) = _
    by_cases hk : k.val < 32
    · let v : Fin 32 := ⟨k.val, hk⟩
      have heq : (⟨v.val, by omega⟩ : Fin 64) = k := Fin.ext rfl
      rw [← heq, hkey v t, V2WalletCryptoPacket.walletSourceBits_key]
      cases (BitVec.ofNat 8 (SHA256.digest msg v).val).getLsbD t.val <;>
        simp [boolVal]
    · let v : Fin 32 := ⟨k.val - 32, by have := k.isLt; omega⟩
      have heq : (⟨32 + v.val, by omega⟩ : Fin 64) = k := Fin.ext (by
        dsimp [v]; omega)
      rw [← heq, hsalt v t, V2WalletCryptoPacket.walletSourceBits_salt]
      cases (BitVec.ofNat 8 (seed v).val).getLsbD t.val <;>
        simp [boolVal]
  exact V2CSHAKEAbsorb.sound_fsXof (SHA256.digest msg) seed
    (a ∘ xofCell) hp.1.1.2 hsource i j

/-- Shape-indexed form for a public number of continuation blocks. -/
theorem sound_bit_shape {K : Type} [Field K]
    (msg : List Byte) (seed : FiatShamirSalt 32) (q m n : ℕ)
    (hn : n = (SHA256.pad msg).toArray.size / 64 - q)
    (hq : q ≤ (SHA256.pad msg).toArray.size / 64)
    (a : Cell n m → K)
    (h : (circuit K n m).Holds a)
    (hmid : ∀ w : Fin 8, ∀ j : Fin 32,
      inputBits ((a ∘ shaCell) ∘ V2FiniteGateDAG.embed
        (V2SHA256Continuation.roots n)) (.inl (w, j)) =
      (V2SHA256RoundGates.stateWord
        (V2SHA256Midstate.prefixState (SHA256.pad msg).toArray q) w).toBitVec.getLsbD j.val)
    (hbytes : ∀ b : Fin n, ∀ off : Fin 64, ∀ j : Fin 8,
      inputBits ((a ∘ shaCell) ∘ V2FiniteGateDAG.embed
        (V2SHA256Continuation.roots n)) (.inr (b, off, j)) =
      (BitVec.ofNat 8
        ((SHA256.pad msg).toArray[64 * (q + b.val) + off.val]'(by
          have := b.isLt; have := off.isLt; omega)).val).getLsbD j.val)
    (hseed : ∀ z : SeedCell,
      a (seedCell z) =
        boolVal ((BitVec.ofNat 8 (seed z.1).val).getLsbD z.2.val))
    (i : Fin m) (j : Fin 8) :
    a (xofOutputCell i j) =
      boolVal ((BitVec.ofNat 8
        (fsXof (m := m) (SHA256.digest msg) seed i).val).getLsbD j.val) := by
  subst n
  exact sound_bit msg seed q m hq a h hmid hbytes hseed i j

end GordieHowe.Folding.V2WalletCryptoIncremental
