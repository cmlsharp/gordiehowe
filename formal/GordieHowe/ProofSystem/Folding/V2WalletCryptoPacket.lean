-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2CSHAKEAbsorb
public import GordieHowe.ProofSystem.Folding.V2SHA256FlatDigest
public import GordieHowe.ProofSystem.Folding.V2SHA256FlatNode
public import GordieHowe.ProofSystem.Folding.V2WalletWireNativeTranscript

@[expose] public section

/-! Finite packet-level cryptographic transcript constraints. -/

namespace GordieHowe.Folding.V2WalletCryptoPacket

open GordieHowe.QROM
open V2WalletHash V2WalletWireNativeTranscript
open V2SHA256GateCore
open scoped Classical

theorem walletSourceBits_key (key : Digest 32) (salt : FiatShamirSalt 32)
    (i : Fin 32) (j : Fin 8) :
    V2CSHAKEFixed.walletSourceBits key salt (⟨i.val, by omega⟩, j) =
      (BitVec.ofNat 8 (key i).val).getLsbD j.val := by
  simp only [V2CSHAKEFixed.walletSourceBits]
  simp only [V2WalletHash.payload, List.getElem_append,
    V2WalletHash.customization_length, Nat.add_sub_cancel_left,
    List.getElem_map, List.getElem_ofFn]
  simp

theorem walletSourceBits_salt (key : Digest 32) (salt : FiatShamirSalt 32)
    (i : Fin 32) (j : Fin 8) :
    V2CSHAKEFixed.walletSourceBits key salt (⟨32 + i.val, by omega⟩, j) =
      (BitVec.ofNat 8 (salt i).val).getLsbD j.val := by
  simp only [V2CSHAKEFixed.walletSourceBits]
  simp only [V2WalletHash.payload, List.getElem_append,
    V2WalletHash.customization_length, Nat.add_sub_cancel_left,
    List.getElem_map, List.getElem_ofFn]
  simp

abbrev Padded (before : List Byte) := (SHA256.pad before).toArray
abbrev ShaCell (before : List Byte) :=
  V2SHA256FlatDigest.LinkedCell (Padded before)
abbrev XofCell (m : ℕ) := Option (V2FiniteGateDAG.Cell (V2CSHAKEFixed.roots m))
abbrev SeedCell := Fin 32 × Fin 8
abbrev PacketCell (m : ℕ) (before : List Byte) := (ShaCell before ⊕ XofCell m) ⊕ SeedCell

def shaCell {m : ℕ} {before : List Byte} (z : ShaCell before) : PacketCell m before :=
  .inl (.inl z)

def xofCell {m : ℕ} {before : List Byte} (z : XofCell m) : PacketCell m before :=
  .inl (.inr z)

def seedCell {m : ℕ} {before : List Byte} (z : SeedCell) : PacketCell m before :=
  .inr z

noncomputable def shaDigestCell (m : ℕ) (before : List Byte) (i : Fin 32) (j : Fin 8) :
    PacketCell m before :=
  shaCell (.inr (V2SHA256FlatDigest.gateCell (Padded before)
    (V2SHA256OutputPacking.digestGate
      (V2SHA256FlatDigest.symbolicState (Padded before)) i j)))

noncomputable def xofInputCell {m : ℕ} {before : List Byte} (z : V2CSHAKEFixed.Source) :
    PacketCell m before :=
  xofCell (V2FiniteGateDAG.embed (V2CSHAKEFixed.roots m) (.input z))

noncomputable def keyLink (K : Type) [Field K] (m : ℕ) (before : List Byte) :
    QuadraticSystem K (PacketCell m before) where
  Eq := Fin 32 × Fin 8
  polynomial z := MvPolynomial.X (xofInputCell (⟨z.1.val, by omega⟩, z.2)) -
    MvPolynomial.X (shaDigestCell m before z.1 z.2)
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

noncomputable def seedLink (K : Type) [Field K] (m : ℕ) (before : List Byte) :
    QuadraticSystem K (PacketCell m before) where
  Eq := Fin 32 × Fin 8
  polynomial z := MvPolynomial.X (xofInputCell (⟨32 + z.1.val, by omega⟩, z.2)) -
    MvPolynomial.X (seedCell z)
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

noncomputable def seedPublic (K : Type) [Field K] (m : ℕ) (before : List Byte)
    (seed : FiatShamirSalt 32) : QuadraticSystem K (PacketCell m before) where
  Eq := SeedCell
  polynomial z := MvPolynomial.X (seedCell z) -
    MvPolynomial.C (boolVal ((BitVec.ofNat 8 (seed z.1).val).getLsbD z.2.val))
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

/-- One finite quadratic system ties SHA-256 digest cells to the cSHAKE
key cells and the public packet seed to the cSHAKE salt cells. -/
noncomputable def closeCircuit (K : Type) [Field K]
    (m : ℕ) (before : List Byte) (seed : FiatShamirSalt 32) :
    QuadraticSystem K (PacketCell m before) :=
  (((V2SHA256FlatDigest.linkedCircuit K (Padded before)).rename shaCell).and
    ((V2CSHAKEFixed.circuit K m).rename xofCell)).and
    (keyLink K m before) |>.and (seedLink K m before) |>.and (seedPublic K m before seed)

theorem closeCircuit_parts {K : Type} [Field K]
    (m : ℕ) (before : List Byte) (seed : FiatShamirSalt 32)
    (a : PacketCell m before → K)
    (h : (closeCircuit K m before seed).Holds a) :
    ((((V2SHA256FlatDigest.linkedCircuit K (Padded before)).Holds (a ∘ shaCell) ∧
      (V2CSHAKEFixed.circuit K m).Holds (a ∘ xofCell)) ∧
      (keyLink K m before).Holds a) ∧
      (seedLink K m before).Holds a) ∧ (seedPublic K m before seed).Holds a := by
  simpa only [closeCircuit, QuadraticSystem.holds_and,
    QuadraticSystem.holds_rename] using h

noncomputable def honest {K : Type} [Field K]
    (m : ℕ) (before : List Byte) (seed : FiatShamirSalt 32) : PacketCell m before → K
  | .inl (.inl z) => V2SHA256FlatDigest.linkedHonest (Padded before)
      (V2SHA256FlatDigest.nativeBits (Padded before)) z
  | .inl (.inr z) => V2FiniteGateDAG.honest (V2CSHAKEFixed.roots m)
      (V2CSHAKEFixed.walletSourceBits (SHA256.digest before) seed) z
  | .inr z => boolVal ((BitVec.ofNat 8 (seed z.1).val).getLsbD z.2.val)

theorem honest_sha {K : Type} [Field K]
    (m : ℕ) (before : List Byte) (seed : FiatShamirSalt 32) :
    (V2SHA256FlatDigest.linkedCircuit K (Padded before)).Holds
      (honest m before seed ∘ shaCell) := by
  exact V2SHA256FlatDigest.linkedCircuit_honest (Padded before) _

theorem honest_xof {K : Type} [Field K]
    (m : ℕ) (before : List Byte) (seed : FiatShamirSalt 32) :
    (V2CSHAKEFixed.circuit K m).Holds (honest m before seed ∘ xofCell) := by
  exact V2CSHAKEFixed.wallet_honest_holds m (SHA256.digest before) seed

theorem honest_keyLink {K : Type} [Field K]
    (m : ℕ) (before : List Byte) (seed : FiatShamirSalt 32) :
    (keyLink K m before).Holds (honest m before seed) := by
  intro ⟨i, j⟩
  simp only [keyLink, MvPolynomial.eval_sub, MvPolynomial.eval_X]
  apply sub_eq_zero.mpr
  have hx : honest (K := K) m before seed
      (xofInputCell (⟨i.val, by omega⟩, j)) =
      boolVal (V2CSHAKEFixed.walletSourceBits (SHA256.digest before) seed
        (⟨i.val, by omega⟩, j)) := by
    simp only [xofInputCell, xofCell, honest]
    rw [V2FiniteGateDAG.honest_embed _ _ _
      (V2FiniteGateDAG.input_mem _ _)]
    rfl
  have hs := V2SHA256FlatDigest.linkedCircuit_sound_native_digest_bit
    (K := K) before
    (V2SHA256FlatDigest.linkedHonest (Padded before)
      (V2SHA256FlatDigest.nativeBits (Padded before)))
    (V2SHA256FlatDigest.linkedCircuit_honest (Padded before) _)
    (by intro z; rfl) i j
  rw [walletSourceBits_key] at hx
  simpa only [shaDigestCell, shaCell, honest] using hx.trans hs.symm

theorem honest_seedLink {K : Type} [Field K]
    (m : ℕ) (before : List Byte) (seed : FiatShamirSalt 32) :
    (seedLink K m before).Holds (honest m before seed) := by
  intro ⟨i, j⟩
  simp only [seedLink, MvPolynomial.eval_sub, MvPolynomial.eval_X]
  apply sub_eq_zero.mpr
  have hx : honest (K := K) m before seed
      (xofInputCell (⟨32 + i.val, by omega⟩, j)) =
      boolVal (V2CSHAKEFixed.walletSourceBits (SHA256.digest before) seed
        (⟨32 + i.val, by omega⟩, j)) := by
    simp only [xofInputCell, xofCell, honest]
    rw [V2FiniteGateDAG.honest_embed _ _ _
      (V2FiniteGateDAG.input_mem _ _)]
    rfl
  rw [walletSourceBits_salt] at hx
  simpa only [seedCell, honest] using hx

theorem honest_seedPublic {K : Type} [Field K]
    (m : ℕ) (before : List Byte) (seed : FiatShamirSalt 32) :
    (seedPublic K m before seed).Holds (honest m before seed) := by
  intro z
  simp [seedPublic, honest, seedCell]

theorem honest_holds {K : Type} [Field K]
    (m : ℕ) (before : List Byte) (seed : FiatShamirSalt 32) :
    (closeCircuit K m before seed).Holds (honest m before seed) := by
  simp only [closeCircuit, QuadraticSystem.holds_and,
    QuadraticSystem.holds_rename]
  exact ⟨⟨⟨⟨honest_sha m before seed, honest_xof m before seed⟩,
    honest_keyLink m before seed⟩, honest_seedLink m before seed⟩,
    honest_seedPublic m before seed⟩

theorem closeCircuit_key_bit {K : Type} [Field K]
    (m : ℕ) (before : List Byte) (seed : FiatShamirSalt 32)
    (a : PacketCell m before → K)
    (h : (closeCircuit K m before seed).Holds a)
    (hsource : ∀ z : V2SHA256FlatDigest.ByteCell (Padded before),
      a (shaCell (.inl z)) =
        boolVal (V2SHA256FlatDigest.nativeBits (Padded before) z))
    (i : Fin 32) (j : Fin 8) :
    a (xofInputCell (⟨i.val, by omega⟩, j)) =
      boolVal ((BitVec.ofNat 8 (SHA256.digest before i).val).getLsbD j.val) := by
  have hp := closeCircuit_parts m before seed a h
  have hk := hp.1.1.2 (i, j)
  simp only [keyLink, MvPolynomial.eval_sub, MvPolynomial.eval_X] at hk
  have heq : a (xofInputCell (⟨i.val, by omega⟩, j)) =
      a (shaDigestCell m before i j) := sub_eq_zero.mp hk
  have hs := V2SHA256FlatDigest.linkedCircuit_sound_native_digest_bit
    before (a ∘ shaCell) hp.1.1.1.1 hsource i j
  exact heq.trans hs

theorem closeCircuit_seed_bit {K : Type} [Field K]
    (m : ℕ) (before : List Byte) (seed : FiatShamirSalt 32)
    (a : PacketCell m before → K)
    (h : (closeCircuit K m before seed).Holds a)
    (i : Fin 32) (j : Fin 8) :
    a (xofInputCell (⟨32 + i.val, by omega⟩, j)) =
      boolVal ((BitVec.ofNat 8 (seed i).val).getLsbD j.val) := by
  have hp := closeCircuit_parts m before seed a h
  have hs := hp.1.2 (i, j)
  have hb := hp.2 (i, j)
  simp only [seedLink, MvPolynomial.eval_sub, MvPolynomial.eval_X] at hs
  simp only [seedPublic, MvPolynomial.eval_sub,
    MvPolynomial.eval_X, MvPolynomial.eval_C] at hb
  exact (sub_eq_zero.mp hs).trans (sub_eq_zero.mp hb)

theorem closeCircuit_xof_source {K : Type} [Field K]
    (m : ℕ) (before : List Byte) (seed : FiatShamirSalt 32)
    (a : PacketCell m before → K)
    (h : (closeCircuit K m before seed).Holds a)
    (hsource : ∀ z : V2SHA256FlatDigest.ByteCell (Padded before),
      a (shaCell (.inl z)) =
        boolVal (V2SHA256FlatDigest.nativeBits (Padded before) z)) :
    inputBits ((a ∘ xofCell) ∘ V2FiniteGateDAG.embed (V2CSHAKEFixed.roots m)) =
      V2CSHAKEFixed.walletSourceBits (SHA256.digest before) seed := by
  funext z
  obtain ⟨i, j⟩ := z
  change decide (a (xofInputCell (i, j)) = 1) =
    V2CSHAKEFixed.walletSourceBits (SHA256.digest before) seed (i, j)
  by_cases hi : i.val < 32
  · let k : Fin 32 := ⟨i.val, hi⟩
    have hindex : (⟨k.val, by omega⟩ : Fin 64) = i := Fin.ext rfl
    have hk := closeCircuit_key_bit m before seed a h hsource k j
    have hb := walletSourceBits_key (SHA256.digest before) seed k j
    rw [hindex, ← hb] at hk
    rw [hk]
    cases V2CSHAKEFixed.walletSourceBits (SHA256.digest before) seed (i, j) <;>
      simp [boolVal]
  · let k : Fin 32 := ⟨i.val - 32, by have := i.isLt; omega⟩
    have hindex : (⟨32 + k.val, by omega⟩ : Fin 64) = i := Fin.ext (by
      dsimp [k]; omega)
    have hk := closeCircuit_seed_bit m before seed a h k j
    have hb := walletSourceBits_salt (SHA256.digest before) seed k j
    have hval := congrArg
      (fun t : Fin 64 => V2CSHAKEFixed.walletSourceBits
        (SHA256.digest before) seed (t, j)) hindex
    rw [← hb] at hk
    rw [hval] at hk
    rw [hindex] at hk
    rw [hk]
    cases V2CSHAKEFixed.walletSourceBits (SHA256.digest before) seed (i, j) <;>
      simp [boolVal]

noncomputable def xofOutputCell {m : ℕ} {before : List Byte} (i : Fin m) (j : Fin 8) :
    PacketCell m before :=
  xofCell (V2FiniteGateDAG.embed (V2CSHAKEFixed.roots m)
    (V2CSHAKEFixed.outputGate i j))

/-- A satisfying packet-level quadratic system extracts the exact next
32 native challenge bytes from the SHA-256 transcript digest and cSHAKE. -/
theorem closeCircuit_sound_bit {K : Type} [Field K]
    (m : ℕ) (before : List Byte) (seed : FiatShamirSalt 32)
    (a : PacketCell m before → K)
    (h : (closeCircuit K m before seed).Holds a)
    (hsource : ∀ z : V2SHA256FlatDigest.ByteCell (Padded before),
      a (shaCell (.inl z)) =
        boolVal (V2SHA256FlatDigest.nativeBits (Padded before) z))
    (i : Fin m) (j : Fin 8) :
    a (xofOutputCell i j) =
      boolVal ((BitVec.ofNat 8
        (fsXof (m := m) (SHA256.digest before) seed i).val).getLsbD j.val) := by
  have hp := closeCircuit_parts m before seed a h
  exact V2CSHAKEAbsorb.sound_fsXof (SHA256.digest before) seed
    (a ∘ xofCell) hp.1.1.1.2 (closeCircuit_xof_source m before seed a h hsource) i j

theorem closePoint_length (seed : FiatShamirSalt 32) (before : List Byte) :
    (closePoint seed before).length = 41 := by
  simp only [closePoint, List.length_cons, List.length_append,
    GordieHowe.SPBCS.Enc.length_le64, List.length_ofFn]

theorem closePoint_challenge (seed : FiatShamirSalt 32) (before : List Byte)
    (i : Fin 32) :
    (closePoint seed before)[9 + i.val]'(by
      rw [closePoint_length]; have := i.isLt; omega) =
      fsXof (m := 32) (SHA256.digest before) seed i := by
  simp only [closePoint, List.getElem_append]
  simp only [List.length_cons, GordieHowe.SPBCS.Enc.length_le64]
  have h : ¬ 9 + i.val < 9 := by omega
  simp only [h, ↓reduceDIte, Nat.add_sub_cancel_left, List.getElem_ofFn]

theorem closeCircuit_sound_closePoint {K : Type} [Field K]
    (before : List Byte) (seed : FiatShamirSalt 32)
    (a : PacketCell 32 before → K)
    (h : (closeCircuit K 32 before seed).Holds a)
    (hsource : ∀ z : V2SHA256FlatDigest.ByteCell (Padded before),
      a (shaCell (.inl z)) =
        boolVal (V2SHA256FlatDigest.nativeBits (Padded before) z))
    (i : Fin 32) (j : Fin 8) :
    a (xofOutputCell i j) =
      boolVal ((BitVec.ofNat 8
        ((closePoint seed before)[9 + i.val]'(by
          rw [closePoint_length]; have := i.isLt; omega)).val).getLsbD j.val) := by
  rw [closePoint_challenge]
  exact closeCircuit_sound_bit 32 before seed a h hsource i j

theorem rootChallenge_costs :
    V2CSHAKEFixed.permutationCount 214560 = 1579 ∧
    V2CSHAKEFixed.permutationCount 230432 = 1696 ∧
    V2CSHAKEFixed.permutationCount 347360 = 2556 := by decide

/-- The private-packet variant leaves the 32 seed bytes as source cells.
The verifier's ordered packet replay supplies their binding separately. -/
noncomputable def privateCircuit (K : Type) [Field K]
    (m : ℕ) (before : List Byte) : QuadraticSystem K (PacketCell m before) :=
  (((V2SHA256FlatDigest.linkedCircuit K (Padded before)).rename shaCell).and
    ((V2CSHAKEFixed.circuit K m).rename xofCell)).and
    (keyLink K m before) |>.and (seedLink K m before)

theorem privateCircuit_honest {K : Type} [Field K]
    (m : ℕ) (before : List Byte) (seed : FiatShamirSalt 32) :
    (privateCircuit K m before).Holds (honest m before seed) := by
  simp only [privateCircuit, QuadraticSystem.holds_and,
    QuadraticSystem.holds_rename]
  exact ⟨⟨⟨honest_sha m before seed, honest_xof m before seed⟩,
    honest_keyLink m before seed⟩, honest_seedLink m before seed⟩

theorem privateCircuit_sound_bit {K : Type} [Field K]
    (m : ℕ) (before : List Byte) (seed : FiatShamirSalt 32)
    (a : PacketCell m before → K)
    (h : (privateCircuit K m before).Holds a)
    (hsource : ∀ z : V2SHA256FlatDigest.ByteCell (Padded before),
      a (shaCell (.inl z)) =
        boolVal (V2SHA256FlatDigest.nativeBits (Padded before) z))
    (hseed : ∀ z : SeedCell,
      a (seedCell z) =
        boolVal ((BitVec.ofNat 8 (seed z.1).val).getLsbD z.2.val))
    (i : Fin m) (j : Fin 8) :
    a (xofOutputCell i j) =
      boolVal ((BitVec.ofNat 8
        (fsXof (m := m) (SHA256.digest before) seed i).val).getLsbD j.val) := by
  have hp : (seedPublic K m before seed).Holds a := by
    intro z
    simp only [seedPublic, MvPolynomial.eval_sub,
      MvPolynomial.eval_X, MvPolynomial.eval_C]
    exact sub_eq_zero.mpr (hseed z)
  have hc : (closeCircuit K m before seed).Holds a := by
    simpa only [closeCircuit, privateCircuit, QuadraticSystem.holds_and] using
      (show (privateCircuit K m before).Holds a ∧
        (seedPublic K m before seed).Holds a from ⟨h, hp⟩)
  exact closeCircuit_sound_bit m before seed a hc hsource i j

end GordieHowe.Folding.V2WalletCryptoPacket
