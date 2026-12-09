-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletCryptoPacket

@[expose] public section

/-! The native joined-branch SHA-256 proof seal, with its physical 32 bytes. -/

namespace GordieHowe.Folding.V2WalletCryptoSeal

open GordieHowe.QROM
open V2WalletHash V2WalletWireSystem
open V2SHA256GateCore
open scoped Classical

abbrev SealBit := Fin 32 × Fin 8
abbrev Cell (msg : List Byte) :=
  V2SHA256FlatDigest.LinkedCell (V2WalletCryptoPacket.Padded msg) ⊕ SealBit

def shaCell {msg : List Byte}
    (z : V2SHA256FlatDigest.LinkedCell (V2WalletCryptoPacket.Padded msg)) :
    Cell msg := .inl z

def sealCell {msg : List Byte} (z : SealBit) : Cell msg := .inr z

noncomputable def digestCell (msg : List Byte) (i : Fin 32) (j : Fin 8) : Cell msg :=
  shaCell (.inr (V2SHA256FlatDigest.gateCell
    (V2WalletCryptoPacket.Padded msg)
    (V2SHA256OutputPacking.digestGate
      (V2SHA256FlatDigest.symbolicState
        (V2WalletCryptoPacket.Padded msg)) i j)))

noncomputable def digestLink (K : Type) [Field K] (msg : List Byte) :
    QuadraticSystem K (Cell msg) where
  Eq := SealBit
  polynomial z := MvPolynomial.X (digestCell msg z.1 z.2) -
    MvPolynomial.X (sealCell z)
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

noncomputable def physicalSeal (K : Type) [Field K] (msg : List Byte)
    (sent : Digest 32) : QuadraticSystem K (Cell msg) where
  Eq := SealBit
  polynomial z := MvPolynomial.X (sealCell z) -
    MvPolynomial.C (boolVal ((BitVec.ofNat 8 (sent z.1).val).getLsbD z.2.val))
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

noncomputable def circuit (K : Type) [Field K] (msg : List Byte)
    (sent : Digest 32) : QuadraticSystem K (Cell msg) :=
  ((V2SHA256FlatDigest.linkedCircuit K (V2WalletCryptoPacket.Padded msg)).rename
    shaCell).and (digestLink K msg) |>.and (physicalSeal K msg sent)

theorem circuit_parts {K : Type} [Field K] (msg : List Byte)
    (sent : Digest 32) (a : Cell msg → K)
    (h : (circuit K msg sent).Holds a) :
    ((V2SHA256FlatDigest.linkedCircuit K (V2WalletCryptoPacket.Padded msg)).Holds
      (a ∘ shaCell) ∧ (digestLink K msg).Holds a) ∧
      (physicalSeal K msg sent).Holds a := by
  simpa only [circuit, QuadraticSystem.holds_and,
    QuadraticSystem.holds_rename] using h

theorem sound_bit {K : Type} [Field K] (msg : List Byte)
    (sent : Digest 32) (a : Cell msg → K)
    (h : (circuit K msg sent).Holds a)
    (hsource : ∀ z : V2SHA256FlatDigest.ByteCell
      (V2WalletCryptoPacket.Padded msg),
      a (shaCell (.inl z)) =
        boolVal (V2SHA256FlatDigest.nativeBits
          (V2WalletCryptoPacket.Padded msg) z))
    (i : Fin 32) (j : Fin 8) :
    (BitVec.ofNat 8 (SHA256.digest msg i).val).getLsbD j.val =
      (BitVec.ofNat 8 (sent i).val).getLsbD j.val := by
  have hp := circuit_parts msg sent a h
  have hs := V2SHA256FlatDigest.linkedCircuit_sound_native_digest_bit
    msg (a ∘ shaCell) hp.1.1 hsource i j
  have hl := hp.1.2 (i, j)
  have hb := hp.2 (i, j)
  simp only [digestLink, MvPolynomial.eval_sub, MvPolynomial.eval_X] at hl
  simp only [physicalSeal, MvPolynomial.eval_sub,
    MvPolynomial.eval_X, MvPolynomial.eval_C] at hb
  have heq := hs.symm.trans ((sub_eq_zero.mp hl).trans (sub_eq_zero.mp hb))
  exact (by
    have := heq
    cases h₁ : (BitVec.ofNat 8 (SHA256.digest msg i).val).getLsbD j.val <;>
      cases h₂ : (BitVec.ofNat 8 (sent i).val).getLsbD j.val <;>
      simp_all [boolVal])

theorem sound_digest {K : Type} [Field K] (msg : List Byte)
    (sent : Digest 32) (a : Cell msg → K)
    (h : (circuit K msg sent).Holds a)
    (hsource : ∀ z : V2SHA256FlatDigest.ByteCell
      (V2WalletCryptoPacket.Padded msg),
      a (shaCell (.inl z)) =
        boolVal (V2SHA256FlatDigest.nativeBits
          (V2WalletCryptoPacket.Padded msg) z)) :
    SHA256.digest msg = sent := by
  funext i
  apply Fin.ext
  have hb : BitVec.ofNat 8 (SHA256.digest msg i).val =
      BitVec.ofNat 8 (sent i).val := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    exact sound_bit msg sent a h hsource i ⟨j, hj⟩
  have hn := congrArg BitVec.toNat hb
  simpa [Nat.mod_eq_of_lt (SHA256.digest msg i).isLt,
    Nat.mod_eq_of_lt (sent i).isLt] using hn

/-- Binding the reconstructed native join/label bytes to the SHA source
cells forces the packet's physical seal to equal that SHA digest. -/
theorem signed_packet_seal {K : Type} [Field K]
    (packet : Packet 32) (mainBeforeFork : List Byte) (branch : ℕ)
    (digests : List (Digest 32))
    (a : Cell (sealInput mainBeforeFork branch digests) → K)
    (h : (circuit K (sealInput mainBeforeFork branch digests)
      packet.sealBytes).Holds a)
    (hsource : ∀ z : V2SHA256FlatDigest.ByteCell
      (V2WalletCryptoPacket.Padded (sealInput mainBeforeFork branch digests)),
      a (shaCell (.inl z)) =
        boolVal (V2SHA256FlatDigest.nativeBits
          (V2WalletCryptoPacket.Padded (sealInput mainBeforeFork branch digests)) z)) :
    SHA256.digest (sealInput mainBeforeFork branch digests) = packet.sealBytes :=
  sound_digest _ packet.sealBytes a h hsource

noncomputable def honest {K : Type} [Field K]
    (msg : List Byte) (sent : Digest 32) : Cell msg → K
  | .inl z => V2SHA256FlatDigest.linkedHonest (V2WalletCryptoPacket.Padded msg)
      (V2SHA256FlatDigest.nativeBits (V2WalletCryptoPacket.Padded msg)) z
  | .inr z => boolVal ((BitVec.ofNat 8 (sent z.1).val).getLsbD z.2.val)

theorem honest_holds {K : Type} [Field K] (msg : List Byte)
    (sent : Digest 32) (hmatch : SHA256.digest msg = sent) :
    (circuit K msg sent).Holds (honest msg sent) := by
  simp only [circuit, QuadraticSystem.holds_and,
    QuadraticSystem.holds_rename]
  refine ⟨⟨V2SHA256FlatDigest.linkedCircuit_honest (K := K)
    (V2WalletCryptoPacket.Padded msg) _, ?_⟩, ?_⟩
  · intro ⟨i, j⟩
    simp only [digestLink, MvPolynomial.eval_sub, MvPolynomial.eval_X]
    apply sub_eq_zero.mpr
    have hs := V2SHA256FlatDigest.linkedCircuit_sound_native_digest_bit
      msg
      (V2SHA256FlatDigest.linkedHonest (K := K) (V2WalletCryptoPacket.Padded msg)
        (V2SHA256FlatDigest.nativeBits (V2WalletCryptoPacket.Padded msg)))
      (V2SHA256FlatDigest.linkedCircuit_honest (K := K)
        (V2WalletCryptoPacket.Padded msg) _)
      (by intro z; rfl) i j
    simpa only [digestCell, sealCell, shaCell, honest, ← hmatch] using hs
  · intro z
    simp [physicalSeal, sealCell, honest]

/-- The circuit's digest equality implies acceptance of the stock native
proof-seal check under the concrete wallet SHA oracle and its length bound. -/
theorem signed_packet_checkSeal {K : Type} [Field K]
    {kN kS T extra : ℕ}
    (packet : Packet 32) (mainBeforeFork : List Byte) (branch : ℕ)
    (digests : List (Digest 32))
    (a : Cell (sealInput mainBeforeFork branch digests) → K)
    (h : (circuit K (sealInput mainBeforeFork branch digests)
      packet.sealBytes).Holds a)
    (hsource : ∀ z : V2SHA256FlatDigest.ByteCell
      (V2WalletCryptoPacket.Padded (sealInput mainBeforeFork branch digests)),
      a (shaCell (.inl z)) =
        boolVal (V2SHA256FlatDigest.nativeBits
          (V2WalletCryptoPacket.Padded (sealInput mainBeforeFork branch digests)) z))
    (hbound : (sealInput mainBeforeFork branch digests).length ≤ T) :
    checkSeal (V2WalletHash.oracle (kN := kN) (kS := kS)
      (cap := T) (extra := extra)) packet mainBeforeFork branch digests = true := by
  have hm := signed_packet_seal packet mainBeforeFork branch digests a h hsource
  have hn : ¬(sealInput mainBeforeFork branch digests).length > T := by omega
  simp only [checkSeal, hn, ↓reduceIte]
  simp only [V2WalletHash.oracle]
  apply decide_eq_true
  rw [Bytes.toList_ofList (by simpa using hbound)]
  exact hm

end GordieHowe.Folding.V2WalletCryptoSeal
