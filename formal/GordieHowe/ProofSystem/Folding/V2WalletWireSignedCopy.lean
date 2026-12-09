-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireHLeafPacket
public import GordieHowe.ProofSystem.Folding.V2SignedBatchPin

@[expose] public section

/-! A fixed-geometry linear port from ordered packet cells to independently
decoded, typed signed-V2 certificate bits. -/

namespace GordieHowe.Folding.V2WalletWireSignedCopy

open GordieHowe.QROM
open V2WalletWireSignedRows V2WalletWirePublicControls V2WalletWirePublicBlock
open V2WalletWireParseRows
open WalletBlockRouting

abbrev Byte := GordieHowe.QROM.Byte
abbrev BitPos (P : ℕ) := Fin P × Fin 8
abbrev CopyCell (P : ℕ) := BitPos P ⊕ BitPos P

/-- This system has a public fixed shape: one equality per physical packet
bit. Private packet bytes occur only in its assignment. -/
noncomputable def circuit (F : Type) [Field F] (P : ℕ) :
    QuadraticSystem F (CopyCell P) where
  Eq := BitPos P
  polynomial z := MvPolynomial.X (Sum.inl z) - MvPolynomial.X (Sum.inr z)
  degree z := (MvPolynomial.totalDegree_sub _ _).trans (by simp)

theorem equation_count (F : Type) [Field F] (P : ℕ) :
    Fintype.card (circuit F P).Eq = 8 * P := by
  change Fintype.card (Fin P × Fin 8) = _
  simp
  omega

theorem circuit_sound {F : Type} [Field F] (P : ℕ)
    (v : CopyCell P → F) (h : (circuit F P).Holds v)
    (z : BitPos P) : v (.inl z) = v (.inr z) := by
  have hz := h z
  simpa only [circuit, MvPolynomial.eval_sub, MvPolynomial.eval_X,
    sub_eq_zero] using hz

theorem circuit_honest {F : Type} [Field F] (P : ℕ)
    (bits : BitPos P → F) :
    (circuit F P).Holds (Sum.elim bits bits) := by
  intro z
  simp only [circuit, MvPolynomial.eval_sub, MvPolynomial.eval_X]
  change bits z - bits z = 0
  simp

def certifiedPacket (P : ℕ) (bytes : List Byte)
    (hsize : bytes.length = P) : Fin P → Byte :=
  fun i => bytes.get ⟨i.val, by rw [hsize]; exact i.isLt⟩

theorem certifiedPacket_bytes (P : ℕ) (bytes : List Byte)
    (hsize : bytes.length = P) :
    List.ofFn (certifiedPacket P bytes hsize) = bytes := by
  exact WalletBlockRouting.reindex_get bytes hsize

theorem decodedPacket_of_bit_copy {F : Type} [Field F] [DecidableEq F]
    (P : ℕ) (source : BitPos P → F)
    (cert : Fin P → Byte)
    (v : CopyCell P → F)
    (hcopy : (circuit F P).Holds v)
    (hsource : ∀ z, v (.inl z) = source z)
    (hcert : ∀ z, v (.inr z) = packetBits P cert z) :
    decodedPacket P source = cert := by
  funext i
  apply Fin.ext
  have hbits (j : Fin 8) :
      decide (source (i, j) = 1) =
        (BitVec.ofNat 8 (cert i).val).getLsbD j.val := by
    have h := circuit_sound P v hcopy (i, j)
    rw [hsource, hcert] at h
    change source (i, j) = V2SHA256GateCore.boolVal
      ((BitVec.ofNat 8 (cert i).val).getLsbD j.val) at h
    rw [h]
    cases hj : (BitVec.ofNat 8 (cert i).val).getLsbD j.val <;>
      simp [V2SHA256GateCore.boolVal, hj]
  have hv : BitVec.ofFin (w := 8) (decodedPacket P source i) =
      BitVec.ofNat 8 (cert i).val := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    have hr := WalletBlockReader.read_packByte
      (fun k : Fin 8 => decide (source (i, k) = 1)) ⟨j, hj⟩
    simpa only [decodedPacket, hr] using hbits ⟨j, hj⟩
  simpa using congrArg BitVec.toNat hv

set_option maxRecDepth 4096 in
/-- Finite linear copy equations replace the opaque equality between the
original block lane and the whole typed certificate serialization. The
certificate-side bit premise is exactly the per-row codec interface. -/
theorem signedBytes_of_copy {F : Type} [Field F] [DecidableEq F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (cells : (Fin (m * 32) × Fin 8) → F) (j : Fin B)
    (seed : Fin 32 → Byte) (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : ACert) (h : HCert) (sealBytes : Fin 32 → Byte)
    (hsize : (signedBytes seed phase a h sealBytes).length = (len j).val)
    (v : CopyCell (len j).val → F)
    (hcopy : (circuit F (len j).val).Holds v)
    (hsource : ∀ z, v (.inl z) =
      laneCells len (cells ∘ blockSlotCell len fits) j z)
    (hcert : ∀ z, v (.inr z) =
      packetBits (len j).val
        (certifiedPacket (len j).val
          (signedBytes seed phase a h sealBytes) hsize) z) :
    List.ofFn (decodedPacket (len j).val
      (laneCells len (cells ∘ blockSlotCell len fits) j)) =
      signedBytes seed phase a h sealBytes := by
  rw [decodedPacket_of_bit_copy (len j).val
    (laneCells len (cells ∘ blockSlotCell len fits) j)
    (certifiedPacket (len j).val (signedBytes seed phase a h sealBytes) hsize)
    v hcopy hsource hcert]
  exact certifiedPacket_bytes _ _ hsize

set_option maxRecDepth 4096 in
theorem readNativeSignedProof_of_copy {F : Type} [Field F] [DecidableEq F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (cells : (Fin (m * 32) × Fin 8) → F) (j : Fin B)
    (seed : Fin 32 → Byte) (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : ACert) (h : HCert) (sealBytes : Fin 32 → Byte)
    (hsize : (signedBytes seed phase a h sealBytes).length = (len j).val)
    (v : CopyCell (len j).val → F)
    (hcopy : (circuit F (len j).val).Holds v)
    (hsource : ∀ z, v (.inl z) =
      laneCells len (cells ∘ blockSlotCell len fits) j z)
    (hcert : ∀ z, v (.inr z) =
      packetBits (len j).val
        (certifiedPacket (len j).val
          (signedBytes seed phase a h sealBytes) hsize) z) :
    V2WalletWireSigned.readNativeSignedProof
      (V2WalletWireBlockPorts.walletProof len
        (decodedSlots len (cells ∘ blockSlotCell len fits)) j) =
      some (signedPacket seed phase a h sealBytes) := by
  apply readNativeSignedProof_block_lane len fits cells j
    seed phase a h sealBytes
  exact signedBytes_of_copy len fits cells j seed phase a h sealBytes
    hsize v hcopy hsource hcert

/-- The native `pin_bytes` source numbering reserves index zero. Each later
index reads one bit of the original packet cells, in byte-major little-bit
order. -/
def lanePacketBit {F : Type} [Field F] [DecidableEq F]
    (P : ℕ) (bits : BitPos P → F) (z : ℕ) : Bool :=
  if h : 0 < z ∧ (z - 1) / 8 < P then
    decide (bits (⟨(z - 1) / 8, h.2⟩,
      ⟨(z - 1) % 8, Nat.mod_lt _ (by decide)⟩) = 1)
  else false

theorem lanePacketBit_packetAt {F : Type} [Field F] [DecidableEq F]
    (P start n : ℕ) (bits : BitPos P → F)
    (hbound : start + n ≤ P) :
    V2SignedBatchPin.PacketAt n (lanePacketBit P bits) (8 * start)
      (fun i : Fin n => decodedPacket P bits
        ⟨start + i.val, by have := i.isLt; omega⟩) := by
  intro i j
  have hpos : 0 < 1 + 8 * start + 8 * i.val + j.val := by omega
  have hdiv : (1 + 8 * start + 8 * i.val + j.val - 1) / 8 =
      start + i.val := by have := j.isLt; omega
  have hmod : (1 + 8 * start + 8 * i.val + j.val - 1) % 8 =
      j.val := by have := j.isLt; omega
  have hinside : start + i.val < P := by have := i.isLt; omega
  have hif : 0 < 1 + 8 * start + 8 * i.val + j.val ∧
      (1 + 8 * start + 8 * i.val + j.val - 1) / 8 < P := by
    exact ⟨hpos, by rw [hdiv]; exact hinside⟩
  dsimp only [lanePacketBit]
  rw [dif_pos hif]
  simpa only [hdiv, hmod, decodedPacket] using
    (WalletBlockReader.read_packByte
      (fun k : Fin 8 => decide (bits (⟨start + i.val, hinside⟩, k) = 1)) j).symm

theorem lanePacketBit_chunk_packetAt {F : Type} [Field F] [DecidableEq F]
    (P start n : ℕ) (bits : BitPos P → F)
    (hbound : start + n ≤ P)
    (c : Fin (V2SignedBatchPin.chunkCount n)) :
    V2SignedBatchPin.PacketAt (V2SignedBatchPin.chunkSize n c.val)
      (lanePacketBit P bits) (8 * start + 8 * 32 * c.val)
      (V2SignedBatchPin.chunkBytes n
        (fun i : Fin n => decodedPacket P bits
          ⟨start + i.val, by have := i.isLt; omega⟩) c) := by
  have hsmall : start + 32 * c.val + V2SignedBatchPin.chunkSize n c.val ≤ P := by
    have hc := c.isLt
    simp only [V2SignedBatchPin.chunkCount, V2SignedBatchPin.chunkSize] at hc ⊢
    omega
  have h := lanePacketBit_packetAt P (start + 32 * c.val)
    (V2SignedBatchPin.chunkSize n c.val) bits hsmall
  intro i j
  have hi := h i j
  simpa [V2SignedBatchPin.chunkBytes, Nat.mul_add, Nat.add_assoc,
    Nat.add_comm, Nat.add_left_comm, Nat.mul_assoc, Nat.mul_comm,
    Nat.mul_left_comm] using hi

set_option maxRecDepth 4096 in
theorem sectionViews_of_copy {F : Type} [Field F] [DecidableEq F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (cells : (Fin (m * 32) × Fin 8) → F) (j : Fin B)
    (statement : ByteArray)
    (seed : Fin 32 → Byte) (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : ACert) (h : HCert) (sealBytes : Fin 32 → Byte)
    (hsize : (signedBytes seed phase a h sealBytes).length = (len j).val)
    (v : CopyCell (len j).val → F)
    (hcopy : (circuit F (len j).val).Holds v)
    (hsource : ∀ z, v (.inl z) =
      laneCells len (cells ∘ blockSlotCell len fits) j z)
    (hcert : ∀ z, v (.inr z) =
      packetBits (len j).val
        (certifiedPacket (len j).val
          (signedBytes seed phase a h sealBytes) hsize) z) :
    let proof := V2WalletWireBlockPorts.walletProof len
      (decodedSlots len (cells ∘ blockSlotCell len fits)) j
    PairedWalletReplay.sectionView 0 ((), statement, proof) =
      some ((), (statement, signedPacket seed phase a h sealBytes),
        proofOfList a.section) ∧
    PairedWalletReplay.sectionView 1 ((), statement, proof) =
      some ((), (statement, signedPacket seed phase a h sealBytes),
        proofOfList h.section) := by
  have hp := readNativeSignedProof_of_copy len fits cells j seed phase a h
    sealBytes hsize v hcopy hsource hcert
  constructor <;> simp [PairedWalletReplay.sectionView, hp,
    signedPacket, proofOfList]

end GordieHowe.Folding.V2WalletWireSignedCopy
