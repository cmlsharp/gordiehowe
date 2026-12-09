-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.BatchDisclosure
public import GordieHowe.ProofSystem.Folding.V2WalletWireSignedCopy

@[expose] public section

/-!
# Disclosures on the copied ordered packet-bit lane

The packet copy circuit exposes a single ordered bit lane. The `PacketAt`
premises of the release batching theorem follow from that lane's byte
projection at the signed root and A-response offsets. The remaining byte
projection equalities are the packet parser/copy theorem's direct outputs.
-/

namespace GordieHowe.Folding.SignedPaymentBatchDisclosureCopied

open GordieHowe.QROM
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireOuter
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2SignedBatchPrefix
open GordieHowe.Folding.V2SignedBatchPin
open GordieHowe.Folding.SignedPaymentBatchDisclosure
open GordieHowe.Folding.V2WalletWireSignedCopy
  (BitPos lanePacketBit lanePacketBit_packetAt lanePacketBit_chunk_packetAt)

def aStart (packet : Packet 32) : ℕ :=
  32 + packet.messages.length + rootOffset 16 aOuter

def hStart (packet : Packet 32) (a : List GordieHowe.QROM.Byte) : ℕ :=
  32 + packet.messages.length + a.length + rootOffset 16 hOuter

def responseStart (packet : Packet 32) : ℕ :=
  32 + packet.messages.length + before 16 aOuter

set_option maxRecDepth 4096 in
theorem roots_only_copied {F : Type} [Field F] [DecidableEq F]
    (P : ℕ) (bits : BitPos P → F)
    (packet : Packet 32) (pk : Fin 1312 → GordieHowe.QROM.Byte)
    (id : Fin 32 → GordieHowe.QROM.Byte)
    (a h : List GordieHowe.QROM.Byte)
    (physicalA physicalH disclosedA disclosedH : Fin 32 → GordieHowe.QROM.Byte)
    (ha : packet.domains[0]? = some a)
    (hh : packet.domains[1]? = some h)
    (har : checkedSlice a (rootOffset 16 aOuter) 32 = some (List.ofFn physicalA))
    (hhr : checkedSlice h (rootOffset 16 hOuter) 32 = some (List.ofFn physicalH))
    (hboundA : aStart packet + 32 ≤ P)
    (hboundH : hStart packet a + 32 ≤ P)
    (hdecodedA : physicalA = fun i : Fin 32 =>
      V2WalletWirePublicControls.decodedPacket P bits
      ⟨aStart packet + i.val, by have := i.isLt; omega⟩)
    (hdecodedH : physicalH = fun i : Fin 32 =>
      V2WalletWirePublicControls.decodedPacket P bits
      ⟨hStart packet a + i.val, by have := i.isLt; omega⟩)
    (hra : row 32 (by decide) disclosedA (lanePacketBit P bits)
      (8 * aStart packet) = 0)
    (hrh : row 32 (by decide) disclosedH (lanePacketBit P bits)
      (8 * hStart packet a) = 0) :
    aPreimage packet (pkIdStatement pk id) SignedPaymentRelease.system =
      some (aPrefix packet pk id disclosedA disclosedH) := by
  have hpa : PacketAt 32 (lanePacketBit P bits)
      (8 * aStart packet) physicalA := by
    rw [hdecodedA]
    exact lanePacketBit_packetAt P (aStart packet) 32 bits hboundA
  have hph : PacketAt 32 (lanePacketBit P bits)
      (8 * hStart packet a) physicalH := by
    rw [hdecodedH]
    exact lanePacketBit_packetAt P (hStart packet a) 32 bits hboundH
  exact roots_only packet pk id a h physicalA physicalH disclosedA disclosedH
    (lanePacketBit P bits) 0 ha hh har hhr
    (by simpa only [Nat.zero_add, aStart] using hpa)
    (by simpa only [Nat.zero_add, hStart] using hph)
    (by simpa only [Nat.zero_add, aStart] using hra)
    (by simpa only [Nat.zero_add, hStart] using hrh)

theorem response_chunks_copied {F : Type} [Field F] [DecidableEq F]
    (P start n : ℕ) (bits : BitPos P → F)
    (disclosed physical : Fin n → GordieHowe.QROM.Byte)
    (hbound : start + n ≤ P)
    (hdecoded : physical = fun i : Fin n =>
      V2WalletWirePublicControls.decodedPacket P bits
        ⟨start + i.val, by have := i.isLt; omega⟩)
    (hrows : ∀ c : Fin (chunkCount n),
      row (chunkSize n c.val) (Nat.min_le_left _ _)
        (chunkBytes n disclosed c) (lanePacketBit P bits)
        (8 * start + 8 * 32 * c.val) = 0) :
    ChunksPinned n disclosed physical (lanePacketBit P bits) (8 * start) := by
  intro c
  refine ⟨hrows c, ?_⟩
  rw [hdecoded]
  exact lanePacketBit_chunk_packetAt P start n bits hbound c

set_option maxRecDepth 4096 in
theorem both_keys_copied {F : Type} [Field F] [DecidableEq F]
    (P : ℕ) (bits : BitPos P → F)
    (packet : Packet 32) (pk : Fin 1312 → GordieHowe.QROM.Byte)
    (id : Fin 32 → GordieHowe.QROM.Byte) (a h : List GordieHowe.QROM.Byte)
    (physicalA physicalH disclosedA disclosedH : Fin 32 → GordieHowe.QROM.Byte)
    (physicalResponse disclosedResponse : Fin 8464 → GordieHowe.QROM.Byte)
    (pHH pPhase : List GordieHowe.QROM.Byte)
    (ha : packet.domains[0]? = some a)
    (hh : packet.domains[1]? = some h)
    (har : checkedSlice a (rootOffset 16 aOuter) 32 = some (List.ofFn physicalA))
    (hhr : checkedSlice h (rootOffset 16 hOuter) 32 = some (List.ofFn physicalH))
    (hresp : checkedSlice a (before 16 aOuter) (529 * 16) =
      some (List.ofFn physicalResponse))
    (hboundA : aStart packet + 32 ≤ P)
    (hboundH : hStart packet a + 32 ≤ P)
    (hboundR : responseStart packet + 8464 ≤ P)
    (hdecodedA : physicalA = fun i : Fin 32 =>
      V2WalletWirePublicControls.decodedPacket P bits
        ⟨aStart packet + i.val, by have := i.isLt; omega⟩)
    (hdecodedH : physicalH = fun i : Fin 32 =>
      V2WalletWirePublicControls.decodedPacket P bits
        ⟨hStart packet a + i.val, by have := i.isLt; omega⟩)
    (hdecodedR : physicalResponse = fun i : Fin 8464 =>
      V2WalletWirePublicControls.decodedPacket P bits
        ⟨responseStart packet + i.val, by have := i.isLt; omega⟩)
    (hra : row 32 (by decide) disclosedA (lanePacketBit P bits)
      (8 * aStart packet) = 0)
    (hrh : row 32 (by decide) disclosedH (lanePacketBit P bits)
      (8 * hStart packet a) = 0)
    (hrows : ∀ c : Fin (chunkCount 8464),
      row (chunkSize 8464 c.val) (Nat.min_le_left _ _)
        (chunkBytes 8464 disclosedResponse c) (lanePacketBit P bits)
        (8 * responseStart packet + 8 * 32 * c.val) = 0)
    (hhh : afterHH packet
      (hPrefix packet pk id disclosedA disclosedH disclosedResponse) = some pHH)
    (hp : afterPhase packet pHH = some pPhase) :
    aPreimage packet (pkIdStatement pk id) SignedPaymentRelease.system =
        some (aPrefix packet pk id disclosedA disclosedH) ∧
      hPreimage packet (pkIdStatement pk id) SignedPaymentRelease.system =
        some (hPrefix packet pk id disclosedA disclosedH disclosedResponse) ∧
      V2SignedBatchDigest.physicalDigests packet (pkIdStatement pk id)
        SignedPaymentRelease.system =
        some (V2WalletHash.SHA256.digest (aPrefix packet pk id disclosedA disclosedH),
          V2WalletHash.SHA256.digest
            (hPrefix packet pk id disclosedA disclosedH disclosedResponse)) := by
  have hpa : PacketAt 32 (lanePacketBit P bits)
      (8 * aStart packet) physicalA := by
    rw [hdecodedA]
    exact lanePacketBit_packetAt P (aStart packet) 32 bits hboundA
  have hph : PacketAt 32 (lanePacketBit P bits)
      (8 * hStart packet a) physicalH := by
    rw [hdecodedH]
    exact lanePacketBit_packetAt P (hStart packet a) 32 bits hboundH
  have hpr : ChunksPinned 8464 disclosedResponse physicalResponse
      (lanePacketBit P bits) (8 * responseStart packet) :=
    response_chunks_copied P (responseStart packet) 8464 bits
      disclosedResponse physicalResponse hboundR hdecodedR hrows
  exact both_keys packet pk id a h physicalA physicalH disclosedA disclosedH
    physicalResponse disclosedResponse (lanePacketBit P bits) 0 pHH pPhase
    ha hh har hhr hresp
    (by simpa only [Nat.zero_add, aStart] using hpa)
    (by simpa only [Nat.zero_add, hStart] using hph)
    (by simpa only [Nat.zero_add, responseStart] using hpr)
    (by simpa only [Nat.zero_add, aStart] using hra)
    (by simpa only [Nat.zero_add, hStart] using hrh)
    hhh hp

end GordieHowe.Folding.SignedPaymentBatchDisclosureCopied
