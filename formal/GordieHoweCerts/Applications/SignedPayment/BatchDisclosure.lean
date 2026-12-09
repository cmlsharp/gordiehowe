-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.Release
public import GordieHowe.ProofSystem.Folding.V2SignedBatchCodec

@[expose] public section

/-!
# Signed release batching disclosures

These formalize the two signed-wallet CLI disclosure modes. A root-only disclosure
pins the two 32-byte commitment roots to Boolean packet cells and determines
the A batching SHA preimage. A full disclosure also pins A's 529 response
words in the exact 264 full and one half 32-byte chunks emitted by
`SignedWalletBatchDisclosure::pin_bytes`, determining both digest ports.

The `PacketAt` premises are the wire-to-original-packet bit link of the outer
packet circuit. The row-zero premises use the GF(2^256) polynomial-basis pin
model; `V2SignedBatchCodec.literal_eq_padded_nativeCodec` identifies every
full or short row literal with the repository's executable byte codec.
-/

namespace GordieHowe.Folding.SignedPaymentBatchDisclosure

open GordieHowe.QROM GordieHowe.SPBCS.Enc
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireOuter
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletHash
open GordieHowe.Folding.V2SignedBatchPrefix
open GordieHowe.Folding.V2SignedBatchPin

/-- The public 96-byte system record is checked by `Release.system_checked`.
The four offsets below are the native signed V2 section geometry. -/
theorem signed_offsets :
    rootOffset 16 aOuter = 464 ∧ rootOffset 16 hOuter = 1008 ∧
    before 16 aOuter = 6512 ∧ 529 * 16 = 8464 := by decide

def aPrefix (packet : Packet 32) (pk : Fin 1312 → Byte)
    (id : Fin 32 → Byte) (aRoot hRoot : Fin 32 → Byte) : List Byte :=
  initialMain "aggregation-signed-payment" packet
      [SignedPaymentRelease.system.aCircuitId,
       SignedPaymentRelease.system.hCircuitId]
      [List.ofFn pk ++ List.ofFn id]
      SignedPaymentRelease.system.systemDigest ++
    aBind ++ bstrWrite (List.ofFn aRoot) ++
    hBind ++ bstrWrite (List.ofFn hRoot)

def hPrefix (packet : Packet 32) (pk : Fin 1312 → Byte)
    (id : Fin 32 → Byte) (aRoot hRoot : Fin 32 → Byte)
    (response : Fin 8464 → Byte) : List Byte :=
  let a := aPrefix packet pk id aRoot hRoot
  a ++ closePoint packet.seed a ++
    (tagArray :: le64 529 ++ List.ofFn response)

/-- The root-only mode determines A's key preimage from the release's exact
compiled system, public `pk || id`, and the two pinned physical roots. -/
theorem roots_only (packet : Packet 32) (pk : Fin 1312 → Byte)
    (id : Fin 32 → Byte) (a h : List Byte)
    (physicalA physicalH disclosedA disclosedH : Fin 32 → Byte)
    (packetBit : ℕ → Bool) (base : ℕ)
    (ha : packet.domains[0]? = some a)
    (hh : packet.domains[1]? = some h)
    (har : checkedSlice a (rootOffset 16 aOuter) 32 = some (List.ofFn physicalA))
    (hhr : checkedSlice h (rootOffset 16 hOuter) 32 = some (List.ofFn physicalH))
    (hpa : PacketAt 32 packetBit
      (base + 8 * (32 + packet.messages.length + rootOffset 16 aOuter)) physicalA)
    (hph : PacketAt 32 packetBit
      (base + 8 * (32 + packet.messages.length + a.length + rootOffset 16 hOuter)) physicalH)
    (hra : row 32 (by decide) disclosedA packetBit
      (base + 8 * (32 + packet.messages.length + rootOffset 16 aOuter)) = 0)
    (hrh : row 32 (by decide) disclosedH packetBit
      (base + 8 * (32 + packet.messages.length + a.length + rootOffset 16 hOuter)) = 0) :
    aPreimage packet (pkIdStatement pk id) SignedPaymentRelease.system =
      some (aPrefix packet pk id disclosedA disclosedH) := by
  have hea := (row_zero_iff_physical_bytes 32 (by decide)
    disclosedA physicalA packetBit _ hpa).mp hra
  have heh := (row_zero_iff_physical_bytes 32 (by decide)
    disclosedH physicalH packetBit _ hph).mp hrh
  rw [hea, heh]
  exact aPreimage_pkId packet SignedPaymentRelease.system pk id a h
    (List.ofFn physicalA) (List.ofFn physicalH) ha hh har hhr

/-- The full mode pins every A H-response word as well. The second prefix
and both shortcut digest ports are then fixed by the same original packet.
Later H/phase successes only establish that the full native prefix list
exists; they contribute no new bytes to either batching prefix. -/
theorem both_keys (packet : Packet 32) (pk : Fin 1312 → Byte)
    (id : Fin 32 → Byte) (a h : List Byte)
    (physicalA physicalH disclosedA disclosedH : Fin 32 → Byte)
    (physicalResponse disclosedResponse : Fin 8464 → Byte)
    (packetBit : ℕ → Bool) (base : ℕ) (pHH pPhase : List Byte)
    (ha : packet.domains[0]? = some a)
    (hh : packet.domains[1]? = some h)
    (har : checkedSlice a (rootOffset 16 aOuter) 32 = some (List.ofFn physicalA))
    (hhr : checkedSlice h (rootOffset 16 hOuter) 32 = some (List.ofFn physicalH))
    (hresp : checkedSlice a (before 16 aOuter) (529 * 16) =
      some (List.ofFn physicalResponse))
    (hpa : PacketAt 32 packetBit
      (base + 8 * (32 + packet.messages.length + rootOffset 16 aOuter)) physicalA)
    (hph : PacketAt 32 packetBit
      (base + 8 * (32 + packet.messages.length + a.length + rootOffset 16 hOuter)) physicalH)
    (hpr : ChunksPinned 8464 disclosedResponse physicalResponse packetBit
      (base + 8 * (32 + packet.messages.length + before 16 aOuter)))
    (hra : row 32 (by decide) disclosedA packetBit
      (base + 8 * (32 + packet.messages.length + rootOffset 16 aOuter)) = 0)
    (hrh : row 32 (by decide) disclosedH packetBit
      (base + 8 * (32 + packet.messages.length + a.length + rootOffset 16 hOuter)) = 0)
    (hhh : afterHH packet
      (hPrefix packet pk id disclosedA disclosedH disclosedResponse) = some pHH)
    (hp : afterPhase packet pHH = some pPhase) :
    aPreimage packet (pkIdStatement pk id) SignedPaymentRelease.system =
        some (aPrefix packet pk id disclosedA disclosedH) ∧
      hPreimage packet (pkIdStatement pk id) SignedPaymentRelease.system =
        some (hPrefix packet pk id disclosedA disclosedH disclosedResponse) ∧
      V2SignedBatchDigest.physicalDigests packet (pkIdStatement pk id)
        SignedPaymentRelease.system =
        some (SHA256.digest (aPrefix packet pk id disclosedA disclosedH),
          SHA256.digest (hPrefix packet pk id disclosedA disclosedH disclosedResponse)) := by
  have hea := (row_zero_iff_physical_bytes 32 (by decide)
    disclosedA physicalA packetBit _ hpa).mp hra
  have heh := (row_zero_iff_physical_bytes 32 (by decide)
    disclosedH physicalH packetBit _ hph).mp hrh
  have her := chunks_pinned_bytes 8464 disclosedResponse physicalResponse
    packetBit _ hpr
  subst physicalA
  subst physicalH
  subst physicalResponse
  have hi := initial_pkId packet SignedPaymentRelease.system pk id
  have hlen : (List.ofFn disclosedResponse).length = 529 * 16 := by
    simp only [List.length_ofFn]
  refine ⟨roots_only packet pk id a h disclosedA disclosedH disclosedA disclosedH
    packetBit base ha hh har hhr hpa hph hra hrh, ?_, ?_⟩
  · simpa only [aPrefix, hPrefix] using
      hPreimage_physical packet (pkIdStatement pk id) SignedPaymentRelease.system
        a h (initialMain "aggregation-signed-payment" packet
          [SignedPaymentRelease.system.aCircuitId,
           SignedPaymentRelease.system.hCircuitId]
          [List.ofFn pk ++ List.ofFn id]
          SignedPaymentRelease.system.systemDigest)
        (List.ofFn disclosedA) (List.ofFn disclosedH)
        (List.ofFn disclosedResponse) ha hh hi har hhr hresp hlen
  · simpa only [aPrefix, hPrefix] using
      physicalDigests_physical packet (pkIdStatement pk id)
        SignedPaymentRelease.system a h
        (initialMain "aggregation-signed-payment" packet
          [SignedPaymentRelease.system.aCircuitId,
           SignedPaymentRelease.system.hCircuitId]
          [List.ofFn pk ++ List.ofFn id]
          SignedPaymentRelease.system.systemDigest)
        (List.ofFn disclosedA) (List.ofFn disclosedH)
        (List.ofFn disclosedResponse) pHH pPhase
        ha hh hi har hhr hresp hlen hhh hp

end GordieHowe.Folding.SignedPaymentBatchDisclosure
