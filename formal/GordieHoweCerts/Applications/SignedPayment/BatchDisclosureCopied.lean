-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.BatchDisclosure
public import GordieHowe.ProofSystem.Folding.V2WalletWireSignedCopy
public import GordieHowe.ProofSystem.Folding.V2SignedOpeningDisclosure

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

theorem checkedSlice_middle (pre middle post : List GordieHowe.QROM.Byte) :
    checkedSlice (pre ++ middle ++ post) pre.length middle.length =
      some middle := by
  simp [checkedSlice, List.length_append, List.drop_append,
    List.take_append]

theorem checkedSlice_some_bound {xs ys : List GordieHowe.QROM.Byte}
    {off n : ℕ} (h : checkedSlice xs off n = some ys) :
    off + n ≤ xs.length := by
  by_contra hn
  simp [checkedSlice, hn] at h

theorem checkedSlice_ofFn_byte (bytes : List GordieHowe.QROM.Byte)
    (off n : ℕ) (v : Fin n → GordieHowe.QROM.Byte)
    (h : checkedSlice bytes off n = some (List.ofFn v)) (i : Fin n) :
    v i = bytes.getD (off + i.val) 0 := by
  have hbound : off + n ≤ bytes.length := by
    by_contra hh
    simp [checkedSlice, hh] at h
  have hs : (bytes.drop off).take n = List.ofFn v := by
    simpa [checkedSlice, hbound] using h
  have hdrop : i.val < (bytes.drop off).length := by
    simp only [List.length_drop]
    have := i.isLt
    omega
  have htake : i.val < ((bytes.drop off).take n).length := by
    simp only [List.length_take]
    have := i.isLt
    omega
  have hfull : off + i.val < bytes.length := by
    have := i.isLt
    omega
  have hb := congrArg (fun xs : List GordieHowe.QROM.Byte => xs.getD i.val 0) hs
  rw [List.getD_eq_getElem (l := (bytes.drop off).take n) (d := 0) htake,
    List.getElem_take, List.getElem_drop] at hb
  rw [List.getD_eq_getElem (l := List.ofFn v) (d := 0)
    (by simpa only [List.length_ofFn] using i.isLt), List.getElem_ofFn] at hb
  rw [List.getD_eq_getElem (l := bytes) (d := 0) hfull]
  exact hb.symm

theorem decoded_slice_of_concat {F : Type} [Field F] [DecidableEq F]
    (P : ℕ) (bits : BitPos P → F)
    (pre middle post : List GordieHowe.QROM.Byte)
    (off n : ℕ) (v : Fin n → GordieHowe.QROM.Byte)
    (hbytes : List.ofFn (V2WalletWirePublicControls.decodedPacket P bits) =
      pre ++ middle ++ post)
    (hslice : checkedSlice middle off n = some (List.ofFn v))
    (i : Fin n) :
    ∃ hbound : pre.length + off + i.val < P,
      V2WalletWirePublicControls.decodedPacket P bits
        ⟨pre.length + off + i.val, hbound⟩ = v i := by
  have hlen : P = pre.length + middle.length + post.length := by
    have hh := congrArg List.length hbytes
    simpa only [List.length_ofFn, List.length_append] using hh
  have hsliceBound : off + n ≤ middle.length := by
    by_contra hh
    simp [checkedSlice, hh] at hslice
  have hi : pre.length + off + i.val < P := by
    have := i.isLt
    omega
  refine ⟨hi, ?_⟩
  have hb := congrArg (fun xs : List GordieHowe.QROM.Byte =>
    xs.getD (pre.length + off + i.val) 0) hbytes
  have hleft : (List.ofFn (V2WalletWirePublicControls.decodedPacket P bits)).getD
      (pre.length + off + i.val) 0 =
      V2WalletWirePublicControls.decodedPacket P bits
        ⟨pre.length + off + i.val, hi⟩ := by
    rw [List.getD_eq_getElem (l := List.ofFn
      (V2WalletWirePublicControls.decodedPacket P bits)) (d := 0)
      (by simpa only [List.length_ofFn] using hi)]
    simp only [List.getElem_ofFn]
  have hmiddle : (pre ++ middle ++ post).getD
      (pre.length + off + i.val) 0 = middle.getD (off + i.val) 0 := by
    simpa only [Nat.add_assoc] using
      V2WalletWireBlockPorts.getD_middle pre middle post 0
        (off + i.val) (by have := i.isLt; omega)
  rw [hleft, hmiddle] at hb
  exact hb.trans (checkedSlice_ofFn_byte middle off n v hslice i).symm

/-- The first response array in the A component is exactly the 529 field
words written to the early main transcript. -/
def aHBytes (cert : V2WalletWireSignedRows.ACert) :
    List GordieHowe.QROM.Byte :=
  (V2ResponseReplay.rawFieldArray GordieHowe.SPBCS.Codec.FieldBytes.goldilocksExt2
    ((V2WalletWireOuterRows.LayoutOf 16 aOuter aLayout).block +
      (V2WalletWireOuterRows.LayoutOf 16 aOuter aLayout).polyS)).ser
    cert.responses.1

theorem aHBytes_length (cert : V2WalletWireSignedRows.ACert) :
    (aHBytes cert).length = 529 * 16 := by
  have h := V2WalletWirePublicRunReader.rawFieldArray_bytes
    GordieHowe.SPBCS.Codec.FieldBytes.goldilocksExt2
    ((V2WalletWireOuterRows.LayoutOf 16 aOuter aLayout).block +
      (V2WalletWireOuterRows.LayoutOf 16 aOuter aLayout).polyS)
    cert.responses.1
  simpa [aHBytes, V2WalletWireOuterRows.LayoutOf,
    componentLayout, aOuter, aLayout] using h

set_option maxRecDepth 4096 in
theorem a_responseSlice (cert : V2WalletWireSignedRows.ACert) :
    checkedSlice cert.section (before 16 aOuter) (529 * 16) =
      some (aHBytes cert) := by
  let pre := V2WalletWireOuterRows.outerVector
    GordieHowe.SPBCS.Codec.FieldBytes.goldilocksExt2 aOuter
    cert.batch cert.mu cert.advice cert.gkr cert.root
    cert.sumcheck cert.packed cert.extension
  have hp : (List.ofFn pre).length = before 16 aOuter := by
    simp only [List.length_ofFn]
  have hm := aHBytes_length cert
  let L := V2WalletWireOuterRows.LayoutOf 16 aOuter aLayout
  let post : List GordieHowe.QROM.Byte :=
    (V2ResponseReplay.rawFieldArray
      GordieHowe.SPBCS.Codec.FieldBytes.goldilocksExt2
      (1 + 2 * L.nk + L.block)).ser cert.responses.2 ++
    (V2ResponseReplay.rawFieldArray
      GordieHowe.SPBCS.Codec.FieldBytes.goldilocksExt2 L.quad0).ser cert.quad0 ++
    (V2ResponseReplay.rawFieldArray
      GordieHowe.SPBCS.Codec.FieldBytes.goldilocksExt2 L.quad2).ser cert.quad2 ++
    List.ofFn cert.nonces ++ cert.rows.bytes ++
    V2WalletWirePublicLayout.u32Bytes cert.siblings ++ List.ofFn cert.digest
  have hs : ∃ post : List GordieHowe.QROM.Byte,
      cert.section = List.ofFn pre ++ aHBytes cert ++ post := by
    refine ⟨post, ?_⟩
    simp only [V2WalletWireOuterRows.DomainCert.section,
      V2WalletWireParseRows.componentBytes, V2ResponseReplay.responseCodec,
      GordieHowe.SPBCS.Codec.prod, aHBytes, pre, post, L,
      List.append_assoc, List.append_nil]
    rfl
  obtain ⟨post, hsec⟩ := hs
  rw [hsec]
  simpa only [hp, hm] using
    checkedSlice_middle (List.ofFn pre) (aHBytes cert) post

def aHVector (cert : V2WalletWireSignedRows.ACert) :
    Fin 8464 → GordieHowe.QROM.Byte :=
  V2WalletWireSignedCopy.certifiedPacket 8464 (aHBytes cert)
    (by simpa only [show 529 * 16 = 8464 by decide] using aHBytes_length cert)

theorem aHVector_bytes (cert : V2WalletWireSignedRows.ACert) :
    List.ofFn (aHVector cert) = aHBytes cert :=
  V2WalletWireSignedCopy.certifiedPacket_bytes 8464 (aHBytes cert) _

theorem decoded_a_root {F : Type} [Field F] [DecidableEq F]
    (P : ℕ) (bits : BitPos P → F)
    (seed : Fin 32 → GordieHowe.QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : V2WalletWireSignedRows.ACert) (h : V2WalletWireSignedRows.HCert)
    (sealBytes : Fin 32 → GordieHowe.QROM.Byte)
    (hbytes : List.ofFn (V2WalletWirePublicControls.decodedPacket P bits) =
      V2WalletWireSignedRows.signedBytes seed phase a h sealBytes) :
    a.root = fun i : Fin 32 => V2WalletWirePublicControls.decodedPacket P bits
      ⟨32 + phase.bytes.length + rootOffset 16 aOuter + i.val, by
        have hs := congrArg List.length hbytes
        simp only [List.length_ofFn, V2WalletWireSignedRows.signedBytes,
          List.length_append] at hs
        have hr := V2SignedOpeningDisclosure.a_rootSlice_cert a
        have hroot : rootOffset 16 aOuter = 464 := by decide
        have hb : rootOffset 16 aOuter + 32 ≤ a.section.length := by
          simp [checkedSlice] at hr
          omega
        have := i.isLt
        omega⟩ := by
  funext i
  have hA : List.ofFn (V2WalletWirePublicControls.decodedPacket P bits) =
      (List.ofFn seed ++ phase.bytes) ++ a.section ++
        (h.section ++ List.ofFn sealBytes) := by
    simpa only [V2WalletWireSignedRows.signedBytes,
      List.append_assoc] using hbytes
  obtain ⟨hi, he⟩ := decoded_slice_of_concat P bits
    (List.ofFn seed ++ phase.bytes) a.section
    (h.section ++ List.ofFn sealBytes) (rootOffset 16 aOuter) 32 a.root
    hA (V2SignedOpeningDisclosure.a_rootSlice_cert a) i
  simpa only [List.length_append, List.length_ofFn, Nat.add_assoc] using he.symm

theorem decoded_h_root {F : Type} [Field F] [DecidableEq F]
    (P : ℕ) (bits : BitPos P → F)
    (seed : Fin 32 → GordieHowe.QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : V2WalletWireSignedRows.ACert) (h : V2WalletWireSignedRows.HCert)
    (sealBytes : Fin 32 → GordieHowe.QROM.Byte)
    (hbytes : List.ofFn (V2WalletWirePublicControls.decodedPacket P bits) =
      V2WalletWireSignedRows.signedBytes seed phase a h sealBytes) :
    h.root = fun i : Fin 32 => V2WalletWirePublicControls.decodedPacket P bits
      ⟨32 + phase.bytes.length + a.section.length +
          rootOffset 16 hOuter + i.val, by
        have hs := congrArg List.length hbytes
        simp only [List.length_ofFn, V2WalletWireSignedRows.signedBytes,
          List.length_append] at hs
        have hr := V2SignedOpeningDisclosure.h_rootSlice_cert h
        have hroot : rootOffset 16 hOuter = 1008 := by decide
        have hb : rootOffset 16 hOuter + 32 ≤ h.section.length := by
          simp [checkedSlice] at hr
          omega
        have := i.isLt
        omega⟩ := by
  funext i
  have hH : List.ofFn (V2WalletWirePublicControls.decodedPacket P bits) =
      (List.ofFn seed ++ phase.bytes ++ a.section) ++ h.section ++
        List.ofFn sealBytes := by
    simpa only [V2WalletWireSignedRows.signedBytes,
      List.append_assoc] using hbytes
  obtain ⟨hi, he⟩ := decoded_slice_of_concat P bits
    (List.ofFn seed ++ phase.bytes ++ a.section) h.section
    (List.ofFn sealBytes) (rootOffset 16 hOuter) 32 h.root
    hH (V2SignedOpeningDisclosure.h_rootSlice_cert h) i
  simpa only [List.length_append, List.length_ofFn, Nat.add_assoc] using he.symm

theorem decoded_a_response {F : Type} [Field F] [DecidableEq F]
    (P : ℕ) (bits : BitPos P → F)
    (seed : Fin 32 → GordieHowe.QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : V2WalletWireSignedRows.ACert) (h : V2WalletWireSignedRows.HCert)
    (sealBytes : Fin 32 → GordieHowe.QROM.Byte)
    (hbytes : List.ofFn (V2WalletWirePublicControls.decodedPacket P bits) =
      V2WalletWireSignedRows.signedBytes seed phase a h sealBytes) :
    aHVector a = fun i : Fin 8464 => V2WalletWirePublicControls.decodedPacket P bits
      ⟨32 + phase.bytes.length + before 16 aOuter + i.val, by
        have hs := congrArg List.length hbytes
        simp only [List.length_ofFn, V2WalletWireSignedRows.signedBytes,
          List.length_append] at hs
        have hr := a_responseSlice a
        have hbefore : before 16 aOuter = 6512 := by decide
        have hb : before 16 aOuter + 8464 ≤ a.section.length := by
          simp [checkedSlice] at hr
          omega
        have := i.isLt
        omega⟩ := by
  funext i
  have hA : List.ofFn (V2WalletWirePublicControls.decodedPacket P bits) =
      (List.ofFn seed ++ phase.bytes) ++ a.section ++
        (h.section ++ List.ofFn sealBytes) := by
    simpa only [V2WalletWireSignedRows.signedBytes,
      List.append_assoc] using hbytes
  have hs : checkedSlice a.section (before 16 aOuter) 8464 =
      some (List.ofFn (aHVector a)) := by
    simpa only [aHVector_bytes, show 529 * 16 = 8464 by decide] using
      a_responseSlice a
  obtain ⟨hi, he⟩ := decoded_slice_of_concat P bits
    (List.ofFn seed ++ phase.bytes) a.section
    (h.section ++ List.ofFn sealBytes) (before 16 aOuter) 8464
    (aHVector a) hA hs i
  simpa only [List.length_append, List.length_ofFn, Nat.add_assoc] using he.symm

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

set_option maxRecDepth 4096 in
theorem roots_only_typed_bytes {F : Type} [Field F] [DecidableEq F]
    (P : ℕ) (bits : BitPos P → F)
    (seed : Fin 32 → GordieHowe.QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : V2WalletWireSignedRows.ACert) (h : V2WalletWireSignedRows.HCert)
    (sealBytes : Fin 32 → GordieHowe.QROM.Byte)
    (pk : Fin 1312 → GordieHowe.QROM.Byte)
    (id : Fin 32 → GordieHowe.QROM.Byte)
    (disclosedA disclosedH : Fin 32 → GordieHowe.QROM.Byte)
    (hbytes : List.ofFn (V2WalletWirePublicControls.decodedPacket P bits) =
      V2WalletWireSignedRows.signedBytes seed phase a h sealBytes)
    (hra : row 32 (by decide) disclosedA (lanePacketBit P bits)
      (8 * aStart (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)) = 0)
    (hrh : row 32 (by decide) disclosedH (lanePacketBit P bits)
      (8 * hStart (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
        a.section) = 0) :
    aPreimage (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
      (pkIdStatement pk id) SignedPaymentRelease.system =
      some (aPrefix (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
        pk id disclosedA disclosedH) := by
  let packet := V2WalletWireSignedRows.signedPacket seed phase a h sealBytes
  have hlen : P = 32 + phase.bytes.length + a.section.length +
      h.section.length + 32 := by
    have hs := congrArg List.length hbytes
    simpa only [List.length_ofFn, V2WalletWireSignedRows.signedBytes,
      List.length_append] using hs
  have hA : rootOffset 16 aOuter + 32 ≤ a.section.length := by
    have hr := V2SignedOpeningDisclosure.a_rootSlice_cert a
    have hroot : rootOffset 16 aOuter = 464 := by decide
    simp [checkedSlice] at hr
    omega
  have hH : rootOffset 16 hOuter + 32 ≤ h.section.length := by
    have hr := V2SignedOpeningDisclosure.h_rootSlice_cert h
    have hroot : rootOffset 16 hOuter = 1008 := by decide
    simp [checkedSlice] at hr
    omega
  have hbA : aStart packet + 32 ≤ P := by
    simp only [aStart, packet, V2WalletWireSignedRows.signedPacket]
    omega
  have hbH : hStart packet a.section + 32 ≤ P := by
    simp only [hStart, packet, V2WalletWireSignedRows.signedPacket]
    omega
  have hdA : a.root = fun i : Fin 32 =>
      V2WalletWirePublicControls.decodedPacket P bits
        ⟨aStart packet + i.val, by have := i.isLt; omega⟩ := by
    simpa only [aStart, packet, V2WalletWireSignedRows.signedPacket] using
      decoded_a_root P bits seed phase a h sealBytes hbytes
  have hdH : h.root = fun i : Fin 32 =>
      V2WalletWirePublicControls.decodedPacket P bits
        ⟨hStart packet a.section + i.val, by have := i.isLt; omega⟩ := by
    simpa only [hStart, packet, V2WalletWireSignedRows.signedPacket] using
      decoded_h_root P bits seed phase a h sealBytes hbytes
  exact roots_only_copied P bits packet pk id a.section h.section
    a.root h.root disclosedA disclosedH
    (by rfl) (by rfl)
    (V2SignedOpeningDisclosure.a_rootSlice_cert a)
    (V2SignedOpeningDisclosure.h_rootSlice_cert h)
    hbA hbH hdA hdH hra hrh

set_option maxRecDepth 4096 in
theorem both_keys_typed_bytes {F : Type} [Field F] [DecidableEq F]
    (P : ℕ) (bits : BitPos P → F)
    (seed : Fin 32 → GordieHowe.QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : V2WalletWireSignedRows.ACert) (h : V2WalletWireSignedRows.HCert)
    (sealBytes : Fin 32 → GordieHowe.QROM.Byte)
    (pk : Fin 1312 → GordieHowe.QROM.Byte)
    (id : Fin 32 → GordieHowe.QROM.Byte)
    (disclosedA disclosedH : Fin 32 → GordieHowe.QROM.Byte)
    (disclosedResponse : Fin 8464 → GordieHowe.QROM.Byte)
    (pHH pPhase : List GordieHowe.QROM.Byte)
    (hbytes : List.ofFn (V2WalletWirePublicControls.decodedPacket P bits) =
      V2WalletWireSignedRows.signedBytes seed phase a h sealBytes)
    (hra : row 32 (by decide) disclosedA (lanePacketBit P bits)
      (8 * aStart (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)) = 0)
    (hrh : row 32 (by decide) disclosedH (lanePacketBit P bits)
      (8 * hStart (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
        a.section) = 0)
    (hrows : ∀ c : Fin (chunkCount 8464),
      row (chunkSize 8464 c.val) (Nat.min_le_left _ _)
        (chunkBytes 8464 disclosedResponse c) (lanePacketBit P bits)
        (8 * responseStart
          (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes) +
          8 * 32 * c.val) = 0)
    (hhh : afterHH (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
      (hPrefix (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
        pk id disclosedA disclosedH disclosedResponse) = some pHH)
    (hp : afterPhase (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
      pHH = some pPhase) :
    aPreimage (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
      (pkIdStatement pk id) SignedPaymentRelease.system =
        some (aPrefix (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
          pk id disclosedA disclosedH) ∧
    hPreimage (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
      (pkIdStatement pk id) SignedPaymentRelease.system =
        some (hPrefix (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
          pk id disclosedA disclosedH disclosedResponse) ∧
    V2SignedBatchDigest.physicalDigests
      (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
      (pkIdStatement pk id) SignedPaymentRelease.system =
        some (V2WalletHash.SHA256.digest
          (aPrefix (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
            pk id disclosedA disclosedH),
          V2WalletHash.SHA256.digest
          (hPrefix (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
            pk id disclosedA disclosedH disclosedResponse)) := by
  let packet := V2WalletWireSignedRows.signedPacket seed phase a h sealBytes
  have hlen : P = 32 + phase.bytes.length + a.section.length +
      h.section.length + 32 := by
    have hs := congrArg List.length hbytes
    simpa only [List.length_ofFn, V2WalletWireSignedRows.signedBytes,
      List.length_append] using hs
  have hA : rootOffset 16 aOuter + 32 ≤ a.section.length := by
    have hr := V2SignedOpeningDisclosure.a_rootSlice_cert a
    have hroot : rootOffset 16 aOuter = 464 := by decide
    simp [checkedSlice] at hr
    omega
  have hH : rootOffset 16 hOuter + 32 ≤ h.section.length := by
    have hr := V2SignedOpeningDisclosure.h_rootSlice_cert h
    have hroot : rootOffset 16 hOuter = 1008 := by decide
    simp [checkedSlice] at hr
    omega
  have hR : before 16 aOuter + 8464 ≤ a.section.length := by
    exact checkedSlice_some_bound (a_responseSlice a)
  have hbA : aStart packet + 32 ≤ P := by
    simp only [aStart, packet, V2WalletWireSignedRows.signedPacket]
    omega
  have hbH : hStart packet a.section + 32 ≤ P := by
    simp only [hStart, packet, V2WalletWireSignedRows.signedPacket]
    omega
  have hbR : responseStart packet + 8464 ≤ P := by
    simp only [responseStart, packet, V2WalletWireSignedRows.signedPacket]
    omega
  have hdA : a.root = fun i : Fin 32 =>
      V2WalletWirePublicControls.decodedPacket P bits
        ⟨aStart packet + i.val, by have := i.isLt; omega⟩ := by
    simpa only [aStart, packet, V2WalletWireSignedRows.signedPacket] using
      decoded_a_root P bits seed phase a h sealBytes hbytes
  have hdH : h.root = fun i : Fin 32 =>
      V2WalletWirePublicControls.decodedPacket P bits
        ⟨hStart packet a.section + i.val, by have := i.isLt; omega⟩ := by
    simpa only [hStart, packet, V2WalletWireSignedRows.signedPacket] using
      decoded_h_root P bits seed phase a h sealBytes hbytes
  have hdR : aHVector a = fun i : Fin 8464 =>
      V2WalletWirePublicControls.decodedPacket P bits
        ⟨responseStart packet + i.val, by have := i.isLt; omega⟩ := by
    simpa only [responseStart, packet, V2WalletWireSignedRows.signedPacket] using
      decoded_a_response P bits seed phase a h sealBytes hbytes
  have hsR : checkedSlice a.section (before 16 aOuter) (529 * 16) =
      some (List.ofFn (aHVector a)) := by
    simpa only [aHVector_bytes] using a_responseSlice a
  exact both_keys_copied P bits packet pk id a.section h.section
    a.root h.root disclosedA disclosedH (aHVector a) disclosedResponse
    pHH pPhase (by rfl) (by rfl)
    (V2SignedOpeningDisclosure.a_rootSlice_cert a)
    (V2SignedOpeningDisclosure.h_rootSlice_cert h)
    hsR hbA hbH hbR hdA hdH hdR hra hrh hrows hhh hp

/-- Every honest disclosed chunk satisfies its native packed pin equation.
This is the reverse direction of the exact byte equivalence used above. -/
theorem honest_pin_row {F : Type} [Field F] [DecidableEq F]
    (P start n : ℕ) (hn : n ≤ 32) (bits : BitPos P → F)
    (hbound : start + n ≤ P) :
    row n hn (fun i : Fin n => V2WalletWirePublicControls.decodedPacket P bits
        ⟨start + i.val, by have := i.isLt; omega⟩)
      (lanePacketBit P bits) (8 * start) = 0 := by
  apply (row_zero_iff_physical_bytes n hn _ _ (lanePacketBit P bits)
    (8 * start) (lanePacketBit_packetAt P start n bits hbound)).mpr
  rfl

theorem honest_response_rows {F : Type} [Field F] [DecidableEq F]
    (P start n : ℕ) (bits : BitPos P → F)
    (hbound : start + n ≤ P) :
    ∀ c : Fin (chunkCount n),
      row (chunkSize n c.val) (Nat.min_le_left _ _)
        (chunkBytes n (fun i : Fin n =>
          V2WalletWirePublicControls.decodedPacket P bits
            ⟨start + i.val, by have := i.isLt; omega⟩) c)
        (lanePacketBit P bits) (8 * start + 8 * 32 * c.val) = 0 := by
  intro c
  apply (row_zero_iff_physical_bytes (chunkSize n c.val)
    (Nat.min_le_left _ _) _ _ (lanePacketBit P bits)
    (8 * start + 8 * 32 * c.val)
    (lanePacketBit_chunk_packetAt P start n bits hbound c)).mpr
  rfl

set_option maxRecDepth 4096 in
theorem both_keys_typed_honest {F : Type} [Field F] [DecidableEq F]
    (P : ℕ) (bits : BitPos P → F)
    (seed : Fin 32 → GordieHowe.QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : V2WalletWireSignedRows.ACert) (h : V2WalletWireSignedRows.HCert)
    (sealBytes : Fin 32 → GordieHowe.QROM.Byte)
    (pk : Fin 1312 → GordieHowe.QROM.Byte)
    (id : Fin 32 → GordieHowe.QROM.Byte)
    (pHH pPhase : List GordieHowe.QROM.Byte)
    (hbytes : List.ofFn (V2WalletWirePublicControls.decodedPacket P bits) =
      V2WalletWireSignedRows.signedBytes seed phase a h sealBytes)
    (hhh : afterHH (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
      (hPrefix (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
        pk id a.root h.root (aHVector a)) = some pHH)
    (hp : afterPhase (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
      pHH = some pPhase) :
    aPreimage (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
      (pkIdStatement pk id) SignedPaymentRelease.system =
        some (aPrefix (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
          pk id a.root h.root) ∧
    hPreimage (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
      (pkIdStatement pk id) SignedPaymentRelease.system =
        some (hPrefix (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
          pk id a.root h.root (aHVector a)) ∧
    V2SignedBatchDigest.physicalDigests
      (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
      (pkIdStatement pk id) SignedPaymentRelease.system =
        some (V2WalletHash.SHA256.digest
          (aPrefix (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
            pk id a.root h.root),
          V2WalletHash.SHA256.digest
          (hPrefix (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
            pk id a.root h.root (aHVector a))) := by
  let packet := V2WalletWireSignedRows.signedPacket seed phase a h sealBytes
  have hlen : P = 32 + phase.bytes.length + a.section.length +
      h.section.length + 32 := by
    have hs := congrArg List.length hbytes
    simpa only [List.length_ofFn, V2WalletWireSignedRows.signedBytes,
      List.length_append] using hs
  have hA := checkedSlice_some_bound (V2SignedOpeningDisclosure.a_rootSlice_cert a)
  have hH := checkedSlice_some_bound (V2SignedOpeningDisclosure.h_rootSlice_cert h)
  have hR := checkedSlice_some_bound (a_responseSlice a)
  have hoA : rootOffset 16 aOuter = 464 := by decide
  have hoH : rootOffset 16 hOuter = 1008 := by decide
  have hbefore : before 16 aOuter = 6512 := by decide
  have hbA : aStart packet + 32 ≤ P := by
    simp only [aStart, packet, V2WalletWireSignedRows.signedPacket]
    omega
  have hbH : hStart packet a.section + 32 ≤ P := by
    simp only [hStart, packet, V2WalletWireSignedRows.signedPacket]
    omega
  have hbR : responseStart packet + 8464 ≤ P := by
    simp only [responseStart, packet, V2WalletWireSignedRows.signedPacket]
    omega
  have hdA : a.root = fun i : Fin 32 =>
      V2WalletWirePublicControls.decodedPacket P bits
        ⟨aStart packet + i.val, by have := i.isLt; omega⟩ := by
    simpa only [aStart, packet, V2WalletWireSignedRows.signedPacket] using
      decoded_a_root P bits seed phase a h sealBytes hbytes
  have hdH : h.root = fun i : Fin 32 =>
      V2WalletWirePublicControls.decodedPacket P bits
        ⟨hStart packet a.section + i.val, by have := i.isLt; omega⟩ := by
    simpa only [hStart, packet, V2WalletWireSignedRows.signedPacket] using
      decoded_h_root P bits seed phase a h sealBytes hbytes
  have hdR : aHVector a = fun i : Fin 8464 =>
      V2WalletWirePublicControls.decodedPacket P bits
        ⟨responseStart packet + i.val, by have := i.isLt; omega⟩ := by
    simpa only [responseStart, packet, V2WalletWireSignedRows.signedPacket] using
      decoded_a_response P bits seed phase a h sealBytes hbytes
  have hra : row 32 (by decide) a.root (lanePacketBit P bits)
      (8 * aStart packet) = 0 := by
    rw [hdA]
    exact honest_pin_row P (aStart packet) 32 (by decide) bits hbA
  have hrh : row 32 (by decide) h.root (lanePacketBit P bits)
      (8 * hStart packet a.section) = 0 := by
    rw [hdH]
    exact honest_pin_row P (hStart packet a.section) 32 (by decide) bits hbH
  have hrows : ∀ c : Fin (chunkCount 8464),
      row (chunkSize 8464 c.val) (Nat.min_le_left _ _)
        (chunkBytes 8464 (aHVector a) c) (lanePacketBit P bits)
        (8 * responseStart packet + 8 * 32 * c.val) = 0 := by
    rw [hdR]
    exact honest_response_rows P (responseStart packet) 8464 bits hbR
  exact both_keys_typed_bytes P bits seed phase a h sealBytes pk id
    a.root h.root (aHVector a) pHH pPhase hbytes hra hrh hrows hhh hp

set_option maxRecDepth 4096 in
/-- Release disclosure from the actual copied ordered block lane. The typed
serialization is connected by the finite linear copy system, so no separate
slice or packet-byte equality is assumed here. -/
theorem roots_only_of_copy {F : Type} [Field F] [DecidableEq F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (cells : (Fin (m * 32) × Fin 8) → F) (j : Fin B)
    (seed : Fin 32 → GordieHowe.QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : V2WalletWireSignedRows.ACert) (h : V2WalletWireSignedRows.HCert)
    (sealBytes : Fin 32 → GordieHowe.QROM.Byte)
    (pk : Fin 1312 → GordieHowe.QROM.Byte)
    (id : Fin 32 → GordieHowe.QROM.Byte)
    (disclosedA disclosedH : Fin 32 → GordieHowe.QROM.Byte)
    (hsize : (V2WalletWireSignedRows.signedBytes seed phase a h sealBytes).length =
      (len j).val)
    (v : V2WalletWireSignedCopy.CopyCell (len j).val → F)
    (hcopy : (V2WalletWireSignedCopy.circuit F (len j).val).Holds v)
    (hsource : ∀ z, v (.inl z) =
      V2WalletWirePublicBlock.laneCells len
        (cells ∘ V2WalletWirePublicBlock.blockSlotCell len fits) j z)
    (hcert : ∀ z, v (.inr z) =
      V2WalletWirePublicControls.packetBits (len j).val
        (V2WalletWireSignedCopy.certifiedPacket (len j).val
          (V2WalletWireSignedRows.signedBytes seed phase a h sealBytes) hsize) z)
    (hra : row 32 (by decide) disclosedA
      (lanePacketBit (len j).val (V2WalletWirePublicBlock.laneCells len
        (cells ∘ V2WalletWirePublicBlock.blockSlotCell len fits) j))
      (8 * aStart (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)) = 0)
    (hrh : row 32 (by decide) disclosedH
      (lanePacketBit (len j).val (V2WalletWirePublicBlock.laneCells len
        (cells ∘ V2WalletWirePublicBlock.blockSlotCell len fits) j))
      (8 * hStart (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
        a.section) = 0) :
    aPreimage (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
      (pkIdStatement pk id) SignedPaymentRelease.system =
      some (aPrefix (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
        pk id disclosedA disclosedH) := by
  exact roots_only_typed_bytes (len j).val
    (V2WalletWirePublicBlock.laneCells len
      (cells ∘ V2WalletWirePublicBlock.blockSlotCell len fits) j)
    seed phase a h sealBytes pk id disclosedA disclosedH
    (V2WalletWireSignedCopy.signedBytes_of_copy len fits cells j seed phase a h
      sealBytes hsize v hcopy hsource hcert) hra hrh

set_option maxRecDepth 4096 in
theorem both_keys_of_copy {F : Type} [Field F] [DecidableEq F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (cells : (Fin (m * 32) × Fin 8) → F) (j : Fin B)
    (seed : Fin 32 → GordieHowe.QROM.Byte)
    (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : V2WalletWireSignedRows.ACert) (h : V2WalletWireSignedRows.HCert)
    (sealBytes : Fin 32 → GordieHowe.QROM.Byte)
    (pk : Fin 1312 → GordieHowe.QROM.Byte)
    (id : Fin 32 → GordieHowe.QROM.Byte)
    (disclosedA disclosedH : Fin 32 → GordieHowe.QROM.Byte)
    (disclosedResponse : Fin 8464 → GordieHowe.QROM.Byte)
    (pHH pPhase : List GordieHowe.QROM.Byte)
    (hsize : (V2WalletWireSignedRows.signedBytes seed phase a h sealBytes).length =
      (len j).val)
    (v : V2WalletWireSignedCopy.CopyCell (len j).val → F)
    (hcopy : (V2WalletWireSignedCopy.circuit F (len j).val).Holds v)
    (hsource : ∀ z, v (.inl z) =
      V2WalletWirePublicBlock.laneCells len
        (cells ∘ V2WalletWirePublicBlock.blockSlotCell len fits) j z)
    (hcert : ∀ z, v (.inr z) =
      V2WalletWirePublicControls.packetBits (len j).val
        (V2WalletWireSignedCopy.certifiedPacket (len j).val
          (V2WalletWireSignedRows.signedBytes seed phase a h sealBytes) hsize) z)
    (hra : row 32 (by decide) disclosedA
      (lanePacketBit (len j).val (V2WalletWirePublicBlock.laneCells len
        (cells ∘ V2WalletWirePublicBlock.blockSlotCell len fits) j))
      (8 * aStart (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)) = 0)
    (hrh : row 32 (by decide) disclosedH
      (lanePacketBit (len j).val (V2WalletWirePublicBlock.laneCells len
        (cells ∘ V2WalletWirePublicBlock.blockSlotCell len fits) j))
      (8 * hStart (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
        a.section) = 0)
    (hrows : ∀ c : Fin (chunkCount 8464),
      row (chunkSize 8464 c.val) (Nat.min_le_left _ _)
        (chunkBytes 8464 disclosedResponse c)
        (lanePacketBit (len j).val (V2WalletWirePublicBlock.laneCells len
          (cells ∘ V2WalletWirePublicBlock.blockSlotCell len fits) j))
        (8 * responseStart
          (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes) +
          8 * 32 * c.val) = 0)
    (hhh : afterHH (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
      (hPrefix (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
        pk id disclosedA disclosedH disclosedResponse) = some pHH)
    (hp : afterPhase (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
      pHH = some pPhase) :
    aPreimage (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
      (pkIdStatement pk id) SignedPaymentRelease.system =
        some (aPrefix (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
          pk id disclosedA disclosedH) ∧
    hPreimage (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
      (pkIdStatement pk id) SignedPaymentRelease.system =
        some (hPrefix (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
          pk id disclosedA disclosedH disclosedResponse) ∧
    V2SignedBatchDigest.physicalDigests
      (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
      (pkIdStatement pk id) SignedPaymentRelease.system =
        some (V2WalletHash.SHA256.digest
          (aPrefix (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
            pk id disclosedA disclosedH),
          V2WalletHash.SHA256.digest
          (hPrefix (V2WalletWireSignedRows.signedPacket seed phase a h sealBytes)
            pk id disclosedA disclosedH disclosedResponse)) := by
  exact both_keys_typed_bytes (len j).val
    (V2WalletWirePublicBlock.laneCells len
      (cells ∘ V2WalletWirePublicBlock.blockSlotCell len fits) j)
    seed phase a h sealBytes pk id disclosedA disclosedH disclosedResponse
    pHH pPhase
    (V2WalletWireSignedCopy.signedBytes_of_copy len fits cells j seed phase a h
      sealBytes hsize v hcopy hsource hcert)
    hra hrh hrows hhh hp

end GordieHowe.Folding.SignedPaymentBatchDisclosureCopied
