-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireColumnRS

@[expose] public section

/-! Constructive native component parsing from independently certified
fixed-width fields, alternating column rows, and sibling bytes. -/

namespace GordieHowe.Folding.V2WalletWireParseRows

open GordieHowe.Folding.V2WalletWire
open GordieHowe.Folding.V2WalletWireColumnRS
open GordieHowe.Folding.V2ResponseReplay
open GordieHowe.Folding.V2WalletWirePublicLayout
open GordieHowe.Folding.V2WalletWirePublicRunReader
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireOuter
open GordieHowe.SPBCS

abbrev Byte := GordieHowe.QROM.Byte

def proofOfList (bytes : List Byte) : ByteArray :=
  ByteArray.mk ((bytes.map UInt8.ofFin).toArray)

theorem proofOfList_bytes (bytes : List Byte) :
    (proofOfList bytes).data.toList.map UInt8.toFin = bytes := by
  simp [proofOfList, List.map_map, Function.comp_def]

theorem proof_eq_proofOfList (proof : ByteArray) (bytes : List Byte)
    (h : proof.data.toList.map UInt8.toFin = bytes) :
    proof = proofOfList bytes := by
  have hraw : proof.data.toList = bytes.map UInt8.ofFin := by
    have hm := congrArg (List.map UInt8.ofFin) h
    simpa [List.map_map, Function.comp_def] using hm
  apply ByteArray.ext
  apply Array.toList_inj.mp
  simpa [proofOfList] using hraw

def componentBytes {K : Type} [Field K] [DecidableEq K] {fb sb : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (L : Layout)
    (pre : Fin L.before → Byte)
    (responses : Responses K L.block L.polyS L.nk)
    (quad0 : Fin L.quad0 → K) (quad2 : Fin L.quad2 → K)
    (nonces : Fin (L.nreq * L.saltBytes) → Byte)
    {runs : List (Fin (2^32))}
    (rows : RunRows FB SB (2^25 - 1)
      (L.nreq * L.sentRows + 1) (L.nreq * L.sentRows)
      false true 0 runs)
    (siblings : Fin (2^32))
    (digest : Fin (siblings.val * L.digestBytes) → Byte)
    (tail : List Byte) : List Byte :=
  List.ofFn pre ++ (responseCodec FB L.block L.polyS L.nk).ser responses ++
    (rawFieldArray FB L.quad0).ser quad0 ++
    (rawFieldArray FB L.quad2).ser quad2 ++
    List.ofFn nonces ++ rows.bytes ++ u32Bytes siblings ++
    List.ofFn digest ++ tail

def componentTail {K : Type} [Field K] [DecidableEq K] {fb sb : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (L : Layout)
    (responses : Responses K L.block L.polyS L.nk)
    (quad0 : Fin L.quad0 → K) (quad2 : Fin L.quad2 → K)
    (nonces : Fin (L.nreq * L.saltBytes) → Byte)
    {runs : List (Fin (2^32))}
    (rows : RunRows FB SB (2^25 - 1)
      (L.nreq * L.sentRows + 1) (L.nreq * L.sentRows)
      false true 0 runs)
    (siblings : Fin (2^32))
    (digest : Fin (siblings.val * L.digestBytes) → Byte)
    (tail : List Byte) : List Byte :=
  (responseCodec FB L.block L.polyS L.nk).ser responses ++
    (rawFieldArray FB L.quad0).ser quad0 ++
    (rawFieldArray FB L.quad2).ser quad2 ++
    List.ofFn nonces ++ rows.bytes ++ u32Bytes siblings ++
    List.ofFn digest ++ tail

theorem componentBytes_eq_pre_append {K : Type} [Field K] [DecidableEq K]
    {fb sb : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (L : Layout) (pre : Fin L.before → Byte)
    (responses : Responses K L.block L.polyS L.nk)
    (quad0 : Fin L.quad0 → K) (quad2 : Fin L.quad2 → K)
    (nonces : Fin (L.nreq * L.saltBytes) → Byte)
    {runs : List (Fin (2^32))}
    (rows : RunRows FB SB (2^25 - 1)
      (L.nreq * L.sentRows + 1) (L.nreq * L.sentRows)
      false true 0 runs)
    (siblings : Fin (2^32))
    (digest : Fin (siblings.val * L.digestBytes) → Byte)
    (tail : List Byte) :
    componentBytes FB SB L pre responses quad0 quad2 nonces rows
      siblings digest tail =
      List.ofFn pre ++ componentTail FB SB L responses quad0 quad2 nonces
        rows siblings digest tail := by
  simp [componentBytes, componentTail, List.append_assoc]

theorem componentBytes_tail_append {K : Type} [Field K] [DecidableEq K]
    {fb sb : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (L : Layout) (pre : Fin L.before → Byte)
    (responses : Responses K L.block L.polyS L.nk)
    (quad0 : Fin L.quad0 → K) (quad2 : Fin L.quad2 → K)
    (nonces : Fin (L.nreq * L.saltBytes) → Byte)
    {runs : List (Fin (2^32))}
    (rows : RunRows FB SB (2^25 - 1)
      (L.nreq * L.sentRows + 1) (L.nreq * L.sentRows)
      false true 0 runs)
    (siblings : Fin (2^32))
    (digest : Fin (siblings.val * L.digestBytes) → Byte)
    (tail : List Byte) :
    componentBytes FB SB L pre responses quad0 quad2 nonces rows
      siblings digest tail =
      componentBytes FB SB L pre responses quad0 quad2 nonces rows
        siblings digest [] ++ tail := by
  simp [componentBytes, List.append_assoc]

/-- Native `parse` succeeds from independently verified row certificates.
No `parse` or `readRuns` success is assumed. The parsed columns are exactly
the certified rows and the remainder is the supplied next-domain suffix. -/
theorem parse_componentBytes {K : Type} [Field K] [DecidableEq K]
    {fb sb : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (L : Layout)
    (pre : Fin L.before → Byte)
    (responses : Responses K L.block L.polyS L.nk)
    (quad0 : Fin L.quad0 → K) (quad2 : Fin L.quad2 → K)
    (nonces : Fin (L.nreq * L.saltBytes) → Byte)
    {runs : List (Fin (2^32))}
    (rows : RunRows FB SB (2^25 - 1)
      (L.nreq * L.sentRows + 1) (L.nreq * L.sentRows)
      false true 0 runs)
    (siblings : Fin (2^32))
    (hvalid : validSiblingCount L siblings.val = true)
    (digest : Fin (siblings.val * L.digestBytes) → Byte)
    (tail : List Byte) :
    V2WalletWire.parse FB SB L false
      (proofOfList (componentBytes FB SB L pre responses quad0 quad2
        nonces rows siblings digest tail)) =
      some ⟨responses, quad0, quad2, nonces, rows.values,
        siblings.val, some digest, tail⟩ := by
  have hresp : readResponses FB L
      (proofOfList (componentBytes FB SB L pre responses quad0 quad2
        nonces rows siblings digest tail)) =
      some (responses,
        (rawFieldArray FB L.quad0).ser quad0 ++
        (rawFieldArray FB L.quad2).ser quad2 ++
        List.ofFn nonces ++ rows.bytes ++ u32Bytes siblings ++
        List.ofFn digest ++ tail) := by
    simp [readResponses, proofOfList_bytes, componentBytes,
      Enc.takeFin_append, (responseCodec FB L.block L.polyS L.nk).parse_ser,
      List.append_assoc]
  simp [V2WalletWire.parse, hresp, (rawFieldArray FB L.quad0).parse_ser,
    (rawFieldArray FB L.quad2).parse_ser, Enc.takeFin_append,
    readRuns_of_rows, u32Bytes_read, hvalid]

/-- The same completeness result for an arbitrary original physical proof
whose bytes are identified with the independently certified component
sections. This is the handoff from committed packet slots to the parser. -/
theorem parse_physical_component {K : Type} [Field K] [DecidableEq K]
    {fb sb : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (L : Layout) (proof : ByteArray)
    (pre : Fin L.before → Byte)
    (responses : Responses K L.block L.polyS L.nk)
    (quad0 : Fin L.quad0 → K) (quad2 : Fin L.quad2 → K)
    (nonces : Fin (L.nreq * L.saltBytes) → Byte)
    {runs : List (Fin (2^32))}
    (rows : RunRows FB SB (2^25 - 1)
      (L.nreq * L.sentRows + 1) (L.nreq * L.sentRows)
      false true 0 runs)
    (siblings : Fin (2^32))
    (hvalid : validSiblingCount L siblings.val = true)
    (digest : Fin (siblings.val * L.digestBytes) → Byte)
    (tail : List Byte)
    (hbytes : proof.data.toList.map UInt8.toFin =
      componentBytes FB SB L pre responses quad0 quad2
        nonces rows siblings digest tail) :
    V2WalletWire.parse FB SB L false proof =
      some ⟨responses, quad0, quad2, nonces, rows.values,
        siblings.val, some digest, tail⟩ := by
  rw [proof_eq_proofOfList proof _ hbytes]
  exact parse_componentBytes FB SB L pre responses quad0 quad2
    nonces rows siblings hvalid digest tail

/-- In a signed wallet, the component is an exact suffix of the original
length-framed packet. A section equality at that public start therefore
discharges the native component parser without a parser-success premise. -/
theorem parse_packet_component {K : Type} [Field K] [DecidableEq K]
    {fb sb P : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : SubfieldReader K sb)
    (L : Layout) (packet : Fin P → Byte) (start : ℕ)
    (pre : Fin L.before → Byte)
    (responses : Responses K L.block L.polyS L.nk)
    (quad0 : Fin L.quad0 → K) (quad2 : Fin L.quad2 → K)
    (nonces : Fin (L.nreq * L.saltBytes) → Byte)
    {runs : List (Fin (2^32))}
    (rows : RunRows FB SB (2^25 - 1)
      (L.nreq * L.sentRows + 1) (L.nreq * L.sentRows)
      false true 0 runs)
    (siblings : Fin (2^32))
    (hvalid : validSiblingCount L siblings.val = true)
    (digest : Fin (siblings.val * L.digestBytes) → Byte)
    (tail : List Byte)
    (hbytes : (List.ofFn packet).drop start =
      componentBytes FB SB L pre responses quad0 quad2
        nonces rows siblings digest tail) :
    V2WalletWire.parse FB SB L false (localProof packet start) =
      some ⟨responses, quad0, quad2, nonces, rows.values,
        siblings.val, some digest, tail⟩ := by
  apply parse_physical_component FB SB L (localProof packet start)
    pre responses quad0 quad2 nonces rows siblings hvalid digest tail
  rw [localProof_bytes]
  exact hbytes

/-- A constructed parser result whose remainder is an actual suffix passes
the native consumed-prefix consistency check. -/
theorem parseWithPrefix_of_parse_suffix {K : Type} [Field K] [DecidableEq K]
    {fb sb : ℕ} (FB : Codec.FieldBytes K fb)
    (SB : SubfieldReader K sb) (L : Layout)
    (proof : ByteArray) (p : Parsed K L)
    (hparse : V2WalletWire.parse FB SB L false proof = some p)
    (front : List Byte)
    (hbytes : proof.data.toList.map UInt8.toFin = front ++ p.remainder) :
    parseWithPrefix FB SB L false proof = some (front, p) := by
  simp [parseWithPrefix, hparse, hbytes]

/-- Structural completion of the native two-domain packet reader from
independent phase and component successes on the exact original suffixes. -/
theorem readPacket_two_of_sections (k : ℕ)
    (readMessages readerA readerH : DomainReader)
    (seed sealBytes : Fin k → Byte)
    (messages aSection hSection : List Byte)
    (hmsg : readMessages
      (messages ++ aSection ++ hSection ++ List.ofFn sealBytes) =
        some (aSection ++ hSection ++ List.ofFn sealBytes))
    (ha : readerA (aSection ++ hSection ++ List.ofFn sealBytes) =
      some (hSection ++ List.ofFn sealBytes))
    (hh : readerH (hSection ++ List.ofFn sealBytes) =
      some (List.ofFn sealBytes)) :
    readPacket k readMessages [readerA, readerH]
      (proofOfList (List.ofFn seed ++ messages ++ aSection ++
        hSection ++ List.ofFn sealBytes)) =
      some ⟨seed, messages, [aSection, hSection], sealBytes⟩ := by
  simp only [List.append_assoc] at hmsg ha hh
  simp [readPacket, proofOfList_bytes, Enc.takeFin_append,
    readSections, hmsg, ha, hh, List.append_assoc]
  have hseal : Enc.takeFin k (List.ofFn sealBytes) =
      some (sealBytes, []) := by
    simpa only [List.append_nil] using Enc.takeFin_append sealBytes []
  rw [hseal]
  simp

end GordieHowe.Folding.V2WalletWireParseRows
