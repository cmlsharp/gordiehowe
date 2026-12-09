-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireSignedRows
public import GordieHowe.ProofSystem.Folding.V2SignedSolvePart

@[expose] public section

/-! Original signed packet byte addresses for one H Merkle opening. -/

namespace GordieHowe.Folding.V2WalletWireHLeafPacket

open GordieHowe.QROM GordieHowe.SPBCS
open V2WalletWireSigned V2WalletWireSignedRows V2WalletWireOuterRows
open V2WalletWirePhaseRows
open V2WalletWireParseRows V2WalletWireBlockPorts V2WalletWirePublicBlock
open V2WalletWirePublicControls
open WalletBlockRouting

abbrev Byte := GordieHowe.QROM.Byte

/-- H's 6,800 outer bytes and both native response arrays precede its 2,176
nonce bytes. -/
def hNoncePrefix (h : HCert) : List Byte :=
  List.ofFn (outerVector Codec.FieldBytes.gf2_128 hOuter
    h.batch h.mu h.advice h.gkr h.root h.sumcheck h.packed h.extension) ++
  (V2ResponseReplay.responseCodec Codec.FieldBytes.gf2_128
    (LayoutOf 16 hOuter hLayout).block
    (LayoutOf 16 hOuter hLayout).polyS
    (LayoutOf 16 hOuter hLayout).nk).ser h.responses ++
  (V2ResponseReplay.rawFieldArray Codec.FieldBytes.gf2_128
    (LayoutOf 16 hOuter hLayout).quad0).ser h.quad0 ++
  (V2ResponseReplay.rawFieldArray Codec.FieldBytes.gf2_128
    (LayoutOf 16 hOuter hLayout).quad2).ser h.quad2

theorem hNoncePrefix_length (h : HCert) :
    (hNoncePrefix h).length = 28496 := by
  simp [hNoncePrefix, V2WalletWirePublicRunReader.responseCodec_bytes,
    V2WalletWirePublicRunReader.rawFieldArray_bytes,
    LayoutOf]
  norm_num [V2WalletWireOuter.componentLayout, V2WalletWireOuter.before,
    V2WalletWireOuter.rootOffset, V2WalletWireOuter.preludeFields,
    V2WalletWireOuter.sumcheckFields, hOuter, hLayout]

theorem h_section_nonce_split (h : HCert) :
    h.section = hNoncePrefix h ++ List.ofFn h.nonces ++
      (h.rows.bytes ++ V2WalletWirePublicLayout.u32Bytes h.siblings ++
        List.ofFn h.digest) := by
  simp [DomainCert.section, V2WalletWireParseRows.componentBytes,
    hNoncePrefix, List.append_assoc]
  rfl

theorem h_section_nonce_byte (h : HCert)
    (i : Fin ((LayoutOf 16 hOuter hLayout).nreq *
      (LayoutOf 16 hOuter hLayout).saltBytes)) :
    h.section.getD (28496 + i.val) 0 = h.nonces i := by
  rw [h_section_nonce_split]
  rw [← hNoncePrefix_length h]
  rw [getD_middle]
  · rw [List.getD_eq_getElem (l := List.ofFn h.nonces) (d := (0 : Byte))
      (n := i.val) (by simp)]
    simp
  · simpa using i.isLt

theorem h_section_nonce_bound (h : HCert)
    (i : Fin ((LayoutOf 16 hOuter hLayout).nreq *
      (LayoutOf 16 hOuter hLayout).saltBytes)) :
    28496 + i.val < h.section.length := by
  rw [h_section_nonce_split]
  have hp := hNoncePrefix_length h
  simp only [List.length_append, List.length_ofFn]
  omega

/-- A nonce byte in the original signed packet is addressed from H's
actual section start, after its 6,800-byte outer prelude and 21,696 response
bytes. The address is valid for any certified run and sibling lengths. -/
theorem h_signed_nonce_byte (seed : Fin 32 → Byte) (phase : PhaseCert)
    (a : ACert) (h : HCert) (sealBytes : Fin 32 → Byte)
    (i : Fin ((LayoutOf 16 hOuter hLayout).nreq *
      (LayoutOf 16 hOuter hLayout).saltBytes)) :
    (signedBytes seed phase a h sealBytes).getD
      (1328 + a.section.length + 28496 + i.val) 0 = h.nonces i := by
  let before := List.ofFn seed ++ phase.bytes ++ a.section
  have hbefore : before.length = 1328 + a.section.length := by
    simp only [before, List.length_append, List.length_ofFn, PhaseCert.length]
  have hsplit : signedBytes seed phase a h sealBytes =
      before ++ h.section ++ List.ofFn sealBytes := by
    simp only [signedBytes, before, List.append_assoc]
  rw [hsplit, ← hbefore]
  rw [Nat.add_assoc]
  rw [getD_middle before h.section (List.ofFn sealBytes) 0
    (28496 + i.val) (h_section_nonce_bound h i)]
  exact h_section_nonce_byte h i

theorem h_signed_nonce_bound (seed : Fin 32 → Byte) (phase : PhaseCert)
    (a : ACert) (h : HCert) (sealBytes : Fin 32 → Byte)
    (i : Fin ((LayoutOf 16 hOuter hLayout).nreq *
      (LayoutOf 16 hOuter hLayout).saltBytes)) :
    1328 + a.section.length + 28496 + i.val <
      (signedBytes seed phase a h sealBytes).length := by
  simp only [signedBytes, List.length_append, List.length_ofFn]
  have hphase := phase.length
  have hi := h_section_nonce_bound h i
  omega

set_option maxRecDepth 4096 in
/-- The original ordered block slot, with no separate packet byte tape,
contains the exact H nonce byte at its signed native offset. -/
theorem h_block_nonce_slot {F : Type} [Field F] [DecidableEq F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (cells : (Fin (m * 32) × Fin 8) → F) (j : Fin B)
    (seed : Fin 32 → Byte) (phase : PhaseCert)
    (a : ACert) (h : HCert) (sealBytes : Fin 32 → Byte)
    (hbytes : List.ofFn
      (decodedPacket (len j).val
        (laneCells len (cells ∘ blockSlotCell len fits) j)) =
      signedBytes seed phase a h sealBytes)
    (i : Fin ((LayoutOf 16 hOuter hLayout).nreq *
      (LayoutOf 16 hOuter hLayout).saltBytes)) :
    ∃ hi : 1328 + a.section.length + 28496 + i.val < (len j).val,
      decodedSlots len (cells ∘ blockSlotCell len fits)
        ⟨j, ⟨1328 + a.section.length + 28496 + i.val, hi⟩⟩ = h.nonces i := by
  let v := decodedSlots len (cells ∘ blockSlotCell len fits)
  have hlen : (len j).val = (signedBytes seed phase a h sealBytes).length := by
    have := congrArg List.length hbytes
    simpa only [List.length_ofFn] using this
  have hi : 1328 + a.section.length + 28496 + i.val < (len j).val := by
    rw [hlen]
    exact h_signed_nonce_bound seed phase a h sealBytes i
  refine ⟨hi, ?_⟩
  have hphysical :
      ((walletProof len v j).data.toList.map UInt8.toFin) =
        signedBytes seed phase a h sealBytes := by
    rw [walletProof_bytes]
    change List.ofFn (fun k : Fin (len j).val => v ⟨j, k⟩) = _
    rw [decodedSlots_lane]
    exact hbytes
  have hbyte := h_signed_nonce_byte seed phase a h sealBytes i
  rw [← hphysical] at hbyte
  exact (walletProof_byte len v j _ hi).symm.trans hbyte

set_option maxRecDepth 4096 in
theorem h_public_start_of_cert {F : Type} [Field F] [DecidableEq F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (cells : (Fin (m * 32) × Fin 8) → F) (j : Fin B)
    [NeZero (len j).val]
    (c : V2WalletWirePublicLayout.Controls)
    (hbound : ∀ q ∈ V2WalletWirePublicControls.controlWords c,
      q.1 + 4 ≤ (len j).val)
    (hcircuit : (blockLaneCircuit F len fits j c).Holds cells)
    (haPlan : V2WalletWirePublicRunReader.RunPlan 1470 c.aRuns)
    (hhPlan : V2WalletWirePublicRunReader.RunPlan 1836 c.hRuns)
    (seed : Fin 32 → Byte) (phase : PhaseCert)
    (a : ACert) (h : HCert) (sealBytes : Fin 32 → Byte)
    (hbytes : List.ofFn
      (decodedPacket (len j).val
        (laneCells len (cells ∘ blockSlotCell len fits) j)) =
      signedBytes seed phase a h sealBytes) :
    c.hStart = 1328 + a.section.length := by
  have hparse := readNativeSignedProof_block_lane len fits cells j
    seed phase a h sealBytes hbytes
  obtain ⟨_, ia, ih, _, hih, _, hh⟩ :=
    block_lane_domain_starts len fits j c hbound cells hcircuit
      haPlan hhPlan (signedPacket seed phase a h sealBytes) hparse
  have hindex : ih = ⟨1, by simp [signedPacket]⟩ := Fin.ext hih
  subst ih
  simpa [domainStart, signedPacket, PhaseCert.length] using hh.symm

set_option maxRecDepth 4096 in
/-- With the public control circuit satisfied, each H nonce byte is a
constant-address read of the original ordered block. -/
theorem h_public_nonce_slot {F : Type} [Field F] [DecidableEq F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (cells : (Fin (m * 32) × Fin 8) → F) (j : Fin B)
    [NeZero (len j).val]
    (c : V2WalletWirePublicLayout.Controls)
    (hbound : ∀ q ∈ V2WalletWirePublicControls.controlWords c,
      q.1 + 4 ≤ (len j).val)
    (hcircuit : (blockLaneCircuit F len fits j c).Holds cells)
    (haPlan : V2WalletWirePublicRunReader.RunPlan 1470 c.aRuns)
    (hhPlan : V2WalletWirePublicRunReader.RunPlan 1836 c.hRuns)
    (seed : Fin 32 → Byte) (phase : PhaseCert)
    (a : ACert) (h : HCert) (sealBytes : Fin 32 → Byte)
    (hbytes : List.ofFn
      (decodedPacket (len j).val
        (laneCells len (cells ∘ blockSlotCell len fits) j)) =
      signedBytes seed phase a h sealBytes)
    (i : Fin ((LayoutOf 16 hOuter hLayout).nreq *
      (LayoutOf 16 hOuter hLayout).saltBytes)) :
    ∃ hi : c.hStart + 28496 + i.val < (len j).val,
      decodedSlots len (cells ∘ blockSlotCell len fits)
        ⟨j, ⟨c.hStart + 28496 + i.val, hi⟩⟩ = h.nonces i := by
  have hstart := h_public_start_of_cert len fits cells j c hbound hcircuit
    haPlan hhPlan seed phase a h sealBytes hbytes
  rw [hstart]
  exact h_block_nonce_slot len fits cells j seed phase a h sealBytes hbytes i

theorem h_nonce_request_byte (h : HCert) (request : Fin 34)
    (k : Fin 64) :
    (Codec.chunks 34 64 h.nonces) request k =
      h.nonces ⟨request.val * 64 + k.val, by
        change request.val * 64 + k.val < 34 * 64
        have := request.isLt; have := k.isLt; omega⟩ := by
  change h.nonces (finProdFinEquiv (request, k)) = _
  congr 1
  apply Fin.ext
  change k.val + 64 * request.val = request.val * 64 + k.val
  omega

/-- The native leaf is 0x01, then the request-major 64-byte nonce, then
exactly 56 little-endian full GF(2^128) encodings. Its first two rows are
the solved f-star and R; the remaining 54 are the certified sent rows. -/
theorem h_leaf_serialization (h : HCert)
    (rf : GF2_128 × GF2_128)
    (sent : V2OpeningEquations.Entries GF2_128 53 34)
    (request : Fin 34) (hcap : 56 * 16 ≤ 960) :
    (V2AuthenticatedOpening.leaf (cap := 960) Codec.FieldBytes.gf2_128
      ((Codec.chunks 34 64 h.nonces) request) rf sent request).column.toList =
      (V2ResponseReplay.rawFieldArray Codec.FieldBytes.gf2_128 56).ser
        (V2OpeningEquations.column rf sent request) := by
  exact V2AuthenticatedOpening.leaf_bytes Codec.FieldBytes.gf2_128
    ((Codec.chunks 34 64 h.nonces) request) rf sent request hcap

def hLeafMessage (h : HCert) (rf : GF2_128 × GF2_128)
    (sent : V2OpeningEquations.Entries GF2_128 53 34)
    (request : Fin 34) : List Byte :=
  (1 : Byte) :: List.ofFn ((Codec.chunks 34 64 h.nonces) request) ++
    (V2ResponseReplay.rawFieldArray Codec.FieldBytes.gf2_128 56).ser
      (V2OpeningEquations.column rf sent request)

theorem hLeafMessage_length (h : HCert) (rf : GF2_128 × GF2_128)
    (sent : V2OpeningEquations.Entries GF2_128 53 34)
    (request : Fin 34) :
    (hLeafMessage h rf sent request).length = 961 := by
  simp [hLeafMessage, V2WalletWirePublicRunReader.rawFieldArray_bytes]

/-- The H certificate itself constructs the exact native component parse,
so its nonce and 1,836 sent field values are the parser's outputs. -/
theorem h_parse_cert (h : HCert) :
    V2WalletWire.parse Codec.FieldBytes.gf2_128 nativeBinaryReader
      (LayoutOf 16 hOuter hLayout) false (proofOfList h.section) =
      some ⟨h.responses, h.quad0, h.quad2, h.nonces,
        h.rows.values, h.siblings.val, some h.digest, []⟩ := by
  change V2WalletWire.parse Codec.FieldBytes.gf2_128 nativeBinaryReader
    (LayoutOf 16 hOuter hLayout) false
    (proofOfList (V2WalletWireParseRows.componentBytes
      Codec.FieldBytes.gf2_128 nativeBinaryReader
      (LayoutOf 16 hOuter hLayout)
      (outerVector Codec.FieldBytes.gf2_128 hOuter
        h.batch h.mu h.advice h.gkr h.root h.sumcheck h.packed h.extension)
      h.responses h.quad0 h.quad2 h.nonces h.rows h.siblings h.digest [])) = _
  exact parse_componentBytes Codec.FieldBytes.gf2_128 nativeBinaryReader
    (LayoutOf 16 hOuter hLayout)
    (outerVector Codec.FieldBytes.gf2_128 hOuter
      h.batch h.mu h.advice h.gkr h.root h.sumcheck h.packed h.extension)
    h.responses h.quad0 h.quad2 h.nonces h.rows h.siblings h.valid h.digest []

end GordieHowe.Folding.V2WalletWireHLeafPacket
