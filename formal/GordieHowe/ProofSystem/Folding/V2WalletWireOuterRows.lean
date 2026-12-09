-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireParseRows

@[expose] public section

/-! Honest native outer-domain prefix: all canonical field groups are
serialized by their actual codecs, before the fixed-width component. -/

namespace GordieHowe.Folding.V2WalletWireOuterRows

open GordieHowe.Folding.V2WalletWireOuter
open GordieHowe.Folding.V2WalletWireParseRows
open GordieHowe.Folding.V2WalletWireColumnRS
open GordieHowe.Folding.V2WalletWirePublicRunReader
open GordieHowe.Folding.V2ResponseReplay
open GordieHowe.SPBCS

abbrev Byte := GordieHowe.QROM.Byte

def outerBytes {K : Type} [Field K] [DecidableEq K] {fb : ℕ}
    (FB : Codec.FieldBytes K fb) (S : OuterShape)
    (batch : Fin S.batchMessageElts.sum → K)
    (mu : Fin S.linkMuElts → K)
    (advice : Fin S.linkAdviceBytes → Byte)
    (gkr : Fin S.linkGkrElts → K)
    (root : Fin S.rootBytes → Byte)
    (sumcheck : Fin (sumcheckFields S) → K)
    (packed : Fin S.packed → K)
    (extension : Fin S.extension → K) : List Byte :=
  (rawFieldArray FB S.batchMessageElts.sum).ser batch ++
    (rawFieldArray FB S.linkMuElts).ser mu ++
    List.ofFn advice ++
    (rawFieldArray FB S.linkGkrElts).ser gkr ++
    List.ofFn root ++
    (rawFieldArray FB (sumcheckFields S)).ser sumcheck ++
    (rawFieldArray FB S.packed).ser packed ++
    (rawFieldArray FB S.extension).ser extension

theorem outerBytes_length {K : Type} [Field K] [DecidableEq K]
    {fb : ℕ} (FB : Codec.FieldBytes K fb) (S : OuterShape)
    (batch : Fin S.batchMessageElts.sum → K)
    (mu : Fin S.linkMuElts → K)
    (advice : Fin S.linkAdviceBytes → Byte)
    (gkr : Fin S.linkGkrElts → K)
    (root : Fin S.rootBytes → Byte)
    (sumcheck : Fin (sumcheckFields S) → K)
    (packed : Fin S.packed → K)
    (extension : Fin S.extension → K) :
    (outerBytes FB S batch mu advice gkr root sumcheck packed extension).length =
      before fb S := by
  simp [outerBytes, rawFieldArray_bytes, before, rootOffset,
    preludeFields]
  ring

def outerVector {K : Type} [Field K] [DecidableEq K] {fb : ℕ}
    (FB : Codec.FieldBytes K fb) (S : OuterShape)
    (batch : Fin S.batchMessageElts.sum → K)
    (mu : Fin S.linkMuElts → K)
    (advice : Fin S.linkAdviceBytes → Byte)
    (gkr : Fin S.linkGkrElts → K)
    (root : Fin S.rootBytes → Byte)
    (sumcheck : Fin (sumcheckFields S) → K)
    (packed : Fin S.packed → K)
    (extension : Fin S.extension → K) : Fin (before fb S) → Byte :=
  fun i => (outerBytes FB S batch mu advice gkr root sumcheck packed extension).get
    ⟨i.val, by rw [outerBytes_length]; exact i.isLt⟩

theorem outerVector_bytes {K : Type} [Field K] [DecidableEq K]
    {fb : ℕ} (FB : Codec.FieldBytes K fb) (S : OuterShape)
    (batch : Fin S.batchMessageElts.sum → K)
    (mu : Fin S.linkMuElts → K)
    (advice : Fin S.linkAdviceBytes → Byte)
    (gkr : Fin S.linkGkrElts → K)
    (root : Fin S.rootBytes → Byte)
    (sumcheck : Fin (sumcheckFields S) → K)
    (packed : Fin S.packed → K)
    (extension : Fin S.extension → K) :
    List.ofFn (outerVector FB S batch mu advice gkr root sumcheck packed extension) =
      outerBytes FB S batch mu advice gkr root sumcheck packed extension := by
  let xs := outerBytes FB S batch mu advice gkr root sumcheck packed extension
  have hlen : xs.length = before fb S :=
    outerBytes_length FB S batch mu advice gkr root sumcheck packed extension
  exact WalletBlockRouting.reindex_get xs hlen

def ShapeChecks (S : OuterShape) : Prop :=
  S.logc = 0 ∧ S.linkMuElts ≤ 1 ∧
    (S.linkMuElts = 0 → S.linkAdviceBytes = 0)

theorem shape_guard_false (S : OuterShape) (h : ShapeChecks S) :
    (S.logc != 0 || S.linkMuElts > 1 ||
      (S.linkMuElts == 0 && S.linkAdviceBytes != 0)) = false := by
  rcases h with ⟨hlog, hmu, hadv⟩
  by_cases hz : S.linkMuElts = 0
  · simp [hlog, hz, hadv hz]
  · simp [hlog, hmu, hz]

/-- Serialization of the exact canonical pre-component scalar groups causes
the native outer reader to consume precisely this prefix. -/
theorem readOuter_of_sections {K : Type} [Field K] [DecidableEq K]
    {fb : ℕ} (FB : Codec.FieldBytes K fb) (S : OuterShape)
    (hshape : ShapeChecks S)
    (batch : Fin S.batchMessageElts.sum → K)
    (mu : Fin S.linkMuElts → K)
    (advice : Fin S.linkAdviceBytes → Byte)
    (gkr : Fin S.linkGkrElts → K)
    (root : Fin S.rootBytes → Byte)
    (sumcheck : Fin (sumcheckFields S) → K)
    (packed : Fin S.packed → K)
    (extension : Fin S.extension → K)
    (tail : List Byte) :
    readOuter FB S (proofOfList
      (outerBytes FB S batch mu advice gkr root sumcheck packed extension ++
        tail)) = some tail := by
  have htake : Enc.takeFin (before fb S)
      (outerBytes FB S batch mu advice gkr root sumcheck packed extension ++
        tail) =
      some (outerVector FB S batch mu advice gkr root sumcheck packed extension,
        tail) := by
    rw [← outerVector_bytes FB S batch mu advice gkr root sumcheck packed extension]
    exact Enc.takeFin_append _ _
  simp [readOuter, proofOfList_bytes, outerBytes,
    (rawFieldArray FB S.batchMessageElts.sum).parse_ser,
    (rawFieldArray FB S.linkMuElts).parse_ser,
    (rawFieldArray FB S.linkGkrElts).parse_ser,
    (rawFieldArray FB (sumcheckFields S)).parse_ser,
    (rawFieldArray FB S.packed).parse_ser,
    (rawFieldArray FB S.extension).parse_ser,
    Enc.takeFin_append]
  constructor
  · rcases hshape with ⟨hlog, hmu, hadv⟩
    exact ⟨⟨hlog, hmu⟩, hadv⟩
  · dsimp only [outerBytes] at htake
    simp only [List.append_assoc] at htake
    rw [htake]
    simp

abbrev LayoutOf (fb : ℕ) (S : OuterShape) (L : V2WalletWire.Layout) :
    V2WalletWire.Layout := componentLayout fb S L

/-- All native component stages succeed from fixed canonical outer scalar
groups and independent column-row certificates. The reader returns exactly
the caller's next-domain suffix. -/
theorem componentReader_of_sections {K : Type} [Field K] [DecidableEq K]
    {fb sb : ℕ}
    (FB : Codec.FieldBytes K fb) (SB : V2WalletWire.SubfieldReader K sb)
    (S : OuterShape) (L : V2WalletWire.Layout)
    (hshape : ShapeChecks S)
    (batch : Fin S.batchMessageElts.sum → K)
    (mu : Fin S.linkMuElts → K)
    (advice : Fin S.linkAdviceBytes → Byte)
    (gkr : Fin S.linkGkrElts → K)
    (root : Fin S.rootBytes → Byte)
    (sumcheck : Fin (sumcheckFields S) → K)
    (packed : Fin S.packed → K)
    (extension : Fin S.extension → K)
    (responses : Responses K (LayoutOf fb S L).block
      (LayoutOf fb S L).polyS (LayoutOf fb S L).nk)
    (quad0 : Fin (LayoutOf fb S L).quad0 → K)
    (quad2 : Fin (LayoutOf fb S L).quad2 → K)
    (nonces : Fin ((LayoutOf fb S L).nreq *
      (LayoutOf fb S L).saltBytes) → Byte)
    {runs : List (Fin (2^32))}
    (rows : RunRows FB SB (2^25 - 1)
      ((LayoutOf fb S L).nreq * (LayoutOf fb S L).sentRows + 1)
      ((LayoutOf fb S L).nreq * (LayoutOf fb S L).sentRows)
      false true 0 runs)
    (siblings : Fin (2^32))
    (hvalid : V2WalletWire.validSiblingCount (LayoutOf fb S L)
      siblings.val = true)
    (digest : Fin (siblings.val * (LayoutOf fb S L).digestBytes) → Byte)
    (tail : List Byte) :
    componentReader FB SB S L false
      (componentBytes FB SB (LayoutOf fb S L)
        (outerVector FB S batch mu advice gkr root sumcheck packed extension)
        responses quad0 quad2 nonces rows siblings digest tail) = some tail := by
  let L' := LayoutOf fb S L
  let pre := outerVector FB S batch mu advice gkr root sumcheck packed extension
  let bytes := componentBytes FB SB L' pre responses quad0 quad2 nonces
    rows siblings digest tail
  let p : V2WalletWire.Parsed K L' :=
    ⟨responses, quad0, quad2, nonces, rows.values,
      siblings.val, some digest, tail⟩
  have houter : readOuter FB S (proofOfList bytes) =
      some (componentTail FB SB L' responses quad0 quad2 nonces
        rows siblings digest tail) := by
    change readOuter FB S (proofOfList (componentBytes FB SB L' pre
      responses quad0 quad2 nonces rows siblings digest tail)) = _
    rw [componentBytes_eq_pre_append FB SB L' pre responses quad0 quad2
      nonces rows siblings digest tail]
    change readOuter FB S (proofOfList
      (List.ofFn (outerVector FB S batch mu advice gkr root sumcheck packed extension) ++
        componentTail FB SB L' responses quad0 quad2 nonces
          rows siblings digest tail)) = _
    rw [outerVector_bytes FB S batch mu advice gkr root sumcheck packed extension]
    exact readOuter_of_sections FB S hshape batch mu advice gkr root
      sumcheck packed extension _
  have hparse : V2WalletWire.parse FB SB L' false (proofOfList bytes) =
      some p :=
    parse_componentBytes FB SB L' pre responses quad0 quad2 nonces
      rows siblings hvalid digest tail
  have hbytes : (proofOfList bytes).data.toList.map UInt8.toFin =
      componentBytes FB SB L' pre responses quad0 quad2 nonces
        rows siblings digest [] ++ tail := by
    rw [proofOfList_bytes]
    exact componentBytes_tail_append FB SB L' pre responses quad0 quad2
      nonces rows siblings digest tail
  have hwith := parseWithPrefix_of_parse_suffix FB SB L'
    (proofOfList bytes) p hparse
    (componentBytes FB SB L' pre responses quad0 quad2 nonces
      rows siblings digest []) hbytes
  change (do
    let (_, p) ← parseOuter FB SB S L false (proofOfList bytes)
    pure p.remainder) = some tail
  simp [parseOuter, houter]
  change (V2WalletWire.parseWithPrefix FB SB L' false (proofOfList bytes)).bind
    (fun q => some q.2.remainder) = some tail
  rw [hwith]
  rfl

/-- The independently checkable local certificate for one native domain.
Every array is its actual serialized value; `rows` carries byte-level
full/short decoder proofs and public run-header guards. -/
structure DomainCert {K : Type} [Field K] [DecidableEq K]
    {fb sb : ℕ} (FB : Codec.FieldBytes K fb)
    (SB : V2WalletWire.SubfieldReader K sb)
    (S : OuterShape) (L : V2WalletWire.Layout) where
  shape : ShapeChecks S
  batch : Fin S.batchMessageElts.sum → K
  mu : Fin S.linkMuElts → K
  advice : Fin S.linkAdviceBytes → Byte
  gkr : Fin S.linkGkrElts → K
  root : Fin S.rootBytes → Byte
  sumcheck : Fin (sumcheckFields S) → K
  packed : Fin S.packed → K
  extension : Fin S.extension → K
  responses : Responses K (LayoutOf fb S L).block
    (LayoutOf fb S L).polyS (LayoutOf fb S L).nk
  quad0 : Fin (LayoutOf fb S L).quad0 → K
  quad2 : Fin (LayoutOf fb S L).quad2 → K
  nonces : Fin ((LayoutOf fb S L).nreq *
    (LayoutOf fb S L).saltBytes) → Byte
  runs : List (Fin (2^32))
  rows : RunRows FB SB (2^25 - 1)
    ((LayoutOf fb S L).nreq * (LayoutOf fb S L).sentRows + 1)
    ((LayoutOf fb S L).nreq * (LayoutOf fb S L).sentRows)
    false true 0 runs
  siblings : Fin (2^32)
  valid : V2WalletWire.validSiblingCount (LayoutOf fb S L)
    siblings.val = true
  digest : Fin (siblings.val * (LayoutOf fb S L).digestBytes) → Byte

def DomainCert.section {K : Type} [Field K] [DecidableEq K]
    {fb sb : ℕ} {FB : Codec.FieldBytes K fb}
    {SB : V2WalletWire.SubfieldReader K sb}
    {S : OuterShape} {L : V2WalletWire.Layout}
    (c : DomainCert FB SB S L) : List Byte :=
  componentBytes FB SB (LayoutOf fb S L)
    (outerVector FB S c.batch c.mu c.advice c.gkr c.root
      c.sumcheck c.packed c.extension)
    c.responses c.quad0 c.quad2 c.nonces c.rows c.siblings c.digest []

theorem DomainCert.reader {K : Type} [Field K] [DecidableEq K]
    {fb sb : ℕ} {FB : Codec.FieldBytes K fb}
    {SB : V2WalletWire.SubfieldReader K sb}
    {S : OuterShape} {L : V2WalletWire.Layout}
    (c : DomainCert FB SB S L) (tail : List Byte) :
    componentReader FB SB S L false (c.section ++ tail) = some tail := by
  have h := componentReader_of_sections FB SB S L c.shape
    c.batch c.mu c.advice c.gkr c.root c.sumcheck c.packed c.extension
    c.responses c.quad0 c.quad2 c.nonces c.rows c.siblings c.valid c.digest tail
  rw [componentBytes_tail_append FB SB (LayoutOf fb S L)
    (outerVector FB S c.batch c.mu c.advice c.gkr c.root c.sumcheck
      c.packed c.extension) c.responses c.quad0 c.quad2 c.nonces
      c.rows c.siblings c.digest tail] at h
  exact h

end GordieHowe.Folding.V2WalletWireOuterRows
