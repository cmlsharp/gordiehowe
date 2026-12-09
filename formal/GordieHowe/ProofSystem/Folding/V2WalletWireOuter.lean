-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWire

@[expose] public section

/-!
# The bytes before `ZkProof::read_com_proof`

`DomainVerifier::read` consumes its batch messages, optional link messages,
and optional link-circuit sumcheck first. Then `ZkProof::read` consumes the
commitment root, its sumcheck messages, and packed and extension masks.
Every scalar here is a canonical field element. This module checks those
elements and computes the component offset.
-/

namespace GordieHowe.Folding.V2WalletWireOuter

open GordieHowe.SPBCS GordieHowe.SPBCS.Enc
open GordieHowe.Folding.V2ResponseReplay
open GordieHowe.Folding.V2WalletWire

/-- `singleHand = some m` selects the native single-hand branch. Otherwise
each stage writes four field elements per `logw` round and two final `wc`
elements. `logc = 0` is required by the native reader. -/
structure OuterShape where
  batchMessageElts : List ℕ
  linkMuElts : ℕ
  linkAdviceBytes : ℕ
  linkGkrElts : ℕ
  rootBytes : ℕ
  logw : List ℕ
  singleHand : Option ℕ
  packed : ℕ
  extension : ℕ
  logc : ℕ

def sumcheckFields (S : OuterShape) : ℕ :=
  S.singleHand.getD ((S.logw.map fun w => 4 * w + 2).sum)

def preludeFields (S : OuterShape) : ℕ :=
  S.batchMessageElts.sum + S.linkMuElts + S.linkGkrElts

/-- Byte offset of the ZkProof commitment root from the start of this
serialized domain section. Its length is `S.rootBytes`. -/
def rootOffset (fb : ℕ) (S : OuterShape) : ℕ :=
  S.linkAdviceBytes + fb * preludeFields S

def before (fb : ℕ) (S : OuterShape) : ℕ :=
  rootOffset fb S + S.rootBytes +
    fb * (sumcheckFields S + S.packed + S.extension)

/-- Decode the actual outer prefix, including canonical field bytes. -/
def readOuter {K : Type} {fb : ℕ} (FB : Codec.FieldBytes K fb)
    (S : OuterShape) (proof : ByteArray) : Option (List Byte) := do
  if S.logc != 0 || S.linkMuElts > 1 || (S.linkMuElts = 0 && S.linkAdviceBytes != 0) then
    none else
    let bytes := proof.data.toList.map UInt8.toFin
    let (_, rest) ← (rawFieldArray FB S.batchMessageElts.sum).parse bytes
    let (_, rest) ← (rawFieldArray FB S.linkMuElts).parse rest
    let (_, rest) ← takeFin S.linkAdviceBytes rest
    let (_, rest) ← (rawFieldArray FB S.linkGkrElts).parse rest
    let (_, rest) ← takeFin S.rootBytes rest
    let (_, rest) ← (rawFieldArray FB (sumcheckFields S)).parse rest
    let (_, rest) ← (rawFieldArray FB S.packed).parse rest
    let (_, rest) ← (rawFieldArray FB S.extension).parse rest
    let (_, computedRest) ← takeFin (before fb S) bytes
    if computedRest = rest then pure rest else none

/-- The exact root bytes, after the checked domain prelude. -/
def readDomainRoot {K : Type} {fb : ℕ} (FB : Codec.FieldBytes K fb)
    (S : OuterShape) (proof : ByteArray) : Option (Fin S.rootBytes → Byte) := do
  let _ ← readOuter FB S proof
  let bytes := proof.data.toList.map UInt8.toFin
  let (root, _) ← takeFin S.rootBytes (bytes.drop (rootOffset fb S))
  pure root

/-- Set the component's start from the native outer shape. -/
def componentLayout (fb : ℕ) (S : OuterShape) (L : Layout) : Layout :=
  { L with before := before fb S }

/-- The root, sumcheck and mask values are checked before parsing the
variable-length component. The latter is extracted from the same input. -/
def parseOuter {K : Type} {fb sb : ℕ} (FB : Codec.FieldBytes K fb)
    (SB : SubfieldReader K sb) (S : OuterShape) (L : Layout)
    (pendingOmitted : Bool) (proof : ByteArray) :
    Option (List Byte × Parsed K (componentLayout fb S L)) := do
  let _ ← readOuter FB S proof
  parseWithPrefix FB SB (componentLayout fb S L) pendingOmitted proof

/-- A domain reader leaves the remaining bytes to the next field domain. -/
abbrev DomainReader := List Byte → Option (List Byte)

def componentReader {K : Type} {fb sb : ℕ} (FB : Codec.FieldBytes K fb)
    (SB : SubfieldReader K sb) (S : OuterShape) (L : Layout)
    (pendingOmitted : Bool) : DomainReader := fun bytes => do
  let proof := ByteArray.mk ((bytes.map UInt8.ofFin).toArray)
  let (_, p) ← parseOuter FB SB S L pendingOmitted proof
  pure p.remainder

/-- Consecutive field domains consume only their own prefixes. Only after
all domains have been read does the wrapper reject trailing bytes. -/
def readDomains : List DomainReader → List Byte → Option (List Byte)
  | [], bytes => some bytes
  | reader :: readers, bytes => do
      let rest ← reader bytes
      readDomains readers rest

def readDomainsFinal (readers : List DomainReader) (bytes : List Byte) : Bool :=
  match readDomains readers bytes with
  | none => false
  | some rest => rest.isEmpty

theorem readDomainsFinal_no_surplus (readers : List DomainReader)
    (bytes : List Byte) (h : readDomainsFinal readers bytes = true) :
    readDomains readers bytes = some [] := by
  unfold readDomainsFinal at h
  cases hr : readDomains readers bytes with
  | none => simp [hr] at h
  | some rest =>
    have he : rest = [] := List.isEmpty_iff.mp (by simpa [hr] using h)
    simp [he]

end GordieHowe.Folding.V2WalletWireOuter
