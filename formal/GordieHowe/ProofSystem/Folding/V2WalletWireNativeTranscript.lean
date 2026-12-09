-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireSigned
public import GordieHowe.ProofSystem.Folding.V2WalletHash

@[expose] public section

/-!
# Native signed-payment main transcript prefix

The benchmark statement has one `Bytes` public node. `SystemCore` assigns it
to the first binary domain H. Native `pack_bytes` puts 16 bytes in each
GF(2^128) element, and `FieldValues::bytes` serializes those elements back
to the same 1344 bytes. The two compiled circuit IDs and system digest are
exported once alongside the fixed native fixture.
-/

namespace GordieHowe.Folding.V2WalletWireNativeTranscript

open GordieHowe.QROM GordieHowe.SPBCS GordieHowe.SPBCS.Enc
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireOuter
open GordieHowe.Folding.V2WalletHash

structure SystemMeta where
  aCircuitId : Fin 32 → Byte
  hCircuitId : Fin 32 → Byte
  systemDigest : Fin 32 → Byte

/-- The native compiled metadata export is exactly two 32-byte circuit IDs
in domain order and one 32-byte system description digest. -/
def readSystemMeta (bytes : ByteArray) : Option SystemMeta := do
  let raw := bytes.data.toList.map UInt8.toFin
  let (a, rest) ← takeFin 32 raw
  let (h, rest) ← takeFin 32 rest
  let (digest, tail) ← takeFin 32 rest
  if !tail.isEmpty then none else pure ⟨a, h, digest⟩

/-- The typed writes from `BasicTranscript` construction through
`BasicPrepared::begin`, from this packet and this compiled statement. -/
def initial (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) : Option (List Byte) := do
  if statement.size != nativeSeed41StatementBytes then none else
    pure (initialMain "aggregation-signed-payment" packet
      [system.aCircuitId, system.hCircuitId]
      [statement.data.toList.map UInt8.toFin] system.systemDigest)

theorem statement_field_count : nativeSeed41StatementBytes = 84 * 16 := by decide

/-- `ExtensionLayout::bind` writes the null-terminated tag and four u64
dimensions before each root. These are the compiled seed-41 dimensions. -/
def extensionBind (degree original subfield prefixRows : ℕ) : List Byte :=
  bstrWrite (ascii "experimental/relative-input-packing/v1" ++ [0]) ++
    bstrWrite (le64 degree ++ le64 original ++ le64 subfield ++ le64 prefixRows)

def aBind : List Byte := extensionBind 2 24617 24197 463
def hBind : List Byte := extensionBind 8 248772 248219 619

def checkedSlice (bytes : List Byte) (offset count : ℕ) : Option (List Byte) :=
  if offset + count ≤ bytes.length then some ((bytes.drop offset).take count) else none

def arrayWrite (count : ℕ) (bytes : List Byte) : Option (List Byte) :=
  if bytes.length = count * 16 then
    some (tagArray :: le64 count ++ bytes)
  else none

/-- Close the pending verifier challenge point by absorbing its first 32
cSHAKE stream bytes. This is the native `BasicTranscript::close_point`. -/
def closePoint (seed : Fin 32 → Byte) (before : List Byte) : List Byte :=
  tagAbsorb :: le64 32 ++ List.ofFn
    (fsXof (m := 32) (SHA256.digest before) seed)

/-- The two commitment receipts in declaration order. -/
def roots (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) : Option (List Byte × List Byte × List Byte) := do
  let a ← packet.domains[0]?
  let h ← packet.domains[1]?
  let p0 ← initial packet statement system
  let aRoot ← checkedSlice a (rootOffset 16 aOuter) 32
  let pA := p0 ++ aBind ++ bstrWrite aRoot
  let hRoot ← checkedSlice h (rootOffset 16 hOuter) 32
  let pH := pA ++ hBind ++ bstrWrite hRoot
  pure (p0, pA, pH)

def afterAH (packet : Packet 32) (pH : List Byte) : Option (List Byte) := do
  let a ← packet.domains[0]?
  let aResponse ← checkedSlice a (before 16 aOuter) (529 * 16)
  let aWrite ← arrayWrite 529 aResponse
  pure (pH ++ closePoint packet.seed pH ++ aWrite)

def afterHH (packet : Packet 32) (pAH : List Byte) : Option (List Byte) := do
  let h ← packet.domains[1]?
  let hResponse ← checkedSlice h (before 16 hOuter) (682 * 16)
  let hWrite ← arrayWrite 682 hResponse
  pure (pAH ++ closePoint packet.seed pAH ++ hWrite)

def afterPhase (packet : Packet 32) (pHH : List Byte) : Option (List Byte) := do
  let phase ← phaseTranscriptWrites packet.messages
  pure (pHH ++ closePoint packet.seed pHH ++ phase)

/-- Physical main-transcript prefixes through both roots, both LDT H
writes, and the late phase messages. Every proof-dependent byte is sliced
from the parsed original packet. -/
def prefixes (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) : Option (List (List Byte)) := do
  let (p0, pA, pH) ← roots packet statement system
  let pAH ← afterAH packet pH
  let pHH ← afterHH packet pAH
  let pPhase ← afterPhase packet pHH
  pure [p0, pA, pH, pAH, pHH, pPhase]

end GordieHowe.Folding.V2WalletWireNativeTranscript
