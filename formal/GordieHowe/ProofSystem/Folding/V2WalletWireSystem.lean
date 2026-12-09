-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireOuter
public import GordieHowe.ProofSystem.Folding.V2ResponseSampler

@[expose] public section

/-!
# Signed-wallet system packet and seal boundary

The serialized `BasicPrepared` proof is seed, phase messages, field-domain
sections in compiled order, and the seal. This parser keeps every original
byte and refuses a trailing byte after the seal. Domain readers may have
different fields and consume their own variable-length sections.
-/

namespace GordieHowe.Folding.V2WalletWireSystem

open GordieHowe.QROM GordieHowe.SPBCS GordieHowe.SPBCS.Enc
open GordieHowe.Folding.V2WalletWireOuter

/-- A complete serialized sealed proof, retaining the physical section bytes. -/
structure Packet (k : ℕ) where
  seed : Fin k → Byte
  messages : List Byte
  domains : List (List Byte)
  sealBytes : Fin k → Byte

/-- Each reader consumes one compiled field domain's section and returns the
remaining input. This records the consumed prefix, checking that the reader
really returned a suffix of its input. -/
def readSections : List DomainReader → List Byte →
    Option (List (List Byte) × List Byte)
  | [], bytes => some ([], bytes)
  | reader :: readers, bytes => do
      let rest ← reader bytes
      let sectionBytes := bytes.take (bytes.length - rest.length)
      if sectionBytes ++ rest != bytes then none else
        let (sections, tail) ← readSections readers rest
        pure (sectionBytes :: sections, tail)

/-- `messages` is the actual byte span consumed by the ordered phase-message
decoders. The reader is built from each message's native field/range codec. -/
def readPacket (k : ℕ) (readMessages : DomainReader)
    (domainReaders : List DomainReader) (proof : ByteArray) : Option (Packet k) := do
  let bytes := proof.data.toList.map UInt8.toFin
  let (seed, afterSeed) ← takeFin k bytes
  let afterMessages ← readMessages afterSeed
  let messages := afterSeed.take (afterSeed.length - afterMessages.length)
  if messages ++ afterMessages != afterSeed then none else
    let (domains, afterDomains) ← readSections domainReaders afterMessages
    let (sealBytes, tail) ← takeFin k afterDomains
    if !tail.isEmpty then none else
      let packet := Packet.mk seed messages domains sealBytes
      if List.ofFn packet.seed ++ packet.messages ++ packet.domains.flatten ++
          List.ofFn packet.sealBytes = bytes then some packet else none

/-- The source bytes are partitioned into the seed, each checked domain
section, and the final seal, with no unconsumed suffix. -/
theorem readPacket_partition (k : ℕ) (readMessages : DomainReader)
    (domainReaders : List DomainReader) (proof : ByteArray) {p : Packet k}
    (h : readPacket k readMessages domainReaders proof = some p) :
    proof.data.toList.map UInt8.toFin =
      List.ofFn p.seed ++ p.messages ++ p.domains.flatten ++ List.ofFn p.sealBytes := by
  simp [readPacket, Option.bind_eq_some_iff] at h
  rcases h with ⟨a, b, _, a1, _, _, a2, b1, _, a3, _, heq, rfl⟩
  simpa only [List.append_assoc] using heq.symm

/-! ### Main transcript header and the sealed suffix -/

/-- A native `BasicTranscript::write` of a byte string. -/
def bstrWrite (payload : List Byte) : List Byte :=
  Enc.tagBstr :: Enc.le64 payload.length ++ payload

def ascii (s : String) : List Byte := s.toUTF8.data.toList.map UInt8.toFin

/-- Initial main transcript writes: `gordiehowe:` plus the system name, the
physical proof seed, each circuit ID in compiled domain order, public values
in statement order, and the system digest. -/
def initialMain (systemName : String) {k : ℕ} (packet : Packet k)
    (circuitIds : List (Fin k → Byte)) (publicValues : List (List Byte))
    (systemDigest : Fin k → Byte) : List Byte :=
  ([ascii ("gordiehowe:" ++ systemName), List.ofFn packet.seed] ++
    circuitIds.map List.ofFn ++ publicValues ++ [List.ofFn systemDigest]).foldl
      (fun acc x => acc ++ bstrWrite x) []

/-- The exact `fork::join_item` payload before `BasicTranscript::write`. -/
def joinPayload {k : ℕ} (domain branch : ℕ) (digest : Fin k → Byte) : List Byte :=
  ascii "gordiehowe.join" ++ Enc.le64 domain ++ Enc.le64 branch ++ List.ofFn digest

/-- The first typed write on a forked domain or nested reduction branch. -/
def branchPayload (domain branch : ℕ) (fieldName : String) : List Byte :=
  ascii "gordiehowe.branch" ++ Enc.le64 domain ++ Enc.le64 branch ++ ascii fieldName

/-- The inherited transcript state followed by the fork's branch label. -/
def forkBranch (mainAtFork : List Byte) (domain branch : ℕ)
    (fieldName : String) : List Byte :=
  mainAtFork ++ bstrWrite (branchPayload domain branch fieldName)

/-- Join the branch digests in the compiled domain order. The linked
schedule applies this once to reduction branches (`branch = 0`), then forks
again for opening branches (`branch = 1`). -/
def joinBranches {k : ℕ} (mainAtFork : List Byte) (branch : ℕ)
    (digests : List (Fin k → Byte)) : List Byte :=
  digests.zipIdx.foldl (fun acc (digest, i) =>
    acc ++ bstrWrite (joinPayload i branch digest)) mainAtFork

/-- The hash input after the final domain fork joins and seal label. For a
linked schedule the final fork uses branch 1; otherwise it uses branch 0. -/
def sealInput {k : ℕ} (mainBeforeFork : List Byte) (branch : ℕ)
    (digests : List (Fin k → Byte)) : List Byte :=
  joinBranches mainBeforeFork branch digests ++ bstrWrite (ascii "gordiehowe.seal")

/-- Compare every physical final seal byte with the digest of the reconstructed
main transcript. The branch digests must be established by the field-domain
verifier; this check handles the native final join/label/compare step. -/
def checkSeal {k kN kS T extra : ℕ}
    (ro : Query k kN kS T → Out k extra) (packet : Packet k)
    (mainBeforeFork : List Byte) (branch : ℕ)
    (digests : List (Fin k → Byte)) : Bool :=
  let input := sealInput mainBeforeFork branch digests
  if input.length > T then false else
    decide ((ro (.transcript (Bytes.ofList (L := T) input))).digest = packet.sealBytes)

theorem checkSeal_matches {k kN kS T extra : ℕ}
    (ro : Query k kN kS T → Out k extra) (packet : Packet k)
    (mainBeforeFork : List Byte) (branch : ℕ)
    (digests : List (Fin k → Byte)) (h : checkSeal ro packet mainBeforeFork branch digests = true) :
    (sealInput mainBeforeFork branch digests).length ≤ T ∧
      (ro (.transcript (Bytes.ofList (L := T)
        (sealInput mainBeforeFork branch digests)))).digest = packet.sealBytes := by
  dsimp [checkSeal] at h
  split_ifs at h with hb
  exact ⟨by omega, of_decide_eq_true h⟩

/-- A minimal packet with one seed byte and one seal byte parses. -/
example : (readPacket 1 some [] (ByteArray.mk #[0, 1])).isSome = true := by decide

/-- A byte following the seal is rejected by the native final check. -/
example : readPacket 1 some [] (ByteArray.mk #[0, 1, 2]) = none := by decide

end GordieHowe.Folding.V2WalletWireSystem
