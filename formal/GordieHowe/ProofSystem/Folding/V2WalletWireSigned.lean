-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireSystem
public import GordieHowe.ProofSystem.Folding.V2WalletWireFields

@[expose] public section

/-!
# The signed SHA-256/ML-DSA-44 V2 payment's finite wire schedule

`signed_payment.h` declares A (Goldilocks²), then H (GF(2¹²⁸)). The V2
format has a seal and no lattice exponent link. The native signed report
for fixed seed 41 has three phase-one messages: H's one field scalar,
A's 128 two-byte quotients below 13105, and A's 128 prime-subfield carry
masks. `checkShape` requires this compiled shape before the specialized
reader is used.

The native `system.h` verifier reads all roots, then all LDT responses,
then phase messages, and only then forks. Consequently A's H write on the
main transcript precedes H's H write, and both precede the phase challenge.
-/

namespace GordieHowe.Folding.V2WalletWireSigned

open GordieHowe GordieHowe.SPBCS
open GordieHowe.Folding.V2WalletWire
open GordieHowe.Folding.V2WalletWireFields
open GordieHowe.Folding.V2WalletWireOuter
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2ResponseReplay

inductive Domain where
  | A | H
  deriving DecidableEq, Repr

def Domain.name : Domain → String
  | .A => "A"
  | .H => "H"

def Domain.fieldName : Domain → String
  | .A => "Goldilocks^2"
  | .H => "GF(2^128)"

/-- A guard against profile flags or compiler output that changes the
specialized one-phase, unlinked V2 packet format. -/
structure Shape where
  domainNames : List String
  phaseCount : ℕ
  phaseMessages : List (String × ℕ)
  linked : Bool
  sealed : Bool

def checkShape (s : Shape) : Bool :=
  decide (s.domainNames = ["A", "H"] ∧ s.phaseCount = 1 ∧
    s.phaseMessages = [("H", 1), ("A", 128), ("A", 128)] ∧
    s.linked = false ∧ s.sealed = true)

theorem checkShape_fields (s : Shape) (h : checkShape s = true) :
    s.domainNames = ["A", "H"] ∧ s.phaseCount = 1 ∧
    s.phaseMessages = [("H", 1), ("A", 128), ("A", 128)] ∧
    s.linked = false ∧ s.sealed = true := by
  exact of_decide_eq_true h

/-- Native `FieldValues::decode_range` for the modular MAC's quotient;
the report pins Qbar = 13105. -/
def readQuotients : ℕ → List Byte → Option (List Byte)
  | 0, bytes => some bytes
  | n + 1, bytes => do
      let (b, rest) ← GordieHowe.SPBCS.Enc.takeFin 2 bytes
      if (b 0).val + 256 * (b 1).val ≥ 13105 then none
      else readQuotients n rest

/-- The native `FieldValues` phase-1 decoder, in compiled declaration order:
H's one full scalar, 128 bounded two-byte quotients, then 128 canonical
Goldilocks prime-subfield carry masks. -/
def readPhaseMessages (bytes : List Byte) : Option (List Byte) := do
  let (_, rest) ← (rawFieldArray Codec.FieldBytes.gf2_128 1).parse bytes
  let rest ← readQuotients 128 rest
  let (_, rest) ← readElements Codec.FieldBytes.goldilocksExt2 goldilocks2 true 128 rest
  let (_, countedRest) ← GordieHowe.SPBCS.Enc.takeFin 1296 bytes
  if countedRest = rest then pure rest else none

/-- Expand the 16-bit range encoding to the canonical full Goldilocks²
field encoding that `FieldValues::absorb` writes to the main transcript. -/
def readQuotientTranscript : ℕ → List Byte → Option (List Byte × List Byte)
  | 0, bytes => some ([], bytes)
  | n + 1, bytes => do
      let (b, rest) ← GordieHowe.SPBCS.Enc.takeFin 2 bytes
      if (b 0).val + 256 * (b 1).val ≥ 13105 then none else
        let (tail, after) ← readQuotientTranscript n rest
        pure (List.ofFn b ++ List.replicate 14 0 ++ tail, after)

/-- Expand a canonical prime-subfield carry mask to its full Goldilocks²
field encoding. Canonicality is checked by `readPhaseMessages` first. -/
def readCarryTranscript : ℕ → List Byte → Option (List Byte × List Byte)
  | 0, bytes => some ([], bytes)
  | n + 1, bytes => do
      let (b, rest) ← GordieHowe.SPBCS.Enc.takeFin 8 bytes
      let (tail, after) ← readCarryTranscript n rest
      pure (List.ofFn b ++ List.replicate 8 0 ++ tail, after)

/-- The three native `FieldValues::absorb` array writes in compiled message
order. The physical quotient and carry encodings are narrower than these
full-width transcript writes. -/
def phaseTranscriptWrites (messages : List Byte) : Option (List Byte) := do
  if readPhaseMessages messages != some [] then none else
    let (h, rest) ← GordieHowe.SPBCS.Enc.takeFin 16 messages
    let (q, rest) ← readQuotientTranscript 128 rest
    let (carry, rest) ← readCarryTranscript 128 rest
    if !rest.isEmpty then none else
      pure (Enc.tagArray :: Enc.le64 1 ++ List.ofFn h ++
        Enc.tagArray :: Enc.le64 128 ++ q ++
        Enc.tagArray :: Enc.le64 128 ++ carry)

/-- The native report's phase-one total: 16 + 256 + 1024 bytes. -/
def phaseMessageBytes : ℕ := 16 + 128 * 2 + 128 * 8

example : phaseMessageBytes = 1296 := by decide

/-- Guard the native SHA-256 V2 byte widths and the absence of a link
subsection. The remaining Ligero and GKR counts come from the compiled plan
and are checked structurally by each component reader. -/
def checkLayouts (aOuter hOuter : OuterShape) (a h : Layout) : Bool :=
  decide (aOuter.rootBytes = 32 ∧ hOuter.rootBytes = 32 ∧
    aOuter.linkMuElts = 0 ∧ hOuter.linkMuElts = 0 ∧
    aOuter.linkAdviceBytes = 0 ∧ hOuter.linkAdviceBytes = 0 ∧
    aOuter.linkGkrElts = 0 ∧ hOuter.linkGkrElts = 0 ∧
    a.saltBytes = 64 ∧ h.saltBytes = 64 ∧
    a.digestBytes = 32 ∧ h.digestBytes = 32)

/-! ### Native seed-41 profile and byte-count fixture -/

/-- The compiled report's serial domain order and three phase-one messages.
The report's MAC tail gives Qbar = 13105 for the quotient codec. -/
def signedShape : Shape :=
  ⟨["A", "H"], 1, [("H", 1), ("A", 128), ("A", 128)], false, true⟩

/-- `GH_PROOF_BYTES`'s outer ZkProof counts. A's single-hand GKR has 374
field elements; H's has 335. The H packing stage sends 17 and its root
measurement sends 8. -/
def aOuter : OuterShape :=
  ⟨[29], 0, 0, 0, 32, [], some 374, 0, 2, 0⟩

def hOuter : OuterShape :=
  ⟨[63], 0, 0, 0, 32, [], some 335, 17, 8, 0⟩

/-- The evaluation layouts in the two PQ_PARAMS records. `before` is
overwritten by `componentLayout`; these records carry the proof's native
response sizes, request counts, sent-row counts and Merkle depth bounds. -/
def aLayout : Layout :=
  ⟨0, 512, 17, 9, 0, 0, 49, 64, 30, 13, 32⟩

def hLayout : Layout :=
  ⟨0, 653, 29, 10, 0, 0, 34, 64, 54, 15, 32⟩

/-- Native `DomainPlan::stream_points.back` at the evaluation constraint
point. The plan gives A/H 32/64 total gamma-plus-alphal draws, and grants
four field widths per draw. `LigeroParam::ngamma = ceil(nw/w)` gives 29/53;
the remaining linear rows are 3/11. -/
def aGammaRows : ℕ := 29
def hGammaRows : ℕ := 53
def aAlphaRows : ℕ := 3
def hAlphaRows : ℕ := 11
def aConstraintGrant : ℕ := 2048
def hConstraintGrant : ℕ := 4096

example : aGammaRows + aAlphaRows = 32 ∧
    hGammaRows + hAlphaRows = 64 ∧
    aConstraintGrant = 4 * 16 * (aGammaRows + aAlphaRows) ∧
    hConstraintGrant = 4 * 16 * (hGammaRows + hAlphaRows) := by decide

/-- The 16 `GF2_128<>::of_scalar(1 << i)` elements serialized by the
LLVM-21 native field, represented as little-endian 128-bit polynomial values.
This fixes the binary column decoder to this exact native initialized basis. -/
def nativeBeta128 : Fin 16 → GF2_128 :=
  ![0x00000000000000000000000000000001#128,
    0x5c5971877501d4b8f1871e01b64fda4c#128,
    0x8bb99658eaf2cae0a6e310fb6e176ea8#128,
    0xb61e08da12f9665c3f8de8a2f9ff7eed#128,
    0xa76c2e634c6483ae9ba3282087a3f827#128,
    0x54944ff4a5269cedf7af4e93629f689e#128,
    0x5439ecfd75a950d8d0765f1873309b88#128,
    0x49ecdfbe06777b02e566f9fc3d9b58a2#128,
    0x97a401b733e66a9319af205497f8e2d0#128,
    0x789fd7793ce7523860e4dbdce9777814#128,
    0xaa440b2d4b546256c0f157187adbc05b#128,
    0x79f2cadb70b6115d222f207d0d8ad9f9#128,
    0xae72af7894ce037df6d1f84fb66c52b8#128,
    0xd6f226d783d454db4af94ef056d28a30#128,
    0x057d918d494925fc0f37a0a4d91b4220#128,
    0x18d4bbb6833c5ae8b683012350e55753#128]

theorem nativeBeta_fixed (i : Fin 16) :
    (nativeBeta128 i) ^ (2 ^ 16) = nativeBeta128 i := by
  fin_cases i <;> decide +kernel

/-- The native binary subfield membership test can be evaluated as a
Frobenius fixed-point check, avoiding a search through all 65536 scalars. -/
def nativeBinaryReader : SubfieldReader GF2_128 2 where
  decode b := some (binaryEmbed nativeBeta128 b)
  contains x := decide (x ^ (2 ^ 16) = x)
  decode_contains b x h := by
    have hx : x = binaryEmbed nativeBeta128 b := (Option.some.inj h).symm
    subst x
    apply decide_eq_true
    unfold binaryEmbed
    rw [sum_pow_char_pow]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs
    · exact nativeBeta_fixed i
    · simp

example : checkShape signedShape = true := by decide
example : checkLayouts aOuter hOuter aLayout hLayout = true := by decide
example : rootOffset 16 aOuter = 464 ∧ rootOffset 16 hOuter = 1008 := by decide
example : before 16 aOuter = 6512 ∧ before 16 hOuter = 6800 := by decide

/-- Physical component sizes of the accepted seed-41 proof. The 12 run
header bytes per domain encode three alternating runs. -/
def aComponentBytes : ℕ :=
  8464 + 8496 + 3136 + 12 + 23128 + 4 + 8032
def hComponentBytes : ℕ :=
  10912 + 10784 + 2176 + 12 + 28900 + 4 + 8096

example : aComponentBytes = 51272 ∧ hComponentBytes = 60884 := by decide
example : before 16 aOuter + aComponentBytes = 57784 ∧
    before 16 hOuter + hComponentBytes = 67684 := by decide
example : 32 + phaseMessageBytes + 57784 + 67684 + 32 = 126828 := by decide

/-- The specialized signed packet parser. `beta` must be the initialized
native GF(2¹⁶) basis inside GF(2¹²⁸); its construction from C++ remains a
separate correspondence obligation. Both field-domain readers advance from
the previous one's remainder, and the packet reader checks the final seal. -/
def readSignedPacket (shape : Shape)
    (aOuter hOuter : OuterShape) (a h : Layout)
    (beta : Fin 16 → GF2_128) (proof : ByteArray) : Option (Packet 32) := do
  if !checkShape shape || !checkLayouts aOuter hOuter a h then none else
    readPacket 32 readPhaseMessages
      [componentReader Codec.FieldBytes.goldilocksExt2 goldilocks2 aOuter a false,
       componentReader Codec.FieldBytes.gf2_128 (gf2_128 2 beta) hOuter h false]
      proof

theorem readSignedPacket_partition (shape : Shape)
    (aOuter hOuter : OuterShape) (a h : Layout)
    (beta : Fin 16 → GF2_128) (proof : ByteArray) {p : Packet 32}
    (hp : readSignedPacket shape aOuter hOuter a h beta proof = some p) :
    proof.data.toList.map UInt8.toFin =
      List.ofFn p.seed ++ p.messages ++ p.domains.flatten ++ List.ofFn p.sealBytes := by
  dsimp [readSignedPacket] at hp
  split_ifs at hp
  exact readPacket_partition 32 readPhaseMessages _ proof hp

/-- The seed-41 compiled layout specialized to the signed V2 payment. The
same layout is used for proofs of this compiled program with any seed or
statement; only the dynamic run and sibling lengths vary. -/
def readSignedProof (beta : Fin 16 → GF2_128) (proof : ByteArray) :
    Option (Packet 32) :=
  readSignedPacket signedShape aOuter hOuter aLayout hLayout beta proof

def readNativeSignedProof (proof : ByteArray) : Option (Packet 32) :=
  readPacket 32 readPhaseMessages
    [componentReader Codec.FieldBytes.goldilocksExt2 goldilocks2 aOuter aLayout false,
     componentReader Codec.FieldBytes.gf2_128 nativeBinaryReader hOuter hLayout false]
    proof

theorem readNativeSignedProof_partition (proof : ByteArray) {p : Packet 32}
    (hp : readNativeSignedProof proof = some p) :
    proof.data.toList.map UInt8.toFin =
      List.ofFn p.seed ++ p.messages ++ p.domains.flatten ++ List.ofFn p.sealBytes :=
  readPacket_partition 32 readPhaseMessages _ proof hp

theorem readSignedProof_partition (beta : Fin 16 → GF2_128)
    (proof : ByteArray) {p : Packet 32}
    (hp : readSignedProof beta proof = some p) :
    proof.data.toList.map UInt8.toFin =
      List.ofFn p.seed ++ p.messages ++ p.domains.flatten ++ List.ofFn p.sealBytes :=
  readSignedPacket_partition signedShape aOuter hOuter aLayout hLayout beta proof hp

/-- The logical verification schedule. A batch and GKR branch inherit their
domain's fork point; the list records their deterministic join order even
when native execution uses threads. -/
inductive Event where
  | seed
  | statement
  | receiveRoot (d : Domain)
  | receiveLdt (d : Domain)
  | writeH (d : Domain)
  | phaseChallenge
  | phaseMessage (d : Domain)
  | forkDomain (d : Domain)
  | batch (d : Domain) (i : ℕ)
  | gkr (d : Domain) (branch : ℕ)
  | joinNested (d : Domain)
  | opening (d : Domain)
  | seal
  deriving DecidableEq, Repr

def reductions (d : Domain) (batchCount : ℕ) : List Event :=
  (List.range batchCount).map (Event.batch d) ++
    [Event.gkr d batchCount, Event.joinNested d]

def schedule (aBatches hBatches : ℕ) : List Event :=
  [.seed, .statement, .receiveRoot .A, .receiveRoot .H,
   .receiveLdt .A, .writeH .A, .receiveLdt .H, .writeH .H,
   .phaseChallenge, .phaseMessage .H, .phaseMessage .A, .phaseMessage .A,
   .forkDomain .A, .forkDomain .H] ++
    reductions .A aBatches ++ reductions .H hBatches ++
    [.opening .A, .opening .H, .seal]

/-- The first fourteen events are independent of batch counts and show the
interleaved main-transcript H writes before phase one and the fork. -/
theorem schedule_prefix (aBatches hBatches : ℕ) :
    (schedule aBatches hBatches).take 14 =
      [.seed, .statement, .receiveRoot .A, .receiveRoot .H,
       .receiveLdt .A, .writeH .A, .receiveLdt .H, .writeH .H,
       .phaseChallenge, .phaseMessage .H, .phaseMessage .A, .phaseMessage .A,
       .forkDomain .A, .forkDomain .H] := by
  simp [schedule]

/-- Metadata of the genuine accepted seed-41 native V2 signed proof stored at
`analysis/fixtures/signed-v2-seed41.proof`. -/
def nativeSeed41ProofBytes : ℕ := 126828
def nativeSeed41SHA256 : String :=
  "726c025abd9e43616c2cfbf8df59a06df91e8dbedc58738003e49cedebde4d4d"

/-- The native benchmark's deterministic public statement is recorded as
`analysis/fixtures/signed-v2-seed41.statement`: 1312 ML-DSA-44 public-key
bytes followed by the 32-byte SHA-256 payment ID. The benchmark derives the
key from seed bytes 0..31 and hashes its payment preimage after replacing the
prefix by that public key. These raw application bytes still require the
compiled statement-node codec before they can be used in `initialMain`. -/
def nativeSeed41StatementBytes : ℕ := 1312 + 32
def nativeSeed41StatementSHA256 : String :=
  "694a1d24761218cbdd2f288a8ff0055f539d22d242a7276ec2b26e6100309ccc"
def nativeSeed41PaymentId : String :=
  "c5b081b243ce9cea2a21313de58ae8f317bc07d99c29913bdbd8e808374924e7"

/-- `analysis/fixtures/signed-v2-seed41.phase-writes` records the exact
three `FieldValues::absorb` writes in the native seed-41 prover. The script
`formal/scripts/check_signed_v2_wire.lean` compares it byte-for-byte with
`phaseTranscriptWrites` on the physical proof's parsed messages. -/
def nativeSeed41PhaseWritesSHA256 : String :=
  "5744abede4703b2fb3eae7f8bba906f8e41b6d8a6ab502f387cb19327678690b"

example : nativeSeed41StatementBytes = 1344 := by decide

end GordieHowe.Folding.V2WalletWireSigned
