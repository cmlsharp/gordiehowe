-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedFreshCompletion
public import GordieHowe.ProofSystem.Folding.V2WalletWireHLeafPacket
public import GordieHowe.ProofSystem.Folding.V2SignedSurrogateSeal

@[expose] public section

/-! The synthesized H suffix leaves the actual native transcript and its
ordered A/H fork fronts unchanged. -/

namespace GordieHowe.Folding.V2SignedFreshFront

open GordieHowe.Folding.V2SignedFreshCompletion
open GordieHowe.Folding.V2WalletWireSignedRows
open GordieHowe.Folding.V2WalletWireHLeafPacket
open GordieHowe.Folding.V2WalletWireOuterRows
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2SignedOpeningDisclosure
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2SignedSurrogateSeal

abbrev Byte := GordieHowe.QROM.Byte

theorem completed_h_nonce_prefix (base : HCert)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      V2WalletWireColumnRS.ColumnRow GordieHowe.SPBCS.Codec.FieldBytes.gf2_128
        nativeBinaryReader flag) :
    hNoncePrefix (completeSelectedH base hidden hhidden nonceBits privateRow) =
      hNoncePrefix base := by
  rfl

theorem completed_h_nonce_cut (base : HCert)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      V2WalletWireColumnRS.ColumnRow GordieHowe.SPBCS.Codec.FieldBytes.gf2_128
        nativeBinaryReader flag) :
    (completeSelectedH base hidden hhidden nonceBits privateRow).section.take 28496 =
      base.section.take 28496 := by
  rw [h_section_nonce_split, h_section_nonce_split]
  rw [completed_h_nonce_prefix]
  simp [hNoncePrefix_length]

theorem completed_h_length (base : HCert)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      V2WalletWireColumnRS.ColumnRow GordieHowe.SPBCS.Codec.FieldBytes.gf2_128
        nativeBinaryReader flag) :
    (completeSelectedH base hidden hhidden nonceBits privateRow).section.length =
      base.section.length := by
  rw [h_section_nonce_split, h_section_nonce_split]
  simp only [List.length_append, List.length_ofFn,
    V2WalletWirePublicLayout.u32Bytes_length]
  rw [completed_h_nonce_prefix]
  rw [V2WalletWireColumnRS.RunRows.bytes_length,
    V2WalletWireColumnRS.RunRows.bytes_length]
  rfl

/-- All six actual native main-transcript prefixes are identical before
and after the private H suffix is filled. -/
theorem completed_prefixes
    (seed : Fin 32 → Byte) (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : ACert) (base : HCert) (sealBytes : Fin 32 → Byte)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      V2WalletWireColumnRS.ColumnRow GordieHowe.SPBCS.Codec.FieldBytes.gf2_128
        nativeBinaryReader flag)
    (statement : ByteArray) (system : SystemMeta) :
    prefixes (signedPacket seed phase a base sealBytes) statement system =
      prefixes (signedPacket seed phase a
        (completeSelectedH base hidden hhidden nonceBits privateRow)
        sealBytes) statement system := by
  apply prefixes_eq_of_nonce_cut
    (signedPacket seed phase a base sealBytes)
    (signedPacket seed phase a
      (completeSelectedH base hidden hhidden nonceBits privateRow) sealBytes)
    statement system a.section a.section base.section
      (completeSelectedH base hidden hhidden nonceBits privateRow).section
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact (completed_h_length base hidden hhidden nonceBits privateRow).symm
  · rfl
  · exact (completed_h_nonce_cut base hidden hhidden nonceBits privateRow).symm

/-- The A and H nested fork fronts are likewise fixed by their public
prefixes; they do not read selected H nonce/column suffix bytes. -/
theorem completed_preGamma
    (seed : Fin 32 → Byte) (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : ACert) (base : HCert) (sealBytes : Fin 32 → Byte)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      V2WalletWireColumnRS.ColumnRow GordieHowe.SPBCS.Codec.FieldBytes.gf2_128
        nativeBinaryReader flag)
    (main : List Byte) (d : Domain) :
    V2WalletWireBranches.preGamma
      (signedPacket seed phase a base sealBytes) main d =
    V2WalletWireBranches.preGamma
      (signedPacket seed phase a
        (completeSelectedH base hidden hhidden nonceBits privateRow)
        sealBytes) main d := by
  cases d with
  | A =>
      exact preGamma_eq_of_nonce_cut
        (signedPacket seed phase a base sealBytes)
        (signedPacket seed phase a
          (completeSelectedH base hidden hhidden nonceBits privateRow) sealBytes)
        main .A a.section a.section rfl rfl rfl rfl rfl
  | H =>
      exact preGamma_eq_of_nonce_cut
        (signedPacket seed phase a base sealBytes)
        (signedPacket seed phase a
          (completeSelectedH base hidden hhidden nonceBits privateRow) sealBytes)
        main .H base.section
        (completeSelectedH base hidden hhidden nonceBits privateRow).section
        rfl rfl rfl
        (completed_h_length base hidden hhidden nonceBits privateRow).symm
        (completed_h_nonce_cut base hidden hhidden nonceBits privateRow).symm

/-- A sealed surrogate replay transfers to the freshly completed original
packet once the H branch's pre-E point and E response are shown equal. The
A branch is the identical state because its entire packet section is copied.
The parser, main-prefix and seal premises are proved here from construction. -/
theorem completed_joint_accepts
    (seed : Fin 32 → Byte) (phase : V2WalletWirePhaseRows.PhaseCert)
    (a : ACert) (base : HCert) (sealBytes : Fin 32 → Byte)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (privateRow : (flag : Bool) → ℕ →
      V2WalletWireColumnRS.ColumnRow GordieHowe.SPBCS.Codec.FieldBytes.gf2_128
        nativeBinaryReader flag)
    (statement : ByteArray) (sys : SystemMeta)
    (aState : V2SignedOpeningPair.AState)
    (hState hBaseState : V2SignedOpeningPair.HState)
    (I I' : V2OpeningReplay.Input GF2_128
      (V2WalletWireOuter.componentLayout 16 hOuter hLayout) 53 11 619 9795 32)
    (hI : hState.inputs = some I)
    (hI' : hBaseState.inputs = some I')
    (hpre : I.challenges.beforeE = I'.challenges.beforeE)
    (hresponses : I.packet.responses = I'.packet.responses)
    (haccept : V2SignedOpeningPair.joint sys
      ((), statement, V2WalletWireParseRows.proofOfList
        (signedBytes seed phase a base sealBytes))
      (some aState) (some hBaseState) = true) :
    V2SignedOpeningPair.joint sys
      ((), statement, V2WalletWireParseRows.proofOfList
        (signedBytes seed phase a
          (completeSelectedH base hidden hhidden nonceBits privateRow)
          sealBytes))
      (some aState) (some hState) = true := by
  apply joint_accepts_original_of_surrogate sys statement
    (V2WalletWireParseRows.proofOfList
      (signedBytes seed phase a
        (completeSelectedH base hidden hhidden nonceBits privateRow)
        sealBytes))
    (V2WalletWireParseRows.proofOfList
      (signedBytes seed phase a base sealBytes))
    (signedPacket seed phase a
      (completeSelectedH base hidden hhidden nonceBits privateRow) sealBytes)
    (signedPacket seed phase a base sealBytes)
    (some aState) (some aState) (some hState) (some hBaseState)
  · exact V2WalletWireSignedRows.readNativeSignedProof_of_certs
      seed phase a _ sealBytes
  · exact V2WalletWireSignedRows.readNativeSignedProof_of_certs
      seed phase a base sealBytes
  · exact (completed_prefixes seed phase a base sealBytes hidden hhidden
      nonceBits privateRow statement sys).symm
  · rfl
  · rfl
  · simpa using branchInput_eq_of_front
      GordieHowe.SPBCS.Codec.FieldBytes.gf2_128
      hState hBaseState I I' hI hI' hpre hresponses
  · exact haccept

end GordieHowe.Folding.V2SignedFreshFront
