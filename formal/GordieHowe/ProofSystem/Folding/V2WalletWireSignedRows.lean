-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWirePhaseRows

@[expose] public section

/-! Constructive acceptance by the actual signed V2 packet parser from
original source bytes and typed local row certificates. -/

namespace GordieHowe.Folding.V2WalletWireSignedRows

open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireOuter
open GordieHowe.Folding.V2WalletWireOuterRows
open GordieHowe.Folding.V2WalletWirePhaseRows
open GordieHowe.Folding.V2WalletWireParseRows
open GordieHowe.Folding.V2WalletWirePublicBlock
open GordieHowe.Folding.V2WalletWirePublicRunReader
open GordieHowe.Folding.V2WalletWirePublicControls
open GordieHowe.Folding.WalletBlockRouting
open GordieHowe.SPBCS

abbrev Byte := GordieHowe.QROM.Byte

abbrev ACert := DomainCert Codec.FieldBytes.goldilocksExt2
  V2WalletWireFields.goldilocks2 aOuter aLayout

abbrev HCert := DomainCert Codec.FieldBytes.gf2_128
  nativeBinaryReader hOuter hLayout

def signedBytes (seed : Fin 32 → Byte) (phase : PhaseCert)
    (a : ACert) (h : HCert) (sealBytes : Fin 32 → Byte) : List Byte :=
  List.ofFn seed ++ phase.bytes ++ a.section ++ h.section ++
    List.ofFn sealBytes

def signedPacket (seed : Fin 32 → Byte) (phase : PhaseCert)
    (a : ACert) (h : HCert) (sealBytes : Fin 32 → Byte) : Packet 32 :=
  ⟨seed, phase.bytes, [a.section, h.section], sealBytes⟩

/-- No native parse-success premise: all three phase messages, both complete
field components, and the final 32-byte seal are consumed from one original
signed packet byte list. -/
theorem readNativeSignedProof_of_certs
    (seed : Fin 32 → Byte) (phase : PhaseCert)
    (a : ACert) (h : HCert) (sealBytes : Fin 32 → Byte) :
    readNativeSignedProof (proofOfList
      (signedBytes seed phase a h sealBytes)) =
        some (signedPacket seed phase a h sealBytes) := by
  change readPacket 32 readPhaseMessages
    [componentReader Codec.FieldBytes.goldilocksExt2
      V2WalletWireFields.goldilocks2 aOuter aLayout false,
     componentReader Codec.FieldBytes.gf2_128
      nativeBinaryReader hOuter hLayout false]
    (proofOfList (List.ofFn seed ++ phase.bytes ++ a.section ++
      h.section ++ List.ofFn sealBytes)) =
      some ⟨seed, phase.bytes, [a.section, h.section], sealBytes⟩
  apply readPacket_two_of_sections
  · simpa only [List.append_assoc] using
      phase.reader (a.section ++ h.section ++ List.ofFn sealBytes)
  · simpa only [List.append_assoc] using
      a.reader (h.section ++ List.ofFn sealBytes)
  · exact h.reader (List.ofFn sealBytes)

/-- The same conclusion for the original physical packet or decoded block
lane. It is enough to prove that its committed bytes equal the typed
certificate serialization, a relation the bit-address circuit can enforce. -/
theorem readNativeSignedProof_physical (proof : ByteArray)
    (seed : Fin 32 → Byte) (phase : PhaseCert)
    (a : ACert) (h : HCert) (sealBytes : Fin 32 → Byte)
    (hbytes : proof.data.toList.map UInt8.toFin =
      signedBytes seed phase a h sealBytes) :
    readNativeSignedProof proof =
      some (signedPacket seed phase a h sealBytes) := by
  rw [proof_eq_proofOfList proof _ hbytes]
  exact readNativeSignedProof_of_certs seed phase a h sealBytes

set_option maxRecDepth 4096 in
/-- The exact ordered wallet lane decoded from committed field bit cells is
accepted whenever its bytes match the typed signed certificates. No extra
copy of the wallet packet or free parser-acceptance hypothesis appears. -/
theorem readNativeSignedProof_block_lane {F : Type} [Field F] [DecidableEq F]
    {B m : ℕ} (len : Fin B → Fin (2^64))
    (fits : (WalletBlockRouting.layout len).length ≤ m * 32)
    (cells : (Fin (m * 32) × Fin 8) → F)
    (j : Fin B)
    (seed : Fin 32 → Byte) (phase : PhaseCert)
    (a : ACert) (h : HCert) (sealBytes : Fin 32 → Byte)
    (hbytes : List.ofFn
      (decodedPacket (len j).val
        (laneCells len (cells ∘ blockSlotCell len fits) j)) =
      signedBytes seed phase a h sealBytes) :
    readNativeSignedProof
      (V2WalletWireBlockPorts.walletProof len
        (decodedSlots len (cells ∘ blockSlotCell len fits)) j) =
      some (signedPacket seed phase a h sealBytes) := by
  rw [walletProof_decoded_eq_local]
  apply readNativeSignedProof_physical _ seed phase a h sealBytes
  rw [localProof_bytes]
  exact hbytes

end GordieHowe.Folding.V2WalletWireSignedRows
