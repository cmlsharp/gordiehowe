-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHALeaf
public import GordieHowe.ProofSystem.Folding.V2WalletWireHLeafPacket

@[expose] public section

/-! The generic 16-block H leaf circuit uses the exact parsed signed-packet
nonce and the authenticated column's canonical 56 field encodings. -/

namespace GordieHowe.Folding.AggregateNativeSHALeafPacket

open AggregateNativeSHALeaf V2WalletWireSigned V2WalletHash
open GordieHowe.QROM GordieHowe.SPBCS

def packetNonce (h : V2WalletWireSignedRows.HCert)
    (request : Fin 34) : AggregateNativeSHALeaf.Nonce :=
  (Codec.chunks 34 64 h.nonces) request

def packetRows (_h : V2WalletWireSignedRows.HCert)
    (rf : GF2_128 × GF2_128)
    (sent : V2OpeningEquations.Entries GF2_128 53 34)
    (request : Fin 34) : AggregateNativeSHALeaf.Rows :=
  signedRows Codec.FieldBytes.gf2_128 rf sent request

theorem message_eq_packet (h : V2WalletWireSignedRows.HCert)
    (rf : GF2_128 × GF2_128)
    (sent : V2OpeningEquations.Entries GF2_128 53 34)
    (request : Fin 34) :
    AggregateNativeSHALeaf.message (packetNonce h request)
      (packetRows h rf sent request) =
        V2WalletWireHLeafPacket.hLeafMessage h rf sent request := by
  simp only [AggregateNativeSHALeaf.message, packetNonce, packetRows,
    V2WalletWireHLeafPacket.hLeafMessage]
  rw [AggregateNativeSHALeaf.signed_column_bytes]

theorem padded_packet_length (h : V2WalletWireSignedRows.HCert)
    (rf : GF2_128 × GF2_128)
    (sent : V2OpeningEquations.Entries GF2_128 53 34)
    (request : Fin 34) :
    (SHA256.pad (V2WalletWireHLeafPacket.hLeafMessage h rf sent request)).length = 1024 := by
  rw [← message_eq_packet]
  simpa [AggregateNativeSHALeaf.padded] using
    AggregateNativeSHALeaf.padded_length (packetNonce h request)
      (packetRows h rf sent request)

end GordieHowe.Folding.AggregateNativeSHALeafPacket
