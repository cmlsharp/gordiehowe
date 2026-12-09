-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedFreshCompletion
public import GordieHowe.ProofSystem.Folding.V2SignedPrivateLeaf
public import GordieHowe.ProofSystem.Folding.AggregateNativeSHALeafBound

@[expose] public section

/-!
# Selected compact H leaves from a freshly constructed signed packet

The private Boolean ports and the public alternating run controls construct
canonical bytes before the parser runs. The local affine gates then identify
the complete native 960-byte leaf payload on that parsed packet.
-/

namespace GordieHowe.Folding.V2SignedPrivateCompleted

open GordieHowe GordieHowe.Folding.V2SignedFreshCompletion
open GordieHowe.Folding.V2SignedPrivateOuter
open GordieHowe.Folding.V2SignedPrivateLeaf
open GordieHowe.Folding.V2OpeningPrivateLeaf
open GordieHowe.SPBCS GordieHowe.QROM
open V2OpeningEquations V2AuthenticatedOpening V2WalletWireSignedRows
open V2WalletWireSigned

set_option maxRecDepth 4096

private theorem rawFieldArray_columnBytes (x : Fin 56 → K) :
    (V2ResponseReplay.rawFieldArray Codec.FieldBytes.gf2_128 56).ser x =
      AggregateNativeSHALeaf.columnBytes
        (fun i => Codec.FieldBytes.gf2_128.toBytes (x i)) := by
  rfl

private theorem private_column_payload (placeholder : Sent) (j : Fin 34)
    (bits : PayloadBits) :
    column (payloadValue bits 1, payloadValue bits 0)
      (privateEntries placeholder j (privateWords bits)) j =
        payloadValue bits := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
          have hw := congrArg (fun f : Fin 54 → K => f i)
            (wordsOf_private placeholder j (privateWords bits))
          simpa [column, wordsOf, privateWords, payloadValue] using hw

/-- The SHA circuit's tagged message is exactly the native compact H input
constructed from the selected nonce and 56 typed word ports. -/
theorem message_eq_private_input (salt : Fin 64 → GordieHowe.QROM.Byte)
    (placeholder : Sent) (j : Fin 34) (bits : PayloadBits) :
    AggregateNativeSHALeaf.message salt
      (AggregateNativeSHALeafPorts.encodedRows bits) =
      1 :: inputBytes salt (payloadValue bits 1, payloadValue bits 0)
        (privateEntries placeholder j (privateWords bits)) j := by
  simp only [AggregateNativeSHALeaf.message, inputBytes,
    private_column_payload, rawFieldArray_columnBytes]
  rfl

/-- The checked native SHA gates and 256 physical public digest pins bind a
selected compact leaf digest to the reconstructed column's exact bytes. -/
theorem bound_digest_native_input
    (trace : AggregateNativeSHATrace.Trace) (outputs : Array ℕ)
    (htrace : trace.shapeCheck = true)
    (hshape : AggregateNativeSHAGenericSchedule.leafCheck trace outputs = true)
    (hfinal : AggregateNativeSHAGenericSchedule.leafFinalFeedCheck = true)
    (zeroCell firstWord : ℕ) (nonceCell : Fin 512 → ℕ)
    (v : ℕ → GF2_256) (hone : v 0 = 1)
    (hzero : v (1 + zeroCell) = 0)
    (salt : Fin 64 → GordieHowe.QROM.Byte)
    (bits : PayloadBits) (claimed : Fin 32 → GordieHowe.QROM.Byte)
    (placeholder actual : Sent) (j : Fin 34) (rf : K × K)
    (hinput : inputBytes salt
      (payloadValue bits 1, payloadValue bits 0)
      (privateEntries placeholder j (privateWords bits)) j =
      inputBytes salt rf actual j)
    (hnonce : ∀ z : Fin 512, v (1 + nonceCell z) =
      AggregateNativeSHAGates.bit
        ((BitVec.ofNat 8 (salt ⟨z.val / 8, by omega⟩).val).getLsbD (z.val % 8)))
    (hwords : ∀ (r : Fin 56) (b : Fin 128),
      v (1 + firstWord + 128 * r.val + b.val) =
        AggregateNativeSHAGates.bit (bits r b))
    (hgates : ∀ i : Fin trace.gateCount, AggregateNativeSHAEmitter.termSum v
      (AggregateNativeSHAPacket.rewire
        (AggregateNativeSHALeafBound.slot zeroCell firstWord nonceCell)
        (trace.row i.val)) = 0)
    (hpins : ∀ i : Fin 256, AggregateNativeSHAEmitter.termSum v
      (AggregateNativeSHALeafBound.pinRow
        (AggregateNativeSHALeafBound.slot zeroCell firstWord nonceCell
          (outputs[i.val]!))
        (AggregateNativeSHALeafBound.digestBit claimed i)) = 0) :
    claimed = V2WalletHash.SHA256.digest (1 :: inputBytes salt rf actual j) := by
  have h := AggregateNativeSHALeafBound.bound_digest trace outputs htrace
    hshape hfinal zeroCell firstWord nonceCell v hone hzero salt bits claimed
    hnonce hwords hgates hpins
  rw [message_eq_private_input, hinput] at h
  exact h

/-- All selected leaf inputs are determined by source-shaped local gates on
one strictly parsed, newly serialized signed packet. Unselected row values
stay equal to the public surrogate. -/
theorem completed_selected_inputs
    (seed : Fin 32 → GordieHowe.QROM.Byte) (phase : V2WalletWirePhaseRows.PhaseCert)
    (aCert : V2WalletWireSignedRows.ACert)
    (baseH : V2WalletWireSignedRows.HCert)
    (sealBytes : Fin 32 → GordieHowe.QROM.Byte)
    (hidden : ℕ) (hhidden : hidden ≤ 34)
    (nonceBits : Fin (512 * hidden) → Bool)
    (payload : Fin 34 → PayloadBits)
    (ports : GatedPort baseH hidden payload)
    (grid : HGrid) (responses : HResponses) (ch : HChallenges)
    (batch : HBatch) (alpha : Fin 53 → Fin 619 → K)
    (placeholder : Sent) (ix : Fin 34 ↪ Fin (9795 - 653))
    (eExt hExt : Fin 9795 → K)
    (baseRF : Fin 34 → K × K)
    (hbase : ∀ j : Fin 34, j.val < hidden →
      baseRF j = reconstruct grid responses ch batch alpha placeholder ix eExt hExt j)
    (hgates : ∀ j : Fin 34, j.val < hidden →
      PayloadGates (baseRF j) (rowCoefficients ch alpha)
        (batchCoefficients batch (grid.y (grid.leaf (ix j))))
        (batchRow batch.r (grid.y (grid.leaf (ix j))))
        (sourceWords placeholder j) (payload j) (ports.cells j)) :
    ∃ h : V2WalletWireSignedRows.HCert, ∃ actual : Sent,
      readNativeSignedProof (V2WalletWireParseRows.proofOfList
        (signedBytes seed phase aCert h sealBytes)) =
          some (signedPacket seed phase aCert h sealBytes) ∧
      sentRows 53 h.rows.values = some actual ∧
      h.nonces = V2SignedPrivateNonce.nonceVector hidden hhidden
        baseH.nonces nonceBits ∧
      (∀ j : Fin 34, j.val < hidden →
        inputBytes ((Codec.chunks 34 64 h.nonces) j)
          (payloadValue (payload j) 1, payloadValue (payload j) 0)
          (privateEntries placeholder j (privateWords (payload j))) j =
        inputBytes ((Codec.chunks 34 64 h.nonces) j)
          (reconstruct grid responses ch batch alpha actual ix eExt hExt j)
          actual j) ∧
      (∀ j : Fin 34, j.val < hidden →
        V2WalletHash.SHA256.digest
          (AggregateNativeSHALeaf.message ((Codec.chunks 34 64 h.nonces) j)
            (AggregateNativeSHALeafPorts.encodedRows (payload j))) =
        V2WalletHash.SHA256.digest
          (1 :: inputBytes ((Codec.chunks 34 64 h.nonces) j)
            (reconstruct grid responses ch batch alpha actual ix eExt hExt j)
            actual j)) ∧
      (∀ i : ℕ, ¬ hiddenRow hidden i →
        h.rows.values[i]? = baseH.rows.values[i]?) := by
  obtain ⟨h, actual, heq, hstrict, hparse, hselected, hunselected⟩ :=
    exists_completed_packet_gated seed phase aCert baseH sealBytes hidden
      hhidden nonceBits payload ports
  refine ⟨h, actual, hstrict, hparse, ?_, ?_, ?_, hunselected⟩
  · subst h
    rfl
  · intro j hj
    have hrows := (payloadGates_iff_rows (baseRF j)
      (rowCoefficients ch alpha)
      (batchCoefficients batch (grid.y (grid.leaf (ix j))))
      (batchRow batch.r (grid.y (grid.leaf (ix j))))
      (sourceWords placeholder j) (payload j) (ports.cells j)).mp
      (hgates j hj)
    exact accepted_input grid responses ch batch alpha placeholder actual
      ix eExt hExt j ((Codec.chunks 34 64 h.nonces) j)
      (baseRF j) (hbase j hj) (privateWords (payload j))
      (hselected j hj).symm (payloadValue (payload j) 1)
      (payloadValue (payload j) 0) hrows.2
  · intro j hj
    rw [message_eq_private_input]
    have hrows := (payloadGates_iff_rows (baseRF j)
      (rowCoefficients ch alpha)
      (batchCoefficients batch (grid.y (grid.leaf (ix j))))
      (batchRow batch.r (grid.y (grid.leaf (ix j))))
      (sourceWords placeholder j) (payload j) (ports.cells j)).mp
      (hgates j hj)
    have hinput := accepted_input grid responses ch batch alpha
      placeholder actual ix eExt hExt j ((Codec.chunks 34 64 h.nonces) j)
      (baseRF j) (hbase j hj) (privateWords (payload j))
      (hselected j hj).symm (payloadValue (payload j) 1)
      (payloadValue (payload j) 0) hrows.2
    rw [hinput]

end GordieHowe.Folding.V2SignedPrivateCompleted
