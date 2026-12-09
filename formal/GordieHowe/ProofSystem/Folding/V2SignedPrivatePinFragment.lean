-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2SignedPrivatePinDecode

@[expose] public section

/-!
# Extracted relations for the byte-derived binary branch

These projections reuse the compact affine and SHA fragment certificates.
Their proofs perform no source-row enumeration. A proof of each fragment's
ordered corner identities remains a separate structural certificate; the
standalone streaming differential measures those identities on seed-41.
-/

namespace GordieHowe.Folding.V2SignedPrivatePinFragment

open GordieHowe GKR SwitchChain SwitchFlatSchedule
open GordieHowe.Folding.AggregateNativeRows
open GordieHowe.Folding.AggregateNativeScheme
open GordieHowe.Folding.V2SignedPrivatePinDecode
open GordieHowe.Folding.V2SignedPrivateSourceEmbed
open GordieHowe.Folding.V2SignedPrivateTraceCheck
open GordieHowe.Folding.V2SignedPrivateCorners
open GordieHowe.Folding.V2SignedPrivateOuter

variable {b m e t : ℕ} {A : Oracle GoldilocksExt4} {H : Oracle GF2_256}

theorem compact_gates_of_decoded_extraction
    (L : Branch A b m)
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : ShapeChain GF2_256 H.code.k depth)
    (w : AggregationVerified.Assignments A H)
    (hw : ((),w) ∈ AggregationVerified.relation
      (pair L (p.binaryBranch sites site depth positive shapes)))
    (trace : V2SignedPrivateTraceCheck.Trace)
    (fragment : Fragment p.program trace)
    (v : ℕ → GF2_256) (hone : v 0 = 1)
    (hcoord : ∀ q : Fin H.code.k, ∀ lane : Fin 16,
      v (1 + 16*q.val + lane.val) = GKRClaims.assignment w.2 (q,lane))
    (payload : PayloadBits) (cells : PayloadCells)
    (inverse : Fin 54 → GF2_256)
    (hslots : Interprets trace.slotsShape v payload cells inverse)
    (hmatch : trace.matches = true) :
    PayloadGates trace.base trace.coefficients trace.betas
      (trace.beta[0]!) trace.placeholder payload cells ∧
    CanonicalGates (fun i => trace.sources[i.val]!.short)
      payload cells inverse := by
  exact gates_of_extracted_source p.program trace fragment
    (GKRClaims.assignment w.2)
    (p.source_literal_of_extracted L sites site depth positive shapes w hw)
    v hone hcoord payload cells inverse hslots hmatch

theorem sha_rows_of_decoded_extraction
    (L : Branch A b m)
    (p : CertifiedSection H.code.k e t (256*m))
    (sites : ℕ)
    (site : Fin sites → ProjectedQuadratics.Site GF2_256
      (GKRClaims.Coordinate H.code.k) b)
    (depth : ℕ) (positive : 0 < depth)
    (shapes : ShapeChain GF2_256 H.code.k depth)
    (w : AggregationVerified.Assignments A H)
    (trace : AggregateNativeSHATrace.Trace) (outputs : Array ℕ)
    (zeroCell firstWord : ℕ) (nonceCell : Fin 512 → ℕ)
    (claimed : Fin 32 → GordieHowe.QROM.Byte)
    (fragment : SHAFragment p.program trace outputs zeroCell firstWord
      nonceCell claimed)
    (hw : ((),w) ∈ AggregationVerified.relation
      (pair L (p.binaryBranch sites site depth positive shapes)))
    (v : ℕ → GF2_256) (hone : v 0 = 1)
    (hcoord : ∀ q : Fin H.code.k, ∀ lane : Fin 16,
      v (1 + 16*q.val + lane.val) = GKRClaims.assignment w.2 (q,lane)) :
    (∀ i : Fin trace.gateCount, AggregateNativeSHAEmitter.termSum v
      (AggregateNativeSHAPacket.rewire
        (AggregateNativeSHALeafBound.slot zeroCell firstWord nonceCell)
        (trace.row i.val)) = 0) ∧
    (∀ i : Fin 256, AggregateNativeSHAEmitter.termSum v
      (AggregateNativeSHALeafBound.pinRow
        (AggregateNativeSHALeafBound.slot zeroCell firstWord nonceCell
          (outputs[i.val]!))
        (AggregateNativeSHALeafBound.digestBit claimed i)) = 0) := by
  exact sha_rows_of_extracted_source p.program trace outputs zeroCell firstWord
    nonceCell claimed fragment (GKRClaims.assignment w.2)
    (p.source_literal_of_extracted L sites site depth positive shapes w hw)
    v hone hcoord

end GordieHowe.Folding.V2SignedPrivatePinFragment
