-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.HViewInputs
public import GordieHowe.ProofSystem.Folding.V2WalletWireRootSigned

@[expose] public section

/-!
# H deferred product from packet and static view certificate

This composes the bit batch's source lane program, its physical field
challenges, and the stage/root challenge weights into the exact deferred
product consumed by `SignedPaymentRootChild.hAccumulateWithProducts`.
The certificate is parsed explicitly; no word coefficient is supplied by
the prover or by a regression trace.
-/

namespace GordieHowe.Folding.SignedPaymentHProductFromPacket

open GordieHowe
open GordieHowe.QROM
open GordieHowe.Folding.V2ResponseReplay
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireRootSigned
open GordieHowe.Folding.SignedPaymentHViewMap
open GordieHowe.Folding.SignedPaymentHViewInputs
open GordieHowe.Folding.SignedPaymentRootChild

/-- All 247,593 word coefficients, in native `BitViewMap::words()` order. -/
def wordWeights (m : Map) (x : Inputs) : Option (List GF2_128) :=
  (List.range 247593).mapM (probe m x.lb x.s x.u x.eq)

/-- SHA-256 of the uncompressed native `BitViewMap::params()` certificate.
The compiled signed profile fixes this map; callers cannot replace it with
another map of the same geometry. -/
def paramsDigest : List Byte :=
  [0xfe, 0xd7, 0x7d, 0x20, 0xb5, 0xd4, 0x12, 0x63,
   0x43, 0xcf, 0xd4, 0x83, 0xd2, 0x62, 0x0b, 0xfc,
   0x4c, 0x69, 0x86, 0x18, 0x1c, 0x95, 0x46, 0x6e,
   0x9c, 0xf0, 0xa1, 0x2e, 0x8a, 0x5e, 0xb8, 0x18]

def certifiedMap (params : ByteArray) : Option Map := do
  let raw := params.data.toList.map UInt8.toFin
  if List.ofFn (V2WalletHash.SHA256.digest raw) != paramsDigest then none else
  SignedPaymentHViewMap.parse params

/-- The native bit claim uses `D[k]` obtained by contracting the packet's
bit-phase equality vector with the fixed trace-dual basis. -/
def bitTerms (x : Inputs) (stage : Fin 336 → GF2_128)
    (root : Fin 368 → GF2_128) : List (ℕ × GF2_128) :=
  hBitProductTerms (stage ⟨335, by decide⟩)
    (fun k => root ⟨16 + k.val, by have := k.isLt; omega⟩)
    (fun k => hBitProductDFromEq
      (fun b => x.eq[b.val]?.getD 0) k)

theorem bitTerms_length (x : Inputs) (stage : Fin 336 → GF2_128)
    (root : Fin 368 → GF2_128) : (bitTerms x stage root).length = 16 := by
  simp [bitTerms, hBitProductTerms_length]

/-- Compose static routing and all three transcript points. This is the
actual H product part added to the child's logical coefficient vector. -/
noncomputable def part (params : ByteArray) (packet : Packet 32)
    (statement : ByteArray)
    (sys : V2WalletWireNativeTranscript.SystemMeta) : Option HProductPart := do
  let m ← certifiedMap params
  let x ← inputs packet statement sys
  let alpha ← wordWeights m x
  let stage ← hStageWeights packet statement sys
  let root ← hRootWeights packet statement sys
  hProductPart alpha (bitTerms x stage root)

theorem part_shape (params : ByteArray) (packet : Packet 32)
    (statement : ByteArray) (sys : V2WalletWireNativeTranscript.SystemMeta)
    (p : HProductPart) (h : part params packet statement sys = some p) :
    p.positions.length = 247593 ∧ p.alpha.length = 247593 ∧
      p.terms.length = 16 := by
  simp only [part, bind, Option.bind_eq_some_iff] at h
  rcases h with ⟨m, _, x, _, alpha, _, stage, _, root, _, hp⟩
  by_cases hα : alpha.length = 247593
  · simp [hProductPart, hα] at hp
    subst p
    simp [hProductPositions_length, hα, bitTerms_length]
  · simp [hProductPart, hα] at hp

end GordieHowe.Folding.SignedPaymentHProductFromPacket
