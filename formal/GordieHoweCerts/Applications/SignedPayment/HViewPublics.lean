-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.HProductFromPacket
public import GordieHowe.Applications.Keccak.Xof

@[expose] public section

/-!
# Public lanes of the signed H view batch

The compiled H batch's 256 spaces include exactly three public bit
sources: ML-DSA-44 public-key bytes (space 1), SHAKE256(pk) `tr` bytes
(space 13), and payment identifier bytes (space 14). The other spaces
are committed tables. This constructs the public lanes from the exact
1,344-byte statement and evaluates `BitViewMap::word_weights.constant`.
-/

namespace GordieHowe.Folding.SignedPaymentHViewPublics

open GordieHowe
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.SignedPaymentHViewMap
open GordieHowe.Folding.SignedPaymentHViewInputs
open GordieHowe.Folding.SignedPaymentHProductFromPacket

/-- Pack 64 consecutive least-significant-bit-first byte bits per lane. -/
def bitLanes (bytes : List Nat) : Array UInt64 := Id.run do
  let mut out := #[]
  for i in [:(8 * bytes.length + 63) / 64] do
    let mut lane : UInt64 := 0
    for j in [:64] do
      let k := 64 * i + j
      if Nat.testBit (bytes[k / 8]?.getD 0) (k % 8) then
        lane := lane ||| ((1 : UInt64) <<< UInt64.ofNat j)
    out := out.push lane
  return out

def publics (statement : ByteArray) : Option (Array (Array UInt64)) := do
  if statement.size != 1344 then none else
  let bytes := statement.data.toList.map UInt8.toNat
  let pk := bytes.take 1312
  let tr := GordieHowe.shake256 pk 64
  let ident := bytes.drop 1312
  let mut out := Array.replicate 256 (#[] : Array UInt64)
  out := out.set! 1 (bitLanes pk)
  out := out.set! 13 (bitLanes tr)
  out := out.set! 14 (bitLanes ident)
  pure out

/-- Complete public constant of the signed H bit batch, from the
certificate's exact SHA-256, original packet challenges and statement. -/
def constant (params : ByteArray) (packet : Packet 32)
    (statement : ByteArray)
    (system : V2WalletWireNativeTranscript.SystemMeta) : Option GF2_128 := do
  let m ← certifiedMap params
  let x ← inputs packet statement system
  let pub ← publics statement
  publicConstant m x.lb x.s x.u pub

theorem public_space_count (statement : ByteArray)
    (p : Array (Array UInt64)) (h : publics statement = some p) :
    p.size = 256 := by
  simp [publics] at h
  rcases h with ⟨_, rfl⟩
  simp

end GordieHowe.Folding.SignedPaymentHViewPublics
