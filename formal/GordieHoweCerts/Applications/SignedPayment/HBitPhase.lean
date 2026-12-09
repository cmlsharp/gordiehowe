-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireBranches
public import GordieHowe.ProofSystem.Folding.V2ResponseReplay

@[expose] public section

/-!
# H bit-phase challenges from the physical signed packet

`CoordRounds` writes the bit-phase label, then four two-field round
messages. Each message closes a challenge point whose first field element
is `rho[k]`. This interpreter records those four exact prefixes while
replaying the same H batch event program used by the native branch parser.
-/

namespace GordieHowe.Folding.SignedPaymentHBitPhase

open GordieHowe.QROM GordieHowe.SPBCS GordieHowe.SPBCS.Enc
open GordieHowe.Folding.V2ResponseReplay
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletWireBranches
open GordieHowe.Folding.V2WalletHash

/-- GF(2^128) has no rejection set: native `ts.elt` decodes the first
sixteen cSHAKE bytes of this challenge point. -/
def rhoAt (seed : Fin 32 → Byte) (prior : List Byte) : Option GF2_128 := do
  let raw := List.ofFn (fsXof (m := 16) (SHA256.digest prior) seed)
  let (x, rest) ← (rawFieldArray Codec.FieldBytes.gf2_128 1).parse raw
  if rest.isEmpty then some (x 0) else none

/-- Replay an event list and record field draws at close points after the
bit-phase label. The fourth such close is the final H batch event. -/
def replayWithRho (seed : Fin 32 → Byte) : List V2WalletWireBranches.Event →
    List Byte → List Byte → Bool → List GF2_128 →
    Option (List Byte × List Byte × Bool × List GF2_128)
  | [], prior, bytes, active, rho => some (prior, bytes, active, rho)
  | .closePoint :: tail, prior, bytes, active, rho => do
      let rho ← if active then do
        let x ← rhoAt seed prior
        some (rho ++ [x])
      else some rho
      replayWithRho seed tail (prior ++ closePoint seed prior) bytes active rho
  | .fieldZero :: tail, prior, bytes, active, rho =>
      replayWithRho seed tail
        (prior ++ [tagFieldElem] ++ List.replicate 16 0) bytes active rho
  | .zeroBytes n :: tail, prior, bytes, active, rho =>
      replayWithRho seed tail (prior ++ bstrWrite (List.replicate n 0)) bytes active rho
  | .field :: tail, prior, bytes, active, rho => do
      let (value, rest) ← takeFin 16 bytes
      replayWithRho seed tail (prior ++ (tagFieldElem :: List.ofFn value)) rest active rho
  | .array n :: tail, prior, bytes, active, rho => do
      let (value, rest) ← takeFin (n * 16) bytes
      replayWithRho seed tail
        (prior ++ (tagArray :: le64 n ++ List.ofFn value)) rest active rho
  | .label s :: tail, prior, bytes, active, rho =>
      replayWithRho seed tail (prior ++ bstrWrite (ascii s)) bytes
        (active || s == "gordiehowe.batch.bit-phase") rho

/-- The four H bit-phase round challenges. Every encoded message comes
from the checked H domain section, and the resulting transcript is checked
against `V2WalletWireBranches.replay` before returning. -/
def rho (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) : Option (Fin 4 → GF2_128) := do
  let ps ← prefixes packet statement system
  let main ← ps.getLast?
  let domain ← packet.domains[1]?
  let (batch, _) ← messages .H domain
  let start := nestedPrefix main .H 0
  let (prior, rest, _, values) ←
    replayWithRho packet.seed hBatchEvents start batch false []
  let (expected, expectedRest) ← replay packet.seed hBatchEvents start batch
  if prior != expected || rest != expectedRest || !rest.isEmpty then none else
  if h : values.length = 4 then
    pure (fun i => values[i.val]'(by rw [h]; exact i.isLt))
  else none

theorem rho_count (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) (r : Fin 4 → GF2_128)
    (_h : rho packet statement system = some r) :
    (List.ofFn r).length = 4 := by simp

end GordieHowe.Folding.SignedPaymentHBitPhase
