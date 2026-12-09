-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.GkrRows
public import GordieHowe.ProofSystem.Folding.V2WalletWireBranches

@[expose] public section

/-!
# Packet-derived signed A Boolean batch challenges

The A field batch has one twelve-coordinate point, a three-element skip
message, twelve two-element round messages, one cross scalar, and one
terminal operand. All closed-point inputs below are the actual native
transcript prefixes built from the original A domain section.
-/

namespace GordieHowe.Folding.SignedPaymentABatchInputs

open GordieHowe
open GordieHowe.QROM GordieHowe.SPBCS GordieHowe.SPBCS.Enc
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletWireBranches
open GordieHowe.Folding.V2WalletHash
open GordieHowe.Folding.SignedPaymentGkrRows

structure Captured where
  prior : List Byte
  rest : List Byte
  closes : Nat
  closePrefixes : Array (List Byte)

noncomputable def draw (seed : Fin 32 → Byte) (prior : List Byte)
    (n : Nat) : Option (Array GoldilocksExt2) := do
  let values ← (Reader.pi fun _ : Fin n => CReader.goldilocksExt2.R 206880).sampleOf
    (fsXof (m := 206880) (SHA256.digest prior) seed)
  pure ((List.ofFn values).toArray)

def capture (seed : Fin 32 → Byte) : List V2WalletWireBranches.Event → Captured → Option Captured
  | [], state => some state
  | .closePoint :: tail, state =>
      capture seed tail { state with
        prior := state.prior ++ closePoint seed state.prior,
        closes := state.closes + 1,
        closePrefixes := state.closePrefixes.push state.prior }
  | .field :: tail, state => do
      let (v, rest) ← takeFin 16 state.rest
      capture seed tail { state with prior := state.prior ++ (tagFieldElem :: List.ofFn v), rest }
  | .array n :: tail, state => do
      let (v, rest) ← takeFin (16 * n) state.rest
      capture seed tail { state with
        prior := state.prior ++ (tagArray :: le64 n ++ List.ofFn v), rest }
  | .fieldZero :: tail, state =>
      capture seed tail { state with prior := state.prior ++ [tagFieldElem] ++ List.replicate 16 0 }
  | .zeroBytes n :: tail, state =>
      capture seed tail { state with prior := state.prior ++ bstrWrite (List.replicate n 0) }
  | .label name :: tail, state =>
      capture seed tail { state with prior := state.prior ++ bstrWrite (ascii name) }

/-- The field sample uses native Goldilocks rejection. `aNonzero` retries
the zero challenge from the same open point. -/
noncomputable def crossPoint (seed : Fin 32 → Byte)
    (before : List Byte) : Option GoldilocksExt2 := do
  let x ← (aNonzero.R 206880).sampleOf
    (fsXof (m := 206880) (SHA256.digest before) seed)
  pure x.val

noncomputable def fromPacket (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) : Option Captured := do
  let ps ← prefixes packet statement system
  let main ← ps.getLast?
  let domain ← packet.domains[0]?
  let (batch, _) ← messages .A domain
  let start := nestedPrefix main .A 0
  let result ← capture packet.seed aBatchEvents ⟨start, batch, 0, #[]⟩
  let (expected, rest) ← replay packet.seed aBatchEvents start batch
  if result.prior != expected || result.rest != rest || !rest.isEmpty then none else
  if result.closes != 16 || result.closePrefixes.size != 16 then none else
  pure result

/-- The fifteen ordinary field challenges, all attached to their native
point boundaries; the cross scalar is drawn from boundary fourteen. -/
noncomputable def challenges (packet : Packet 32) (statement : ByteArray)
    (system : SystemMeta) : Option
    (Array GoldilocksExt2 × GoldilocksExt2 × Array GoldilocksExt2 × GoldilocksExt2) := do
  let c ← fromPacket packet statement system
  let beforePoint ← c.closePrefixes[0]?
  let rho ← draw packet.seed beforePoint 12
  let beforeSkip ← c.closePrefixes[1]?
  let skip ← draw packet.seed beforeSkip 1
  let mut rounds := #[]
  for i in [:12] do
    let before ← c.closePrefixes[2+i]?
    let x ← draw packet.seed before 1
    rounds := rounds.push (← x[0]?)
  let beforeCross ← c.closePrefixes[14]?
  let cross ← crossPoint packet.seed beforeCross
  if rho.size != 12 || rounds.size != 12 then none else
  pure (rho, (← skip[0]?), rounds, cross)

theorem event_field_count : fieldsUsed aBatchEvents = 29 := by decide

end GordieHowe.Folding.SignedPaymentABatchInputs
