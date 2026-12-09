-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHoweCerts.Applications.SignedPayment.PrivateColumnWire

/-! Check the public context of a seed-41, one-column aggregate against
the two SHA-256 values printed by the independent native verifier. -/

open GordieHowe.QROM GordieHowe.Folding
open V2WalletWirePublicLayout V2WalletWirePublicControls

def fixturePlan (rate : V2SignedPrivateEnvelope.Rate) : V2SignedPrivateEnvelope.Plan where
  rate := rate
  hidden := 1
  terminal := 4096
  lanes := [⟨seed41Controls, seed41_valid, by decide, by decide, by decide⟩]
  count := 1
  countEq := rfl
  nonempty := by decide
  hiddenPositive := by decide
  hiddenBound := by decide
  terminalMin := by decide

def hexDigest (x : Digest 32) : String :=
  let alphabet := "0123456789abcdef".toList.toArray
  String.ofList ((List.ofFn x).flatMap fun b => [alphabet[b.val / 16]!, alphabet[b.val % 16]!])

def main (args : List String) : IO Unit := do
  let [packetPath, statementPath, expectedWallet, expectedContext] := args |
    throw (IO.userError "usage: check_signed_private_context.lean PACKET STATEMENTS WALLET_PIN CONTEXT")
  let raw ← IO.FS.readBinFile packetPath
  let statements ← IO.FS.readBinFile statementPath
  let rate : V2SignedPrivateEnvelope.Rate ← match (raw[7]? : Option UInt8) with
    | some 2 => pure .full
    | some 25 => pure .half
    | some 26 => pure .quarter
    | some 27 => pure .eighth
    | some 28 => pure .sixteenth
    | some 29 => pure .thirtySecond
    | _ => throw (IO.userError "unrecognized private-column wire version")
  let plan := fixturePlan rate
  let some xs := SignedPaymentPrivateColumnWire.readStatements plan.count.val statements |
    throw (IO.userError "wrong public statement length")
  let some z := SignedPaymentPrivateColumnWire.read plan raw |
    throw (IO.userError "aggregate envelope mismatch")
  let p := SignedPaymentPrivateColumnWire.publicInput plan z xs (fun _ => 0)
  let wallet := hexDigest (SignedPaymentPrivateColumnContext.walletPin p SignedPaymentRelease.system)
  let context := hexDigest (SignedPaymentPrivateColumnContext.walletContext p SignedPaymentRelease.system)
  if wallet != expectedWallet || context != expectedContext then
    throw (IO.userError "native wallet pin or disclosed-prefix context differs")
  IO.println s!"Matched {p.disclosed.size} disclosed bytes and {statements.size} external statement bytes; outer payload {z.outerProof.length} bytes."
