-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHoweCerts.Applications.SignedPayment.PrivateColumnWire
import GordieHowe.ProofSystem.Folding.V2SignedPrivateEnvelopeDiscover
import GordieHowe.ProofSystem.Folding.AggregationWireHead
import GordieHowe.ProofSystem.Folding.SwitchTerminalWireCodec

/-! Recover lane layouts from the received block and compare both context
digests with the independently printed values of the native verifier. -/

open GordieHowe.QROM GordieHowe.Folding

def readPolicy (count rate hidden terminal : ℕ) : Option V2SignedPrivateEnvelopeDiscover.Policy := do
  let rate : V2SignedPrivateEnvelope.Rate ← match rate with
    | 0 => some .full | 2 => some .half | 4 => some .quarter
    | 8 => some .eighth | 16 => some .sixteenth | 32 => some .thirtySecond | _ => none
  if hn : 0 < count ∧ count < 2^32 then
    if hh : 0 < hidden ∧ hidden ≤ 34 then
      if ht : 16 ≤ terminal ∧ terminal < 2^32 then
        return ⟨rate, ⟨count, hn.2⟩, ⟨hidden, by omega⟩, ⟨terminal, ht.2⟩, hn.1, hh.1, hh.2, ht.1⟩
      else none
    else none
  else none

def hexDigest (x : Digest 32) : String :=
  let alphabet := "0123456789abcdef".toList.toArray
  String.ofList ((List.ofFn x).flatMap fun b => [alphabet[b.val / 16]!, alphabet[b.val % 16]!])

def main (args : List String) : IO Unit := do
  let packetPath :: statementPath :: expectedWallet :: expectedContext :: extra := args |
    throw (IO.userError "usage: check_signed_private_context.lean PACKET STATEMENTS WALLET_PIN CONTEXT [RATE HIDDEN TERMINAL]")
  let raw ← IO.FS.readBinFile packetPath
  let statements ← IO.FS.readBinFile statementPath
  let some settings := extra.mapM String.toNat? | throw (IO.userError "invalid numeric policy")
  let (rate, hidden, terminal) ← match settings with
    | [] => pure (0, 1, 4096)
    | [r, h, t] => pure (r, h, t)
    | _ => throw (IO.userError "supply all three of RATE HIDDEN TERMINAL")
  let some policy := readPolicy (statements.size / 1344) rate hidden terminal |
    throw (IO.userError "invalid private-column policy")
  let some version := raw[7]? | throw (IO.userError "truncated signed aggregate header")
  -- Bit 6 selects the physical width of terminal columns. The public
  -- wallet context uses the version of the canonical sixteen-entry packet.
  let canonical := ByteArray.mk (raw.data.set! 7 (SwitchTerminalWireCodec.logicalVersion version))
  let some (plan, lanes, outer) := V2SignedPrivateEnvelopeDiscover.discoverAll policy
      (canonical.data.toList.map UInt8.toFin) | throw (IO.userError "aggregate envelope or run controls mismatch")
  let some xs := SignedPaymentPrivateColumnWire.readStatements plan.count.val statements |
    throw (IO.userError "wrong public statement length")
  let z : SignedPaymentPrivateColumnWire.Block := ⟨lanes, outer⟩
  let p := SignedPaymentPrivateColumnWire.publicInput plan z xs (fun _ => 0)
  let wallet := hexDigest (SignedPaymentPrivateColumnContext.walletPin p SignedPaymentRelease.system)
  let context := hexDigest (SignedPaymentPrivateColumnContext.walletContext p SignedPaymentRelease.system)
  if wallet != expectedWallet || context != expectedContext then
    throw (IO.userError "native wallet pin or disclosed-prefix context differs")
  -- The compact odd program stores 512 nonce bits per selected leaf and
  -- one zero pad. Its first code grid has 16 rows. GKR also has a unit slot.
  let m := 2 * (plan.count.val * plan.hidden.val)
  let k := (256*m + 1 + 15) / 16
  let depth := Nat.clog 2 (16*k + 1)
  let parsed := if fits : m*256 < 2^32 then (AggregationWireHead.reader fits depth).parse z.outerProof else none
  let some ((head, _), afterGKR) := parsed |
    throw (IO.userError "invalid outer roots, count message or arithmetic GKR encoding")
  IO.println s!"Matched {p.disclosed.size} disclosed bytes and {statements.size} external statement bytes. Outer payload {z.outerProof.length} bytes, canonical prefix {z.outerProof.length - afterGKR.length} bytes."
  IO.println s!"odd_root={hexDigest head.1.1} binary_root={hexDigest head.1.2}"
