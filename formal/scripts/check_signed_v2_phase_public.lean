-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

import GordieHowe.ProofSystem.Folding.SignedPaymentPhasePublic

open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.SignedPaymentPhasePublic
open GordieHowe.Folding.V2ResponseReplay
open GordieHowe.SPBCS

def asByteArray (xs : List GordieHowe.QROM.Byte) : ByteArray :=
  ByteArray.mk ((xs.map fun b => UInt8.ofNat b.val).toArray)

def checked {α : Type} (label : String) : Option α → IO α
  | some value => pure value
  | none => throw (IO.userError label)

def main : IO Unit := do
  IO.eprintln "phase fixture: start"
  let proof ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.proof"
  let keys ← IO.FS.readBinFile "../analysis/fixtures/signed-v2-seed41.main-keys"
  let header := (proof.data.toList.take 1328).map UInt8.toFin
  let (seed, phase) ← checked "seed" (GordieHowe.SPBCS.Enc.takeFin 32 header)
  let packet : Packet 32 :=
    { seed := seed, messages := phase, domains := [], sealBytes := fun _ => 0 }
  unless keys.size == 192 do throw (IO.userError "main key count")
  let (phaseKey, _) ← checked "phase key"
    (GordieHowe.SPBCS.Enc.takeFin 32
      ((keys.data.toList.map UInt8.toFin).drop 128))
  IO.eprintln "phase fixture: sampling XOF prefix"
  let d ← checked "phase challenge stream"
    (drawsFromKeyOn 1024 4 phaseKey packet.seed)
  IO.eprintln "phase fixture: sampled seven nodes"
  let m ← checked "phase message fields" (messages packet)
  IO.eprintln "phase fixture: decoded messages"
  unless (messages { packet with messages := packet.messages.dropLast }).isNone do
    throw (IO.userError "truncated phase message accepted")
  -- The native seed41 challenge trace uses one canonical draw per coordinate.
  -- Compare the recomputed XOF bytes directly with the independently logged
  -- native field encodings; the semantic draw above checks the reader path.
  let all := List.ofFn (GordieHowe.Folding.V2WalletHash.fsXof
    (m := 928) phaseKey packet.seed)
  unless all.length == 928 do throw (IO.userError "phase challenge width")
  let pub := aPublic d m
  unless pub ⟨129, by decide⟩ == 80 do
    throw (IO.userError "range top constant")
  IO.FS.writeBinFile "/private/tmp/gh-signed-phase-lean.bin" (asByteArray all)
  IO.println "signed V2 phase: seven challenge nodes and both message fields decoded"
