-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireNativeTranscript

@[expose] public section

/-!
# The signed V2 nested reduction branches

Both compiled domains fork once for their sole field batch and once for
their single-hand GKR. These event lists pin the native compiled round
shape. Field payloads come from each domain's checked physical section;
challenge write-backs are recomputed from its inherited transcript prefix.
The public target and operator maps of the batch/GKR reductions are separate
obligations.
-/

namespace GordieHowe.Folding.V2WalletWireBranches

open GordieHowe.QROM GordieHowe.SPBCS GordieHowe.SPBCS.Enc
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireSystem
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletHash

inductive Event where
  | closePoint
  | fieldZero
  | zeroBytes (n : ℕ)
  | field
  | array (n : ℕ)
  | label (s : String)
  deriving DecidableEq, Repr

def repeats (n : ℕ) (ev : List Event) : List Event :=
  (List.replicate n ev).flatten

/-- One degree-2 Boolean batch: first message three fields, twelve
two-field sumcheck rounds, a scalar terminal and one-field opening. -/
def aBatchEvents : List Event :=
  [.closePoint, .array 3] ++ repeats 12 [.closePoint, .array 2] ++
    [.closePoint, .field, .closePoint, .array 1, .closePoint]

/-- One width-16 field batch, then four two-field bit-phase rounds. The
bit-phase label itself closes its preceding challenge point. -/
def hBatchEvents : List Event :=
  [.closePoint, .array 15] ++ repeats 18 [.closePoint, .array 2] ++
    [.closePoint, .field, .closePoint, .array 3, .closePoint,
     .label "gordiehowe.batch.bit-phase", .array 2] ++
    repeats 3 [.closePoint, .array 2] ++ [.closePoint]

/-- Each count is the number of two-field writes between terminal scalar
writes of the native single-hand GKR. For layers after the first, one such
write is the layer's initial point; the remaining counts total 163/145
sumcheck rounds. These lists have 16/15 layers, respectively. -/
def aGkrGroups : List ℕ :=
  [4, 5, 6, 7, 7, 8, 9, 12, 12, 13, 14, 15, 16, 17, 17, 16]
def hGkrGroups : List ℕ :=
  [3, 5, 5, 6, 7, 8, 9, 12, 13, 14, 14, 14, 14, 15, 20]

def gkrEvents (quadTerms : ℕ) (groups : List ℕ) : List Event :=
  [.fieldZero, .zeroBytes quadTerms] ++
    (groups.map fun n => repeats n [.closePoint, .array 2] ++
      [.closePoint, .field]).flatten ++
    [.closePoint, .array 2, .closePoint]

def aGkrEvents : List Event := gkrEvents 273137 aGkrGroups
def hGkrEvents : List Event := gkrEvents 67996 hGkrGroups

def fieldsUsed : List Event → ℕ
  | [] => 0
  | .field :: tail => 1 + fieldsUsed tail
  | .array n :: tail => n + fieldsUsed tail
  | _ :: tail => fieldsUsed tail

example : aGkrGroups.length = 16 ∧ hGkrGroups.length = 15 ∧
    aGkrGroups.sum - 15 = 163 ∧ hGkrGroups.sum - 14 = 145 := by decide
set_option maxRecDepth 4096 in
example : fieldsUsed aBatchEvents = 29 ∧ fieldsUsed hBatchEvents = 63 ∧
    fieldsUsed aGkrEvents = 374 ∧ fieldsUsed hGkrEvents = 335 := by decide

/-- Replay typed writes on an inherited branch prefix, reading every
nonconstant field value from the same parsed proof section. -/
def replay (seed : Fin 32 → Byte) : List Event → List Byte → List Byte →
    Option (List Byte × List Byte)
  | [], prior, bytes => some (prior, bytes)
  | .closePoint :: tail, prior, bytes =>
      replay seed tail (prior ++ closePoint seed prior) bytes
  | .fieldZero :: tail, prior, bytes =>
      replay seed tail (prior ++ [tagFieldElem] ++ List.replicate 16 0) bytes
  | .zeroBytes n :: tail, prior, bytes =>
      replay seed tail (prior ++ bstrWrite (List.replicate n 0)) bytes
  | .field :: tail, prior, bytes => do
      let (value, rest) ← takeFin 16 bytes
      replay seed tail (prior ++ (tagFieldElem :: List.ofFn value)) rest
  | .array n :: tail, prior, bytes => do
      let (value, rest) ← takeFin (n * 16) bytes
      replay seed tail (prior ++ (tagArray :: le64 n ++ List.ofFn value)) rest
  | .label s :: tail, prior, bytes =>
      replay seed tail (prior ++ bstrWrite (ascii s)) bytes

/-- The exact physical message spans: batch first, then commitment root,
then ZkProof's GKR sumcheck messages. -/
def messages (d : Domain) (domainBytes : List Byte) : Option (List Byte × List Byte) := do
  let batchCount := if d = .A then 29 else 63
  let gkrCount := if d = .A then 374 else 335
  let batch ← checkedSlice domainBytes 0 (16 * batchCount)
  let gkr ← checkedSlice domainBytes (16 * batchCount + 32) (16 * gkrCount)
  pure (batch, gkr)

/-- A nested branch inherits the main fork state and the domain branch's
typed label. The nested branch then writes its own typed label. -/
def nestedPrefix (mainAtFork : List Byte) (d : Domain) (b : ℕ) : List Byte :=
  let i := if d = .A then 0 else 1
  let name := d.fieldName
  mainAtFork ++ bstrWrite (branchPayload i 0 name) ++
    bstrWrite (branchPayload i b name)

def replayBranch (packet : Packet 32) (mainAtFork : List Byte)
    (d : Domain) (b : Fin 2) : Option (List Byte) := do
  let domainBytes ← packet.domains[if d = .A then 0 else 1]?
  let (batch, gkr) ← messages d domainBytes
  let ev := if b.val = 0 then
    (if d = .A then aBatchEvents else hBatchEvents)
    else (if d = .A then aGkrEvents else hGkrEvents)
  let physical := if b.val = 0 then batch else gkr
  let (result, rest) ← replay packet.seed ev (nestedPrefix mainAtFork d b.val) physical
  if !rest.isEmpty then none else some result

/-- The suffix from the native domain fork through the nested reduction
join. Both nested branches read their field messages from the same packet. -/
def joinedSuffix (packet : Packet 32) (mainAtFork : List Byte)
    (d : Domain) : Option (List Byte) := do
  let b0 ← replayBranch packet mainAtFork d 0
  let b1 ← replayBranch packet mainAtFork d 1
  let i := if d = .A then 0 else 1
  pure (bstrWrite (branchPayload i 0 d.fieldName) ++
    bstrWrite (joinPayload i 0 (SHA256.digest b0)) ++
    bstrWrite (joinPayload i 1 (SHA256.digest b1)))

def joinedReductions (packet : Packet 32) (mainAtFork : List Byte)
    (d : Domain) : Option (List Byte) := do
  let suffix ← joinedSuffix packet mainAtFork d
  pure (mainAtFork ++ suffix)

/-- The native relative-packing root label has a terminal NUL. -/
def rootLabel : List Byte := ascii "relative-pack/linear-batch/v1" ++ [0]
def hStageLabel : List Byte := ascii "gordiehowe.stage:GF(p^1) < GF(p^16) chain"
def hFrobeniusLabel : List Byte := ascii "gordiehowe.frobenius"

/-- Source-derived domain suffix immediately before gamma. A writes its
two root measurements. H first writes sixteen stage measurements, then its
eight root measurements, then the separately serialized Frobenius scalar.
Each write closes the preceding challenge point. -/
def preGammaSuffix (packet : Packet 32) (mainAtFork : List Byte)
    (d : Domain) : Option (List Byte) := do
  let domainBytes ← packet.domains[if d = .A then 0 else 1]?
  let joined ← joinedSuffix packet mainAtFork d
  if d = .A then
    let rootM ← checkedSlice domainBytes 6480 32
    let afterLabel := joined ++ bstrWrite rootLabel
    let rootWrite ← arrayWrite 2 rootM
    pure (afterLabel ++ closePoint packet.seed (mainAtFork ++ afterLabel) ++ rootWrite)
  else
    let stageM ← checkedSlice domainBytes 6400 256
    let frob ← checkedSlice domainBytes 6656 16
    let rootM ← checkedSlice domainBytes 6672 128
    let afterStageLabel := joined ++ bstrWrite hStageLabel
    let stageWrite ← arrayWrite 16 stageM
    let afterStage := afterStageLabel ++
      closePoint packet.seed (mainAtFork ++ afterStageLabel) ++ stageWrite
    let afterRootLabel := afterStage ++ bstrWrite rootLabel
    let rootWrite ← arrayWrite 8 rootM
    let afterRoot := afterRootLabel ++
      closePoint packet.seed (mainAtFork ++ afterRootLabel) ++ rootWrite
    let afterFrobLabel := afterRoot ++ bstrWrite hFrobeniusLabel
    pure (afterFrobLabel ++ closePoint packet.seed (mainAtFork ++ afterFrobLabel) ++
      (tagFieldElem :: frob))

def preGamma (packet : Packet 32) (mainAtFork : List Byte)
    (d : Domain) : Option (List Byte) := do
  let suffix ← preGammaSuffix packet mainAtFork d
  pure (mainAtFork ++ suffix)

theorem preGamma_prefix (packet : Packet 32) (mainAtFork : List Byte)
    (d : Domain) {result : List Byte}
    (h : preGamma packet mainAtFork d = some result) :
    ∃ suffix, preGammaSuffix packet mainAtFork d = some suffix ∧
      result = mainAtFork ++ suffix := by
  cases hs : preGammaSuffix packet mainAtFork d with
  | none => simp [preGamma, hs] at h
  | some suffix =>
    simp [preGamma, hs] at h
    exact ⟨suffix, rfl, h.symm⟩

end GordieHowe.Folding.V2WalletWireBranches
