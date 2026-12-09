-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireRoot
public import GordieHowe.ProofSystem.Folding.V2WalletWireSigned
public import GordieHowe.ProofSystem.Folding.V2WalletWireNativeTranscript
public import GordieHowe.ProofSystem.Folding.V2WalletWireBranches
public import GordieHowe.ProofSystem.Program.Transcript.FieldReaders

@[expose] public section

/-!
# Physical signed-payment root measurements

The root and Frobenius right-hand sides read the same domain slice used by
the streaming wallet parser. Offsets are relative to the domain proof, as
in `ZkProof::read` and `TreeRows::verify_rest`.
-/

namespace GordieHowe.Folding.V2WalletWireRootSigned

open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletWireRoot
open GordieHowe.Folding.V2ResponseReplay
open GordieHowe.SPBCS
open GordieHowe.QROM
open GordieHowe.Folding.V2WalletHash
open GordieHowe.Folding.V2WalletWireBranches
open GordieHowe.Folding.V2WalletWireSystem

def readAt {K : Type} (FB : Codec.FieldBytes K 16)
    (domain : ByteArray) (offset count : ℕ) : Option (Fin count → K) := do
  let slice ← checkedSlice (domain.data.toList.map UInt8.toFin) offset (count * 16)
  let (xs, rest) ← (rawFieldArray FB count).parse slice
  if rest.isEmpty then some xs else none

/-- A's two root-child measurements are directly after its 374 GKR fields. -/
def aMeasurements (domain : ByteArray) :
    Option (Fin 2 → GoldilocksExt2) :=
  readAt Codec.FieldBytes.goldilocksExt2 domain 6480 2

/-- H's 16 packed bit-stage measurements precede its eight root-child
measurements, followed by the product-free Frobenius scalar. -/
def hStageMeasurements (domain : ByteArray) : Option (Fin 16 → GF2_128) :=
  readAt Codec.FieldBytes.gf2_128 domain 6400 16

def hMeasurements (domain : ByteArray) : Option (Fin 8 → GF2_128) :=
  readAt Codec.FieldBytes.gf2_128 domain 6672 8

def hFrobeniusResponse (domain : ByteArray) : Option GF2_128 := do
  let xs ← readAt Codec.FieldBytes.gf2_128 domain 6656 1
  pure (xs 0)

/-- The characteristic-two verifier appends exactly `resp, resp²` after
the nine root rows, before the eleven `alphal` challenges are combined. -/
def hFrobeniusTargets (domain : ByteArray) : Option (List GF2_128) := do
  let response ← hFrobeniusResponse domain
  pure (frobeniusRhs response)

/-- Native `root_rhs` for A, using the physical measurements. The supplied
`T` is the root's weighted constraint right-hand side, computed from rows. -/
def aTargets (T : GoldilocksExt2) (domain : ByteArray) :
    Option (Fin 3 → GoldilocksExt2) := do
  let m ← aMeasurements domain
  pure fun j =>
    if h : j.val < 2 then m ⟨j.val, h⟩
    else T - m 0 - (m 1) ^ 18446744069414584321

/-- Native `root_rhs` followed by the two Frobenius right-hand sides for
H. The root child is GF(2^16) below GF(2^128). -/
def hTargets (T : GF2_128) (domain : ByteArray) :
    Option (Fin 11 → GF2_128) := do
  let m ← hMeasurements domain
  let response ← hFrobeniusResponse domain
  let twisted := ((List.finRange 8).map fun k =>
    (m k) ^ (2 ^ (16 * k.val))).sum
  pure fun j =>
    if h : j.val < 8 then m ⟨j.val, h⟩
    else if j.val = 8 then T - twisted
    else if j.val = 9 then response
    else response * response

theorem hFrobeniusTargets_length (domain : ByteArray) (t : List GF2_128)
    (h : hFrobeniusTargets domain = some t) : t.length = 2 := by
  cases hr : hFrobeniusResponse domain with
  | none => simp [hFrobeniusTargets, hr] at h
  | some response =>
    simp [hFrobeniusTargets, hr] at h
    subst t
    exact frobeniusRhs_length response

/-! The compiled H single-hand GKR pads occupy committed positions
`31712..32061`; the bit-stage squaring masks follow at `32062`. Its 136
mask cells are followed by the two Frobenius response cells, so the
committed width is `32200`. These numbers are checked against the exported
plan in `V2WalletWireBranchCert`. -/

def hMaskBase : ℕ := 31712 + 350
def hResponseCell : Fin 32200 := ⟨32198, by decide⟩
def hSquareCell : Fin 32200 := ⟨32199, by decide⟩

def hChainCell (k j : ℕ) : ℕ :=
  hMaskBase + 16 + k * (k - 1) / 2 + (j - 1)

/-- `TreeLayout::chain_relations` for the one bit-to-GF(2^16) stage, in
native k-major and j-minor order. -/
def hChainPairs : List (ℕ × ℕ) :=
  (List.range 15).flatMap fun q =>
    let k := q + 1
    (List.range k).map fun j =>
      (if j = 0 then hMaskBase + k else hChainCell k j,
       hChainCell k (j + 1))

theorem hChainPairs_count : hChainPairs.length = 120 := by decide
theorem hChainPairs_bound :
    hChainPairs.all (fun (x, y) => x < 32200 && y < 32200) = true := by decide

def hChainRelations : List (Fin 32200 × Fin 32200) :=
  hChainPairs.map fun (x, y) => (Fin.ofNat 32200 x, Fin.ofNat 32200 y)

theorem hChainRelations_count : hChainRelations.length = 120 := by
  simp [hChainRelations, hChainPairs_count]

/-- The H bit stage sees 352 row slots, of which exactly 336 touch its
region. The `TreeRows::stage` challenge budget uses all slots while its
loop draws only the touching rows. The label is absorbed before this point. -/
def hStageBefore (packet : Packet 32) (statement : ByteArray)
    (sys : SystemMeta) : Option (List Byte) := do
  let ps ← prefixes packet statement sys
  let main ← ps.getLast?
  let joined ← joinedSuffix packet main .H
  pure (main ++ joined ++ bstrWrite hStageLabel)

noncomputable def hStageWeights (packet : Packet 32)
    (statement : ByteArray) (sys : SystemMeta) :
    Option (Fin 336 → GF2_128) := do
  let before ← hStageBefore packet statement sys
  (Reader.pi fun _ : Fin 336 => CReader.gf2_128.R 229408).sampleOf
    (fsXof (m := 229408) (SHA256.digest before) packet.seed)

theorem hStageGrant : 229408 = 32 + 206848 + 4 * 16 * 352 := by decide

/-- The root challenge point after both nested branch joins and before
the physical root measurements. H first routes its sixteen bit-stage
measurements, as in `TreeRows::verify_rest`. -/
def rootBefore (packet : Packet 32) (statement : ByteArray)
    (sys : SystemMeta) (side : Domain) : Option (List Byte) := do
  if side = .A then
    let ps ← prefixes packet statement sys
    let main ← ps.getLast?
    let joined ← joinedSuffix packet main .A
    pure (main ++ joined ++ bstrWrite rootLabel)
  else
    let domainBytes ← packet.domains[1]?
    let stageM ← checkedSlice domainBytes 6400 256
    let stageWrite ← arrayWrite 16 stageM
    let stageLabel ← hStageBefore packet statement sys
    pure (stageLabel ++ closePoint packet.seed stageLabel ++ stageWrite ++
      bstrWrite rootLabel)

/-- Native `TreeRows::root` samples one field challenge per remaining row.
The compiled plan fixes these row counts and budgets. -/
noncomputable def aRootWeights (packet : Packet 32)
    (statement : ByteArray) (sys : SystemMeta) :
    Option (Fin 2195 → GoldilocksExt2) := do
  let before ← rootBefore packet statement sys .A
  (Reader.pi fun _ : Fin 2195 => CReader.goldilocksExt2.R 347360).sampleOf
    (fsXof (m := 347360) (SHA256.digest before) packet.seed)

noncomputable def hRootWeights (packet : Packet 32)
    (statement : ByteArray) (sys : SystemMeta) :
    Option (Fin 368 → GF2_128) := do
  let before ← rootBefore packet statement sys .H
  (Reader.pi fun _ : Fin 368 => CReader.gf2_128.R 230432).sampleOf
    (fsXof (m := 230432) (SHA256.digest before) packet.seed)

theorem root_grants :
    347360 = 32 + 206848 + 4 * 16 * 2195 ∧
    230432 = 32 + 206848 + 4 * 16 * 368 := by decide

/-- The native Frobenius label closes a challenge point immediately before
the physical scalar is written. Its close consumes 41 transcript bytes;
the scalar write consumes 17 more. -/
def hBeforeFrobenius (packet : Packet 32) (statement : ByteArray)
    (sys : SystemMeta) : Option (List Byte) := do
  let ps ← prefixes packet statement sys
  let main ← ps.getLast?
  let pre ← preGamma packet main .H
  if pre.length < 58 then none else some (pre.take (pre.length - 58))

/-- The exact `extend_point_budget_for(120)` stream has 214560 bytes.
These challenges are fixed by the statement and original proof bytes. -/
noncomputable def hFrobeniusDeltas (packet : Packet 32)
    (statement : ByteArray) (sys : SystemMeta) : Option (Fin 120 → GF2_128) := do
  let before ← hBeforeFrobenius packet statement sys
  (Reader.pi fun _ : Fin 120 => CReader.gf2_128.R 214560).sampleOf
    (fsXof (m := 214560) (SHA256.digest before) packet.seed)

noncomputable def hFrobeniusCoefficients (packet : Packet 32)
    (statement : ByteArray) (sys : SystemMeta)
    (a0 a1 : GF2_128) : Option (Fin 32200 → GF2_128) := do
  let delta ← hFrobeniusDeltas packet statement sys
  pure fun j => atCell (frobeniusCells hResponseCell hSquareCell hChainRelations
    (List.ofFn delta) a0 a1) j

/-- The exact additive Frobenius part of the H `Reduced.accumulate` map.
The two weights are `alphal[9]` and `alphal[10]`; positions after committed
cell 32199 are the final row's zero padding. -/
noncomputable def hFrobeniusRows (packet : Packet 32)
    (statement : ByteArray) (sys : SystemMeta)
    (alpha : Fin 11 → GF2_128) :
    Option (Fin 53 → Fin 619 → GF2_128) := do
  let C ← hFrobeniusCoefficients packet statement sys
    (alpha ⟨9, by decide⟩) (alpha ⟨10, by decide⟩)
  pure fun i j => rowCoefficient 619 32200 C i j

end GordieHowe.Folding.V2WalletWireRootSigned
