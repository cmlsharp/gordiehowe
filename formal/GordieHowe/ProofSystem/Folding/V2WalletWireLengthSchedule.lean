-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireGkrTrace
public import GordieHowe.ProofSystem.Folding.V2WalletCryptoPacket
public import GordieHowe.ProofSystem.Folding.V2SHA256ActivePad

@[expose] public section

/-! The signed GKR branch's native challenge-point lengths are public. -/

namespace GordieHowe.Folding.V2WalletWireLengthSchedule

open GordieHowe.QROM GordieHowe.SPBCS GordieHowe.SPBCS.Enc
open V2WalletWireBranches V2WalletWireGkrTrace V2WalletWireSystem
open V2WalletWireNativeTranscript

def writeLength : V2WalletWireBranches.Event → ℕ
  | .closePoint => 41
  | .fieldZero => 17
  | .zeroBytes n => 9 + n
  | .field => 17
  | .array n => 9 + 16 * n
  | .label s => 9 + (ascii s).length

def endLength (events : List V2WalletWireBranches.Event) (start : ℕ) : ℕ :=
  events.foldl (fun n event => n + writeLength event) start

def pointLengths : List V2WalletWireBranches.Event → ℕ → List ℕ
  | [], _ => []
  | .closePoint :: tail, start => start :: pointLengths tail (start + 41)
  | event :: tail, start => pointLengths tail (start + writeLength event)

theorem closePoint_write_length (seed : Fin 32 → Byte) (prior : List Byte) :
    (closePoint seed prior).length = 41 :=
  V2WalletCryptoPacket.closePoint_length seed prior

theorem bstrWrite_length (payload : List Byte) :
    (bstrWrite payload).length = 9 + payload.length := by
  simp [bstrWrite]
  omega

/-- Every successful replay has the same challenge-prefix lengths for a
given public event list and starting transcript length. This includes all
native field and array reads from the private proof section. -/
theorem replayPoints_lengths (seed : Fin 32 → Byte)
    (events : List V2WalletWireBranches.Event)
    (prior bytes endTr rest : List Byte) (points : List (List Byte))
    (h : replayPoints seed events prior bytes = some (endTr, rest, points)) :
    endTr.length = endLength events prior.length ∧
      points.map List.length = pointLengths events prior.length := by
  induction events generalizing prior bytes endTr rest points with
  | nil =>
    simp [replayPoints] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [endLength, pointLengths]
  | cons event tail ih =>
    cases event with
    | closePoint =>
      simp only [replayPoints] at h
      cases hp : replayPoints seed tail (prior ++ closePoint seed prior) bytes with
      | none => simp [hp] at h
      | some x =>
        rcases x with ⟨tr, rem, pts⟩
        simp [hp] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        have ht := ih _ _ _ _ _ hp
        simpa [endLength, pointLengths, writeLength,
          List.length_append, closePoint_write_length] using ht
    | fieldZero =>
      have ht := ih _ _ _ _ _ (by simpa [replayPoints] using h)
      simpa [endLength, pointLengths, writeLength] using ht
    | zeroBytes n =>
      have ht := ih _ _ _ _ _ (by simpa [replayPoints] using h)
      simpa [endLength, pointLengths, writeLength,
        List.length_append, bstrWrite_length] using ht
    | field =>
      simp only [replayPoints] at h
      cases hp : takeFin 16 bytes with
      | none => simp [hp] at h
      | some x =>
        rcases x with ⟨v, rem⟩
        have ht := ih _ _ _ _ _ (by simpa [hp] using h)
        simpa [endLength, pointLengths, writeLength,
          List.length_append, Nat.mul_comm] using ht
    | array n =>
      simp only [replayPoints] at h
      cases hp : takeFin (n * 16) bytes with
      | none => simp [hp] at h
      | some x =>
        rcases x with ⟨v, rem⟩
        have ht := ih _ _ _ _ _ (by simpa [hp] using h)
        have hlen : (prior ++ tagArray :: (le64 n ++ List.ofFn v)).length =
            prior.length + (9 + 16 * n) := by
          simp
          omega
        rw [hlen] at ht
        simpa [endLength, pointLengths, writeLength] using ht
    | label s =>
      have ht := ih _ _ _ _ _ (by simpa [replayPoints] using h)
      simpa [endLength, pointLengths, writeLength,
        List.length_append, bstrWrite_length] using ht

set_option maxRecDepth 8192 in
/-- The first GKR challenge already includes the large native quadratic
constraint annotation. These counts exclude the inherited fork prefix. -/
theorem signed_first_point_lengths :
    (pointLengths aGkrEvents 0).head? = some 273163 ∧
    (pointLengths hGkrEvents 0).head? = some 68022 := by
  decide

theorem signed_first_point_exceeds_64KiB :
    64 * 1024 < 273163 ∧ 64 * 1024 < 68022 := by omega

/-- One FIPS padding continuation is charged for every actual native
challenge point, and once again for the final branch digest. -/
def closePads (events : List V2WalletWireBranches.Event) (start : ℕ) : ℕ :=
  ((pointLengths events start).map fun L =>
    V2SHA256ActivePad.closeBlocks L - L / 64).sum

def rawBlocks (events : List V2WalletWireBranches.Event)
    (common start : ℕ) : ℕ := endLength events start / 64 - common / 64

def branchBlocks (events : List V2WalletWireBranches.Event)
    (common start : ℕ) : ℕ :=
  rawBlocks events common start + closePads events start +
    (V2SHA256ActivePad.closeBlocks (endLength events start) -
      endLength events start / 64)

theorem bitPhaseLabel_length :
    (ascii "gordiehowe.batch.bit-phase").length = 26 := by
  simp [ascii]
  decide +kernel

set_option maxRecDepth 8192 in
theorem signed_branch_block_ledger :
    (pointLengths aBatchEvents 25587).length = 16 ∧
    rawBlocks aBatchEvents 25533 25587 = 21 ∧
    closePads aBatchEvents 25587 = 17 ∧
    branchBlocks aBatchEvents 25533 25587 = 39 ∧
    (pointLengths aGkrEvents 25587).length = 196 ∧
    rawBlocks aGkrEvents 25533 25587 = 4514 ∧
    closePads aGkrEvents 25587 = 221 ∧
    branchBlocks aGkrEvents 25533 25587 = 4736 ∧
    (pointLengths hBatchEvents 25581).length = 26 ∧
    rawBlocks hBatchEvents 25530 25581 = 38 ∧
    closePads hBatchEvents 25581 = 28 ∧
    branchBlocks hBatchEvents 25530 25581 = 67 ∧
    (pointLengths hGkrEvents 25581).length = 176 ∧
    rawBlocks hGkrEvents 25530 25581 = 1283 ∧
    closePads hGkrEvents 25581 = 197 ∧
    branchBlocks hGkrEvents 25530 25581 = 1481 := by
  repeat' constructor
  all_goals first
    | decide
    | (simp [rawBlocks, closePads, branchBlocks, endLength, pointLengths,
        hBatchEvents, repeats, writeLength, bitPhaseLabel_length,
        V2SHA256ActivePad.closeBlocks])

/-- Full native input blocks wholly inside the public zero annotations.
Their block *contents* are fixed, but their incoming chaining state depends
on the private committed prefix. -/
theorem signed_zero_block_counts :
    25613 / 64 = 400 ∧ 298750 / 64 = 4667 ∧
    4667 - 401 = 4266 ∧
    25607 / 64 = 400 ∧ 93603 / 64 = 1462 ∧
    1462 - 401 = 1061 := by decide

/-- Before the first nested GKR challenge, the native verifier has written
only the inherited private fork prefix, one fixed zero field, and one typed
public zero byte string. Later physical proof fields cannot affect this
particular input except through the inherited prefix. -/
def firstGkrInput (quadraticBytes : ℕ) (prior : List Byte) : List Byte :=
  prior ++ [tagFieldElem] ++ List.replicate 16 0 ++
    bstrWrite (List.replicate quadraticBytes 0)

theorem firstGkrInput_length (quadraticBytes : ℕ) (prior : List Byte) :
    (firstGkrInput quadraticBytes prior).length =
      prior.length + 26 + quadraticBytes := by
  simp [firstGkrInput, bstrWrite_length]
  omega

/-- The fixed annotation payload starts 26 bytes after the inherited fork
prefix: 17 bytes for the zero field and 9 for the typed byte-string header. -/
theorem firstGkrInput_zero_run (quadraticBytes : ℕ) (prior : List Byte)
    (j : Fin quadraticBytes) :
    (firstGkrInput quadraticBytes prior).getD (prior.length + 26 + j.val) 0 = 0 := by
  have hsplit : firstGkrInput quadraticBytes prior =
      (prior ++ [tagFieldElem] ++ List.replicate 16 0 ++
        [tagBstr] ++ le64 quadraticBytes) ++
        List.replicate quadraticBytes 0 := by
    simp [firstGkrInput, bstrWrite, List.append_assoc]
  have hprefix :
      (prior ++ [tagFieldElem] ++ List.replicate 16 0 ++
        [tagBstr] ++ le64 quadraticBytes).length = prior.length + 26 := by
    simp
  rw [hsplit, List.getD_append_right]
  · simp [j.isLt]
  · rw [hprefix]
    omega

theorem first_close_point (seed : Fin 32 → Byte)
    (tail : List V2WalletWireBranches.Event)
    (prior bytes endTr rest : List Byte) (points : List (List Byte))
    (h : replayPoints seed (.closePoint :: tail) prior bytes =
      some (endTr, rest, points)) :
    points.head? = some prior := by
  simp only [replayPoints] at h
  cases hp : replayPoints seed tail (prior ++ closePoint seed prior) bytes with
  | none => simp [hp] at h
  | some x =>
    rcases x with ⟨tr, rem, pts⟩
    simp [hp] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl

theorem first_gkr_point (seed : Fin 32 → Byte) (q : ℕ)
    (tail : List V2WalletWireBranches.Event)
    (prior bytes endTr rest : List Byte) (points : List (List Byte))
    (h : replayPoints seed (.fieldZero :: .zeroBytes q :: .closePoint :: tail)
      prior bytes = some (endTr, rest, points)) :
    points.head? = some (firstGkrInput q prior) := by
  apply first_close_point seed tail (firstGkrInput q prior) bytes endTr rest points
  simpa only [replayPoints, firstGkrInput, List.append_assoc] using h

set_option maxRecDepth 8192 in
theorem signed_gkr_first_inputs (seed : Fin 32 → Byte)
    (prior bytes endTr rest : List Byte) (points : List (List Byte)) :
    (replayPoints seed aGkrEvents prior bytes = some (endTr, rest, points) →
      points.head? = some (firstGkrInput 273137 prior)) ∧
    (replayPoints seed hGkrEvents prior bytes = some (endTr, rest, points) →
      points.head? = some (firstGkrInput 67996 prior)) := by
  constructor <;> intro h
  · have hs : aGkrEvents = .fieldZero :: .zeroBytes 273137 ::
        .closePoint :: aGkrEvents.drop 3 := by decide
    rw [hs] at h
    exact first_gkr_point seed 273137 (aGkrEvents.drop 3)
      prior bytes endTr rest points h
  · have hs : hGkrEvents = .fieldZero :: .zeroBytes 67996 ::
        .closePoint :: hGkrEvents.drop 3 := by decide
    rw [hs] at h
    exact first_gkr_point seed 67996 (hGkrEvents.drop 3)
      prior bytes endTr rest points h

end GordieHowe.Folding.V2WalletWireLengthSchedule
