-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.V2WalletWireBranches

@[expose] public section

/-!
# Physical challenge points of the signed V2 GKR branches

Each recorded point is the exact typed transcript prefix before the native
`close_point` write. A challenge reader hashes this prefix and the original
proof seed. The trace also returns the replayed branch and remaining physical
bytes, so no independent sequence of points can be substituted.
-/

namespace GordieHowe.Folding.V2WalletWireGkrTrace

open GordieHowe.QROM GordieHowe.SPBCS GordieHowe.SPBCS.Enc
open GordieHowe.Folding.V2WalletWireBranches
open GordieHowe.Folding.V2WalletWireSigned
open GordieHowe.Folding.V2WalletWireNativeTranscript
open GordieHowe.Folding.V2WalletWireSystem

def replayPoints (seed : Fin 32 → Byte) :
    List V2WalletWireBranches.Event → List Byte → List Byte →
    Option (List Byte × List Byte × List (List Byte))
  | [], prior, bytes => some (prior, bytes, [])
  | .closePoint :: tail, prior, bytes => do
      let (endTr, rest, points) ← replayPoints seed tail
        (prior ++ closePoint seed prior) bytes
      pure (endTr, rest, prior :: points)
  | .fieldZero :: tail, prior, bytes =>
      replayPoints seed tail (prior ++ [tagFieldElem] ++ List.replicate 16 0) bytes
  | .zeroBytes n :: tail, prior, bytes =>
      replayPoints seed tail (prior ++ bstrWrite (List.replicate n 0)) bytes
  | .field :: tail, prior, bytes => do
      let (value, rest) ← takeFin 16 bytes
      replayPoints seed tail (prior ++ (tagFieldElem :: List.ofFn value)) rest
  | .array n :: tail, prior, bytes => do
      let (value, rest) ← takeFin (n * 16) bytes
      replayPoints seed tail (prior ++ (tagArray :: le64 n ++ List.ofFn value)) rest
  | .label s :: tail, prior, bytes =>
      replayPoints seed tail (prior ++ bstrWrite (ascii s)) bytes

/-- Forgetting the point list gives the native branch replay exactly. -/
theorem replayPoints_forget (seed : Fin 32 → Byte)
    (events : List V2WalletWireBranches.Event)
    (prior bytes endTr rest : List Byte) (points : List (List Byte))
    (h : replayPoints seed events prior bytes = some (endTr, rest, points)) :
    replay seed events prior bytes = some (endTr, rest) := by
  induction events generalizing prior bytes endTr rest points with
  | nil =>
    simp [replayPoints] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp [replay]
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
        simpa [replay] using ih _ _ _ _ _ hp
    | fieldZero =>
      exact ih _ _ _ _ _ (by simpa [replayPoints] using h)
    | zeroBytes n =>
      exact ih _ _ _ _ _ (by simpa [replayPoints] using h)
    | field =>
      simp only [replayPoints] at h
      cases ht : takeFin 16 bytes with
      | none => simp [ht] at h
      | some x =>
        rcases x with ⟨v, rem⟩
        simp [ht] at h
        simpa [replay, ht] using ih _ _ _ _ _ h
    | array n =>
      simp only [replayPoints] at h
      cases ht : takeFin (n * 16) bytes with
      | none => simp [ht] at h
      | some x =>
        rcases x with ⟨v, rem⟩
        simp [ht] at h
        simpa [replay, ht] using ih _ _ _ _ _ h
    | label s =>
      exact ih _ _ _ _ _ (by simpa [replayPoints] using h)

/-- The GKR point sequence is extracted from its original domain slice and
the native main transcript state at the fork. -/
def gkrPoints (packet : Packet 32) (mainAtFork : List Byte)
    (side : Domain) : Option (List (List Byte)) := do
  let domainBytes ← packet.domains[if side = .A then 0 else 1]?
  let (_, physical) ← messages side domainBytes
  let events := if side = .A then aGkrEvents else hGkrEvents
  let (_, rest, points) ← replayPoints packet.seed events
    (nestedPrefix mainAtFork side 1) physical
  if rest.isEmpty then some points else none

end GordieHowe.Folding.V2WalletWireGkrTrace
