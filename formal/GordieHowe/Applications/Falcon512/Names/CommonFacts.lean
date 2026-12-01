-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Falcon512.Names.Common

public section

/-!
# GordieHowe: facts about the names every Falcon-512 program shares

Facts about the names alone (the positions the compiler assigned), stated over the common schema
(`GordieHowe.Falcon512.FalconHNames`) and decided per program where the program's names are given:
how the hash's predicate run splits into the Keccak rounds and the padding, which lists list which
named objects, which committed values are distinct, and that every predicate is covered by a named
object or list.
-/

namespace GordieHowe.Falcon512

open RealizedProgram

/-- **The facts about a Falcon-512 program's common names**: the selection's predicates by name, the
hash's run as the absorb's rounds, the padding's predicates and the squeezes' rounds, the hash's
committed inputs distinct from each other and from the rounds' words, the selection's committed
cells distinct and not hash values, and every predicate covered. -/
class FalconHNamesFacts (program : RealizedProgram) [N : FalconHNames program] : Prop where
  /-- The selection's predicates are `h2p.select.start`, `.step`, `.done`, `.route`. -/
  selectPreds_eq : N.selectPreds = [N.selectStart, N.selectStep, N.selectDone, N.selectRoute]
  /-- The hash's run is the absorb's rounds, the padding's six predicates and the squeezes'
  rounds. -/
  hashPreds_toList : N.hashPreds.toList = (List.finRange 24).map (N.roundPred 0) ++
    ([N.padMonotone, N.padMax, N.padMin, N.padSuffix, N.padZeros, N.padOutput] :
      List PredId).map Id.val ++
    (List.finRange 10).flatMap (fun p => (List.finRange 24).map (N.roundPred p.succ))
  /-- The hash's committed inputs are distinct. -/
  hashInputs_ne : (N.message : Nat) ≠ N.nonce ∧ (N.messageInMessage : Nat) ≠ N.nonce ∧
    (N.messageInMessage : Nat) ≠ N.message ∧ (N.shakeStateWords : Nat) ≠ N.nonce ∧
    (N.shakeStateWords : Nat) ≠ N.message ∧ (N.shakeStateWords : Nat) ≠ N.messageInMessage
  /-- The rounds' words are distinct values, and none is a committed input of the hash. -/
  wordsOwner_checks : (∀ (p : Fin 11) (t : Fin 24), N.wordsOwner? (N.wordsVal p t) = some (p, t)) ∧
    N.wordsOwner? N.nonce = none ∧ N.wordsOwner? N.message = none ∧
    N.wordsOwner? N.messageInMessage = none ∧ N.wordsOwner? N.shakeStateWords = none
  /-- The selection's committed cells are distinct. -/
  selCells_ne : (SelCells program).Nodup
  /-- The selection's committed cells are not hash values. -/
  selCells_notHash : ∀ v ∈ SelCells program, ¬ IsHashValue (program := program) v
  /-- Every predicate is the hash's, the selection's, `mac.equal`, a realization predicate, one of
  domain `A`'s source predicates or a second draw's. -/
  preds_cover : ∀ q < N.predicateCount, N.hashPreds.Mem q ∨ q ∈ N.selectPreds.map Id.val ∨
    q = N.macEqual ∨ q ∈ N.realizationPreds.map Id.val ∨ q ∈ N.aSourcePreds.map Id.val ∨
    q ∈ N.secondDrawPreds.map Id.val

namespace FalconHNamesFacts

variable {program : RealizedProgram} [N : FalconHNames program] [FalconHNamesFacts program]

/-- **The selection's committed cells are pairwise distinct** (`selCells_ne`): the counter and the
completion flags are not the selected words, and the completion flags are not the counter. -/
theorem selCells_pairwise : (N.selectCount : Nat) ≠ N.selectRawWords ∧
    (N.selectFull : Nat) ≠ N.selectRawWords ∧ (N.selectFull : Nat) ≠ N.selectCount := by
  have h := selCells_ne (program := program)
  simp only [SelCells, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact ⟨Ne.symm h.1.1, Ne.symm h.1.2, Ne.symm h.2.1⟩

end FalconHNamesFacts

end GordieHowe.Falcon512
