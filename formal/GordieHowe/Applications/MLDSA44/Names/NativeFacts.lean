-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.MLDSA44.Names.Native

public section

/-!
# GordieHowe: facts about the names of a native ML-DSA-44 program

The native frontend's generic proofs split the program's runs and lists of source objects into
their parts: domain `H`'s predicates are `μ`'s run followed by the core's, and its node-typed values
are `μ`'s followed by the core's. These are facts about the names alone (the positions the compiler
assigned), stated here over the naming schema (`GordieHowe.MLDSA44.MldsaNNames`) and decided per
program where the program's names are given.
-/

namespace GordieHowe.MLDSA44

open RealizedProgram

/-- **How the native program's runs and lists split**: domain `H`'s predicates are `μ`'s run
followed by the core's, and its node-typed values `μ`'s followed by the core's. -/
class MldsaNNamesFacts (program : RealizedProgram) [N : MldsaNNames program] : Prop where
  /-- `μ`'s run starts domain `H`'s. -/
  muPreds_lo : (N.muPreds.lo : Nat) = (N.hPreds.lo : Nat)
  /-- The core's run follows `μ`'s. -/
  corePreds_lo : (N.corePreds.lo : Nat) = (N.muPreds.hi : Nat) + 1
  /-- The core's run ends domain `H`'s. -/
  corePreds_hi : (N.corePreds.hi : Nat) = (N.hPreds.hi : Nat)
  /-- `μ`'s run is not empty. -/
  muPreds_le : (N.muPreds.lo : Nat) ≤ (N.muPreds.hi : Nat)
  /-- The core's run is not empty. -/
  corePreds_le : (N.corePreds.lo : Nat) ≤ (N.corePreds.hi : Nat)
  /-- Domain `H`'s node-typed values are `μ`'s and then the core's. -/
  hTypedValues_eq : N.hTypedValues = N.hTypedMuValues ++ N.hTypedCoreValues
  /-- The values the extractor reads are `z`, `h`, the message, its flags and `c̃'`. -/
  extractorReads_eq : N.extractorReads = [N.z, N.h, N.msg, N.msgInMessage, N.cTildeOut]
  /-- Domain `A`'s gadget predicates: the hint's `w1` bound, decomposition and interval, the
  Booleanities, the norm of `z`, the hint's offset and slack, the hint weight. -/
  aGadgetSourcePreds_eq : N.aGadgetSourcePreds = [N.hintW1Bound, N.hintDecompose, N.hintInterval,
    N.hBoolean, N.challengeCBoolean, N.hintW1Boolean, N.hintNonpositiveBoolean, N.normZ,
    N.hintOffsetRange, N.hintSlackRange, N.hintWeight]
  /-- Domain `A`'s source predicates: `signature.relation` and the gadgets'. -/
  aSourcePreds_eq : N.aSourcePreds = N.signatureRelation :: N.aGadgetSourcePreds
  /-- Domain `A`'s run ends just before domain `H`'s. -/
  aPredRange_hi : (N.aPredRange.hi : Nat) + 1 = (N.hPreds.lo : Nat)
  /-- The core's node-typed values: the selection's index and the memory check's cells. -/
  hTypedCoreValues_eq : N.hTypedCoreValues = N.selectJ :: N.memCells
  /-- The values a ring program's frontend reads: the signature's and the hint's values of domain
  `A`, `w1`, `μ`, `c̃'`, the selection's index and threshold words, the memory check's cells. -/
  ringReadValues_eq : N.ringReadValues = [N.z, N.h, N.challengeC, N.signatureW, N.normZOffset,
    N.hintW1, N.hintNonpositive, N.hintOffset, N.hintSlack, N.w1, N.muOut, N.cTildeOut, N.selectJ,
    N.selectThresholdWords] ++ N.memCells

namespace MldsaNNamesFacts

variable {program : RealizedProgram} [N : MldsaNNames program] [MldsaNNamesFacts program]

/-- A predicate of the core's run is one of domain `H`'s. -/
theorem hPreds_of_core {k : Nat} (h1 : (N.corePreds.lo : Nat) ≤ k) (h2 : k ≤ N.corePreds.hi) :
    (N.hPreds.lo : Nat) ≤ k ∧ k ≤ N.hPreds.hi := by
  have := muPreds_lo (program := program)
  have := corePreds_lo (program := program)
  have := corePreds_hi (program := program)
  have := muPreds_le (program := program)
  have := corePreds_le (program := program)
  omega

/-- A predicate of `μ`'s run is one of domain `H`'s. -/
theorem hPreds_of_mu {k : Nat} (h1 : (N.muPreds.lo : Nat) ≤ k) (h2 : k ≤ N.muPreds.hi) :
    (N.hPreds.lo : Nat) ≤ k ∧ k ≤ N.hPreds.hi := by
  have := muPreds_lo (program := program)
  have := corePreds_lo (program := program)
  have := corePreds_hi (program := program)
  have := corePreds_le (program := program)
  omega

/-- A predicate of domain `H`'s is one of `μ`'s run or the core's. -/
theorem mu_or_core {k : Nat} (h1 : (N.hPreds.lo : Nat) ≤ k) (h2 : k ≤ N.hPreds.hi) :
    ((N.muPreds.lo : Nat) ≤ k ∧ k ≤ N.muPreds.hi) ∨ ((N.corePreds.lo : Nat) ≤ k ∧ k ≤
        N.corePreds.hi) := by
  have := muPreds_lo (program := program)
  have := corePreds_lo (program := program)
  have := corePreds_hi (program := program)
  have := muPreds_le (program := program)
  have := corePreds_le (program := program)
  omega

/-- A node-typed value of the core's is one of domain `H`'s. -/
theorem hTyped_of_core {v : ValueId} (hv : v ∈ N.hTypedCoreValues) : v ∈ N.hTypedValues := by
  rw [hTypedValues_eq (program := program)]
  exact List.mem_append_right _ hv

/-- A node-typed value of `μ`'s is one of domain `H`'s. -/
theorem hTyped_of_mu {v : ValueId} (hv : v ∈ N.hTypedMuValues) : v ∈ N.hTypedValues := by
  rw [hTypedValues_eq (program := program)]
  exact List.mem_append_left _ hv

/-- A node-typed value of domain `H`'s is one of `μ`'s or the core's. -/
theorem hTyped_cases {v : ValueId} (hv : v ∈ N.hTypedValues) :
    v ∈ N.hTypedMuValues ∨ v ∈ N.hTypedCoreValues := by
  rw [hTypedValues_eq (program := program)] at hv
  exact List.mem_append.mp hv

/-- A node-typed value of the core's is one of the values a ring program's frontend reads. -/
theorem ringRead_of_core {v : ValueId} (hv : v ∈ N.hTypedCoreValues) : v ∈ N.ringReadValues := by
  rw [hTypedCoreValues_eq (program := program)] at hv
  rw [ringReadValues_eq (program := program)]
  simp only [List.mem_cons] at hv
  rcases hv with rfl | hv <;> simp [*]

/-- A gadget predicate of domain `A` is one of its source predicates. -/
theorem aSourcePreds_of_gadget {p : PredId} (hp : p ∈ N.aGadgetSourcePreds) : p ∈ N.aSourcePreds :=
    by
  rw [aSourcePreds_eq (program := program)]
  exact List.mem_cons_of_mem _ hp

end MldsaNNamesFacts

end GordieHowe.MLDSA44
