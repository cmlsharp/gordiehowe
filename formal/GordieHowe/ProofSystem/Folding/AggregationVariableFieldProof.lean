-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationFieldProof
public import GordieHowe.ProofSystem.Folding.AggregationVariableFieldSwitchProof

@[expose] public section

/-!
# GKR followed by a certified public-query switch under the header root

The front GKR reduction is independent of the switch query count. The
second proof uses the complete fixed-commitment local counts, with the root
message removed because the aggregate header already supplied it.
-/

namespace GordieHowe.Folding.AggregationVariableFieldProof

open IOP GKR GKRClaims SwitchChain SwitchLink
open AggregationFieldProof (Context frontRed input_claim initial valid_front atContext)
open AggregationVariableFieldProtocol
open AggregationVariableFieldSwitchProof
open SwitchFlatSchedule (ShapeChain)
open scoped Classical ENNReal NNReal

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p a d : ℕ}
  (O : Oracle K) (S : LayeredCircuit K p) (nodes : Sumcheck.Nodes K)
  (I : SourceInput.InputForms K (Coordinate O.code.k) Unit p)
  (pad : S.PadIdx → Coordinate O.code.k)
  (sh : ShapeChain K O.code.k d) (q : Fin d → ℕ) (positive : 0 < d)
  [hcert : Fact (∀ stage, q stage ≤ sh.nodeN O.n ⟨stage.val, by omega⟩)]

abbrev BaseSpec (O : Oracle K) (S : LayeredCircuit K p) (a : ℕ)
    (sh : ShapeChain K O.code.k d) (q : Fin d → ℕ) :=
  SwitchVariableFlatSchedule.spec (geometry O S a) d sh q

noncomputable local instance baseFintype
    (i : (BaseSpec O S a sh q).ChallengeIdx) :
    Fintype ((BaseSpec O S a sh q).Challenge i) :=
  SwitchVariableFlatReaders.challengeFintype (geometry O S a) d sh q i

local instance baseNonempty
    (i : (BaseSpec O S a sh q).ChallengeIdx) :
    Nonempty ((BaseSpec O S a sh q).Challenge i) := by
  change Nonempty ((BaseSpec O S a sh q).Type i.1)
  simp only [BaseSpec, SwitchVariableFlatSchedule.spec]
  split
  · infer_instance
  · split
    · split <;> first
        | infer_instance
        | (apply Fintype.card_pos_iff.mp
           rw [SwitchVariableQuery.query_card]
           exact Nat.choose_pos (hcert.out
             ⟨SwitchFlatSchedule.stageOf d i.1, by omega⟩))
        | (split <;> infer_instance)
    · infer_instance

noncomputable local instance tailFintype
    (i : (Tail (geometry O S a) d sh q).ChallengeIdx) :
    Fintype ((Tail (geometry O S a) d sh q).Challenge i) :=
  SwitchVariableFlatReaders.challengeFintype (geometry O S a) d sh q
    (ProtocolSpec.dropChallengeIdx i)

noncomputable def switchProof
    (I' : SourceInput.InputForms K (Coordinate O.code.k) Unit p)
    (pad' : S.PadIdx → Coordinate O.code.k) : ClaimProof
    (Tail (geometry O S a) d sh q)
    (AppendContext (Context O a) (AggregationFieldProof.front S nodes))
    (fun i => SwitchVariableFlatAllCounts.errorAt (geometry O S a) d sh q
      (ProtocolSpec.dropChallengeIdx i)) :=
  atContext (P := Tail (geometry O S a) d sh q)
    (T := Fin O.n → Fin 16 → K)
    (ε := fun i => SwitchVariableFlatAllCounts.errorAt (geometry O S a) d sh q
      (ProtocolSpec.dropChallengeIdx (P := BaseSpec O S a sh q) (s := 0) i))
    (fun ct : AppendContext (Context O a) (AggregationFieldProof.front S nodes) => by
      have bound : ∀ stage, q stage ≤ sh.nodeN
          (initial O S nodes I' pad' ct.ctx ct.transcript).O.n
          ⟨stage.val, by omega⟩ := hcert.out
      exact @certifiedTailProof K _ _ _
        (initial O S nodes I' pad' ct.ctx ct.transcript)
        d sh q positive ⟨bound⟩)
    (fun ct => ct.ctx.root)

noncomputable def proof := (frontRed (a := a) O S nodes I pad).append
  (switchProof (a := a) O S nodes sh q positive I pad)
  (valid_front (a := a) O S nodes I pad)

theorem proof_claim (c : Context O a) :
    (proof (a := a) O S nodes I pad sh q positive).claim c ↔
      AggregationFieldProof.good O S I c :=
  input_claim O S nodes I pad c

theorem proof_verifier (c : Context O a)
    (t : BranchTape (a := a) O S nodes sh q) :
    (proof (a := a) O S nodes I pad sh q positive).V c t =
      check O S nodes I pad c.extra sh q positive c.root t := by
  have bound : ∀ stage, q stage ≤ sh.nodeN
      (initial O S nodes I pad c t.left).O.n
      ⟨stage.val, by omega⟩ := hcert.out
  exact @certified_tail_verifier K _ _ _
    (initial O S nodes I pad c t.left) d sh q positive
    ⟨bound⟩ c.root t.right

end GordieHowe.Folding.AggregationVariableFieldProof
