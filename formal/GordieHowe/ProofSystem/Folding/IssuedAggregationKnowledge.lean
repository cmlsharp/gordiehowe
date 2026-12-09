-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationKnowledge
public import GordieHowe.ProofSystem.Folding.V2IssuedAggregation

@[expose] public section

/-!
# Extracting the original packet bytes in the physical protocol

The header extractor reads the first odd field commitment and parses the
decoded byte tape. Both field verifiers and the publication predicate
accept exactly that ordered tuple. Its value is fixed at round zero.
-/

namespace GordieHowe.Folding.IssuedAggregationKnowledge

open IOP VerifierReplay IssuedWalletProof SwitchChain AggregationFieldProtocol
  IssuedAggregationGame WalletPairGame AggregationProtocol AggregationKnowledge
open scoped Classical

variable {W Statement SA SH : Type} {B b m a h : ℕ} {OA : Oracle GoldilocksExt4} {OH : Oracle GF2_256}
  (A : Program GoldilocksExt4 W Statement SA a) (H : Program GF2_256 W Statement SH h)
  (lanes : VerifierReplay.Layout B b) (w : Fin B → W) (x : Fin B → Statement) (allow : ProofBytes B → Prop)
  (left : Part A lanes w x allow OA.code.k m)
  (right : Part H lanes w x (fun _ => True) OH.code.k m)


noncomputable def extract (rs : Roots OA OH) : Option (ProofBytes B) :=
  decoded (OA := withColumns OA rs.1) A lanes w x allow left

def relation : Set (Unit × Option (ProofBytes B)) :=
  {v | ∃ ps, v.2 = some ps ∧ Accepted A H w x allow ps}

theorem retrieve (rs : Roots OA OH) (ok : (rebase (circuit (OA := OA) (OH := OH) A H lanes w x allow left right) rs).Literal) :
    ((),extract A lanes w x allow left rs) ∈ relation A H w x allow :=
  decode_literal (OA := withColumns OA rs.1) (OH := withColumns OH rs.2)
    A H lanes w x allow left right ok

variable (L : FieldSchedule OA (Odd (circuit (OA := OA) (OH := OH) A H lanes w x allow left right))) (R : FieldSchedule OH (Binary (circuit (OA := OA) (OH := OH) A H lanes w x allow left right)))
  (lb : Bounds (Odd (circuit (OA := OA) (OH := OH) A H lanes w x allow left right)) L 256) (hb : Bounds (Binary (circuit (OA := OA) (OH := OH) A H lanes w x allow left right)) R 1)

theorem round_by_round (size : m*256 < pGold) :
    ∃ st : KnowledgeStateFunction (fun _ : Unit => AggregationProtocol.check (circuit (OA := OA) (OH := OH) A H lanes w x allow left right) L R),
      RBRKnowledgeSound (relation A H w x allow) (fun _ => AggregationProtocol.check (circuit (OA := OA) (OH := OH) A H lanes w x allow left right) L R)
        (AggregationHeaderPhase.extractor (b := b) (m := m) (extract A lanes w x allow left)).appendLeft
        st (errors (circuit (OA := OA) (OH := OH) A H lanes w x allow left right) L R lb hb) :=
  AggregationKnowledge.round_by_round (circuit (OA := OA) (OH := OH) A H lanes w x allow left right) L R lb hb (extract A lanes w x allow left)
    (relation A H w x allow) (retrieve A H lanes w x allow left right) size

end GordieHowe.Folding.IssuedAggregationKnowledge
