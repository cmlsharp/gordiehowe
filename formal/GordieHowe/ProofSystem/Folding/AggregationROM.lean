-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationFormat
public import GordieHowe.SPBCS.Online

@[expose] public section

/-!
# Classical random-oracle extraction for the encoded aggregate

The verifier's query budget counts the actual two-field opening schedule
and its largest Merkle tree. The knowledge loss charges the sum of the
adversary and verifier query budgets and the largest individual round error.
-/

namespace GordieHowe.Folding.AggregationROM

open IOP QROM SPBCS SwitchChain WalletPairGame AggregationProtocol AggregationKnowledge
  AggregationShape AggregationOpeningSchedule AggregationModel AggregationFormat
open scoped Classical ENNReal NNReal

variable {b m : ℕ} {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} (P : Pair A H b m)
  (L : FieldSchedule A (Odd P)) (R : FieldSchedule H (Binary P))

noncomputable def positions : ℕ :=
  (∑ j : Fin L.depth, min 178 (L.shapes.nodeN A.n ⟨j.val,by omega⟩)) +
  (∑ j : Fin R.depth, min 178 (R.shapes.nodeN H.n ⟨j.val,by omega⟩))

theorem requests_bound (c : (AggregationProtocol.spec P L R).Challenges) :
    (requests P L R c).length ≤ positions P L R := by
  unfold requests
  apply (List.dedup_sublist _).length_le.trans
  simp only [List.length_append,List.length_map,Finset.length_toList]
  exact (congrArg₂ Nat.add (set_size (Odd P) L c.right.left) (set_size (Binary P) R c.right.right)).le

noncomputable def largestTree : ℕ := Finset.univ.sup fun i =>
  Finset.univ.sup fun j => ((model P L R).comp ()).nLeaves i j

theorem tree_bound (i : (AggregationProtocol.spec P L R).MessageIdx) (j) :
    ((model P L R).comp ()).nLeaves i j ≤ largestTree P L R :=
  (Finset.le_sup (f := fun t => ((model P L R).comp ()).nLeaves i t) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun q => Finset.univ.sup fun t => ((model P L R).comp ()).nLeaves q t)
      (Finset.mem_univ i))

noncomputable def verifierBudget : ℕ := kqOf (Merges.none T)
  (fun j => roundsOf (Stream P L R j)) (positions P L R) (largestTree P L R)

variable (fits : m*256 < 2^32) {B : ℕ} (x : AggregationContext.Block B)
  (lengths : Option (Fin B → Fin (2^64))) (grant : ℕ)

noncomputable abbrev config := setting P L R fits x lengths grant

theorem verifier_bound : (config P L R fits x lengths grant).model.QueriesAtMost
    (config P L R fits x lengths grant).queries (verifierBudget P L R) := by
  apply FormatBounds.queriesAtMost
  apply Setting.formatBounds
  · intro c
    exact (List.length_map _).trans_le (requests_bound P L R _)
  · exact fun _ i j => tree_bound P L R i j

variable (lb : Bounds (Odd P) L 256) (hb : Bounds (Binary P) R 1)

noncomputable def maxRound : ℝ≥0 := Finset.univ.sup (errors P L R lb hb)

variable {W : Type} [Inhabited W] (decode : Roots A H → W) (rel : Set (Unit × W))
  (literal : ∀ rs, (rebase P rs).Literal → ((),decode rs) ∈ rel)

include literal in
theorem knowledge (size : m*256 < pGold) {q : ℕ}
    (adv : ROM.Alg (Query 32 0 0 (maxInput P L R fits x lengths)) (Out 32 grant)
      (Claim Unit (config P L R fits x lengths grant).model.NIProof) q) :
    let F := config P L R fits x lengths grant
    let v := verifierBudget P L R
    Pr[h ← (Query 32 0 0 F.L → Out 32 grant) :
      F.model.Accepts h (adv.output h).stmt (adv.output h).proof (F.queries (adv.output h).stmt) ∧
      (adv.append (F.model.expansion F.queries) v).log h (q+v) ∉
        F.model.extracts rel (AggregationCompiled.extractor P L R decode) (adv.output h).stmt] ≤
      knowledgeErrorROM 32 (q+v) F.model.senc.digestsPerInput (Merges.none T).nJ (maxRound P L R lb hb) := by
  exact AggregationCompiled.knowledge_rom P L R lb hb decode rel literal size (model P L R)
    (config P L R fits x lengths grant) (fun _ _ => rfl)
    (errLeaf_le (P := Stream P L R) (j := ()) (fun i => Finset.le_sup (f := errors P L R lb hb) (Finset.mem_univ i)))
    (verifier_bound P L R fits x lengths grant) adv

end GordieHowe.Folding.AggregationROM
