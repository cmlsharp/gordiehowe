-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationVariablePairROM
public import GordieHowe.SPBCS.Online

@[expose] public section

/-!
# Classical random-oracle extraction for the encoded aggregate

The verifier's query budget counts the actual two-field opening schedule
and its largest Merkle tree. The knowledge loss charges the sum of the
adversary and verifier query budgets and the largest individual round error.
-/

namespace GordieHowe.Folding.AggregationVariablePairBudget

open IOP QROM SPBCS SwitchChain WalletPairGame
  AggregationVariablePairProtocol AggregationVariablePairKnowledge
  AggregationVariablePairShape AggregationVariablePairOpeningSchedule AggregationVariablePairModel AggregationVariablePairFormat
open AggregationProtocol (Roots rebase)
open scoped Classical ENNReal NNReal

variable {b m : ℕ} {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} (P : Pair A H b m)
  (L : Schedule A (Odd P)) (R : Schedule H (Binary P))

noncomputable def positions : ℕ :=
  (∑ j : Fin L.depth, L.q j) +
  (∑ j : Fin R.depth, R.q j)

theorem requests_bound (c : (AggregationVariablePairProtocol.spec P L R).Challenges) :
    (requests P L R c).length ≤ positions P L R := by
  exact requests_length_le P L R c

noncomputable def largestTree : ℕ := Finset.univ.sup fun i =>
  Finset.univ.sup fun j => ((model P L R).comp ()).nLeaves i j

theorem tree_bound (i : (AggregationVariablePairProtocol.spec P L R).MessageIdx) (j) :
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

noncomputable def maxRound : ℝ≥0 := Finset.univ.sup (errors P L R)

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
        F.model.extracts rel (AggregationVariablePairCompiled.extractor P L R decode) (adv.output h).stmt] ≤
      knowledgeErrorROM 32 (q+v) F.model.senc.digestsPerInput (Merges.none T).nJ (maxRound P L R) := by
  exact AggregationVariablePairCompiled.knowledge_rom P L R decode rel literal size (model P L R)
    (config P L R fits x lengths grant) (fun _ _ => rfl)
    (errLeaf_le (P := Stream P L R) (j := ()) (fun i => Finset.le_sup (f := errors P L R) (Finset.mem_univ i)))
    (verifier_bound P L R fits x lengths grant) adv

end GordieHowe.Folding.AggregationVariablePairBudget
