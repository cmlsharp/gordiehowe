-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationROM
public import GordieHowe.ProofSystem.Folding.SwitchFlatSharpCounts

@[expose] public section

/-!
# Knowledge of the two-field aggregate in the classical random oracle model

The same public geometry fixes the error at every incoming GKR claim
vector. Counts for the batch, four scalars and subset sample apply at the
actual adversarial prefix. No switch count or query bound is an input to
the resulting knowledge theorem.
-/

namespace GordieHowe.Folding.AggregationSecurity

open IOP SPBCS QROM SwitchChain WalletPairGame ProjectedQuadratics GKRClaims
  AggregationProtocol AggregationFieldEvents AggregationFieldProof AggregationFieldProtocol
  AggregationFormat AggregationROM AggregationKnowledge
open scoped Classical ENNReal NNReal

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {b m : ℕ} {O : Oracle K}
  (C : Batch K (Coordinate O.code.k) b) (V : FieldSchedule O C)

noncomputable def bounds (n : ℕ) : Bounds C V n where
  error := SwitchFlatSharpCounts.error (geometry O V.presentation.source (number C n)) V.depth V.shapes
  counts c t i past := SwitchFlatSharpCounts.count
    (initial O V.presentation.source V.nodes V.presentation.inputs V.pad c t) V.depth V.shapes i past

variable {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} (P : Pair A H b m)
  (L : FieldSchedule A (Odd P)) (R : FieldSchedule H (Binary P))
  (fits : m*256 < 2^32) {B : ℕ} (x : AggregationContext.Block B) (lengths : Option (Fin B → Fin (2^64)))
  (grant : ℕ)

noncomputable def error := maxRound P L R (bounds (Odd P) L 256) (bounds (Binary P) R 1)

variable {W : Type} [Inhabited W] (decode : Roots A H → W) (rel : Set (Unit × W))
  (literal : ∀ rs, (rebase P rs).Literal → ((),decode rs) ∈ rel)

include literal in
theorem knowledge {q : ℕ}
    (adv : ROM.Alg (Query 32 0 0 (maxInput P L R fits x lengths)) (Out 32 grant)
      (Claim Unit (config P L R fits x lengths grant).model.NIProof) q) :
    let F := config P L R fits x lengths grant
    let v := verifierBudget P L R
    Pr[h ← (Query 32 0 0 F.L → Out 32 grant) :
      F.model.Accepts h (adv.output h).stmt (adv.output h).proof (F.queries (adv.output h).stmt) ∧
      (adv.append (F.model.expansion F.queries) v).log h (q+v) ∉
        F.model.extracts rel (AggregationCompiled.extractor P L R decode) (adv.output h).stmt] ≤
      knowledgeErrorROM 32 (q+v) F.model.senc.digestsPerInput (Merges.none AggregationModel.T).nJ (error P L R) :=
  AggregationROM.knowledge P L R fits x lengths grant (bounds (Odd P) L 256) (bounds (Binary P) R 1)
    decode rel literal (fits.trans_le (by rw [pGold_eq]; decide)) adv

end GordieHowe.Folding.AggregationSecurity
