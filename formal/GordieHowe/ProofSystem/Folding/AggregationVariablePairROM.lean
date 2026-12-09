-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationVariablePairCompiled

@[expose] public section

/-! Classical ROM extraction for the actual public-q pair model and byte format. -/
namespace GordieHowe.Folding.AggregationVariablePairROM

open IOP SPBCS QROM WalletPairGame SwitchChain
  AggregationVariablePairProtocol AggregationVariablePairCompiled
open AggregationProtocol (Roots rebase)
open scoped Classical NNReal ENNReal

variable {m b B : ℕ} {A : Oracle GoldilocksExt4} {H : Oracle GF2_256}
  (P : Pair A H b m) (L : Schedule A (Odd P)) (R : Schedule H (Binary P))
  (fits : m * 256 < 2^32) (x : AggregationContext.Block B)
  (lengths : Option (Fin B → Fin (2^64))) (grant : ℕ)

noncomputable abbrev actualModel := AggregationVariablePairModel.model P L R
noncomputable abbrev actualSetting :=
  AggregationVariablePairFormat.setting P L R fits x lengths grant

variable {W : Type} [Inhabited W] (decode : Roots A H → W)
  (rel : Set (Unit × W))
  (literal : ∀ rs, (rebase P rs).Literal → ((), decode rs) ∈ rel)
  (size : m * 256 < pGold)

include literal size in
theorem knowledge_rom {κ : ℝ≥0}
    (err : ∀ c : ChIdx (AggregationVariablePairCompiled.stream P L R)
      AggregationVariablePairCompiled.term,
      errLeaf (P := AggregationVariablePairCompiled.stream P L R) (j := ())
        (AggregationVariablePairKnowledge.errors P L R) c ≤ κ)
    {kq : ℕ}
    (verify : (actualSetting P L R fits x lengths grant).model.QueriesAtMost
      (actualSetting P L R fits x lengths grant).queries kq)
    {tq : ℕ}
    (adv : ROM.Alg
      (Query (actualSetting P L R fits x lengths grant).k
        (actualSetting P L R fits x lengths grant).kN
        (actualSetting P L R fits x lengths grant).kS
        (actualSetting P L R fits x lengths grant).L)
      (Out (actualSetting P L R fits x lengths grant).k
        (actualSetting P L R fits x lengths grant).e)
      (Claim Unit (actualSetting P L R fits x lengths grant).model.NIProof) tq) :
    Pr[h ← (Query (actualSetting P L R fits x lengths grant).k
      (actualSetting P L R fits x lengths grant).kN
      (actualSetting P L R fits x lengths grant).kS
      (actualSetting P L R fits x lengths grant).L →
        Out (actualSetting P L R fits x lengths grant).k
          (actualSetting P L R fits x lengths grant).e) :
      (actualSetting P L R fits x lengths grant).model.Accepts h
        (adv.output h).stmt (adv.output h).proof
        ((actualSetting P L R fits x lengths grant).queries (adv.output h).stmt) ∧
      (adv.append ((actualSetting P L R fits x lengths grant).model.expansion
        (actualSetting P L R fits x lengths grant).queries) kq).log h (tq+kq) ∉
        (actualSetting P L R fits x lengths grant).model.extracts rel
          (AggregationVariablePairCompiled.extractor P L R decode) (adv.output h).stmt] ≤
      knowledgeErrorROM (actualSetting P L R fits x lengths grant).k (tq+kq)
        (actualSetting P L R fits x lengths grant).model.senc.digestsPerInput
        (Merges.none AggregationVariablePairCompiled.term).nJ κ := by
  exact AggregationVariablePairCompiled.knowledge_rom P L R decode rel literal size
    (actualModel P L R) (actualSetting P L R fits x lengths grant)
    (fun _ _ => rfl) err verify adv

end GordieHowe.Folding.AggregationVariablePairROM
