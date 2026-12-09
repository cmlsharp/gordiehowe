-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationVariablePairFormat
public import GordieHowe.SPBCS.KnowledgeROM
public import GordieHowe.SPBCS.Setting

@[expose] public section

/-!
# The classical random-oracle compiler for the complete ordered protocol

For a fixed public instance, a concrete spBCS setting supplies the Merkle
positions, wire codecs and samplers. The compiler uses the physical
two-field verifier's causal knowledge bound and extracts from the logged
queries of the adversary and verifier. This theorem uses classical queries.
-/

namespace GordieHowe.Folding.AggregationVariablePairCompiled

open IOP SPBCS QROM WalletPairGame SwitchChain AggregationVariablePairProtocol AggregationVariablePairKnowledge
open AggregationProtocol (Roots rebase)
open scoped Classical NNReal ENNReal

variable {m b : ℕ} {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} (P : Pair A H b m)
  (L : Schedule A (Odd P)) (R : Schedule H (Binary P))
  {W : Type} [Inhabited W] (decode : Roots A H → W) (rel : Set (Unit × W))
  (literal : ∀ rs, (rebase P rs).Literal → ((),decode rs) ∈ rel) (size : m * 256 < pGold)

noncomputable abbrev stream := fun _ : Unit => AggregationVariablePairProtocol.spec P L R
abbrev term := SPTerm.leaf ()

noncomputable def extractor : CausalExtractor (stream P L R) term Unit W :=
  CausalExtractor.ofLeaf ((AggregationHeaderPhase.extractor (b := b) (m := m) decode).appendLeft)

include literal size in
theorem causal :
    ∃ st : CausalStateFn (stream P L R) term Unit,
      CausalRBRKnowledgeSound rel (fun _ f => AggregationVariablePairProtocol.check P L R (f (.here ())))
        (extractor P L R decode) st (errLeaf (errors P L R)) := by
  obtain ⟨st,hr⟩ := round_by_round P L R decode rel literal size
  exact ⟨CausalStateFn.ofLeaf st.toFun,CausalRBR.ofKnowledge (P := stream P L R) (j := ()) hr⟩

variable (I : SPIOP (stream P L R) term Unit) (F : Setting I (Merges.none term) 32)
  (reads : ∀ x f, I.V x f = AggregationVariablePairProtocol.check P L R (f (.here ())))

include literal size reads in
theorem knowledge_rom {κ : ℝ≥0} (err : ∀ c : ChIdx (stream P L R) term,
    errLeaf (P := stream P L R) (j := ()) (errors P L R) c ≤ κ)
    {kq : ℕ} (verify : F.model.QueriesAtMost F.queries kq)
    {tq : ℕ} (adv : ROM.Alg (Query F.k F.kN F.kS F.L) (Out F.k F.e) (Claim Unit F.model.NIProof) tq) :
    Pr[h ← (Query F.k F.kN F.kS F.L → Out F.k F.e) :
      F.model.Accepts h (adv.output h).stmt (adv.output h).proof (F.queries (adv.output h).stmt) ∧
      (adv.append (F.model.expansion F.queries) kq).log h (tq+kq) ∉
        F.model.extracts rel (extractor P L R decode) (adv.output h).stmt] ≤
      knowledgeErrorROM F.k (tq+kq) F.model.senc.digestsPerInput (Merges.none term).nJ κ := by
  obtain ⟨st,h⟩ := causal P L R decode rel literal size
  have same : I.V = fun _ f => AggregationVariablePairProtocol.check P L R (f (.here ())) :=
    funext fun x => funext (reads x)
  rw [← same] at h
  exact F.model.knowledge_of_causalRBR_rom_joint rel (extractor P L R decode) st F.queries h err verify adv

end GordieHowe.Folding.AggregationVariablePairCompiled
