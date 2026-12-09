-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatAllCounts
public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatSetting

@[expose] public section

/-!
# Classical ROM handoff for the physical public-q switch

This theorem covers one complete arbitrary-depth field switch with a
public query-count schedule and a 32-byte Merkle setting. The issued-wallet
two-field stream still uses the fixed query-count `FieldSchedule` and needs
a variable-query branch and byte-frame adapter before this theorem can be
used for that outer compiler. The QROM theorem is a separate compiler
statement and is not inferred from this classical ROM result.
-/

namespace GordieHowe.Folding.SwitchVariableFlatROMHandoff

open GordieHowe.IOP GordieHowe.SPBCS GordieHowe.QROM
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain term)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open scoped NNReal

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)
  [hcert : Fact (∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩)]
  (hpos : 0 < d)

local instance challengeNonempty
    (i : (spec state d sh q).ChallengeIdx) :
    Nonempty ((spec state d sh q).Challenge i) := by
  change Nonempty ((spec state d sh q).Type i.1)
  simp only [spec]
  split
  · infer_instance
  · split
    · split <;> first
        | infer_instance
        | (apply Fintype.card_pos_iff.mp
           rw [SwitchVariableQuery.query_card]
           exact Nat.choose_pos (hcert.out ⟨SwitchFlatSchedule.stageOf d i.1, by omega⟩))
        | (split <;> infer_instance)
    · infer_instance

abbrev P := spec state d sh q
noncomputable abbrev Model :=
  SwitchVariableFlatRecursive.physicalModel state d sh q hpos

noncomputable def check
    (f : FullTr (fun _ : PUnit => spec state d sh q) term) : Bool := by
  classical
  exact decide ((SwitchVariableFlatRecursive.chain state d sh q f hpos).accepts)

variable (F : Setting (Model state d sh q hpos) (Merges.none term) 32)

/-- Classical ROM knowledge bound for the actual sparse verifier. The
stage-query probability uses the exact public hypergeometric fraction. -/
theorem knowledge_rom
    {κ : ℝ≥0}
    (hκ : ∀ c, SwitchVariableFlatAllCounts.ε state d sh q c ≤ κ)
    {kq : ℕ} (hkq : F.model.QueriesAtMost F.queries kq)
    {tq : ℕ}
    (𝒜 : ROM.Alg (Query F.k F.kN F.kS F.L) (Out F.k F.e)
      (Claim PUnit F.model.NIProof) tq) :
    Pr[h ← (Query F.k F.kN F.kS F.L → Out F.k F.e) :
      F.model.Accepts h (𝒜.output h).stmt (𝒜.output h).proof
        (F.queries (𝒜.output h).stmt) ∧
      (𝒜.append (F.model.expansion F.queries) kq).log h (tq + kq) ∉
        F.model.extracts (SwitchVariableFlatCausal.publicRel state)
          (SwitchVariableFlatCausal.extractor state d sh q) (𝒜.output h).stmt] ≤
      knowledgeErrorROM F.k (tq + kq) F.model.senc.digestsPerInput
        (Merges.none term).nJ κ := by
  letI := SwitchVariableFlatReaders.challengeFintype state d sh q
  letI := SwitchVariableFlatReaders.challengeDecEq state d sh q
  letI : ∀ (_ : PUnit) (i : (P state d sh q).ChallengeIdx),
      Nonempty ((P state d sh q).Challenge i) :=
    fun _ i => challengeNonempty state d sh q i
  exact F.model.knowledge_of_causalRBR_rom_joint
    (SwitchVariableFlatCausal.publicRel state)
    (SwitchVariableFlatCausal.extractor state d sh q)
    (SwitchVariableFlatCausalEvents.stateFn state d sh q)
    F.queries
    (SwitchVariableFlatAllCounts.causalRBR state d sh q hpos)
    hκ hkq 𝒜

theorem concrete_query_budget
    (F : Setting (Model state d sh q hpos) (Merges.none term) 32) :
    F.model.QueriesAtMost F.queries
      (SwitchVariableFlatCompiler.queryBudget state d sh q) := by
  letI := SwitchVariableFlatReaders.challengeFintype state d sh q
  letI := SwitchVariableFlatReaders.challengeDecEq state d sh q
  letI : ∀ (_ : PUnit) (i : (P state d sh q).ChallengeIdx),
      Nonempty ((P state d sh q).Challenge i) :=
    fun _ i => challengeNonempty state d sh q i
  exact (SwitchVariableFlatCompiler.formatBounds state d sh q
    (check state d sh q hpos) F).queriesAtMost

/-- The same instantiated theorem with the proved byte/Merkle query
budget, requiring no separate verifier-query premise. -/
theorem knowledge_rom_budget
    {κ : ℝ≥0}
    (hκ : ∀ c, SwitchVariableFlatAllCounts.ε state d sh q c ≤ κ)
    {tq : ℕ}
    (𝒜 : ROM.Alg (Query F.k F.kN F.kS F.L) (Out F.k F.e)
      (Claim PUnit F.model.NIProof) tq) :
    Pr[h ← (Query F.k F.kN F.kS F.L → Out F.k F.e) :
      F.model.Accepts h (𝒜.output h).stmt (𝒜.output h).proof
        (F.queries (𝒜.output h).stmt) ∧
      (𝒜.append (F.model.expansion F.queries)
        (SwitchVariableFlatCompiler.queryBudget state d sh q)).log h
        (tq + SwitchVariableFlatCompiler.queryBudget state d sh q) ∉
        F.model.extracts (SwitchVariableFlatCausal.publicRel state)
          (SwitchVariableFlatCausal.extractor state d sh q) (𝒜.output h).stmt] ≤
      knowledgeErrorROM F.k
        (tq + SwitchVariableFlatCompiler.queryBudget state d sh q)
        F.model.senc.digestsPerInput (Merges.none term).nJ κ := by
  exact knowledge_rom state d sh q hpos F hκ
    (concrete_query_budget state d sh q hpos F) 𝒜

noncomputable def concreteSetting {fb : ℕ} (FB : Codec.FieldBytes K fb)
    (field : CReader K) (context : Digest 32) (e : ℕ) :
    Setting (Model state d sh q hpos) (Merges.none term) 32 :=
  SwitchVariableFlatSetting.setting state d sh q FB
    (check state d sh q hpos) field hcert.out context 32 e

end GordieHowe.Folding.SwitchVariableFlatROMHandoff
