-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatSetting
public import GordieHowe.SPBCS.KnowledgeROM
public import GordieHowe.SPBCS.Online

@[expose] public section

/-!
# Stock compiler boundary for the variable-query flat switch

The byte setting and SPIOP model are concrete at any public q schedule.
The generic knowledge theorem below accepts an arbitrary algebraic `check`
and therefore states its causal RBR premise explicitly. For the actual
recursive physical verifier, `SwitchVariableFlatROMHandoff.knowledge_rom`
discharges this premise using stage-local counts on complete commitments.
-/

namespace GordieHowe.Folding.SwitchVariableFlatCompiler

open GordieHowe.IOP GordieHowe.SPBCS GordieHowe.QROM
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchVariableFlatPositions
open scoped NNReal Classical

variable {K : Type} [Field K] [Fintype K] (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)
  (hq : ∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩)

theorem subsetNonempty (n m : ℕ) (hm : m ≤ n) :
    Nonempty (SwitchQuerySampler.SubsetOf n m) := by
  classical
  apply Fintype.card_pos_iff.mp
  rw [SwitchVariableQuery.query_card]
  exact Nat.choose_pos hm

omit [Fintype K] in
theorem challengeNonempty
    (hq : ∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (i : (spec state d sh q).ChallengeIdx) :
    Nonempty ((spec state d sh q).Challenge i) := by
  change Nonempty ((spec state d sh q).Type i.1)
  simp only [spec]
  split
  · infer_instance
  · split
    · split <;> first
        | infer_instance
        | exact subsetNonempty _ _ (hq ⟨SwitchFlatSchedule.stageOf d i.1, by omega⟩)
        | (split <;> infer_instance)
    · infer_instance

instance challengeNonemptyFact
    [Fact (∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩)]
    (i : (spec state d sh q).ChallengeIdx) :
    Nonempty ((spec state d sh q).Challenge i) :=
  challengeNonempty state d sh q Fact.out i

variable (check : FullTr (fun _ : PUnit => spec state d sh q)
    SwitchFlatSchedule.term → Bool)

noncomputable abbrev Model :=
  SwitchVariableFlatView.modelOfCheck state d sh q check

noncomputable def concreteSetting {fb : ℕ} (FB : Codec.FieldBytes K fb)
    (field : CReader K) (context : Digest 32) (e : ℕ) :
    Setting (Model state d sh q check) (Merges.none SwitchFlatSchedule.term) 32 :=
  SwitchVariableFlatSetting.setting state d sh q FB check field hq context 32 e

variable (F : Setting (Model state d sh q check)
  (Merges.none SwitchFlatSchedule.term) 32)

theorem compiled_queries (x : PUnit)
    (chs : (p : SwitchFlatSchedule.term.Leaf) → F.model.Items p)
    (ch : Chs (fun _ : PUnit => spec state d sh q) SwitchFlatSchedule.term) :
    (F.queries x).pos chs ch =
      (queryPos state d sh q ch).map F.toPos := rfl

omit [Fintype K] in
theorem compiled_query_count
    (ch : Chs (fun _ : PUnit => spec state d sh q) SwitchFlatSchedule.term) :
    (queryPos state d sh q ch).length = ∑ s : Fin d, q s :=
  queryPos_length state d sh q ch

theorem concrete_compiled_queries {fb : ℕ} (FB : Codec.FieldBytes K fb)
    (field : CReader K) (context : Digest 32) (e : ℕ)
    (x : PUnit)
    (chs : (p : SwitchFlatSchedule.term.Leaf) →
      (concreteSetting state d sh q hq check FB field context e).model.Items p)
    (ch : Chs (fun _ : PUnit => spec state d sh q) SwitchFlatSchedule.term) :
    ((concreteSetting state d sh q hq check FB field context e).queries x).pos chs ch =
      (queryPos state d sh q ch).map
        (concreteSetting state d sh q hq check FB field context e).toPos := by
  rfl

noncomputable def maxLeaves : ℕ :=
  Finset.univ.sup fun i : (spec state d sh q).MessageIdx =>
    Finset.univ.sup fun tree : Fin ((component state d sh q).nTrees i) =>
      (component state d sh q).nLeaves i tree

omit [Fintype K] in
theorem nLeaves_le_max (i : (spec state d sh q).MessageIdx)
    (tree : Fin ((component state d sh q).nTrees i)) :
    (component state d sh q).nLeaves i tree ≤ maxLeaves state d sh q := by
  exact (Finset.le_sup (f := fun t : Fin ((component state d sh q).nTrees i) =>
    (component state d sh q).nLeaves i t) (Finset.mem_univ tree)).trans
      (Finset.le_sup (f := fun j : (spec state d sh q).MessageIdx =>
        Finset.univ.sup fun t : Fin ((component state d sh q).nTrees j) =>
          (component state d sh q).nLeaves j t) (Finset.mem_univ i))

theorem formatBounds :
    F.model.FormatBounds F.queries (∑ s : Fin d, q s) (maxLeaves state d sh q) where
  pos_le x chs ch := by
    have h := congrArg List.length (compiled_queries state d sh q check F x chs ch)
    let ps := (Model state d sh q check).pos ch
    change ((F.queries x).pos chs ch).length = (ps.map F.toPos).length at h
    rw [List.length_map] at h
    change ((F.queries x).pos chs ch).length =
      (queryPos state d sh q ch).length at h
    exact h.le.trans_eq (queryPos_length state d sh q ch)
  nLeaves_le p i tree := by
    cases p with
    | here x =>
      cases x
      exact nLeaves_le_max state d sh q i tree

theorem queriesAtMost
    [Fact (∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩)] :
    F.model.QueriesAtMost F.queries
      (kqOf (Merges.none SwitchFlatSchedule.term)
        (fun _ : PUnit => 11 * d + 1)
        (∑ s : Fin d, q s) (maxLeaves state d sh q)) :=
  (formatBounds state d sh q check F).queriesAtMost

noncomputable def queryBudget : ℕ :=
  kqOf (Merges.none SwitchFlatSchedule.term)
    (fun _ : PUnit => 11 * d + 1)
    (∑ s : Fin d, q s) (maxLeaves state d sh q)

noncomputable def rbrPremise {Wit : Type}
    (hq : ∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (rel : Set (PUnit × Wit))
    (E : CausalExtractor (fun _ : PUnit => spec state d sh q)
      SwitchFlatSchedule.term PUnit Wit)
    (St : CausalStateFn (fun _ : PUnit => spec state d sh q)
      SwitchFlatSchedule.term PUnit)
    (ε : ChIdx (fun _ : PUnit => spec state d sh q) SwitchFlatSchedule.term → ℝ≥0) : Prop := by
  letI := SwitchVariableFlatReaders.challengeFintype state d sh q
  letI := SwitchVariableFlatReaders.challengeDecEq state d sh q
  letI : Fact (∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩) := ⟨hq⟩
  letI : ∀ (_ : PUnit.{1})
      (i : (SwitchVariableFlatView.P state d sh q).ChallengeIdx),
      Nonempty ((SwitchVariableFlatView.P state d sh q).Challenge i) :=
    fun _ i => inferInstance
  exact CausalRBRKnowledgeSound rel (Model state d sh q check).V E St ε

/-- The stock classical ROM theorem applies to the actual variable-q
Setting once its causal full-table RBR hypothesis is proved. -/
theorem knowledge_rom_of_rbr [DecidableEq K]
    [Fact (∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩)] {Wit : Type}
    (hq : ∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (rel : Set (PUnit × Wit))
    (E : CausalExtractor (fun _ : PUnit => spec state d sh q)
      SwitchFlatSchedule.term PUnit Wit)
    (St : CausalStateFn (fun _ : PUnit => spec state d sh q)
      SwitchFlatSchedule.term PUnit)
    (ε : ChIdx (fun _ : PUnit => spec state d sh q) SwitchFlatSchedule.term → ℝ≥0)
    (hrbr : rbrPremise state d sh q check hq rel E St ε)
    {κ : ℝ≥0} (hκ : ∀ c, ε c ≤ κ)
    {kq : ℕ} (hkq : F.model.QueriesAtMost F.queries kq)
    {tq : ℕ}
    (𝒜 : ROM.Alg (Query F.k F.kN F.kS F.L) (Out F.k F.e)
      (Claim PUnit F.model.NIProof) tq) :
    Pr[h ← (Query F.k F.kN F.kS F.L → Out F.k F.e) :
      F.model.Accepts h (𝒜.output h).stmt (𝒜.output h).proof
        (F.queries (𝒜.output h).stmt) ∧
      (𝒜.append (F.model.expansion F.queries) kq).log h (tq + kq) ∉
        F.model.extracts rel E (𝒜.output h).stmt] ≤
      knowledgeErrorROM F.k (tq + kq) F.model.senc.digestsPerInput
        (Merges.none SwitchFlatSchedule.term).nJ κ := by
  letI := SwitchVariableFlatReaders.challengeFintype state d sh q
  letI := SwitchVariableFlatReaders.challengeDecEq state d sh q
  letI : Fact (∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩) := ⟨hq⟩
  letI : ∀ (_ : PUnit.{1})
      (i : (SwitchVariableFlatView.P state d sh q).ChallengeIdx),
      Nonempty ((SwitchVariableFlatView.P state d sh q).Challenge i) :=
    fun _ i => inferInstance
  change CausalRBRKnowledgeSound rel (Model state d sh q check).V E St ε at hrbr
  exact F.model.knowledge_of_causalRBR_rom_joint
    rel E St F.queries hrbr hκ hkq 𝒜

/-- The concrete public-q format supplies the verifier-query budget to
the stock ROM reduction. The only remaining security premise is its
variable-q causal RBR proof for the chosen algebraic `check`. -/
theorem knowledge_rom_with_format_budget [DecidableEq K]
    [Fact (∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩)] {Wit : Type}
    (hq : ∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (rel : Set (PUnit × Wit))
    (E : CausalExtractor (fun _ : PUnit => spec state d sh q)
      SwitchFlatSchedule.term PUnit Wit)
    (St : CausalStateFn (fun _ : PUnit => spec state d sh q)
      SwitchFlatSchedule.term PUnit)
    (ε : ChIdx (fun _ : PUnit => spec state d sh q) SwitchFlatSchedule.term → ℝ≥0)
    (hrbr : rbrPremise state d sh q check hq rel E St ε)
    {κ : ℝ≥0} (hκ : ∀ c, ε c ≤ κ)
    {tq : ℕ}
    (𝒜 : ROM.Alg (Query F.k F.kN F.kS F.L) (Out F.k F.e)
      (Claim PUnit F.model.NIProof) tq) :
    Pr[h ← (Query F.k F.kN F.kS F.L → Out F.k F.e) :
      F.model.Accepts h (𝒜.output h).stmt (𝒜.output h).proof
        (F.queries (𝒜.output h).stmt) ∧
      (𝒜.append (F.model.expansion F.queries) (queryBudget state d sh q)).log h
        (tq + queryBudget state d sh q) ∉
        F.model.extracts rel E (𝒜.output h).stmt] ≤
      knowledgeErrorROM F.k (tq + queryBudget state d sh q)
        F.model.senc.digestsPerInput
        (Merges.none SwitchFlatSchedule.term).nJ κ := by
  exact knowledge_rom_of_rbr state d sh q check F hq rel E St ε hrbr hκ
    (queriesAtMost state d sh q check F) 𝒜

end GordieHowe.Folding.SwitchVariableFlatCompiler
