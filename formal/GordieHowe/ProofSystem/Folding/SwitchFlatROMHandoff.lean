-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatCausalEvents
public import GordieHowe.SPBCS.KnowledgeROM

@[expose] public section

/-!
# Concrete ROM handoff for the flat switch compiler

The physical verifier, public relation, causal extractor and prefix state
are all fixed here. The remaining algebraic obligation is the local count
for each challenge, on the previously committed full tables.
-/

namespace GordieHowe.Folding.SwitchFlatROMHandoff

open GordieHowe.IOP GordieHowe.SPBCS GordieHowe.QROM
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule
open GordieHowe.Folding.SwitchFlatCausalEvents
open scoped NNReal

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (hpos : 0 < d)

abbrev P := spec state d sh
noncomputable abbrev Model := SwitchFlatRecursive.physicalModel state d sh hpos

variable (F : Setting (Model state d sh hpos) (Merges.none term) 32)

/-- The stock ROM knowledge theorem for the actual flat physical verifier.
The stated count premise is exactly the per-prefix algebraic bound still
needed to finish the adaptive bad-event analysis. -/
theorem knowledge_rom_of_local_counts
    (ε : ChIdx (fun _ : PUnit => P state d sh) term → ℝ≥0)
    (hcount : ∀ (i : (P state d sh).ChallengeIdx)
      (tr : (P state d sh).Transcript i.1.castSucc),
      Pr[ch ← (P state d sh).Challenge i :
        localEvent state d sh i PUnit.unit tr ch] ≤
        ε ⟨.here PUnit.unit, i⟩)
    {κ : ℝ≥0} (hκ : ∀ c, ε c ≤ κ)
    {kq : ℕ} (hkq : F.model.QueriesAtMost F.queries kq)
    {tq : ℕ}
    (𝒜 : ROM.Alg (Query F.k F.kN F.kS F.L) (Out F.k F.e)
      (Claim PUnit F.model.NIProof) tq) :
    Pr[h ← (Query F.k F.kN F.kS F.L → Out F.k F.e) :
      F.model.Accepts h (𝒜.output h).stmt (𝒜.output h).proof
        (F.queries (𝒜.output h).stmt) ∧
      (𝒜.append (F.model.expansion F.queries) kq).log h (tq + kq) ∉
        F.model.extracts (SwitchFlatCausal.publicRel state)
          (SwitchFlatCausal.extractor state d sh) (𝒜.output h).stmt] ≤
      knowledgeErrorROM F.k (tq + kq) F.model.senc.digestsPerInput
        (Merges.none term).nJ κ := by
  letI := SwitchFlatReaders.challengeFintype state d sh
  letI := SwitchFlatReaders.challengeDecEq state d sh
  letI : ∀ (_ : PUnit) (i : (P state d sh).ChallengeIdx),
      Nonempty ((P state d sh).Challenge i) :=
    fun _ i => SwitchFlatCompiler.challengeNonempty state d sh i
  exact F.model.knowledge_of_causalRBR_rom_joint
    (SwitchFlatCausal.publicRel state)
    (SwitchFlatCausal.extractor state d sh)
    (SwitchFlatCausalEvents.stateFn state d sh)
    F.queries
    (causalRBR_of_local_counts state d sh hpos ε hcount)
    hκ hkq 𝒜

end GordieHowe.Folding.SwitchFlatROMHandoff
