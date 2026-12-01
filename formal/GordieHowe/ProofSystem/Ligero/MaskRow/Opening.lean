-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Ligero.MaskRow.Masked
public import GordieHowe.ProofSystem.FieldProof.OpeningTest

@[expose] public section

/-!
# Ligero with the prefix-row test as an opening test

A setup of Ligero with the prefix-row test (`Ligero.MaskRow.Setup`, either masking) as an opening
test (`FieldProof.OpeningTest`, `Setup.toOpening`): its prefix cells and commit-and-prove system.
Its soundness (`Setup.toSound`): the commit error, the proof-phase errors and soundness on the
prefix condition, with the commit rounds charged the commit bound and the proof phase the test
bound and the column bound with, when the prefix is nonempty, the joint subfield term
`(k − 1)_t / (N)_t` (`Setup.bounds_commitError`, `Setup.bounds_error`). At hiding data `Hd`, its
simulator (`Setup.toSim`) and honest prover (`Setup.toHonest`). The commit phase draws one
challenge (`Setup.card_commitIdx_toOpening`).
-/

namespace GordieHowe.Ligero.MaskRow.Setup

open IOP
open scoped NNReal

variable {K ι Q Lin : Type} [Field K] [Fintype K] [DecidableEq K] [Fintype ι] [Fintype Q]
  [Fintype Lin] {N R nQ nL np : ℕ} {C : GordieHowe.RSCode K N}
  {P : Tableau.Parameters (R := R) (nQ := nQ) C} {products : Routing.ProductLayout ι Q}
  {Ctx : Type} (S : Setup C P products Lin nL np) (rows : Ctx → Lin → AffineForm K ι)

/-- **The setup as an opening test** for the rows `rows`: its prefix cells and commit-and-prove
system. -/
def toOpening : FieldProof.OpeningTest K ι products Lin np Ctx rows where
  pre := S.pre
  commitProve := S.commitProve rows

variable {rows} in
/-- **The commit error is within the commit bound**: one commit challenge
(`Setup.card_commitIdx`) at the setup's commit error (`Setup.commitError_eq`). -/
theorem bounds_commitError :
    (PartCharges.diag [S.bounds.commit]).Bounds
      fun _ : (S.commitProve rows).commitRounds.ChallengeIdx => S.commitError where
  max_le _ := ⟨_, List.mem_singleton_self _, S.commitError_eq.le⟩
  sum_le := by
    simp [PartCharges.diag, Finset.sum_const, Finset.card_univ, S.card_commitIdx,
      S.commitError_eq]

variable {rows} in
/-- **The proof-phase errors are within the test bound and the column bound** with, when the
prefix is nonempty, the joint subfield term (`Setup.error_le_of`, `Setup.error_sum`). -/
theorem bounds_error :
    (PartCharges.diag [S.bounds.test,
      S.bounds.column + if np = 0 then 0 else SubfieldTest.jointSubfieldError C.k N S.t]).Bounds
      (S.error rows) where
  max_le j := by
    refine ⟨max S.bounds.test (S.bounds.column +
      if np = 0 then 0 else SubfieldTest.jointSubfieldError C.k N S.t), ?_,
      S.error_le_of (le_max_left _ _) (le_max_right _ _) j⟩
    rcases max_choice S.bounds.test (S.bounds.column +
      if np = 0 then 0 else SubfieldTest.jointSubfieldError C.k N S.t) with h | h <;>
      simp [h, PartCharges.diag]
  sum_le := by
    rw [S.error_sum]
    simp [PartCharges.diag, add_assoc]

/-- **The soundness of the setup as an opening test** (`Setup.sound`): the commit rounds charged
the commit bound, the proof phase charged the test bound and the column bound with, when the
prefix is nonempty, the joint subfield term `(k − 1)_t / (N)_t`. -/
noncomputable def toSound : (S.toOpening rows).Sound where
  commitError := S.commitError
  error := S.error rows
  sound := S.sound rows
  commitCharges := .diag [S.bounds.commit]
  commitBounds := S.bounds_commitError
  charges := .diag [S.bounds.test,
    S.bounds.column + if np = 0 then 0 else SubfieldTest.jointSubfieldError C.k N S.t]
  bounds := S.bounds_error

/-- **The proof-phase errors of the setup's soundness sum** to the test and column bounds and,
when the prefix is nonempty, the joint subfield term (`Setup.error_sum`). -/
theorem errorSum_toSound :
    (S.toSound rows).errorSum = S.bounds.test + S.bounds.column +
      if np = 0 then 0 else SubfieldTest.jointSubfieldError C.k N S.t :=
  S.error_sum

/-- **The commit phase of the setup as an opening test draws one challenge**
(`Setup.card_commitIdx`). -/
theorem card_commitIdx_toOpening :
    Fintype.card (S.toOpening rows).commitProve.commitRounds.ChallengeIdx = 1 :=
  S.card_commitIdx

/-- **The simulator of the setup** at the hiding data `Hd` (`Setup.sim`).

Running time: one run of the masking's simulator (`Setup.sim`'s docstring). This running time is
argued here, not proved in Lean. -/
def toSim (Hd : S.Hiding) : (S.toOpening rows).commitProve.Sim :=
  S.sim rows Hd

/-- **The honest prover of the setup** at the hiding data `Hd` (`Setup.honest`), simulated by
`toSim`. -/
noncomputable def toHonest (Hd : S.Hiding) :
    (S.toOpening rows).commitProve.Honest (S.toSim rows Hd) :=
  S.honest rows Hd

variable {S rows} in
/-- **The admissible cells of the setup's honest prover** at the hiding data `Hd`
(`Setup.admissible_honest`). -/
theorem admissible_toHonest {Hd : S.Hiding} {x : ι → K} (h : S.Admissible Hd x) :
    (S.toHonest rows Hd).Admissible x :=
  (S.admissible_honest rows Hd x).mpr h

end GordieHowe.Ligero.MaskRow.Setup

/-! ### The parameters of a setup -/

namespace GordieHowe.Ligero.MaskRow.Setup

variable {K ι Q Lin : Type} [Field K] {N₀ R₀ nQ₀ nL₀ np₀ : ℕ} {C₀ : GordieHowe.RSCode K N₀}
  {P₀ : Tableau.Parameters (R := R₀) (nQ := nQ₀) C₀} {products₀ : Routing.ProductLayout ι Q}

/-- The code length of the setup. -/
abbrev N (_ : Setup C₀ P₀ products₀ Lin nL₀ np₀) : ℕ := N₀

/-- The data rows of the setup's tableau. -/
abbrev R (_ : Setup C₀ P₀ products₀ Lin nL₀ np₀) : ℕ := R₀

/-- The quadratic groups of the setup's tableau. -/
abbrev nQ (_ : Setup C₀ P₀ products₀ Lin nL₀ np₀) : ℕ := nQ₀

/-- The prepared linear rows of the setup. -/
abbrev nLr (_ : Setup C₀ P₀ products₀ Lin nL₀ np₀) : ℕ := nL₀

/-- The code of the setup. -/
abbrev code (_ : Setup C₀ P₀ products₀ Lin nL₀ np₀) : GordieHowe.RSCode K N₀ := C₀

end GordieHowe.Ligero.MaskRow.Setup
