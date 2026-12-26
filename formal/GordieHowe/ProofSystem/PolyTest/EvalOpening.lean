-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.PolyTest.EvalHonest
public import GordieHowe.ProofSystem.FieldProof.OpeningTest
public import GordieHowe.Model.IOP.PartCharges

@[expose] public section

/-!
# The evaluation test as an opening test

A setup of the evaluation test (`PolyTest.Eval.Setup`) as an opening test
(`FieldProof.OpeningTest`, `Setup.toOpening`): its prefix cells and commit-and-prove system. Its
soundness (`Setup.toSound`): the commit error, the proof-phase errors and soundness on the prefix
condition, with the commit rounds charged the commit error and the proof phase charged
(`proofCharges`, `Setup.bounds_error`) `2 / |K|` at `(γ, α)`, `1 / |K|` at `ρ`, `2 / |Ch₁|` at the
first round, `2 / |K|` at the later rounds, and the column error. At hiding data
`Hd`, its simulator (`Setup.toSim`) and honest prover (`Setup.toHonest`). The commit phase draws
one challenge (`Setup.card_commitIdx_toOpening`).
-/

namespace GordieHowe.PolyTest.Eval

open IOP IOP.ProtocolSpec IOP.PartCharges HashCircuit.Skip
open scoped NNReal

section Charges

variable (K Ch₁ : Type) [Fintype K] [Fintype Ch₁]

/-- **The charges of the sumcheck rounds**: none for no round, else `2 / |Ch₁|` at the first and
`2 / |K|` at each later one. -/
noncomputable def roundsCharges : ℕ → List ℝ≥0
  | 0 => []
  | ν + 1 => 2 / Fintype.card Ch₁ :: List.replicate ν (2 / Fintype.card K)

/-- **The charges of the proof phase** with `ν` rounds and column error `col`: `2 / |K|` at
`(γ, α)`, `1 / |K|` at `ρ`, the rounds' (`roundsCharges`), and `col` at the column query. -/
noncomputable def proofCharges (ν : ℕ) (col : ℝ≥0) : PartCharges ℝ≥0 :=
  diag (2 / Fintype.card K :: 1 / Fintype.card K :: (roundsCharges K Ch₁ ν ++ [col]))

/-- No challenge without rounds. -/
instance isEmpty_evalRounds_zero : IsEmpty (evalRounds K Ch₁ 0).ChallengeIdx :=
  ⟨fun i => i.1.elim0⟩

/-- **The errors of the sumcheck rounds are within their charges.** -/
theorem bounds_roundError : ∀ ν, (diag (roundsCharges K Ch₁ ν)).Bounds (roundError K Ch₁ ν)
  | 0 => bounds_none _
  | ν + 1 =>
    (bounds_none (fun _ : (one .P_to_V (K × K)).ChallengeIdx => (0 : ℝ≥0))).append
      ((bounds_verifier Ch₁ (2 / Fintype.card Ch₁)).append
        (bounds_const (altIndex (K × K) K ν) (2 / Fintype.card K)))

end Charges

section Setup

variable {K : Type} [Field K] [Fintype K] {N R nL : ℕ} {C : RSCode K N}
  {P : Ligero.Tableau.Parameters (R := R) (nQ := 0) C}
  {ι Q Lin : Type} {products : Ligero.Routing.ProductLayout ι Q} {np : ℕ} {Ch₁ : Type}
  [Fintype Ch₁]

/-- **The errors of the proof phase are within its charges** (`proofCharges` at the setup's
rounds and column error). -/
theorem Setup.bounds_error (S : Setup C P products Lin nL np Ch₁) :
    (proofCharges K Ch₁ S.ν S.columnError).Bounds S.error :=
  ((bounds_verifier _ (Commit.testError K)).append
      ((bounds_none (fun _ : (one .P_to_V K).ChallengeIdx => (0 : ℝ≥0))).append
        (bounds_verifier K (1 / Fintype.card K)))).append
    ((bounds_roundError K Ch₁ S.ν).append
      ((bounds_none (fun _ : (one .P_to_V (EvalResponse K C.k)).ChallengeIdx => (0 : ℝ≥0))).append
        (bounds_verifier _ S.columnError)))

/-- **The column query** of the proof phase: its last challenge, the evaluation test's column
point (`lib/gordiehowe/domain.h:758-763`). -/
def Setup.columnIdx (S : Setup C P products Lin nL np Ch₁) :
    (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).ChallengeIdx :=
  ChallengeIdx.inr (ChallengeIdx.inr (ChallengeIdx.inr ((verifierIndex _).symm ())))

/-- **The column query is the proof phase's last round.** -/
theorem Setup.columnIdx_last (S : Setup C P products Lin nL np Ch₁) :
    (S.columnIdx.1 : ℕ) + 1 = proofLength S.ν := by
  simp only [Setup.columnIdx, ChallengeIdx.val_inr, Fin.val_natAdd, proofLength]
  rfl

/-- **The column query follows a prover round**: the response `E` (`Tail`). -/
theorem Setup.columnIdx_afterProver (S : Setup C P products Lin nL np Ch₁) :
    (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).AfterProver S.columnIdx.1 :=
  AfterProver.natAdd (AfterProver.natAdd (AfterProver.natAdd_zero ⟨Nat.one_pos, rfl⟩ rfl))

/-- **The errors of the proof phase with the column query apart** (`PartCharges.BoundsAt`): the
head's and the rounds' within `proofCharges` without the column error, and the column error at
the column query (`Setup.bounds_error` is this with the column charged,
`PartCharges.BoundsAt.bounds`). -/
theorem Setup.boundsAt_error (S : Setup C P products Lin nL np Ch₁) :
    (diag ((2 : ℝ≥0) / Fintype.card K :: (1 : ℝ≥0) / Fintype.card K ::
      roundsCharges K Ch₁ S.ν)).BoundsAt S.columnIdx S.columnError S.error :=
  BoundsAt.of_eq (by
    simp only [PartCharges.diag, PartCharges.append, List.append_nil, List.nil_append,
      List.cons_append]
    rfl)
    (BoundsAt.append_left ((bounds_verifier _ (Commit.testError K)).append
      ((bounds_none (fun _ : (one .P_to_V K).ChallengeIdx => (0 : ℝ≥0))).append
        (bounds_verifier K (1 / Fintype.card K))))
      (BoundsAt.append_left (bounds_roundError K Ch₁ S.ν)
        (BoundsAt.append_left
          (bounds_none (fun _ : (one .P_to_V (EvalResponse K C.k)).ChallengeIdx => (0 : ℝ≥0)))
          (boundsAt_subsingleton (e := fun _ => S.columnError) _ le_rfl))))

end Setup

end GordieHowe.PolyTest.Eval

namespace GordieHowe.PolyTest.Eval.Setup

open IOP IOP.ProtocolSpec
open scoped NNReal

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {N R nL : ℕ} {C : RSCode K N}
  {P : Ligero.Tableau.Parameters (R := R) (nQ := 0) C}
  {ι Q Lin : Type} [Fintype ι] [Fintype Q] [Fintype Lin]
  {products : Ligero.Routing.ProductLayout ι Q} {np : ℕ} {Ch₁ : Type} [Fintype Ch₁]
  [Inhabited Ch₁] [DecidableEq Ch₁] {Ctx : Type}
  (S : Setup C P products Lin nL np Ch₁) (rows : Ctx → Lin → AffineForm K ι)

/-- **The evaluation test as an opening test** for the rows `rows`: its prefix cells and
commit-and-prove system. -/
def toOpening : FieldProof.OpeningTest K ι products Lin np Ctx rows where
  pre := S.pre
  commitProve := S.commitProve rows

/-- **The commit phase of the evaluation test draws one challenge**, the batching challenge
(`Commit.commitIdx_eq`). -/
theorem card_commitIdx_toOpening :
    Fintype.card (S.toOpening rows).commitProve.commitRounds.ChallengeIdx = 1 :=
  Fintype.card_eq_one_iff.mpr ⟨_, Commit.commitIdx_eq⟩

/-- **The soundness of the evaluation test as an opening test** (`Setup.sound`): the commit rounds
charged the commit error, the proof phase charged `proofCharges` at its rounds and column error
(`Setup.bounds_error`). -/
noncomputable def toSound : (S.toOpening rows).Sound where
  commitError := S.commitError
  error := S.error
  sound := S.sound rows
  commitCharges := .diag [S.commitError]
  commitBounds :=
    { max_le := fun _ => ⟨_, List.mem_singleton_self _, le_rfl⟩
      sum_le := by
        simp [PartCharges.diag, Finset.sum_const, Finset.card_univ,
          S.card_commitIdx_toOpening rows] }
  charges := proofCharges K Ch₁ S.ν S.columnError
  bounds := S.bounds_error

/-- **The simulator of the evaluation test** at the hiding data `Hd` (`Setup.honestSim`).

Running time: one call of `simulate` (`Setup.honestSim`'s docstring). This running time is
argued here, not proved in Lean. -/
def toSim (Hd : S.Hiding) : (S.toOpening rows).commitProve.Sim :=
  honestSim Hd rows

/-- **The honest prover of the evaluation test** at the hiding data `Hd` (`Setup.honest`),
simulated by `toSim`. -/
noncomputable def toHonest (Hd : S.Hiding) :
    (S.toOpening rows).commitProve.Honest (S.toSim rows Hd) :=
  honest Hd rows

end GordieHowe.PolyTest.Eval.Setup
