-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.PolyTest.Commit
public import GordieHowe.ProofSystem.Ligero.TwoStageTest
public import GordieHowe.ProofSystem.Ligero.AgreementThreshold
public import GordieHowe.Model.IOP.DropMessage
public import GordieHowe.ProofSystem.PolyTest.Fold
public import GordieHowe.ProofSystem.Zerocheck.AltRounds
public import GordieHowe.ProofSystem.Zerocheck.ZeroExtend
public import GordieHowe.Foundations.ToMathlib.FinsetCardCast
public import GordieHowe.Model.IOP.TranscriptEventReduction
public import GordieHowe.Model.IOP.ClaimReductionSeq

@[expose] public section

/-!
# The polynomial opening test with an evaluation sumcheck (mode Eval)

A commit-and-prove system (`FieldProof.CommitProve`) for affine rows on cells placed in a
Reed–Solomon tableau with zero product groups, whose proof phase checks the constraints by a
sumcheck over the witness positions.

* **The commit phase** (`PolyTest.Commit`): the rows `f*` and the data rows, the batching
  challenge `B` and the response `H1`; the agreement set `U` and the cells extracted from it.
* **The rows**: the data rows are the mask rows `R`, `R′` and the witness rows
  (`Setup.witRows`).
* **The cube**: the witness positions of a row, in increasing order (`cubePos`), are the
  positions `m < κ` of a cube of `ν` variables (`κ ≤ 2^ν`), high bit bound first
  (`PolyTest.Fold`); tables are zero from `κ` to `2^ν`.
* **The proof phase** (`proofSpec`), the head `[(γ, α), σ, ρ]` with `γ` one scalar per witness
  row, the `ν` sumcheck rounds (`evalRounds`: the coefficients `(c_0, c_2)` of the round
  polynomial and the challenge `r_j`, the first challenge in `Ch₁`), and the tail `[E, columns]`.
* **The summand** `Σ_q W_q · T_q` over the tableau rows `q`: the weight of row `q` at position `m`
  is `[q = R] + [q = R′] popcount(m) + γ_q + ρ c_q[m]` (`weights`), `γ_q` the witness row's
  scalar on the whole cube (`rowGamma`, zero on the other rows), `c_q` the `α`-batched constraint
  coefficients (`cWeight`); the claim before round 1 is `ρ τ + σ`.
* **The verdict** (`Setup.verdict`): the last running claim is `⟨eq(r, ·), E[cube]⟩`, and at every
  queried column the `H1` check, the `E` check
  `E(x_j) = R_j + Λ(r) R′_j + Σ_q (γ_q + ρ c̃_q(r)) T_q,j` and the prefix-row test.

**Soundness** (`Setup.sound`): the commit error (`Commit.commitError`), `2/|K|` at `(γ, α)`,
`1/|K|` at `ρ`, `2/|Ch₁|` at `r_1`, `2/|K|` at `r_2, …, r_ν`, and the column error at the query.
The events split by a case the commit phase fixes (`Setup.Far`): the rows near the code on `U`
(the evaluation argument: the constraint, `ρ` and round events of the decoded rows), or far from
it (the proximity argument: one nonzero combination `Setup.normalTable` of the weight tables,
whose extension each challenge can make vanish at one value only).
-/

namespace GordieHowe.PolyTest.Eval

open IOP Polynomial ProtocolSpec GKR.Schedule HashCircuit.Skip
open RSCode.BerlekampWelch (evalCoeffs ofCoeffs)
open Commit (Rows Column commitSpec CommitRounds batchIdx TestChallenge batchOf h1Of)
open scoped NNReal

/-! ### The rounds -/

section Spec

variable (K Ch₁ : Type)

/-- **The sumcheck rounds**: `ν` rounds, each the coefficients `(c_0, c_2)` of the round
polynomial followed by a challenge, the first challenge in `Ch₁` and the others in `K`. -/
def evalRounds : (ν : ℕ) → ProtocolSpec (roundLength ν)
  | 0 => empty
  | ν + 1 => one .P_to_V (K × K) ++ (one .V_to_P Ch₁ ++ alt (K × K) K ν)

/-- **The head of the proof phase**: the challenge `(γ, α)`, the sum `σ` of the weighted cube
values, and the challenge `ρ`. -/
abbrev Head (nW nL : ℕ) : ProtocolSpec (1 + (1 + 1)) :=
  one .V_to_P (TestChallenge K nW nL) ++ (one .P_to_V K ++ one .V_to_P K)

/-- **The response after the rounds**: `E`, its values at the `k` message nodes. -/
abbrev EvalResponse (k : ℕ) : Type := Fin k → K

/-- **The tail of the proof phase**: the response `E` and the column query. -/
abbrev Tail (N k t : ℕ) : ProtocolSpec (1 + 1) :=
  one .P_to_V (EvalResponse K k) ++ one .V_to_P (Ligero.Tableau.Query N t)

/-- **The number of moves of the proof phase** with `ν` sumcheck rounds: the head's three, the
rounds', the tail's two. -/
abbrev proofLength (ν : ℕ) : ℕ := (1 + (1 + 1)) + (roundLength ν + (1 + 1))

/-- **The proof phase**: the head, the `ν` sumcheck rounds, the tail. -/
abbrev proofSpec (N nW nL k t ν : ℕ) : ProtocolSpec (proofLength ν) :=
  Head K nW nL ++ (evalRounds K Ch₁ ν ++ Tail K N k t)

/-- The full transcript of the proof phase. -/
abbrev Full (N nW nL k t ν : ℕ) : Type :=
  (proofSpec K Ch₁ N nW nL k t ν).Transcript (Fin.last (proofLength ν))

/-- The rounds' challenge types are finite. -/
instance evalRounds_fintype [Fintype K] [Fintype Ch₁] :
    (ν : ℕ) → ∀ i : (evalRounds K Ch₁ ν).ChallengeIdx, Fintype ((evalRounds K Ch₁ ν).Challenge i)
  | 0 => empty_fintype
  | ν + 1 => appendFintype one_fintype (appendFintype one_fintype (alt_fintype _ _ ν))

/-- The rounds' challenge types have decidable equality. -/
instance evalRounds_decidableEq [DecidableEq K] [DecidableEq Ch₁] :
    (ν : ℕ) → ∀ i : (evalRounds K Ch₁ ν).ChallengeIdx,
      DecidableEq ((evalRounds K Ch₁ ν).Challenge i)
  | 0 => empty_decidableEq
  | ν + 1 =>
    @ProtocolSpec.append_challenge_decidableEq _ _ (one .P_to_V (K × K))
      (one .V_to_P Ch₁ ++ alt (K × K) K ν) one_decidableEq
      (@ProtocolSpec.append_challenge_decidableEq _ _ (one .V_to_P Ch₁) (alt (K × K) K ν)
        one_decidableEq (alt_decidableEq _ _ ν))

/-- The rounds' challenge types are nonempty. -/
instance evalRounds_nonempty [Nonempty K] [Nonempty Ch₁] :
    (ν : ℕ) → ∀ i : (evalRounds K Ch₁ ν).ChallengeIdx,
      Nonempty ((evalRounds K Ch₁ ν).Challenge i)
  | 0 => empty_nonempty
  | _ + 1 => ProtocolSpec.append_challenge_nonempty

/-- The rounds' default challenges. -/
instance evalRounds_challengeInhabited [Zero K] [Inhabited Ch₁] :
    (ν : ℕ) → ∀ i : (evalRounds K Ch₁ ν).ChallengeIdx,
      Inhabited ((evalRounds K Ch₁ ν).Challenge i)
  | 0 => empty_inhabited
  | _ + 1 => ProtocolSpec.append_challenge_inhabited

/-- The rounds' entries are inhabited. -/
instance evalRounds_inhabited [Inhabited K] [Inhabited Ch₁] :
    (ν : ℕ) → ∀ i, Inhabited ((evalRounds K Ch₁ ν).Type i)
  | 0 => fun i => i.elim0
  | ν + 1 => appendInhabited one_inhabited (appendInhabited one_inhabited (alt_inhabited _ _ ν))

variable (N nW nL k t ν : ℕ)

/-- The proof phase's challenge types are finite. -/
instance proofSpec_fintype [Fintype K] [Fintype Ch₁] :
    ∀ i : (proofSpec K Ch₁ N nW nL k t ν).ChallengeIdx,
      Fintype ((proofSpec K Ch₁ N nW nL k t ν).Challenge i) :=
  letI := Ligero.Tableau.Query.fintype N t
  appendFintype (appendFintype one_fintype (appendFintype one_fintype one_fintype))
    (appendFintype (evalRounds_fintype K Ch₁ ν) (appendFintype one_fintype one_fintype))

/-- The proof phase's challenge types have decidable equality. -/
instance proofSpec_decidableEq [DecidableEq K] [DecidableEq Ch₁] :
    ∀ i : (proofSpec K Ch₁ N nW nL k t ν).ChallengeIdx,
      DecidableEq ((proofSpec K Ch₁ N nW nL k t ν).Challenge i) :=
  @ProtocolSpec.append_challenge_decidableEq _ _ _ _
    (@ProtocolSpec.append_challenge_decidableEq _ _ _ _ one_decidableEq
      (@ProtocolSpec.append_challenge_decidableEq _ _ _ _ one_decidableEq one_decidableEq))
    (@ProtocolSpec.append_challenge_decidableEq _ _ _ _ (evalRounds_decidableEq K Ch₁ ν)
      (@ProtocolSpec.append_challenge_decidableEq _ _ _ _ one_decidableEq one_decidableEq))

/-- **The proof phase's default challenges** when `t ≤ N`: the first `t` columns as the query
(`Fin.castLEEmb`), `0` and `Ch₁`'s default elsewhere. -/
@[reducible] def proofSpecInhabited [Zero K] [Inhabited Ch₁] (h : t ≤ N) :
    ∀ i : (proofSpec K Ch₁ N nW nL k t ν).ChallengeIdx,
      Inhabited ((proofSpec K Ch₁ N nW nL k t ν).Challenge i) :=
  letI : Inhabited (Ligero.Tableau.Query N t) := ⟨Fin.castLEEmb h⟩
  @ProtocolSpec.append_challenge_inhabited _ _ _ _
    (@ProtocolSpec.append_challenge_inhabited _ _ _ _ inferInstance
      (@ProtocolSpec.append_challenge_inhabited _ _ _ _ one_P_to_V_inhabited
        inferInstance))
    (@ProtocolSpec.append_challenge_inhabited _ _ _ _ (evalRounds_challengeInhabited K Ch₁ ν)
      (@ProtocolSpec.append_challenge_inhabited _ _ _ _ one_P_to_V_inhabited
        inferInstance))

/-! ### Challenge positions -/

/-- The challenge of sumcheck round `j`. -/
def evalChallenge : (ν : ℕ) → Fin ν → (evalRounds K Ch₁ ν).ChallengeIdx
  | 0, j => j.elim0
  | ν + 1, j => Fin.cases
      (ProtocolSpec.ChallengeIdx.inr (ProtocolSpec.ChallengeIdx.inl ⟨0, rfl⟩))
      (fun i => ProtocolSpec.ChallengeIdx.inr (ProtocolSpec.ChallengeIdx.inr
        (altChallenge (K × K) K ν i))) j

/-- The move of `(γ, α)`. -/
def idxTest : (proofSpec K Ch₁ N nW nL k t ν).ChallengeIdx :=
  ChallengeIdx.inl (ChallengeIdx.inl ⟨0, rfl⟩)

/-- The move of `ρ`. -/
def idxRho : (proofSpec K Ch₁ N nW nL k t ν).ChallengeIdx :=
  ChallengeIdx.inl (ChallengeIdx.inr (ChallengeIdx.inr ⟨0, rfl⟩))

/-- The move of `r_j`. -/
def idxRound (j : Fin ν) : (proofSpec K Ch₁ N nW nL k t ν).ChallengeIdx :=
  ChallengeIdx.inr (ChallengeIdx.inl (evalChallenge K Ch₁ ν j))

/-- The move of the column query. -/
def idxQuery : (proofSpec K Ch₁ N nW nL k t ν).ChallengeIdx :=
  ChallengeIdx.inr (ChallengeIdx.inr (ChallengeIdx.inr ⟨0, rfl⟩))

/-- The proof phase draws the column query. -/
instance : Nonempty (proofSpec K Ch₁ N nW nL k t ν).ChallengeIdx :=
  ⟨idxQuery K Ch₁ N nW nL k t ν⟩

end Spec

/-! ### Reading a full transcript -/

section Read

variable {K Ch₁ : Type} {N nW nL k t ν : ℕ}

/-- **The round messages and challenges** of the sumcheck rounds, the first challenge read in `K`
through `val`. -/
def evalValues (val : Ch₁ → K) :
    (ν : ℕ) → (evalRounds K Ch₁ ν).Transcript (Fin.last (roundLength ν)) → Fin ν → (K × K) × K
  | 0, _ => Fin.elim0
  | ν + 1, tr => Fin.cases (oneValue tr.left, val (oneValue tr.right.left))
      (altValues (K × K) K ν tr.right.right)

/-- The challenge `(γ, α)`. -/
def testOf (tr : Full K Ch₁ N nW nL k t ν) : TestChallenge K nW nL := oneValue tr.left.left

/-- The sum `σ`. -/
def sigmaOf (tr : Full K Ch₁ N nW nL k t ν) : K := oneValue tr.left.right.left

/-- The challenge `ρ`. -/
def rhoOf (tr : Full K Ch₁ N nW nL k t ν) : K := oneValue tr.left.right.right

/-- The round messages `(c_0, c_2)`. -/
def msgsOf (val : Ch₁ → K) (tr : Full K Ch₁ N nW nL k t ν) : Fin ν → K × K :=
  fun j => (evalValues val ν tr.right.left j).1

/-- The round challenges `r`, the first read in `K` through `val`. -/
def pointOf (val : Ch₁ → K) (tr : Full K Ch₁ N nW nL k t ν) : Fin ν → K :=
  fun j => (evalValues val ν tr.right.left j).2

/-- The response `E`. -/
def responseOf (tr : Full K Ch₁ N nW nL k t ν) : EvalResponse K k := oneValue tr.right.right.left

/-- The column query. -/
def queryOf (tr : Full K Ch₁ N nW nL k t ν) : Ligero.Tableau.Query N t :=
  oneValue tr.right.right.right

/-- The column query of a challenge vector. -/
def chQuery (ch : (proofSpec K Ch₁ N nW nL k t ν).Challenges) : Ligero.Tableau.Query N t :=
  ch.right.right.right ⟨0, rfl⟩

end Read

/-! ### Positions and reading lemmas -/

section Positions

variable {K Ch₁ : Type} {N nW nL k t : ℕ}

/-- A challenge round of a one-move protocol is its only move. -/
theorem oneIdx_eq {M : Type} (a : (one .V_to_P M).ChallengeIdx) : a = ⟨0, rfl⟩ :=
  Subtype.ext (Subsingleton.elim _ _)

/-- A one-message prover protocol draws no challenge. -/
theorem oneProver_elim {M : Type} (a : (one .P_to_V M).ChallengeIdx) : False :=
  absurd a.2 (by simp [one])

/-- The challenge of round `j` sits at position `2j + 1` of the rounds. -/
theorem evalChallenge_val : ∀ (ν : ℕ) (j : Fin ν), (evalChallenge K Ch₁ ν j).1.val = 2 * j.val + 1
  | 0, j => j.elim0
  | ν + 1, j => by
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · change 1 + (1 + (altChallenge (K × K) K ν i).1.val) = 2 * (i.val + 1) + 1
      rw [altChallenge_val]
      omega

/-- Every challenge of the rounds is a round's challenge. -/
theorem exists_evalChallenge_eq : ∀ (ν : ℕ) (b : (evalRounds K Ch₁ ν).ChallengeIdx),
    ∃ j, evalChallenge K Ch₁ ν j = b
  | 0, b => b.1.elim0
  | ν + 1, b => by
    rcases ChallengeIdx.inl_or_inr b with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact (oneProver_elim a).elim
    rcases ChallengeIdx.inl_or_inr b with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨0, by rw [oneIdx_eq a]; rfl⟩
    · refine ⟨(altIndex (K × K) K ν b).succ, ?_⟩
      change ChallengeIdx.inr (ChallengeIdx.inr (altChallenge (K × K) K ν _)) = _
      congr 2
      exact (altIndex (K × K) K ν).injective (altIndex_altChallenge _ _ _ _)

variable (K Ch₁ N nW nL k t) in
/-- **Every challenge of the proof phase** is `(γ, α)`, `ρ`, a round's challenge or the query. -/
theorem challengeIdx_cases {ν : ℕ} (i : (proofSpec K Ch₁ N nW nL k t ν).ChallengeIdx) :
    i = idxTest K Ch₁ N nW nL k t ν ∨ i = idxRho K Ch₁ N nW nL k t ν ∨
      (∃ j, i = idxRound K Ch₁ N nW nL k t ν j) ∨ i = idxQuery K Ch₁ N nW nL k t ν := by
  rcases ChallengeIdx.inl_or_inr i with ⟨a, rfl⟩ | ⟨b, rfl⟩
  · rcases ChallengeIdx.inl_or_inr a with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact .inl (by rw [oneIdx_eq a]; rfl)
    rcases ChallengeIdx.inl_or_inr a with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact (oneProver_elim a).elim
    · exact .inr (.inl (by rw [oneIdx_eq a]; rfl))
  rcases ChallengeIdx.inl_or_inr b with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · obtain ⟨j, rfl⟩ := exists_evalChallenge_eq ν b
    exact .inr (.inr (.inl ⟨j, rfl⟩))
  rcases ChallengeIdx.inl_or_inr b with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact (oneProver_elim a).elim
  · exact .inr (.inr (.inr (by rw [oneIdx_eq a]; rfl)))

variable {ν : ℕ}

variable (K Ch₁ N nW nL k t ν) in
/-- The challenge `(γ, α)` is move `0`. -/
theorem idxTest_val : (idxTest K Ch₁ N nW nL k t ν).1.val = 0 := rfl

variable (K Ch₁ N nW nL k t ν) in
/-- The challenge `ρ` is move `2`. -/
theorem idxRho_val : (idxRho K Ch₁ N nW nL k t ν).1.val = 2 := rfl

variable (K Ch₁ N nW nL k t ν) in
/-- The challenge of round `j` is move `3 + 2j + 1`. -/
theorem idxRound_val (j : Fin ν) :
    (idxRound K Ch₁ N nW nL k t ν j).1.val = 3 + (2 * j.val + 1) := by
  change 3 + (evalChallenge K Ch₁ ν j).1.val = _
  rw [evalChallenge_val]

variable (K Ch₁ N nW nL k t ν) in
/-- The column query is the last move. -/
theorem idxQuery_val : (idxQuery K Ch₁ N nW nL k t ν).1.val = 3 + (roundLength ν + 1) := rfl

variable (K Ch₁ N nW nL k t ν) in
/-- The challenge type of `(γ, α)`. -/
theorem idxTest_type :
    (proofSpec K Ch₁ N nW nL k t ν).Challenge (idxTest K Ch₁ N nW nL k t ν) =
      TestChallenge K nW nL :=
  (append_Challenge_inl _).trans (append_Challenge_inl _)

variable (K Ch₁ N nW nL k t ν) in
/-- The challenge type of `ρ`. -/
theorem idxRho_type : (proofSpec K Ch₁ N nW nL k t ν).Challenge (idxRho K Ch₁ N nW nL k t ν) = K :=
  (append_Challenge_inl _).trans ((append_Challenge_inr _).trans (append_Challenge_inr _))

variable (K Ch₁ N nW nL k t ν) in
/-- The challenge type of the column query. -/
theorem idxQuery_type :
    (proofSpec K Ch₁ N nW nL k t ν).Challenge (idxQuery K Ch₁ N nW nL k t ν) =
      Ligero.Tableau.Query N t :=
  (append_Challenge_inr _).trans ((append_Challenge_inr _).trans (append_Challenge_inr _))

variable (tr : Full K Ch₁ N nW nL k t ν)

/-- The challenge `(γ, α)` is its transcript entry. -/
theorem testOf_eq :
    testOf tr = cast (idxTest_type K Ch₁ N nW nL k t ν) (tr (idxTest K Ch₁ N nW nL k t ν).1) := by
  simp only [testOf, oneValue, Transcript.left, Transcript.fst, cast_cast]
  rfl

/-- The challenge `ρ` is its transcript entry. -/
theorem rhoOf_eq :
    rhoOf tr = cast (idxRho_type K Ch₁ N nW nL k t ν) (tr (idxRho K Ch₁ N nW nL k t ν).1) := by
  simp only [rhoOf, oneValue, Transcript.left, Transcript.right, Transcript.fst, Transcript.snd,
    cast_cast]
  rfl

/-- The column query is its transcript entry. -/
theorem queryOf_eq : queryOf tr =
    cast (idxQuery_type K Ch₁ N nW nL k t ν) (tr (idxQuery K Ch₁ N nW nL k t ν).1) := by
  simp only [queryOf, oneValue, Transcript.right, Transcript.snd, cast_cast]
  rfl

/-- The column query of a challenge vector is its entry. -/
theorem chQuery_eq (ch : (proofSpec K Ch₁ N nW nL k t ν).Challenges) :
    chQuery ch = cast (idxQuery_type K Ch₁ N nW nL k t ν) (ch (idxQuery K Ch₁ N nW nL k t ν)) := by
  simp only [chQuery, Challenges.right, cast_cast]
  rfl

variable (K Ch₁ N nW nL k t) in
/-- The first round's challenge type is `Ch₁`. -/
theorem idxRound_zero_type (n : ℕ) :
    (proofSpec K Ch₁ N nW nL k t (n + 1)).Challenge (idxRound K Ch₁ N nW nL k t (n + 1) 0) = Ch₁ :=
  (append_Challenge_inr _).trans ((append_Challenge_inl _).trans
    ((append_Challenge_inr _).trans (append_Challenge_inl _)))

variable (K Ch₁ N nW nL k t) in
/-- The later rounds' challenge type is `K`. -/
theorem idxRound_succ_type (n : ℕ) (i : Fin n) :
    (proofSpec K Ch₁ N nW nL k t (n + 1)).Challenge (idxRound K Ch₁ N nW nL k t (n + 1) i.succ) =
      K :=
  (append_Challenge_inr _).trans ((append_Challenge_inl _).trans
    ((append_Challenge_inr _).trans ((append_Challenge_inr _).trans
      (altChallenge_type _ _ n i))))

/-- **The point of round `j` is the transcript entry of its challenge**, read in `K` by an
embedding (`val` at the first round). -/
theorem exists_pointOf_eq (val : Ch₁ ↪ K) (j : Fin ν) :
    ∃ e : (proofSpec K Ch₁ N nW nL k t ν).Challenge (idxRound K Ch₁ N nW nL k t ν j) ↪ K,
      ∀ tr : Full K Ch₁ N nW nL k t ν,
        pointOf val tr j = e (tr (idxRound K Ch₁ N nW nL k t ν j).1) := by
  cases ν with
  | zero => exact j.elim0
  | succ n =>
    refine Fin.cases ?_ (fun i => ?_) j
    · have h := idxRound_zero_type K Ch₁ N nW nL k t n
      refine ⟨(Equiv.cast h).toEmbedding.trans val, fun tr => ?_⟩
      simp only [pointOf, evalValues, Fin.cases_zero, oneValue, Transcript.left, Transcript.right,
        Transcript.fst, Transcript.snd, cast_cast, Function.Embedding.trans_apply,
        Equiv.toEmbedding_apply, Equiv.cast_apply]
      rfl
    · have h := idxRound_succ_type K Ch₁ N nW nL k t n i
      refine ⟨(Equiv.cast h).toEmbedding, fun tr => ?_⟩
      simp only [pointOf, evalValues, Fin.cases_succ, Equiv.toEmbedding_apply, Equiv.cast_apply]
      rw [altValues_snd]
      simp only [Transcript.left, Transcript.right, Transcript.fst, Transcript.snd]
      apply eq_of_heq
      refine HEq.trans ?_ (cast_heq _ _).symm
      repeat refine (cast_heq _ _).trans ?_
      exact congr_arg_heq tr (Fin.ext rfl)

variable (K Ch₁) in
/-- **The errors of the rounds**: `2 / |Ch₁|` at the first challenge, `2 / |K|` at the others. -/
noncomputable def roundError [Fintype K] [Fintype Ch₁] :
    (ν : ℕ) → (evalRounds K Ch₁ ν).ChallengeIdx → ℝ≥0
  | 0 => fun _ => 0
  | _ + 1 => appendError (fun _ => 0)
      (appendError (fun _ => 2 / Fintype.card Ch₁) (fun _ => 2 / Fintype.card K))

/-- The challenge type of round `j` has the cardinality of `Ch₁` at the first round and of `K`
at the others: its round error is two over it. -/
theorem roundError_eq [Fintype K] [Fintype Ch₁] (j : Fin ν) :
    roundError K Ch₁ ν (evalChallenge K Ch₁ ν j) =
      2 / Fintype.card
        ((proofSpec K Ch₁ N nW nL k t ν).Challenge (idxRound K Ch₁ N nW nL k t ν j)) := by
  cases ν with
  | zero => exact j.elim0
  | succ n =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rw [show Fintype.card ((proofSpec K Ch₁ N nW nL k t (n + 1)).Challenge
          (idxRound K Ch₁ N nW nL k t (n + 1) 0)) = Fintype.card Ch₁ from
        Fintype.card_eq.mpr ⟨Equiv.cast (idxRound_zero_type K Ch₁ N nW nL k t n)⟩]
      exact (appendError_inr _ _ _).trans (appendError_inl _ _ _)
    · rw [show Fintype.card ((proofSpec K Ch₁ N nW nL k t (n + 1)).Challenge
          (idxRound K Ch₁ N nW nL k t (n + 1) i.succ)) = Fintype.card K from
        Fintype.card_eq.mpr ⟨Equiv.cast (idxRound_succ_type K Ch₁ N nW nL k t n i)⟩]
      exact (appendError_inr _ _ _).trans (appendError_inr _ _ _)

variable {tr} {tr' : Full K Ch₁ N nW nL k t ν}

/-- The challenge `(γ, α)` reads only move `0`. -/
theorem testOf_congr (h : ∀ p, p.val ≤ 0 → tr p = tr' p) : testOf tr = testOf tr' := by
  rw [testOf_eq, testOf_eq, h _ le_rfl]

/-- The sum `σ` reads only the moves through `1`. -/
theorem sigmaOf_congr (h : ∀ p, p.val ≤ 1 → tr p = tr' p) : sigmaOf tr = sigmaOf tr' := by
  unfold sigmaOf oneValue
  exact left_agrees _ _ 0 (right_agrees _ _ 0 (left_agrees tr tr' 1 h)) _ le_rfl

/-- The challenge `ρ` reads only the moves through `2`. -/
theorem rhoOf_congr (h : ∀ p, p.val ≤ 2 → tr p = tr' p) : rhoOf tr = rhoOf tr' := by
  rw [rhoOf_eq, rhoOf_eq, h _ le_rfl]

/-- The entries of the rounds agree through `m` when the transcripts agree through `3 + m`. -/
theorem rounds_agrees {m : ℕ} (h : ∀ p, p.val ≤ 3 + m → tr p = tr' p) :
    ∀ p, p.val ≤ m → tr.right.left p = tr'.right.left p :=
  left_agrees _ _ m (right_agrees tr tr' m h)

/-- The message of round `v` reads only the moves through `3 + 2v`. -/
theorem msgsOf_congr (val : Ch₁ → K) (v : Fin ν) (h : ∀ p, p.val ≤ 3 + 2 * v.val → tr p = tr' p) :
    msgsOf val tr v = msgsOf val tr' v := by
  have hr := rounds_agrees h
  unfold msgsOf
  cases ν with
  | zero => exact v.elim0
  | succ n =>
    revert hr
    refine Fin.cases (fun hr => ?_) (fun i hr => ?_) v
    · simp only [evalValues, Fin.cases_zero, oneValue]
      exact left_agrees _ _ 0 hr _ le_rfl
    · simp only [evalValues, Fin.cases_succ]
      exact altValues_fst_congr _ _ n i _ _ (right_agrees _ _ (2 * i.val)
        (right_agrees _ _ (1 + 2 * i.val) fun p hp => hr p (by simp at hp ⊢; omega)))

/-- The point of round `v` reads only the moves through `3 + 2v + 1`. -/
theorem pointOf_congr (val : Ch₁ ↪ K) (v : Fin ν)
    (h : ∀ p, p.val ≤ 3 + (2 * v.val + 1) → tr p = tr' p) :
    pointOf val tr v = pointOf val tr' v := by
  obtain ⟨e, he⟩ := exists_pointOf_eq (N := N) (nW := nW) (nL := nL) (k := k) (t := t) val v
  rw [he, he, h _ (idxRound_val K Ch₁ N nW nL k t ν v).le]

/-- The response reads only the moves before the query. -/
theorem responseOf_congr (h : ∀ p, p.val ≤ 3 + roundLength ν → tr p = tr' p) :
    responseOf tr = responseOf tr' := by
  unfold responseOf oneValue
  exact left_agrees _ _ 0 (right_agrees _ _ 0 (right_agrees tr tr' (roundLength ν + 0)
    fun p hp => h p (by omega))) _ le_rfl

end Positions

/-! ### The cube -/

section Cube

variable {K : Type} [Field K] {N R nL : ℕ} {C : RSCode K N}
  (P : Ligero.Tableau.Parameters (R := R) (nQ := 0) C)

/-- **The cube positions**: the witness positions of a row in increasing order. -/
def cubePos : Fin P.witness.card ↪o Fin C.k :=
  P.witness.orderEmbOfFin rfl

variable {P} (L : Ligero.Tableau.LinearSystem (nL := nL) C P)

/-- **The batched constraint weight** of tableau row `q` at cube position `m`:
`Σ_l α_l · coeff_l(q, m)`. -/
def cWeight (α : Fin nL → K) (q : Fin (R + 1)) (m : Fin P.witness.card) : K :=
  ∑ l, α l * L.coeff l q (cubePos P m)

/-- **The batched target** `τ = Σ_l α_l b_l`. -/
def target (α : Fin nL → K) : K :=
  ∑ l, α l * L.target l

end Cube

/-! ### The setup -/

variable {K : Type} [Field K] {N R : ℕ}
variable {ι Q Lin : Type} [Fintype ι] [Fintype Q] [Fintype Lin]

/-- **The data of mode Eval** on the code `C` and the tableau `P` with zero product groups, for
cells `ι → K` with affine rows indexed by `Lin`, `np` prefix cells, and the first round's
challenge type `Ch₁` embedded in `K` by `val`: where every cell sits (`placement`, `index`), the
batching degree `s`, the cutoff `a`, the number `t` of queried columns, the mask rows `R`
(`rMask`, weight `1`) and `R′` (`rMask'`, weight `popcount`), holding no cell, the witness rows
(`witRows`, the data rows other than `R` and `R′`), the number `ν ≥ 1` of variables of the cube
of witness positions, the prefix cells with their subfield, and the parameter conditions. -/
structure Setup (C : RSCode K N) (P : Ligero.Tableau.Parameters (R := R) (nQ := 0) C)
    (products : Ligero.Routing.ProductLayout ι Q) (Lin : Type) (nL np : ℕ) (Ch₁ : Type) where
  placement : Ligero.Preparation.Placement C P ι Q
  index : Fin nL ≃ Ligero.Routing.PreparedRow Lin Q
  /-- The batching degree. -/
  s : ℕ
  /-- The cutoff. -/
  a : ℕ
  /-- The number of queried columns. -/
  t : ℕ
  t_le : t ≤ N
  a_le : a ≤ N
  /-- The cutoff admits unique decoding with `s` errors. -/
  decode_le_a : C.k + 2 * s + 1 ≤ a
  /-- The mask row of weight `1`. -/
  rMask : Fin R
  /-- The mask row of weight `popcount`. -/
  rMask' : Fin R
  /-- No cell is placed in the mask row `R`. -/
  rMask_free : ∀ z, (placement.location z).1 ≠ rMask.succ
  /-- No cell is placed in the mask row `R′`. -/
  rMask'_free : ∀ z, (placement.location z).1 ≠ rMask'.succ
  /-- The number of witness rows. -/
  nW : ℕ
  /-- The witness rows: the data rows other than `R` and `R′`, numbered. -/
  witRows : Fin nW ≃ {i : Fin R // i ≠ rMask ∧ i ≠ rMask'}
  /-- The number of variables of the cube. -/
  ν : ℕ
  /-- The cube has at least one variable. -/
  ν_pos : 0 < ν
  /-- The witness positions fit in the cube. -/
  card_witness_le : P.witness.card ≤ 2 ^ ν
  /-- The first round's challenges as field elements. -/
  val : Ch₁ ↪ K
  /-- The prefix cells. -/
  pre : Ligero.MaskRow.PrefixCells K ι np
  /-- The code's evaluation points lie in the prefix subfield. -/
  domain_mem : ∀ j, C.D j ∈ pre.E
  /-- The prefix cells' message nodes lie in the prefix subfield. -/
  node_mem : ∀ j, placement.messageReadout.point (pre.cell j) ∈ pre.E

variable {C : RSCode K N} {P : Ligero.Tableau.Parameters (R := R) (nQ := 0) C}
  {products : Ligero.Routing.ProductLayout ι Q} {nL np : ℕ} {Ch₁ : Type}

namespace Setup

variable (S : Setup C P products Lin nL np Ch₁)

/-- **The prepared linear system** of the affine rows `rows` at the placement
(`Ligero.Preparation.formSystem`). -/
def linearSystem (rows : Lin → AffineForm K ι) : Ligero.Tableau.LinearSystem (nL := nL) C P :=
  Commit.linearSystem C S.placement products S.index rows

/-- **The scalar of `γ` on tableau row `q`**: `γ_w` on the `w`-th witness row, zero on `f*`, `R`
and `R′`. -/
def rowGamma (γ : Fin S.nW → K) (q : Fin (R + 1)) : K :=
  ∑ w, if q = (S.witRows w).1.succ then γ w else 0

/-- **The weight tables** at `(γ, α, ρ)`: row `q` at index `m` has weight
`[q = R] + [q = R′] popcount(m) + γ_q + ρ c_q[m]`, `γ_q` on the whole cube, the constraint weight
zero beyond `κ`. -/
def weights (L : Ligero.Tableau.LinearSystem (nL := nL) C P) (γ : Fin S.nW → K)
    (α : Fin nL → K) (ρ : K) : Fin (R + 1) → Fin (2 ^ S.ν) → K :=
  fun q m => (if q = S.rMask.succ then 1 else 0) +
    (if q = S.rMask'.succ then Fold.popcount S.ν m.val else 0) + S.rowGamma γ q +
    ρ * CoordSumcheck.zeroExtend S.ν (cWeight L α q) m

/-- **The cube tables** of row polynomials: row `q` at cube position `m` is its value at the
message node of the `m`-th witness position, zero beyond `κ`. -/
def tables (fs : Fin (R + 1) → K[X]) : Fin (R + 1) → Fin (2 ^ S.ν) → K :=
  fun q => CoordSumcheck.zeroExtend S.ν fun m => (fs q).eval (P.nodes (cubePos P m))

omit [Fintype ι] [Fintype Q] [Fintype Lin] in
/-- The extension of row `q`'s weight table at `r`:
`[q = R] + [q = R′] Λ(r) + γ_q + ρ c̃_q(r)`. -/
theorem mle_weights (L : Ligero.Tableau.LinearSystem (nL := nL) C P) (γ : Fin S.nW → K)
    (α : Fin nL → K) (ρ : K) (q : Fin (R + 1)) (r : Fin S.ν → K) :
    Fold.mle (S.weights L γ α ρ q) r = (if q = S.rMask.succ then 1 else 0) +
      (if q = S.rMask'.succ then Fold.linear r else 0) + S.rowGamma γ q +
        ρ * Fold.mle (CoordSumcheck.zeroExtend S.ν (cWeight L α q)) r := by
  have hb : Fold.mle (fun m : Fin (2 ^ S.ν) =>
      if q = S.rMask'.succ then Fold.popcount S.ν m.val else 0) r =
      if q = S.rMask'.succ then Fold.linear r else 0 := by
    split_ifs
    · exact Fold.mle_popcount r
    · exact Fold.mle_const 0 r
  unfold weights
  rw [Fold.mle_add, Fold.mle_add, Fold.mle_add, Fold.mle_const, Fold.mle_const, Fold.mle_mul, hb]

/-- The batched constraint weight of row `0` vanishes. -/
theorem cWeight_zero (L : Ligero.Tableau.LinearSystem (nL := nL) C P) (α : Fin nL → K) :
    cWeight L α 0 = 0 := by
  funext m
  simp [cWeight, L.ildt_zero]

variable [Fintype K] [DecidableEq K]

/-- **The agreement set of the commit phase** (`PolyTest.Commit.U`). -/
def U (O : Rows K N R) (tr : CommitRounds K R C.k S.s) : Finset (Fin N) :=
  Commit.U C S.s O tr

/-- **The cells extracted from the commit phase** (`PolyTest.Commit.extract`): each cell's row
decoded on `U` with up to `s` errors, evaluated at the cell's message node.

Running time: as `PolyTest.Commit.extract`, `O(N · (R + k + s) + R · N³ + |ι| · k)` field
operations. This running time is argued here, not proved in Lean. -/
def extract (O : Rows K N R) (tr : CommitRounds K R C.k S.s) : ι → K :=
  Commit.extract C S.placement S.s O tr

/-- **The decoded row polynomials** (`PolyTest.Commit.decodedPolys`). -/
noncomputable def decodedPolys (O : Rows K N R) (tr : CommitRounds K R C.k S.s) :
    Fin (R + 1) → K[X] :=
  Commit.decodedPolys C S.s O tr

variable {Ctx : Type} (rows : Ctx → Lin → AffineForm K ι)

/-- The input of the proof phase: the context, the committed rows and the commit rounds. -/
abbrev Input (Ctx : Type) (K : Type) [Field K] (N R k s : ℕ) : Type :=
  Commit.Input Ctx K N R k s

/-- **The final check**: the last running claim, from `ρ τ + σ`, is `⟨eq(r, ·), E[cube]⟩`. -/
def FinalAccept (c : Input Ctx K N R C.k S.s) (ch : TestChallenge K S.nW nL) (σ ρ : K)
    (msg : Fin S.ν → K × K) (r : Fin S.ν → K) (resp : EvalResponse K C.k) : Prop :=
  Fold.claims (ρ * target (S.linearSystem (rows c.ctx)) ch.2 + σ) msg r (Fin.last S.ν) =
    ∑ m : Fin P.witness.card, Fold.eqWeight r m.val * resp (cubePos P m)

/-- **The verdict at one column `j`**: the `H1` check (`j ∈ U`), the `E` check
`E(x_j) = R_j + Λ(r) R′_j + Σ_q (γ_q + ρ c̃_q(r)) T_q,j`, and the prefix-row test. -/
def ColumnAccept (c : Input Ctx K N R C.k S.s) (ch : TestChallenge K S.nW nL) (ρ : K)
    (r : Fin S.ν → K) (resp : EvalResponse K C.k) (j : Fin N) : Prop :=
  j ∈ S.U c.com c.rounds ∧
  LigeroInterpolation.interpolateEval P.nodes resp (C.D j) =
    c.com.data S.rMask j + Fold.linear r * c.com.data S.rMask' j +
      ∑ q, (S.rowGamma ch.1 q + ρ * Fold.mle (CoordSumcheck.zeroExtend S.ν
        (cWeight (S.linearSystem (rows c.ctx)) ch.2 q)) r) * c.com.tableau q j ∧
  ∀ p, c.com.tableau (S.placement.messageReadout.row (S.pre.cell p)) j ∈ S.pre.E

/-- The final check is decidable. -/
instance (c : Input Ctx K N R C.k S.s) (ch : TestChallenge K S.nW nL) (σ ρ : K)
    (msg : Fin S.ν → K × K) (r : Fin S.ν → K) (resp : EvalResponse K C.k) :
    Decidable (S.FinalAccept rows c ch σ ρ msg r resp) := by
  unfold FinalAccept
  infer_instance

/-- The verdict at a column is decidable. -/
instance (c : Input Ctx K N R C.k S.s) (ch : TestChallenge K S.nW nL) (ρ : K) (r : Fin S.ν → K)
    (resp : EvalResponse K C.k) (j : Fin N) : Decidable (S.ColumnAccept rows c ch ρ r resp j) := by
  unfold ColumnAccept
  infer_instance

omit [Fintype Lin] [Fintype K] in
/-- **The verdict at a column reads only that column** of the committed rows. -/
theorem columnAccept_congr {ctx : Ctx} {O O' : Rows K N R} {rd : CommitRounds K R C.k S.s}
    {ch : TestChallenge K S.nW nL} {ρ : K} {r : Fin S.ν → K} {resp : EvalResponse K C.k} {j : Fin N}
    (h : O.column j = O'.column j) :
    S.ColumnAccept rows ⟨ctx, O, rd⟩ ch ρ r resp j ↔
      S.ColumnAccept rows ⟨ctx, O', rd⟩ ch ρ r resp j := by
  have hf : O.fstar j = O'.fstar j := congrArg Column.fstar h
  have hd : ∀ i, O.data i j = O'.data i j := fun i => congrFun (congrArg Column.data h) i
  have ht : ∀ r, O.tableau r j = O'.tableau r j := fun r => by
    refine Fin.cases ?_ (fun i => ?_) r
    · exact hf
    · exact hd i
  simp only [ColumnAccept, U, Commit.U, agreement, batched, Finset.mem_filter, Finset.mem_univ,
    true_and, ht, hf, hd]

/-- **The verdict on the parts of a transcript**: the final check and the column checks at every
queried column. -/
def accept (c : Input Ctx K N R C.k S.s) (ch : TestChallenge K S.nW nL) (σ ρ : K)
    (msg : Fin S.ν → K × K) (r : Fin S.ν → K) (resp : EvalResponse K C.k)
    (q : Ligero.Tableau.Query N S.t) : Bool :=
  decide (S.FinalAccept rows c ch σ ρ msg r resp ∧ ∀ i, S.ColumnAccept rows c ch ρ r resp (q i))

/-- **The verdict** on the input and a full proof-phase transcript. -/
def verdict (c : Input Ctx K N R C.k S.s) (tr : Full K Ch₁ N S.nW nL C.k S.t S.ν) : Bool :=
  S.accept rows c (testOf tr) (sigmaOf tr) (rhoOf tr) (msgsOf S.val tr) (pointOf S.val tr)
    (responseOf tr) (queryOf tr)

variable [Fintype Ch₁] [Inhabited Ch₁]

/-- **Mode Eval as a commit-and-prove system** for the rows `rows`: the oracle message and commit
rounds of `PolyTest.Commit`, the rows decoded on `U` as the extracted cells, and the proof phase
`proofSpec` with the verdict `verdict`. -/
def commitProve [DecidableEq Ch₁] : FieldProof.CommitProve K ι products Ctx rows where
  Com := Rows K N R
  nLeaves := N
  Leaf := Column K R
  leaf := Rows.column
  leaf_injective := Rows.column_injective
  ofLeaves := Rows.ofColumns
  leaf_ofLeaves := Rows.column_ofColumns
  leafDefault := ⟨0, 0⟩
  nc := 2
  commitRounds := commitSpec K R C.k S.s
  extract := S.extract
  n := (1 + (1 + 1)) + (roundLength S.ν + (1 + 1))
  spec := proofSpec K Ch₁ N S.nW nL C.k S.t S.ν
  inhabited := proofSpecInhabited K Ch₁ N S.nW nL C.k S.t S.ν S.t_le
  V := S.verdict rows
  queries ch := Finset.univ.map (chQuery ch)
  reads c ch O O' r tr htr h := by
    have hq : queryOf tr = chQuery ch := by
      rw [queryOf_eq, chQuery_eq, htr (idxQuery K Ch₁ N S.nW nL C.k S.t S.ν)]
    have hcol : ∀ i, O.column (queryOf tr i) = O'.column (queryOf tr i) := fun i => by
      rw [hq]
      exact h _ (Finset.mem_map_of_mem _ (Finset.mem_univ i))
    unfold verdict accept FinalAccept
    exact decide_eq_decide.mpr
      (and_congr Iff.rfl (forall_congr' fun i => S.columnAccept_congr rows (hcol i)))

/-! ### Soundness -/

/-- **The commit error** (`PolyTest.Commit.commitError`): `C(N, k + 2s + 1) / |K| ^ (s + 1)`. -/
noncomputable def commitError : ℝ≥0 :=
  Commit.commitError C S.s

/-- **The column error** of the opening: `((a − 1)_t + [np ≠ 0] (k − 1 + s)_t) / (N)_t`. -/
noncomputable def columnError : ℝ≥0 := columnErrorOf N C.k S.s S.a S.t 0 np

/-- **The errors of the proof phase**: `2 / |K|` at `(γ, α)`, `1 / |K|` at `ρ`, `roundError` at
the rounds, and `columnError` at the column query. -/
noncomputable def error : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).ChallengeIdx → ℝ≥0 :=
  appendError
    (appendError (fun _ => Commit.testError K)
      (appendError (fun _ => 0) (fun _ => 1 / Fintype.card K)))
    (appendError (roundError K Ch₁ S.ν) (appendError (fun _ => 0) (fun _ => S.columnError)))

/-- **The commit event** (`PolyTest.Commit.commitEvent`): the batching challenge is rank-bad for
the rows other than `fstar`, with mask `fstar`. -/
def commitEvent (i : (commitSpec K R C.k S.s).ChallengeIdx) (O : Rows K N R)
    (tr : (commitSpec K R C.k S.s).Transcript i.1.succ) : Prop :=
  Commit.commitEvent C S.s i O tr

omit [Fintype ι] [Fintype Q] [Fintype Lin] [DecidableEq K] [Fintype Ch₁] [Inhabited Ch₁] in
/-- The commit event has probability at most `commitError`. -/
theorem commitEvent_bound :
    (commitSpec K R C.k S.s).EventBound S.commitEvent fun _ => S.commitError :=
  Commit.commitEvent_bound C S.s (by have := S.a_le; have := S.decode_le_a; omega)

/-- **The claim of the proof phase**: the batching challenge was rank-bad, or the rows and the
prefix condition hold on the extracted cells. -/
def Claim (c : Input Ctx K N R C.k S.s) : Prop :=
  Commit.Claim C S.placement products S.s S.pre (rows c.ctx) c.com c.rounds

/-- **The bad batchings of the constraints without mask**: some constraint fails on the row
polynomials `fs`, and the `α`-batched residual vanishes. -/
def AlphaBad (L : Ligero.Tableau.LinearSystem (nL := nL) C P) (fs : Fin (R + 1) → K[X])
    (α : Fin nL → K) : Prop :=
  (∃ l, residual P L fs l ≠ 0) ∧ ∑ l, α l * residual P L fs l = 0

/-- **The rows are far from the code on `U`**: `U` has at least `k + 2s + 1` columns and the data
rows are not polynomials of degree `< k` on `U` up to `s` common columns. Fixed by the commit
phase, before `(γ, α)`. -/
def Far (c : Input Ctx K N R C.k S.s) : Prop :=
  C.k + 2 * S.s + 1 ≤ (S.U c.com c.rounds).card ∧ ¬ NearCode C S.s (S.U c.com c.rounds) c.com.data

/-- **A normal of the far combinations of the data rows on `U`** (`PolyTest.IsNormal`), chosen;
one exists when the rows are far and the batching challenge is not rank-bad
(`PolyTest.exists_normal_of_not_nearCode`). -/
noncomputable def normal (c : Input Ctx K N R C.k S.s) : Fin R → K :=
  Classical.epsilon (IsNormal C S.s c.com.data (S.U c.com c.rounds))

/-- **The normal's combination of the weight tables** at `(γ, α, ρ)`:
`V = Σ_i u_i W_(i+1)`, `u` the normal (`normal`). Its extension at `r` is `Σ_i u_i a_i` with `a_i`
the data row `i`'s coefficient in `E`. -/
noncomputable def normalTable (c : Input Ctx K N R C.k S.s) (ch : TestChallenge K S.nW nL)
    (ρ : K) : Fin (2 ^ S.ν) → K :=
  fun m => ∑ i, S.normal c i * S.weights (S.linearSystem (rows c.ctx)) ch.1 ch.2 ρ i.succ m

/-- **The bad challenges `(γ, α)`**: near the code, `α` bad for the constraints on the decoded
rows; far from it, `γ` making the normal's combination zero at every `ρ`. -/
def TestBad (c : Input Ctx K N R C.k S.s) (ch : TestChallenge K S.nW nL) : Prop :=
  (¬ S.Far c ∧ AlphaBad (S.linearSystem (rows c.ctx)) (S.decodedPolys c.com c.rounds) ch.2) ∨
    (S.Far c ∧ ∀ ρ, S.normalTable rows c ch ρ = 0)

/-- **The true sum before round 1** on the decoded rows: `Σ_q Σ_m W_q[m] T_q[m]`. -/
noncomputable def trueSum (c : Input Ctx K N R C.k S.s) (ch : TestChallenge K S.nW nL) (ρ : K) :
    K :=
  ∑ q, ∑ m, S.weights (S.linearSystem (rows c.ctx)) ch.1 ch.2 ρ q m *
    S.tables (S.decodedPolys c.com c.rounds) q m

/-- **The bad challenges `ρ`**: near the code, the batched constraint fails on the decoded rows and
the claim `ρ τ + σ` is nevertheless the true sum; far from it, `ρ` making the normal's
combination zero, which is not zero at every `ρ`. -/
def RhoBad (c : Input Ctx K N R C.k S.s) (ch : TestChallenge K S.nW nL) (σ ρ : K) : Prop :=
  (¬ S.Far c ∧
    ∑ l, ch.2 l * residual P (S.linearSystem (rows c.ctx)) (S.decodedPolys c.com c.rounds) l ≠ 0 ∧
    ρ * target (S.linearSystem (rows c.ctx)) ch.2 + σ = S.trueSum rows c ch ρ) ∨
  (S.Far c ∧ (∃ ρ', S.normalTable rows c ch ρ' ≠ 0) ∧ S.normalTable rows c ch ρ = 0)

/-- **The running claim before round `j` is the partial sum** of the decoded rows' summand: the
state of the rounds. -/
def Running (c : Input Ctx K N R C.k S.s) (ch : TestChallenge K S.nW nL) (σ ρ : K)
    (msg : Fin S.ν → K × K) (r : Fin S.ν → K) (j : Fin (S.ν + 1)) : Prop :=
  Fold.claims (ρ * target (S.linearSystem (rows c.ctx)) ch.2 + σ) msg r j =
    Fold.partialSum (S.weights (S.linearSystem (rows c.ctx)) ch.1 ch.2 ρ)
      (S.tables (S.decodedPolys c.com c.rounds)) r j.val

/-- **Round `j` is bad**: near the code, a bad round on the decoded rows (`Fold.RoundBad`); far
from it, the normal's combination's extension vanishing after round `j` and not before
(`Fold.Doomed`). -/
def RoundBad (c : Input Ctx K N R C.k S.s) (ch : TestChallenge K S.nW nL) (σ ρ : K)
    (msg : Fin S.ν → K × K) (r : Fin S.ν → K) (j : Fin S.ν) : Prop :=
  (¬ S.Far c ∧ Fold.RoundBad (S.weights (S.linearSystem (rows c.ctx)) ch.1 ch.2 ρ)
    (S.tables (S.decodedPolys c.com c.rounds))
    (ρ * target (S.linearSystem (rows c.ctx)) ch.2 + σ) msg r j) ∨
  (S.Far c ∧ ¬ Fold.Doomed (S.normalTable rows c ch ρ) r j.val ∧
    Fold.Doomed (S.normalTable rows c ch ρ) r (j.val + 1))

omit [Fintype Lin] [Fintype Ch₁] [Inhabited Ch₁] [Fintype K] in
/-- Round `j`'s event reads the messages and challenges through `j` only. -/
theorem roundBad_congr (c : Input Ctx K N R C.k S.s) (ch : TestChallenge K S.nW nL) (σ ρ : K)
    {msg msg' : Fin S.ν → K × K} {r r' : Fin S.ν → K} (j : Fin S.ν)
    (hm : ∀ v : Fin S.ν, v ≤ j → msg v = msg' v) (hr : ∀ v : Fin S.ν, v ≤ j → r v = r' v) :
    S.RoundBad rows c ch σ ρ msg r j ↔ S.RoundBad rows c ch σ ρ msg' r' j := by
  have hm' : ∀ v : Fin S.ν, v.val < j.succ.val → msg v = msg' v :=
    fun v hv => hm v (Fin.le_def.mpr (by simp at hv; omega))
  have hr' : ∀ v : Fin S.ν, v.val < j.succ.val → r v = r' v :=
    fun v hv => hr v (Fin.le_def.mpr (by simp at hv; omega))
  have hd : ∀ i : ℕ, i ≤ j.val + 1 → (Fold.Doomed (S.normalTable rows c ch ρ) r i ↔
      Fold.Doomed (S.normalTable rows c ch ρ) r' i) := fun i hi =>
    Fold.doomed_congr _ fun v hv => hr v (Fin.le_def.mpr (by omega))
  unfold RoundBad Fold.RoundBad
  rw [Fold.claims_congr _ j.succ hm' hr',
    Fold.claims_congr _ j.castSucc (fun v hv => hm' v (by simp at hv ⊢; omega))
      (fun v hv => hr' v (by simp at hv ⊢; omega)),
    Fold.partialSum_congr _ _ (j := j.val) (fun v hv => hr' v (by simp; omega)),
    Fold.partialSum_congr _ _ (j := j.val + 1) (fun v hv => hr' v (by simpa using hv)),
    hd j.val (by omega), hd (j.val + 1) le_rfl]

/-- **The bad events of a full transcript at each challenge**, all with a false claim: the bad
`(γ, α)`, the bad `ρ`, a bad round, and at the query an accepted transcript with no earlier bad
event. -/
def bad (i : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).ChallengeIdx) (c : Input Ctx K N R C.k S.s)
    (tr : Full K Ch₁ N S.nW nL C.k S.t S.ν) : Prop :=
  ¬ S.Claim rows c ∧
  ((i = idxTest K Ch₁ N S.nW nL C.k S.t S.ν ∧ S.TestBad rows c (testOf tr)) ∨
  (i = idxRho K Ch₁ N S.nW nL C.k S.t S.ν ∧ S.RhoBad rows c (testOf tr) (sigmaOf tr) (rhoOf tr)) ∨
  (∃ j, i = idxRound K Ch₁ N S.nW nL C.k S.t S.ν j ∧
    S.RoundBad rows c (testOf tr) (sigmaOf tr) (rhoOf tr) (msgsOf S.val tr) (pointOf S.val tr) j) ∨
  (i = idxQuery K Ch₁ N S.nW nL C.k S.t S.ν ∧ ¬ S.TestBad rows c (testOf tr) ∧
    ¬ S.RhoBad rows c (testOf tr) (sigmaOf tr) (rhoOf tr) ∧
    (∀ j, ¬ S.RoundBad rows c (testOf tr) (sigmaOf tr) (rhoOf tr) (msgsOf S.val tr)
      (pointOf S.val tr) j) ∧ S.verdict rows c tr = true))

omit [Fintype Lin] [Fintype Ch₁] [Inhabited Ch₁] in
/-- **The normal is a normal of the far combinations** when the claim is false and the rows are
far: the batching challenge is not rank-bad, so the shift codimension is at most `s`. -/
theorem isNormal_normal (c : Input Ctx K N R C.k S.s) (hc : ¬ S.Claim rows c) (hF : S.Far c) :
    IsNormal C S.s c.com.data (S.U c.com c.rounds) (S.normal c) := by
  have hnr : ¬ RankBad C S.s c.com.data c.com.fstar (batchOf c.rounds) := fun h => hc (.inl h)
  have hN : C.k + S.s ≤ N := by have := S.a_le; have := S.decode_le_a; omega
  obtain ⟨u0, hu0⟩ := exists_normal_of_not_nearCode C S.s c.com.data hF.1
    (shiftCodim_le_of_not_rankBad C S.s c.com.data c.com.fstar hN hnr hF.1
      (consistent_agreement C c.com.data c.com.fstar (batchOf c.rounds) (h1Of c.rounds))) hF.2
  exact Classical.epsilon_spec ⟨u0, hu0⟩

omit [Fintype Lin] [Fintype Ch₁] [Inhabited Ch₁] [Fintype K] in
/-- **The extension of the normal's combination** is the normal against the data rows'
coefficients in `E`. -/
theorem mle_normalTable (c : Input Ctx K N R C.k S.s) (ch : TestChallenge K S.nW nL) (ρ : K)
    (r : Fin S.ν → K) :
    Fold.mle (S.normalTable rows c ch ρ) r = ∑ i, S.normal c i *
      Fold.mle (S.weights (S.linearSystem (rows c.ctx)) ch.1 ch.2 ρ i.succ) r := by
  simp only [normalTable, Fold.mle, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m _ => by ring

/-- **The slope in `ρ` of the normal's combination**: the normal against the zero-extended
constraint weights. -/
noncomputable def normalSlope (c : Input Ctx K N R C.k S.s) (ch : TestChallenge K S.nW nL) :
    Fin (2 ^ S.ν) → K :=
  fun m => ∑ i, S.normal c i *
    CoordSumcheck.zeroExtend S.ν (cWeight (S.linearSystem (rows c.ctx)) ch.2 i.succ) m

omit [Fintype Lin] [Fintype Ch₁] [Inhabited Ch₁] [Fintype K] in
/-- The normal's combination is affine in `ρ`. -/
theorem normalTable_apply (c : Input Ctx K N R C.k S.s) (ch : TestChallenge K S.nW nL) (ρ : K)
    (m : Fin (2 ^ S.ν)) :
    S.normalTable rows c ch ρ m = S.normalTable rows c ch 0 m + ρ * S.normalSlope rows c ch m := by
  simp only [normalTable, normalSlope, weights, zero_mul, add_zero, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [Fintype Lin] [Fintype Ch₁] [Inhabited Ch₁] [Fintype K] in
/-- The normal's combination at `ρ = 0`: `u_R + u_R′ popcount + Σ_w u_w γ_w`. -/
theorem normalTable_zero (c : Input Ctx K N R C.k S.s) (ch : TestChallenge K S.nW nL)
    (m : Fin (2 ^ S.ν)) :
    S.normalTable rows c ch 0 m = S.normal c S.rMask +
      S.normal c S.rMask' * Fold.popcount S.ν m.val +
      ∑ w, S.normal c (S.witRows w).1 * ch.1 w := by
  simp only [normalTable, weights, rowGamma, zero_mul, add_zero, mul_add, Finset.sum_add_distrib,
    Fin.succ_inj, mul_ite, mul_one, mul_zero, Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
    if_true]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

omit [Fintype Lin] [Fintype Ch₁] [Inhabited Ch₁] in
/-- **The test count**: when the claim is false, the bad `(γ, α)` are at most a `1 / |K|`
fraction (near the code one hyperplane of `α`, far from it one hyperplane of `γ`). -/
theorem test_count (c : Input Ctx K N R C.k S.s) [DecidablePred (S.TestBad rows c)]
    (hc : ¬ S.Claim rows c) :
    ((Finset.univ.filter fun ch => S.TestBad rows c ch).card : ℝ≥0) ≤
      (1 / Fintype.card K : ℝ≥0) * Fintype.card (TestChallenge K S.nW nL) := by
  classical
  set q := Fintype.card K
  have hq : 0 < q := Fintype.card_pos
  suffices h : (Finset.univ.filter fun ch => S.TestBad rows c ch).card * q ≤
      q ^ S.nW * q ^ nL by
    rw [show Fintype.card (TestChallenge K S.nW nL) = q ^ S.nW * q ^ nL by
        simp [TestChallenge, Fintype.card_prod, q],
      div_mul_eq_mul_div, one_mul, le_div_iff₀ (by exact_mod_cast hq)]
    exact_mod_cast h
  by_cases hF : S.Far c
  · have hu := S.isNormal_normal rows c hc hF
    have hbad : ∀ ch, S.TestBad rows c ch → S.normal c S.rMask +
        ∑ w, S.normal c (S.witRows w).1 * ch.1 w = 0 ∧ S.normal c S.rMask' = 0 := fun ch h => by
      have h0 := (h.resolve_left fun h => h.1 hF).2 0
      have e0 := congrFun h0 ⟨0, Nat.two_pow_pos _⟩
      have e1 := congrFun h0 ⟨1, Nat.one_lt_two_pow S.ν_pos.ne'⟩
      rw [S.normalTable_zero] at e0 e1
      simp only [Fin.val_mk, Fold.popcount_zero, Fold.popcount_one S.ν_pos, Pi.zero_apply,
        mul_zero, mul_one, add_zero] at e0 e1
      exact ⟨e0, by linear_combination e1 - e0⟩
    by_cases hw : ∃ w, S.normal c (S.witRows w).1 ≠ 0
    · have hρv : (fun w => S.normal c (S.witRows w).1) ≠ 0 := fun h => by
        obtain ⟨w, hw⟩ := hw
        exact hw (congrFun h w)
      have hG := card_filter_dot_eq_mul_le hρv (-S.normal c S.rMask)
      have hsub : (Finset.univ.filter fun ch => S.TestBad rows c ch) ⊆
          (Finset.univ.filter fun γ : Fin S.nW → K =>
            ∑ l, γ l * S.normal c (S.witRows l).1 = -S.normal c S.rMask) ×ˢ Finset.univ :=
        fun ch hch => by
          have h1 := (hbad ch (Finset.mem_filter.mp hch).2).1
          have hs : ∑ l, ch.1 l * S.normal c (S.witRows l).1 =
              ∑ w, S.normal c (S.witRows w).1 * ch.1 w :=
            Finset.sum_congr rfl fun _ _ => mul_comm _ _
          refine Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
            Finset.mem_univ _⟩
          linear_combination h1 + hs
      calc (Finset.univ.filter fun ch => S.TestBad rows c ch).card * q
          ≤ ((Finset.univ.filter fun γ : Fin S.nW → K =>
              ∑ l, γ l * S.normal c (S.witRows l).1 = -S.normal c S.rMask) ×ˢ
              (Finset.univ : Finset (Fin nL → K))).card * q :=
            Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
        _ = ((Finset.univ.filter fun γ : Fin S.nW → K =>
              ∑ l, γ l * S.normal c (S.witRows l).1 = -S.normal c S.rMask).card * q) * q ^ nL := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
            ring
        _ ≤ q ^ S.nW * q ^ nL := Nat.mul_le_mul_right _ hG
    · push Not at hw
      have hempty : (Finset.univ.filter fun ch => S.TestBad rows c ch) = ∅ :=
        Finset.filter_false_of_mem fun ch _ h => by
          obtain ⟨h1, h2⟩ := hbad ch h
          simp only [hw, zero_mul, Finset.sum_const_zero, add_zero] at h1
          apply hu.1
          funext i
          by_cases hi1 : i = S.rMask
          · rw [hi1]
            exact h1
          by_cases hi2 : i = S.rMask'
          · rw [hi2]
            exact h2
          have h3 := hw (S.witRows.symm ⟨i, hi1, hi2⟩)
          rwa [Equiv.apply_symm_apply] at h3
      rw [hempty, Finset.card_empty, zero_mul]
      exact Nat.zero_le _
  · set L := S.linearSystem (rows c.ctx)
    set fs := S.decodedPolys c.com c.rounds
    set As := Finset.univ.filter fun α => AlphaBad L fs α
    have hA : As.card * q ≤ q ^ nL := by
      refine le_trans (Nat.mul_le_mul_right _ (Finset.card_le_card ?_))
        (card_alphaBadOffset_mul_le P L fs 0)
      intro α hα
      rw [Finset.mem_filter] at hα ⊢
      exact ⟨Finset.mem_univ _, by simpa [AlphaBad] using hα.2⟩
    have hsub : (Finset.univ.filter fun ch => S.TestBad rows c ch) ⊆ Finset.univ ×ˢ As :=
      fun ch hch => Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hch).2.resolve_right fun h => hF h.1).2⟩⟩
    calc (Finset.univ.filter fun ch => S.TestBad rows c ch).card * q
        ≤ ((Finset.univ : Finset (Fin S.nW → K)) ×ˢ As).card * q :=
          Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ = q ^ S.nW * (As.card * q) := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
          ring
      _ ≤ q ^ S.nW * q ^ nL := Nat.mul_le_mul_left _ hA

omit [Fintype Ch₁] [Inhabited Ch₁] [Fintype ι] [Fintype Q] [Fintype Lin] [Fintype K]
  [DecidableEq K] in
/-- **The residual link**: on row polynomials `fs`, the `α`-batched constraint weight against the
cube tables is the `α`-batched target plus the `α`-batched residual. -/
theorem sum_cWeight_tables (L : Ligero.Tableau.LinearSystem (nL := nL) C P) (α : Fin nL → K)
    (fs : Fin (R + 1) → K[X]) :
    ∑ q, ∑ m, CoordSumcheck.zeroExtend S.ν (cWeight L α q) m * S.tables fs q m =
      target L α + ∑ l, α l * residual P L fs l := by
  have hwit : ∀ F : Fin C.k → K, ∑ j ∈ P.witness, F j = ∑ m, F (cubePos P m) := fun F => by
    have him : Finset.univ.image (cubePos P) = P.witness :=
      Finset.image_orderEmbOfFin_univ P.witness rfl
    rw [show ∑ m, F (cubePos P m) = ∑ j ∈ Finset.univ.image (cubePos P), F j from
      (Finset.sum_image fun a _ b _ h => (cubePos P).injective h).symm, him]
  have hl : ∀ l, Ligero.Tableau.dotCheck C P (Ligero.Tableau.dotPolynomials C P L fs l) =
      ∑ q, ∑ m, L.coeff l q (cubePos P m) * (fs q).eval (P.nodes (cubePos P m)) := fun l => by
    simp only [Ligero.Tableau.dotCheck, Ligero.Tableau.dotPolynomials,
      LigeroInterpolation.sumEvaluationOn_decodedDot P.nodes_injective, hwit]
  have hz : ∀ q, ∑ m, CoordSumcheck.zeroExtend S.ν (cWeight L α q) m * S.tables fs q m =
      ∑ m, cWeight L α q m * (fs q).eval (P.nodes (cubePos P m)) := fun q => by
    rw [tables, CoordSumcheck.sum_mul_zeroExtend S.card_witness_le]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [CoordSumcheck.zeroExtend_of_lt _ (show (Fin.castLE S.card_witness_le m).val < _ from
      m.isLt)]
    rfl
  simp only [hz, residual, mul_sub, Finset.sum_sub_distrib, hl, target, cWeight, Finset.sum_mul,
    Finset.mul_sum]
  rw [add_sub_cancel]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun l _ => by ring

omit [Fintype Ch₁] [Inhabited Ch₁] [Fintype Lin] [Fintype K] in
/-- The true sum is affine in `ρ` with slope the batched constraint weight. -/
theorem trueSum_eq (c : Input Ctx K N R C.k S.s) (ch : TestChallenge K S.nW nL) (ρ : K) :
    S.trueSum rows c ch ρ = S.trueSum rows c ch 0 +
      ρ * (target (S.linearSystem (rows c.ctx)) ch.2 +
        ∑ l, ch.2 l *
          residual P (S.linearSystem (rows c.ctx)) (S.decodedPolys c.com c.rounds) l) := by
  rw [← S.sum_cWeight_tables (S.linearSystem (rows c.ctx)) ch.2 (S.decodedPolys c.com c.rounds)]
  simp only [trueSum, weights, zero_mul, add_zero, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
    mul_assoc]

omit [Fintype Ch₁] [Inhabited Ch₁] [Fintype Lin] in
/-- **The `ρ` count**: at most one `ρ` is bad (near the code `ρ τ + σ` and the true sum are affine
in `ρ` with different slopes; far from it the normal's combination is affine in `ρ` and not
zero at every `ρ`). -/
theorem rho_count (c : Input Ctx K N R C.k S.s) (ch : TestChallenge K S.nW nL) (σ : K)
    [DecidablePred (S.RhoBad rows c ch σ)] :
    ((Finset.univ.filter fun ρ => S.RhoBad rows c ch σ ρ).card : ℝ≥0) ≤
      (1 / Fintype.card K : ℝ≥0) * Fintype.card K := by
  classical
  rw [one_div, inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)]
  have h1 : (Finset.univ.filter fun ρ => S.RhoBad rows c ch σ ρ).card ≤ 1 := by
    by_cases hF : S.Far c
    · refine Finset.card_le_one.mpr fun a ha b hb => ?_
      obtain ⟨-, ⟨ρ', hρ'⟩, h1⟩ := (Finset.mem_filter.mp ha).2.resolve_left fun h => h.1 hF
      obtain ⟨-, -, h2⟩ := (Finset.mem_filter.mp hb).2.resolve_left fun h => h.1 hF
      by_contra hab
      apply hρ'
      funext m
      have e1 := congrFun h1 m
      have e2 := congrFun h2 m
      rw [S.normalTable_apply] at e1 e2 ⊢
      simp only [Pi.zero_apply] at e1 e2 ⊢
      have hD : S.normalSlope rows c ch m = 0 := by
        have h3 : (a - b) * S.normalSlope rows c ch m = 0 := by linear_combination e1 - e2
        exact (mul_eq_zero.mp h3).resolve_left (sub_ne_zero.mpr hab)
      linear_combination e1 + (ρ' - a) * hD
    · refine (Finset.card_le_card (t := {(σ - S.trueSum rows c ch 0) /
        ∑ l, ch.2 l * residual P (S.linearSystem (rows c.ctx)) (S.decodedPolys c.com c.rounds) l})
        fun ρ hρ => ?_).trans (Finset.card_singleton _).le
      obtain ⟨-, hA, h⟩ := (Finset.mem_filter.mp hρ).2.resolve_right fun h => hF h.1
      rw [trueSum_eq] at h
      rw [Finset.mem_singleton, eq_div_iff hA]
      linear_combination (-1 : K) * h
  exact_mod_cast h1

omit [Fintype Ch₁] [Inhabited Ch₁] [Fintype Lin] [Fintype K] in
/-- **The round count**, for challenges drawn from any finite type embedded in `K` (`Ch₁` by
`val` at the first round, `K` at the others): at most two make round `j` bad (near the code
`Fold.card_roundBad_le_of_imp`, far from it one, `Fold.card_doomed_step_le`). -/
theorem round_count {C' : Type} [Fintype C'] (e : C' ↪ K) (c : Input Ctx K N R C.k S.s)
    (ch : TestChallenge K S.nW nL) (σ ρ : K) (msg : Fin S.ν → K × K) (r : Fin S.ν → K)
    (j : Fin S.ν)
    [DecidablePred fun x : C' => S.RoundBad rows c ch σ ρ msg (Function.update r j (e x)) j] :
    ((Finset.univ.filter fun x : C' =>
        S.RoundBad rows c ch σ ρ msg (Function.update r j (e x)) j).card : ℝ≥0) ≤
      (2 / Fintype.card C' : ℝ≥0) * Fintype.card C' := by
  classical
  by_cases hF : S.Far c
  · have hle : (Finset.univ.filter fun x : C' =>
        S.RoundBad rows c ch σ ρ msg (Function.update r j (e x)) j).card ≤ 1 :=
      (Finset.card_le_card fun x hx => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rcases hx with ⟨hn, -⟩ | ⟨-, h1, h2⟩
        · exact absurd hF hn
        · exact ⟨h1, h2⟩).trans (Fold.card_doomed_step_le e (S.normalTable rows c ch ρ) r j)
    rcases Nat.eq_zero_or_pos (Fintype.card C') with h0 | h0
    · rw [Nat.eq_zero_of_le_zero ((Finset.card_le_univ _).trans h0.le), Nat.cast_zero]
      positivity
    · have hn : (Fintype.card C' : ℝ≥0) ≠ 0 := by exact_mod_cast h0.ne'
      rw [div_mul_cancel₀ _ hn]
      exact (Nat.cast_le.mpr hle).trans (by norm_num)
  · exact Fold.card_roundBad_le_of_imp (S.weights (S.linearSystem (rows c.ctx)) ch.1 ch.2 ρ)
      (S.tables (S.decodedPolys c.com c.rounds)) e
      (ρ * target (S.linearSystem (rows c.ctx)) ch.2 + σ) msg r j _ fun _ h =>
        h.elim (fun h => h.2) (fun h => absurd h.1 hF)

omit [Fintype Ch₁] [Inhabited Ch₁] in
/-- **The final-check and column count**: when the claim is false and no earlier challenge is bad,
at most a `columnError` fraction of the queries is accepted, whatever the response. Near the
code, the response `E` is the decoded rows' combination and the final check the true final value;
far from it, the normal's combination does not vanish at `r`, so no `k + 2s` columns of `U` pass
the `E` check (`PolyTest.IsNormal`). -/
theorem query_count (c : Input Ctx K N R C.k S.s) (hc : ¬ S.Claim rows c)
    (ch : TestChallenge K S.nW nL) (hb : ¬ S.TestBad rows c ch) (σ ρ : K)
    (hρ : ¬ S.RhoBad rows c ch σ ρ) (msg : Fin S.ν → K × K) (r : Fin S.ν → K)
    (hr : ∀ j, ¬ S.RoundBad rows c ch σ ρ msg r j) (resp : EvalResponse K C.k) :
    ((Finset.univ.filter fun q : Ligero.Tableau.Query N S.t =>
      S.accept rows c ch σ ρ msg r resp q = true).card : ℝ≥0) ≤
      S.columnError * Fintype.card (Ligero.Tableau.Query N S.t) := by
  set O := c.com with hO
  set tr := c.rounds with htr
  set L := S.linearSystem (rows c.ctx) with hL
  set fs := S.decodedPolys O tr with hfs
  set G := Finset.univ.filter fun j => S.ColumnAccept rows c ch ρ r resp j with hG
  have hacc : ∀ q : Ligero.Tableau.Query N S.t, S.accept rows c ch σ ρ msg r resp q = true →
      S.FinalAccept rows c ch σ ρ msg r resp ∧ ∀ i, q i ∈ G := fun q hq => by
    have := of_decide_eq_true hq
    exact ⟨this.1, fun i => Finset.mem_filter.mpr ⟨Finset.mem_univ _, this.2 i⟩⟩
  have key : (Finset.univ.filter fun q : Ligero.Tableau.Query N S.t =>
      S.accept rows c ch σ ρ msg r resp q = true).card ≤
      (S.a - 1).descFactorial S.t + (if np = 0 then 0 else (C.k - 1 + S.s).descFactorial S.t) := by
    by_cases hGa : G.card < S.a
    · have h1 : (Finset.univ.filter fun q : Ligero.Tableau.Query N S.t =>
          S.accept rows c ch σ ρ msg r resp q = true).card ≤ (S.a - 1).descFactorial S.t := by
        convert Ligero.AgreementThreshold.card_filter_le_of_lt hGa
          (p := fun q => S.accept rows c ch σ ρ msg r resp q = true) fun q hq s => (hacc q hq).2 s
      exact h1.trans (Nat.le_add_right _ _)
    push Not at hGa
    have hGU : G ⊆ S.U O tr := fun j hj => (Finset.mem_filter.mp hj).2.1
    have hU : C.k + 2 * S.s + 1 ≤ (S.U O tr).card :=
      S.decode_le_a.trans (hGa.trans (Finset.card_le_card hGU))
    have hdegE : (LigeroInterpolation.interpolate P.nodes resp).degree < C.k :=
      (degree_le_natDegree).trans_lt (by exact_mod_cast
        LigeroInterpolation.interpolate_degree C.k_pos P.nodes_injective resp)
    have hrow0 : S.rowGamma ch.1 0 = 0 :=
      Finset.sum_eq_zero fun w _ => if_neg (Fin.succ_ne_zero _).symm
    have hm0 : Fold.mle (CoordSumcheck.zeroExtend S.ν (cWeight L ch.2 0)) r = 0 := by
      rw [cWeight_zero]
      simp [Fold.mle, CoordSumcheck.zeroExtend]
    by_cases hF : S.Far c
    -- far from the code: the accepted columns are too few
    · exfalso
      have hu := S.isNormal_normal rows c hc hF
      have hd0 : ¬ Fold.Doomed (S.normalTable rows c ch ρ) r 0 := by
        rw [Fold.doomed_zero_iff]
        have hex : ∃ ρ', S.normalTable rows c ch ρ' ≠ 0 := by
          by_contra h
          push Not at h
          exact hb (.inr ⟨hF, h⟩)
        exact fun h => hρ (.inr ⟨hF, hex, h⟩)
      have hstep : ∀ j : ℕ, j ≤ S.ν → ¬ Fold.Doomed (S.normalTable rows c ch ρ) r j := by
        intro j
        induction j with
        | zero => exact fun _ => hd0
        | succ j ih => exact fun hj hd => hr ⟨j, by omega⟩ (.inr ⟨hF, ih (by omega), hd⟩)
      have hne : Fold.mle (S.normalTable rows c ch ρ) r ≠ 0 := fun h =>
        hstep S.ν le_rfl ((Fold.doomed_last_iff _ r).mpr h)
      apply hne
      rw [S.mle_normalTable]
      refine hu.2 _ ⟨G, hGU, by have := S.decode_le_a; omega,
        LigeroInterpolation.interpolate P.nodes resp, hdegE, fun j hj => ?_⟩
      have hcol := (Finset.mem_filter.mp hj).2.2.1
      rw [LigeroInterpolation.eval_interpolate, hcol, Fin.sum_univ_succ, hrow0, hm0]
      simp only [S.mle_weights, Fin.succ_inj, add_mul, Finset.sum_add_distrib, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_zero, zero_add, Rows.tableau,
        Fin.cons_succ]
      ring
    have hnearD : NearCode C S.s (S.U O tr) O.data := by
      by_contra h
      exact hF ⟨hU, h⟩
    obtain ⟨E, hEU, hE, hdec⟩ := decodeOn_of_nearCode C S.s hU hnearD
    have hagree : ∀ i : Fin R, ∀ j ∈ S.U O tr \ E,
        O.tableau i.succ j = (fs i.succ).eval (C.D j) := by
      intro i j hj
      obtain ⟨cf, hcf, hcfj⟩ := hdec i
      have hrow0 : decodeOn C S.s (S.U O tr) (O.tableau i.succ) = some cf := by
        simpa [Rows.tableau] using hcf
      have hrow : decodeOn C S.s (Commit.U C S.s O tr) (O.tableau i.succ) = some cf := hrow0
      simp only [hfs, decodedPolys, Commit.decodedPolys, PolyTest.decodedPolys, hrow, Option.elim,
        RSCode.BerlekampWelch.eval_ofCoeffs]
      exact hcfj j hj
    have hclaim : ¬ (RowsHold (rows c.ctx) products (S.placement.sourceReadout fs) ∧
        S.pre.In (S.placement.sourceReadout fs)) := by
      have he : S.placement.sourceReadout fs = S.extract O tr :=
        (extractCells_eq S.placement S.s (S.U O tr) O.tableau).symm
      rw [he]
      exact fun h => hc (.inr h)
    by_cases hrows : RowsHold (rows c.ctx) products (S.placement.sourceReadout fs)
    · have hpre : ¬ S.pre.In (S.placement.sourceReadout fs) := fun h => hclaim ⟨hrows, h⟩
      obtain ⟨p, hp⟩ : ∃ p, S.placement.sourceReadout fs (S.pre.cell p) ∉ S.pre.E := by
        simpa [Ligero.MaskRow.PrefixCells.In] using hpre
      rw [ite_eq_right_of_eq_false _ _ (eq_false (Nat.pos_iff_ne_zero.mp p.pos))]
      refine le_trans ?_ (Nat.le_add_left _ _)
      set ρ' := (S.placement.source (S.pre.cell p)).1 with hρ'
      obtain ⟨i, hi⟩ : ∃ i : Fin R, i.succ = ρ' :=
        Fin.exists_succ_eq.mpr (S.placement.source_nonzero _)
      have hcoef : ∃ e, (fs ρ').coeff e ∉ S.pre.E := by
        by_contra hall
        push Not at hall
        apply hp
        show (fs ρ').eval (P.nodes (S.placement.source (S.pre.cell p)).2) ∈ S.pre.E
        rw [Polynomial.eval_eq_sum_range]
        exact Subfield.sum_mem _ fun e _ =>
          Subfield.mul_mem _ (hall e) (Subfield.pow_mem _ (S.node_mem p) _)
      have hag : Ligero.SubfieldTest.AgreesWithNonSubfield S.pre.E C.D C.k (S.U O tr \ E)
          (O.tableau ρ') (fs ρ') :=
        ⟨natDegree_lt_of_degree_lt C.k_pos (degree_decodedPolys_lt C S.s _ _ ρ'), hcoef,
          fun j hj => hi ▸ hagree i j hj⟩
      have hlt := Ligero.SubfieldTest.card_filter_mem_lt_of_agrees S.pre.E C.D_injective
        S.domain_mem hag
      have hlt' : ((S.U O tr \ E).filter fun j => O.tableau ρ' j ∈ S.pre.E).card < C.k := by
        convert hlt
      have hD : (((S.U O tr \ E).filter fun j => O.tableau ρ' j ∈ S.pre.E) ∪ E).card <
          C.k - 1 + S.s + 1 := by
        have := Finset.card_union_le ((S.U O tr \ E).filter fun j => O.tableau ρ' j ∈ S.pre.E) E
        omega
      have := Ligero.AgreementThreshold.card_filter_le_of_lt hD
        (p := fun q => S.accept rows c ch σ ρ msg r resp q = true) fun q hq s => by
          have hqG := (Finset.mem_filter.mp ((hacc q hq).2 s)).2
          by_cases hqE : q s ∈ E
          · exact Finset.mem_union_right _ hqE
          · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
              ⟨Finset.mem_sdiff.mpr ⟨hqG.1, hqE⟩, hqG.2.2 p⟩)
      have h2 : (Finset.univ.filter fun q : Ligero.Tableau.Query N S.t =>
          S.accept rows c ch σ ρ msg r resp q = true).card ≤
          (C.k - 1 + S.s + 1 - 1).descFactorial S.t := by
        convert this
      simpa using h2
    · -- the rows fail on the decoded polynomials: no query is accepted
      have hholds : ¬ Ligero.Tableau.Holds C P L fs := fun h =>
        hrows (rowsHold_of_formSystem S.placement products S.index _ h)
      have hres : ∃ l, residual P L fs l ≠ 0 := by
        rw [holds_iff_residual] at hholds
        push Not at hholds
        exact hholds
      have hsum : ∑ l, ch.2 l * residual P L fs l ≠ 0 := fun h => hb (.inl ⟨hF, hres, h⟩)
      have hc0 : ρ * target L ch.2 + σ ≠ S.trueSum rows c ch ρ := fun h =>
        hρ (.inl ⟨hF, hsum, h⟩)
      refine le_of_eq_of_le (Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr
        fun q _ hq => ?_)) (Nat.zero_le _)
      have hfin := (hacc q hq).1
      set W := S.weights L ch.1 ch.2 ρ
      set T := S.tables fs
      set wt : Fin (R + 1) → K := fun q => Fold.mle (W q) r
      set Estar : K[X] := ∑ q, Polynomial.C (wt q) * fs q
      set Epoly : K[X] := LigeroInterpolation.interpolate P.nodes resp
      -- the sent `E` agrees with `E*` at the accepted columns off the decoding errors
      have hEcol : ∀ j ∈ G \ E, Epoly.eval (C.D j) = Estar.eval (C.D j) := by
        intro j hj
        obtain ⟨hjG, hjE⟩ := Finset.mem_sdiff.mp hj
        have hjU := hGU hjG
        have hcol := (Finset.mem_filter.mp hjG).2.2.1
        rw [← hO, ← hL] at hcol
        have hmem : j ∈ S.U O tr \ E := Finset.mem_sdiff.mpr ⟨hjU, hjE⟩
        have hR : O.data S.rMask j = (fs S.rMask.succ).eval (C.D j) := hagree S.rMask j hmem
        have hR' : O.data S.rMask' j = (fs S.rMask'.succ).eval (C.D j) := hagree S.rMask' j hmem
        have hag : ∀ q : Fin (R + 1), (S.rowGamma ch.1 q +
            ρ * Fold.mle (CoordSumcheck.zeroExtend S.ν (cWeight L ch.2 q)) r) * O.tableau q j =
            (S.rowGamma ch.1 q + ρ * Fold.mle (CoordSumcheck.zeroExtend S.ν (cWeight L ch.2 q)) r) *
              (fs q).eval (C.D j) := by
          intro q
          refine Fin.cases ?_ (fun i => ?_) q
          · rw [hrow0, hm0, mul_zero, add_zero, zero_mul, zero_mul]
          · rw [hagree i j (Finset.mem_sdiff.mpr ⟨hjU, hjE⟩)]
        rw [LigeroInterpolation.eval_interpolate, hcol, Finset.sum_congr rfl fun q _ => hag q, hR,
          hR']
        simp only [Estar, eval_finsetSum, eval_mul, eval_C, wt, W, S.mle_weights, add_mul,
          Finset.sum_add_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
          Finset.mem_univ, ite_true]
        ring
      have hdegE : Epoly.degree < C.k := hdegE
      have hdegS : Estar.degree < C.k := by
        refine (degree_le_natDegree).trans_lt ?_
        have : Estar.natDegree ≤ C.k - 1 :=
          natDegree_sum_le_of_forall_le _ _ fun q _ => (natDegree_C_mul_le _ _).trans (by
            have : (fs q).natDegree < C.k := natDegree_lt_of_degree_lt C.k_pos
              (degree_decodedPolys_lt C S.s (S.U O tr) O.tableau q)
            omega)
        have := C.k_pos
        exact_mod_cast (show Estar.natDegree < C.k by omega)
      have hcard : C.k ≤ ((G \ E).image C.D).card := by
        rw [Finset.card_image_of_injective _ C.D_injective]
        have := Finset.le_card_sdiff E G
        have := S.decode_le_a
        omega
      have hEq : Epoly = Estar :=
        Polynomial.eq_of_degrees_lt_of_eval_finset_eq _
          (hdegE.trans_le (by exact_mod_cast hcard)) (hdegS.trans_le (by exact_mod_cast hcard))
          fun x hx => by
            obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
            exact hEcol j hj
      -- so the final check is the true final value, and the input claim the true sum
      have hlast : Fold.claims (ρ * target L ch.2 + σ) msg r (Fin.last S.ν) =
          ∑ q, Fold.mle (W q) r * Fold.mle (T q) r := by
        rw [hfin]
        have hnode : ∀ m, resp (cubePos P m) = Estar.eval (P.nodes (cubePos P m)) := fun m => by
          rw [← hEq, LigeroInterpolation.interpolate_eval P.nodes_injective]
        simp only [hnode, Estar, eval_finsetSum, eval_mul, eval_C, Finset.mul_sum, T, tables,
          Fold.mle_zeroExtend S.card_witness_le]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun m _ => by ring
      rcases Fold.sound W T _ msg r hlast with h | ⟨j, hj⟩
      · exact hc0 h
      · exact hr j (.inl ⟨hF, hj⟩)
  have h := Ligero.AgreementThreshold.card_le_fraction S.t_le key
  refine h.trans_eq ?_
  unfold columnError columnErrorOf
  split_ifs <;> simp

/-! ### The events at each challenge -/

section Events

variable {c : Input Ctx K N R C.k S.s}

omit [Fintype ι] [Fintype Q] [Fintype Lin] [Fintype K] [DecidableEq K] [Fintype Ch₁]
  [Inhabited Ch₁] in
/-- Challenges at different moves differ. -/
theorem idx_ne {i i' : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).ChallengeIdx}
    (h : i.1.val ≠ i'.1.val) : i ≠ i' := fun e => h (by rw [e])

variable (tr : Full K Ch₁ N S.nW nL C.k S.t S.ν)

omit [Fintype Ch₁] [Inhabited Ch₁] [Fintype Lin] [Fintype K] in
/-- The event at `(γ, α)`: a false claim and a bad `(γ, α)`. -/
theorem bad_test : S.bad rows (idxTest K Ch₁ N S.nW nL C.k S.t S.ν) c tr ↔
    ¬ S.Claim rows c ∧ S.TestBad rows c (testOf tr) := by
  refine ⟨fun ⟨hc, h⟩ => ⟨hc, ?_⟩, fun ⟨hc, h⟩ => ⟨hc, .inl ⟨rfl, h⟩⟩⟩
  rcases h with ⟨-, h⟩ | ⟨he, -⟩ | ⟨j, he, -⟩ | ⟨he, -⟩
  · exact h
  · exact absurd he (idx_ne S (by simp only [idxTest_val, idxRho_val]; omega))
  · exact absurd he (idx_ne S (by simp only [idxTest_val, idxRound_val]; omega))
  · exact absurd he (idx_ne S (by simp only [idxTest_val, idxQuery_val]; omega))

omit [Fintype Ch₁] [Inhabited Ch₁] [Fintype Lin] [Fintype K] in
/-- The event at `ρ`: a false claim and a bad `ρ`. -/
theorem bad_rho : S.bad rows (idxRho K Ch₁ N S.nW nL C.k S.t S.ν) c tr ↔
    ¬ S.Claim rows c ∧ S.RhoBad rows c (testOf tr) (sigmaOf tr) (rhoOf tr) := by
  refine ⟨fun ⟨hc, h⟩ => ⟨hc, ?_⟩, fun ⟨hc, h⟩ => ⟨hc, .inr (.inl ⟨rfl, h⟩)⟩⟩
  rcases h with ⟨he, -⟩ | ⟨-, h⟩ | ⟨j, he, -⟩ | ⟨he, -⟩
  · exact absurd he (idx_ne S (by simp only [idxTest_val, idxRho_val]; omega))
  · exact h
  · exact absurd he (idx_ne S (by simp only [idxRho_val, idxRound_val]; omega))
  · exact absurd he (idx_ne S (by simp only [idxRho_val, idxQuery_val]; omega))

omit [Fintype Ch₁] [Inhabited Ch₁] [Fintype Lin] [Fintype K] in
/-- The event at round `j`: a false claim and a bad round `j`. -/
theorem bad_round (j : Fin S.ν) : S.bad rows (idxRound K Ch₁ N S.nW nL C.k S.t S.ν j) c tr ↔
    ¬ S.Claim rows c ∧ S.RoundBad rows c (testOf tr) (sigmaOf tr) (rhoOf tr) (msgsOf S.val tr)
      (pointOf S.val tr) j := by
  refine ⟨fun ⟨hc, h⟩ => ⟨hc, ?_⟩, fun ⟨hc, h⟩ => ⟨hc, .inr (.inr (.inl ⟨j, rfl, h⟩))⟩⟩
  rcases h with ⟨he, -⟩ | ⟨he, -⟩ | ⟨j', he, h⟩ | ⟨he, -⟩
  · exact absurd he (idx_ne S (by simp only [idxTest_val, idxRound_val]; omega))
  · exact absurd he (idx_ne S (by simp only [idxRho_val, idxRound_val]; omega))
  · have hv := congrArg (fun i => i.1.val) he
    simp only [idxRound_val] at hv
    obtain rfl : j = j' := Fin.ext (by omega)
    exact h
  · exact absurd he (idx_ne S (by
      have := j.isLt; simp only [idxRound_val, idxQuery_val, roundLength_eq]; omega))

omit [Fintype Ch₁] [Inhabited Ch₁] [Fintype Lin] [Fintype K] in
/-- The event at the query: a false claim, no earlier bad challenge, and acceptance. -/
theorem bad_query : S.bad rows (idxQuery K Ch₁ N S.nW nL C.k S.t S.ν) c tr ↔ ¬ S.Claim rows c ∧
    ¬ S.TestBad rows c (testOf tr) ∧ ¬ S.RhoBad rows c (testOf tr) (sigmaOf tr) (rhoOf tr) ∧
    (∀ j, ¬ S.RoundBad rows c (testOf tr) (sigmaOf tr) (rhoOf tr) (msgsOf S.val tr)
      (pointOf S.val tr) j) ∧ S.verdict rows c tr = true := by
  refine ⟨fun ⟨hc, h⟩ => ⟨hc, ?_⟩, fun ⟨hc, h⟩ => ⟨hc, .inr (.inr (.inr ⟨rfl, h⟩))⟩⟩
  rcases h with ⟨he, -⟩ | ⟨he, -⟩ | ⟨j, he, -⟩ | ⟨-, h⟩
  · exact absurd he (idx_ne S (by simp only [idxTest_val, idxQuery_val]; omega))
  · exact absurd he (idx_ne S (by simp only [idxRho_val, idxQuery_val]; omega))
  · exact absurd he (idx_ne S (by
      have := j.isLt; simp only [idxRound_val, idxQuery_val, roundLength_eq]; omega))
  · exact h

variable {tr} {tr' : Full K Ch₁ N S.nW nL C.k S.t S.ν}

omit [Fintype Ch₁] [Inhabited Ch₁] [Fintype ι] [Fintype Q] [Fintype Lin] [Fintype K]
  [DecidableEq K] in
/-- Transcripts agreeing through position `3 + roundLength ν` have the same values, except the
query. -/
theorem values_congr (h : ∀ p, p.val ≤ 3 + roundLength S.ν → tr p = tr' p) :
    testOf tr = testOf tr' ∧ sigmaOf tr = sigmaOf tr' ∧ rhoOf tr = rhoOf tr' ∧
      msgsOf S.val tr = msgsOf S.val tr' ∧ pointOf S.val tr = pointOf S.val tr' ∧
      responseOf tr = responseOf tr' := by
  have hν : ∀ v : Fin S.ν, 3 + (2 * v.val + 1) ≤ 3 + roundLength S.ν := fun v => by
    have := v.isLt; rw [roundLength_eq]; omega
  exact ⟨testOf_congr fun p hp => h p (by omega), sigmaOf_congr fun p hp => h p (by omega),
    rhoOf_congr fun p hp => h p (by omega),
    funext fun v => msgsOf_congr _ v fun p hp => h p (by have := hν v; omega),
    funext fun v => pointOf_congr _ v fun p hp => h p ((hp.trans (hν v))),
    responseOf_congr h⟩

end Events

omit [Fintype Ch₁] [Inhabited Ch₁] [Fintype Lin] [Fintype K] in
/-- **Causality**: the event at each challenge reads only the entries through that challenge. -/
theorem causal :
    TranscriptEventReduction.Causal (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν) (S.bad rows) := by
  intro i c tr tr' h
  rcases challengeIdx_cases K Ch₁ N S.nW nL C.k S.t i with rfl | rfl | ⟨j, rfl⟩ | rfl
  · rw [idxTest_val] at h
    rw [bad_test, bad_test, testOf_congr h]
  · rw [idxRho_val] at h
    rw [bad_rho, bad_rho, testOf_congr fun p hp => h p (by omega),
      sigmaOf_congr fun p hp => h p (by omega), rhoOf_congr h]
  · rw [idxRound_val] at h
    rw [bad_round, bad_round, testOf_congr fun p hp => h p (by omega),
      sigmaOf_congr fun p hp => h p (by omega), rhoOf_congr fun p hp => h p (by omega),
      S.roundBad_congr rows c _ _ _ j
        (fun v hv => msgsOf_congr _ v fun p hp => h p (by have : v.val ≤ j.val := hv; omega))
        (fun v hv => pointOf_congr _ v fun p hp => h p (by have : v.val ≤ j.val := hv; omega))]
  · rw [idxQuery_val] at h
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := S.values_congr fun p hp => h p (by omega)
    have hq : queryOf tr = queryOf tr' := by rw [queryOf_eq, queryOf_eq, h _ le_rfl]
    rw [bad_query, bad_query, verdict, verdict, h1, h2, h3, h4, h5, h6, hq]

omit [Fintype Ch₁] [Inhabited Ch₁] [Fintype Lin] [Fintype K] in
/-- **Deterministic soundness**: an accepted transcript gives the claim or an event at some
challenge. -/
theorem sound_of_verdict (c : Input Ctx K N R C.k S.s) (tr : Full K Ch₁ N S.nW nL C.k S.t S.ν)
    (hv : S.verdict rows c tr = true) : S.Claim rows c ∨ ∃ i, S.bad rows i c tr := by
  by_cases hc : S.Claim rows c
  · exact .inl hc
  refine .inr ?_
  by_cases h1 : S.TestBad rows c (testOf tr)
  · exact ⟨_, (S.bad_test rows tr).mpr ⟨hc, h1⟩⟩
  by_cases h2 : S.RhoBad rows c (testOf tr) (sigmaOf tr) (rhoOf tr)
  · exact ⟨_, (S.bad_rho rows tr).mpr ⟨hc, h2⟩⟩
  by_cases h3 : ∃ j, S.RoundBad rows c (testOf tr) (sigmaOf tr) (rhoOf tr) (msgsOf S.val tr)
      (pointOf S.val tr) j
  · obtain ⟨j, hj⟩ := h3
    exact ⟨_, (S.bad_round rows tr j).mpr ⟨hc, hj⟩⟩
  push Not at h3
  exact ⟨_, (S.bad_query rows tr).mpr ⟨hc, h1, h2, h3, hv⟩⟩

/-- **A full transcript with the challenge of round `i` replaced by `x`.** -/
def upd (tr : Full K Ch₁ N S.nW nL C.k S.t S.ν)
    (i : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).ChallengeIdx)
    (x : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Challenge i) : Full K Ch₁ N S.nW nL C.k S.t S.ν :=
  Function.update tr i.1 x

omit [Fintype ι] [Fintype Q] [Fintype Lin] [Fintype K] [DecidableEq K] [Fintype Ch₁]
  [Inhabited Ch₁] in
/-- A replaced transcript agrees with the original before the replaced challenge. -/
theorem upd_agrees (tr : Full K Ch₁ N S.nW nL C.k S.t S.ν)
    (i : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).ChallengeIdx)
    (x : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Challenge i) {l : ℕ} (hl : l < i.1.val) :
    ∀ p, p.val ≤ l → S.upd tr i x p = tr p :=
  update_agrees tr i.1 x hl

variable {S} in
omit [Fintype ι] [Fintype Q] [Fintype Lin] [Fintype K] [DecidableEq K] [Fintype Ch₁]
  [Inhabited Ch₁] in
/-- The replaced challenge `(γ, α)`. -/
theorem testOf_upd (tr : Full K Ch₁ N S.nW nL C.k S.t S.ν)
    (x : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Challenge (idxTest K Ch₁ N S.nW nL C.k S.t S.ν)) :
    testOf (S.upd tr _ x) = cast (idxTest_type K Ch₁ N S.nW nL C.k S.t S.ν) x :=
  (testOf_eq _).trans (congrArg _ (Function.update_self _ _ _))

variable {S} in
omit [Fintype ι] [Fintype Q] [Fintype Lin] [Fintype K] [DecidableEq K] [Fintype Ch₁]
  [Inhabited Ch₁] in
/-- The replaced challenge `ρ`. -/
theorem rhoOf_upd (tr : Full K Ch₁ N S.nW nL C.k S.t S.ν)
    (x : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Challenge (idxRho K Ch₁ N S.nW nL C.k S.t S.ν)) :
    rhoOf (S.upd tr _ x) = cast (idxRho_type K Ch₁ N S.nW nL C.k S.t S.ν) x :=
  (rhoOf_eq _).trans (congrArg _ (Function.update_self _ _ _))

variable {S} in
omit [Fintype ι] [Fintype Q] [Fintype Lin] [Fintype K] [DecidableEq K] [Fintype Ch₁]
  [Inhabited Ch₁] in
/-- The replaced column query. -/
theorem queryOf_upd (tr : Full K Ch₁ N S.nW nL C.k S.t S.ν)
    (x : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Challenge (idxQuery K Ch₁ N S.nW nL C.k S.t S.ν)) :
    queryOf (S.upd tr _ x) = cast (idxQuery_type K Ch₁ N S.nW nL C.k S.t S.ν) x :=
  (queryOf_eq _).trans (congrArg _ (Function.update_self _ _ _))

omit [Inhabited Ch₁] in
/-- **The count at each challenge**: replacing the challenge of round `i` in any full transcript
makes that round's event true for at most an `error i` fraction of values. -/
theorem count [DecidableEq Ch₁] (c : Input Ctx K N R C.k S.s)
    (i : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).ChallengeIdx)
    (tr : Full K Ch₁ N S.nW nL C.k S.t S.ν)
    [DecidablePred fun x : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Challenge i =>
      S.bad rows i c (S.upd tr i x)] :
    ((Finset.univ.filter fun x : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Challenge i =>
        S.bad rows i c (S.upd tr i x)).card : ℝ≥0) ≤
      S.error i * Fintype.card ((proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Challenge i) := by
  classical
  rcases challengeIdx_cases K Ch₁ N S.nW nL C.k S.t i with rfl | rfl | ⟨j, rfl⟩ | rfl
  · have hx : ∀ x, S.bad rows (idxTest K Ch₁ N S.nW nL C.k S.t S.ν) c
        (S.upd tr (idxTest K Ch₁ N S.nW nL C.k S.t S.ν) x) ↔
        ¬ S.Claim rows c ∧ S.TestBad rows c (cast (idxTest_type K Ch₁ N S.nW nL C.k S.t S.ν) x) :=
      fun x => by
        rw [bad_test, testOf_upd]
    rw [show S.error (idxTest K Ch₁ N S.nW nL C.k S.t S.ν) = Commit.testError K from
      (appendError_inl _ _ _).trans (appendError_inl _ _ _)]
    have hP : ((Finset.univ.filter fun ch => ¬ S.Claim rows c ∧ S.TestBad rows c ch).card : ℝ≥0) ≤
        Commit.testError K * Fintype.card (TestChallenge K S.nW nL) := by
      by_cases hc : S.Claim rows c
      · simp [hc]
      · have h12 : (1 / Fintype.card K : ℝ≥0) ≤ Commit.testError K := by
          rw [Commit.testError]
          gcongr
          norm_num
        simpa [hc] using (S.test_count rows c hc).trans
          (mul_le_mul_of_nonneg_right h12 (by positivity))
    exact card_filter_le_of_cast (idxTest_type K Ch₁ N S.nW nL C.k S.t S.ν) _ _
      (fun x hq => (hx x).mp hq) hP
  · have hx : ∀ x, S.bad rows (idxRho K Ch₁ N S.nW nL C.k S.t S.ν) c
        (S.upd tr (idxRho K Ch₁ N S.nW nL C.k S.t S.ν) x) ↔
        ¬ S.Claim rows c ∧ S.RhoBad rows c (testOf tr) (sigmaOf tr)
          (cast (idxRho_type K Ch₁ N S.nW nL C.k S.t S.ν) x) := fun x => by
      have hag := S.upd_agrees tr (idxRho K Ch₁ N S.nW nL C.k S.t S.ν) x (l := 1)
        (by rw [idxRho_val]; omega)
      rw [bad_rho, rhoOf_upd,
        testOf_congr fun p hp => hag p (by omega), sigmaOf_congr hag]
    rw [show S.error (idxRho K Ch₁ N S.nW nL C.k S.t S.ν) = 1 / Fintype.card K from
      (appendError_inl _ _ _).trans ((appendError_inr _ _ _).trans (appendError_inr _ _ _))]
    have hP : ((Finset.univ.filter fun ρ =>
        ¬ S.Claim rows c ∧ S.RhoBad rows c (testOf tr) (sigmaOf tr) ρ).card : ℝ≥0) ≤
        1 / Fintype.card K * Fintype.card K := by
      refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun ρ hρ => ?_))
        (S.rho_count rows c (testOf tr) (sigmaOf tr))
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      exact hρ.2
    exact card_filter_le_of_cast (idxRho_type K Ch₁ N S.nW nL C.k S.t S.ν) _ _
      (fun x hq => (hx x).mp hq) hP
  · obtain ⟨e, he⟩ :=
      exists_pointOf_eq (N := N) (nW := S.nW) (nL := nL) (k := C.k) (t := S.t) S.val j
    have hv := idxRound_val K Ch₁ N S.nW nL C.k S.t S.ν j
    have hx : ∀ x, S.bad rows (idxRound K Ch₁ N S.nW nL C.k S.t S.ν j) c
        (S.upd tr (idxRound K Ch₁ N S.nW nL C.k S.t S.ν j) x) ↔
        ¬ S.Claim rows c ∧ S.RoundBad rows c (testOf tr) (sigmaOf tr) (rhoOf tr) (msgsOf S.val tr)
          (Function.update (pointOf S.val tr) j (e x)) j := fun x => by
      have hag := S.upd_agrees tr (idxRound K Ch₁ N S.nW nL C.k S.t S.ν j) x
        (l := 3 + 2 * j.val) (by omega)
      rw [bad_round, testOf_congr fun p hp => hag p (by omega),
        sigmaOf_congr fun p hp => hag p (by omega), rhoOf_congr fun p hp => hag p (by omega)]
      refine and_congr Iff.rfl (S.roundBad_congr rows c _ _ _ j
        (fun v hv' => msgsOf_congr _ v fun p hp => hag p (by
          have : v.val ≤ j.val := hv'; omega))
        (fun v hv' => ?_))
      rcases eq_or_lt_of_le hv' with rfl | hlt
      · rw [Function.update_self, he]
        exact congrArg e (Function.update_self _ _ _)
      · rw [Function.update_of_ne hlt.ne]
        exact pointOf_congr _ v fun p hp => hag p (by have : v.val < j.val := hlt; omega)
    rw [show S.error (idxRound K Ch₁ N S.nW nL C.k S.t S.ν j) =
        roundError K Ch₁ S.ν (evalChallenge K Ch₁ S.ν j) from
      (appendError_inr _ _ _).trans (appendError_inl _ _ _),
      roundError_eq (N := N) (nW := S.nW) (nL := nL) (k := C.k) (t := S.t)]
    refine le_trans (Nat.cast_le.mpr (Finset.card_le_card fun x hx' => ?_))
      (S.round_count rows e c (testOf tr) (sigmaOf tr) (rhoOf tr) (msgsOf S.val tr)
        (pointOf S.val tr) j)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx' ⊢
    exact ((hx x).mp hx').2
  · have hv := idxQuery_val K Ch₁ N S.nW nL C.k S.t S.ν
    have hx : ∀ x, S.bad rows (idxQuery K Ch₁ N S.nW nL C.k S.t S.ν) c
        (S.upd tr (idxQuery K Ch₁ N S.nW nL C.k S.t S.ν) x) ↔
        (¬ S.Claim rows c ∧ ¬ S.TestBad rows c (testOf tr) ∧
          ¬ S.RhoBad rows c (testOf tr) (sigmaOf tr) (rhoOf tr) ∧
          ∀ j, ¬ S.RoundBad rows c (testOf tr) (sigmaOf tr) (rhoOf tr) (msgsOf S.val tr)
            (pointOf S.val tr) j) ∧
          S.accept rows c (testOf tr) (sigmaOf tr) (rhoOf tr) (msgsOf S.val tr) (pointOf S.val tr)
            (responseOf tr) (cast (idxQuery_type K Ch₁ N S.nW nL C.k S.t S.ν) x) = true :=
        fun x => by
      obtain ⟨h1, h2, h3, h4, h5, h6⟩ := S.values_congr
        (S.upd_agrees tr (idxQuery K Ch₁ N S.nW nL C.k S.t S.ν) x
          (l := 3 + roundLength S.ν) (by omega))
      rw [bad_query, verdict, h1, h2, h3, h4, h5, h6, queryOf_upd]
      exact ⟨fun ⟨a, b, c, d, e⟩ => ⟨⟨a, b, c, d⟩, e⟩, fun ⟨⟨a, b, c, d⟩, e⟩ => ⟨a, b, c, d, e⟩⟩
    rw [show S.error (idxQuery K Ch₁ N S.nW nL C.k S.t S.ν) = S.columnError from
      (appendError_inr _ _ _).trans ((appendError_inr _ _ _).trans (appendError_inr _ _ _))]
    by_cases hall : ¬ S.Claim rows c ∧ ¬ S.TestBad rows c (testOf tr) ∧
        ¬ S.RhoBad rows c (testOf tr) (sigmaOf tr) (rhoOf tr) ∧
        ∀ j, ¬ S.RoundBad rows c (testOf tr) (sigmaOf tr) (rhoOf tr) (msgsOf S.val tr)
          (pointOf S.val tr) j
    · exact card_filter_le_of_cast (idxQuery_type K Ch₁ N S.nW nL C.k S.t S.ν) _ _
        (fun x hx' => ((hx x).mp hx').2)
        (S.query_count rows c hall.1 _ hall.2.1 _ _ hall.2.2.1 _ _ hall.2.2.2 _)
    · rw [Finset.filter_false_of_mem fun x _ h => hall ((hx x).mp h).1, Finset.card_empty,
        Nat.cast_zero]
      positivity

/-- The full transcripts' entries are inhabited (for the completion of a prefix by defaults). -/
@[instance_reducible] noncomputable def inhabited :
    ∀ i, Inhabited ((proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Type i) := by
  letI : Inhabited K := ⟨0⟩
  letI : Inhabited Ch₁ := Classical.inhabited_of_nonempty inferInstance
  letI : Inhabited (Ligero.Tableau.Query N S.t) :=
    Classical.inhabited_of_nonempty (Ligero.Tableau.Query.nonempty_of_le S.t_le)
  exact appendInhabited
    (appendInhabited one_inhabited (appendInhabited one_inhabited one_inhabited))
    (appendInhabited (evalRounds_inhabited K Ch₁ S.ν) (appendInhabited one_inhabited one_inhabited))

/-- **Soundness of mode Eval** on the prefix condition: the commit event (`Commit.commitEvent`), and
the proof phase round-by-round sound relative to "the batching challenge was rank-bad, or the rows
and the prefix condition hold on the extracted cells", with the errors `error`. -/
noncomputable def sound [DecidableEq Ch₁] :
    (S.commitProve rows).SoundOn S.pre.In (fun _ => S.commitError) S.error where
  commitEvent := S.commitEvent
  commitEvent_bound := S.commitEvent_bound
  proof :=
    letI := S.inhabited
    (TranscriptEventReduction.reduction (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν) (S.bad rows)
      (S.causal rows) (S.Claim rows) (fun c tr => S.verdict rows c tr = true) S.error
      (fun c i tr => by classical exact S.count rows c i tr)
      (S.sound_of_verdict rows)).toClaimProof
  V_eq _ _ := Bool.decide_eq_true
  claim_iff _ := or_congr_left (Commit.eventOccurs_iff C S.s).symm

end Setup

end GordieHowe.PolyTest.Eval
