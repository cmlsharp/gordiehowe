-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.PolyTest.Decoded
public import GordieHowe.ProofSystem.PolyTest.Constraint
public import GordieHowe.ProofSystem.FieldProof.CommitProve
public import GordieHowe.ProofSystem.Ligero.Preparation
public import GordieHowe.ProofSystem.Ligero.MaskRow.Basic

@[expose] public section

/-!
# The commit phase of the polynomial opening test

The commit phase of the evaluation test (`PolyTest.Eval`):

* **the oracle message** (`Commit.Rows`): the mask row `f*` of the batching and the data rows, with
  their columns (`Commit.Column`) as leaves;
* **the commit rounds** (`Commit.commitSpec`): a polynomial batching challenge `B` of degree
  `≤ s` per row other than `f*`, and the response `H1`, a polynomial of degree `< k + s`, with
  their transcripts (`Commit.commitTranscript`) and the honest rounds
  (`Commit.honestCommitRounds`);
* **the challenge of the proof phase's batchings** (`Commit.TestChallenge`): `γ` per witness row
  and `α` per prepared linear row, with its error `Commit.testError`.

Without a setup: the agreement set `U` where `H1` agrees with the first
batching, the cells extracted from it (`Commit.extract`) and the decoded rows
(`Commit.decodedPolys`), the commit event (a rank-bad `B`) with its bound `Commit.commitError`,
and the claim of the proof phase (`Commit.Claim`).
-/

namespace GordieHowe.PolyTest.Commit

open IOP Polynomial ProtocolSpec
open scoped NNReal

/-! ### The oracle message -/

/-- **The committed rows**: the mask row `fstar` of the batching and the `R` data rows. -/
@[ext] structure Rows (F : Type) (N R : ℕ) where
  /-- The mask row of the batching. -/
  fstar : Fin N → F
  /-- The data rows. -/
  data : RSCode.Matrix F R N

/-- **A column of the committed rows**: the entries of `fstar` and the data rows. -/
@[ext] structure Column (F : Type) (R : ℕ) where
  /-- The entry of `fstar`. -/
  fstar : F
  /-- The entries of the data rows. -/
  data : Fin R → F

namespace Rows

variable {F : Type} {N R : ℕ}

/-- The column `j` of the committed rows. -/
def column (O : Rows F N R) (j : Fin N) : Column F R :=
  ⟨O.fstar j, fun i => O.data i j⟩

/-- The committed rows with the given columns. -/
def ofColumns (l : Fin N → Column F R) : Rows F N R :=
  ⟨fun j => (l j).fstar, fun i j => (l j).data i⟩

/-- The columns determine the committed rows. -/
theorem column_injective : Function.Injective (column (F := F) (N := N) (R := R)) :=
  fun _ _ h => Rows.ext (funext fun j => congrArg Column.fstar (congrFun h j))
    (funext fun i => funext fun j => congrFun (congrArg Column.data (congrFun h j)) i)

/-- The committed rows with given columns have those columns. -/
theorem column_ofColumns (l : Fin N → Column F R) : (ofColumns l).column = l := rfl

/-- **The tableau the linear constraints read**: `fstar` at row `0`, read by no linear
coefficient (`Ligero.Tableau.LinearSystem.ildt_zero`), then the data rows. -/
def tableau (O : Rows F N R) : RSCode.Matrix F (R + 1) N :=
  Fin.cons O.fstar O.data

end Rows

/-! ### The rounds -/

variable (F : Type) [Field F] (R k s : ℕ)


/-- **The commit rounds**: the batching challenge (for each data row, the `s + 1` coefficients of
its polynomial) and the response `H1` (the `k + s` coefficients of a polynomial
of degree `< k + s`). -/
abbrev commitSpec : ProtocolSpec 2 where
  dir i := if i.val = 0 then .V_to_P else .P_to_V
  «Type» i := match i.val with
    | 0 => Fin R → Fin (s + 1) → F
    | _ => Fin (k + s) → F

/-- The full transcript of the commit rounds. -/
abbrev CommitRounds : Type := (commitSpec F R k s).Transcript (Fin.last 2)

/-- The batching challenge round. -/
def batchIdx : (commitSpec F R k s).ChallengeIdx := ⟨0, rfl⟩

/-- The commit rounds' challenge types are finite. -/
instance [Fintype F] (i : (commitSpec F R k s).ChallengeIdx) :
    Fintype ((commitSpec F R k s).Challenge i) := by
  obtain ⟨⟨n, hn⟩, hi⟩ := i
  match n, hn, hi with
  | 0, _, _ => exact inferInstanceAs (Fintype (Fin R → Fin (s + 1) → F))
  | n + 1, _, hi => exact absurd hi (by simp)

/-- The commit rounds' challenge types have decidable equality. -/
instance [DecidableEq F] (i : (commitSpec F R k s).ChallengeIdx) :
    DecidableEq ((commitSpec F R k s).Challenge i) := by
  obtain ⟨⟨n, hn⟩, hi⟩ := i
  match n, hn, hi with
  | 0, _, _ => exact inferInstanceAs (DecidableEq (Fin R → Fin (s + 1) → F))
  | n + 1, _, hi => exact absurd hi (by simp)

/-- The commit rounds' challenge types are nonempty. -/
instance (i : (commitSpec F R k s).ChallengeIdx) :
    Nonempty ((commitSpec F R k s).Challenge i) := by
  obtain ⟨⟨n, hn⟩, hi⟩ := i
  match n, hn, hi with
  | 0, _, _ => exact inferInstanceAs (Nonempty (Fin R → Fin (s + 1) → F))
  | n + 1, _, hi => exact absurd hi (by simp)

/-- The commit rounds' default challenges: `0`. -/
instance (i : (commitSpec F R k s).ChallengeIdx) :
    Inhabited ((commitSpec F R k s).Challenge i) := by
  obtain ⟨⟨n, hn⟩, hi⟩ := i
  match n, hn, hi with
  | 0, _, _ => exact ⟨(0 : Fin R → Fin (s + 1) → F)⟩
  | n + 1, _, hi => exact absurd hi (by simp)

variable (nW nL : ℕ) in
/-- **The challenge of the proof phase**: `γ`, one scalar per witness row (the coefficients of the
witness rows in the response `E`), and `α`, one scalar per prepared linear row. -/
abbrev TestChallenge : Type := (Fin nW → F) × (Fin nL → F)

variable {F R k s}

/-- The batching challenge of the commit rounds. -/
def batchOf (tr : CommitRounds F R k s) : Fin R → Fin (s + 1) → F := tr ⟨0, by decide⟩

/-- The response `H1` of the commit rounds. -/
def h1Of (tr : CommitRounds F R k s) : Fin (k + s) → F := tr ⟨1, by decide⟩

/-- **The commit rounds from their two entries**: the batching challenge and `H1`. -/
def commitTranscript (B : Fin R → Fin (s + 1) → F) (h : Fin (k + s) → F) :
    CommitRounds F R k s :=
  fun i => match i with
    | ⟨0, _⟩ => B
    | ⟨1, _⟩ => h

omit [Field F] in
/-- The commit rounds draw one challenge, the batching challenge. -/
theorem commitIdx_eq (i : (commitSpec F R k s).ChallengeIdx) : i = batchIdx F R k s := by
  obtain ⟨⟨n, hn⟩, hi⟩ := i
  match n, hn, hi with
  | 0, _, _ => rfl
  | n + 1, _, hi => exact absurd hi (by simp)

/-- **The honest commit rounds**: the batching challenge and the response `f B` to it. -/
def honestCommitRounds [Fintype F] (f : (Fin R → Fin (s + 1) → F) → Fin (k + s) → F) :
    CausalTranscript (commitSpec F R k s) where
  transcript ch := commitTranscript (ch (batchIdx F R k s)) (f (ch (batchIdx F R k s)))
  challenge ch i := by
    obtain rfl := commitIdx_eq i
    rfl
  causal i ch ch' h := by
    obtain ⟨⟨i, hi⟩, hd⟩ := i
    match i, hi, hd with
    | 0, _, h0 => exact absurd h0 (by simp)
    | 1, _, _ => exact congrArg f (h (batchIdx F R k s) (Fin.mk_lt_mk.mpr Nat.zero_lt_one))

variable (F) in
/-- **The test error** of the challenge `(γ, α)`: `2 / |F|`, the implementation's charge. The
test's bad set is at most a `1 / |F|` fraction (`PolyTest.Eval.Setup.test_count`): one affine
hyperplane of `α` when the rows are near the code (`PolyTest.card_alphaBadOffset_mul_le`), one of
`γ` when they are not (`PolyTest.exists_normal_of_not_nearCode`,
`PolyTest.card_filter_dot_eq_mul_le`). -/
noncomputable def testError [Fintype F] : ℝ≥0 := 2 / Fintype.card F

/-! ### The commit phase without a setup -/

variable {F : Type} [Field F] {N R nL : ℕ} {ι Q Lin : Type} [Fintype ι] [Fintype Q] [Fintype Lin]
  (C : RSCode F N) {P : Ligero.Tableau.Parameters (R := R) (nQ := 0) C}

/-- **The prepared linear system** of the affine rows `rows` at the placement `A`
(`Ligero.Preparation.formSystem`). -/
def linearSystem (A : Ligero.Preparation.Placement C P ι Q)
    (products : Ligero.Routing.ProductLayout ι Q)
    (index : Fin nL ≃ Ligero.Routing.PreparedRow Lin Q)
    (rows : Lin → AffineForm F ι) : Ligero.Tableau.LinearSystem (nL := nL) C P :=
  Ligero.Preparation.formSystem A products index rows

/-- **The input of the proof phase**: the context, the committed rows and the commit rounds. -/
abbrev Input (Ctx : Type) (F : Type) [Field F] (N R k s : ℕ) : Type :=
  FieldProof.CommitProve.Input Ctx (Rows F N R) (CommitRounds F R k s)

variable [Fintype F] [DecidableEq F]

/-- **The agreement set of the commit phase**: the columns where `H1` agrees with the batching
of the committed rows, at batching degree `s`. -/
def U (s : ℕ) (O : Rows F N R) (tr : CommitRounds F R C.k s) : Finset (Fin N) :=
  agreement C O.data O.fstar (batchOf tr) (h1Of tr)

/-- **The cells extracted from the commit phase**: each cell's row decoded on `U` with up to `s`
errors (`PolyTest.extractCells`), evaluated at the cell's message node; `0` for a row that does not
decode. It reads neither the test challenge nor the proof phase.

Running time: the agreement set is one pass over the `N` columns (`R` multiplications and a
polynomial evaluation of degree `< k + s` each); then `R + 1` decodings on at most `N` points,
each `O(N³)` field operations, stored once; each cell is one evaluation of degree `< k`. In total
`O(N · (R + k + s) + R · N³ + |ι| · k)`. This running time is argued here, not proved in Lean. -/
def extract (A : Ligero.Preparation.Placement C P ι Q) (s : ℕ) (O : Rows F N R)
    (tr : CommitRounds F R C.k s) : ι → F :=
  extractCells A s (U C s O tr) O.tableau

/-- **The decoded row polynomials**: each row of the tableau decoded on `U`
(`PolyTest.decodedPolys`). -/
noncomputable def decodedPolys (s : ℕ) (O : Rows F N R) (tr : CommitRounds F R C.k s) :
    Fin (R + 1) → F[X] :=
  PolyTest.decodedPolys C s (U C s O tr) O.tableau

/-- **The commit error**: `C(N, k + 2s + 1) / |F| ^ (s + 1)`, the rank-bad batching challenges
(`PolyTest.card_rankBad_mul_le`). -/
noncomputable def commitError (s : ℕ) : ℝ≥0 :=
  (N.choose (C.k + 2 * s + 1) : ℝ≥0) / (Fintype.card F : ℝ≥0) ^ (s + 1)

/-- **The commit event**: the batching challenge is rank-bad for the data rows, with mask
`fstar`. -/
def commitEvent (s : ℕ) (i : (commitSpec F R C.k s).ChallengeIdx) (O : Rows F N R)
    (tr : (commitSpec F R C.k s).Transcript i.1.succ) : Prop :=
  RankBad C s O.data O.fstar (tr ⟨0, Nat.succ_pos _⟩)

omit [Fintype ι] [Fintype Q] [Fintype Lin] [DecidableEq F] in
/-- The commit event has probability at most `commitError`. -/
theorem commitEvent_bound (s : ℕ) (hN : C.k + s ≤ N) :
    (commitSpec F R C.k s).EventBound (commitEvent C s) fun _ => commitError C s := by
  classical
  intro i O tr
  obtain ⟨⟨n, hn⟩, hi⟩ := i
  match n, hn, hi with
  | n + 1, _, hi => exact absurd hi (by simp)
  | 0, _, _ =>
    rw [← card_le_iff_probUniform_le]
    have h := card_rankBad_mul_le C s O.data O.fstar hN
    have hcard : Nat.card (Fin R → Fin (s + 1) → F) =
        Fintype.card F ^ (R * (s + 1)) := by
      simp [← pow_mul, Nat.mul_comm]
    rw [Fintype.card_eq_nat_card]
    erw [hcard]
    rw [commitError, div_mul_eq_mul_div,
      le_div_iff₀ (pow_pos (by exact_mod_cast Fintype.card_pos) _)]
    exact_mod_cast h

omit [Fintype ι] [Fintype Q] [Fintype Lin] [Fintype F] [DecidableEq F] in
/-- **The commit phase was bad exactly when the batching challenge is rank-bad.** -/
theorem eventOccurs_iff (s : ℕ) {O : Rows F N R} {tr : CommitRounds F R C.k s} :
    EventOccurs (commitEvent C s) O tr ↔ RankBad C s O.data O.fstar (batchOf tr) := by
  constructor
  · rintro ⟨⟨⟨n, hn⟩, hi⟩, h⟩
    match n, hn, hi, h with
    | 0, _, _, h => exact h
    | n + 1, _, hi, _ => exact absurd hi (by simp)
  · intro h
    exact ⟨batchIdx F R C.k s, h⟩

/-- **The claim of the proof phase**: the batching challenge was rank-bad, or the rows `rows` and
the prefix condition hold on the extracted cells. -/
def Claim {np : ℕ} (A : Ligero.Preparation.Placement C P ι Q)
    (products : Ligero.Routing.ProductLayout ι Q) (s : ℕ) (pre : Ligero.MaskRow.PrefixCells F ι np)
    (rows : Lin → AffineForm F ι) (O : Rows F N R) (tr : CommitRounds F R C.k s) : Prop :=
  RankBad C s O.data O.fstar (batchOf tr) ∨
    (RowsHold rows products (extract C A s O tr) ∧ pre.In (extract C A s O tr))

end GordieHowe.PolyTest.Commit
