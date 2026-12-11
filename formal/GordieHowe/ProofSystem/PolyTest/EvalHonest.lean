-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.PolyTest.Eval
public import GordieHowe.ProofSystem.PolyTest.Masks

@[expose] public section

/-!
# The honest prover and the simulator of mode Eval

**The honest prover** (`Setup.honest`) commits to the cells placed in the data rows, each data row
blinded at its privacy positions by values uniform in the row's blinding field, with three mask
rows drawn uniformly and independently: `f*` (`k + s` coefficients) and the data rows `R` and `R′`
(`k` values each, holding no cell). It answers `H1` from the batching, `σ` the cube sum of `R`, of
`popcount · R′` and of `γ_w` times each witness row, the round messages `(c_0, c_2)` of the true
round polynomials of the summand (`PolyTest.Fold.roundCoeffs`), and
`E = R + Λ(r) R′ + Σ_q (γ_q + ρ c̃_q(r)) W_q` at the message nodes.

**The simulator** (`Setup.simulate`) draws the openings of the data rows other than `R`, `R′`
uniformly in their blinding fields, `H1`, and the rows `R`, `R′` uniformly; it answers the view of
the mask rows alone (`maskView`) shifted by the particular view `σ = −ρ τ`, and solves the column
checks for the opened entries of `R` and `f*`.

**Hiding** (`Hiding.hides`): perfect at every challenge, under the conditions of `Setup.Hiding`.
The mask map from `(R, R′)` onto the views consistent at target zero is onto
(`Hiding.maskView_surjective`, from the covering lemma `PolyTest.Fold.roundMask_surjective`).
-/

namespace GordieHowe.PolyTest.Eval

open IOP Polynomial ProtocolSpec GKR.Schedule HashCircuit.Skip
open RSCode.BerlekampWelch (evalCoeffs ofCoeffs)
open Commit (Rows Column commitSpec CommitRounds batchIdx TestChallenge batchOf h1Of
  commitTranscript)
open scoped NNReal

/-! ### The honest rounds -/

section Family

variable {K Ch₁ : Type} [Zero K]

/-- **The honest sumcheck rounds**: the message of round `j` is `f r j`, with `r` the challenges
(the first read in `K` through `val`), those not yet drawn filled with zero. -/
def evalFamily (val : Ch₁ → K) :
    (ν : ℕ) → ((Fin ν → K) → Fin ν → K × K) → CausalTranscript (evalRounds K Ch₁ ν)
  | 0, _ => CausalTranscript.empty _
  | ν + 1, f => (oneMsg (f 0 0)).append fun _ =>
      (oneChal Ch₁).append fun tr =>
        altFamily ν fun s j => f (Fin.cons (val (tr ⟨0, by decide⟩)) s) j.succ

/-- The message of round `j` is `f` at the challenges before `j`, the rest zero. -/
theorem evalFamily_fst (val : Ch₁ → K) : ∀ (ν : ℕ) (f : (Fin ν → K) → Fin ν → K × K)
    (ch : (evalRounds K Ch₁ ν).Challenges) (j : Fin ν),
    (evalValues val ν ((evalFamily val ν f).transcript ch) j).1 =
      f (fun v => if v < j then (evalValues val ν ((evalFamily val ν f).transcript ch) v).2
        else 0) j
  | 0, _, _, j => j.elim0
  | ν + 1, f, ch, j => by
    have hl := CausalTranscript.append_left (oneMsg (f 0 0))
      (fun _ => (oneChal Ch₁).append fun tr =>
        altFamily ν fun s j => f (Fin.cons (val (tr ⟨0, by decide⟩)) s) j.succ) ch
    have hr := CausalTranscript.append_right (oneMsg (f 0 0))
      (fun _ => (oneChal Ch₁).append fun tr =>
        altFamily ν fun s j => f (Fin.cons (val (tr ⟨0, by decide⟩)) s) j.succ) ch
    have hil := CausalTranscript.append_left (oneChal Ch₁)
      (fun tr => altFamily ν fun s j => f (Fin.cons (val (tr ⟨0, by decide⟩)) s) j.succ) ch.right
    have hir := CausalTranscript.append_right (oneChal Ch₁)
      (fun tr => altFamily ν fun s j => f (Fin.cons (val (tr ⟨0, by decide⟩)) s) j.succ) ch.right
    set c : Ch₁ := (oneChal Ch₁).transcript ch.right.left ⟨0, by decide⟩
    set f' : (Fin ν → K) → Fin ν → K × K := fun s j => f (Fin.cons (val c) s) j.succ
    have hv : evalValues val (ν + 1) ((evalFamily val (ν + 1) f).transcript ch) =
        Fin.cases (f 0 0, val c)
          (altValues (K × K) K ν ((altFamily ν f').transcript ch.right.right)) := by
      change Fin.cases (motive := fun _ => (K × K) × K)
          (oneValue ((evalFamily val (ν + 1) f).transcript ch).left,
            val (oneValue ((evalFamily val (ν + 1) f).transcript ch).right.left))
        (altValues (K × K) K ν ((evalFamily val (ν + 1) f).transcript ch).right.right) = _
      erw [hl, hr, hil, hir]
      rfl
    rw [hv]
    cases j using Fin.cases with
    | zero =>
      simp only [Fin.cases_zero]
      congr 1
    | succ j =>
      simp only [Fin.cases_succ]
      rw [altFamily_fst]
      show f (Fin.cons (val c) _) j.succ = _
      congr 1
      funext v
      cases v using Fin.cases with
      | zero => simp [Fin.succ_pos]
      | succ v => simp [Fin.succ_lt_succ_iff]

end Family

variable {K : Type} [Field K] {N R nL : ℕ} {C : RSCode K N}
  {P : Ligero.Tableau.Parameters (R := R) (nQ := 0) C}
  {ι Q Lin : Type} [Fintype ι] [Fintype Q] [Fintype Lin]
  {products : Ligero.Routing.ProductLayout ι Q} {np : ℕ} {Ch₁ : Type}

namespace Setup

variable (S : Setup C P products Lin nL np Ch₁)

/-- **The data of the honest prover of mode Eval** (tableaus with zero product groups): the rows'
blinding fields with their field facts (`Ligero.HVZK.HidingLayout`), the allocation conditions of
the placement, and the parameter conditions of hiding: `t` at most the number of privacy
positions, the mask rows `R ≠ R′`, every prefix cell's row blinded inside the
prefix subfield, at least two witness positions, the cube filled or at least `2^(ν−1) + 2` of its
positions used, and, when the cube is not filled, no first-round challenge equal to `1`. -/
structure Hiding where
  /-- The rows' blinding fields with their field facts. -/
  layout : Ligero.HVZK.HidingLayout C P
  /-- The placement's aliases agree on the products. -/
  aliasesAgree : S.placement.AliasesAgree products
  /-- The placement covers the products. -/
  productsCovered : S.placement.ProductsCovered
  /-- The queried columns are at most the privacy positions of a row. -/
  t_le_privacy : S.t ≤ C.k - P.witness.card
  /-- The two mask rows differ. -/
  rMask_ne : S.rMask ≠ S.rMask'
  /-- Every prefix cell's row has blinding field inside the prefix subfield. -/
  prefix_field : ∀ p (row : Fin R), (S.placement.source (S.pre.cell p)).1 = row.succ →
    layout.field row ≤ S.pre.E
  /-- At least two witness positions. -/
  two_le_card : 2 ≤ P.witness.card
  /-- The cube is filled, or at least `2^(ν−1) + 2` of its positions are used. -/
  cube_fill : P.witness.card = 2 ^ S.ν ∨ 2 ^ (S.ν - 1) + 2 ≤ P.witness.card
  /-- The cube is filled, or no first-round challenge is `1`. -/
  first_ne_one : P.witness.card = 2 ^ S.ν ∨ ∀ c, S.val c ≠ 1

variable {S} (Hd : S.Hiding)

/-- **Admissible cells**: every placed value lies in its row's blinding field. -/
def Hiding.Admissible (x : ι → K) : Prop :=
  ∀ z (row : Fin R), (S.placement.location z).1 = row.succ →
    Ligero.Routing.honestCopies products x z ∈ Hd.layout.field row

/-- **The committed cells**: the placement's cells of the honest copies, for admissible cells;
zero otherwise. -/
noncomputable def Hiding.cells (x : ι → K) : Ligero.HVZK.Cells Hd.layout.toBlindingFields := by
  classical
  exact if h : Hd.Admissible x then S.placement.cells _ (Ligero.Routing.honestCopies products x) h
    else ⟨fun _ _ => 0, fun _ _ _ => zero_mem _⟩

omit [Fintype ι] [Fintype Q] [Fintype Lin] in
/-- On admissible cells, the committed cells are the placement's cells of the honest copies. -/
theorem Hiding.cells_of_admissible {x : ι → K} (h : Hd.Admissible x) :
    Hd.cells x = S.placement.cells _ (Ligero.Routing.honestCopies products x) h := by
  unfold cells
  exact dite_eq_left h

/-- **The honest prover's coins**: each data row's privacy values in its blinding field, the
values of `R` and of `R′`, and the coefficients of `f*`. -/
@[ext] structure Hiding.Coins where
  /-- Each data row's privacy values. -/
  privacy : ∀ row : Fin R, Ligero.HVZK.Privacy P → Hd.layout.field row
  /-- The values of `R`. -/
  rv : Fin C.k → K
  /-- The values of `R′`. -/
  rv' : Fin C.k → K
  /-- The coefficients of `f*`. -/
  fstar : Fin (C.k + S.s) → K

/-- The coins as a product. -/
def Hiding.Coins.equivProd :
    Hd.Coins ≃ (∀ row : Fin R, Ligero.HVZK.Privacy P → Hd.layout.field row) ×
    (Fin C.k → K) × (Fin C.k → K) × (Fin (C.k + S.s) → K) where
  toFun c := (c.privacy, c.rv, c.rv', c.fstar)
  invFun y := ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The honest coins are finite. -/
noncomputable instance [Fintype K] : Fintype Hd.Coins := by
  classical
  exact Fintype.ofEquiv _ (Hiding.Coins.equivProd Hd).symm
/-- The honest coins are nonempty. -/
instance : Nonempty Hd.Coins := ⟨⟨fun _ _ => 0, 0, 0, 0⟩⟩
/-- The honest coins have (classical) decidable equality. -/
noncomputable instance : DecidableEq Hd.Coins := Classical.decEq _

/-- **The honest values of data row `row`**: the coins of `R` or `R′`, or the cells at the witness
positions and the privacy coins elsewhere. -/
noncomputable def Hiding.rowValues (x : ι → K) (c : Hd.Coins) (row : Fin R) : Fin C.k → K :=
  if row = S.rMask then c.rv else if row = S.rMask' then c.rv' else
    fun j => if h : j ∈ P.witness then (Hd.cells x).cell row j else c.privacy row ⟨j, h⟩

/-- **The honest data-row polynomials**: the interpolants of the row values. -/
noncomputable def Hiding.dataPoly (x : ι → K) (c : Hd.Coins) (row : Fin R) : K[X] :=
  LigeroInterpolation.interpolate P.nodes (Hd.rowValues x c row)

/-- **The honest tableau polynomials**: `f*`, then the data rows. -/
noncomputable def Hiding.tablePolys (x : ι → K) (c : Hd.Coins) : Fin (R + 1) → K[X] :=
  Fin.cons (ofCoeffs c.fstar) (Hd.dataPoly x c)

/-- **The honest oracle message**: the evaluations of the honest rows at the code points. -/
noncomputable def Hiding.commit (x : ι → K) (c : Hd.Coins) : Rows K N R :=
  ⟨fun j => evalCoeffs c.fstar (C.D j), fun row j => (Hd.dataPoly x c row).eval (C.D j)⟩

/-- **The honest `H1` polynomial**: `f* + Σ_i B_i · W_i` over the data rows. -/
noncomputable def Hiding.h1Poly (x : ι → K) (c : Hd.Coins)
    (B : Fin R → Fin (S.s + 1) → K) : K[X] :=
  ofCoeffs c.fstar + ∑ i, ofCoeffs (B i) * Hd.dataPoly x c i

/-- **The honest `H1`**: the coefficients of the `H1` polynomial. -/
noncomputable def Hiding.h1 (x : ι → K) (c : Hd.Coins) (B : Fin R → Fin (S.s + 1) → K) :
    Fin (C.k + S.s) → K :=
  fun e => (Hd.h1Poly x c B).coeff e

/-- **The honest commit rounds.** -/
noncomputable def Hiding.commitRounds [Fintype K] (x : ι → K) (c : Hd.Coins) :
    CausalTranscript (commitSpec K R C.k S.s) :=
  Commit.honestCommitRounds (Hd.h1 x c)

/-- **The honest `σ`** at `γ`: `Σ_m R[m] + Σ_m popcount(m) R′[m] + Σ_w γ_w Σ_m T_w[m]` over the
cube positions, `T_w` the `w`-th witness row. -/
noncomputable def Hiding.sigma (x : ι → K) (c : Hd.Coins) (γ : Fin S.nW → K) : K :=
  ∑ m : Fin P.witness.card, (c.rv (cubePos P m) + Fold.popcount S.ν m.val * c.rv' (cubePos P m)) +
    ∑ w, γ w * ∑ m : Fin P.witness.card, Hd.rowValues x c (S.witRows w).1 (cubePos P m)

variable {Ctx : Type} (rows : Ctx → Lin → AffineForm K ι)

/-- **The honest round messages** at `(γ, α, ρ)` and the challenges `r`: the coefficients `c_0`
and `c_2` of the true round polynomials of the honest summand. -/
noncomputable def Hiding.roundMsgs (ctx : Ctx) (x : ι → K) (c : Hd.Coins)
    (tc : TestChallenge K S.nW nL) (ρ : K) (r : Fin S.ν → K) (j : Fin S.ν) : K × K :=
  Fold.roundCoeffs (S.weights (S.linearSystem (rows ctx)) tc.1 tc.2 ρ)
    (S.tables (Hd.tablePolys x c)) r j

/-- **The honest `E`** at `(γ, α, ρ)` and `r`: `R + Λ(r) R′ + Σ_q (γ_q + ρ c̃_q(r)) W_q` at the
message nodes. -/
noncomputable def Hiding.eValues (ctx : Ctx) (x : ι → K) (c : Hd.Coins)
    (tc : TestChallenge K S.nW nL) (ρ : K) (r : Fin S.ν → K) : Fin C.k → K :=
  fun v => c.rv v + Fold.linear r * c.rv' v +
    ∑ q, (S.rowGamma tc.1 q + ρ * Fold.mle (CoordSumcheck.zeroExtend S.ν
      (cWeight (S.linearSystem (rows ctx)) tc.2 q)) r) * (Hd.tablePolys x c q).eval (P.nodes v)

/-- **The honest response after the rounds**: the values of `E`. -/
noncomputable def Hiding.response (ctx : Ctx) (x : ι → K) (c : Hd.Coins)
    (tc : TestChallenge K S.nW nL) (ρ : K) (r : Fin S.ν → K) : EvalResponse K C.k :=
  Hd.eValues rows ctx x c tc ρ r

variable (S) in
/-- **The proof phase with given messages**: the challenge `(γ, α)`, `σ` at it, `ρ`, the rounds
with the messages `msg` at the challenges drawn so far (those not yet drawn zero), the response
`resp` at the drawn challenges, and the column query. -/
def proofOf (σ : TestChallenge K S.nW nL → K)
    (msg : TestChallenge K S.nW nL → K → (Fin S.ν → K) → Fin S.ν → K × K)
    (resp : TestChallenge K S.nW nL → K → (Fin S.ν → K) → EvalResponse K C.k) :
    CausalTranscript (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν) :=
  ((oneChal (TestChallenge K S.nW nL)).append fun t0 =>
    (oneMsg (σ (oneValue t0))).append fun _ => oneChal K).append fun th =>
    (evalFamily S.val S.ν (fun r j =>
      msg (oneValue th.left) (oneValue th.right.right) r j)).append fun tr =>
        (oneMsg (resp (oneValue th.left) (oneValue th.right.right)
          (fun j => (evalValues S.val S.ν tr j).2))).append fun _ =>
          oneChal (Ligero.Tableau.Query N S.t)

omit [Fintype ι] [Fintype Q] [Fintype Lin] in
/-- **The values of a proof phase with given messages**: `σ`, the responses at the drawn
challenges, and the round messages at the challenges drawn before them. -/
theorem proofOf_values (σ : TestChallenge K S.nW nL → K)
    (msg : TestChallenge K S.nW nL → K → (Fin S.ν → K) → Fin S.ν → K × K)
    (resp : TestChallenge K S.nW nL → K → (Fin S.ν → K) → EvalResponse K C.k)
    (ch : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Challenges) :
    sigmaOf ((S.proofOf σ msg resp).transcript ch) =
        σ (testOf ((S.proofOf σ msg resp).transcript ch)) ∧
      responseOf ((S.proofOf σ msg resp).transcript ch) =
        resp (testOf ((S.proofOf σ msg resp).transcript ch))
          (rhoOf ((S.proofOf σ msg resp).transcript ch))
          (pointOf S.val ((S.proofOf σ msg resp).transcript ch)) ∧
      ∀ j, msgsOf S.val ((S.proofOf σ msg resp).transcript ch) j =
        msg (testOf ((S.proofOf σ msg resp).transcript ch))
          (rhoOf ((S.proofOf σ msg resp).transcript ch))
          (fun v => if v < j then pointOf S.val ((S.proofOf σ msg resp).transcript ch) v else 0)
          j := by
  set Hh : CausalTranscript (Head K S.nW nL) := (oneChal (TestChallenge K S.nW nL)).append
    fun t0 => (oneMsg (σ (oneValue t0))).append fun _ => oneChal K with hHh
  set G := fun th : (Head K S.nW nL).Transcript (Fin.last (1 + (1 + 1))) =>
    (evalFamily S.val S.ν (fun r j =>
      msg (oneValue th.left) (oneValue th.right.right) r j)).append fun tr =>
        (oneMsg (resp (oneValue th.left) (oneValue th.right.right)
          (fun j => (evalValues S.val S.ν tr j).2))).append fun _ =>
          oneChal (Ligero.Tableau.Query N S.t) with hG
  set T := (S.proofOf σ msg resp).transcript ch with hT
  have hl : T.left = Hh.transcript ch.left := CausalTranscript.append_left Hh G ch
  have hr : T.right = (G (Hh.transcript ch.left)).transcript ch.right :=
    CausalTranscript.append_right Hh G ch
  set th := Hh.transcript ch.left with hth
  have hrl : T.right.left = (evalFamily S.val S.ν (fun r j =>
      msg (oneValue th.left) (oneValue th.right.right) r j)).transcript ch.right.left := by
    rw [hr]
    exact CausalTranscript.append_left _ _ _
  have htest : testOf T = oneValue th.left := by
    unfold testOf
    rw [hl]
  have hrho : rhoOf T = oneValue th.right.right := by
    unfold rhoOf
    rw [hl]
  refine ⟨?_, ?_, fun j => ?_⟩
  · rw [htest]
    unfold sigmaOf
    rw [hl, hth, hHh, CausalTranscript.append_right, CausalTranscript.append_left]
    rfl
  · unfold responseOf
    rw [hr, hG]
    simp only [CausalTranscript.append_right, CausalTranscript.append_left]
    rw [htest, hrho]
    unfold pointOf
    rw [hrl]
    rfl
  · unfold msgsOf
    rw [hrl, evalFamily_fst, htest, hrho]
    unfold pointOf
    rw [hrl]

omit [Fintype ι] [Fintype Q] [Fintype Lin] in
/-- **A full transcript is determined by its values**, the first challenge read through an
injection. -/
theorem full_ext {val : Ch₁ ↪ K} {T T' : Full K Ch₁ N S.nW nL C.k S.t S.ν}
    (h1 : testOf T = testOf T') (h2 : sigmaOf T = sigmaOf T') (h3 : rhoOf T = rhoOf T')
    (h4 : msgsOf val T = msgsOf val T') (h5 : pointOf val T = pointOf val T')
    (h6 : responseOf T = responseOf T') (h7 : queryOf T = queryOf T') : T = T' := by
  have hrounds : ∀ (n : ℕ) (a b : (evalRounds K Ch₁ n).Transcript (Fin.last (roundLength n))),
      evalValues val n a = evalValues val n b → a = b := by
    intro n a b hab
    cases n with
    | zero => exact funext fun i => i.elim0
    | succ n =>
      have h0 := congrFun hab 0
      simp only [evalValues, Fin.cases_zero, Prod.mk.injEq] at h0
      exact split_ext (one_ext h0.1) (split_ext (one_ext (val.injective h0.2))
        (alt_ext _ _ n (funext fun j => (by
          simpa only [evalValues, Fin.cases_succ] using congrFun hab j.succ))))
  refine split_ext (split_ext (one_ext h1) (split_ext (one_ext h2) (one_ext h3)))
    (split_ext (hrounds _ _ _ (funext fun j => Prod.ext (congrFun h4 j) (congrFun h5 j)))
      (split_ext (one_ext h6) (one_ext h7)))

/-- **The honest proof phase**: `σ` after `(γ, α)`, the honest round messages after `ρ`, the
response after the rounds (`proofOf`). -/
noncomputable def Hiding.prove (ctx : Ctx) (x : ι → K) (c : Hd.Coins)
    (_r : CommitRounds K R C.k S.s) : CausalTranscript (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν) :=
  S.proofOf (fun tc => Hd.sigma x c tc.1) (fun tc ρ r j => Hd.roundMsgs rows ctx x c tc ρ r j)
    (fun tc ρ r => Hd.response rows ctx x c tc ρ r)

/-! ### Facts about the honest prover -/

omit [Fintype ι] [Fintype Q] [Fintype Lin] in
/-- The honest data rows have degree `< k`. -/
theorem Hiding.natDegree_dataPoly_lt (x : ι → K) (c : Hd.Coins) (i : Fin R) :
    (Hd.dataPoly x c i).natDegree < C.k :=
  LigeroInterpolation.interpolate_degree C.k_pos P.nodes_injective _

omit [Fintype ι] [Fintype Q] [Fintype Lin] in
/-- The honest tableau rows have degree `< k + s`. -/
theorem Hiding.natDegree_tablePolys_lt (x : ι → K) (c : Hd.Coins) (q : Fin (R + 1)) :
    (Hd.tablePolys x c q).natDegree < C.k + S.s := by
  have hk := C.k_pos
  refine Fin.cases ?_ (fun i => ?_) q
  · have := RSCode.BerlekampWelch.natDegree_ofCoeffs_le c.fstar
    simp only [tablePolys, Fin.cons_zero]
    omega
  · have := Hd.natDegree_dataPoly_lt x c i
    simp only [tablePolys, Fin.cons_succ]
    omega

omit [Fintype ι] [Fintype Q] [Fintype Lin] in
/-- The honest `H1` polynomial has degree `< k + s`. -/
theorem Hiding.natDegree_h1Poly_lt (x : ι → K) (c : Hd.Coins)
    (B : Fin R → Fin (S.s + 1) → K) : (Hd.h1Poly x c B).natDegree < C.k + S.s := by
  have hk := C.k_pos
  refine (natDegree_add_le _ _).trans_lt (max_lt ?_ ?_)
  · have := RSCode.BerlekampWelch.natDegree_ofCoeffs_le c.fstar
    omega
  · refine lt_of_le_of_lt (Polynomial.natDegree_sum_le_of_forall_le _ _ (n := C.k + S.s - 1)
      fun i _ => ?_) (by omega)
    have h1 := RSCode.BerlekampWelch.natDegree_ofCoeffs_le (B i)
    have h2 := Hd.natDegree_dataPoly_lt x c i
    exact natDegree_mul_le.trans (by omega)

omit [Fintype ι] [Fintype Q] [Fintype Lin] in
/-- The honest values of a row holding a placed cell lie in its blinding field. -/
theorem Hiding.rowValues_mem (x : ι → K) (c : Hd.Coins) {i : Fin R} (hu : i ≠ S.rMask)
    (hm : i ≠ S.rMask') (j : Fin C.k) : Hd.rowValues x c i j ∈ Hd.layout.field i := by
  simp only [rowValues, hu, hm, ↓reduceIte]
  split_ifs with h
  · exact (Hd.cells x).cell_mem i j h
  · exact (c.privacy i ⟨j, h⟩).2

/-- The constraint weight of a mask row vanishes in the prepared system of any rows. -/
theorem Hiding.coeff_rMask (Hd : S.Hiding) (ctx : Ctx) (l : Fin nL) (j : Fin C.k) :
    (S.linearSystem (rows ctx)).coeff l S.rMask.succ j = 0 ∧
      (S.linearSystem (rows ctx)).coeff l S.rMask'.succ j = 0 :=
  ⟨coeff_formSystem_eq_zero_of_free S.placement products S.index (rows ctx) S.rMask_free l j,
    coeff_formSystem_eq_zero_of_free S.placement products S.index (rows ctx) S.rMask'_free l j⟩

/-- **The honest rows satisfy the prepared constraints** on admissible cells satisfying the rows:
the constraints read the data rows at the witness nodes only, where they hold the cells, and have
no coefficient on `f*`, `R` and `R′`. -/
theorem Hiding.holds (ctx : Ctx) {x : ι → K}
    (hx : FieldProof.CommitProve.Admits Hd.Admissible (rows ctx) products x) (c : Hd.Coins) :
    Ligero.Tableau.Holds C P (S.linearSystem (rows ctx)) (Hd.tablePolys x c) := by
  have h0 := Ligero.Preparation.holds_zeroRows S.placement products _
    (fun l => (rows ctx l).totalDegree_toMvPolynomial_le) S.index Hd.layout.toBlindingFields
    hx.admissible Hd.aliasesAgree Hd.productsCovered ((rowsHold_iff _ _ _).mp hx.rowsHold)
    (Ligero.Routing.honestCopies_routing _ _)
  rw [← Ligero.Preparation.formSystem_eq, holds_iff_residual] at h0
  rw [holds_iff_residual]
  intro l
  rw [← h0 l]
  unfold residual
  congr 1
  simp only [Ligero.Tableau.dotCheck, Ligero.Tableau.dotPolynomials,
    LigeroInterpolation.sumEvaluationOn_decodedDot P.nodes_injective]
  refine Finset.sum_congr rfl fun row _ => Finset.sum_congr rfl fun j hj => ?_
  refine Fin.cases ?_ (fun i => ?_) row
  · simp [(S.linearSystem (rows ctx)).ildt_zero]
  · by_cases hu : i = S.rMask
    · subst hu
      have h1 : (Ligero.Preparation.formSystem S.placement products S.index (rows ctx)).coeff l
          S.rMask.succ j = 0 :=
        coeff_formSystem_eq_zero_of_free S.placement products S.index (rows ctx) S.rMask_free l j
      have h2 : (S.linearSystem (rows ctx)).coeff l S.rMask.succ j = 0 := h1
      simp only [h1, h2, zero_mul]
    by_cases hm : i = S.rMask'
    · subst hm
      have h1 : (Ligero.Preparation.formSystem S.placement products S.index (rows ctx)).coeff l
          S.rMask'.succ j = 0 :=
        coeff_formSystem_eq_zero_of_free S.placement products S.index (rows ctx) S.rMask'_free l j
      have h2 : (S.linearSystem (rows ctx)).coeff l S.rMask'.succ j = 0 := h1
      simp only [h1, h2, zero_mul]
    congr 1
    simp only [tablePolys, Fin.cons_succ, dataPoly, Ligero.HVZK.zeroRows_succ,
      LigeroInterpolation.interpolate_eval P.nodes_injective, rowValues, hu, hm,
      ↓reduceIte, hj, ↓reduceDIte, Hd.cells_of_admissible hx.admissible]

/-! ### Completeness -/

/-- The sum of a zero-extended table is the sum of its entries. -/
theorem sum_zeroExtend {d ν : ℕ} (hd : d ≤ 2 ^ ν) (t : Fin d → K) :
    ∑ b : Fin (2 ^ ν), CoordSumcheck.zeroExtend ν t b = ∑ m : Fin d, t m := by
  simpa using CoordSumcheck.sum_mul_zeroExtend hd (fun _ => (1 : K)) t

omit [Fintype ι] [Fintype Q] [Fintype Lin] in
/-- The honest row `R` has the values `rv`, and `R′` the values `rv′`. -/
theorem Hiding.rowValues_rMask (x : ι → K) (c : Hd.Coins) :
    Hd.rowValues x c S.rMask = c.rv ∧ Hd.rowValues x c S.rMask' = c.rv' := by
  refine ⟨by simp [rowValues], by simp [rowValues, Ne.symm Hd.rMask_ne]⟩

omit [Fintype ι] [Fintype Q] [Fintype Lin] in
/-- The honest tableau row of a data row at a message node is its value. -/
theorem Hiding.tablePolys_node (x : ι → K) (c : Hd.Coins) (i : Fin R) (v : Fin C.k) :
    (Hd.tablePolys x c i.succ).eval (P.nodes v) = Hd.rowValues x c i v := by
  simp only [tablePolys, Fin.cons_succ, dataPoly,
    LigeroInterpolation.interpolate_eval P.nodes_injective]

omit [Fintype Lin] in
/-- **The values of the honest proof phase**: `σ`, the response at the drawn challenges, and the
round messages at the drawn challenges. -/
theorem Hiding.prove_values (ctx : Ctx) (x : ι → K) (c : Hd.Coins)
    (rd : CommitRounds K R C.k S.s)
    (ch : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Challenges) :
    sigmaOf ((Hd.prove rows ctx x c rd).transcript ch) =
        Hd.sigma x c (testOf ((Hd.prove rows ctx x c rd).transcript ch)).1 ∧
      responseOf ((Hd.prove rows ctx x c rd).transcript ch) =
        Hd.response rows ctx x c (testOf ((Hd.prove rows ctx x c rd).transcript ch))
          (rhoOf ((Hd.prove rows ctx x c rd).transcript ch))
          (pointOf S.val ((Hd.prove rows ctx x c rd).transcript ch)) ∧
      msgsOf S.val ((Hd.prove rows ctx x c rd).transcript ch) = fun j =>
        Hd.roundMsgs rows ctx x c (testOf ((Hd.prove rows ctx x c rd).transcript ch))
          (rhoOf ((Hd.prove rows ctx x c rd).transcript ch))
          (pointOf S.val ((Hd.prove rows ctx x c rd).transcript ch)) j := by
  obtain ⟨h1, h2, h3⟩ := S.proofOf_values (fun tc => Hd.sigma x c tc.1)
    (fun tc ρ r j => Hd.roundMsgs rows ctx x c tc ρ r j)
    (fun tc ρ r => Hd.response rows ctx x c tc ρ r) ch
  refine ⟨h1, h2, funext fun j => ?_⟩
  rw [Hiding.prove, h3 j]
  unfold roundMsgs
  rw [Fold.roundCoeffs_eq, Fold.roundCoeffs_eq,
    Fold.roundPoly_congr _ _ fun v hv => ite_eq_left hv]

omit [Fintype Lin] in
/-- The sum over the cube of the honest summand at `(γ, α, ρ)` is `ρ τ + σ` when the rows hold. -/
theorem Hiding.sum_summand (ctx : Ctx) (x : ι → K) (c : Hd.Coins) (tc : TestChallenge K S.nW nL)
    (ρ : K) (hres : ∀ l, residual P (S.linearSystem (rows ctx)) (Hd.tablePolys x c) l = 0) :
    ∑ q, ∑ m, S.weights (S.linearSystem (rows ctx)) tc.1 tc.2 ρ q m *
        S.tables (Hd.tablePolys x c) q m =
      ρ * target (S.linearSystem (rows ctx)) tc.2 + Hd.sigma x c tc.1 := by
  set Tt := S.tables (Hd.tablePolys x c)
  have hq : ∀ q, ∑ m, S.weights (S.linearSystem (rows ctx)) tc.1 tc.2 ρ q m * Tt q m =
      ((if q = S.rMask.succ then ∑ m, Tt q m else 0) +
        (if q = S.rMask'.succ then ∑ m, Fold.popcount S.ν m.val * Tt q m else 0)) +
      S.rowGamma tc.1 q * ∑ m, Tt q m +
      ρ * ∑ m, CoordSumcheck.zeroExtend S.ν (cWeight (S.linearSystem (rows ctx)) tc.2 q) m *
          Tt q m := fun q => by
    simp only [weights, add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun q _ => hq q, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq', ← Finset.mul_sum,
    S.sum_cWeight_tables]
  simp only [Finset.mem_univ, ite_true, hres, mul_zero, Finset.sum_const_zero, add_zero]
  have hR : ∑ m, Tt S.rMask.succ m = ∑ m : Fin P.witness.card, c.rv (cubePos P m) := by
    simp only [Tt]
    rw [tables, sum_zeroExtend S.card_witness_le]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Hd.tablePolys_node, (Hd.rowValues_rMask x c).1]
  have hR' : ∑ m, Fold.popcount S.ν m.val * Tt S.rMask'.succ m =
      ∑ m : Fin P.witness.card, Fold.popcount S.ν m.val * c.rv' (cubePos P m) := by
    simp only [Tt]
    rw [tables, CoordSumcheck.sum_mul_zeroExtend S.card_witness_le]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Hd.tablePolys_node, (Hd.rowValues_rMask x c).2]
    rfl
  have hG : ∑ q, S.rowGamma tc.1 q * ∑ m, Tt q m = ∑ w, tc.1 w *
      ∑ m : Fin P.witness.card, Hd.rowValues x c (S.witRows w).1 (cubePos P m) := by
    simp only [rowGamma, Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ite_true, Tt]
    rw [tables, sum_zeroExtend S.card_witness_le]
    exact congrArg _ (Finset.sum_congr rfl fun m _ => Hd.tablePolys_node x c _ _)
  rw [hR, hR', hG, sigma, Finset.sum_add_distrib]
  ring

omit [Fintype Lin] in
/-- The honest summand's final value is `⟨eq(r, ·), E[cube]⟩`. -/
theorem Hiding.final_value (ctx : Ctx) (x : ι → K) (c : Hd.Coins) (tc : TestChallenge K S.nW nL)
    (ρ : K) (r : Fin S.ν → K) :
    ∑ q, Fold.mle (S.weights (S.linearSystem (rows ctx)) tc.1 tc.2 ρ q) r *
        Fold.mle (S.tables (Hd.tablePolys x c) q) r =
      ∑ m : Fin P.witness.card, Fold.eqWeight r m.val *
        Hd.eValues rows ctx x c tc ρ r (cubePos P m) := by
  have hT : ∀ q, Fold.mle (S.tables (Hd.tablePolys x c) q) r =
      ∑ m : Fin P.witness.card, Fold.eqWeight r m.val *
        (Hd.tablePolys x c q).eval (P.nodes (cubePos P m)) := fun q =>
    Fold.mle_zeroExtend S.card_witness_le _ r
  have hfR : ∀ m, (Hd.tablePolys x c S.rMask.succ).eval (P.nodes (cubePos P m)) =
      c.rv (cubePos P m) := fun m => by
    rw [Hd.tablePolys_node, (Hd.rowValues_rMask x c).1]
  have hfR' : ∀ m, (Hd.tablePolys x c S.rMask'.succ).eval (P.nodes (cubePos P m)) =
      c.rv' (cubePos P m) := fun m => by
    rw [Hd.tablePolys_node, (Hd.rowValues_rMask x c).2]
  have hpt : ∀ m : Fin P.witness.card,
      ∑ q, Fold.mle (S.weights (S.linearSystem (rows ctx)) tc.1 tc.2 ρ q) r *
        (Hd.tablePolys x c q).eval (P.nodes (cubePos P m)) =
      Hd.eValues rows ctx x c tc ρ r (cubePos P m) := fun m => by
    simp only [S.mle_weights, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, hfR, hfR', eValues]
    ring
  calc ∑ q, Fold.mle (S.weights (S.linearSystem (rows ctx)) tc.1 tc.2 ρ q) r *
        Fold.mle (S.tables (Hd.tablePolys x c) q) r
      = ∑ q, ∑ m : Fin P.witness.card,
          Fold.mle (S.weights (S.linearSystem (rows ctx)) tc.1 tc.2 ρ q) r *
            (Fold.eqWeight r m.val * (Hd.tablePolys x c q).eval (P.nodes (cubePos P m))) :=
        Finset.sum_congr rfl fun q _ => by rw [hT, Finset.mul_sum]
    _ = ∑ m : Fin P.witness.card, ∑ q,
          Fold.mle (S.weights (S.linearSystem (rows ctx)) tc.1 tc.2 ρ q) r *
            (Fold.eqWeight r m.val * (Hd.tablePolys x c q).eval (P.nodes (cubePos P m))) :=
        Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun m _ => by
        rw [← hpt, Finset.mul_sum]
        exact Finset.sum_congr rfl fun q _ => by ring

omit [Fintype Lin] in
/-- The honest `E` read at a code point: `R + Λ(r) R′ + Σ_q (γ_q + ρ c̃_q(r)) W_q` there. -/
theorem Hiding.eval_eValues (ctx : Ctx) (x : ι → K) (c : Hd.Coins) (tc : TestChallenge K S.nW nL)
    (ρ : K) (r : Fin S.ν → K) (y : K) :
    LigeroInterpolation.interpolateEval P.nodes (Hd.eValues rows ctx x c tc ρ r) y =
      (Hd.dataPoly x c S.rMask).eval y + Fold.linear r * (Hd.dataPoly x c S.rMask').eval y +
        ∑ q, (S.rowGamma tc.1 q + ρ * Fold.mle (CoordSumcheck.zeroExtend S.ν
          (cWeight (S.linearSystem (rows ctx)) tc.2 q)) r) * (Hd.tablePolys x c q).eval y := by
  set w : Fin (R + 1) → K := fun q => S.rowGamma tc.1 q +
    ρ * Fold.mle (CoordSumcheck.zeroExtend S.ν (cWeight (S.linearSystem (rows ctx)) tc.2 q)) r
  have hfun : Hd.eValues rows ctx x c tc ρ r = c.rv + Fold.linear r • c.rv' +
      ∑ q, w q • (fun v => (Hd.tablePolys x c q).eval (P.nodes v)) := by
    funext v
    simp [eValues, Finset.sum_apply, smul_eq_mul, w]
  have hq : ∀ q, w q * (LigeroInterpolation.interpolate P.nodes
      (fun v => (Hd.tablePolys x c q).eval (P.nodes v))).eval y =
      w q * (Hd.tablePolys x c q).eval y := fun q => by
    refine Fin.cases ?_ (fun i => ?_) q
    · have h0 : w 0 = 0 := by
        simp only [w, cWeight_zero]
        rw [show S.rowGamma tc.1 0 = 0 from
          Finset.sum_eq_zero fun _ _ => if_neg (Fin.succ_ne_zero _).symm]
        simp [Fold.mle, CoordSumcheck.zeroExtend]
      rw [h0, zero_mul, zero_mul]
    · rw [LigeroInterpolation.interpolate_eval_nodes P.nodes_injective]
      have := Hd.natDegree_dataPoly_lt x c i
      simp only [tablePolys, Fin.cons_succ]
      exact (Polynomial.degree_le_natDegree).trans_lt (by exact_mod_cast this)
  rw [← LigeroInterpolation.eval_interpolate, hfun]
  simp only [map_add, map_smul, map_sum, eval_add, eval_smul, eval_finsetSum, smul_eq_mul, hq]
  simp only [dataPoly, (Hd.rowValues_rMask x c).1, (Hd.rowValues_rMask x c).2]
  rfl

/-- **Completeness of the honest prover**: on admissible cells satisfying the rows, the verifier
accepts at every coins and every challenge. -/
theorem Hiding.complete [Fintype K] [DecidableEq K] [Fintype Ch₁] [Inhabited Ch₁] [DecidableEq Ch₁]
    (ctx : Ctx) (x : ι → K)
    (hx : FieldProof.CommitProve.Admits Hd.Admissible (rows ctx) products x) (c : Hd.Coins)
    (chc : (S.commitProve rows).commitRounds.Challenges)
    (ch : (S.commitProve rows).spec.Challenges) :
    (S.commitProve rows).V ⟨ctx, Hd.commit x c, (Hd.commitRounds x c).transcript chc⟩
      ((Hd.prove rows ctx x c ((Hd.commitRounds x c).transcript chc)).transcript ch) = true := by
  obtain ⟨hσ, hresp, hmsg⟩ := Hd.prove_values rows ctx x c ((Hd.commitRounds x c).transcript chc) ch
  set T := (Hd.prove rows ctx x c ((Hd.commitRounds x c).transcript chc)).transcript ch
  set B := chc (batchIdx K R C.k S.s) with hB
  have hres : ∀ l, residual P (S.linearSystem (rows ctx)) (Hd.tablePolys x c) l = 0 :=
    (holds_iff_residual _ _ _).mp (Hd.holds rows ctx hx c)
  have hH1 : ∀ y, evalCoeffs (Hd.h1 x c B) y = (Hd.h1Poly x c B).eval y :=
    fun y => RSCode.BerlekampWelch.evalCoeffs_coeff (Hd.natDegree_h1Poly_lt x c B) y
  change S.accept rows ⟨ctx, Hd.commit x c, commitTranscript B (Hd.h1 x c B)⟩ (testOf T)
    (sigmaOf T) (rhoOf T) (msgsOf S.val T) (pointOf S.val T) (responseOf T) (queryOf T) = true
  rw [hσ, hresp, hmsg]
  refine decide_eq_true ⟨?_, fun i => ⟨?_, ?_, fun p => ?_⟩⟩
  · show Fold.claims (rhoOf T * target (S.linearSystem (rows ctx)) (testOf T).2 +
      Hd.sigma x c (testOf T).1)
      (fun j => Fold.roundCoeffs _ _ (pointOf S.val T) j) (pointOf S.val T) (Fin.last S.ν) = _
    rw [← Hd.sum_summand rows ctx x c (testOf T) (rhoOf T) hres, Fold.claims_roundCoeffs,
      Fin.val_last, Fold.partialSum_last, Hd.final_value]
    rfl
  · show _ ∈ S.U _ _
    simp only [U, Commit.U, agreement, Finset.mem_filter, Finset.mem_univ, true_and, batched]
    change (Hd.commit x c).fstar _ + ∑ r, evalCoeffs (B r) _ * (Hd.commit x c).data r _ =
      evalCoeffs (Hd.h1 x c B) _
    rw [hH1]
    simp only [Hiding.h1Poly, eval_add, eval_finsetSum, eval_mul,
      RSCode.BerlekampWelch.eval_ofCoeffs]
    rfl
  · show LigeroInterpolation.interpolateEval P.nodes (Hd.eValues rows ctx x c _ _ _) _ = _
    rw [Hd.eval_eValues]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    congr 1
    refine Fin.cases ?_ (fun i => ?_) q
    · simp [tablePolys, Rows.tableau, Hiding.commit, RSCode.BerlekampWelch.eval_ofCoeffs]
    · rfl
  · obtain ⟨r, hr⟩ : ∃ r : Fin R, r.succ = (S.placement.source (S.pre.cell p)).1 :=
      Fin.exists_succ_eq.mpr (S.placement.source_nonzero _)
    have hru : r ≠ S.rMask := fun h => S.rMask_free (.inl (S.pre.cell p)) (by
      show (S.placement.source (S.pre.cell p)).1 = S.rMask.succ
      rw [← hr, h])
    have hrm : r ≠ S.rMask' := fun h => S.rMask'_free (.inl (S.pre.cell p)) (by
      show (S.placement.source (S.pre.cell p)).1 = S.rMask'.succ
      rw [← hr, h])
    show (Hd.commit x c).tableau (S.placement.source (S.pre.cell p)).1 _ ∈ S.pre.E
    rw [← hr]
    refine Hd.prefix_field p r hr.symm (SubfieldInterpolation.eval_mem _ P.nodes
      P.nodes_injective (Hd.layout.nodes_mem r) _
      (fun j => Hd.rowValues_mem x c hru hrm j) (Hd.layout.points_mem r _))

/-! ### The mask map -/

variable (S) in
/-- **The cube tables of the mask rows alone**: `R` and `R′` at their rows, zero elsewhere. -/
def maskTables (rv rv' : Fin C.k → K) : Fin (R + 1) → Fin (2 ^ S.ν) → K :=
  fun q => CoordSumcheck.zeroExtend S.ν fun m =>
    (if q = S.rMask.succ then rv (cubePos P m) else 0) +
      (if q = S.rMask'.succ then rv' (cubePos P m) else 0)

variable (S) in
/-- **The view of the mask rows** at `r` and the queried points `y`: the opened entries of `R′`,
`σ`, the round messages of the mask rows at their own weights (`1` on `R`, `popcount` on `R′`),
and `E = R + Λ(r) R′`. -/
def maskView (L : Ligero.Tableau.LinearSystem (nL := nL) C P) (α : Fin nL → K)
    (_ρ : K) (r : Fin S.ν → K) (y : Fin S.t → K) (rv rv' : Fin C.k → K) :
    (Fin S.t → K) × K × (Fin S.ν → K × K) × (Fin C.k → K) :=
  (fun i => LigeroInterpolation.interpolateEval P.nodes rv' (y i),
    ∑ m : Fin P.witness.card, (rv (cubePos P m) + Fold.popcount S.ν m.val * rv' (cubePos P m)),
    fun j => Fold.roundCoeffs (S.weights L 0 α 0) (S.maskTables rv rv') r j,
    fun v => rv v + Fold.linear r * rv' v)

variable (S) in
/-- **The views consistent at target zero**: the last running claim from `σ` is
`⟨eq(r, ·), E[cube]⟩`. -/
def MaskConsistent (r : Fin S.ν → K) (v : (Fin S.t → K) × K × (Fin S.ν → K × K) × (Fin C.k → K)) :
    Prop :=
  Fold.claims v.2.1 v.2.2.1 r (Fin.last S.ν) =
    ∑ m : Fin P.witness.card, Fold.eqWeight r m.val * v.2.2.2 (cubePos P m)

omit [Fintype ι] [Fintype Q] [Fintype Lin] in
/-- The coefficients of the quadratic of a round message. -/
theorem coeff_respPoly (c : K) (m : K × K) :
    (Fold.respPoly c m).coeff 0 = m.1 ∧ (Fold.respPoly c m).coeff 2 = m.2 := by
  constructor <;> simp [Fold.respPoly, coeff_X, coeff_C]

omit [Fintype ι] [Fintype Q] [Fintype Lin] in
/-- The quadratic of a round message sums to the incoming claim at `0` and `1`. -/
theorem respPoly_endpoints (c : K) (m : K × K) :
    (Fold.respPoly c m).eval 0 + (Fold.respPoly c m).eval 1 = c := by
  rw [Fold.eval_respPoly, Fold.eval_respPoly, Fold.nextClaim, Fold.nextClaim]
  ring

include Hd in
omit [Fintype ι] [Fintype Q] [Fintype Lin] in
/-- **The mask map is onto the consistent views** when the queried points are distinct and avoid
the witness nodes, and the first challenge is not `1` unless the cube is filled. -/
theorem Hiding.maskView_surjective (L : Ligero.Tableau.LinearSystem (nL := nL) C P)
    (α : Fin nL → K) (ρ : K) (r : Fin S.ν → K) {y : Fin S.t → K} (hy : Function.Injective y)
    (hyw : ∀ i, ∀ j ∈ P.witness, y i ≠ P.nodes j)
    (hr : P.witness.card = 2 ^ S.ν ∨ ∀ h : 0 < S.ν, r ⟨0, h⟩ ≠ 1)
    (v : (Fin S.t → K) × K × (Fin S.ν → K × K) × (Fin C.k → K)) (hv : S.MaskConsistent r v) :
    ∃ rv rv' : Fin C.k → K, S.maskView L α ρ r y rv rv' = v := by
  obtain ⟨o, σ, g, E⟩ := v
  have hν := S.ν_pos
  have hκ := S.card_witness_le
  set TE : Fin (2 ^ S.ν) → K := CoordSumcheck.zeroExtend S.ν fun m => E (cubePos P m) with hTE
  set cl : Fin (S.ν + 1) → K := Fold.claims σ g r with hcl
  set p : Fin S.ν → K[X] := fun j => Fold.respPoly (cl j.castSucc) (g j) with hp
  set G1 : Fin S.ν → K[X] :=
    fun j => Fold.roundPoly (fun _ : Fin 1 => fun _ => (1 : K)) (fun _ => TE) r j with hG1
  set qq : Fin S.ν → K[X] := fun j => p j - G1 j with hqq
  have hcons : Fold.Consistent r qq := by
    refine ⟨fun j => (natDegree_sub_le _ _).trans (max_le
      (show (Fold.respPoly _ _).natDegree ≤ 2 from natDegree_quadratic_le)
      (Fold.natDegree_roundPoly_le _ _ r j)), fun i j hij => ?_, fun j hj => ?_⟩
    · have hji : j.castSucc = i.succ := Fin.ext (by simp [hij])
      have e1 := respPoly_endpoints (cl j.castSucc) (g j)
      have e2 := Fold.roundPoly_endpoints (fun _ : Fin 1 => fun _ => (1 : K)) (fun _ => TE) r j
      have e3 := Fold.eval_respPoly (cl i.castSucc) (g i) (r i)
      have e4 := Fold.roundPoly_eval_self (fun _ : Fin 1 => fun _ => (1 : K)) (fun _ => TE) r i
      have e5 : cl i.succ = Fold.nextClaim (cl i.castSucc) (g i) (r i) := Fold.claims_succ σ g r i
      rw [hji] at e1
      rw [hij] at e2
      simp only [hqq, hp, hG1, eval_sub, hji]
      rw [e3, e4]
      linear_combination e1 - e2 + e5
    · have hjs : j.succ = Fin.last S.ν := Fin.ext (by simp [hj])
      have hlast := hv
      simp only [MaskConsistent] at hlast
      simp only [hqq, hp, hG1, eval_sub, Fold.eval_respPoly, Fold.roundPoly_eval_self]
      rw [← Fold.claims_succ, hjs, hlast, hj, Fold.partialSum_last]
      simp only [Finset.univ_unique, Finset.sum_singleton, Fold.mle_one, one_mul, hTE,
        Fold.mle_zeroExtend hκ]
      ring
  have hlay : P.witness.card = 2 ^ S.ν ∨
      (2 ^ (S.ν - 1) + 2 ≤ P.witness.card ∧ r ⟨0, hν⟩ ≠ 1) := by
    rcases Hd.cube_fill with h | h
    · exact .inl h
    · rcases hr with h' | h'
      · exact .inl h'
      · exact .inr ⟨h, h' hν⟩
  obtain ⟨T, hTsupp, hT⟩ := Fold.roundMask_surjective hν hκ r hlay qq hcons
  set Tκ : Fin P.witness.card → K := fun m => T (Fin.castLE hκ m) with hTκ
  have hTz : T = CoordSumcheck.zeroExtend S.ν Tκ := by
    funext b
    by_cases hb : b.val < P.witness.card
    · rw [CoordSumcheck.zeroExtend_of_lt _ hb]
      exact congrArg T (Fin.ext rfl)
    · rw [CoordSumcheck.zeroExtend_of_le _ (Nat.le_of_not_lt hb)]
      exact hTsupp b (Nat.le_of_not_lt hb)
  set e := P.witness.orderIsoOfFin rfl with he
  have hpos : ∀ m (h : cubePos P m ∈ P.witness), e.symm ⟨cubePos P m, h⟩ = m := fun m h => by
    rw [show (⟨cubePos P m, h⟩ : P.witness) = e m from
      Subtype.ext (Finset.coe_orderIsoOfFin_apply P.witness rfl m).symm, e.symm_apply_apply]
  set wpart : Fin C.k → K := fun j => if h : j ∈ P.witness then Tκ (e.symm ⟨j, h⟩) else 0
  have hcard : P.witness.card ≤ C.k := by simpa using P.witness.card_le_univ
  obtain ⟨σp, hσp⟩ := Ligero.HVZK.privacyOpening_surjective (⊤ : Subfield K) P.nodes_injective
    (fun _ => Subfield.mem_top _) P.witness (y := y) (fun _ => Subfield.mem_top _) hy hyw
    (by have := Hd.t_le_privacy; omega)
    (fun s => ⟨o s - (LigeroInterpolation.interpolate P.nodes wpart).eval (y s),
      Subfield.mem_top _⟩)
  set rv' : Fin C.k → K := fun j =>
    if h : j ∈ P.witness then Tκ (e.symm ⟨j, h⟩) else (σp ⟨j, h⟩ : K) with hrv'
  set rv : Fin C.k → K := fun j => E j - Fold.linear r * rv' j with hrv
  have hrv'pos : ∀ m, rv' (cubePos P m) = Tκ m := fun m => by
    have h := Finset.orderEmbOfFin_mem P.witness rfl m
    simp only [hrv', dite_eq_left (show cubePos P m ∈ P.witness from h), hpos]
  have hsplit : rv' = wpart + fun j => if h : j ∈ P.witness then 0 else (σp ⟨j, h⟩ : K) := by
    funext j
    by_cases h : j ∈ P.witness <;> simp [hrv', wpart, h]
  refine ⟨rv, rv', ?_⟩
  -- the round polynomials of the mask rows
  have hround : ∀ j, Fold.roundPoly (S.weights L 0 α 0) (S.maskTables rv rv') r j = p j := by
    intro j
    have hR : S.rMask.succ ≠ S.rMask'.succ := fun h => Hd.rMask_ne (Fin.succ_injective _ h)
    rw [Fold.roundPoly_eq_sum, Finset.sum_eq_add S.rMask.succ S.rMask'.succ hR
      (fun q _ hq => by
        have ht : (fun _ : Fin 1 => S.maskTables rv rv' q) = fun _ _ => 0 := by
          funext _ b
          simp [maskTables, hq.1, hq.2, CoordSumcheck.zeroExtend]
        rw [ht, Fold.roundPoly_zero_table])
      (by simp) (by simp)]
    have hw1 : (fun _ : Fin 1 => S.weights L 0 α 0 S.rMask.succ) = fun _ _ => (1 : K) := by
      funext _ b
      simp [weights, rowGamma, hR]
    have hw2 : (fun _ : Fin 1 => S.weights L 0 α 0 S.rMask'.succ) =
        fun _ b => Fold.popcount S.ν b.val := by
      funext _ b
      simp [weights, rowGamma, hR.symm]
    have ht1 : (fun _ : Fin 1 => S.maskTables rv rv' S.rMask.succ) =
        fun _ b => 1 * TE b + (-Fold.linear r) * T b := by
      funext _ b
      rw [hTz]
      simp only [maskTables, ite_eq_right hR, add_zero, hTE]
      by_cases hb : b.val < P.witness.card
      · simp only [CoordSumcheck.zeroExtend_of_lt _ hb, hrv, hrv'pos, ite_true]
        ring
      · simp [CoordSumcheck.zeroExtend_of_le _ (Nat.le_of_not_lt hb)]
    have ht2 : (fun _ : Fin 1 => S.maskTables rv rv' S.rMask'.succ) = fun _ => T := by
      funext _ b
      rw [hTz]
      simp only [maskTables, ite_eq_right hR.symm, zero_add]
      by_cases hb : b.val < P.witness.card
      · simp only [CoordSumcheck.zeroExtend_of_lt _ hb, hrv'pos, ite_true]
      · simp [CoordSumcheck.zeroExtend_of_le _ (Nat.le_of_not_lt hb)]
    rw [hw1, hw2, ht1, ht2, Fold.roundPoly_linComb_tables (t := fun _ => TE) (t' := fun _ => T)]
    have hω : Fold.roundPoly (fun _ : Fin 1 => fun b : Fin (2 ^ S.ν) => Fold.popcount S.ν b.val)
        (fun _ => T) r j - Polynomial.C (Fold.linear r) *
          Fold.roundPoly (fun _ : Fin 1 => fun _ => (1 : K)) (fun _ => T) r j =
        Fold.roundPoly (fun _ : Fin 1 => Fold.omega r) (fun _ => T) r j := by
      have h := Fold.roundPoly_linComb_weights (fun _ : Fin 1 => fun b : Fin (2 ^ S.ν) =>
        Fold.popcount S.ν b.val) (fun _ _ => (1 : K)) (fun _ => T) 1 (-Fold.linear r) r j
      have hw : (fun (_ : Fin 1) (b : Fin (2 ^ S.ν)) =>
          1 * Fold.popcount (K := K) S.ν b.val + -Fold.linear r * 1) =
          fun _ => Fold.omega r := by
        funext _ b
        simp only [Fold.omega]
        ring
      rw [hw] at h
      rw [h]
      simp only [map_one, one_mul, map_neg]
      ring
    have hq := hT j
    rw [← hω] at hq
    simp only [hqq, hG1] at hq
    rw [map_one, one_mul, map_neg]
    linear_combination hq
  have hσ : σ = ∑ m : Fin P.witness.card,
      (rv (cubePos P m) + Fold.popcount S.ν m.val * rv' (cubePos P m)) := by
    have h0 : cl 0 = σ := rfl
    have hq0 := Fold.roundPoly_endpoints (fun _ : Fin 1 => Fold.omega r) (fun _ => T) r ⟨0, hν⟩
    have hg0 := Fold.roundPoly_endpoints (fun _ : Fin 1 => fun _ => (1 : K)) (fun _ => TE) r
      ⟨0, hν⟩
    rw [hT, Fold.partialSum_zero] at hq0
    rw [Fold.partialSum_zero] at hg0
    have hp0 := respPoly_endpoints (cl (⟨0, hν⟩ : Fin S.ν).castSucc) (g ⟨0, hν⟩)
    have hc0 : cl (⟨0, hν⟩ : Fin S.ν).castSucc = σ := h0
    rw [hc0] at hp0
    have hpq : p ⟨0, hν⟩ = qq ⟨0, hν⟩ + G1 ⟨0, hν⟩ := by simp [hqq]
    rw [← hp0, show Fold.respPoly σ (g ⟨0, hν⟩) = p ⟨0, hν⟩ from by
      show Fold.respPoly σ _ = Fold.respPoly (cl (⟨0, hν⟩ : Fin S.ν).castSucc) _
      rw [hc0], hpq,
      eval_add, eval_add, add_add_add_comm, hq0, hg0]
    simp only [Finset.univ_unique, Finset.sum_singleton, one_mul, hTE, hTz,
      sum_zeroExtend hκ, CoordSumcheck.sum_mul_zeroExtend hκ, Fold.omega,
      Finset.sum_add_distrib, hrv, hrv'pos]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [Fin.val_castLE]
    ring
  refine Prod.ext (funext fun s => ?_) (Prod.ext hσ.symm (Prod.ext (funext fun j => ?_)
    (funext fun w => ?_)))
  · show LigeroInterpolation.interpolateEval P.nodes rv' (y s) = o s
    rw [← LigeroInterpolation.eval_interpolate, hsplit, LigeroInterpolation.interpolate_add,
      eval_add]
    have := congrArg (fun z : Fin S.t → (⊤ : Subfield K) => (z s : K)) hσp
    simp only [Ligero.HVZK.privacyOpening_apply] at this
    rw [this]
    ring
  · show Fold.roundCoeffs (S.weights L 0 α 0) (S.maskTables rv rv') r j = g j
    rw [Fold.roundCoeffs_eq, hround]
    exact Prod.ext (coeff_respPoly _ _).1 (coeff_respPoly _ _).2
  · show rv w + Fold.linear r * rv' w = E w
    simp only [hrv]
    ring

/-! ### The challenges of a challenge vector -/

variable (S) in
/-- The challenge `(γ, α)` of a challenge vector. -/
def chTest (ch : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Challenges) : TestChallenge K S.nW nL :=
  testOf ((S.proofOf (fun _ => 0) (fun _ _ _ _ => 0) (fun _ _ _ => 0)).transcript ch)

variable (S) in
/-- The challenge `ρ` of a challenge vector. -/
def chRho (ch : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Challenges) : K :=
  rhoOf ((S.proofOf (fun _ => 0) (fun _ _ _ _ => 0) (fun _ _ _ => 0)).transcript ch)

variable (S) in
/-- The round challenges of a challenge vector, the first read in `K` through `val`. -/
def chPoint (ch : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Challenges) : Fin S.ν → K :=
  pointOf S.val ((S.proofOf (fun _ => 0) (fun _ _ _ _ => 0) (fun _ _ _ => 0)).transcript ch)

omit [Fintype ι] [Fintype Q] [Fintype Lin] in
/-- **The challenges of every honest transcript are the challenge vector's.** -/
theorem challenges_of_causal (H : CausalTranscript (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν))
    (ch : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Challenges) :
    testOf (H.transcript ch) = S.chTest ch ∧ rhoOf (H.transcript ch) = S.chRho ch ∧
      pointOf S.val (H.transcript ch) = S.chPoint ch ∧ queryOf (H.transcript ch) = chQuery ch := by
  set H0 := S.proofOf (fun _ => 0) (fun _ _ _ _ => 0) (fun _ _ _ => 0)
  refine ⟨?_, ?_, funext fun j => ?_, ?_⟩
  · rw [chTest, testOf_eq, testOf_eq, H.challenge, H0.challenge]
  · rw [chRho, rhoOf_eq, rhoOf_eq, H.challenge, H0.challenge]
  · obtain ⟨e, he⟩ :=
      exists_pointOf_eq (N := N) (nW := S.nW) (nL := nL) (k := C.k) (t := S.t) S.val j
    rw [chPoint, he, he, H.challenge, H0.challenge]
  · rw [queryOf_eq, H.challenge, chQuery_eq]

omit [Fintype ι] [Fintype Q] [Fintype Lin] in
/-- The first round's challenge is a value of `val`. -/
theorem exists_pointOf_zero (T : Full K Ch₁ N S.nW nL C.k S.t S.ν) (h : 0 < S.ν) :
    ∃ c, pointOf S.val T ⟨0, h⟩ = S.val c := by
  unfold pointOf
  generalize T.right.left = tr
  revert tr
  generalize S.ν = n at h ⊢
  cases n with
  | zero => omega
  | succ n => exact fun tr => ⟨oneValue tr.right.left, rfl⟩

/-! ### The simulator -/

/-- **The simulator's coins**: the opened entries of each data row in its blinding field (those of
`R` and `R′` unused), the rows `R` and `R′`, and `H1`. -/
@[ext] structure Hiding.SimCoins where
  /-- The opened entries of each data row. -/
  openings : ∀ row : Fin R, Fin S.t → Hd.layout.field row
  /-- The values of `R` of the mask view. -/
  rv : Fin C.k → K
  /-- The values of `R′` of the mask view. -/
  rv' : Fin C.k → K
  /-- The response `H1`. -/
  h1 : Fin (C.k + S.s) → K

/-- The simulator's coins as a product. -/
def Hiding.SimCoins.equivProd : Hd.SimCoins ≃ (∀ row : Fin R, Fin S.t → Hd.layout.field row) ×
    (Fin C.k → K) × (Fin C.k → K) × (Fin (C.k + S.s) → K) where
  toFun c := (c.openings, c.rv, c.rv', c.h1)
  invFun y := ⟨y.1, y.2.1, y.2.2.1, y.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The simulator's coins are enumerated through the blinding fields' decidable membership. -/
instance [Fintype K] : Fintype Hd.SimCoins :=
  letI := Hd.layout.decEq
  Fintype.ofEquiv _ (Hiding.SimCoins.equivProd Hd).symm
/-- The simulator coins are nonempty. -/
instance : Nonempty Hd.SimCoins := ⟨⟨fun _ _ => 0, 0, 0, 0⟩⟩

/-- **The simulated column at the `i`-th queried point `y`**: the data entries from the coins
(`R′` from the mask row `rv′`), `R` solved from the `E` check and `f*` from the `H1` check. -/
def simColumn (ctx : Ctx) (B : Fin R → Fin (S.s + 1) → K) (tc : TestChallenge K S.nW nL)
    (ρ : K) (r : Fin S.ν → K) (E : Fin C.k → K) (sc : Hd.SimCoins) (i : Fin S.t) (y : K) :
    Column K R :=
  let base : Fin R → K := fun row => if row = S.rMask then 0 else
    if row = S.rMask' then LigeroInterpolation.interpolateEval P.nodes sc.rv' y
    else (sc.openings row i : K)
  let rEntry := LigeroInterpolation.interpolateEval P.nodes E y -
    Fold.linear r * base S.rMask' - ∑ q, (S.rowGamma tc.1 q + ρ * Fold.mle
      (CoordSumcheck.zeroExtend S.ν (cWeight (S.linearSystem (rows ctx)) tc.2 q)) r) *
        (Fin.cons 0 base : Fin (R + 1) → K) q
  let data : Fin R → K := fun row => if row = S.rMask then rEntry else base row
  ⟨evalCoeffs sc.h1 y - ∑ q, evalCoeffs (B q) y * data q, data⟩

/-- **The simulator** of mode Eval: on the context, the batching challenge, the proof-phase
challenges and its coins, the view: the leaves at the queried columns (`simColumn`), `B` and `H1`
as the commit rounds, and the proof phase with the mask view of the rows `R`, `R′` of the coins
(`maskView`) shifted by the particular view `σ = −ρ τ`.

Running time: the prepared linear system from the rows (one pass over the placement per row);
the batched constraint weights `c_q` (`O(nL · (R + 1) · κ)` field operations) and their
extensions at `r` (`O((R + 1) · 2^ν · ν)`); the round coefficients of the two mask rows by folds
(`O(R · 2^ν)` per round, `O(R · 2^ν · ν)` in all); per queried column `O(R · k + R)` field
operations; the leaves by a search over the `t` queried columns at each of the `N` positions.
The coins are drawn directly, with no enumeration. This running time is argued here, not proved
in Lean. -/
def simulate [Fintype K] [DecidableEq K] [Fintype Ch₁] [Inhabited Ch₁] [DecidableEq Ch₁] (ctx : Ctx)
    (chc : (commitSpec K R C.k S.s).Challenges)
    (ch : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Challenges) (sc : Hd.SimCoins) :
    (S.commitProve rows).View :=
  let B := chc (batchIdx K R C.k S.s)
  let tc := S.chTest ch
  let ρ := S.chRho ch
  let r := S.chPoint ch
  let q := chQuery ch
  let L := S.linearSystem (rows ctx)
  let mv := S.maskView L tc.2 ρ r (fun i => C.D (q i)) sc.rv sc.rv'
  ⟨fun (j : Fin N) => if h : ∃ i, q i = j then
      some (simColumn Hd rows ctx B tc ρ r mv.2.2.2 sc (Fin.find (fun i => q i = j) h) (C.D j))
      else none,
    commitTranscript B sc.h1,
    (S.proofOf (fun _ => mv.2.1 - ρ * target L tc.2) (fun _ _ _ j => mv.2.2.1 j)
      (fun _ _ _ => mv.2.2.2)).transcript ch⟩

/-- **The simulator of mode Eval** as a commit-and-prove simulator.

Running time: one call of `simulate`, whose running time is argued in its docstring; the wrapper
adds no work. This running time is argued here, not proved in Lean. -/
def honestSim [Fintype K] [DecidableEq K] [Fintype Ch₁] [Inhabited Ch₁] [DecidableEq Ch₁] :
    (S.commitProve rows).Sim where
  SimCoins := Hd.SimCoins
  sim c chc ch sc := simulate Hd rows c chc ch sc

/-! ### The simulation of the honest view -/

omit [Fintype ι] [Fintype Q] [Fintype Lin] in
/-- **The mask view is additive** in the two mask rows. -/
theorem maskView_add (L : Ligero.Tableau.LinearSystem (nL := nL) C P) (α : Fin nL → K) (ρ : K)
    (r : Fin S.ν → K) (y : Fin S.t → K) (a b a' b' : Fin C.k → K) :
    S.maskView L α ρ r y (a + a') (b + b') =
      S.maskView L α ρ r y a b + S.maskView L α ρ r y a' b' := by
  have hT : S.maskTables (a + a') (b + b') = fun q m =>
      1 * S.maskTables a b q m + 1 * S.maskTables a' b' q m := by
    funext q m
    simp only [maskTables, one_mul]
    by_cases hm : m.val < P.witness.card
    · simp only [CoordSumcheck.zeroExtend_of_lt _ hm, Pi.add_apply]
      split_ifs <;> ring
    · simp [CoordSumcheck.zeroExtend_of_le _ (Nat.le_of_not_lt hm)]
  refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ (Prod.ext (funext fun j => ?_)
    (funext fun v => ?_)))
  · simp only [maskView, Prod.fst_add, Pi.add_apply, LigeroInterpolation.interpolateEval, add_mul,
      Finset.sum_add_distrib]
  · simp only [maskView, Prod.snd_add, Prod.fst_add, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by ring
  · show Fold.roundCoeffs _ (S.maskTables (a + a') (b + b')) r j =
      Fold.roundCoeffs _ (S.maskTables a b) r j + Fold.roundCoeffs _ (S.maskTables a' b') r j
    rw [Fold.roundCoeffs_eq, Fold.roundCoeffs_eq, Fold.roundCoeffs_eq, hT,
      Fold.roundPoly_linComb_tables]
    simp only [map_one, one_mul, coeff_add, Prod.mk_add_mk]
  · simp only [maskView, Prod.snd_add, Pi.add_apply]
    ring

/-- The round polynomials of zero weights vanish. -/
theorem roundPoly_zero_weight {ν nw : ℕ} (t : Fin nw → Fin (2 ^ ν) → K) (r : Fin ν → K)
    (j : Fin ν) : Fold.roundPoly (fun _ _ => (0 : K)) t r j = 0 := by
  have h := Fold.roundPoly_linComb_weights (fun _ _ => (0 : K)) (fun _ _ => 0) t 0 0 r j
  simp only [mul_zero, add_zero, map_zero, zero_mul] at h
  exact h

/-- The batched constraint weights of `f*`, `R` and `R′` vanish. -/
theorem Hiding.cWeight_masks (Hd : S.Hiding) (ctx : Ctx) (α : Fin nL → K) {q : Fin (R + 1)}
    (hq : q = 0 ∨ q = S.rMask.succ ∨ q = S.rMask'.succ) :
    cWeight (S.linearSystem (rows ctx)) α q = 0 := by
  rcases hq with rfl | rfl | rfl
  · exact cWeight_zero _ _
  · funext m
    simp [cWeight, (Hd.coeff_rMask rows ctx _ _).1]
  · funext m
    simp [cWeight, (Hd.coeff_rMask rows ctx _ _).2]

variable (S) in
omit [Fintype ι] [Fintype Q] [Fintype Lin] in
/-- The scalar of `γ` on `f*`, `R` and `R′` vanishes. -/
theorem rowGamma_masks (γ : Fin S.nW → K) {q : Fin (R + 1)}
    (hq : q = 0 ∨ q = S.rMask.succ ∨ q = S.rMask'.succ) : S.rowGamma γ q = 0 :=
  Finset.sum_eq_zero fun w _ => if_neg fun h => by
    rcases hq with rfl | rfl | rfl
    · exact Fin.succ_ne_zero _ h.symm
    · exact (S.witRows w).2.1 (Fin.succ_injective _ h).symm
    · exact (S.witRows w).2.2 (Fin.succ_injective _ h).symm

/-- The coefficients of `f*`, `R` and `R′` in `E` beyond their fixed weights vanish. -/
theorem Hiding.coef_masks (Hd : S.Hiding) (ctx : Ctx) (tc : TestChallenge K S.nW nL) (ρ : K)
    (r : Fin S.ν → K) {q : Fin (R + 1)} (hq : q = 0 ∨ q = S.rMask.succ ∨ q = S.rMask'.succ) :
    S.rowGamma tc.1 q +
      ρ * Fold.mle (CoordSumcheck.zeroExtend S.ν (cWeight (S.linearSystem (rows ctx)) tc.2 q)) r =
      0 := by
  rw [S.rowGamma_masks tc.1 hq, Hd.cWeight_masks rows ctx tc.2 hq]
  simp [Fold.mle, CoordSumcheck.zeroExtend]

/-- The weight tables of `f*`, `R`, `R′` at `(γ, α, ρ)` are those at `(0, α, 0)`. -/
theorem Hiding.weights_masks (Hd : S.Hiding) (ctx : Ctx) (γ : Fin S.nW → K) (α : Fin nL → K)
    (ρ : K) {q : Fin (R + 1)} (hq : q = 0 ∨ q = S.rMask.succ ∨ q = S.rMask'.succ) :
    S.weights (S.linearSystem (rows ctx)) γ α ρ q =
      S.weights (S.linearSystem (rows ctx)) 0 α 0 q := by
  have hg : ∀ γ' : Fin S.nW → K, S.rowGamma γ' q = 0 := fun γ' =>
    Finset.sum_eq_zero fun w _ => if_neg fun h => by
      rcases hq with rfl | rfl | rfl
      · exact Fin.succ_ne_zero _ h.symm
      · exact (S.witRows w).2.1 (Fin.succ_injective _ h).symm
      · exact (S.witRows w).2.2 (Fin.succ_injective _ h).symm
  funext m
  simp [weights, hg, Hd.cWeight_masks rows ctx α hq, CoordSumcheck.zeroExtend]

/-- **The view of the honest prover's mask-dependent messages** at `(γ, α, ρ)`, `r` and the
queried points `y`: the opened entries of `R′`, `σ + ρ τ`, the round messages and `E`. -/
noncomputable def Hiding.honestView (ctx : Ctx) (x : ι → K) (c : Hd.Coins)
    (tc : TestChallenge K S.nW nL) (ρ : K) (r : Fin S.ν → K) (y : Fin S.t → K) :
    (Fin S.t → K) × K × (Fin S.ν → K × K) × (Fin C.k → K) :=
  (fun i => LigeroInterpolation.interpolateEval P.nodes c.rv' (y i),
    Hd.sigma x c tc.1 + ρ * target (S.linearSystem (rows ctx)) tc.2,
    fun j => Hd.roundMsgs rows ctx x c tc ρ r j, Hd.eValues rows ctx x c tc ρ r)

omit [Fintype ι] [Fintype Q] [Fintype Lin] in
/-- The honest data rows other than `R`, `R′` do not read the mask rows' coins. -/
theorem Hiding.tablePolys_succ_congr (x : ι → K) {c c' : Hd.Coins} (h : c.privacy = c'.privacy)
    {i : Fin R} (hR : i ≠ S.rMask) (hR' : i ≠ S.rMask') :
    Hd.tablePolys x c i.succ = Hd.tablePolys x c' i.succ := by
  simp only [tablePolys, Fin.cons_succ, dataPoly, rowValues, hR, hR', ↓reduceIte, h]

/-- **The honest view splits** into the mask view of the coins' rows `R`, `R′` and the honest view
at zero rows `R`, `R′`, `f*`. -/
theorem Hiding.honestView_split (ctx : Ctx) (x : ι → K) (c : Hd.Coins)
    (tc : TestChallenge K S.nW nL) (ρ : K) (r : Fin S.ν → K) (y : Fin S.t → K) :
    Hd.honestView rows ctx x c tc ρ r y =
      S.maskView (S.linearSystem (rows ctx)) tc.2 ρ r y c.rv c.rv' +
        Hd.honestView rows ctx x ⟨c.privacy, 0, 0, 0⟩ tc ρ r y := by
  set c0 : Hd.Coins := ⟨c.privacy, 0, 0, 0⟩
  set L := S.linearSystem (rows ctx)
  have hpriv : c.privacy = c0.privacy := rfl
  have hR : S.rMask.succ ≠ S.rMask'.succ := fun h => Hd.rMask_ne (Fin.succ_injective _ h)
  have hz1 : (0 : Fin (R + 1)) ≠ S.rMask.succ := (Fin.succ_ne_zero _).symm
  have hz2 : (0 : Fin (R + 1)) ≠ S.rMask'.succ := (Fin.succ_ne_zero _).symm
  set F : Fin (R + 1) → Fin (2 ^ S.ν) → K := fun q m =>
    if q = 0 then S.tables (Hd.tablePolys x c) 0 m else 0
  have htab : S.tables (Hd.tablePolys x c) = fun q m =>
      1 * S.maskTables c.rv c.rv' q m + 1 * (fun q m =>
        1 * S.tables (Hd.tablePolys x c0) q m + 1 * F q m) q m := by
    funext q m
    simp only [one_mul, F]
    refine Fin.cases ?_ (fun i => ?_) q
    · have h0 : S.tables (Hd.tablePolys x c0) 0 m = 0 := by
        simp [tables, tablePolys, CoordSumcheck.zeroExtend, c0, RSCode.BerlekampWelch.ofCoeffs]
      simp [maskTables, h0, hz1, hz2, CoordSumcheck.zeroExtend]
    · simp only [Fin.succ_ne_zero, ↓reduceIte, add_zero, tables, maskTables]
      by_cases hm : m.val < P.witness.card
      · simp only [CoordSumcheck.zeroExtend_of_lt _ hm, Hd.tablePolys_node]
        by_cases h1 : i = S.rMask
        · subst h1
          simp [(Hd.rowValues_rMask x c).1, (Hd.rowValues_rMask x c0).1, hR, c0]
        by_cases h2 : i = S.rMask'
        · subst h2
          simp [(Hd.rowValues_rMask x c).2, (Hd.rowValues_rMask x c0).2, hR.symm, c0]
        · have hne1 : i.succ ≠ S.rMask.succ := fun h => h1 (Fin.succ_injective _ h)
          have hne2 : i.succ ≠ S.rMask'.succ := fun h => h2 (Fin.succ_injective _ h)
          simp only [hne1, hne2, ↓reduceIte, add_zero, zero_add]
          rw [← Hd.tablePolys_node, ← Hd.tablePolys_node,
            Hd.tablePolys_succ_congr x hpriv h1 h2]
      · simp [CoordSumcheck.zeroExtend_of_le _ (Nat.le_of_not_lt hm)]
  have hF : ∀ j, Fold.roundPoly (S.weights L tc.1 tc.2 ρ) F r j = 0 := fun j => by
    rw [Fold.roundPoly_eq_sum]
    refine Finset.sum_eq_zero fun q _ => ?_
    by_cases hq : q = 0
    · subst hq
      have hw : (fun _ : Fin 1 => S.weights L tc.1 tc.2 ρ 0) = fun _ _ => 0 := by
        funext _ m
        rw [Hd.weights_masks rows ctx tc.1 tc.2 ρ (.inl rfl)]
        simp [weights, S.rowGamma_masks _ (.inl rfl), hz1, hz2,
          Hd.cWeight_masks rows ctx tc.2 (.inl rfl)]
      rw [hw, roundPoly_zero_weight]
    · have ht : (fun _ : Fin 1 => F q) = fun _ _ => 0 := by
        funext _ m
        simp [F, hq]
      rw [ht, Fold.roundPoly_zero_table]
  have hM : ∀ j, Fold.roundPoly (S.weights L tc.1 tc.2 ρ) (S.maskTables c.rv c.rv') r j =
      Fold.roundPoly (S.weights L 0 tc.2 0) (S.maskTables c.rv c.rv') r j := fun j => by
    rw [Fold.roundPoly_eq_sum, Fold.roundPoly_eq_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hq : q = S.rMask.succ ∨ q = S.rMask'.succ
    · rw [Hd.weights_masks rows ctx tc.1 tc.2 ρ (.inr hq)]
    · push Not at hq
      have ht : (fun _ : Fin 1 => S.maskTables c.rv c.rv' q) = fun _ _ => 0 := by
        funext _ m
        simp [maskTables, hq.1, hq.2, CoordSumcheck.zeroExtend]
      rw [ht, Fold.roundPoly_zero_table, Fold.roundPoly_zero_table]
  have hwit : ∀ w, Hd.rowValues x c (S.witRows w).1 = Hd.rowValues x c0 (S.witRows w).1 :=
    fun w => by
      unfold Hiding.rowValues
      rw [if_neg (S.witRows w).2.1, if_neg (S.witRows w).2.1, if_neg (S.witRows w).2.2,
        if_neg (S.witRows w).2.2]
  refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ (Prod.ext (funext fun j => ?_)
    (funext fun v => ?_)))
  · simp [honestView, maskView, c0, LigeroInterpolation.interpolateEval]
  · simp only [honestView, maskView, Prod.snd_add, Prod.fst_add, Hiding.sigma, hwit]
    simp only [c0, Pi.zero_apply, mul_zero, add_zero, Finset.sum_const_zero, zero_add]
    ring
  · simp only [honestView, maskView, Prod.snd_add, Prod.fst_add, Pi.add_apply, roundMsgs,
      Fold.roundCoeffs_eq]
    rw [htab, Fold.roundPoly_linComb_tables, Fold.roundPoly_linComb_tables, hF, hM]
    simp only [map_one, one_mul, mul_zero, add_zero, coeff_add, Prod.mk_add_mk]
  · simp only [honestView, maskView, Prod.snd_add, Pi.add_apply, eValues]
    have hsum : ∀ q, (S.rowGamma tc.1 q +
        ρ * Fold.mle (CoordSumcheck.zeroExtend S.ν (cWeight L tc.2 q)) r) *
          (Hd.tablePolys x c q).eval (P.nodes v) =
        (S.rowGamma tc.1 q + ρ * Fold.mle (CoordSumcheck.zeroExtend S.ν (cWeight L tc.2 q)) r) *
          (Hd.tablePolys x c0 q).eval (P.nodes v) := fun q => by
      by_cases hq : q = 0 ∨ q = S.rMask.succ ∨ q = S.rMask'.succ
      · rw [Hd.coef_masks rows ctx tc ρ r hq, zero_mul, zero_mul]
      · push Not at hq
        obtain ⟨i, rfl⟩ := Fin.exists_succ_eq.mpr hq.1
        rw [Hd.tablePolys_succ_congr x hpriv (fun h => hq.2.1 (by rw [h]))
          (fun h => hq.2.2 (by rw [h]))]
    simp only [L] at hsum
    rw [Finset.sum_congr rfl fun q _ => hsum q]
    simp [c0]

/-- **The honest final check** at every challenge: the last running claim from `ρ τ + σ` is
`⟨eq(r, ·), E[cube]⟩`, on admissible cells satisfying the rows. -/
theorem Hiding.honest_final (ctx : Ctx) {x : ι → K}
    (hx : FieldProof.CommitProve.Admits Hd.Admissible (rows ctx) products x) (c : Hd.Coins)
    (tc : TestChallenge K S.nW nL) (ρ : K) (r : Fin S.ν → K) :
    Fold.claims (ρ * target (S.linearSystem (rows ctx)) tc.2 + Hd.sigma x c tc.1)
        (fun j => Hd.roundMsgs rows ctx x c tc ρ r j) r (Fin.last S.ν) =
      ∑ m : Fin P.witness.card, Fold.eqWeight r m.val *
        Hd.eValues rows ctx x c tc ρ r (cubePos P m) := by
  have hres : ∀ l, residual P (S.linearSystem (rows ctx)) (Hd.tablePolys x c) l = 0 :=
    (holds_iff_residual _ _ _).mp (Hd.holds rows ctx hx c)
  rw [← Hd.sum_summand rows ctx x c tc ρ hres]
  exact (Fold.claims_roundCoeffs _ _ r _).trans ((Fold.partialSum_last _ _ r).trans
    (Hd.final_value rows ctx x c tc ρ r))

/-- The honest view at zero mask rows is consistent at target zero. -/
theorem Hiding.honestView_consistent (ctx : Ctx) {x : ι → K}
    (hx : FieldProof.CommitProve.Admits Hd.Admissible (rows ctx) products x) (c : Hd.Coins)
    (tc : TestChallenge K S.nW nL) (ρ : K) (r : Fin S.ν → K) (y : Fin S.t → K) :
    S.MaskConsistent r (Hd.honestView rows ctx x c tc ρ r y) := by
  unfold MaskConsistent honestView
  rw [add_comm]
  exact Hd.honest_final rows ctx hx c tc ρ r

/-- **The simulator's coins of an honest run**: the data rows' openings, the rows `R`, `R′`
shifted by a preimage under the mask map of the honest view at zero mask rows, and `H1`. -/
noncomputable def Hiding.simCoinsOf (ctx : Ctx) {x : ι → K}
    (hx : FieldProof.CommitProve.Admits Hd.Admissible (rows ctx) products x)
    (B : Fin R → Fin (S.s + 1) → K) (tc : TestChallenge K S.nW nL) (ρ : K) (r : Fin S.ν → K)
    (hr : P.witness.card = 2 ^ S.ν ∨ ∀ h : 0 < S.ν, r ⟨0, h⟩ ≠ 1)
    (q : Ligero.Tableau.Query N S.t) (c : Hd.Coins) : Hd.SimCoins :=
  let h := Hd.maskView_surjective (S.linearSystem (rows ctx)) tc.2 ρ r
    (y := fun i => C.D (q i)) (C.D_injective.comp q.injective)
    (fun i j hj => Hd.layout.off_witness (q i) j hj) hr
    (Hd.honestView rows ctx x ⟨c.privacy, 0, 0, 0⟩ tc ρ r fun i => C.D (q i))
    (Hd.honestView_consistent rows ctx hx ⟨c.privacy, 0, 0, 0⟩ tc ρ r fun i => C.D (q i))
  ⟨Ligero.HVZK.openings (Hd.cells x) q c.privacy, c.rv + Classical.choose h,
    c.rv' + Classical.choose (Classical.choose_spec h), Hd.h1 x c B⟩

/-- The mask view of the simulator's coins of an honest run is the honest view. -/
theorem Hiding.maskView_simCoinsOf (ctx : Ctx) {x : ι → K}
    (hx : FieldProof.CommitProve.Admits Hd.Admissible (rows ctx) products x)
    (B : Fin R → Fin (S.s + 1) → K) (tc : TestChallenge K S.nW nL) (ρ : K) (r : Fin S.ν → K)
    (hr : P.witness.card = 2 ^ S.ν ∨ ∀ h : 0 < S.ν, r ⟨0, h⟩ ≠ 1)
    (q : Ligero.Tableau.Query N S.t) (c : Hd.Coins) :
    S.maskView (S.linearSystem (rows ctx)) tc.2 ρ r (fun i => C.D (q i))
      (Hd.simCoinsOf rows ctx hx B tc ρ r hr q c).rv
      (Hd.simCoinsOf rows ctx hx B tc ρ r hr q c).rv' =
      Hd.honestView rows ctx x c tc ρ r (fun i => C.D (q i)) := by
  set h := Hd.maskView_surjective (S.linearSystem (rows ctx)) tc.2 ρ r
    (y := fun i => C.D (q i)) (C.D_injective.comp q.injective)
    (fun i j hj => Hd.layout.off_witness (q i) j hj) hr
    (Hd.honestView rows ctx x ⟨c.privacy, 0, 0, 0⟩ tc ρ r fun i => C.D (q i))
    (Hd.honestView_consistent rows ctx hx ⟨c.privacy, 0, 0, 0⟩ tc ρ r fun i => C.D (q i))
  show S.maskView _ tc.2 ρ r _ (c.rv + Classical.choose h)
    (c.rv' + Classical.choose (Classical.choose_spec h)) = _
  rw [maskView_add, Classical.choose_spec (Classical.choose_spec h),
    Hd.honestView_split rows ctx x c]

omit [Fintype ι] [Fintype Q] [Fintype Lin] in
/-- The first challenge of a challenge vector is not `1` unless the cube is filled. -/
theorem Hiding.chPoint_first (Hd : S.Hiding)
    (ch : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Challenges) :
    P.witness.card = 2 ^ S.ν ∨ ∀ h : 0 < S.ν, S.chPoint ch ⟨0, h⟩ ≠ 1 := by
  rcases Hd.first_ne_one with h | h
  · exact .inl h
  · refine .inr fun hν => ?_
    obtain ⟨c, hc⟩ := exists_pointOf_zero (S := S)
      ((S.proofOf (fun _ => 0) (fun _ _ _ _ => 0) (fun _ _ _ => 0)).transcript ch) hν
    rw [chPoint, hc]
    exact h c

/-- **The simulated column of an honest run is the honest column**: the data rows' openings are
the coins, `R′`'s the mask view's, `R`'s solved from the `E` check, and `f*` solved from the `H1`
check. -/
theorem Hiding.simColumn_eq [Fintype K] [DecidableEq K] (ctx : Ctx) {x : ι → K}
    (hx : FieldProof.CommitProve.Admits Hd.Admissible (rows ctx) products x)
    (B : Fin R → Fin (S.s + 1) → K) (tc : TestChallenge K S.nW nL) (ρ : K) (r : Fin S.ν → K)
    (hr : P.witness.card = 2 ^ S.ν ∨ ∀ h : 0 < S.ν, r ⟨0, h⟩ ≠ 1)
    (q : Ligero.Tableau.Query N S.t) (c : Hd.Coins) (i : Fin S.t) :
    simColumn Hd rows ctx B tc ρ r (Hd.eValues rows ctx x c tc ρ r)
      (Hd.simCoinsOf rows ctx hx B tc ρ r hr q c) i (C.D (q i)) = (Hd.commit x c).column (q i) := by
  set y := C.D (q i) with hy
  set sc := Hd.simCoinsOf rows ctx hx B tc ρ r hr q c with hsc
  have hmv := Hd.maskView_simCoinsOf rows ctx hx B tc ρ r hr q c
  have hR' : LigeroInterpolation.interpolateEval P.nodes sc.rv' y =
      (Hd.dataPoly x c S.rMask').eval y := by
    have h1 := congrFun (congrArg Prod.fst hmv) i
    simp only [maskView, honestView] at h1
    rw [h1, ← LigeroInterpolation.eval_interpolate, dataPoly, (Hd.rowValues_rMask x c).2]
  set base : Fin R → K := fun row => if row = S.rMask then 0 else
    if row = S.rMask' then LigeroInterpolation.interpolateEval P.nodes sc.rv' y
    else (sc.openings row i : K) with hbase
  have hb : ∀ row, row ≠ S.rMask → base row = (Hd.dataPoly x c row).eval y := fun row h1 => by
    by_cases h2 : row = S.rMask'
    · subst h2
      simp only [hbase, h1, ↓reduceIte, hR']
    · simp only [hbase, h1, h2, ↓reduceIte, hsc, simCoinsOf, Ligero.HVZK.openings,
        Ligero.HVZK.rowOpening, dataPoly, rowValues]
      rfl
  have hsum : ∑ q', (S.rowGamma tc.1 q' + ρ * Fold.mle (CoordSumcheck.zeroExtend S.ν
      (cWeight (S.linearSystem (rows ctx)) tc.2 q')) r) * (Fin.cons 0 base : Fin (R + 1) → K) q' =
      ∑ q', (S.rowGamma tc.1 q' + ρ * Fold.mle (CoordSumcheck.zeroExtend S.ν
        (cWeight (S.linearSystem (rows ctx)) tc.2 q')) r) * (Hd.tablePolys x c q').eval y := by
    refine Finset.sum_congr rfl fun q' _ => ?_
    by_cases hq : q' = 0 ∨ q' = S.rMask.succ ∨ q' = S.rMask'.succ
    · rw [Hd.coef_masks rows ctx tc ρ r hq, zero_mul, zero_mul]
    · push Not at hq
      obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hq.1
      rw [Fin.cons_succ, hb j fun h => hq.2.1 (by rw [h])]
      rfl
  have hdata : (fun row => if row = S.rMask then
      LigeroInterpolation.interpolateEval P.nodes (Hd.eValues rows ctx x c tc ρ r) y -
        Fold.linear r * base S.rMask' - ∑ q', (S.rowGamma tc.1 q' + ρ * Fold.mle
          (CoordSumcheck.zeroExtend S.ν (cWeight (S.linearSystem (rows ctx)) tc.2 q')) r) *
            (Fin.cons 0 base : Fin (R + 1) → K) q'
      else base row) = fun row => (Hd.dataPoly x c row).eval y := by
    funext row
    by_cases h : row = S.rMask
    · subst h
      rw [ite_eq_left rfl, hsum, Hd.eval_eValues, hb S.rMask' (Ne.symm Hd.rMask_ne)]
      ring
    · rw [ite_eq_right h, hb row h]
  have hH1 : evalCoeffs sc.h1 y = (Hd.h1Poly x c B).eval y :=
    RSCode.BerlekampWelch.evalCoeffs_coeff (Hd.natDegree_h1Poly_lt x c B) y
  have hd : (simColumn Hd rows ctx B tc ρ r (Hd.eValues rows ctx x c tc ρ r) sc i y).data =
      fun row => (Hd.dataPoly x c row).eval y := hdata
  refine Column.ext ?_ hd
  show evalCoeffs sc.h1 y - ∑ q', evalCoeffs (B q') y *
    (simColumn Hd rows ctx B tc ρ r (Hd.eValues rows ctx x c tc ρ r) sc i y).data q' =
      evalCoeffs c.fstar y
  rw [hd, hH1]
  simp only [Hiding.h1Poly, eval_add, eval_finsetSum, eval_mul,
    RSCode.BerlekampWelch.eval_ofCoeffs, add_sub_cancel_right]

/-- Two views with equal fields are equal. -/
theorem view_ext {CP : FieldProof.CommitProve K ι products Ctx rows} {v w : CP.View}
    (h1 : v.leaves = w.leaves) (h2 : v.rounds = w.rounds) (h3 : v.transcript = w.transcript) :
    v = w := by
  cases v
  cases w
  cases h1
  cases h2
  cases h3
  rfl

/-- **The simulated leaves of an honest run are the honest leaves.** -/
theorem Hiding.simulate_leaves [Fintype K] [DecidableEq K] [Fintype Ch₁] [Inhabited Ch₁]
    [DecidableEq Ch₁] (ctx : Ctx) {x : ι → K}
    (hx : FieldProof.CommitProve.Admits Hd.Admissible (rows ctx) products x)
    (chc : (commitSpec K R C.k S.s).Challenges)
    (ch : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Challenges) (c : Hd.Coins) :
    (simulate Hd rows ctx chc ch (Hd.simCoinsOf rows ctx hx (chc (batchIdx K R C.k S.s))
      (S.chTest ch) (S.chRho ch) (S.chPoint ch) (Hd.chPoint_first ch) (chQuery ch) c)).leaves =
      (S.commitProve rows).comView.see ch (Hd.commit x c) := by
  set B := chc (batchIdx K R C.k S.s)
  set tc := S.chTest ch
  set ρ := S.chRho ch
  set r := S.chPoint ch
  set q := chQuery ch
  set sc := Hd.simCoinsOf rows ctx hx B tc ρ r (Hd.chPoint_first ch) q c
  have hmv := Hd.maskView_simCoinsOf rows ctx hx B tc ρ r (Hd.chPoint_first ch) q c
  simp only [simulate]
  rw [hmv]
  funext j
  by_cases h : ∃ i, q i = j
  · obtain ⟨i, rfl⟩ := h
    have hs : Fin.find (fun i' => q i' = q i) ⟨i, rfl⟩ = i :=
      q.injective (Fin.find_spec (p := fun i' => q i' = q i) ⟨i, rfl⟩)
    have hmem : q i ∈ (S.commitProve rows).comView.queries ch :=
      Finset.mem_map_of_mem _ (Finset.mem_univ i)
    rw [dite_eq_left ⟨i, rfl⟩, hs]
    refine Eq.trans ?_ (MessageView.see_of_mem _ hmem (Hd.commit x c)).symm
    exact congrArg some (Hd.simColumn_eq rows ctx hx B tc ρ r _ q c i)
  · have hj : j ∉ (S.commitProve rows).comView.queries ch := by
      intro hm
      obtain ⟨i, -, hi⟩ := Finset.mem_map.mp hm
      exact h ⟨i, hi⟩
    rw [dite_eq_right h]
    unfold MessageView.see
    split_ifs with hq'
    · exact absurd hq' hj
    · rfl

/-- **The simulated proof phase of an honest run is the honest proof phase.** -/
theorem Hiding.simulate_transcript [Fintype K] [DecidableEq K] [Fintype Ch₁] [Inhabited Ch₁]
    [DecidableEq Ch₁] (ctx : Ctx) {x : ι → K}
    (hx : FieldProof.CommitProve.Admits Hd.Admissible (rows ctx) products x)
    (chc : (commitSpec K R C.k S.s).Challenges)
    (ch : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Challenges) (c : Hd.Coins) :
    (simulate Hd rows ctx chc ch (Hd.simCoinsOf rows ctx hx (chc (batchIdx K R C.k S.s))
      (S.chTest ch) (S.chRho ch) (S.chPoint ch) (Hd.chPoint_first ch) (chQuery ch) c)).transcript =
      (Hd.prove rows ctx x c ((Hd.commitRounds x c).transcript chc)).transcript ch := by
  set B := chc (batchIdx K R C.k S.s)
  set tc := S.chTest ch with htc
  set ρ := S.chRho ch
  set r := S.chPoint ch
  set q := chQuery ch
  set sc := Hd.simCoinsOf rows ctx hx B tc ρ r (Hd.chPoint_first ch) q c
  have hmv := Hd.maskView_simCoinsOf rows ctx hx B tc ρ r (Hd.chPoint_first ch) q c
  obtain ⟨hσ, hresp, hmsg⟩ := Hd.prove_values rows ctx x c ((Hd.commitRounds x c).transcript chc) ch
  obtain ⟨ht, hρ, hr, hq⟩ := challenges_of_causal (S := S)
    (Hd.prove rows ctx x c ((Hd.commitRounds x c).transcript chc)) ch
  simp only [simulate]
  rw [hmv]
  obtain ⟨g1, g2, g3⟩ := S.proofOf_values
    (fun _ => (Hd.honestView rows ctx x c tc ρ r fun i => C.D (q i)).2.1 -
      ρ * target (S.linearSystem (rows ctx)) tc.2)
    (fun _ _ _ j => (Hd.honestView rows ctx x c tc ρ r fun i => C.D (q i)).2.2.1 j)
    (fun _ _ _ => (Hd.honestView rows ctx x c tc ρ r fun i => C.D (q i)).2.2.2) ch
  obtain ⟨ht', hρ', hr', hq''⟩ := challenges_of_causal (S := S)
    (S.proofOf (fun _ => (Hd.honestView rows ctx x c tc ρ r fun i => C.D (q i)).2.1 -
      ρ * target (S.linearSystem (rows ctx)) tc.2)
    (fun _ _ _ j => (Hd.honestView rows ctx x c tc ρ r fun i => C.D (q i)).2.2.1 j)
    (fun _ _ _ => (Hd.honestView rows ctx x c tc ρ r fun i => C.D (q i)).2.2.2)) ch
  refine (full_ext (val := S.val) (ht'.trans ht.symm) ?_ (hρ'.trans hρ.symm) ?_
    (hr'.trans hr.symm) ?_ (hq''.trans hq.symm))
  · rw [g1, hσ, ht, ← htc]
    simp only [honestView]
    ring
  · funext j
    rw [g3 j, hmsg, ht, hρ, hr]
    rfl
  · rw [g2, hresp, ht, hρ, hr]
    rfl

/-- **The simulator on the coins of an honest run is the honest view.** -/
theorem Hiding.simulate_simCoinsOf [Fintype K] [DecidableEq K] [Fintype Ch₁] [Inhabited Ch₁]
    [DecidableEq Ch₁] (ctx : Ctx) {x : ι → K}
    (hx : FieldProof.CommitProve.Admits Hd.Admissible (rows ctx) products x)
    (chc : (commitSpec K R C.k S.s).Challenges)
    (ch : (proofSpec K Ch₁ N S.nW nL C.k S.t S.ν).Challenges) (c : Hd.Coins) :
    simulate Hd rows ctx chc ch (Hd.simCoinsOf rows ctx hx (chc (batchIdx K R C.k S.s))
      (S.chTest ch) (S.chRho ch) (S.chPoint ch) (Hd.chPoint_first ch) (chQuery ch) c) =
      (S.commitProve rows).view ch (Hd.commit x c) ((Hd.commitRounds x c).transcript chc)
        ((Hd.prove rows ctx x c ((Hd.commitRounds x c).transcript chc)).transcript ch) := by
  refine view_ext rows (Hd.simulate_leaves rows ctx hx chc ch c) ?_
    (Hd.simulate_transcript rows ctx hx chc ch c)
  rfl

/-- **The coins of an honest run are uniform**: the data rows' openings by the privacy values
(`Ligero.HVZK.openings_uniform`), the rows `R`, `R′` by themselves shifted, and `H1` by `f*`. -/
theorem Hiding.uniform_simCoinsOf [Fintype K] [DecidableEq K] (ctx : Ctx) {x : ι → K}
    (hx : FieldProof.CommitProve.Admits Hd.Admissible (rows ctx) products x)
    (B : Fin R → Fin (S.s + 1) → K) (tc : TestChallenge K S.nW nL) (ρ : K) (r : Fin S.ν → K)
    (hr : P.witness.card = 2 ^ S.ν ∨ ∀ h : 0 < S.ν, r ⟨0, h⟩ ≠ 1)
    (q : Ligero.Tableau.Query N S.t) :
    Uniform (Hd.simCoinsOf rows ctx hx B tc ρ r hr q) := by
  let coin : (∀ row : Fin R, Ligero.HVZK.Privacy P → Hd.layout.field row) →
      (Fin C.k → K) × (Fin C.k → K) → (Fin (C.k + S.s) → K) → Hd.Coins :=
    fun p rr f => ⟨p, rr.1, rr.2, f⟩
  let e : Hd.Coins ≃ (∀ row : Fin R, Ligero.HVZK.Privacy P → Hd.layout.field row) ×
      (((Fin C.k → K) × (Fin C.k → K)) × (Fin (C.k + S.s) → K)) :=
    { toFun := fun c => (c.privacy, ((c.rv, c.rv'), c.fstar))
      invFun := fun z => ⟨z.1, z.2.1.1, z.2.1.2, z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e' : Hd.SimCoins ≃ (∀ row : Fin R, Fin S.t → Hd.layout.field row) ×
      (((Fin C.k → K) × (Fin C.k → K)) × (Fin (C.k + S.s) → K)) :=
    { toFun := fun sc => (sc.openings, ((sc.rv, sc.rv'), sc.h1))
      invFun := fun z => ⟨z.1, z.2.1.1, z.2.1.2, z.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g := Hd.simCoinsOf rows ctx hx B tc ρ r hr q
  let Bm : (∀ row : Fin R, Ligero.HVZK.Privacy P → Hd.layout.field row) →
      (Fin C.k → K) × (Fin C.k → K) → (Fin C.k → K) × (Fin C.k → K) :=
    fun p rr => ((g (coin p rr 0)).rv, (g (coin p rr 0)).rv')
  let Dm : (∀ row : Fin R, Ligero.HVZK.Privacy P → Hd.layout.field row) →
      (Fin C.k → K) × (Fin C.k → K) → (Fin (C.k + S.s) → K) → Fin (C.k + S.s) → K :=
    fun p rr f => (g (coin p rr f)).h1
  refine uniform_of_equiv e e' ?_
  have key : (fun z => e' (g (e.symm z))) = fun z =>
      (Ligero.HVZK.openings (Hd.cells x) q z.1, (Bm z.1 z.2.1, Dm z.1 z.2.1 z.2.2)) :=
    funext fun z => rfl
  rw [key]
  have hA : Uniform fun p : (∀ row : Fin R, Ligero.HVZK.Privacy P → Hd.layout.field row) =>
      Ligero.HVZK.openings (Hd.cells x) q p := by
    convert Ligero.HVZK.openings_uniform (Hd.cells x) q Hd.t_le_privacy
  have hrest : ∀ p, Uniform fun z : ((Fin C.k → K) × (Fin C.k → K)) × (Fin (C.k + S.s) → K) =>
      (Bm p z.1, Dm p z.1 z.2) := by
    intro p
    have hB : Uniform (Bm p) := by
      convert Uniform.add_const (Bm p 0) using 1
      funext rr
      refine Prod.ext ?_ ?_ <;> simp [Bm, g, simCoinsOf, coin]
    have hD : ∀ rr, Uniform (Dm p rr) := fun rr => by
      convert uniform_coeff_ofCoeffs_add
        (∑ i, ofCoeffs (B i) * Hd.dataPoly x (coin p rr 0) i) using 1
      rfl
    exact uniform_pair hB hD
  exact uniform_pair hA hrest

/-- **Perfect hiding**: at every fixed vector of admissible cells satisfying the rows and every
challenge, the honest view under uniform coins has the simulator's law. -/
theorem Hiding.hides [Fintype K] [DecidableEq K] [Fintype Ch₁] [Inhabited Ch₁] [DecidableEq Ch₁]
    (ctx : Ctx) (x : ι → K)
    (hx : FieldProof.CommitProve.Admits Hd.Admissible (rows ctx) products x)
    (chc : (S.commitProve rows).commitRounds.Challenges)
    (ch : (S.commitProve rows).spec.Challenges) :
    (fun c : Hd.Coins => (S.commitProve rows).view ch (Hd.commit x c)
      ((Hd.commitRounds x c).transcript chc)
      ((Hd.prove rows ctx x c ((Hd.commitRounds x c).transcript chc)).transcript ch)) =ᵈ
      simulate Hd rows ctx chc ch := by
  have h := (Hd.uniform_simCoinsOf rows ctx hx (chc (batchIdx K R C.k S.s)) (S.chTest ch)
    (S.chRho ch) (S.chPoint ch) (Hd.chPoint_first ch) (chQuery ch)).comp
    (simulate Hd rows ctx chc ch)
  have e : (fun c : Hd.Coins => (S.commitProve rows).view ch (Hd.commit x c)
      ((Hd.commitRounds x c).transcript chc)
      ((Hd.prove rows ctx x c ((Hd.commitRounds x c).transcript chc)).transcript ch)) =
      simulate Hd rows ctx chc ch ∘ Hd.simCoinsOf rows ctx hx (chc (batchIdx K R C.k S.s))
        (S.chTest ch) (S.chRho ch) (S.chPoint ch) (Hd.chPoint_first ch) (chQuery ch) :=
    funext fun c => (Hd.simulate_simCoinsOf rows ctx hx chc ch c).symm
  rw [e]
  exact h

/-- **The honest prover of mode Eval**, simulated by `honestSim`: complete on admissible cells
satisfying the rows, and perfectly hiding. -/
noncomputable def honest [Fintype K] [DecidableEq K] [Fintype Ch₁] [Inhabited Ch₁]
    [DecidableEq Ch₁] : (S.commitProve rows).Honest (honestSim Hd rows) where
  Coins := Hd.Coins
  commit := Hd.commit
  commitRounds := Hd.commitRounds
  prove := Hd.prove rows
  Admissible := Hd.Admissible
  complete c x hx ρ chc ch := Hd.complete rows c x hx ρ chc ch
  hides ctx x hx chc ch := Hd.hides rows ctx x hx chc ch

end Setup

end GordieHowe.PolyTest.Eval
