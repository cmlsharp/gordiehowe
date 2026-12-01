-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.SimExtractROM
public import GordieHowe.Model.ROM.Lazy
public import GordieHowe.SPBCS.Extraction.OnlineExtract
public import GordieHowe.Headline

@[expose] public section

/-!
# Weak online simulation extractability of the spBCS compiler in the classical ROM

The paper's `def:bcs-se` in the ROM, for the spBCS compiler (paper `thm:bcs-se`(2)): against
the query-bounded classical adversaries of `def:adversary` (`ROM.QueryBoundedAdversary`) with an
auxiliary output `Z`, an extractor that serves as the oracle of the execution satisfies the oracle
simulation condition with error `0` and the extraction condition with the classical error
`simExtractionErrorROM`.

- `GordieHowe.OracleProg.runAnswers`, `runAnswers_of_prefix`: a classical oracle program run on a list
  of answers; on a list that starts with the answers of an oracle at its queries it returns its
  result against that oracle.
- `SEProg.mapOut`, `SEProg.Result.mapOut`, `run_compose_mapOut`, `trace_compose_mapOut`;
  `ROM.IAlg.mapOut`, `ROM.IAlg.toSEProg_mapOut`, `ROM.QueryBoundedAdversary.mapOut`: relabelling
  the adversary's output, which changes neither the queries nor the simulation oracle's answers.
- `ClaimCheck.romGameAux`: the game of an adversary with output a claim and an auxiliary output in
  `Z`, at a claim check `cv` (`ClaimCheck`), as one classical program against the base oracle: the
  composed run with the simulation oracle (`SEProg.compose`), then `cv`'s queries.
- `ClaimCheck.simLawROM`: the law of the simulated execution's output (claim, auxiliary output,
  queried statements) and `cv`'s verdict, over a uniform base oracle.
- `ClaimCheck.extractionRunROM`, `ClaimCheck.extractionLawROM`: the extractor's execution, which
  lazily samples the base oracle at the game's queries (`ROM.Alg.lazyRun`), answers the assigned
  inputs from the assignment list as the game does, and reads the output from the answers; the
  extractor `dbExtract` reads the table of the lazy run.
- `ClaimCheck.WeakOnlineSimExtractsROM`, `ClaimCheck.WeakOnlineSimulationExtractableROM`: the two
  conditions of `def:bcs-se` in the ROM at `cv`, the oracle simulation condition as the equality of
  the two laws at every value of the adversary's and the simulator's coins;
  `GordieHowe.SPBCS.WeakOnlineSimExtractsROM` and
  `GordieHowe.SPBCS.WeakOnlineSimulationExtractableROM` are them at the spBCS verifier
  (`claimCheck`).
- `ClaimCheck.weak_online_simulation_extractability_rom_of`: every claim check refining the spBCS
  verifier (`ClaimCheck.Refines`; the sealed verifier `claimCheckSealed` is one) satisfies them at
  the classical knowledge error, for a simulator program with any responses;
  `GordieHowe.SPBCS.weak_online_simulation_extractability_rom` (paper `thm:bcs-se`(2)) is the
  spBCS compiler's instance at error `simExtractionErrorROM kq (maxError ε) q`.
-/

namespace GordieHowe.OracleProg

variable {A B R : Type*}

/-- **A program run on a list of answers**: the answers are given to its queries in order; `none`
when they run out before it returns. -/
def runAnswers : OracleProg A B R → List B → Option R
  | pure r, _ => some r
  | query _ _, [] => none
  | query _ k, b :: l => runAnswers (k b) l

/-- **A program run on answers that start with an oracle's answers at its queries** returns its
result against the oracle. -/
theorem runAnswers_of_prefix (h : A → B) :
    ∀ (p : OracleProg A B R) {l : List B}, (p.trace h).map h <+: l → p.runAnswers l = some (p.run h)
  | pure _, _, _ => rfl
  | query a k, [], hl => by
    simp only [trace_query, List.map_cons, List.prefix_nil] at hl
    exact absurd hl (List.cons_ne_nil _ _)
  | query a k, b :: l, hl => by
    rw [trace_query, List.map_cons, List.cons_prefix_cons] at hl
    obtain ⟨rfl, hl⟩ := hl
    exact runAnswers_of_prefix h (k (h a)) hl

/-- **The first queries of a program's padded trace** are the queries of a prefix of its trace. -/
theorem prefix_map_paddedTrace (h : A → B) (pad : A) (p : OracleProg A B R) {l l' : List A}
    (hp : p.trace h = l ++ l') {K : ℕ} (hK : l.length ≤ K) :
    l <+: (List.range K).map (p.paddedTrace h pad) := by
  have ht : ((List.range K).map (p.paddedTrace h pad)).take l.length = l := by
    rw [← List.map_take, List.take_range, Nat.min_eq_left hK]
    refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
    simp only [List.getElem_map, List.getElem_range, paddedTrace, hp,
      List.getElem?_append_left h₂, List.getElem?_eq_getElem h₂, Option.getD_some]
  rw [← ht]
  exact List.take_prefix _ _

end GordieHowe.OracleProg

namespace GordieHowe.SPBCS.SEProg

open GordieHowe.QROM Quantum GordieHowe.QROM

variable {A B Req Resp C C' : Type}

/-- **The adversary tree with its output relabelled by `f`**: the same queries and proof queries. -/
def mapOut (f : C → C') : SEProg A B Req Resp C → SEProg A B Req Resp C'
  | .done c => .done (f c)
  | .query a k => .query a fun b => mapOut f (k b)
  | .request r k => .request r fun o => mapOut f (k o)

/-- **Relabelling the output keeps the query bound.** -/
theorem QueryBound.mapOut (g : C → C') {p : SEProg A B Req Resp C} {n : ℕ}
    (hp : p.QueryBound n) : (p.mapOut g).QueryBound n := by
  induction hp with
  | done o n => exact .done _ n
  | query a k n _ ih => exact .query a _ n ih
  | request r k n _ ih => exact .request r _ n ih

/-- **The result of a composed run with its output relabelled by `f`.** -/
def Result.mapOut (f : C → C') (res : Result A B Req C) : Result A B Req C' :=
  ⟨f res.out, res.ass, res.queried⟩

variable [DecidableEq A] {SC : Type} (Sim : Req → SC → OracleProg A B (NARG.SimOutput A B Resp))
  {Q : ℕ} (c : Fin Q → SC) (f : C → C') (h : A → B)

/-- **The composed run with the output mapped.** -/
theorem compose_mapOut (g : C → C') :
    ∀ (p : SEProg A B Req Resp C) (ass : List (Assignment A B)) (i : ℕ) (qs : List Req),
      compose Sim c (p.mapOut g) ass i qs =
        (compose Sim c p ass i qs).mapOutput fun res => ⟨g res.out, res.ass, res.queried⟩
  | .done o, _, _, _ => rfl
  | .query a k, ass, i, qs => by
    simp only [mapOut, compose, OracleProg.mapOutput, OracleProg.bind]
    congr 1
    funext b
    exact compose_mapOut g (k _) ass i qs
  | .request r k, ass, i, qs => by
    simp only [mapOut, compose]
    split_ifs with hi
    · rw [OracleProg.mapOutput, OracleProg.bind_assoc]
      congr 1
      funext so
      exact compose_mapOut g (k _) _ _ _
    · exact compose_mapOut g (k none) ass i qs

/-- **The composed run of a relabelled tree** has the relabelled result. -/
theorem run_compose_mapOut : ∀ (p : SEProg A B Req Resp C) ass i qs,
    (compose Sim c (p.mapOut f) ass i qs).run h = ((compose Sim c p ass i qs).run h).mapOut f
  | .done _, _, _, _ => rfl
  | .query a k, ass, i, qs => by
    simp only [mapOut, compose, OracleProg.run_query]
    exact run_compose_mapOut (k _) ass i qs
  | .request r k, ass, i, qs => by
    simp only [mapOut, compose]
    split_ifs
    · rw [OracleProg.run_bind, OracleProg.run_bind]
      exact run_compose_mapOut (k _) _ _ _
    · exact run_compose_mapOut (k none) ass i qs

/-- **The composed run of a relabelled tree makes the same queries.** -/
theorem trace_compose_mapOut : ∀ (p : SEProg A B Req Resp C) ass i qs,
    (compose Sim c (p.mapOut f) ass i qs).trace h = (compose Sim c p ass i qs).trace h
  | .done _, _, _, _ => rfl
  | .query a k, ass, i, qs => by
    simp only [mapOut, compose, OracleProg.trace_query]
    rw [trace_compose_mapOut (k _) ass i qs]
  | .request r k, ass, i, qs => by
    simp only [mapOut, compose]
    split_ifs
    · rw [OracleProg.trace_bind, OracleProg.trace_bind, trace_compose_mapOut (k _) _ _ _]
    · exact trace_compose_mapOut (k none) ass i qs

end GordieHowe.SPBCS.SEProg

namespace GordieHowe.ROM

/-! ### Relabelling an adversary's output -/

namespace IAlg

variable {A B Req Resp Out Out' : Type} {m : ℕ}

variable (f : Out → Out')

variable {Resp' : Type} (𝒜' : IAlg A B Req (Option Resp') Out m)

theorem tree_mapOut (t : ℕ) :
    ∀ j hist used, (𝒜'.mapOut f).tree t j hist used = (𝒜'.tree t j hist used).mapOut f
  | 0, _, _ => rfl
  | j + 1, hist, used => by
    change (match 𝒜'.next hist with
      | .query a =>
        if used < t then .query a fun b => (𝒜'.mapOut f).tree t j (hist ++ [.answer b]) (used + 1)
        else .done (f (𝒜'.out hist))
      | .request r => .request r fun o => (𝒜'.mapOut f).tree t j (hist ++ [.response o]) used) =
      SPBCS.SEProg.mapOut f (match 𝒜'.next hist with
      | .query a =>
        if used < t then .query a fun b => 𝒜'.tree t j (hist ++ [.answer b]) (used + 1)
        else .done (𝒜'.out hist)
      | .request r => .request r fun o => 𝒜'.tree t j (hist ++ [.response o]) used)
    split
    · split_ifs
      · simp only [SPBCS.SEProg.mapOut, tree_mapOut t j]
      · rfl
    · simp only [SPBCS.SEProg.mapOut, tree_mapOut t j]

/-- **The tree of the relabelled algorithm** is the tree with its output relabelled. -/
theorem toSEProg_mapOut (t : ℕ) : (𝒜'.mapOut f).toSEProg t = (𝒜'.toSEProg t).mapOut f :=
  𝒜'.tree_mapOut f t m [] 0

end IAlg

namespace QueryBoundedAdversary

variable {A B Req Resp Out Out' : Type} {t : ℕ}

/-- **The adversary with its output relabelled by `f`**: the same coins and algorithms with their
outputs relabelled. -/
def mapOut (f : Out → Out') (𝒜 : QueryBoundedAdversary A B Req Resp Out t) :
    QueryBoundedAdversary A B Req Resp Out' t where
  steps := 𝒜.steps
  Coins := 𝒜.Coins
  coins := 𝒜.coins
  alg r := (𝒜.alg r).mapOut f
  budget r := (𝒜.alg r).budget_mapOut f (𝒜.budget r)

end QueryBoundedAdversary

end GordieHowe.ROM

namespace GordieHowe.SPBCS

/-- **The output of an execution of the simulation-extraction game**: the adversary's claim and
auxiliary output, and the statements it queried. -/
structure SimExtractionView (Cl Z X' : Type) where
  /-- The adversary's claim. -/
  claim : Cl
  /-- The adversary's auxiliary output. -/
  aux : Z
  /-- The statements sent to the simulator. -/
  queried : List X'

end GordieHowe.SPBCS

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM
open scoped NNReal ENNReal BigOperators

variable {ι : Type} {t : SPTerm ι} {Mg : Merges t} {k kN kS L e : ℕ} {n : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (n j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)] {X : Type}

section Generic

variable {X' Z : Type} {C Pf Rs : Type} (cv : ClaimCheck k kN kS L e X Pf)
  (sp : X' → SaltedCoins (FiatShamirSalt kS) C →
    OracleProg (Query k kN kS L) (Out k e) (NARG.SimOutput (Query k kN kS L) (Out k e) Rs))
  {Q : ℕ} (c : Fin Q → SaltedCoins (FiatShamirSalt kS) C)

/-- **The game of an adversary tree with an auxiliary output at the claim check `cv`, as a
classical program**: the composed run with the simulation oracle, then `cv`'s queries on the claim
under the final oracle. -/
def ClaimCheck.romGameAux
    (p : SEProg (Query k kN kS L) (Out k e) X' Rs (Claim X Pf × Z)) :
    OracleProg (Query k kN kS L) (Out k e)
      (SEProg.Result (Query k kN kS L) (Out k e) X' (Claim X Pf × Z)) :=
  (SEProg.compose sp c p [] 0 []).bind fun res =>
    (SEProg.inForce res.ass (cv.prog res.out.1.stmt res.out.1.proof)).bind fun _ => .pure res

/-- **The output and verdict of a composed run's result** against the base oracle `O`: the claim,
the auxiliary output and the queried statements, and whether the claim check `cv` accepts the claim
under the final oracle `O` reprogrammed by the run's assignments; `none` when there is no
result. -/
def ClaimCheck.outcomeOf (O : Query k kN kS L → Out k e) :
    Option (SEProg.Result (Query k kN kS L) (Out k e) X' (Claim X Pf × Z)) →
      NARG.VerifiedOutput (SimExtractionView (Claim X Pf) Z X')
  | some res => ⟨some ⟨res.out.1, res.out.2, res.queried⟩,
      cv.accepts (O.reprogram res.ass) res.out.1.stmt res.out.1.proof⟩
  | none => ⟨none, False⟩

variable {cv sp c} in
/-- **The game of a tree makes the queries of the game of the tree without its auxiliary
output.** -/
theorem ClaimCheck.trace_romGameAux
    (p : SEProg (Query k kN kS L) (Out k e) X' Rs (Claim X Pf × Z))
    (h : Query k kN kS L → Out k e) :
    (cv.romGameAux sp c p).trace h = (cv.romGame sp c (p.mapOut Prod.fst)).trace h := by
  simp only [ClaimCheck.romGameAux, ClaimCheck.romGame, OracleProg.trace_bind,
    OracleProg.trace_pure, SEProg.trace_compose_mapOut]
  rw [SEProg.run_compose_mapOut]
  rfl

/-- **The queries of a program padded to `K` queries** (`OracleProg.toExpansion` after the trivial
algorithm `SPBCS.baseAlg`) are the program's padded trace. -/
theorem queries_baseAlg_append {R : Type} (G : OracleProg (Query k kN kS L) (Out k e) R)
    (pad : Query k kN kS L) (K : ℕ) (h : Query k kN kS L → Out k e) :
    ((SPBCS.baseAlg (k := k) (kN := kN) (kS := kS) (L := L) (e := e)).append
        (OracleProg.toExpansion (fun _ : Unit => G) pad) K).queries h (0 + K) =
      (List.range K).map (G.paddedTrace h pad) := by
  rw [ROM.Alg.queries_append_add]
  exact (Expansion.run_eq_of_next _ h _ (G.paddedTrace_eq_next h pad) K)

variable {tq : ℕ}
  (𝒜 : ROM.QueryBoundedAdversary (Query k kN kS L) (Out k e) X' (Option Rs) (Claim X Pf × Z) tq)

/-- **The adversary's tree at the coins `r` without its auxiliary output** is its tree at those
coins with the output relabelled. -/
theorem _root_.GordieHowe.ROM.QueryBoundedAdversary.alg_mapOut_fst (r : 𝒜.Coins) :
    ((𝒜.mapOut Prod.fst).alg r).toSEProg tq = ((𝒜.alg r).toSEProg tq).mapOut Prod.fst :=
  (𝒜.alg r).toSEProg_mapOut Prod.fst tq

variable [DecidableEq X]

/-- **The simulated execution** (`def:bcs-se`) at the claim check `cv`, the adversary's coins `r`
and the simulator's coins `c`: over a uniform base oracle `h`, the law of the claim, the auxiliary
output, the queried statements and the verdict of `cv` under the final oracle `h` reprogrammed by
the simulator's assignments, in the composed run of the adversary with the simulation oracle
(`SEProg.compose`; its output and final oracle are those of the interactive run,
`ROM.IAlg.out_compose_toSEProg`, `ROM.IAlg.reprogram_compose_toSEProg`). -/
noncomputable def ClaimCheck.simLawROM (r : 𝒜.Coins) :
    PMF (NARG.VerifiedOutput (SimExtractionView (Claim X Pf) Z X')) :=
  (PMF.uniformOfFintype (Query k kN kS L → Out k e)).map fun h =>
    cv.outcomeOf h (some ((SEProg.compose sp c ((𝒜.alg r).toSEProg tq) [] 0 []).run h))

/-- **The game at the coins `r` as a classical `K`-query algorithm**: the game's queries padded to
`K` (`OracleProg.toExpansion`), as in `ClaimCheck.gameLog`. -/
abbrev ClaimCheck.gameAlgROM (r : 𝒜.Coins) (K : ℕ) :
    ROM.Alg (Query k kN kS L) (Out k e) Unit (0 + K) :=
  (SPBCS.baseAlg (k := k) (kN := kN) (kS := kS) (L := L) (e := e)).append
    (OracleProg.toExpansion (fun _ : Unit => cv.romGameAux sp c ((𝒜.alg r).toSEProg tq))
      (.xof (fun _ => 0) fun _ => 0)) K

/-- **The extractor's execution** (`def:bcs-se`) at the adversary's coins `r` and the simulator's
coins `c`, with a table of `K` queries: the extractor answers the queries of the game (the
adversary's, the simulator's and the claim check's, each assigned input from the assignment list as
the game does) by lazy sampling, recording the queries and answers in a table, and the unqueried
points are then filled with uniform values (`ROM.Alg.lazyRun`). The extractor `dbExtract` reads the
table.

Running time: the game's `K` queries, each answered by a table lookup or one uniform sample, and the
game's own computation (the adversary, `Q` runs of the simulator and the claim check); polynomial
when these are. The filling is not part of the extractor's computation: it only gives the oracle
that answers any later query, so every point is answered lazily on demand. This running time is
argued here, not proved in Lean. -/
noncomputable abbrev ClaimCheck.extractionRunROM (r : 𝒜.Coins) (K : ℕ) :
    PMF (ROM.Alg.LazyState (Query k kN kS L) (Out k e) × (Query k kN kS L → Out k e)) :=
  (cv.gameAlgROM sp c 𝒜 r K).lazyRun (0 + K)

/-- **The outcome of the extractor's execution**: the claim, the auxiliary output and the queried
statements read from the answers of the lazy run (`OracleProg.runAnswers` of the composed run), and
the verdict under the filled oracle reprogrammed by the run's assignments. -/
def ClaimCheck.extractionOutcomeROM (r : 𝒜.Coins)
    (p : ROM.Alg.LazyState (Query k kN kS L) (Out k e) × (Query k kN kS L → Out k e)) :
    NARG.VerifiedOutput (SimExtractionView (Claim X Pf) Z X') :=
  cv.outcomeOf p.2 ((SEProg.compose sp c ((𝒜.alg r).toSEProg tq) [] 0 []).runAnswers p.1.ans)

/-- **The law of the outcome of the extractor's execution** at the coins `r` and `c`. -/
noncomputable def ClaimCheck.extractionLawROM (r : 𝒜.Coins) (K : ℕ) :
    PMF (NARG.VerifiedOutput (SimExtractionView (Claim X Pf) Z X')) :=
  (cv.extractionRunROM sp c 𝒜 r K).map (cv.extractionOutcomeROM sp c 𝒜 r)

variable (M : SPBCS Mg P X k kN kS L e)

/-- **The extractor's execution wins without extraction**: its outcome is a statement none of the
proof queries was, with a proof the claim check accepts, and `dbExtract` at `E` returns no witness
for the statement from the table. -/
def ClaimCheck.WinsNotExtractsROM (fx : X' → X) {Wit : Type} (rel : Set (X × Wit))
    (E : CausalExtractor P t X Wit) (r : 𝒜.Coins)
    (p : ROM.Alg.LazyState (Query k kN kS L) (Out k e) × (Query k kN kS L → Out k e)) : Prop :=
  ∃ v ∈ (cv.extractionOutcomeROM sp c 𝒜 r p).out, (∀ x' ∈ v.queried, fx x' ≠ v.claim.stmt) ∧
    (cv.extractionOutcomeROM sp c 𝒜 r p).accepted ∧ p.1.log ∉ M.extracts rel E v.claim.stmt

variable [Fintype C] [Nonempty C]

/-- **The probability that the extractor's execution wins without extraction**, over the
adversary's coins, the simulator's uniform coins and the lazy run, with a table of `K` queries. -/
noncomputable def ClaimCheck.extractionWinsNotExtractsROM (fx : X' → X) {Wit : Type}
    (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit) (Q K : ℕ) : ℝ≥0∞ :=
  ∑' c : Fin Q → SaltedCoins (FiatShamirSalt kS) C, PMF.uniformOfFintype _ c *
    ∑' r, 𝒜.coins r * (cv.extractionRunROM sp c 𝒜 r K).toOuterMeasure
      {p | cv.WinsNotExtractsROM sp c 𝒜 M fx rel E r p}

/-! ### The two conditions -/

/-- **Weak online simulation extractability in the ROM at one adversary and the claim check `cv`**
(the paper's `def:bcs-se` in the ROM), with the classical simulator program `sp` answering `Q`
proof queries, the database extractor `dbExtract` at `E` reading a table of `tq + Q q + kq` queries:

* `extractionLaw_eq` (the oracle simulation condition, with error `0`): at every value of the
  adversary's coins and the simulator's coins, the extractor's execution has the simulated
  execution's law of the claim, the auxiliary output, the queried statements and the verdict;
* `winsNotExtracts_le` (the extraction condition): averaged over the adversary's coins and the
  simulator's uniform coins, the extractor's execution outputs a statement none of the proof queries
  was with a proof `cv` accepts while `dbExtract` returns no witness, with probability at most
  `ε`. -/
structure ClaimCheck.WeakOnlineSimExtractsROM (Q kq q : ℕ) (fx : X' → X) {Wit : Type}
    (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit) (ε : ℝ≥0∞) : Prop where
  /-- The oracle simulation condition. -/
  extractionLaw_eq : ∀ (c : Fin Q → SaltedCoins (FiatShamirSalt kS) C) r,
    cv.extractionLawROM sp c 𝒜 r (tq + Q * q + kq) = cv.simLawROM sp c 𝒜 r
  /-- The extraction condition. -/
  winsNotExtracts_le : cv.extractionWinsNotExtractsROM sp 𝒜 M fx rel E Q (tq + Q * q + kq) ≤ ε

/-- **Weak online simulation extractability in the ROM at the claim check `cv`** (the paper's
`def:bcs-se` in the ROM; `ClaimCheck.WeakOnlineSimExtractsROM`): for every type of queried
statements read through `fx`, every type `Z` of auxiliary outputs and every query-bounded classical
adversary with at most `tq` queries whose first `Q` proof queries are answered by the classical
simulator program `Sim`, with `q` the per-proof-query budget of the query table, the extractor's
execution of the database extractor `dbExtract` at `E` has the simulated execution's law of the
output and the verdict of `cv`, and wins without extraction with probability at most `ε tq Q`. -/
def ClaimCheck.WeakOnlineSimulationExtractableROM {Wit : Type} (rel : Set (X × Wit))
    (E : CausalExtractor P t X Wit) (kq : ℕ)
    (Sim : X → SaltedCoins (FiatShamirSalt kS) C →
      OracleProg (Query k kN kS L) (Out k e) (NARG.SimOutput (Query k kN kS L) (Out k e) Rs))
    (q : ℕ) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (X' Z : Type) (fx : X' → X) (tq Q : ℕ)
    (𝒜 : ROM.QueryBoundedAdversary (Query k kN kS L) (Out k e) X' (Option Rs) (Claim X Pf × Z) tq),
    cv.WeakOnlineSimExtractsROM (fun r a => Sim (fx r) a) 𝒜 M Q kq q fx rel E (ε tq Q)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
variable {cv M} in
/-- **A larger error bound.** -/
theorem ClaimCheck.WeakOnlineSimulationExtractableROM.mono {Wit : Type} {rel : Set (X × Wit)}
    {E : CausalExtractor P t X Wit} {kq : ℕ}
    {Sim : X → SaltedCoins (FiatShamirSalt kS) C →
      OracleProg (Query k kN kS L) (Out k e) (NARG.SimOutput (Query k kN kS L) (Out k e) Rs)}
    {q : ℕ} {ε ε' : ℕ → ℕ → ℝ≥0∞} (hse : cv.WeakOnlineSimulationExtractableROM M rel E kq Sim q ε)
    (hε : ∀ tq Q, ε tq Q ≤ ε' tq Q) :
    cv.WeakOnlineSimulationExtractableROM M rel E kq Sim q ε' :=
  fun X' Z fx tq Q 𝒜 =>
    let h := hse X' Z fx tq Q 𝒜
    ⟨h.extractionLaw_eq, h.winsNotExtracts_le.trans (hε tq Q)⟩

/-! ### Every claim check refining the spBCS verifier satisfies them -/

variable {cv sp c 𝒜 M} (r : 𝒜.Coins) (K : ℕ) (h : Query k kN kS L → Out k e)

omit [DecidableEq X] [Fintype C] [Nonempty C] in
/-- **The table of the extractor's execution is the game's query table** of the adversary without
its auxiliary output (`ClaimCheck.gameLog`). -/
theorem ClaimCheck.log_stateOf_gameAlgROM :
    ((cv.gameAlgROM sp c 𝒜 r K).stateOf h (0 + K)).log =
      cv.gameLog sp c (((𝒜.mapOut Prod.fst).alg r).toSEProg tq) K h := by
  change ROM.logOf h ((cv.gameAlgROM sp c 𝒜 r K).queries h (0 + K)) =
    ROM.logOf h (((SPBCS.baseAlg (k := k) (kN := kN) (kS := kS) (L := L) (e := e)).append
      (OracleProg.toExpansion
        (fun _ : Unit => cv.romGame sp c (((𝒜.mapOut Prod.fst).alg r).toSEProg tq))
        (.xof (fun _ => 0) fun _ => 0)) K).queries h (0 + K))
  rw [queries_baseAlg_append, queries_baseAlg_append, 𝒜.alg_mapOut_fst r]
  congr 2
  funext i
  simp only [OracleProg.paddedTrace, ClaimCheck.trace_romGameAux]

omit [DecidableEq X] [Fintype C] [Nonempty C] in
/-- **On a table long enough for the composed run, the extractor's execution reads the composed
run's result from its answers.** -/
theorem ClaimCheck.extractionOutcomeROM_stateOf
    (hK : ((SEProg.compose sp c ((𝒜.alg r).toSEProg tq) [] 0 []).trace h).length ≤ K) :
    cv.extractionOutcomeROM sp c 𝒜 r ((cv.gameAlgROM sp c 𝒜 r K).stateOf h (0 + K), h) =
      cv.outcomeOf h (some ((SEProg.compose sp c ((𝒜.alg r).toSEProg tq) [] 0 []).run h)) := by
  have hpre := OracleProg.prefix_map_paddedTrace h (.xof (fun _ => 0) fun _ => 0)
    (cv.romGameAux sp c ((𝒜.alg r).toSEProg tq))
    (by rw [ClaimCheck.romGameAux, OracleProg.trace_bind]) hK
  have hans : ((cv.gameAlgROM sp c 𝒜 r K).stateOf h (0 + K)).ans =
      ((List.range K).map ((cv.romGameAux sp c ((𝒜.alg r).toSEProg tq)).paddedTrace h
        (.xof (fun _ => 0) fun _ => 0))).map h := by
    change ((cv.gameAlgROM sp c 𝒜 r K).queries h (0 + K)).map h = _
    rw [queries_baseAlg_append]
  rw [ClaimCheck.extractionOutcomeROM, hans, OracleProg.runAnswers_of_prefix h _ (hpre.map h)]

variable {q : ℕ} (hqs : ∀ r a G, ((sp r a).trace G).length ≤ q) {kq : ℕ}
include hqs

omit [DecidableEq X] [Fintype C] [Nonempty C] in
/-- **The composed run makes at most `tq + Q q + kq` queries** (at most `tq + Q q`,
`SEProg.length_trace_compose`). -/
theorem length_trace_compose_alg_le :
    ((SEProg.compose sp c ((𝒜.alg r).toSEProg tq) [] 0 []).trace h).length ≤ tq + Q * q + kq := by
  have := SEProg.length_trace_compose sp c hqs ((𝒜.alg r).toSEProg tq) tq
    ((𝒜.alg r).queryBound_toSEProg tq) [] 0 [] h (Nat.zero_le _)
  rw [Nat.sub_zero] at this
  omega

omit [DecidableEq X] [Fintype C] [Nonempty C] in
/-- **The oracle simulation condition, with error `0`**: the extractor's execution has the
simulated execution's law of the output and the verdict (lazy sampling, `ROM.Alg.lazyRun_eq`). -/
theorem ClaimCheck.extractionLawROM_eq_simLawROM :
    cv.extractionLawROM sp c 𝒜 r (tq + Q * q + kq) = cv.simLawROM sp c 𝒜 r := by
  rw [ClaimCheck.extractionLawROM, ClaimCheck.extractionRunROM, ROM.Alg.lazyRun_eq, PMF.map_comp,
    ClaimCheck.simLawROM]
  congr 1
  funext h
  exact ClaimCheck.extractionOutcomeROM_stateOf r _ h (length_trace_compose_alg_le r h hqs)

omit [∀ j i, Nonempty ((P j).Challenge i)] [Fintype C] [Nonempty C] in
/-- **A win without extraction in the extractor's execution** is a win of the adversary without
its auxiliary output, against the base oracle at which the lazy run is taken, whose query table
the extractor fails on. -/
theorem ClaimCheck.winsROM_of_winsNotExtractsROM {fx : X' → X} {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit}
    (hw : cv.WinsNotExtractsROM sp c 𝒜 M fx rel E r
      ((cv.gameAlgROM sp c 𝒜 r (tq + Q * q + kq)).stateOf h (0 + (tq + Q * q + kq)), h)) :
    cv.WinsROM fx sp c (((𝒜.mapOut Prod.fst).alg r).toSEProg tq) h ∧
      cv.gameLog sp c (((𝒜.mapOut Prod.fst).alg r).toSEProg tq) (tq + Q * q + kq) h ∉
        M.extracts rel E
          (romResultOf sp c (((𝒜.mapOut Prod.fst).alg r).toSEProg tq) h).out.stmt := by
  obtain ⟨v, hv, hfresh, hacc, hlog⟩ := hw
  rw [ClaimCheck.extractionOutcomeROM_stateOf r _ h (length_trace_compose_alg_le r h hqs)]
    at hv hacc
  obtain rfl := Option.some_inj.1 hv.symm
  rw [ClaimCheck.log_stateOf_gameAlgROM] at hlog
  have hres : romResultOf sp c (((𝒜.mapOut Prod.fst).alg r).toSEProg tq) h =
      ((SEProg.compose sp c ((𝒜.alg r).toSEProg tq) [] 0 []).run h).mapOut Prod.fst := by
    rw [romResultOf, 𝒜.alg_mapOut_fst r, SEProg.run_compose_mapOut]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [hres]
    exact hfresh
  · rw [hres]
    exact hacc
  · rw [hres]
    exact hlog

variable {fx : X' → X} (hA : ∀ r a, M.AssignsAtKeys (sp r a) ⟨a.salt, fx r⟩) {Wit : Type}
  {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
  {ε : ChIdx P t → ℝ≥0}
  {V : X → FullTr P t → Bool} {Qs : ∀ x, M.IOPQueries V x}
  (hrbr : CausalRBRKnowledgeSound rel V E St ε) {u : Pf → M.NIProof} (hcv : cv.Refines Qs u)
  (hkq : cv.QueriesAtMost kq)
include hA hrbr hcv hkq

/-- **The extraction condition at a flip bound** (`hF`, as in `prob_log_bad_union_le_of`): the
extractor's execution wins without extraction with probability at most
`knowledgeErrorROM k (tq + Q q + kq) cD cP (maxError ε)`, at every value of the
simulator's coins (`SPBCS.ClaimCheck.weak_online_simulation_extractability_rom_basic_of` for the
adversary without its auxiliary output), so also averaged over them. -/
theorem ClaimCheck.extractionWinsNotExtractsROM_le_of (cD cP : ℕ)
    (hF : ∀ tq, condFlip (M.bad rel E St) digestCollisionᶜ tq ≤
      maxError ε + (((max 2 cD + cP) * tq : ℕ) : ℝ≥0∞) / 2 ^ (8 * k)) :
    cv.extractionWinsNotExtractsROM sp 𝒜 M fx rel E Q (tq + Q * q + kq) ≤
      knowledgeErrorROM k (tq + Q * q + kq) cD cP (maxError ε) := by
  have key : ∀ c : Fin Q → SaltedCoins (FiatShamirSalt kS) C,
      ∑' r, 𝒜.coins r * (cv.extractionRunROM sp c 𝒜 r (tq + Q * q + kq)).toOuterMeasure
        {p | cv.WinsNotExtractsROM sp c 𝒜 M fx rel E r p} ≤
        knowledgeErrorROM k (tq + Q * q + kq) cD cP (maxError ε) := fun c => by
    refine le_trans (ENNReal.tsum_le_tsum fun r => mul_le_mul_of_nonneg_left ?_ zero_le)
      (cv.weak_online_simulation_extractability_rom_basic_of (c := c) hcv hA hqs hrbr cD cP hF hkq
        (𝒜.mapOut Prod.fst))
    rw [ClaimCheck.extractionRunROM, ROM.Alg.lazyRun_eq, PMF.toOuterMeasure_map_apply]
    exact MeasureTheory.measure_mono fun h hh =>
      ClaimCheck.winsROM_of_winsNotExtractsROM r h hqs hh
  calc cv.extractionWinsNotExtractsROM sp 𝒜 M fx rel E Q (tq + Q * q + kq)
      ≤ ∑' c : Fin Q → SaltedCoins (FiatShamirSalt kS) C, PMF.uniformOfFintype _ c *
          knowledgeErrorROM k (tq + Q * q + kq) cD cP (maxError ε) :=
        ENNReal.tsum_le_tsum fun c => mul_le_mul_of_nonneg_left (key c) zero_le
    _ = knowledgeErrorROM k (tq + Q * q + kq) cD cP (maxError ε) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **Weak online simulation extractability in the ROM at one adversary, a claim check refining the
spBCS verifier and a flip bound** (`ClaimCheck.WeakOnlineSimExtractsROM`), with oracle simulation
error `0` and extraction error `knowledgeErrorROM k (tq + Q q + kq) cD cP (maxError ε)`. -/
theorem ClaimCheck.weakOnlineSimExtractsROM_of (cD cP : ℕ)
    (hF : ∀ tq, condFlip (M.bad rel E St) digestCollisionᶜ tq ≤
      maxError ε + (((max 2 cD + cP) * tq : ℕ) : ℝ≥0∞) / 2 ^ (8 * k)) :
    cv.WeakOnlineSimExtractsROM sp 𝒜 M Q kq q fx rel E
      (knowledgeErrorROM k (tq + Q * q + kq) cD cP (maxError ε)) :=
  ⟨fun _ r => ClaimCheck.extractionLawROM_eq_simLawROM r hqs,
    ClaimCheck.extractionWinsNotExtractsROM_le_of hqs hA hrbr hcv hkq cD cP hF⟩

end Generic

variable {V : X → FullTr P t → Bool} {C Pf Rs : Type} [Fintype C] [Nonempty C] [DecidableEq X]

/-- **At a flip bound** (`hF`, as in `prob_log_bad_union_le_of`). **Weak online simulation
extractability in the classical random-oracle model at a claim check refining the spBCS verifier**
(paper `thm:bcs-se`(2); `def:bcs-se` in the ROM, `ClaimCheck.WeakOnlineSimulationExtractableROM`):
for a claim check `cv` refining the spBCS verifier on `Qs` (`hcv`) whose accepting runs make at
most `kq` queries (`hkq`), a composite causally round-by-round knowledge sound at the causal
extractor `E` with errors `ε` (`hrbr`), and a classical simulator program `Sim`, with any
responses, that assigns only at the keys of its chain inputs (`hA`) and makes at most `q` queries
(`hqs`), with uniform coins for each proof query: against every query-bounded classical adversary
with an auxiliary output, the extractor's execution (lazy sampling of the game's queries, the
database extractor `dbExtract` on its table) has the simulated execution's law of the claim, the
auxiliary output, the queried statements and the verdict of `cv`, at every value of the
adversary's and the simulator's coins (oracle simulation error `0`), and wins without extraction
with probability at most `knowledgeErrorROM k (tq + Q q + kq) cD cP (maxError ε)`. -/
theorem ClaimCheck.weak_online_simulation_extractability_rom_of {M : SPBCS Mg P X k kN kS L e}
    {Qs : ∀ x, M.IOPQueries V x} {cv : ClaimCheck k kN kS L e X Pf} {u : Pf → M.NIProof}
    (hcv : cv.Refines Qs u)
    {Sim : X → SaltedCoins (FiatShamirSalt kS) C →
      OracleProg (Query k kN kS L) (Out k e) (NARG.SimOutput (Query k kN kS L) (Out k e) Rs)}
    (hA : ∀ x a, M.AssignsAtKeys (Sim x a) ⟨a.salt, x⟩) {q : ℕ}
    (hqs : ∀ x a G, ((Sim x a).trace G).length ≤ q) {Wit : Type} {rel : Set (X × Wit)}
    {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X} {ε : ChIdx P t → ℝ≥0}
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) (cD cP : ℕ)
    (hF : ∀ tq, condFlip (M.bad rel E St) digestCollisionᶜ tq ≤
      maxError ε + (((max 2 cD + cP) * tq : ℕ) : ℝ≥0∞) / 2 ^ (8 * k)) {kq : ℕ}
    (hkq : cv.QueriesAtMost kq) :
    cv.WeakOnlineSimulationExtractableROM M rel E kq Sim q
      (fun tq Q => knowledgeErrorROM k (tq + Q * q + kq) cD cP (maxError ε)) :=
  fun _ _ fx _ _ 𝒜 => ClaimCheck.weakOnlineSimExtractsROM_of (cv := cv) (𝒜 := 𝒜)
    (fun r a G => hqs (fx r) a G) (fun r a => hA (fx r) a) hrbr hcv hkq cD cP hF

/-- **Weak online simulation extractability in the classical random-oracle model at a claim check
refining the spBCS verifier, at the slot constant**
(`ClaimCheck.weak_online_simulation_extractability_rom_of` at `condFlip_bad_le_slot`): the classical
knowledge error with the collision coefficient `max 2 T + 1`, `T` the Merkle trees. -/
theorem ClaimCheck.weak_online_simulation_extractability_rom_slot {M : SPBCS Mg P X k kN kS L e}
    {Qs : ∀ x, M.IOPQueries V x} {cv : ClaimCheck k kN kS L e X Pf} {u : Pf → M.NIProof}
    (hcv : cv.Refines Qs u)
    {Sim : X → SaltedCoins (FiatShamirSalt kS) C →
      OracleProg (Query k kN kS L) (Out k e) (NARG.SimOutput (Query k kN kS L) (Out k e) Rs)}
    (hA : ∀ x a, M.AssignsAtKeys (Sim x a) ⟨a.salt, x⟩) {q : ℕ}
    (hqs : ∀ x a G, ((Sim x a).trace G).length ≤ q) {Wit : Type} {rel : Set (X × Wit)}
    {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X} {ε : ChIdx P t → ℝ≥0}
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) {kq : ℕ} (hkq : cv.QueriesAtMost kq) :
    cv.WeakOnlineSimulationExtractableROM M rel E kq Sim q
      (fun tq Q => knowledgeErrorROM k (tq + Q * q + kq) (Fintype.card M.TreeSig) 0 (maxError ε)) :=
  ClaimCheck.weak_online_simulation_extractability_rom_of hcv hA hqs hrbr _ 0
    (fun tq => by
      simpa only [Nat.add_zero] using M.condFlip_bad_le_slot rel E St hrbr (tq := tq)) hkq

section

variable (M : SPBCS Mg P X k kN kS L e) (B : ℕ) (Qs : ∀ x, M.IOPQueries V x) {X' Z : Type}

variable {M B} in
/-- **Weak online simulation extractability in the ROM at one adversary** at the spBCS verifier
(`ClaimCheck.WeakOnlineSimExtractsROM` at `claimCheck`). -/
abbrev WeakOnlineSimExtractsROM
    (sp : X' → SaltedCoins (FiatShamirSalt kS) C →
      OracleProg (Query k kN kS L) (Out k e)
        (NARG.SimOutput (Query k kN kS L) (Out k e) (M.Response B)))
    {tq : ℕ} (𝒜 : M.SimExtractionAdversaryROM B X' (Claim X M.NIProof × Z) tq)
    (Q kq q : ℕ) (fx : X' → X) {Wit : Type} (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit)
    (ε : ℝ≥0∞) : Prop :=
  (M.claimCheck Qs).WeakOnlineSimExtractsROM sp 𝒜 M Q kq q fx rel E ε

/-- **Weak online simulation extractability of the spBCS compiler in the ROM** (the paper's
`def:bcs-se` in the ROM; `ClaimCheck.WeakOnlineSimulationExtractableROM` at the spBCS verifier):
for every type of queried statements read through `fx`, every type `Z` of auxiliary outputs and
every query-bounded classical adversary with at most `tq` queries whose first `Q` proof queries are
answered by the classical simulator program `Sim`, with `q` the per-proof-query budget of the query
table, the extractor's execution of the database extractor `dbExtract` at `E` has the simulated
execution's law of the output and the verdict, and wins without extraction with probability at
most `ε tq Q`. -/
abbrev WeakOnlineSimulationExtractableROM {Wit : Type} (rel : Set (X × Wit))
    (E : CausalExtractor P t X Wit) (kq : ℕ)
    (Sim : X → SaltedCoins (FiatShamirSalt kS) C →
      OracleProg (Query k kN kS L) (Out k e) (NARG.SimOutput (Query k kN kS L) (Out k e) (M.Response B)))
    (q : ℕ) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  (M.claimCheck Qs).WeakOnlineSimulationExtractableROM M rel E kq Sim q ε

variable {M B Qs}

/-- **A larger error bound.** -/
theorem WeakOnlineSimulationExtractableROM.mono {Wit : Type} {rel : Set (X × Wit)}
    {E : CausalExtractor P t X Wit} {kq : ℕ}
    {Sim : X → SaltedCoins (FiatShamirSalt kS) C →
      OracleProg (Query k kN kS L) (Out k e) (NARG.SimOutput (Query k kN kS L) (Out k e) (M.Response B))}
    {q : ℕ} {ε ε' : ℕ → ℕ → ℝ≥0∞} (hse : M.WeakOnlineSimulationExtractableROM B Qs rel E kq Sim q ε)
    (hε : ∀ tq Q, ε tq Q ≤ ε' tq Q) :
    M.WeakOnlineSimulationExtractableROM B Qs rel E kq Sim q ε' :=
  ClaimCheck.WeakOnlineSimulationExtractableROM.mono hse hε

omit [DecidableEq X] in
/-- **Weak online simulation extractability of the spBCS compiler in the classical
random-oracle model** (paper `thm:bcs-se`(2); `def:bcs-se` in the ROM,
`WeakOnlineSimulationExtractableROM`): for a composite causally round-by-round knowledge sound at
the causal extractor `E` with errors `ε` (`hrbr`), query phases whose accepting runs make at most
`kq` verifier queries (`hkq`), and a classical simulator program `Sim` that assigns only at the keys
of its chain inputs (`hA`) and makes at most `q` queries (`hqs`), with uniform coins for each
proof query: against every query-bounded classical adversary with an auxiliary output, the extractor's
execution (lazy sampling of the game's queries, the database extractor `dbExtract` on its table)
has the simulated execution's law of the claim, the auxiliary output, the queried statements and
the verdict, at every value of the adversary's and the simulator's coins (oracle simulation error
`0`), and wins without extraction with probability at most `simExtractionErrorROM kq (maxError ε)
q tq Q`, the classical knowledge error with merges at `tq + Q q + kq` queries. -/
@[headline]
theorem weak_online_simulation_extractability_rom {M : SPBCS Mg P X k kN kS L e} {B : ℕ}
    {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x) {C : Type} [DecidableEq X]
    [Fintype C] [Nonempty C]
    {Sim : X → SaltedCoins (FiatShamirSalt kS) C →
      OracleProg (Query k kN kS L) (Out k e) (NARG.SimOutput (Query k kN kS L) (Out k e) (M.Response B))}
    (hA : ∀ x a, M.AssignsAtKeys (Sim x a) ⟨a.salt, x⟩) {q : ℕ}
    (hqs : ∀ x a G, ((Sim x a).trace G).length ≤ q) {Wit : Type} {rel : Set (X × Wit)}
    {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X} {ε : ChIdx P t → ℝ≥0}
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) :
    M.WeakOnlineSimulationExtractableROM B Qs rel E kq Sim q
      (M.simExtractionErrorROM kq (maxError ε) q) :=
  ClaimCheck.weak_online_simulation_extractability_rom_of (cv := M.claimCheck Qs)
    ⟨fun _ _ _ hv => hv, fun _ _ => rfl⟩ hA hqs hrbr _ _ (fun _ => M.condFlip_bad_le rel E St hrbr)
    fun x h π hv => hkq x h π hv

/-- **Weak online simulation extractability of the spBCS compiler in the classical random-oracle
model at the slot constant** (`ClaimCheck.weak_online_simulation_extractability_rom_slot` at the
spBCS verifier): the classical knowledge error with the collision coefficient `max 2 T + 1`, `T`
the Merkle trees. -/
theorem weak_online_simulation_extractability_rom_slot
    {Sim : X → SaltedCoins (FiatShamirSalt kS) C →
      OracleProg (Query k kN kS L) (Out k e)
        (NARG.SimOutput (Query k kN kS L) (Out k e) (M.Response B))}
    (hA : ∀ x a, M.AssignsAtKeys (Sim x a) ⟨a.salt, x⟩) {q : ℕ}
    (hqs : ∀ x a G, ((Sim x a).trace G).length ≤ q) {Wit : Type} {rel : Set (X × Wit)}
    {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X} {ε : ChIdx P t → ℝ≥0}
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) :
    M.WeakOnlineSimulationExtractableROM B Qs rel E kq Sim q
      (fun tq Q => knowledgeErrorROM k (tq + Q * q + kq) (Fintype.card M.TreeSig) 0 (maxError ε)) :=
  ClaimCheck.weak_online_simulation_extractability_rom_slot (cv := M.claimCheck Qs)
    ⟨fun _ _ _ hv => hv, fun _ _ => rfl⟩ hA hqs hrbr fun x h π hv => hkq x h π hv

end

end GordieHowe.SPBCS
