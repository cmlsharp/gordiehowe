-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.SimExtractGame
public import GordieHowe.Model.Quantum.Interactive.QueryBounded
public import GordieHowe.Model.QROM.QueryCountExpand
public import GordieHowe.Model.QROM.AdaptiveCount

@[expose] public section

/-!
# Simulation-sound extractability of the spBCS compiler in the QROM

Weak simulation-sound extractability with straight-line extraction (paper `thm:bcs-se`(1);
Unruh 2017, ePrint 2017/398, Definition 14, p. 21, eq. (6), weak variant, for residual-state tests
that make no oracle queries) of the spBCS compiler, against query-bounded adversaries
(`Quantum.QueryBoundedAdversary`, the paper's `(t, Q)`-adversaries), given a simulation oracle that
runs a counted simulator program assigning only at the keys of its chain inputs
(`SimAssignsAtKeys`) on any statement. The argument uses the spBCS cover (`cover_simExtGame`).

The extractor is the database extractor `dbExtract` on the measured
database of the simulated run expanded by the verifier's and the simulator's queries
(`extractsAt`). The error (`simExtractionError`) is the spBCS knowledge error
`knowledgeError k e (kq + Q q) (t + Q q + kq + Q q) c nJ κ`, with `q` the queries of one run of
the simulator program: the paper's `errse(t, Q)` with `k = kq + Q q_S` and `T = t + k + Q q_S`.
-/

/-!
## The simulation-extraction game at one adversary

Objects of the weak simulation-sound extractability game (Unruh 2017, ePrint 2017/398,
Definition 14, p. 21, eq. (6), weak variant, for residual-state tests that make no oracle queries)
at one adaptive interactive adversary `A` with the simulation challenger running the simulator
program `Psim`:

- `Reg`: the composed registers; `branchQueries`: the per-branch query count of the composed
  algorithm; `Fresh`: the adversary's statement is none of its proof queries.
- `SimExtractionAdversary.tsum_le_tsum_add`: an auxiliary-input average of bounds `x a ≤ y a + c`
  is a bound `∑ x ≤ ∑ y + c`.
-/

namespace GordieHowe.SPBCS

-- The game at one adversary (`GordieHowe/Model/NARG/SimExtract.lean`).
export GordieHowe.NARG.QROM (Reg Fresh branchQueries SimExtractionAdversary.tsum_le_tsum_add)

end GordieHowe.SPBCS

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM
open scoped NNReal ENNReal BigOperators

variable {ι : Type} {t : SPTerm ι} {Mg : Merges t} {k kN kS L e : ℕ} {n : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (n j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)] {X : Type}

section

variable {M : SPBCS Mg P X k kN kS L e} {B : ℕ} [∀ j i, Fintype ((M.comp j).MessageWrite i)]
  {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x) {X' : Type} [Fintype X']
  [DecidableEq X'] {SC : Type} [Fintype SC] [DecidableEq SC]

variable (M) in
/-- **The database extractor `dbExtract` at `E` returns a witness for `x`** from a database over
the oracle's inputs, restricted to the encoded queries. -/
def extractsAt [DecidableEq X] {Wit : Type} (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit)
    (x : X) (D : DB (Bits (queryBits k kN kS L)) (Out k e)) : Prop :=
  D.restrict Query.toBits ∈ M.extracts rel E x

/-! ### The game at one adversary -/

variable {R Pf : Type} [Fintype R] [DecidableEq R]
  {shA : AlgShape (Bits (queryBits k kN kS L)) (XOut k e) X' R} (A : AdaptiveIAlg shA (Claim X Pf))
  (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R SC) (Q kq : ℕ)

variable (cv : ClaimCheck k kN kS L e X Pf)

/-- **The simulated adversary of the extractor** against the claim check `cv`: the composed
algorithm of the trace-preserving form of `A` with the simulation challenger, as a coherent pure
algorithm (`Alg.toQueryAlgCoh`) outputting its classical registers, followed by the extraction
queries of `cv`'s query program (`simExtractionExpansionFor`).

Running time: `A` with the simulation challenger (each of its at most `Q` answered proof queries one run
of the simulator program, `Psim.q` queries), in pure serial form, then `kq + Q · Psim.q`
extraction queries computed from the measured registers by `cv`'s query program;
polynomial when `A`, `Psim` and that program are. This running time is argued here, not proved
in Lean. -/
noncomputable abbrev ClaimCheck.extAdv :
    Adv (Bits (queryBits k kN kS L)) (XOut k e) (Out k e) (SPBCS.Reg A Psim Q)
      (kq + Q * Psim.q)
      ((A.toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).depth + (kq + Q * Psim.q)) :=
  NARG.ClaimCheck.extAdv cv Query.toBits (SPBCS.padQuery (kS := kS)) A Psim Q kq

/-- The per-branch query count of the simulated adversary against `cv`:
`branchQueries + kq + Q · q`. -/
noncomputable abbrev ClaimCheck.extAdvQueryCount :
    QueryCount (outEquiv k e) (cv.extAdv A Psim Q kq)
      (SPBCS.branchQueries A Psim Q + (kq + Q * Psim.q)) :=
  NARG.ClaimCheck.extAdvQueryCount cv Query.toBits (SPBCS.padQuery (kS := kS)) A Psim Q kq

variable (fx : X' → X)

/-- **The probability that `A` wins Prove against the claim check `cv` and the query-free test
`ok` accepts.** -/
noncomputable abbrev ClaimCheck.winTestProb (ok : A.W → Prop) : ℝ≥0∞ :=
  NARG.ClaimCheck.winTestProb cv Query.toBits A Psim Q fx ok

variable (M) in
/-- **The probability that the extractor `dbExtract` returns a witness for `A`'s statement, the
statement is fresh and the test `ok` accepts**, in one simulated run of `cv.extAdv`. -/
noncomputable abbrev ClaimCheck.extractFreshTestProb [DecidableEq X] {Wit : Type}
    (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit) (ok : A.W → Prop) : ℝ≥0∞ :=
  NARG.ClaimCheck.extractFreshTestProb cv Query.toBits (SPBCS.padQuery (kS := kS)) A Psim Q kq fx
    (M.extractsAt rel E) ok

variable {C : Type} [Fintype C] [DecidableEq (SaltedCoins (FiatShamirSalt kS) C)]

/-- Expanding a fresh accepting run against `cv` that passes the test gives a winning tuple of
`cv.simExtGame` that passes the test. -/
theorem ClaimCheck.winTestProb_le_winO
    (hkq : cv.QueriesAtMost kq)
    {Psim' : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R
      (SaltedCoins (FiatShamirSalt kS) C)}
    (hA : M.SimAssignsAtKeysOf Psim' fx)
    (ok : A.W → Prop) :
    cv.winTestProb A Psim' Q fx ok ≤ winO (outEquiv k e) (cv.extAdv A Psim' Q kq)
      (cv.simExtGame M A.toTPKindAlg Psim' Q fx (kq + Q * Psim'.q) ∩
        {o | ok (SPBCS.advWorkspace A.toTPKindAlg Psim' Q o.out).1}) := by
  set e' := outEquiv k e
  set C := simExtChallenger Psim' Q
  set Acc : Set (Outcome (SPBCS.Reg A Psim' Q) (Bits (queryBits k kN kS L)) (Out k e)) :=
    {p | (cv.Wins A.toTPKindAlg Psim' Q fx (e'.symm ∘ p.oracle) p.out ∧
      ok (SPBCS.advWorkspace A.toTPKindAlg Psim' Q p.out).1) ∧
      A.toTPKindAlg.Consistent C (e'.symm ∘ p.oracle) p.out}
  have hdom := A.realLaw_composeBothOut_le (freeze := false) C id e'
    {p | ∃ v, p.out = some v ∧ cv.Wins A.toTPKindAlg Psim' Q fx (e'.symm ∘ p.oracle) v ∧
      ok (SPBCS.advWorkspace A.toTPKindAlg Psim' Q v).1} (fun p ⟨v, hv, _⟩ => by rw [hv]; simp)
  refine hdom.trans ?_
  have hinter := A.toTPKindAlg.realLaw_composeBothOut_inter C e'
    (fun v f => cv.Wins A.toTPKindAlg Psim' Q fx (e'.symm ∘ f) v ∧
      ok (SPBCS.advWorkspace A.toTPKindAlg Psim' Q v).1)
  refine le_of_eq_of_le (by convert hinter using 1) ?_
  refine le_trans (MeasureTheory.measure_mono
    (t := {p : Outcome (Option (SPBCS.Reg A Psim' Q)) (Bits (queryBits k kN kS L)) (Out k e) |
      ∃ o ∈ p.out, ⟨o, p.oracle⟩ ∈ Acc})
    ?_) ?_
  · rintro p ⟨v, hv, hw, hc⟩
    exact ⟨v, hv, hw, hc⟩
  refine ((A.toTPKindAlg.composeBothOut C id).toOuterMeasure_realLaw_le_coh e'
    (A.toTPKindAlg.composeBothOut C id).defaultOut Acc).trans ?_
  refine winO_expandAdv e' (simExtractionExpansionFor A.toTPKindAlg Psim' Q cv.prog) _ fun p hp =>
    ⟨?_, hp.1.2⟩
  have hm := expand_mem_simExtGameFor Q fx A.toTPKindAlg hkq hA hp.2 hp.1.1
  have he : (fun a => e' ((e'.symm ∘ p.oracle) a)) = p.oracle :=
    funext fun a => e'.apply_symm_apply _
  rwa [he] at hm

/-- **Simulation-sound extractability at one adversary and a query-free test, against a claim
check refining the spBCS verifier, at an instability bound** (`hI`, as in
`dbProb_bad_union_le_of_queryCount_of`), with freshness in the extraction experiment:
`cv.winTestProb ok ≤ cv.extractFreshTestProb ok +
knowledgeError k e (kq + Q q) (b + kq + Q q) c cP (maxError ε)`, with `b` the per-branch query
count of the composed algorithm. Hypotheses: `hcv`, `cv` refines the spBCS verifier on `Qs`;
`hkq`, accepting runs of `cv` make at most `kq` queries. -/
theorem ClaimCheck.winTestProb_le_fresh_of [DecidableEq X] {Qs : ∀ x, M.IOPQueries V x}
    {u : Pf → M.NIProof} (hcv : cv.Refines Qs u) (hkq : cv.QueriesAtMost kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε) (c cP : ℕ)
    (hI : ∀ b, condInstab (M.bad rel E St) digestCollisionᶜ b ≤
      maxError ε + (((max 2 c + cP) * b : ℕ) : ℝ≥0∞) / 2 ^ (8 * k))
    (Psim' : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R
      (SaltedCoins (FiatShamirSalt kS) C))
    (hA : M.SimAssignsAtKeysOf Psim' fx)
    (ok : A.W → Prop) :
    cv.winTestProb A Psim' Q fx ok ≤ cv.extractFreshTestProb M A Psim' Q kq fx rel E ok +
      knowledgeError k e (kq + Q * Psim'.q)
        (SPBCS.branchQueries A Psim' Q + (kq + Q * Psim'.q))
        c cP (maxError ε) := by
  set e' := outEquiv k e
  set K := kq + Q * Psim'.q
  set b := SPBCS.branchQueries A Psim' Q + K
  set G := cv.simExtGame M A.toTPKindAlg Psim' Q fx K ∩
    {o | ok (SPBCS.advWorkspace A.toTPKindAlg Psim' Q o.out).1}
  set 𝒜 := cv.extAdv A Psim' Q kq
  have hexpand := cv.winTestProb_le_winO A Q kq fx hkq hA ok
  have hsimulation : winO e' 𝒜 G ≤ winS e' 𝒜 G + 2 * esqrt (K / Fintype.card (Out k e)) :=
    le_add_two_mul_of_esqrt_le (winO_le_one e' 𝒜 G) (Lifting.oracle_sim_card e' 𝒜 G)
  have hcover : winS e' 𝒜 G ≤ cv.extractFreshTestProb M A Psim' Q kq fx rel E ok +
      dbProb e' 𝒜 (DB.restrict Query.toBits ⁻¹' (M.bad rel E St ∪ digestCollision)) := by
    refine winS_le_simProb_add e' 𝒜 G fun o ho D hD => ?_
    rcases cover_simExtGameFor A.toTPKindAlg Psim' Q fx St hrbr hcv ho.1 hD with hE | hbad
    · exact Or.inl ⟨hE, ho.1.1, ho.2⟩
    · exact Or.inr hbad
  have hbad : dbProb e' 𝒜 (DB.restrict Query.toBits ⁻¹' (M.bad rel E St ∪ digestCollision)) ≤
      6 * (b : ℝ≥0∞) ^ 2 * (maxError ε +
        (((max 2 c + cP + 1) * b : ℕ) : ℝ≥0∞) / 2 ^ (8 * k)) :=
    dbProb_bad_union_le_of_queryCount_of c cP hI 𝒜 (cv.extAdvQueryCount A Psim' Q kq)
  calc cv.winTestProb A Psim' Q fx ok ≤ winS e' 𝒜 G + 2 * esqrt (K / Fintype.card (Out k e)) :=
        hexpand.trans hsimulation
    _ ≤ cv.extractFreshTestProb M A Psim' Q kq fx rel E ok + 6 * (b : ℝ≥0∞) ^ 2 *
          ((maxError ε : ℝ≥0∞) + (((max 2 c + cP + 1) * b : ℕ) : ℝ≥0∞) /
            2 ^ (8 * k)) + 2 * esqrt (K / Fintype.card (Out k e)) := by
        gcongr
        exact hcover.trans (add_le_add le_rfl hbad)
    _ = _ := by
        rw [knowledgeError]
        ring


/-- **The probability that `𝒜` wins Prove against `cv` and the test `ok` accepts**, averaged over
its auxiliary input. -/
noncomputable abbrev ClaimCheck.acceptsTest {tq Q : ℕ}
    (𝒜 : SimExtractionAdversaryOf k kN kS L e X R Pf X' tq Q)
    (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R SC)
    (fx : X' → X) (ok : (a : 𝒜.Aux) → (𝒜.alg a).W → Prop) : ℝ≥0∞ :=
  NARG.ClaimCheck.acceptsTest cv Query.toBits 𝒜 Psim fx ok

variable (M) in
/-- **The probability that `dbExtract` returns a witness for `𝒜`'s statement, the statement is
fresh and the test `ok` accepts**, in the simulated run against `cv`, averaged over its auxiliary
input. -/
noncomputable abbrev ClaimCheck.extractsFreshTest [DecidableEq X] {tq Q : ℕ}
    (𝒜 : SimExtractionAdversaryOf k kN kS L e X R Pf X' tq Q)
    (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R SC)
    (kq : ℕ) (fx : X' → X) {Wit : Type} (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit)
    (ok : (a : 𝒜.Aux) → (𝒜.alg a).W → Prop) : ℝ≥0∞ :=
  NARG.ClaimCheck.extractsFreshTest cv Query.toBits (SPBCS.padQuery (kS := kS)) 𝒜 Psim kq fx
    (M.extractsAt rel E) ok

variable (M) in
/-- **Weak simulation-sound extractability with freshness in both experiments, for
residual-state tests without oracle queries, against query-bounded adversaries, at the claim
check `cv`** (Unruh 2017, Definition 14, p. 21, eq. (6), `d = 1`, `p = 1`): for every finite type
of queried statements read through `fx`, every query-bounded adversary with at most `tq` queries
whose first `Q` proof queries are answered by `Sim`, and every query-free test `ok`, the
probability that it outputs a fresh statement with a proof `cv` accepts under the final oracle
and the test accepts is at most the probability that the database extractor `dbExtract` of `M` at
`E` returns a witness for the statement, the statement is fresh and the test accepts, plus
`ε tq Q`. -/
abbrev ClaimCheck.SimulationSoundExtractableFresh [DecidableEq X] {Wit : Type}
    (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit) (kq : ℕ)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X R SC)
    (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  NARG.QROM.SimulationSoundExtractableFreshFor cv Query.toBits (SPBCS.padQuery (kS := kS))
    (M.extractsAt rel E) kq Sim ε

variable (M) in
/-- **Weak simulation-sound extractability with freshness in both experiments over the game's
adversaries, at the claim check `cv`** (proof-internal): as
`ClaimCheck.SimulationSoundExtractableFresh`, for every adversary of the simulation-extraction
game, whose steps need not be channels. -/
abbrev ClaimCheck.SimulationSoundExtractableFreshGame [DecidableEq X] {Wit : Type}
    (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit) (kq : ℕ)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X R SC)
    (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  NARG.QROM.SimulationSoundExtractableFreshGameFor cv Query.toBits (SPBCS.padQuery (kS := kS))
    (M.extractsAt rel E) kq Sim ε

variable {cv} in
/-- The notion over the game's adversaries gives the notion over the query-bounded adversaries. -/
theorem ClaimCheck.SimulationSoundExtractableFreshGame.queryBounded [DecidableEq X] {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {kq : ℕ}
    {Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X R SC}
    {ε : ℕ → ℕ → ℝ≥0∞} (h : cv.SimulationSoundExtractableFreshGame M rel E kq Sim ε) :
    cv.SimulationSoundExtractableFresh M rel E kq Sim ε :=
  NARG.QROM.SimulationSoundExtractableFreshGameFor.queryBounded h

/-- **Simulation-sound extractability over the game's adversaries, against a claim check
refining the spBCS verifier, at an instability bound** (proof-internal; `hI` as in
`dbProb_bad_union_le_of_queryCount_of`): the spBCS knowledge error at `kq + Q q` appended queries,
`tq + Q q + kq + Q q` queries in all and the collision coefficient `max 2 c + cP + 1`.
Hypotheses: `hcv`, `cv` refines the spBCS verifier on `Qs`; `hkq`, accepting runs of `cv` make at
most `kq` queries; `hA`, the simulator assigns only at the keys of its chain inputs. -/
theorem ClaimCheck.simulation_sound_extractability_game_of [DecidableEq X] {kq : ℕ}
    {Qs : ∀ x, M.IOPQueries V x} {u : Pf → M.NIProof} (hcv : cv.Refines Qs u)
    (hkq : cv.QueriesAtMost kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε) (c cP : ℕ)
    (hI : ∀ b, condInstab (M.bad rel E St) digestCollisionᶜ b ≤
      maxError ε + (((max 2 c + cP) * b : ℕ) : ℝ≥0∞) / 2 ^ (8 * k))
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X R
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeysOf Sim id) :
    cv.SimulationSoundExtractableFreshGame M rel E kq Sim fun tq Q =>
      knowledgeError k e (kq + Q * Sim.q) (tq + Q * Sim.q + (kq + Q * Sim.q)) c cP
        (maxError ε) := by
  intro X' _ _ fx tq Q 𝒜 ok
  set Psim := Sim.comap fx
  have hq : Psim.q = Sim.q := rfl
  rw [← hq]
  refine SPBCS.SimExtractionAdversary.tsum_le_tsum_add 𝒜 fun a => ?_
  refine (cv.winTestProb_le_fresh_of (𝒜.alg a) Q kq fx hcv hkq hrbr c cP hI Psim
    (hA.comap fx) (ok a)).trans (add_le_add le_rfl ?_)
  beta_reduce
  unfold knowledgeError
  have h2 := 𝒜.queries_le a
  have hb : SPBCS.branchQueries (𝒜.alg a) Psim Q + (kq + Q * Psim.q) ≤
      tq + Q * Psim.q + (kq + Q * Psim.q) := by
    change (𝒜.alg a).width * (𝒜.alg a).budget + Q * Psim.q + (𝒜.alg a).width * (𝒜.alg a).post +
      (kq + Q * Psim.q) ≤ tq + Q * Psim.q + (kq + Q * Psim.q)
    nlinarith
  gcongr

end

section

variable {M : SPBCS Mg P X k kN kS L e} {B : ℕ} [∀ j i, Fintype ((M.comp j).MessageWrite i)]
  {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x) {X' : Type} [Fintype X']
  [DecidableEq X'] {SC : Type} [Fintype SC] [DecidableEq SC]

variable {R : Type} [Fintype R] [DecidableEq R]
  {shA : AlgShape (Bits (queryBits k kN kS L)) (XOut k e) X' R} (A : AdaptiveIAlg shA (Claim X
      M.NIProof))
  (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R SC) (Q kq : ℕ)

/-- **The simulated adversary of the extractor**: the composed algorithm of the trace-preserving
form of `A` with the simulation challenger, as a coherent pure algorithm (`Alg.toQueryAlgCoh`)
outputting its classical registers, followed by the extraction queries (`simExtractionExpansion`);
`ClaimCheck.extAdv` at the spBCS verifier.

Running time: `A` with the simulation challenger (each of its at most `Q` answered proof queries
one run
of the simulator program, `Psim.q` queries), in pure serial form, then `kq + Q · Psim.q`
extraction queries computed from the measured registers by the spBCS verifier's query program;
polynomial when `A` and `Psim` are. This running time is argued here, not proved in Lean. -/
noncomputable abbrev extAdv :
    Adv (Bits (queryBits k kN kS L)) (XOut k e) (Out k e) (SPBCS.Reg A Psim Q)
      (kq + Q * Psim.q)
      ((A.toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).depth + (kq + Q * Psim.q)) :=
  (M.claimCheck Qs).extAdv A Psim Q kq

/-- The per-branch query count of the simulated adversary: `branchQueries + kq + Q · q`
(`ClaimCheck.extAdvQueryCount` at the spBCS verifier). -/
noncomputable abbrev extAdvQueryCount :
    QueryCount (outEquiv k e) (extAdv Qs A Psim Q kq)
      (SPBCS.branchQueries A Psim Q + (kq + Q * Psim.q)) :=
  (M.claimCheck Qs).extAdvQueryCount A Psim Q kq

variable (fx : X' → X)

/-- **The probability that `A` wins Prove and the query-free test `ok` accepts**
(`ClaimCheck.winTestProb` at the spBCS verifier). -/
noncomputable abbrev winTestProb (ok : A.W → Prop) : ℝ≥0∞ :=
  (M.claimCheck Qs).winTestProb A Psim Q fx ok

/-- **The probability that the extractor `dbExtract` returns a witness for `A`'s statement, the
statement is fresh and the test `ok` accepts**, in one simulated run of `extAdv`
(`ClaimCheck.extractFreshTestProb` at the spBCS verifier). -/
noncomputable abbrev extractFreshTestProb [DecidableEq X] {Wit : Type} (rel : Set (X × Wit))
    (E : CausalExtractor P t X Wit) (ok : A.W → Prop) : ℝ≥0∞ :=
  (M.claimCheck Qs).extractFreshTestProb M A Psim Q kq fx rel E ok

variable {C : Type} [Fintype C] [DecidableEq (SaltedCoins (FiatShamirSalt kS) C)]

/-- Expanding a fresh accepting run that passes the test gives a winning tuple of `simExtGame`
that passes the test. -/
theorem winTestProb_le_winO
    (hkq : M.QueriesAtMost Qs kq)
    {Psim' : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R
      (SaltedCoins (FiatShamirSalt kS) C)}
    (hA : M.SimAssignsAtKeysOf Psim' fx)
    (ok : A.W → Prop) :
    winTestProb Qs A Psim' Q fx ok ≤ winO (outEquiv k e) (extAdv Qs A Psim' Q kq)
      (simExtGame A.toTPKindAlg Psim' Q Qs fx (kq + Q * Psim'.q) ∩
        {o | ok (SPBCS.advWorkspace A.toTPKindAlg Psim' Q o.out).1}) :=
  (M.claimCheck Qs).winTestProb_le_winO A Q kq fx (QueriesAtMost.claimCheck hkq) hA ok

/-- **Simulation-sound extractability of the spBCS argument at one adversary and a query-free
test, at an instability bound** (`hI`, as in `dbProb_bad_union_le_of_queryCount_of`), with
freshness in the extraction experiment: `winTestProb ok ≤ extractFreshTestProb ok +
knowledgeError k e (kq + Q q) (b + kq + Q q) c cP (maxError ε)`, with `b` the per-branch query
count of the composed algorithm. -/
theorem winTestProb_le_fresh_of [DecidableEq X]
    (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε) (c cP : ℕ)
    (hI : ∀ b, condInstab (M.bad rel E St) digestCollisionᶜ b ≤
      maxError ε + (((max 2 c + cP) * b : ℕ) : ℝ≥0∞) / 2 ^ (8 * k))
    (Psim' : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R
      (SaltedCoins (FiatShamirSalt kS) C))
    (hA : M.SimAssignsAtKeysOf Psim' fx)
    (ok : A.W → Prop) :
    winTestProb Qs A Psim' Q fx ok ≤ extractFreshTestProb Qs A Psim' Q kq fx rel E ok +
      knowledgeError k e (kq + Q * Psim'.q)
        (SPBCS.branchQueries A Psim' Q + (kq + Q * Psim'.q))
        c cP (maxError ε) :=
  (M.claimCheck Qs).winTestProb_le_fresh_of A Q kq fx (claimCheck_refines Qs)
    (QueriesAtMost.claimCheck hkq) hrbr c cP hI Psim' hA ok

/-! ### The bundled notion and the headline -/

/-- **Simulation-sound extractability of the spBCS argument at one adversary and a query-free
test**, with freshness in the extraction experiment: `winTestProb ok ≤ extractFreshTestProb ok +
knowledgeError k e (kq + Q q) (b + kq + Q q) c nJ (maxError ε)`, with `b` the per-branch query
count of the composed algorithm. -/
theorem winTestProb_le_fresh [DecidableEq X]
    (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    (Psim' : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R
      (SaltedCoins (FiatShamirSalt kS) C))
    (hA : M.SimAssignsAtKeysOf Psim' fx)
    (ok : A.W → Prop) :
    winTestProb Qs A Psim' Q fx ok ≤ extractFreshTestProb Qs A Psim' Q kq fx rel E ok +
      knowledgeError k e (kq + Q * Psim'.q)
        (SPBCS.branchQueries A Psim' Q + (kq + Q * Psim'.q))
        M.senc.digestsPerInput Mg.nJ (maxError ε) :=
  winTestProb_le_fresh_of Qs A Q kq fx hkq hrbr _ _ (fun _ => M.condInstab_bad_le rel E St hrbr)
    Psim' hA ok

variable (M) in
/-- **The simulation-sound extractability error of the spBCS argument** at the verifier's
query bound `kq`, a challenge-error bound `κ`, `q` simulator queries per proof query, `tq` adversary
queries and `Q` proof queries: the spBCS knowledge error at `kq + Q · q` appended queries and
`tq + Q · q + kq + Q · q` queries in all. -/
noncomputable def simExtractionError (kq : ℕ) (κ : ℝ≥0) (q tq Q : ℕ) : ℝ≥0∞ :=
  knowledgeError k e (kq + Q * q) (tq + Q * q + (kq + Q * q)) M.senc.digestsPerInput Mg.nJ κ

variable (M) in
/-- **The simulation-sound extractability error of the spBCS argument at the slot constant**:
`simExtractionError` with the collision coefficient `max 2 T + 1`, `T` the Merkle trees, in place
of `max 2 c + nJ + 1` (`simulation_sound_extractability_slot`). -/
noncomputable def simExtractionErrorSlot (kq : ℕ) (κ : ℝ≥0) (q : ℕ) : ℕ → ℕ → ℝ≥0∞ :=
  fun tq Q => knowledgeError k e (kq + Q * q) (tq + Q * q + (kq + Q * q)) (Fintype.card M.TreeSig)
    0 κ

variable (M) in
/-- **The slot simulation-extraction error is at most `simExtractionError`** when the trees are at
most the digests of one chain input (`h`; `knowledgeError_mono_collision`). -/
theorem simExtractionErrorSlot_le_simExtractionError
    (h : Fintype.card M.TreeSig ≤ M.senc.digestsPerInput) (kq : ℕ) (κ : ℝ≥0) (q tq Q : ℕ) :
    M.simExtractionErrorSlot kq κ q tq Q ≤ M.simExtractionError kq κ q tq Q :=
  knowledgeError_mono_collision (Nat.add_le_add (max_le_max le_rfl h) (Nat.zero_le _))

/-- **The probability that `𝒜` wins Prove and the test `ok` accepts**, averaged over its
auxiliary input. -/
noncomputable abbrev acceptsTest {tq Q : ℕ} (𝒜 : M.SimExtractionAdversary B X' tq Q)
    (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B) SC)
    (fx : X' → X) (ok : (a : 𝒜.Aux) → (𝒜.alg a).W → Prop) : ℝ≥0∞ :=
  (M.claimCheck Qs).acceptsTest 𝒜 Psim fx ok

/-- **The probability that `dbExtract` returns a witness for `𝒜`'s statement, the statement is
fresh and the test `ok` accepts**, averaged over its auxiliary input. -/
noncomputable abbrev extractsFreshTest [DecidableEq X] {tq Q : ℕ}
    (𝒜 : M.SimExtractionAdversary B X' tq Q)
    (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B) SC)
    (kq : ℕ) (fx : X' → X) {Wit : Type} (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit)
    (ok : (a : 𝒜.Aux) → (𝒜.alg a).W → Prop) : ℝ≥0∞ :=
  (M.claimCheck Qs).extractsFreshTest M 𝒜 Psim kq fx rel E ok

variable (M B) in
/-- **Weak simulation-sound extractability of the spBCS argument with freshness in both experiments,
for residual-state tests without oracle queries, against query-bounded adversaries** (Unruh 2017,
Definition 14, p. 21, eq. (6), `d = 1`, `p = 1`): for every finite type of queried statements read
through `fx`, every query-bounded adversary with at most `tq` queries whose first `Q` proof queries are
answered, and every query-free test `ok`, the probability that it outputs a fresh statement with a
proof the spBCS verifier accepts under the final oracle and the test accepts is at most the
probability that the database extractor `dbExtract` at `E` returns a witness for the statement, the
statement is fresh and the test accepts, plus `ε tq Q`. -/
abbrev SimulationSoundExtractableFresh [DecidableEq X] {Wit : Type} (rel : Set (X × Wit))
    (E : CausalExtractor P t X Wit) (kq : ℕ)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B) SC)
    (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  (M.claimCheck Qs).SimulationSoundExtractableFresh M rel E kq Sim ε

variable (M B) in
/-- **Weak simulation-sound extractability of the spBCS argument with freshness in both experiments
over the game's adversaries** (proof-internal; the headline form is
`SimulationSoundExtractableFresh`, over the query-bounded adversaries): as
`SimulationSoundExtractableFresh`, for every adversary of the simulation-extraction game
(`SPBCS.SimExtractionAdversary`), whose steps need not be channels. -/
abbrev SimulationSoundExtractableFreshGame [DecidableEq X] {Wit : Type} (rel : Set (X × Wit))
    (E : CausalExtractor P t X Wit) (kq : ℕ)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B) SC)
    (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  (M.claimCheck Qs).SimulationSoundExtractableFreshGame M rel E kq Sim ε

variable {Qs} in
/-- The notion over the game's adversaries gives the notion over the query-bounded adversaries. -/
theorem SimulationSoundExtractableFreshGame.queryBounded [DecidableEq X] {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {kq : ℕ}
    {Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B) SC}
    {ε : ℕ → ℕ → ℝ≥0∞} (h : M.SimulationSoundExtractableFreshGame B Qs rel E kq Sim ε) :
    M.SimulationSoundExtractableFresh B Qs rel E kq Sim ε :=
  ClaimCheck.SimulationSoundExtractableFreshGame.queryBounded h

/-- **Simulation-sound extractability of the spBCS compiler over the game's adversaries at an
instability bound** (proof-internal; `hI` as in `dbProb_bad_union_le_of_queryCount_of`): the
spBCS knowledge error at `kq + Q q` appended queries, `tq + Q q + kq + Q q` queries in all and the
collision coefficient `max 2 c + cP + 1`. -/
theorem simulation_sound_extractability_game_of [DecidableEq X] {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε) (c cP : ℕ)
    (hI : ∀ b, condInstab (M.bad rel E St) digestCollisionᶜ b ≤
      maxError ε + (((max 2 c + cP) * b : ℕ) : ℝ≥0∞) / 2 ^ (8 * k))
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B)
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeys B Sim id) :
    M.SimulationSoundExtractableFreshGame B Qs rel E kq Sim fun tq Q =>
      knowledgeError k e (kq + Q * Sim.q) (tq + Q * Sim.q + (kq + Q * Sim.q)) c cP
        (maxError ε) :=
  (M.claimCheck Qs).simulation_sound_extractability_game_of (claimCheck_refines Qs)
    (QueriesAtMost.claimCheck hkq) hrbr c cP hI Sim hA

/-- **Simulation-sound extractability of the spBCS compiler over the game's adversaries**
(proof-internal): the bound of `simulation_sound_extractability` for every adversary of the
simulation-extraction game, whose steps need not be channels. -/
theorem simulation_sound_extractability_game [DecidableEq X] {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B)
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeys B Sim id) :
    M.SimulationSoundExtractableFreshGame B Qs rel E kq Sim
      (M.simExtractionError kq (maxError ε) Sim.q) :=
  simulation_sound_extractability_game_of Qs hkq hrbr _ _
    (fun _ => M.condInstab_bad_le rel E St hrbr) Sim hA

/-- **Simulation-sound extractability of the spBCS compiler in the QROM** (paper
`thm:bcs-se`(1); Unruh 2017, Definition 14, p. 21, weak variant, eq. (6) with `d = 1`, `p = 1`,
for residual-state tests that make no oracle queries, with straight-line extraction and freshness
in both events): for a composite causally round-by-round knowledge sound at the causal extractor
`E` with errors `ε` (`hrbr`), query phases whose accepting runs make at most `kq` verifier queries
(`hkq`), and a counted simulator program `Sim` that assigns only at the keys of its chain inputs
(`hA`), with the simulation oracle running `Sim` on any statement: against every query-bounded
adversary, the bound `simExtractionError kq (maxError ε) q tq Q` with `q` the queries of one run
of `Sim`, the extractor `dbExtract`. -/
theorem simulation_sound_extractability [DecidableEq X] {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B)
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeys B Sim id) :
    M.SimulationSoundExtractableFresh B Qs rel E kq Sim
      (M.simExtractionError kq (maxError ε) Sim.q) :=
  (simulation_sound_extractability_game Qs hkq hrbr Sim hA).queryBounded

/-- **Simulation-sound extractability of the spBCS compiler in the QROM at an instability bound**
(`simulation_sound_extractability` with `hI` as in `dbProb_bad_union_le_of_queryCount_of`). -/
theorem simulation_sound_extractability_of [DecidableEq X] {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε) (c cP : ℕ)
    (hI : ∀ b, condInstab (M.bad rel E St) digestCollisionᶜ b ≤
      maxError ε + (((max 2 c + cP) * b : ℕ) : ℝ≥0∞) / 2 ^ (8 * k))
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B)
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeys B Sim id) :
    M.SimulationSoundExtractableFresh B Qs rel E kq Sim fun tq Q =>
      knowledgeError k e (kq + Q * Sim.q) (tq + Q * Sim.q + (kq + Q * Sim.q)) c cP (maxError ε) :=
  (simulation_sound_extractability_game_of Qs hkq hrbr c cP hI Sim hA).queryBounded

/-- **Simulation-sound extractability of the spBCS compiler in the QROM at the slot constant**
(`simulation_sound_extractability_of` at `condInstab_bad_le_slot`): the spBCS knowledge error with
the collision coefficient `max 2 T + 1`, `T` the Merkle trees. -/
theorem simulation_sound_extractability_slot [DecidableEq X] {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B)
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeys B Sim id) :
    M.SimulationSoundExtractableFresh B Qs rel E kq Sim fun tq Q =>
      knowledgeError k e (kq + Q * Sim.q) (tq + Q * Sim.q + (kq + Q * Sim.q))
        (Fintype.card M.TreeSig) 0 (maxError ε) :=
  simulation_sound_extractability_of Qs hkq hrbr _ 0 (fun b => by
    simpa only [Nat.add_zero] using M.condInstab_bad_le_slot rel E St hrbr (tq := b)) Sim hA

/-- **Simulation-sound extractability of the spBCS compiler at the slot constant, at a simulator
aborting on the statements of `Z`** (`simulation_sound_extractability_slot` at `Sim.abortOn Z p₀`,
which assigns only at the keys of its chain inputs, `SimAssignsAtKeysOf.abortOn`): the error of
`simulation_sound_extractability_slot` at `Sim`'s query count. -/
theorem simulation_sound_extractability_slot_abortOn [DecidableEq X] {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B)
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeys B Sim id) (Z : X → Bool)
    (p₀ : M.Response B) :
    M.SimulationSoundExtractableFresh B Qs rel E kq (Sim.abortOn Z p₀) fun tq Q =>
      knowledgeError k e (kq + Q * Sim.q) (tq + Q * Sim.q + (kq + Q * Sim.q))
        (Fintype.card M.TreeSig) 0 (maxError ε) :=
  simulation_sound_extractability_slot Qs hkq hrbr (Sim.abortOn Z p₀) (hA.abortOn Z p₀)

end

end GordieHowe.SPBCS
