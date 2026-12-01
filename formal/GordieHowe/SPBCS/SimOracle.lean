-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.SimExtractTest
public import GordieHowe.SPBCS.Targeted
public import GordieHowe.SPBCS.Online
public import GordieHowe.SPBCS.SimExtractTest
public import GordieHowe.SPBCS.Targeted
public import GordieHowe.SPBCS.Extractor
public import GordieHowe.SPBCS.Extraction.KnowledgeError
public import GordieHowe.Model.QROM.QueryBits
public import GordieHowe.Model.QROM.QueryCount
public import GordieHowe.SPBCS.Extraction.OnlineExtract
public import GordieHowe.SPBCS.Extraction.OnlineExtractROM
public import GordieHowe.Model.ROM.Model
public import GordieHowe.Model.QROM.BridgeClasses
public import GordieHowe.Model.QROM.ExtractAt
public import GordieHowe.Model.QROM.AdaptiveTestClasses
public import GordieHowe.Model.QROM.QueryCountExpandAt

@[expose] public section

/-!
# Simulation-sound extractability of the spBCS compiler with the test answered by the simulated oracle

The variant of Unruh 2017 (ePrint 2017/398), Definition 14, p. 21, eq. (6) in which the test's
queries after extraction are answered by the extractor's simulated oracle, patched by the
simulator's assignments, for the spBCS compiler, from the pieces below, with the spBCS verifier
(`Accepts`, `queries`), its challenges (`chV`) and its bad set (`bad`), for a counted
simulator program that assigns only at the keys of its chain inputs (`SimAssignsAtKeys`):

- `ctrlExpansion`, `trace_extractionProgOf` (the extraction queries of a control),
  `targetedExtractor`, `cover_simExtGame_targeted`, `instabPart_targetedExtractorOf_le`: the
  expansion of the verifier's and the simulator's queries on the control, the targeted extractor on
  the tuple's control (the targeted extractor at the challenges with merges,
  `GordieHowe/SPBCS/Targeted.lean`), the cover of `simExtGame` with it, and the generalized
  instability `visitBound / 2^(8k)` of its output;
- `winTestProb_withTest_le`: at one adversary and one test, Prove is at most Extract′ plus the
  spBCS knowledge error with the test's queries counted plus the swap error;
- `simulation_sound_extractability_sim_oracle`: the bundled notion
  (`SimulationSoundExtractableSimOracle`) against query-bounded adversaries.
-/

/-! ### The control of the extraction and the swap error

The variant of Unruh 2017 (ePrint 2017/398), Definition 14, p. 21, eq. (6) in which the test's
queries after extraction are answered by the extractor's simulated oracle: Prove is
the adversary followed by its test (`GordieHowe.SPBCS.acceptsQTest`); in Extract′ the adversary runs
against CMS19's compressed oracle with the simulation challenger, the targeted extractor `E_T`
(`GordieHowe/SPBCS/Targeted.lean`) runs its classical queries and measures
its output, and then the test runs with its queries answered by the same compressed oracle,
patched by the simulator's assignments. The shape is CDHZ26's (ePrint 2025/2166) Definition 10.3,
p. 71, whose relation deciders query the emulated oracle after extraction.

The pieces:

- `Ctrl`, `ctrlOf`: the control of the extraction (the adversary's output and the challenger's
  registers); `finalAnswerOf`, `finalAnswerOf_eq`, `simQueryInputsOf`,
  `simQueryInputsOf_length_le`, `queriedOf`, `tupleOracleOf`, `tupleOracle`, `tupleOracle_eq`:
  the final oracle, the simulator's queries and the queried statements read from the
  challenger's registers; `FreshOf`, `fresh_iff_freshOf`: freshness of a control.
- `pureWithTest`, `splitStep`, `pureCtrl`: the pure algorithm of the adversary followed by its
  test, the step after which the extraction runs, and the control read from its work register.
- `swapError`, `swapError_mono`: the swap error `tTest √(24 V / 2^(8k))` at `tTest` test queries.

The variant for the spBCS compiler follows (the expansion
`GordieHowe.SPBCS.ctrlExpansion`, the targeted extractor `GordieHowe.SPBCS.targetedExtractor` with its cover
`GordieHowe.SPBCS.cover_simExtGame_targeted`, the bound at one adversary and one test
`GordieHowe.SPBCS.winTestProb_withTest_le`, and the bundled notion
`GordieHowe.SPBCS.simulation_sound_extractability_sim_oracle`).
-/

section

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM QROM.ExpandAdv
open scoped NNReal ENNReal

variable {k kN kS L e : ℕ}

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t} {X : Type}
  {M : SPBCS Mg P X k kN kS L e} {B : ℕ} [∀ j i, Fintype ((M.comp j).MessageWrite i)]
  {X' : Type} [Fintype X'] [DecidableEq X'] {SC : Type} [Fintype SC] [DecidableEq SC]

/-! ### The control and the targeted extractor -/

section Control

variable {R Pf : Type} [Fintype R] [DecidableEq R]
  {ksA : KindShape (Bits (queryBits k kN kS L)) (XOut k e) X' R} (A : KindAlg ksA (Claim X Pf))
  (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R SC) (Q : ℕ)
  {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x) {K : ℕ}

-- The control at a number of slots, the final answer and the simulator's query inputs read from
-- the challenger's registers (`GordieHowe/Model/NARG/SimExtract.lean`).
export GordieHowe.NARG.QROM (CtrlAtFor finalAnswerAt simQueryInputsAt)

/-- **The control of the extraction at `slots` slots** of the composite (`CtrlAtFor` at the
claims `Claim X M.NIProof`). -/
abbrev CtrlAt (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B) SC)
    (Q slots : ℕ) : Type :=
  CtrlAtFor (Claim X M.NIProof) Psim Q slots

/-- **The control of the extraction**: the adversary's output and the challenger's registers. -/
abbrev Ctrl : Type :=
  Claim X Pf ×
    ChallengerRegs (Bits (queryBits k kN kS L)) (XOut k e) X' A.slots (simExtChallenger Psim Q).q
      (simExtChallenger Psim Q).Coins

/-- The control read from the composed registers. -/
def ctrlOf (v : RegisterOf A Psim Q) : Ctrl A Psim Q :=
  (advOut A Psim Q v, v.chal)

/-- The final answer at `q` from the base answer `y`, read from the challenger's registers
(`finalAnswerAt` at the adversary's slots). -/
abbrev finalAnswerOf (ch : ChallengerRegs (Bits (queryBits k kN kS L)) (XOut k e) X' A.slots
    (simExtChallenger Psim Q).q (simExtChallenger Psim Q).Coins) (q : (Bits (queryBits k kN kS L))) (y : Out k e) :
    Out k e :=
  finalAnswerAt Psim Q A.slots ch q y

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The final answer read through the post-phase assignments** (`KindAlg.postAss`). -/
theorem finalAnswerOf_eq_postAss (ch : ChallengerRegs (Bits (queryBits k kN kS L)) (XOut k e) X'
    A.slots (simExtChallenger Psim Q).q (simExtChallenger Psim Q).Coins)
    (q : Bits (queryBits k kN kS L)) (y : Out k e) :
    finalAnswerOf A Psim Q ch q y =
      (lastAssign ((A.postAss _ ch).map (Assignment.mapOutput (outEquiv k e))) q).getD y := by
  rw [finalAnswerOf, finalAnswerAt, KindAlg.postAss_eq_regStateOf]
  rfl

/-- The statements sent to the simulator, read from the challenger's registers (`queried`). -/
noncomputable def queriedOf (ch : ChallengerRegs (Bits (queryBits k kN kS L)) (XOut k e) X' A.slots
    (simExtChallenger Psim Q).q (simExtChallenger Psim Q).Coins) : List X' :=
  (A.stateAt (simExtChallenger Psim Q) ch A.slots).history.map HistoryEntry.request

/-- **The statement of a control is fresh**: no statement sent to the simulator, read through
`fx`, is the statement of the adversary's output `c.1`, with the statements read from the
challenger's registers `c.2` (`Fresh`, `fresh_iff_freshOf`). -/
def FreshOf (fx : X' → X) (c : Ctrl A Psim Q) : Prop :=
  ∀ x' ∈ queriedOf A Psim Q c.2, fx x' ≠ c.1.stmt

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- Freshness on the composed registers is freshness of their control. -/
theorem fresh_iff_freshOf
    {shA₀ : AlgShape (Bits (queryBits k kN kS L)) (XOut k e) X' R}
    {A₀ : AdaptiveIAlg shA₀ (Claim X Pf)}
    (fx : X' → X) (v : Reg A₀ Psim Q) :
    Fresh A₀ Psim Q fx v ↔ FreshOf A₀.toTPKindAlg Psim Q fx (ctrlOf A₀.toTPKindAlg Psim Q v) :=
  Iff.rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The final answer read from the control of the composed registers is the final answer**
(`finalAnswer`). -/
theorem finalAnswerOf_ctrlOf (v : RegisterOf A Psim Q) (q : Bits (queryBits k kN kS L))
    (y : Out k e) : finalAnswerAt Psim Q A.slots (ctrlOf A Psim Q v).2 q y = finalAnswer A Psim Q v q y := by
  rw [← finalAnswerOf, finalAnswerOf_eq_postAss]
  rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The final answer read from the base oracle's answer is the final oracle's answer**, with the
assignments read from the challenger's registers (`finalAnswer_eq`). -/
theorem finalAnswerOf_eq (H : Bits (queryBits k kN kS L) → XOut k e)
    (ch : ChallengerRegs (Bits (queryBits k kN kS L)) (XOut k e) X' A.slots
      (simExtChallenger Psim Q).q (simExtChallenger Psim Q).Coins) (q : Query k kN kS L) :
    finalAnswerOf A Psim Q ch (Query.toBits q) (outEquiv k e (H (Query.toBits q))) =
      chainOracle (H.reprogram (A.postAss (simExtChallenger Psim Q) ch)) q := by
  rw [finalAnswerOf_eq_postAss, lastAssign_map, chainOracle, reprogram_apply_eq_lastAssign]
  cases lastAssign (A.postAss (simExtChallenger Psim Q) ch) (Query.toBits q) <;> rfl

/-- **The verifier's oracle read from recorded queries and answers**: at a recorded query, the
answer of its first occurrence read through the final assignments of the challenger's registers
`ch` of `slots` slots (`finalAnswerAt`); the default answer at a query not recorded. -/
def tupleOracleAt (slots : ℕ) (ch : ChallengerRegs (Bits (queryBits k kN kS L)) (XOut k e) X' slots
    (simExtChallenger Psim Q).q (simExtChallenger Psim Q).Coins)
    (qs : Fin K → Bits (queryBits k kN kS L)) (as : Fin K → Out k e) : Query k kN kS L → Out k e :=
  fun q =>
    match (List.finRange K).find? fun i => qs i = Query.toBits q with
    | some i => finalAnswerAt Psim Q slots ch (qs i) (as i)
    | none => default

end Control

/-! ### Extract′ at one adversary and one test -/

section SimOracle

variable {R Pf : Type} [Fintype R] [DecidableEq R]
  {shA : AlgShape (Bits (queryBits k kN kS L)) (XOut k e) X' R} (A : AdaptiveIAlg shA (Claim X Pf))
  (T : A.QTest) (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R SC)
  (Q : ℕ) {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x) (kq : ℕ) [DecidableEq X]

/-- **The pure algorithm of the adversary followed by its test**, with the simulation challenger
and its classical registers as output (the algorithm `extAdv` expands).

Running time: that of the adversary followed by its test (`AdaptiveIAlg.withTest`) with the simulation
challenger (each answered proof query one run of the simulator program), in coherent pure serial form
(`Alg.toQueryAlgCoh`). This running time is argued here, not proved in Lean. -/
noncomputable abbrev pureWithTest :
    QueryAlg (Bits (queryBits k kN kS L)) (XOut k e) ((A.withTest T).toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).depth
      (RegisterOf (A.withTest T).toTPKindAlg Psim Q) :=
  ((A.withTest T).toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).toQueryAlgCoh.mapOut
    (·.getD ((A.withTest T).toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).defaultOut)

/-- **The step after which the extraction runs**: the queries before the test's,
`T₀ − T.queries`. -/
noncomputable abbrev splitStep : ℕ :=
  ((A.withTest T).toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).depth - T.queries

/-- **The control read from the work register of the pure algorithm**: the adversary's output and
the challenger's registers (`ctrlOf`) of the pure algorithm's output, which the coherent form reads
from its system register (those of the default output on halted runs). -/
noncomputable def pureCtrl (w : (pureWithTest A T Psim Q).W) : Ctrl (A.withTest T).toTPKindAlg Psim Q :=
  ctrlOf (A.withTest T).toTPKindAlg Psim Q ((pureWithTest A T Psim Q).out w)

-- TODO(unbundle-M4): `tpQueryCount` is stated at `toKindAlg.CW`; state it at `toTPKindAlg.CW`
-- (AdaptiveCount.lean) so that this comparison is syntactic
/-- **The per-branch query count of the pure algorithm** (`AdaptiveIAlg.tpQueryCount` at the
simulation challenger): every branch queries at no more than `branchQueries` of its steps. -/
noncomputable def pureQueryCount :
    QueryCount (outEquiv k e) (pureWithTest A T Psim Q) (branchQueries (A.withTest T) Psim Q) :=
  AdaptiveIAlg.tpQueryCount (outEquiv k e) (A.withTest T) (simExtChallenger Psim Q) id
    (·.getD ((A.withTest T).toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).defaultOut)

variable {Wit : Type} (E : CausalExtractor P t X Wit)

variable (M) in
/-- **The swap error** at `tTest` test queries: `tTest √(24 V / 2^(8k))` with
`V = visitBound`, the digests `E_T` reads (CDHZ26 Corollary 5.6, p. 31, with the constant `24` of
`abs_foldedProb_sub_extractAtProb_le` and the generalized instability `V / 2^(8k)` of `E_T`'s
output, `instabPart_targetedExtractorOf_le`). -/
noncomputable def swapError (tTest : ℕ) : ℝ≥0∞ :=
  ENNReal.ofReal (tTest * Real.sqrt (24 * (M.visitBound / 2 ^ (8 * k))))

end SimOracle

/-! ### The bundled notion -/

section Notion

variable {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x)

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
variable (M) in
/-- The swap error grows with the number of test queries. -/
theorem swapError_mono {tTest tTest' : ℕ} (h : tTest ≤ tTest') :
    M.swapError tTest ≤ M.swapError tTest' := by
  unfold swapError
  gcongr

end Notion

end

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t} {X : Type}
  {M : SPBCS Mg P X k kN kS L e} {B : ℕ} [∀ j i, Fintype ((M.comp j).MessageWrite i)]
  {X' : Type} [Fintype X'] [DecidableEq X'] {SC : Type} [Fintype SC] [DecidableEq SC]

/-! ### The control and the targeted extractor -/

section Control

variable {R Pf : Type} [Fintype R] [DecidableEq R]
  {ksA : KindShape (Bits (queryBits k kN kS L)) (XOut k e) X' R} (A : KindAlg ksA (Claim X Pf))
  (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R SC) (Q : ℕ)
  {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x) {K : ℕ}

/-- The simulator's query inputs read from the challenger's registers (`simQueryInputsAt` at the
adversary's slots). -/
abbrev simQueryInputsOf (ch : ChallengerRegs (Bits (queryBits k kN kS L)) (XOut k e) X' A.slots
    (simExtChallenger Psim Q).q (simExtChallenger Psim Q).Coins) : List (Bits (queryBits k kN kS L)) :=
  simQueryInputsAt Psim Q A.slots ch

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- The simulator's query inputs read from the challenger's registers number at most `Q · q`. -/
theorem simQueryInputsOf_length_le (ch : ChallengerRegs (Bits (queryBits k kN kS L)) (XOut k e) X'
    A.slots (simExtChallenger Psim Q).q (simExtChallenger Psim Q).Coins) :
    (simQueryInputsOf A Psim Q ch).length ≤ Q * Psim.q :=
  length_flatMap_logged_le ch.logs _ fun _ => List.length_ofFn

/-- **The verifier's oracle read from recorded queries and answers** (`tupleOracleAt` at the
adversary's slots). -/
abbrev tupleOracleOf (ch : ChallengerRegs (Bits (queryBits k kN kS L)) (XOut k e) X' A.slots
    (simExtChallenger Psim Q).q (simExtChallenger Psim Q).Coins) (qs : Fin K → Bits (queryBits k kN kS L))
    (as : Fin K → Out k e) : Query k kN kS L → Out k e :=
  tupleOracleAt Psim Q A.slots ch qs as

/-- **The verifier's oracle read from a tuple** (`tupleOracleOf` at the tuple's registers,
queries and answers). -/
def tupleOracle (o : BaseGame.Tuple (Bits (queryBits k kN kS L)) (Out k e)
    (RegisterOf A Psim Q) K) :
    Query k kN kS L → Out k e :=
  tupleOracleOf A Psim Q o.out.chal o.queries o.answers

variable {A Psim Q}

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- On a tuple consistent with a database, the recorded answer at any occurrence of a query is
the oracle the tuple records. -/
theorem tupleOracle_eq
    {o : BaseGame.Tuple (Bits (queryBits k kN kS L)) (Out k e) (RegisterOf A Psim Q) K}
    {D : DB (Bits (queryBits k kN kS L)) (Out k e)} (hD : o.InDB D) {q : Query k kN kS L} {i : Fin K}
    (hi : o.queries i = Query.toBits q) :
    tupleOracle A Psim Q o q = finalAnswer A Psim Q o.out (o.queries i) (o.answers i) := by
  obtain ⟨j, hj⟩ : ∃ j, (List.finRange K).find? (fun i => o.queries i = Query.toBits q) = some j := by
    refine Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨i, List.mem_finRange _, ?_⟩)
    simpa using hi
  have hjq : o.queries j = Query.toBits q := by simpa using List.find?_some hj
  have hans : o.answers j = o.answers i := by
    have h1 := hD j
    have h2 := hD i
    rw [hjq, ← hi, h2] at h1
    exact (Option.some_inj.1 h1).symm
  simp only [tupleOracle, tupleOracleOf, tupleOracleAt, hj]
  rw [hjq, hans, ← hi, ← finalAnswerOf, finalAnswerOf_eq_postAss]
  rfl

variable (A Psim Q)

end Control

end

end GordieHowe.SPBCS

end

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM QROM.ExpandAdv
open scoped NNReal ENNReal BigOperators

variable {ι : Type} {t : SPTerm ι} {Mg : Merges t} {k kN kS L e : ℕ} {n : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (n j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)] {X : Type}

section

variable {M : SPBCS Mg P X k kN kS L e} {B : ℕ} [∀ j i, Fintype ((M.comp j).MessageWrite i)]
  {X' : Type} [Fintype X'] [DecidableEq X'] {SC : Type} [Fintype SC] [DecidableEq SC]

/-! ### The control and the targeted extractor -/

section Control

variable {R Pf : Type} [Fintype R] [DecidableEq R]
  {ksA : KindShape (Bits (queryBits k kN kS L)) (XOut k e) X' R} (A : KindAlg ksA (Claim X Pf))
  (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R SC) (Q : ℕ) {K : ℕ}

/-- **The extraction queries of a control at `slots` slots** for the query program `prog`
(`NARG.QROM.extractionProgAtFor` at `Query.toBits`). -/
abbrev extractionProgAtFor (prog : X → Pf → GordieHowe.OracleProg (Query k kN kS L) (Out k e) Unit)
    (slots : ℕ) (c : SPBCS.CtrlAtFor (Claim X Pf) Psim Q slots) :
    GordieHowe.OracleProg (Bits (queryBits k kN kS L)) (Out k e) (List (Out k e)) :=
  NARG.QROM.extractionProgAtFor Psim Q Query.toBits prog slots c

/-- **The extraction queries of a control** for the query program `prog`
(`extractionProgAtFor` at the adversary's slots). -/
abbrev extractionProgOfFor (prog : X → Pf → GordieHowe.OracleProg (Query k kN kS L) (Out k e) Unit)
    (c : SPBCS.Ctrl A Psim Q) :
    GordieHowe.OracleProg (Bits (queryBits k kN kS L)) (Out k e) (List (Out k e)) :=
  extractionProgAtFor Psim Q prog A.slots c

/-- **The expansion for extraction on a control at `slots` slots** for the query program `prog`
(`NARG.QROM.ctrlExpansionAtFor` at `Query.toBits` and `padQuery`). -/
abbrev ctrlExpansionAtFor (prog : X → Pf → GordieHowe.OracleProg (Query k kN kS L) (Out k e) Unit)
    (slots : ℕ) :
    Expansion (Bits (queryBits k kN kS L)) (Out k e)
      (SPBCS.CtrlAtFor (Claim X Pf) Psim Q slots) :=
  NARG.QROM.ctrlExpansionAtFor Psim Q Query.toBits (SPBCS.padQuery (kS := kS)) prog slots

/-- **The expansion for extraction on the control** for the query program `prog`
(`ctrlExpansionAtFor` at the adversary's slots). -/
abbrev ctrlExpansionFor (prog : X → Pf → GordieHowe.OracleProg (Query k kN kS L) (Out k e) Unit) :
    Expansion (Bits (queryBits k kN kS L)) (Out k e) (SPBCS.Ctrl A Psim Q) :=
  ctrlExpansionAtFor Psim Q prog A.slots

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The expansion for extraction reads the control only**, for any query program. -/
theorem comapIn_ctrlExpansionFor
    (prog : X → Pf → GordieHowe.OracleProg (Query k kN kS L) (Out k e) Unit) :
    (ctrlExpansionFor A Psim Q prog).comapIn (SPBCS.ctrlOf A Psim Q) =
      simExtractionExpansionFor A Psim Q prog := by
  simp only [Expansion.comapIn, ctrlExpansionFor, ctrlExpansionAtFor,
    NARG.QROM.ctrlExpansionAtFor, simExtractionExpansionFor, OracleProg.toExpansion,
    extractionProgAtFor, NARG.QROM.extractionProgAtFor, extractionProgFor,
    SPBCS.finalAnswerOf_ctrlOf]
  rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The extraction queries of a control** for the query program `prog` under the base oracle
`H`: the program's queries on the output `c.1` under the final oracle, then the simulator's query
inputs, both read from the challenger's registers `c.2` (`trace_extractionProgFor`). -/
theorem trace_extractionProgOfFor
    (prog : X → Pf → GordieHowe.OracleProg (Query k kN kS L) (Out k e) Unit)
    (H : Bits (queryBits k kN kS L) → XOut k e) (c : SPBCS.Ctrl A Psim Q) :
    (extractionProgOfFor A Psim Q prog c).trace (fun a => outEquiv k e (H a)) =
      ((prog c.1.stmt c.1.proof).trace
        (chainOracle (H.reprogram (A.postAss (simExtChallenger Psim Q) c.2)))).map Query.toBits ++
        SPBCS.simQueryInputsOf A Psim Q c.2 := by
  rw [extractionProgOfFor, extractionProgAtFor, NARG.QROM.extractionProgAtFor, OracleProg.trace_bind,
    OracleProg.trace_translate,
    OracleProg.trace_queryAll]
  have hf : (fun a => SPBCS.finalAnswerAt Psim Q A.slots c.2 (Query.toBits a)
      (outEquiv k e (H (Query.toBits a)))) =
      chainOracle (H.reprogram (A.postAss (simExtChallenger Psim Q) c.2)) :=
    funext (SPBCS.finalAnswerOf_eq A Psim Q H c.2)
  rw [hf]


variable {Wit : Type} (u : Pf → M.NIProof)

/-- **The targeted extractor on a control at `slots` slots** with proofs read through `u`
(`targetedExtractor` reads its tuple through this): `targetedExtract` along the proof `u c.1.proof`,
at the challenges the verifier derives from the oracle the recorded queries and answers give
(`tupleOracleOf`), on the database restricted to the encoded queries. Running time: that of
`targetedExtractor`. This running time is argued here, not proved in Lean. -/
def targetedExtractorAt (slots : ℕ) (E : CausalExtractor P t X Wit)
    (c : SPBCS.CtrlAtFor (Claim X Pf) Psim Q slots)
    (qs : Fin K → Bits (queryBits k kN kS L)) (as : Fin K → Out k e)
    (D : DB (Bits (queryBits k kN kS L)) (Out k e)) : Multiset Wit :=
  M.targetedExtract (D.restrictBy Query.toBits Query.ofBits fun _ _ => Query.ofBits_eq_some_iff)
    (u c.1.proof)
    (M.chV (SPBCS.tupleOracleAt Psim Q slots c.2 qs as) (M.ssOf c.1.stmt (u c.1.proof))
      (u c.1.proof).writes) E
    c.1.stmt

/-- **The targeted extractor on a control** (`targetedExtractorAt` at the adversary's slots).

Running time: that of `targetedExtractor`. This running time is argued here, not proved in Lean. -/
abbrev targetedExtractorOf (E : CausalExtractor P t X Wit) (c : SPBCS.Ctrl A Psim Q)
    (qs : Fin K → Bits (queryBits k kN kS L)) (as : Fin K → Out k e)
    (D : DB (Bits (queryBits k kN kS L)) (Out k e)) : Multiset Wit :=
  targetedExtractorAt Psim Q u A.slots E c qs as D

/-- **The targeted extractor `E_T`** with proofs read through `u`: the causal extractor `E` at
every challenge's causal past in the composite transcript along the proof the adversary output in
the tuple `o`, read through `u`, with the challenges the verifier derives from the oracle the tuple
records (`tupleOracle`) and the prover messages read from the Merkle views of the database
restricted to the encoded queries.

Running time, in the database size `|D|`, the number `K` of recorded queries,
the round count `n` and the proof size: one evaluation of `u` on the output proof (a projection or
the identity at the spBCS and the sealed verifier); reading the tuple's oracle at a query is one
scan of the `K` recorded queries (`find?`) and one scan of the final assignment list (at most
`Q · q` assignments); the verifier's challenges `chV` make `2 · t.size n` such reads;
`targetedExtract` reads at most `visitBound` digests from `D` (each one scan of `D`) and calls `E`
once per challenge; the restriction to encoded queries is one pass over `D` (`DB.restrictBy`). In
the extraction game `|D| ≤ T = t + tTest + Q · q + K` with `K = kq + Q · q`, so `E_T` is
polynomial in `t`, `tTest`, `Q` and the proof size when `E` and `u` are.
This running time is argued here, not proved in Lean. -/
def targetedExtractor (E : CausalExtractor P t X Wit)
    (o : BaseGame.Tuple (Bits (queryBits k kN kS L)) (Out k e) (RegisterOf A Psim Q) K)
    (D : DB (Bits (queryBits k kN kS L)) (Out k e)) : Multiset Wit :=
  targetedExtractorOf A Psim Q u E (SPBCS.ctrlOf A Psim Q o.out) o.queries o.answers D

/-- **`E_T` returns a witness for the output statement.** -/
def TargetedExtracts (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit)
    (o : BaseGame.Tuple (Bits (queryBits k kN kS L)) (Out k e) (RegisterOf A Psim Q) K)
    (D : DB (Bits (queryBits k kN kS L)) (Out k e)) : Prop :=
  ∃ w ∈ targetedExtractor A Psim Q u E o D, ((SPBCS.advOut A Psim Q o.out).stmt, w) ∈ rel

variable {A Psim Q u} (fx : X' → X) {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit}
  (St : CausalStateFn P t X) {ε : ChIdx P t → ℝ≥0}

/-- **A database consistent with a tuple of `simExtGame` against a claim check refining the spBCS
verifier through `u` lets `E_T` extract, is in `bad`, or has a digest collision** (the `E_T` form
of `cover_simExtGame`): without a collision the database answers the spBCS verifier's queries on
the proof read through `u` as the tuple's oracle (`lookup_of_mem_queries_of_no_collision`), and
`mem_of_verify_targeted` applies along that proof, whose challenges under the tuple's oracle are
the verifier's (`chV_eq_of_eqOn_queries`). -/
theorem cover_simExtGame_targeted [DecidableEq X] {cv : ClaimCheck k kN kS L e X Pf}
    {V : X → FullTr P t → Bool} {Qs : ∀ x, M.IOPQueries V x}
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) (hcv : cv.Refines Qs u)
    {o : BaseGame.Tuple (Bits (queryBits k kN kS L)) (Out k e) (RegisterOf A Psim Q) K}
    (ho : o ∈ cv.simExtGame M A Psim Q fx K) {D : DB (Bits (queryBits k kN kS L)) (Out k e)}
    (hD : o.InDB D) :
    TargetedExtracts A Psim Q u rel E o D ∨
      D.restrict Query.toBits ∈ M.bad rel E St ∪ digestCollision := by
  by_cases hcol : D.restrict Query.toBits ∈ digestCollision
  · exact Or.inr (Or.inr hcol)
  obtain ⟨h, hv, hcov⟩ := ho.2.1
  have hv' := hcv.1 h _ _ hv
  have hcov' : ∀ q ∈ M.queries (SPBCS.advOut A Psim Q o.out).stmt
      (u (SPBCS.advOut A Psim Q o.out).proof) h (Qs (SPBCS.advOut A Psim Q o.out).stmt),
      ∃ i, o.queries i = Query.toBits q ∧
        SPBCS.finalAnswer A Psim Q o.out (o.queries i) (o.answers i) = h q := fun q hq =>
    hcov q (by
      show q ∈ (cv.prog _ _).trace h
      rw [hcv.2]
      exact hq)
  have hQ := lookup_of_mem_queries_of_no_collision A Psim Q fx ho hD hcol hcov'
  have hh : ∀ q ∈ M.queries (SPBCS.advOut A Psim Q o.out).stmt
      (u (SPBCS.advOut A Psim Q o.out).proof) h (Qs (SPBCS.advOut A Psim Q o.out).stmt),
      SPBCS.tupleOracle A Psim Q o q = h q := fun q hq => by
    obtain ⟨i, hi1, hi2⟩ := hcov' q hq
    rw [SPBCS.tupleOracle_eq hD hi1, hi2]
  rcases mem_of_verify_targeted rel E St hrbr hv' (D := D.restrict Query.toBits) hQ with hE | hrest
  · obtain ⟨w, hw, hrel⟩ := hE
    refine Or.inl ⟨w, ?_, hrel⟩
    rw [targetedExtractor, targetedExtractorOf, targetedExtractorAt, DB.restrictBy_eq]
    show w ∈ M.targetedExtract (D.restrict Query.toBits) (u (SPBCS.advOut A Psim Q o.out).proof)
      (M.chV (SPBCS.tupleOracle A Psim Q o)
        (M.ssOf (SPBCS.advOut A Psim Q o.out).stmt (u (SPBCS.advOut A Psim Q o.out).proof))
        (u (SPBCS.advOut A Psim Q o.out).proof).writes) E (SPBCS.advOut A Psim Q o.out).stmt
    rw [chV_eq_of_eqOn_queries hh]
    exact hw
  · exact Or.inr hrest

variable (A Psim Q u E) in
/-- **The instability of `E_T`'s outcome** at a fixed control and record: one more recorded query
changes the output of `E_T` with probability at most `visitBound / 2^(8k)`, for every database (an
input outside the encoded queries changes nothing; `prob_targetedExtract_change_le`).
-/
theorem instabPart_targetedExtractorOf_le (c : SPBCS.Ctrl A Psim Q)
    (qs : Fin K → Bits (queryBits k kN kS L)) (as : Fin K → Out k e) (tq : ℕ) :
    instabPart (targetedExtractorOf A Psim Q u E c qs as) tq ≤ M.visitBound / 2 ^ (8 * k) := by
  refine instabPart_le fun D _ x hx => ?_
  by_cases hr : x ∈ Set.range Query.toBits
  · obtain ⟨q, rfl⟩ := hr
    have hq : q ∉ D.restrict Query.toBits := fun h => hx (DB.mem_restrict.1 h)
    simp only [targetedExtractorOf, targetedExtractorAt, DB.restrictBy_eq, DB.restrict_extend_image]
    exact M.prob_targetedExtract_change_le _ _ _ E _ hq
  · refine (probUniform_eq_zero fun y hy => hy ?_).trans_le zero_le
    simp only [targetedExtractorOf, targetedExtractorAt, DB.restrictBy_eq,
      DB.restrict_extend_of_notMem_range hr]

end Control

section Composite

variable {R : Type} [Fintype R] [DecidableEq R]
  {ksA : KindShape (Bits (queryBits k kN kS L)) (XOut k e) X' R}
  (A : KindAlg ksA (Claim X M.NIProof))
  (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R SC) (Q : ℕ)
  {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x)

/-- **The extraction queries of a control at `slots` slots** (`extractionProg`;
`extractionProgAtFor` at the spBCS verifier's query program). -/
abbrev extractionProgAt (slots : ℕ) (c : SPBCS.CtrlAtFor (Claim X M.NIProof) Psim Q slots) :
    GordieHowe.OracleProg (Bits (queryBits k kN kS L)) (Out k e) (List (Out k e)) :=
  extractionProgAtFor Psim Q (fun x π => M.queryProg x π (Qs x)) slots c

/-- **The extraction queries of a control** (`extractionProgAt` at the adversary's slots). -/
abbrev extractionProgOf (c : SPBCS.Ctrl A Psim Q) :
    GordieHowe.OracleProg (Bits (queryBits k kN kS L)) (Out k e) (List (Out k e)) :=
  extractionProgAt Psim Q Qs A.slots c

/-- **The expansion for extraction on a control at `slots` slots** (`simExtractionExpansion`;
`ctrlExpansionAtFor` at the spBCS verifier's query program). -/
abbrev ctrlExpansionAt (slots : ℕ) :
    Expansion (Bits (queryBits k kN kS L)) (Out k e)
      (SPBCS.CtrlAtFor (Claim X M.NIProof) Psim Q slots) :=
  ctrlExpansionAtFor Psim Q (fun x π => M.queryProg x π (Qs x)) slots

/-- **The expansion for extraction on the control** (`ctrlExpansionAt` at the adversary's slots). -/
abbrev ctrlExpansion :
    Expansion (Bits (queryBits k kN kS L)) (Out k e) (SPBCS.Ctrl A Psim Q) :=
  ctrlExpansionAt Psim Q Qs A.slots

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The expansion for extraction reads the control only.** -/
theorem comapIn_ctrlExpansion :
    (ctrlExpansion A Psim Q Qs).comapIn (SPBCS.ctrlOf A Psim Q) =
      simExtractionExpansion A Psim Q Qs :=
  comapIn_ctrlExpansionFor A Psim Q _

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The extraction queries of a control** under the base oracle `H`: the spBCS verifier's
queries on the output `c.1` under the final oracle, then the simulator's query inputs, both read
from the challenger's registers `c.2` (`trace_extProg`). -/
theorem trace_extractionProgOf (H : Bits (queryBits k kN kS L) → XOut k e)
    (c : SPBCS.Ctrl A Psim Q) :
    (extractionProgOf A Psim Q Qs c).trace (fun a => outEquiv k e (H a)) =
      (M.queries c.1.stmt c.1.proof
        (chainOracle (H.reprogram (A.postAss (simExtChallenger Psim Q) c.2)))
        (Qs c.1.stmt)).map Query.toBits ++ SPBCS.simQueryInputsOf A Psim Q c.2 :=
  trace_extractionProgOfFor A Psim Q _ H c

end Composite

/-! ### Extract′ at one adversary and one test -/

section SimOracle

variable {R Pf : Type} [Fintype R] [DecidableEq R]
  {shA : AlgShape (Bits (queryBits k kN kS L)) (XOut k e) X' R} (A : AdaptiveIAlg shA (Claim X Pf))
  (T : A.QTest) (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R SC)
  (Q : ℕ) (cv : ClaimCheck k kN kS L e X Pf) (u : Pf → M.NIProof) (kq : ℕ) [DecidableEq X]

include cv u

/-- **The algorithm with the extraction inserted before the test** (`expandAt`), with the
extraction queries of the claim check `cv` (`ctrlExpansionFor` at `cv.prog`).

Running time: that of `SPBCS.pureWithTest`, plus the `kq + Q · Psim.q` extraction queries
computed from the measured registers by `cv`'s query program.
This running time is argued here, not proved in Lean. -/
noncomputable abbrev extAt :
    QueryAlg (Bits (queryBits k kN kS L)) (XOut k e)
      (((A.withTest T).toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).depth + (kq + Q * Psim.q))
      (BaseGame.Tuple (Bits (queryBits k kN kS L)) (Out k e) (RegisterOf (A.withTest
          T).toTPKindAlg Psim Q)
        ((kq + Q * Psim.q))) :=
  expandAt (outEquiv k e) ((ctrlExpansionFor (A.withTest T).toTPKindAlg Psim Q cv.prog)) ((kq + Q
      * Psim.q))
    (SPBCS.pureWithTest A T Psim Q) (SPBCS.splitStep A T Psim Q) (SPBCS.pureCtrl A T Psim Q)

variable {Wit : Type} (E : CausalExtractor P t X Wit)

/-- **The label of a database** at a control and recorded answers: the statement of the control's
output and the output of `E_T` (`targetedExtractorOf`), with the queries recomputed from the
control and the answers by the expansion.

Running time: the `K = kq + Q · q` queries are `K` steps of the expansion
(`ctrlExpansion`: the verifier's query program and the simulator's recorded inputs, each read from
the control), then one run of `E_T`, whose cost is `targetedExtractor`'s; polynomial in `t`,
`tTest`, `Q` and the proof size when `E` is. The projective measurement of this label on the
sparse encoding of the database (sorted pairs, Zha19 p. 7) is implemented in time linear in that
classical running time (DFMS22, ePrint 2021/280, App. B, Lemma B.1, p. 26: coherent evaluation,
copy of the output, uncomputation). This running time is argued here, not proved in Lean. -/
def extractLabel (c : SPBCS.Ctrl (A.withTest T).toTPKindAlg Psim Q)
    (as : Fin ((kq + Q * Psim.q)) → Out k e) (D : DB (Bits (queryBits k kN kS L)) (Out k e)) :
    X × Multiset Wit :=
  (c.1.stmt, targetedExtractorAt Psim Q u A.slots E c
    (fun j => (ctrlExpansionAtFor Psim Q cv.prog A.slots).next c ((List.ofFn as).take j)) as D)

open Classical in
/-- The values the label takes on the basis states of the simulated registers of `𝒜_E`. -/
noncomputable def labelRange : Finset (X × Multiset Wit) :=
  Finset.univ.image fun b : SimRegister (extAt A T Psim Q cv kq).W (Fin (k + e)) (Fin 8)
      (queryBits k kN kS L)
      (((A.withTest T).toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).depth + (kq + Q * Psim.q)) =>
    extractLabel A T Psim Q cv u kq E (SPBCS.pureCtrl A T Psim Q b.1.1.1) (fun j => outEquiv k e
        (b.1.1.2.2 j))
      (slotsDB (outEquiv k e) b.2)

open Classical in
/-- **The label restricted to its finite range**: `some` of the label where it lies in
`labelRange` (on every basis state of the simulated registers), `none` elsewhere.

Running time: on the basis states of the simulated registers, the only inputs
the measurement sees, it is `some` of `extractLabel`, so measuring it is measuring `extractLabel`,
whose running time is polynomial in `t`, `tTest`, `Q` and the proof size when `E` is; the
restriction (a membership test over all basis states, not efficient) is a device of the proof
that makes the label type finite, and it changes no outcome of the measurement.
This running time is argued here, not proved in Lean. -/
noncomputable def extractLabelR (c : SPBCS.Ctrl (A.withTest T).toTPKindAlg Psim Q)
    (as : Fin ((kq + Q * Psim.q)) → Out k e) (D : DB (Bits (queryBits k kN kS L)) (Out k e)) :
    Option (labelRange A T Psim Q cv u kq E) :=
  if h : extractLabel A T Psim Q cv u kq E c as D ∈ labelRange A T Psim Q cv u kq E then some ⟨_,
      h⟩ else none

/-- **The extraction succeeds**: the label is a statement and an output of `E_T` containing a
witness for it. -/
def labelSucceeds (rel : Set (X × Wit)) : Set (Option (labelRange A T Psim Q cv u kq E)) :=
  {o | ∃ l ∈ o, ∃ w ∈ l.1.2, (l.1.1, w) ∈ rel}

/-- **The test's outcome at the end of the run of `𝒜_E`**: the test's predicate on the residual
workspace in the output of `𝒜`. -/
def testAccepts (w : (extAt A T Psim Q cv kq).W) : Prop :=
  T.ok (SPBCS.advWorkspace (A.withTest T).toTPKindAlg Psim Q ((SPBCS.pureWithTest A T Psim Q).out w.1)).1.1

/-- **The probability that the straight-line extractor `E_T` returns a witness and the test accepts,
in the Extract′ game** (the game of eq. (6) with the test's queries answered by the simulated
oracle): the simulated run of the adversary with the simulation challenger (CMS19's compressed phase
oracle), the extraction queries of `E_T` (the verifier's and the simulator's recorded queries)
answered by the same oracle, the measurement of `E_T`'s output (the partition of the database by
`extractLabelR`), then the test's steps and queries answered by the compressed oracle patched by the
simulator's assignments (`segRun`), then the measurement of the test's outcome (`extractAtProb`).

This definition is a probability and has no running time of its own. Running time of the procedure
it measures, the output-only extractor `ESL^out`: `ESL^out` is the database extractor's run up to
the appended queries (the compressed oracle on the sorted sparse encoding, Zha19 p. 7 and pp. 13–14;
DFMS22 App. B), with `K = kq + Q · q` classical queries computed from the output and the
challenger's registers (`ctrlExpansion`), followed by the measurement of `E_T`'s output
(`extractLabel`). That measurement takes time linear in the classical running time of `E_T` on the
sparse encoding of the database (DFMS22, ePrint 2021/280, App. B, Lemma B.1, p. 26: coherent
evaluation, copy of the output, uncomputation); `E_T` reads at most `visitBound` digests, each a
scan of the at most `T₀ + K ≤ t + tTest + Q · q + K` entries, makes `2n` oracle reads of the
recorded queries and answers (each a scan of the `K` queries and the `Q · q` assignments) and calls
`E` at most `n + 1` times (`targetedExtractor`). The test's queries are answered by the same
compressed oracle, patched by the assignment list. By the argument above, `ESL^out` runs in quantum
polynomial time under the conditions of the database extractor's running time: when the adversary,
the simulator, `E`, the statement decoder and membership in the relation are polynomial-time and the
input bit length `m`, `k` and `e` are polynomial in the input length. This running time is argued
here, not proved in Lean. -/
noncomputable def extractQTestProb (rel : Set (X × Wit)) : ℝ≥0∞ :=
  ENNReal.ofReal <| extractAtProb (outEquiv k e) ((ctrlExpansionFor (A.withTest T).toTPKindAlg
      Psim Q cv.prog)) ((kq + Q * Psim.q))
    (SPBCS.pureWithTest A T Psim Q) (SPBCS.splitStep A T Psim Q) (SPBCS.pureCtrl A T Psim Q)
        (extractLabelR A T Psim Q cv u kq E)
    (testAccepts A T Psim Q cv kq) (labelSucceeds A T Psim Q cv u kq E rel)

/-- **The generalized instability of the restricted label** is at most `V / 2^(8k)`: the label
changes only where `E_T`'s output does (`instabPart_le_instabPart`,
`instabPart_targetedExtractorOf_le`). -/
theorem instabPart_extractLabelR_le (c : SPBCS.Ctrl (A.withTest T).toTPKindAlg Psim Q)
    (as : Fin ((kq + Q * Psim.q)) → Out k e) (t : ℕ) :
    (instabPart (extractLabelR A T Psim Q cv u kq E c as) t).toReal ≤ M.visitBound / 2 ^ (8 * k)
        := by
  have h := (instabPart_le_instabPart (t := t) (L := extractLabelR A T Psim Q cv u kq E c as)
    (L' := targetedExtractorOf (A.withTest T).toTPKindAlg Psim Q u E c
      (fun j => ((ctrlExpansionFor (A.withTest T).toTPKindAlg Psim Q cv.prog)).next c ((List.ofFn
          as).take j)) as)
    fun D D' hne heq => hne (by
      have hl : extractLabel A T Psim Q cv u kq E c as D = extractLabel A T Psim Q cv u kq E c as
          D' := by
        rw [extractLabel, extractLabel]
        exact congrArg (Prod.mk _) heq
      unfold extractLabelR
      generalize extractLabel A T Psim Q cv u kq E c as D = l at hl ⊢
      subst hl
      rfl)).trans
    (instabPart_targetedExtractorOf_le (A.withTest T).toTPKindAlg Psim Q u E c _ as t)
  have hfin : (M.visitBound / 2 ^ (8 * k) : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (pow_ne_zero _ two_ne_zero)
  refine (ENNReal.toReal_mono hfin h).trans_eq ?_
  rw [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]

variable {A T E} {C : Type} [Fintype C] [DecidableEq (SaltedCoins (FiatShamirSalt kS) C)]
  (fx : X' → X)

/-- **At an instability bound** (`hI`, as in `dbProb_bad_union_le_of_queryCount_of`):
**Prove against Extract′ at one adversary and one test**: the probability that `A` wins Prove and
its test,
run on the residual state with the final oracle, accepts (`winTestProb` of `A^Π` at the test's
outcome) is at most the probability that `E_T` returns a witness in Extract′ with the test
accepting (`extractQTestProb`), plus the knowledge error at `kq + Q · q` appended queries and
`b + kq + Q · q` queries in all (`b = branchQueries` of `A^Π`, its per-branch query count with the
simulation challenger, which includes the test's queries), plus
the swap error at `T.queries`. The chain: `winO_expandAt` with `expand_mem_simExtGame`,
`oracle_sim_card`, the cover with `E_T` (`cover_simExtGame_targeted`),
`dbProb_bad_union_le_of_queryCount` at `QueryCount.expandAt`,
the event at the end of the simulated run bounded by `foldedProb` on the support of the simulated
state (`simLaw_le_ofReal_foldedProb`, `simState_expandAt_eq_zero`), and the swap
(`abs_foldedProb_sub_extractAtProb_le` with `instabPart_extractLabelR_le`). Hypotheses: `hkq`,
the verifier's query bound; `hrbr`, causal round-by-round knowledge soundness of the composite;
`hA`, the simulator program assigns only at the keys of its chain inputs. -/
theorem winTestProb_withTest_le_of
    {V : X → FullTr P t → Bool} {Qs : ∀ x, M.IOPQueries V x} (hcv : cv.Refines Qs u)
    (hkq : cv.QueriesAtMost kq)
    {rel : Set (X × Wit)} {St : CausalStateFn P t X} {ε : ChIdx P t → ℝ≥0}
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) (c cP : ℕ)
    (hI : ∀ b, condInstab (M.bad rel E St) digestCollisionᶜ b ≤
      maxError ε + (((max 2 c + cP) * b : ℕ) : ℝ≥0∞) / 2 ^ (8 * k))
    {Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R
      (SaltedCoins (FiatShamirSalt kS) C)}
    (hA : M.SimAssignsAtKeysOf Psim fx) :
    cv.winTestProb (A.withTest T) Psim Q fx (fun w => T.ok w.1) ≤
      extractQTestProb A T Psim Q cv u kq E rel +
      knowledgeError k e (kq + Q * Psim.q)
        (SPBCS.branchQueries (A.withTest T) Psim Q + (kq + Q * Psim.q))
        c cP (maxError ε) +
      M.swapError T.queries := by
  classical
  set ee := outEquiv k e
  set A' := A.withTest T
  set K := kq + Q * Psim.q
  set ok' : A'.W → Prop := fun w => T.ok w.1
  set G := cv.simExtGame M A'.toTPKindAlg Psim Q fx K ∩ {o | ok' (SPBCS.advWorkspace
      A'.toTPKindAlg Psim Q o.out).1}
  set 𝒜 := SPBCS.pureWithTest A T Psim Q
  set s := SPBCS.splitStep A T Psim Q
  set κ := SPBCS.pureCtrl A T Psim Q
  set 𝒜E := extAt A T Psim Q cv kq
  have hs : s ≤ (A'.toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).depth := Nat.sub_le _ _
  have hκ : KeepsClasses 𝒜 s κ :=
    Alg.keepsClasses_toQueryAlgCoh _ (SPBCS.ctrlOf A'.toTPKindAlg Psim Q)
      ((AdaptiveIAlg.stepsKeep_composeBothOut_withTest T
        (simExtChallenger Psim Q) id).map fun p => ((A.out p.1 : Claim X Pf), p.2))
  have hout : ∀ (H : (Bits (queryBits k kN kS L)) → (XOut k e)) r, 𝒜.final H r ≠ 0 →
      κ r.1 = SPBCS.ctrlOf A'.toTPKindAlg Psim Q (𝒜.out r.1) := fun _ _ _ => rfl
  -- Prove's event lies in the expanded game of `𝒜_E`
  have hexpand : cv.winTestProb A' Psim Q fx ok' ≤ winO ee 𝒜E G := by
    set Acc : Set (Outcome (RegisterOf A'.toTPKindAlg Psim Q) (Bits (queryBits k kN kS L)) (Out k
        e)) :=
      {p | (cv.Wins A'.toTPKindAlg Psim Q fx (ee.symm ∘ p.oracle) p.out ∧
        ok' (SPBCS.advWorkspace A'.toTPKindAlg Psim Q p.out).1) ∧
        A'.toTPKindAlg.Consistent (simExtChallenger Psim Q) (ee.symm ∘ p.oracle) p.out}
    have hdom := A'.realLaw_composeBothOut_le (freeze := false) (simExtChallenger Psim Q) id ee
      {p | ∃ v, p.out = some v ∧ cv.Wins A'.toTPKindAlg Psim Q fx (ee.symm ∘ p.oracle) v ∧
        ok' (SPBCS.advWorkspace A'.toTPKindAlg Psim Q v).1} (fun p ⟨v, hv, _⟩ => by rw [hv]; simp)
    refine hdom.trans ?_
    have hinter := A'.toTPKindAlg.realLaw_composeBothOut_inter (simExtChallenger Psim Q) ee
      (fun v f => cv.Wins A'.toTPKindAlg Psim Q fx (ee.symm ∘ f) v ∧
        ok' (SPBCS.advWorkspace A'.toTPKindAlg Psim Q v).1)
    refine le_of_eq_of_le (by convert hinter using 1) ?_
    refine le_trans (MeasureTheory.measure_mono
      (t := {p : Outcome (Option (RegisterOf A'.toTPKindAlg Psim Q)) (Bits (queryBits k kN kS L))
          (Out k e) |
        ∃ o ∈ p.out, ⟨o, p.oracle⟩ ∈ Acc}) ?_) ?_
    · rintro p ⟨v, hv, hw, hc⟩
      exact ⟨v, hv, hw, hc⟩
    refine ((A'.toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).toOuterMeasure_realLaw_le_coh ee
      (A'.toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).defaultOut Acc).trans ?_
    refine winO_expandAt ee ((ctrlExpansionFor A'.toTPKindAlg Psim Q cv.prog)) K 𝒜 κ (SPBCS.ctrlOf
        A'.toTPKindAlg Psim Q)
      hs hκ hout fun p hp => ⟨?_, hp.1.2⟩
    rw [comapIn_ctrlExpansionFor]
    have hm := expand_mem_simExtGameFor Q fx A'.toTPKindAlg hkq hA hp.2 hp.1.1
    have he : (fun a => ee ((ee.symm ∘ p.oracle) a)) = p.oracle :=
      funext fun a => ee.apply_symm_apply _
    rwa [he] at hm
  have hsimulation : winO ee 𝒜E G ≤ winS ee 𝒜E G + 2 * esqrt (K / Fintype.card (Out k e)) :=
    le_add_two_mul_of_esqrt_le (winO_le_one ee 𝒜E G) (Lifting.oracle_sim_card ee 𝒜E G)
  -- the cover with `E_T`
  set R' : BaseGame.Tuple (Bits (queryBits k kN kS L)) (Out k e) (RegisterOf A'.toTPKindAlg Psim
      Q) K →
      DB (Bits (queryBits k kN kS L)) (Out k e) → Prop :=
    fun o D => TargetedExtracts A'.toTPKindAlg Psim Q u rel E o D ∧ ok' (SPBCS.advWorkspace
        A'.toTPKindAlg Psim Q o.out).1
  have hcover : winS ee 𝒜E G ≤ simLaw ee 𝒜E {p | R' p.1 p.2} +
      dbProb ee 𝒜E (DB.restrict Query.toBits ⁻¹' (M.bad rel E St ∪ digestCollision)) := by
    refine (MeasureTheory.measure_mono fun p hp => ?_).trans (MeasureTheory.measure_union_le
      {p : BaseGame.Tuple (Bits (queryBits k kN kS L)) (Out k e) (RegisterOf A'.toTPKindAlg Psim
          Q) K ×
        DB (Bits (queryBits k kN kS L)) (Out k e) | R' p.1 p.2}
      {p | p.2 ∈ DB.restrict Query.toBits ⁻¹' (M.bad rel E St ∪ digestCollision)})
    rcases cover_simExtGame_targeted fx St hrbr hcv hp.1.1 hp.2 with hE | hbad
    · exact Or.inl ⟨hE, hp.1.2⟩
    · exact Or.inr hbad
  have hpost : ∀ i, s ≤ i → i < (A'.toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).depth →
      (SPBCS.pureQueryCount A T Psim Q).C i = Set.univ := by
    intro i hi _
    have hS : A'.toTPKindAlg.slots * ((simExtChallenger Psim Q).q + A'.toTPKindAlg.width) ≤ i := by
      refine le_trans ?_ hi
      show _ ≤ (A'.toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).depth - T.queries
      rw [KindAlg.composeBothOut, Circuit.toAlg_depth, ReprogrammedCircuit.queries_toCircuit,
        KindAlg.queries_fullCircBoth]
      change _ ≤ _ + A.width * (A.post + T.batches) - A.width * T.batches
      have hw : A.width * (A.post + T.batches) = A.width * A.post + A.width * T.batches := by ring
      omega
    ext w
    simp only [Set.mem_univ, iff_true]
    show w.1.1.1 ∈ A'.recSet (simExtChallenger Psim Q) i
    rw [A'.recSet_post (simExtChallenger Psim Q) hS]
    trivial
  have hcount := QueryCount.expandAt K ee ((ctrlExpansionFor A'.toTPKindAlg Psim Q cv.prog)) s κ
    (SPBCS.pureQueryCount A T Psim Q) hs hpost
  have hbad := dbProb_bad_union_le_of_queryCount_of (M := M) c cP hI 𝒜E hcount
  -- the event at the end of the simulated run is the folded event
  have hfold : simLaw ee 𝒜E {p | R' p.1 p.2} ≤ ENNReal.ofReal (foldedProb ee ((ctrlExpansionFor
      A'.toTPKindAlg Psim Q cv.prog))
      K 𝒜 s κ (extractLabelR A T Psim Q cv u kq E) (testAccepts A T Psim Q cv kq) (labelSucceeds A
          T Psim Q cv u kq E rel)) := by
    refine simLaw_le_ofReal_foldedProb ee _ K 𝒜 s κ _ _ _ fun b hb ⟨hT, hok⟩ => ⟨hok, ?_⟩
    have hc : κ b.1.1.1 = SPBCS.ctrlOf A'.toTPKindAlg Psim Q (𝒜.out b.1.1.1) := by
      by_contra hne
      exact hb (simState_expandAt_eq_zero ee ((ctrlExpansionFor A'.toTPKindAlg Psim Q cv.prog)) K
          𝒜 κ hs hκ
        (Q := fun w => κ w = SPBCS.ctrlOf A'.toTPKindAlg Psim Q (𝒜.out w)) hout hne)
    have hmem : extractLabel A T Psim Q cv u kq E (κ b.1.1.1) (fun j => ee (b.1.1.2.2 j)) (slotsDB
        ee b.2) ∈
        labelRange A T Psim Q cv u kq E :=
      Finset.mem_image_of_mem _ (Finset.mem_univ b)
    show extractLabelR A T Psim Q cv u kq E (κ b.1.1.1) (fun j => ee (b.1.1.2.2 j)) (slotsDB ee
        b.2) ∈
      labelSucceeds A T Psim Q cv u kq E rel
    rw [extractLabelR, dite_eq_left_of_eq_true (eq_true hmem)]
    obtain ⟨w, hw, hrel⟩ := hT
    refine ⟨_, rfl, w, ?_, ?_⟩
    · have hw' : w ∈ targetedExtractorOf A'.toTPKindAlg Psim Q u E (SPBCS.ctrlOf A'.toTPKindAlg
        Psim Q (𝒜.out b.1.1.1))
          (fun j => ((ctrlExpansionFor A'.toTPKindAlg Psim Q cv.prog)).next (κ b.1.1.1)
            ((List.ofFn fun i => ee (b.1.1.2.2 i)).take j))
          (fun j => ee (b.1.1.2.2 j)) (slotsDB ee b.2) := hw
      rw [← hc] at hw'
      exact hw'
    · show ((κ b.1.1.1).1.stmt, w) ∈ rel
      rw [hc]
      exact hrel
  -- the swap
  have : Nonempty (SPBCS.Ctrl A'.toTPKindAlg Psim Q) :=
    ⟨SPBCS.ctrlOf A'.toTPKindAlg Psim Q (A'.toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).defaultOut⟩
  have hswap := abs_foldedProb_sub_extractAtProb_le ee ((ctrlExpansionFor A'.toTPKindAlg Psim Q
      cv.prog)) K 𝒜 s κ
    (extractLabelR A T Psim Q cv u kq E) (testAccepts A T Psim Q cv kq) (labelSucceeds A T Psim Q
        cv u kq E rel) hs hκ
    (fun c a => instabPart_extractLabelR_le A T Psim Q cv u kq E c a _)
  have hTq : (((A'.toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).depth - s : ℕ) : ℝ) ≤ T.queries := by
    have hsdef : s = (A'.toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).depth - T.queries := rfl
    exact_mod_cast (show (A'.toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).depth - s ≤ T.queries by omega)
  have hfold' : ENNReal.ofReal (foldedProb ee ((ctrlExpansionFor A'.toTPKindAlg Psim Q cv.prog)) K
      𝒜 s κ
      (extractLabelR A T Psim Q cv u kq E) (testAccepts A T Psim Q cv kq) (labelSucceeds A T Psim
          Q cv u kq E rel)) ≤
      extractQTestProb A T Psim Q cv u kq E rel + M.swapError T.queries := by
    rw [extractQTestProb, SPBCS.swapError]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ENNReal.ofReal_add_le
    have h1 := (le_abs_self _).trans hswap
    linarith [mul_le_mul_of_nonneg_right hTq
      (Real.sqrt_nonneg (24 * (M.visitBound / 2 ^ (8 * k))))]
  calc cv.winTestProb A' Psim Q fx ok'
      ≤ winS ee 𝒜E G + 2 * esqrt (K / Fintype.card (Out k e)) := hexpand.trans hsimulation
    _ ≤ extractQTestProb A T Psim Q cv u kq E rel + M.swapError T.queries +
          6 * ((SPBCS.branchQueries A' Psim Q + K : ℕ) : ℝ≥0∞) ^ 2 *
            ((maxError ε : ℝ≥0∞) + (((max 2 c + cP + 1) *
              (SPBCS.branchQueries A' Psim Q + K) : ℕ) : ℝ≥0∞) / 2 ^ (8 * k)) +
          2 * esqrt (K / Fintype.card (Out k e)) := by
        gcongr
        exact hcover.trans (add_le_add (hfold.trans hfold') hbad)
    _ = _ := by
        rw [knowledgeError]
        ring

/-- **Prove against Extract′ at one adversary and one test**: the probability that `A` wins Prove
and its test,
run on the residual state with the final oracle, accepts (`winTestProb` of `A^Π` at the test's
outcome) is at most the probability that `E_T` returns a witness in Extract′ with the test
accepting (`extractQTestProb`), plus the knowledge error at `kq + Q · q` appended queries and
`b + kq + Q · q` queries in all (`b = branchQueries` of `A^Π`, its per-branch query count with the
simulation challenger, which includes the test's queries), plus
the swap error at `T.queries`. The chain: `winO_expandAt` with `expand_mem_simExtGame`,
`oracle_sim_card`, the cover with `E_T` (`cover_simExtGame_targeted`),
`dbProb_bad_union_le_of_queryCount` at `QueryCount.expandAt`,
the event at the end of the simulated run bounded by `foldedProb` on the support of the simulated
state (`simLaw_le_ofReal_foldedProb`, `simState_expandAt_eq_zero`), and the swap
(`abs_foldedProb_sub_extractAtProb_le` with `instabPart_extractLabelR_le`). Hypotheses: `hkq`,
the verifier's query bound; `hrbr`, causal round-by-round knowledge soundness of the composite;
`hA`, the simulator program assigns only at the keys of its chain inputs. -/
theorem winTestProb_withTest_le
    {V : X → FullTr P t → Bool} {Qs : ∀ x, M.IOPQueries V x} (hcv : cv.Refines Qs u)
    (hkq : cv.QueriesAtMost kq)
    {rel : Set (X × Wit)} {St : CausalStateFn P t X} {ε : ChIdx P t → ℝ≥0}
    (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    {Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R
      (SaltedCoins (FiatShamirSalt kS) C)}
    (hA : M.SimAssignsAtKeysOf Psim fx) :
    cv.winTestProb (A.withTest T) Psim Q fx (fun w => T.ok w.1) ≤
      extractQTestProb A T Psim Q cv u kq E rel +
      knowledgeError k e (kq + Q * Psim.q)
        (SPBCS.branchQueries (A.withTest T) Psim Q + (kq + Q * Psim.q))
        M.senc.digestsPerInput Mg.nJ (maxError ε) +
      M.swapError T.queries :=
  winTestProb_withTest_le_of Q cv u kq fx hcv hkq hrbr _ _ (fun _ => M.condInstab_bad_le rel E St
      hrbr)
    hA

end SimOracle

/-! ### The bundled notion -/

section NotionFor

variable {R Pf : Type} [Fintype R] [DecidableEq R] (cv : ClaimCheck k kN kS L e X Pf)
  (u : Pf → M.NIProof)

/-- **The probability that `E_T` with proofs read through `u` returns a witness in Extract′
against the claim check `cv` and the test accepts**, averaged over the auxiliary input
(`extractQTestProb`). -/
noncomputable def ClaimCheck.extractsQTest [DecidableEq X] {tq Q tTest : ℕ}
    (𝒜 : SimExtractionAdversaryOf k kN kS L e X R Pf X' tq Q)
    (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R SC) (kq : ℕ)
    {Wit : Type} (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit) (T : 𝒜.QTest tTest) :
    ℝ≥0∞ :=
  ∑' a, 𝒜.aux a * extractQTestProb (𝒜.alg a) (T.test a) Psim Q cv u kq E rel

/-- **Simulation-sound extractability with the test answered by the simulated oracle over the
game's adversaries, at the claim check `cv` with `E_T` reading proofs through `u`**
(proof-internal): as `SimulationSoundExtractableSimOracleGame`, with acceptance by `cv`. -/
def ClaimCheck.SimulationSoundExtractableSimOracleGame [DecidableEq X] {Wit : Type}
    (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit) (kq : ℕ)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X R SC)
    (ε : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (X' : Type) [Fintype X'] [DecidableEq X'] (fx : X' → X) (tq tTest Q : ℕ)
    (𝒜 : SimExtractionAdversaryOf k kN kS L e X R Pf X' tq Q) (T : 𝒜.QTest tTest),
    cv.acceptsQTest 𝒜 (Sim.comap fx) fx T ≤ cv.extractsQTest u 𝒜 (Sim.comap fx) kq rel E T +
      ε tq tTest Q

/-- **Weak simulation-sound extractability for tests that query the oracle, with the test
answered by the simulated oracle after extraction, at the claim check `cv` with `E_T` reading
proofs through `u`**: as `SimulationSoundExtractableSimOracle`, with acceptance by `cv`. -/
def ClaimCheck.SimulationSoundExtractableSimOracle [DecidableEq X] {Wit : Type}
    (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit) (kq : ℕ)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X R SC)
    (ε : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (X' : Type) [Fintype X'] [DecidableEq X'] (fx : X' → X) (tq tTest Q : ℕ)
    (𝒜 : QueryBoundedAdversary (Bits (queryBits k kN kS L)) (XOut k e) X' R (Claim X Pf) tq)
    (T : (SimExtractionAdversaryOf.ofQB Q 𝒜).QTest tTest),
    cv.acceptsQTest (SimExtractionAdversaryOf.ofQB Q 𝒜) (Sim.comap fx) fx T ≤
      cv.extractsQTest u (SimExtractionAdversaryOf.ofQB Q 𝒜) (Sim.comap fx) kq rel E T +
        ε tq tTest Q

variable {cv u} in
/-- The notion over the game's adversaries gives the notion over the query-bounded adversaries. -/
theorem ClaimCheck.SimulationSoundExtractableSimOracleGame.queryBounded [DecidableEq X]
    {Wit : Type} {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {kq : ℕ}
    {Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X R SC}
    {ε : ℕ → ℕ → ℕ → ℝ≥0∞} (h : cv.SimulationSoundExtractableSimOracleGame u rel E kq Sim ε) :
    cv.SimulationSoundExtractableSimOracle u rel E kq Sim ε := fun X' _ _ fx tq tTest Q 𝒜 T =>
  h X' fx tq tTest Q (SimExtractionAdversaryOf.ofQB Q 𝒜) T

variable {C : Type} [Fintype C] [DecidableEq (SaltedCoins (FiatShamirSalt kS) C)]

/-- **Simulation-sound extractability with the test answered by the simulated oracle over the
game's adversaries, against a claim check refining the spBCS verifier through `u`, at an
instability bound** (proof-internal; `hI` as in `dbProb_bad_union_le_of_queryCount_of`).
Hypotheses: `hcv`, `cv` refines the spBCS verifier on `Qs` through `u`; `hkq`, accepting runs of
`cv` make at most `kq` queries; `hA`, the simulator assigns only at the keys of its chain inputs. -/
theorem ClaimCheck.simulation_sound_extractability_sim_oracle_game_of [DecidableEq X] {kq : ℕ}
    {V : X → FullTr P t → Bool} {Qs : ∀ x, M.IOPQueries V x} (hcv : cv.Refines Qs u)
    (hkq : cv.QueriesAtMost kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε) (c cP : ℕ)
    (hI : ∀ b, condInstab (M.bad rel E St) digestCollisionᶜ b ≤
      maxError ε + (((max 2 c + cP) * b : ℕ) : ℝ≥0∞) / 2 ^ (8 * k))
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X R
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeysOf Sim id) :
    cv.SimulationSoundExtractableSimOracleGame u rel E kq Sim
      fun tq tTest Q => knowledgeError k e (kq + Q * Sim.q)
        (tq + tTest + Q * Sim.q + (kq + Q * Sim.q)) c cP (maxError ε) + M.swapError tTest := by
  intro X' _ _ fx tq tTest Q 𝒜 T
  set Psim := Sim.comap fx
  have hq : Psim.q = Sim.q := rfl
  rw [← hq]
  beta_reduce
  refine SPBCS.SimExtractionAdversary.tsum_le_tsum_add (𝒜.withTest T) fun a => ?_
  refine (winTestProb_withTest_le_of Q cv u kq fx hcv hkq hrbr c cP hI (hA.comap fx)).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl (add_le_add ?_ (M.swapError_mono (T.queries_le a)))
  unfold knowledgeError
  set B' := (𝒜.alg a).withTest (T.test a)
  have h2 : B'.width * (B'.budget + B'.post) ≤ tq + tTest := (𝒜.withTest T).queries_le a
  have hb : SPBCS.branchQueries B' Psim Q + (kq + Q * Psim.q) ≤
      tq + tTest + Q * Psim.q + (kq + Q * Psim.q) := by
    change B'.width * B'.budget + Q * Psim.q + B'.width * B'.post + (kq + Q * Psim.q) ≤
      tq + tTest + Q * Psim.q + (kq + Q * Psim.q)
    nlinarith
  gcongr

end NotionFor

section Notion

variable {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x)

/-- **The probability that `E_T` returns a witness in Extract′ of the spBCS compiler and the
test accepts**, averaged over the auxiliary input (`extractQTestProb`). -/
noncomputable abbrev extractsQTest [DecidableEq X] {tq Q tTest : ℕ}
    (𝒜 : M.SimExtractionAdversary B X' tq Q)
    (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B) SC) (kq : ℕ)
    {Wit : Type} (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit) (T : 𝒜.QTest tTest) :
    ℝ≥0∞ :=
  (M.claimCheck Qs).extractsQTest id 𝒜 Psim kq rel E T

variable (M B) in
/-- **Simulation-sound extractability with the test answered by the simulated oracle, for the
spBCS compiler over the game's adversaries** (proof-internal; the
headline form is `SimulationSoundExtractableSimOracle`, over the query-bounded adversaries). -/
abbrev SimulationSoundExtractableSimOracleGame [DecidableEq X] {Wit : Type} (rel : Set (X × Wit))
    (E : CausalExtractor P t X Wit) (kq : ℕ)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B) SC)
    (ε : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop :=
  (M.claimCheck Qs).SimulationSoundExtractableSimOracleGame id rel E kq Sim ε

variable (M B) in
/-- **Weak simulation-sound extractability of the spBCS compiler for tests that query the
oracle, with the test answered by the simulated oracle after extraction** (Unruh 2017, Definition 14, p. 21, eq. (6) with `d = 1`, `p = 1`, with Extract′ for the
extraction game; the shape of CDHZ26, ePrint 2025/2166, Definition 10.3, p. 71): for every finite
type `X'` of queried statements, every query-bounded adversary (`Quantum.QueryBoundedAdversary`)
with at most `tq` queries of its own whose first `Q` proof queries are answered, and every test of its
residual state with at most `tTest` queries to the final oracle, the probability that the
adversary outputs a fresh statement with a proof the spBCS verifier accepts under the final
oracle and the test accepts (`acceptsQTest`) is at most the probability that, in Extract′, `E_T`
returns a witness for that statement and the test, run after the extraction with its queries
answered by the simulated oracle patched by the simulator's assignments, accepts
(`extractsQTest`), plus `ε tq tTest Q`. -/
abbrev SimulationSoundExtractableSimOracle [DecidableEq X] {Wit : Type} (rel : Set (X × Wit))
    (E : CausalExtractor P t X Wit) (kq : ℕ)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B) SC)
    (ε : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop :=
  (M.claimCheck Qs).SimulationSoundExtractableSimOracle id rel E kq Sim ε

variable {C : Type} [Fintype C] [DecidableEq (SaltedCoins (FiatShamirSalt kS) C)]

/-- **Simulation-sound extractability with the test answered by the simulated oracle, for the
spBCS compiler over the game's adversaries** (proof-internal), at an instability bound `hI` (as in
`dbProb_bad_union_le_of_queryCount_of`): the bound of
`simulation_sound_extractability_sim_oracle_of` for every adversary of the game. -/
theorem simulation_sound_extractability_sim_oracle_game_of [DecidableEq X] {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε) (c cP : ℕ)
    (hI : ∀ b, condInstab (M.bad rel E St) digestCollisionᶜ b ≤
      maxError ε + (((max 2 c + cP) * b : ℕ) : ℝ≥0∞) / 2 ^ (8 * k))
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B)
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeys B Sim id) :
    M.SimulationSoundExtractableSimOracleGame B Qs rel E kq Sim
      fun tq tTest Q => knowledgeError k e (kq + Q * Sim.q)
        (tq + tTest + Q * Sim.q + (kq + Q * Sim.q)) c cP (maxError ε) + M.swapError tTest :=
  (M.claimCheck Qs).simulation_sound_extractability_sim_oracle_game_of id (claimCheck_refines Qs)
    (QueriesAtMost.claimCheck hkq) hrbr c cP hI Sim hA

/-- **Simulation-sound extractability with the test answered by the simulated oracle, for the
spBCS compiler over the game's adversaries** (proof-internal): the
bound of `simulation_sound_extractability_sim_oracle` for every adversary of the game. -/
theorem simulation_sound_extractability_sim_oracle_game [DecidableEq X] {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B)
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeys B Sim id) :
    M.SimulationSoundExtractableSimOracleGame B Qs rel E kq Sim
      fun tq tTest Q => M.simExtractionError kq (maxError ε) Sim.q (tq + tTest) Q +
        M.swapError tTest :=
  simulation_sound_extractability_sim_oracle_game_of Qs hkq hrbr _ _
    (fun _ => M.condInstab_bad_le rel E St hrbr) Sim hA

/-- **Weak simulation-sound extractability of the spBCS compiler for tests that query the
oracle** (Unruh 2017, Definition 14, p. 21, weak variant, eq. (6) with `d = 1`, `p = 1`,
with the test in Extract′ answered by the simulated oracle after extraction;
`SimulationSoundExtractableSimOracle`): at the hypotheses of `simulation_sound_extractability`
(causal round-by-round knowledge soundness `hrbr`, the verifier's query bound `hkq`, a counted
simulator program `Sim` that assigns only at the keys of its chain inputs `hA`), for every
query-bounded adversary with at most `tq` queries and `Q` proof queries and every test of
its residual state with at most `tTest` queries to the final oracle, the probability that the
adversary outputs a fresh statement with a proof the spBCS verifier accepts under the final
reprogrammed oracle and the test accepts is at most the probability that the targeted extractor
`E_T` (built from `E`, independent of the test) returns a witness for that statement in Extract′
and the test accepts, plus `simExtractionError kq (max_c ε c) q (tq + tTest) Q + swapError tTest`
with `q` the queries of one run of `Sim`: the spBCS knowledge error with the test's queries
counted as adversary queries, and `tTest √(24 V / 2^(8k))` for measuring `E_T`'s output before
the test (`V = visitBound`). -/
theorem simulation_sound_extractability_sim_oracle [DecidableEq X] {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B)
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeys B Sim id) :
    M.SimulationSoundExtractableSimOracle B Qs rel E kq Sim
      fun tq tTest Q => M.simExtractionError kq (maxError ε) Sim.q (tq + tTest) Q +
        M.swapError tTest :=
  fun X' _ _ fx tq tTest Q 𝒜 T =>
    simulation_sound_extractability_sim_oracle_game Qs hkq hrbr Sim hA X' fx tq tTest Q
      (SimExtractionAdversaryOf.ofQB Q 𝒜) T

/-- **Simulation-sound extractability for tests that query the oracle at an instability bound**
(`simulation_sound_extractability_sim_oracle` with `hI` as in
`dbProb_bad_union_le_of_queryCount_of`). -/
theorem simulation_sound_extractability_sim_oracle_of [DecidableEq X] {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε) (c cP : ℕ)
    (hI : ∀ b, condInstab (M.bad rel E St) digestCollisionᶜ b ≤
      maxError ε + (((max 2 c + cP) * b : ℕ) : ℝ≥0∞) / 2 ^ (8 * k))
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B)
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeys B Sim id) :
    M.SimulationSoundExtractableSimOracle B Qs rel E kq Sim
      fun tq tTest Q => knowledgeError k e (kq + Q * Sim.q)
        (tq + tTest + Q * Sim.q + (kq + Q * Sim.q)) c cP (maxError ε) + M.swapError tTest :=
  fun X' _ _ fx tq tTest Q 𝒜 T =>
    simulation_sound_extractability_sim_oracle_game_of Qs hkq hrbr c cP hI Sim hA X' fx tq tTest Q
      (SimExtractionAdversaryOf.ofQB Q 𝒜) T

/-- **Simulation-sound extractability for tests that query the oracle at the slot constant**
(`simulation_sound_extractability_sim_oracle_of` at `condInstab_bad_le_slot`): the collision
coefficient `max 2 T + 1`, `T` the Merkle trees. -/
theorem simulation_sound_extractability_sim_oracle_slot [DecidableEq X] {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B)
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeys B Sim id) :
    M.SimulationSoundExtractableSimOracle B Qs rel E kq Sim
      fun tq tTest Q => knowledgeError k e (kq + Q * Sim.q)
        (tq + tTest + Q * Sim.q + (kq + Q * Sim.q)) (Fintype.card M.TreeSig) 0 (maxError ε) +
          M.swapError tTest :=
  simulation_sound_extractability_sim_oracle_of Qs hkq hrbr _ 0 (fun b => by
    simpa only [Nat.add_zero] using M.condInstab_bad_le_slot rel E St hrbr (tq := b)) Sim hA

end Notion

end

end GordieHowe.SPBCS
