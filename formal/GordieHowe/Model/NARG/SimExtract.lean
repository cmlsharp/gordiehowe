-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.NARG.Claim
public import GordieHowe.Model.NARG.Simulator
public import GordieHowe.Model.NARG.Verifier
public import GordieHowe.Model.QROM.QueryBits
public import GordieHowe.Model.QROM.QueryCount
public import GordieHowe.Model.QROM.QueryCountExpand
public import GordieHowe.Model.QROM.AdaptiveCount
public import GordieHowe.Model.QROM.Lifting
public import GordieHowe.Model.QROM.ExpandAdv
public import GordieHowe.Model.QROM.CoherentBridgeCore
public import GordieHowe.Model.Quantum.Interactive.SimChallenger
public import GordieHowe.Model.Quantum.Interactive.Adaptive
public import GordieHowe.Model.Quantum.Interactive.QueryBounded

@[expose] public section

/-!
# The simulation-sound extractability game of a non-interactive argument

The weak simulation-sound extractability game with freshness (Unruh 2017, ePrint 2017/398,
Definition 14, p. 21, eq. (6), weak variant, `d = p = 1`, for residual-state tests that make no
oracle queries) for a verifier given as a claim check (`GordieHowe.NARG.ClaimCheck`) on a query
alphabet `Qy`, with the oracle `Bits m → XOut k e` of the quantum random-oracle model, the encoding
`enc : Qy → Bits m` of the check's queries and a pad point `pad : Bits m`.

The extraction run is fixed (the straight-line, online form of DFMS22 Definition 3.1, p. 10, with
the database extractor of CMS19's compressed oracle): the adversary composed with the simulation
challenger in coherent pure form; then the check's queries under the final oracle, the simulator's
query inputs re-queried, and padding at `pad` (`simExtractionExpansionFor`); the extraction event
is read on the statement and the measured database. The notion therefore covers
Fiat–Shamir/BCS-style arguments whose extractor is a database extractor of the compressed oracle
and whose simulator reprograms the oracle. It does not cover rewinding extractors or extractors
that need more than the database.

- `SimExtractionAdversaryOf`: the adversaries of the game; `RegisterOf`, `advOut`, `advWorkspace`,
  `finalAss`, `queried`, `simQueryInputs`, `assBytes`, `finalAnswer`: the composed registers with
  the simulation challenger and what is read from them; `encOracle`: the oracle on the query
  alphabet read off a quantum oracle; the facts about one run on consistent registers.
- `ClaimCheck.Wins`, `extractionProgFor`, `simExtractionExpansionFor`, `Reg`, `Fresh`,
  `branchQueries`, `ClaimCheck.extAdv`, `ClaimCheck.extAdvQueryCount`, `ClaimCheck.winTestProb`,
  `ClaimCheck.extractFreshTestProb`, `ClaimCheck.acceptsTest`, `ClaimCheck.extractsFreshTest`: the
  game at one adversary and averaged over the auxiliary input. The extraction probability takes
  the extraction event `ex` on a statement and a database.
- `CtrlAtFor`, `ctrlOfAt`, `finalAnswerAt`, `simQueryInputsAt`, `extractionProgAtFor`,
  `ctrlExpansionAtFor`, `comapIn_ctrlExpansionAtFor`: the extraction queries named on the control
  (the adversary's output and the challenger's registers) at a number of slots.
- `SimulationSoundExtractableFreshFor`, `SimulationSoundExtractableFreshGameFor`: the notion at
  an extraction event, over the query-bounded adversaries and over the game's adversaries;
  `SimulationSoundExtractableFresh`: the notion at the event `ExtractsAt rel ext` of a database
  extractor `ext`.
-/

namespace GordieHowe.NARG.QROM

open GordieHowe.QROM Quantum
open scoped NNReal ENNReal

variable {m k e : ℕ}

/-! ### The adversaries and the registers -/

/-- **An adversary of the simulation-sound extractability game** with responses in `R` and proofs
in `Pf`: auxiliary input, then an interactive adversary of the model with run-time kinds with proof
queries in the finite type `X'`, replies the simulator's responses, and output a statement and a
proof; at most `tq` queries of its own on every branch. -/
structure SimExtractionAdversaryOf (m k e : ℕ) (X R Pf X' : Type) [Fintype R] [DecidableEq R]
    [Fintype X'] [DecidableEq X'] (tq Q : ℕ) where
  /-- The values of the auxiliary input. -/
  Aux : Type
  /-- The distribution of the auxiliary input, independent of the oracle. -/
  aux : PMF Aux
  /-- The shape of the adversary on each value. -/
  sh : Aux → AlgShape (Bits m) (XOut k e) X' R
  /-- The interactive adversary run on each value. -/
  alg : (a : Aux) → AdaptiveIAlg (sh a) (Claim X Pf)
  /-- At most `tq` queries of its own on every branch. -/
  queries_le : ∀ a, (alg a).width * ((alg a).budget + (alg a).post) ≤ tq

/-- **A query-bounded adversary as an adversary of the simulation-extraction game** answered on
`Q` proof queries (proof-internal): the same auxiliary input, algorithms and query bound.

Running time: the query bound `tq` is the type's (`𝒜.queries_le`, carried over); the auxiliary
input, shapes and algorithms are `𝒜`'s, unchanged, so the running time is `𝒜`'s and the local
computation is none. The local computation is argued here, not proved in Lean. -/
def SimExtractionAdversaryOf.ofQB {X R Pf X' : Type} [Fintype R] [DecidableEq R] [Fintype X']
    [DecidableEq X'] {tq : ℕ} (Q : ℕ)
    (𝒜 : QueryBoundedAdversary (Bits m) (XOut k e) X' R (Claim X Pf) tq) :
    SimExtractionAdversaryOf m k e X R Pf X' tq Q where
  Aux := 𝒜.Aux
  aux := 𝒜.aux
  sh := 𝒜.sh
  alg := 𝒜.alg
  queries_le := 𝒜.queries_le

variable {X X' : Type} [Fintype X'] [DecidableEq X'] {SC : Type} [Fintype SC] [DecidableEq SC]

/-- The composed registers of an adversary with the simulation challenger. -/
abbrev RegisterOf {R Pf : Type} [Fintype R] [DecidableEq R]
    {ksA : KindShape (Bits m) (XOut k e) X' R} (A : KindAlg ksA (Claim X Pf))
    (Psim : NARG.Simulator (Bits m) (XOut k e) X' R SC) (Q : ℕ) : Type :=
  A.CW (simExtChallenger Psim Q)

variable {R Pf : Type} [Fintype R] [DecidableEq R]
  {ksA : KindShape (Bits m) (XOut k e) X' R} (A : KindAlg ksA (Claim X Pf))
  (Psim : NARG.Simulator (Bits m) (XOut k e) X' R SC) (Q : ℕ)

/-- The adversary's output read from the composed registers. -/
def advOut (v : RegisterOf A Psim Q) : Claim X Pf := A.out v.adv.workspace

/-- The adversary's workspace read from the composed registers. -/
def advWorkspace (v : RegisterOf A Psim Q) : A.W := v.adv.workspace

/-- The assignment list in force after the last slot. -/
noncomputable def finalAss (v : RegisterOf A Psim Q) : List (Assignment (Bits m) (XOut k e)) :=
  A.postAss _ v.chal

/-- The statements sent to the simulator. -/
noncomputable def queried (v : RegisterOf A Psim Q) : List X' :=
  (A.stateAt (simExtChallenger Psim Q) v.chal A.slots).history.map HistoryEntry.request

/-- The query inputs of the simulator's programs for the first `Q` proof queries. -/
noncomputable def simQueryInputs (v : RegisterOf A Psim Q) : List (Bits m) :=
  (List.finRange A.slots).flatMap fun j =>
    if (v.chal.logs j).isSome ∧ (requestsBefore v.chal.logs j).length < Q then
      List.ofFn fun i : Fin (simExtChallenger Psim Q).q => (v.chal.queries j i).1
    else []

/-- The final assignment list with its answers as bytes. -/
noncomputable def assBytes (v : RegisterOf A Psim Q) : List (Assignment (Bits m) (Out k e)) :=
  (finalAss A Psim Q v).map (Assignment.mapOutput (outEquiv k e))

/-- The answer of the final oracle at `q` from the base oracle's answer `y`. -/
noncomputable def finalAnswer (v : RegisterOf A Psim Q) (q : Bits m) (y : Out k e) : Out k e :=
  (lastAssign (assBytes A Psim Q v) q).getD y

/-- **The oracle on the query alphabet `Qy` read off a quantum oracle `H`** through the encoding
`enc`: the answer of `H` at the encoded query, as bytes. -/
def encOracle {Qy : Type} (enc : Qy → Bits m) (H : Bits m → XOut k e) : Qy → Out k e :=
  fun q => outEquiv k e (H (enc q))

/-! ### One run -/

section Run

theorem stateAt_of_consistent {H : Bits m → XOut k e} {v : RegisterOf A Psim Q}
    (hv : A.Consistent (simExtChallenger Psim Q) H v) :
    A.stateAt (simExtChallenger Psim Q) v.chal A.slots =
      ⟨((simExtChallenger Psim Q).stateAfter H v.chal.coins
          (requestsBefore v.chal.logs A.slots)).hist,
        ((simExtChallenger Psim Q).stateAfter H v.chal.coins
          (requestsBefore v.chal.logs A.slots)).ass⟩ := by
  obtain ⟨d, lg, chal, c⟩ := v
  simp only [KindAlg.Consistent] at hv
  subst hv
  exact A.regState_eq (simExtChallenger Psim Q) H c lg (J := A.slots) A.slots le_rfl

theorem finalAss_of_consistent {H : Bits m → XOut k e} {v : RegisterOf A Psim Q}
    (hv : A.Consistent (simExtChallenger Psim Q) H v) :
    finalAss A Psim Q v =
      ((simExtChallenger Psim Q).stateAfter H v.chal.coins
        (requestsBefore v.chal.logs A.slots)).ass := by
  rw [finalAss, KindAlg.postAss]
  exact congrArg ChallengerRecord.assignments (stateAt_of_consistent A Psim Q hv)

theorem queried_of_consistent {H : Bits m → XOut k e} {v : RegisterOf A Psim Q}
    (hv : A.Consistent (simExtChallenger Psim Q) H v) :
    queried A Psim Q v = (requestsBefore v.chal.logs A.slots).take Q := by
  rw [queried, stateAt_of_consistent A Psim Q hv]
  exact (simExtChallenger Psim Q).map_request_hist_stateAfter H v.chal.coins _

/-- A proof query of a slot numbered below `Q` was sent to the simulator. -/
theorem mem_queried {H : Bits m → XOut k e} {v : RegisterOf A Psim Q}
    (hv : A.Consistent (simExtChallenger Psim Q) H v) {j : Fin A.slots} {r : X'}
    (hr : v.chal.logs j = some r) (hQ : (requestsBefore v.chal.logs j).length < Q) :
    r ∈ queried A Psim Q v := by
  rw [queried_of_consistent A Psim Q hv]
  obtain ⟨tt, ht⟩ := requestsBefore_prefix v.chal.logs (show (j : ℕ) + 1 ≤ A.slots from j.2)
  rw [requestsBefore_succ_of_some v.chal.logs j hr] at ht
  rw [← ht, List.take_append, List.take_of_length_le (by simp; omega)]
  simp

theorem simQueryInputs_length_le (v : RegisterOf A Psim Q) :
    (simQueryInputs A Psim Q v).length ≤ Q * Psim.q :=
  length_flatMap_logged_le v.chal.logs _ fun _ => List.length_ofFn

/-- **The queries of the program of a logged proof query numbered below `Q` are among the
simulator's queries read from consistent registers.** -/
theorem mem_simQueryInputs {H : Bits m → XOut k e} {v : RegisterOf A Psim Q}
    (hv : A.Consistent (simExtChallenger Psim Q) H v) {j : Fin A.slots} {r : X'}
    (hr : v.chal.logs j = some r) (hQ : (requestsBefore v.chal.logs j).length < Q)
    {Tq : Bits m}
    (hT : Tq ∈ (Psim.prog r (v.chal.coins ⟨_, hQ⟩)).trace
      ((simExtChallenger Psim Q).oracleAfter H v.chal.coins (requestsBefore v.chal.logs j))) :
    Tq ∈ simQueryInputs A Psim Q v := by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
  have hq : i < Psim.q := lt_of_lt_of_le hi (Psim.prog_queries _ _ _)
  have hent : (v.chal.queries j ⟨i, hq⟩).1 =
      ((Psim.prog r (v.chal.coins ⟨_, hQ⟩)).trace
        ((simExtChallenger Psim Q).oracleAfter H v.chal.coins
          (requestsBefore v.chal.logs j)))[i] := by
    have hv' := congrFun (congrFun hv j) ⟨i, hq⟩
    rw [hv']
    simp only [KindAlg.garFill, j.2, if_true, hr, KindAlg.ansEntry]
    have htr : ((simExtChallenger Psim Q).progAfter H v.chal.coins
          (requestsBefore v.chal.logs j) r).trace
        ((simExtChallenger Psim Q).oracleAfter H v.chal.coins (requestsBefore v.chal.logs j)) =
        (Psim.prog r (v.chal.coins ⟨_, hQ⟩)).trace
          ((simExtChallenger Psim Q).oracleAfter H v.chal.coins
            (requestsBefore v.chal.logs j)) := by
      erw [progAfter_simExtChallenger Psim Q H v.chal.coins _ r hQ, OracleProg.trace_bind]
      simp
    have hQ' : (requestsBefore v.chal.logs j).length < (simExtChallenger Psim Q).Q := hQ
    rw [if_pos hQ', dif_pos (htr ▸ hi)]
    simp only [htr]
  have hmem : (v.chal.queries j ⟨i, hq⟩).1 ∈ (if (v.chal.logs j).isSome ∧
      (requestsBefore v.chal.logs j).length < Q
      then List.ofFn fun i : Fin (simExtChallenger Psim Q).q => (v.chal.queries j i).1
      else []) := by
    rw [if_pos ⟨by simp [hr], hQ⟩]
    exact List.mem_ofFn.2 ⟨⟨i, hq⟩, rfl⟩
  rw [← hent]
  exact List.mem_flatMap.2 ⟨j, List.mem_finRange j, hmem⟩

/-- **The final answer read from the base oracle's answer is the final oracle's answer.** -/
theorem finalAnswer_eq (H : Bits m → XOut k e) (v : RegisterOf A Psim Q) (x : Bits m) :
    finalAnswer A Psim Q v x (outEquiv k e (H x)) =
      outEquiv k e (H.reprogram (finalAss A Psim Q v) x) := by
  rw [finalAnswer, assBytes, lastAssign_map, reprogram_apply_eq_lastAssign]
  cases lastAssign (finalAss A Psim Q v) x <;> rfl

/-- **The final answers at encoded queries are the oracle on the query alphabet read off the final
oracle** (`encOracle`). -/
theorem finalAnswer_encOracle {Qy : Type} (enc : Qy → Bits m) (H : Bits m → XOut k e)
    (v : RegisterOf A Psim Q) :
    (fun q => finalAnswer A Psim Q v (enc q) (outEquiv k e (H (enc q)))) =
      encOracle enc (H.reprogram (finalAss A Psim Q v)) :=
  funext fun q => finalAnswer_eq A Psim Q H v (enc q)

end Run

/-! ### The extraction queries -/

variable {Qy : Type}

/-- **The extraction queries** of a verifier with the query program `prog` on the alphabet `Qy`
encoded by `enc`: its queries under the final oracle, then the simulator's query inputs. Only the
query program enters, so the expansion carries no hypothesis of the verifier's acceptance. -/
noncomputable def extractionProgFor (enc : Qy → Bits m)
    (prog : X → Pf → GordieHowe.OracleProg Qy (Out k e) Unit) (v : RegisterOf A Psim Q) :
    GordieHowe.OracleProg (Bits m) (Out k e) (List (Out k e)) :=
  (OracleProg.translate enc (fun q y => finalAnswer A Psim Q v (enc q) y)
      (prog (advOut A Psim Q v).stmt (advOut A Psim Q v).proof)).bind fun _ =>
    OracleProg.queryAll (simQueryInputs A Psim Q v)

/-- **The expansion for extraction**: `extractionProgFor`, padded with `pad`. -/
noncomputable def simExtractionExpansionFor (enc : Qy → Bits m) (pad : Bits m)
    (prog : X → Pf → GordieHowe.OracleProg Qy (Out k e) Unit) :
    Expansion (Bits m) (Out k e) (RegisterOf A Psim Q) :=
  OracleProg.toExpansion (extractionProgFor A Psim Q enc prog) pad

/-- **The extraction queries** of the query program `prog`: its queries under the final oracle
read through `encOracle`, encoded, then the simulator's queries read from the registers. -/
theorem trace_extractionProgFor (enc : Qy → Bits m)
    (prog : X → Pf → GordieHowe.OracleProg Qy (Out k e) Unit)
    (H : Bits m → XOut k e) (v : RegisterOf A Psim Q) :
    (extractionProgFor A Psim Q enc prog v).trace (fun a => outEquiv k e (H a)) =
      ((prog (advOut A Psim Q v).stmt (advOut A Psim Q v).proof).trace
        (encOracle enc (H.reprogram (finalAss A Psim Q v)))).map enc ++
      simQueryInputs A Psim Q v := by
  rw [extractionProgFor, OracleProg.trace_bind, OracleProg.trace_translate,
    OracleProg.trace_queryAll, finalAnswer_encOracle]

/-! ### The control of the extraction

The extraction queries read only the adversary's output and the challenger's registers (the
control), so they are named here on the control at a number of slots: an expansion on the control
whose comap along `ctrlOf` is `simExtractionExpansionFor` (`comapIn_ctrlExpansionAtFor`). -/

section Control

/-- **The control of the extraction at `slots` slots** with outputs in `Cl`: the adversary's
output and the challenger's registers. -/
abbrev CtrlAtFor (Cl : Type) {R : Type} [Fintype R] [DecidableEq R]
    (Psim : NARG.Simulator (Bits m) (XOut k e) X' R SC) (Q slots : ℕ) : Type :=
  Cl × ChallengerRegs (Bits m) (XOut k e) X' slots (simExtChallenger Psim Q).q
    (simExtChallenger Psim Q).Coins

/-- **The control read from the composed registers**: the adversary's output and the challenger's
registers. -/
def ctrlOfAt (v : RegisterOf A Psim Q) : CtrlAtFor (Claim X Pf) Psim Q A.slots :=
  (advOut A Psim Q v, v.chal)

/-- The final answer at `q` from the base answer `y`, read from the challenger's registers of
`slots` slots (`finalAnswer`): the last assignment at `q` of the simulator's replies
(`Challenger.regStateOf`). -/
def finalAnswerAt (slots : ℕ) (ch : ChallengerRegs (Bits m) (XOut k e) X' slots
    (simExtChallenger Psim Q).q (simExtChallenger Psim Q).Coins) (q : Bits m) (y : Out k e) :
    Out k e :=
  (lastAssign ((Challenger.regStateOf Q (simExtRespond Psim Q) ch.coins ch.logs
    (fun j => List.ofFn (n := Psim.q) fun i => (ch.queries j i).2) slots).assignments.map
      (Assignment.mapOutput (outEquiv k e))) q).getD y

/-- The simulator's query inputs read from the challenger's registers of `slots` slots
(`simQueryInputs`). -/
def simQueryInputsAt (slots : ℕ) (ch : ChallengerRegs (Bits m) (XOut k e) X' slots
    (simExtChallenger Psim Q).q (simExtChallenger Psim Q).Coins) : List (Bits m) :=
  (List.finRange slots).flatMap fun j =>
    if (ch.logs j).isSome ∧ (requestsBefore ch.logs j).length < Q then
      List.ofFn fun i : Fin Psim.q => (ch.queries j i).1
    else []

/-- **The final answer read from the control of the composed registers is the final answer**
(`finalAnswer`). -/
theorem finalAnswerAt_ctrlOfAt (v : RegisterOf A Psim Q) (q : Bits m) (y : Out k e) :
    finalAnswerAt Psim Q A.slots (ctrlOfAt A Psim Q v).2 q y = finalAnswer A Psim Q v q y := by
  rw [finalAnswerAt, finalAnswer, assBytes, finalAss, KindAlg.postAss_eq_regStateOf]
  rfl

/-- **The extraction queries of a control at `slots` slots** of a verifier with the query program
`prog` on the alphabet `Qy` encoded by `enc` (`extractionProgFor`). -/
def extractionProgAtFor (enc : Qy → Bits m)
    (prog : X → Pf → GordieHowe.OracleProg Qy (Out k e) Unit) (slots : ℕ)
    (c : CtrlAtFor (Claim X Pf) Psim Q slots) :
    GordieHowe.OracleProg (Bits m) (Out k e) (List (Out k e)) :=
  (OracleProg.translate enc (fun q y => finalAnswerAt Psim Q slots c.2 (enc q) y)
      (prog c.1.stmt c.1.proof)).bind fun _ =>
    OracleProg.queryAll (simQueryInputsAt Psim Q slots c.2)

/-- **The expansion for extraction on a control at `slots` slots** (`simExtractionExpansionFor`):
`extractionProgAtFor`, padded with `pad`. -/
def ctrlExpansionAtFor (enc : Qy → Bits m) (pad : Bits m)
    (prog : X → Pf → GordieHowe.OracleProg Qy (Out k e) Unit) (slots : ℕ) :
    Expansion (Bits m) (Out k e) (CtrlAtFor (Claim X Pf) Psim Q slots) :=
  OracleProg.toExpansion (extractionProgAtFor Psim Q enc prog slots) pad

/-- **The expansion for extraction reads the control only**: its comap along `ctrlOfAt` is
`simExtractionExpansionFor`. -/
theorem comapIn_ctrlExpansionAtFor (enc : Qy → Bits m) (pad : Bits m)
    (prog : X → Pf → GordieHowe.OracleProg Qy (Out k e) Unit) :
    (ctrlExpansionAtFor Psim Q enc pad prog A.slots).comapIn (ctrlOfAt A Psim Q) =
      simExtractionExpansionFor A Psim Q enc pad prog := by
  simp only [Expansion.comapIn, ctrlExpansionAtFor, simExtractionExpansionFor,
    OracleProg.toExpansion, extractionProgAtFor, extractionProgFor, finalAnswerAt_ctrlOfAt]
  rfl

end Control

end GordieHowe.NARG.QROM

/-! ### The game against a claim check -/

namespace GordieHowe.NARG

open GordieHowe.QROM Quantum GordieHowe.NARG.QROM
open scoped NNReal ENNReal

variable {m k e : ℕ} {Qy X X' : Type} [Fintype X'] [DecidableEq X'] {SC : Type} [Fintype SC]
  [DecidableEq SC] {R Pf : Type} [Fintype R] [DecidableEq R]

section Registers

variable {ksA : KindShape (Bits m) (XOut k e) X' R}
  (cv : ClaimCheck Qy (Out k e) X Pf) (enc : Qy → Bits m) (A : KindAlg ksA (Claim X Pf))
  (Psim : NARG.Simulator (Bits m) (XOut k e) X' R SC) (Q : ℕ)

/-- **The adversary wins the game of simulation soundness** against the claim check `cv` with the
encoding `enc`: a statement no proof query was, read through `fx`, with a proof `cv` accepts under
the final oracle read on the query alphabet (`encOracle`). -/
def ClaimCheck.Wins (fx : X' → X) (H : Bits m → XOut k e) (v : RegisterOf A Psim Q) : Prop :=
  (∀ x' ∈ queried A Psim Q v, fx x' ≠ (advOut A Psim Q v).stmt) ∧
    cv.accepts (encOracle enc (H.reprogram (finalAss A Psim Q v)))
      (advOut A Psim Q v).stmt (advOut A Psim Q v).proof

end Registers

/-! ### The game at one adversary -/

namespace QROM

variable {shA : AlgShape (Bits m) (XOut k e) X' R} (A : AdaptiveIAlg shA (Claim X Pf))
  (Psim : NARG.Simulator (Bits m) (XOut k e) X' R SC) (Q : ℕ)

/-- The composed registers of `A` with the simulation challenger. -/
abbrev Reg := RegisterOf A.toTPKindAlg Psim Q

/-- **The statement is fresh** on the composed registers: no proof query, read through `fx`, is
the adversary's statement. -/
def Fresh (fx : X' → X) (v : Reg A Psim Q) : Prop :=
  ∀ x' ∈ queried A.toTPKindAlg Psim Q v, fx x' ≠ (advOut A.toTPKindAlg Psim Q v).stmt

/-- **The per-branch query count of the composed algorithm.** -/
abbrev branchQueries : ℕ := A.width * A.budget + Q * Psim.q + A.width * A.post

/-- An auxiliary-input average of bounds `x a ≤ y a + c` is a bound `∑ x ≤ ∑ y + c`. -/
theorem SimExtractionAdversary.tsum_le_tsum_add {tq Q : ℕ}
    (𝒜 : SimExtractionAdversaryOf m k e X R Pf X' tq Q)
    {x y : 𝒜.Aux → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ a, x a ≤ y a + c) :
    ∑' a, 𝒜.aux a * x a ≤ ∑' a, 𝒜.aux a * y a + c := by
  calc ∑' a, 𝒜.aux a * x a ≤ ∑' a, (𝒜.aux a * y a + 𝒜.aux a * c) :=
        ENNReal.tsum_le_tsum fun a => by rw [← mul_add]; gcongr; exact h a
    _ = ∑' a, 𝒜.aux a * y a + c := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end QROM

variable {shA : AlgShape (Bits m) (XOut k e) X' R}
  (cv : ClaimCheck Qy (Out k e) X Pf) (enc : Qy → Bits m) (pad : Bits m)
  (A : AdaptiveIAlg shA (Claim X Pf))
  (Psim : NARG.Simulator (Bits m) (XOut k e) X' R SC) (Q kq : ℕ)

/-- **The simulated adversary of the extractor** against the claim check `cv` with the encoding
`enc` and the pad point `pad`: the composed algorithm of the trace-preserving form of `A` with the
simulation challenger, as a coherent pure algorithm (`Alg.toQueryAlgCoh`) outputting its classical
registers, followed by the extraction queries of `cv`'s query program (`simExtractionExpansionFor`).

Running time: `A` with the simulation challenger (each of its at most `Q` answered proof queries
one run of the simulator program, `Psim.q` queries), in pure serial form, then `kq + Q · Psim.q`
extraction queries computed from the measured registers by `cv`'s query program and `enc`;
polynomial when `A`, `Psim`, `enc` and that program are. This running time is argued here, not
proved in Lean. -/
noncomputable abbrev ClaimCheck.extAdv :
    Adv (Bits m) (XOut k e) (Out k e) (QROM.Reg A Psim Q)
      (kq + Q * Psim.q)
      ((A.toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).depth + (kq + Q * Psim.q)) :=
  expandAdv (outEquiv k e) (simExtractionExpansionFor A.toTPKindAlg Psim Q enc pad cv.prog)
    (kq + Q * Psim.q)
    ((A.toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).toQueryAlgCoh.mapOut
      (·.getD (A.toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).defaultOut))

/-- The per-branch query count of the simulated adversary against `cv`:
`branchQueries + kq + Q · q`. -/
noncomputable def ClaimCheck.extAdvQueryCount :
    QueryCount (outEquiv k e) (cv.extAdv enc pad A Psim Q kq)
      (QROM.branchQueries A Psim Q + (kq + Q * Psim.q)) :=
  QueryCount.expandAdv (kq + Q * Psim.q) (outEquiv k e)
    (simExtractionExpansionFor A.toTPKindAlg Psim Q enc pad cv.prog)
    (AdaptiveIAlg.tpQueryCount (outEquiv k e) A (simExtChallenger Psim Q) id _)

variable (fx : X' → X)

/-- **The probability that `A` wins Prove against the claim check `cv` and the query-free test
`ok` accepts.** -/
noncomputable def ClaimCheck.winTestProb (ok : A.W → Prop) : ℝ≥0∞ :=
  ((A.toKindAlg.composeBothOut (simExtChallenger Psim Q) id).realLaw (outEquiv k e)).toOuterMeasure
    {p | ∃ v, p.out = some v ∧
      cv.Wins enc A.toTPKindAlg Psim Q fx ((outEquiv k e).symm ∘ p.oracle) v ∧
      ok (advWorkspace A.toTPKindAlg Psim Q v).1}

/-- **The probability that the extraction event `ex` holds at `A`'s statement and the measured
database, the statement is fresh and the test `ok` accepts**, in one simulated run of
`cv.extAdv`. -/
noncomputable def ClaimCheck.extractFreshTestProb (ex : X → DB (Bits m) (Out k e) → Prop)
    (ok : A.W → Prop) : ℝ≥0∞ :=
  simProb (outEquiv k e) (cv.extAdv enc pad A Psim Q kq) fun c D =>
    ex (advOut A.toTPKindAlg Psim Q c).stmt D ∧
      QROM.Fresh A Psim Q fx c ∧ ok (advWorkspace A.toTPKindAlg Psim Q c).1

/-- **The probability that `𝒜` wins Prove against `cv` and the test `ok` accepts**, averaged over
its auxiliary input. -/
noncomputable def ClaimCheck.acceptsTest {tq Q : ℕ}
    (𝒜 : SimExtractionAdversaryOf m k e X R Pf X' tq Q)
    (Psim : NARG.Simulator (Bits m) (XOut k e) X' R SC)
    (fx : X' → X) (ok : (a : 𝒜.Aux) → (𝒜.alg a).W → Prop) : ℝ≥0∞ :=
  ∑' a, 𝒜.aux a * cv.winTestProb enc (𝒜.alg a) Psim Q fx (ok a)

/-- **The probability that the extraction event `ex` holds at `𝒜`'s statement, the statement is
fresh and the test `ok` accepts**, in the simulated run against `cv`, averaged over its auxiliary
input. -/
noncomputable def ClaimCheck.extractsFreshTest {tq Q : ℕ}
    (𝒜 : SimExtractionAdversaryOf m k e X R Pf X' tq Q)
    (Psim : NARG.Simulator (Bits m) (XOut k e) X' R SC)
    (kq : ℕ) (fx : X' → X) (ex : X → DB (Bits m) (Out k e) → Prop)
    (ok : (a : 𝒜.Aux) → (𝒜.alg a).W → Prop) : ℝ≥0∞ :=
  ∑' a, 𝒜.aux a * cv.extractFreshTestProb enc pad (𝒜.alg a) Psim Q kq fx ex (ok a)

end GordieHowe.NARG

/-! ### The notion -/

namespace GordieHowe.NARG.QROM

open GordieHowe.QROM Quantum
open scoped NNReal ENNReal

variable {m k e : ℕ} {Qy X R Pf SC : Type} [Fintype R] [DecidableEq R] [Fintype SC]
  [DecidableEq SC] (cv : ClaimCheck Qy (Out k e) X Pf) (enc : Qy → Bits m) (pad : Bits m)

/-- **Straight-line simulation-sound extractability with freshness, for query-free tests, at a
fixed extraction run and an extraction event**: for every finite type of queried statements read
through `fx`, every query-bounded adversary with at most `tq` queries whose first `Q` proof queries
are answered by `Sim`, and every query-free test `ok`, the probability that it outputs a fresh
statement with a proof `cv` accepts under the final oracle and the test accepts is at most the
probability that, in the extraction run `cv.extAdv enc pad`, the event `ex` holds at the statement
and the measured database, the statement is fresh and the test accepts, plus `ε tq Q`. At the event
`ExtractsAt rel ext` (the extractor returns a witness) this is the specialization of Unruh's weak
simulation-sound extractability (Unruh 2017, ePrint 2017/398, Definition 14, p. 21, eq. (6))
stated as `SimulationSoundExtractableFresh`; at other events it is not Unruh's notion. -/
def SimulationSoundExtractableFreshFor (ex : X → DB (Bits m) (Out k e) → Prop) (kq : ℕ)
    (Sim : NARG.Simulator (Bits m) (XOut k e) X R SC) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (X' : Type) [Fintype X'] [DecidableEq X'] (fx : X' → X) (tq Q : ℕ)
    (𝒜 : QueryBoundedAdversary (Bits m) (XOut k e) X' R (Claim X Pf) tq)
    (ok : (a : (SimExtractionAdversaryOf.ofQB Q 𝒜).Aux) →
      ((SimExtractionAdversaryOf.ofQB Q 𝒜).alg a).W → Prop),
    cv.acceptsTest enc (SimExtractionAdversaryOf.ofQB Q 𝒜) (Sim.comap fx) fx ok ≤
      cv.extractsFreshTest enc pad (SimExtractionAdversaryOf.ofQB Q 𝒜) (Sim.comap fx) kq fx ex ok +
        ε tq Q

/-- **Simulation-sound extractability with freshness over the game's adversaries, at an
extraction event** (proof-internal): as `SimulationSoundExtractableFreshFor`, for every adversary
of the simulation-extraction game, whose steps need not be channels. -/
def SimulationSoundExtractableFreshGameFor (ex : X → DB (Bits m) (Out k e) → Prop) (kq : ℕ)
    (Sim : NARG.Simulator (Bits m) (XOut k e) X R SC) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (X' : Type) [Fintype X'] [DecidableEq X'] (fx : X' → X) (tq Q : ℕ)
    (𝒜 : SimExtractionAdversaryOf m k e X R Pf X' tq Q)
    (ok : (a : 𝒜.Aux) → (𝒜.alg a).W → Prop),
    cv.acceptsTest enc 𝒜 (Sim.comap fx) fx ok ≤
      cv.extractsFreshTest enc pad 𝒜 (Sim.comap fx) kq fx ex ok + ε tq Q

variable {cv enc pad} in
/-- The notion over the game's adversaries gives the notion over the query-bounded adversaries. -/
theorem SimulationSoundExtractableFreshGameFor.queryBounded
    {ex : X → DB (Bits m) (Out k e) → Prop} {kq : ℕ}
    {Sim : NARG.Simulator (Bits m) (XOut k e) X R SC} {ε : ℕ → ℕ → ℝ≥0∞}
    (h : SimulationSoundExtractableFreshGameFor cv enc pad ex kq Sim ε) :
    SimulationSoundExtractableFreshFor cv enc pad ex kq Sim ε := fun X' _ _ fx tq Q 𝒜 ok =>
  h X' fx tq Q (SimExtractionAdversaryOf.ofQB Q 𝒜) ok

/-- **Straight-line simulation-sound extractability with freshness, for query-free tests, at a
fixed extraction run** (Unruh 2017, ePrint 2017/398, Definition 14, p. 21, eq. (6), weak variant,
`d = 1`, `p = 1`; the extractor is online in the sense of DFMS22 Definition 3.1, p. 10): the
extraction run is the adversary with the simulation challenger in coherent pure form, then `cv`'s
queries under the final oracle (encoded by `enc`), the simulator's query inputs, and padding at
`pad`; the database extractor `ext` (CMS19's compressed oracle) runs on the statement and the
measured database. For every finite type of queried statements read through `fx`, every
query-bounded adversary with at most `tq` queries whose first `Q` proof queries are answered by
`Sim`, and every query-free test `ok`, the probability that it outputs a fresh statement with a
proof `cv` accepts under the final oracle and the test accepts is at most the probability that
`ext` returns a witness for the statement, the statement is fresh and the test accepts, plus
`ε tq Q`.

Compared with Unruh's definition, the extractor is fixed (the run above) instead of quantified
over, the residual-state test makes no oracle query, and the extraction event also requires
freshness. The notion covers arguments whose extractor is a database extractor of the compressed
oracle (Fiat–Shamir/BCS-style arguments with a reprogramming simulator); it does not cover
rewinding extractors. -/
def SimulationSoundExtractableFresh {Wit : Type} (rel : Set (X × Wit))
    (ext : X → DB (Bits m) (Out k e) → Multiset Wit) (kq : ℕ)
    (Sim : NARG.Simulator (Bits m) (XOut k e) X R SC) (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  SimulationSoundExtractableFreshFor cv enc pad (ExtractsAt rel ext) kq Sim ε

end GordieHowe.NARG.QROM
