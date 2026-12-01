-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.SimExtractTest
public import GordieHowe.SPBCS.SimExtractTest
public import GordieHowe.SPBCS.Extraction.CohTest

@[expose] public section

/-!
# Simulation-sound extractability of the spBCS compiler, in Unruh's form

The step on Unruh's Extract of the implication from `def:bcs-se` to Unruh's Definition 14 (the
paper's Section 6.1.2), for the coherent database extractor of the spBCS compiler (`extAdv`)
and trace-preserving adversaries, from the model-independent density-matrix argument
(`GordieHowe/SPBCS/Extraction/CohTest.lean`).

- `extractQFTestProbAt`: Unruh's Extract with a query-free test at `extAdv`;
  `extractQFTestProbAt_eq_simProb`: the per-event equality with the run of `A^Π`;
  `extractsFreshQFTest_eq`: averaged, at the fresh extraction event.
- `simulation_sound_extractability_query_free_unruh` (paper `thm:bcs-se`(1)): for every
  query-bounded adversary and every query-free test, Unruh's Prove and Unruh's Extract with the test
  (`SimulationSoundExtractableQueryFreeUnruh`).
-/

/-! ### The challenger's registers

`ChalRegs`: the challenger's registers of the composition of an adversary with the simulation
challenger.
-/

section

open Finset Matrix
open scoped BigOperators Kronecker

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM QROM.ExpandAdv
open scoped NNReal ENNReal ComplexOrder

variable {k kN kS L e : ℕ}

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t} {X : Type}
  {M : SPBCS Mg P X k kN kS L e} {B : ℕ} [∀ j i, Fintype ((M.comp j).MessageWrite i)]
  {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x) {X' : Type} [Fintype X']
  [DecidableEq X'] {SC : Type} [Fintype SC] [DecidableEq SC]

variable {R Pf : Type} [Fintype R] [DecidableEq R]
  {shA : AlgShape (Bits (queryBits k kN kS L)) (XOut k e) X' R} (A : AdaptiveIAlg shA (Claim X Pf))
  (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R SC) (Q kq : ℕ)

/-- The challenger's registers of the composition of `A` with the simulation challenger. -/
abbrev ChalRegs : Type :=
  ChallengerRegs (Bits (queryBits k kN kS L)) (XOut k e) X' A.slots (simExtChallenger Psim Q).q
    (simExtChallenger Psim Q).Coins

end
end GordieHowe.SPBCS

end

open Finset Matrix
open scoped BigOperators Kronecker

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM QROM.ExpandAdv
open scoped NNReal ENNReal ComplexOrder

variable {ι : Type} {t : SPTerm ι} {Mg : Merges t} {k kN kS L e : ℕ} {n : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (n j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)] {X : Type}

section

variable {M : SPBCS Mg P X k kN kS L e} {B : ℕ} [∀ j i, Fintype ((M.comp j).MessageWrite i)]
  {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x) {X' : Type} [Fintype X']
  [DecidableEq X'] {SC : Type} [Fintype SC] [DecidableEq SC]

variable {R Pf : Type} [Fintype R] [DecidableEq R] (cv : ClaimCheck k kN kS L e X Pf)
  {shA : AlgShape (Bits (queryBits k kN kS L)) (XOut k e) X' R} (A : AdaptiveIAlg shA (Claim X Pf))
  (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R SC) (Q kq : ℕ)

/-- The basis of the simulated run of the coherent database extractor. -/
abbrev ExtBasis : Type :=
  SimRegister (cv.extAdv A Psim Q kq).W (Fin (k + e)) (Fin 8) (queryBits k kN kS L)
    ((A.toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).depth + (kq + Q * Psim.q))

/-- **The composed registers read from a basis state of the extractor's run** (the classical output
of the run, `extAdv`). -/
noncomputable abbrev extOut (b : ExtBasis cv A Psim Q kq) : SPBCS.Reg A Psim Q :=
  ((cv.extAdv A Psim Q kq).out b.1.1).out

/-- **The query-free test on the registers of the coherent extractor's run**: the test's channel on
the adversary's registers (`AdaptiveIAlg.testOnComposed`), the identity on the challenger's
registers, the extractor's registers, the database and the ancilla of the purification. -/
noncomputable def testOnExtract (T : A.QFTest) :
    KrausMap T.R (ExtBasis cv A Psim Q kq) (ExtBasis cv A Psim Q kq) :=
  testFull (outEquiv k e) (simExtractionExpansionFor A.toTPKindAlg Psim Q cv.prog)
    (kq + Q * Psim.q) (A.toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id)
    (·.getD (A.toTPKindAlg.composeBothOut (simExtChallenger Psim Q) id).defaultOut)
    (AdaptiveIAlg.testOnComposed T (simExtChallenger Psim Q))

open Classical in
/-- **Unruh's Extract with a query-free test, at the coherent database extractor** (Unruh 2017,
ePrint 2017/398, Definition 14, p. 21, eq. (6), left-hand side, for a test without oracle queries):
the coherent database extractor runs on `A` (`extAdv`); the adversary's output `o` is measured; the
test's channel acts on the adversary's registers of the unmeasured run; then all registers are
measured, and the event `F` of `o`, the challenger's registers and the database holds and the test
accepts on the adversary's workspace. -/
noncomputable def extractQFTestProbAt (T : A.QFTest)
    (F : Claim X Pf → SPBCS.ChalRegs A Psim Q → DB (Bits (queryBits k kN kS L)) (Out k e) → Prop) :
    ℝ≥0∞ :=
  ∑ o ∈ AdaptiveIAlg.outputs A, ∑ b : ExtBasis cv A Psim Q kq, Set.indicator
    {b | F o (extOut cv A Psim Q kq b).chal (slotsDB (outEquiv k e) b.2) ∧
      T.ok (SPBCS.advWorkspace A.toTPKindAlg Psim Q (extOut cv A Psim Q kq b)).1}
    (fun b => ENNReal.ofReal ((testOnExtract cv A Psim Q kq T
      (cutTo {b | SPBCS.advOut A.toTPKindAlg Psim Q (extOut cv A Psim Q kq b) = o}
        (pureMat (simState (outEquiv k e) (cv.extAdv A Psim Q kq))))) b b).re) b

variable {A} in
/-- **The extraction queries of `A^Π` at copy value `c`** are those of `A` when the output of `c`
is `A`'s output: the expansion reads only the output and the challenger's registers. -/
theorem extractionProg_withTest (T : A.QFTest) (u : SPBCS.Reg A Psim Q) (c : A.W)
    (h : A.out c = SPBCS.advOut A.toTPKindAlg Psim Q u) :
    extractionProgFor (A.withTest T.toQTest).toTPKindAlg Psim Q cv.prog
        ((AdaptiveIAlg.cwCopy T (simExtChallenger Psim Q)).symm (u, c)) =
      extractionProgFor A.toTPKindAlg Psim Q cv.prog u := by
  have hadv : SPBCS.advOut (A.withTest T.toQTest).toTPKindAlg Psim Q
      ((AdaptiveIAlg.cwCopy T (simExtChallenger Psim Q)).symm (u, c)) =
      SPBCS.advOut A.toTPKindAlg Psim Q u := h
  unfold extractionProgFor NARG.QROM.extractionProgFor
  rw [hadv]
  congr 2

variable {A} in
theorem extractionProg_withTest_congr (T : A.QFTest) {u u' : SPBCS.Reg A Psim Q} (c : A.W)
    (h : u.chal = u'.chal) :
    extractionProgFor (A.withTest T.toQTest).toTPKindAlg Psim Q cv.prog
        ((AdaptiveIAlg.cwCopy T (simExtChallenger Psim Q)).symm (u, c)) =
      extractionProgFor (A.withTest T.toQTest).toTPKindAlg Psim Q cv.prog
        ((AdaptiveIAlg.cwCopy T (simExtChallenger Psim Q)).symm (u', c)) := by
  obtain ⟨adv, chal⟩ := u
  obtain ⟨adv', chal'⟩ := u'
  change chal = chal' at h
  subst h
  rfl

/-- **Test absorption in Extract** (at the coherent database extractor): for a trace-preserving
adversary, every query-free test and every event `F` of the measured output, the challenger's
registers and the database, the probability of Unruh's Extract with the test (`extractQFTestProbAt`:
the coherent extractor on `A`, the output measured, then the test's channel on the unmeasured
registers) is the probability of the event in the coherent extractor's run on the adversary followed
by the test (`A^Π`), with the test's outcome read from the workspace of `A^Π`. -/
theorem extractQFTestProbAt_eq_simProb (hA : A.TracePreserving) (T : A.QFTest)
    (F : Claim X Pf → SPBCS.ChalRegs A Psim Q → DB (Bits (queryBits k kN kS L)) (Out k e) → Prop) :
    extractQFTestProbAt cv A Psim Q kq T F =
      simProb (outEquiv k e) (cv.extAdv (A.withTest T.toQTest) Psim Q kq) fun c D =>
        F (SPBCS.advOut _ Psim Q c) c.chal D ∧ T.ok (SPBCS.advWorkspace _ Psim Q c).1.1 := by
  set C := simExtChallenger Psim Q
  set 𝒜 := A.toTPKindAlg.composeBothOut C id
  set 𝒜' := (A.withTest T.toQTest).toTPKindAlg.composeBothOut C id
  have h𝒜 : 𝒜.TracePreserving :=
    (AdaptiveIAlg.stepsTP_toTPKindAlg A).tracePreserving_composeBothOut C id
  have h𝒜' : 𝒜'.TracePreserving :=
    (AdaptiveIAlg.stepsTP_toTPKindAlg _).tracePreserving_composeBothOut C id
  -- Unruh's game
  have hL := sum_testFull_eq (outEquiv k e) (outEquiv k e)
    (simExtractionExpansionFor A.toTPKindAlg Psim Q cv.prog) (kq + Q * Psim.q) 𝒜
    (·.getD 𝒜.defaultOut) h𝒜 (AdaptiveIAlg.testOnComposed T C) (AdaptiveIAlg.outputs A)
    (fun o => {x | SPBCS.advOut A.toTPKindAlg Psim Q (cohOut 𝒜 (·.getD 𝒜.defaultOut) x.1.1.1) = o})
    (fun o x => @ite _ (F o (cohOut 𝒜 (·.getD 𝒜.defaultOut) x.1.1.1).chal
        (slotsDB (outEquiv k e) x.2) ∧
      T.ok (SPBCS.advWorkspace A.toTPKindAlg Psim Q (cohOut 𝒜 (·.getD 𝒜.defaultOut) x.1.1.1)).1)
      (Classical.dec _) 1 0)
  refine (Finset.sum_congr rfl fun o _ => Finset.sum_congr rfl fun b _ => ?_).trans
    (hL.trans ?_)
  · simp only [Set.indicator, Set.mem_ofPred_eq]
    split_ifs with h1 h2 h2
    · rw [one_mul]
      rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rw [zero_mul]
  -- the run of `A^Π`
  symm
  rw [simProb_expandCoh_eq (outEquiv k e)
    (simExtractionExpansionFor (A.withTest T.toQTest).toTPKindAlg Psim Q cv.prog) (kq + Q * Psim.q)
    𝒜' h𝒜' (·.getD 𝒜'.defaultOut)]
  refine (sum_densityRun_testFold (outEquiv k e) (outEquiv k e)
    (simExtractionExpansionFor A.toTPKindAlg Psim Q cv.prog)
    (simExtractionExpansionFor (A.withTest T.toQTest).toTPKindAlg Psim Q cv.prog) (kq + Q * Psim.q)
    𝒜 𝒜' (AdaptiveIAlg.testFold C T hA) (fun v => (some (𝒜.out v)).getD 𝒜.defaultOut)
    (fun v => (some (𝒜'.out v)).getD 𝒜'.defaultOut) (fun v c hl => ?_) (fun c v v' hv => ?_)
    (fun v D => @ite _ (F (SPBCS.advOut _ Psim Q ((some (𝒜'.out v)).getD 𝒜'.defaultOut))
        ((some (𝒜'.out v)).getD 𝒜'.defaultOut).chal D ∧
      T.ok (SPBCS.advWorkspace _ Psim Q ((some (𝒜'.out v)).getD 𝒜'.defaultOut)).1.1)
      (Classical.dec _) 1 0)).trans ?_
  · show (extractionProgFor A.toTPKindAlg Psim Q cv.prog v.1).next (SPBCS.padQuery (kS := kS)) =
      (extractionProgFor (A.withTest T.toQTest).toTPKindAlg Psim Q cv.prog
        ((AdaptiveIAlg.cwCopy T C).symm (v.1, c))).next (SPBCS.padQuery (kS := kS))
    rw [extractionProg_withTest cv Psim Q T v.1 c (by
      rw [← hl]
      exact A.out_outRep _)]
  · show (extractionProgFor (A.withTest T.toQTest).toTPKindAlg Psim Q cv.prog
        ((AdaptiveIAlg.cwCopy T C).symm (v.1, c))).next (SPBCS.padQuery (kS := kS)) =
      (extractionProgFor (A.withTest T.toQTest).toTPKindAlg Psim Q cv.prog
        ((AdaptiveIAlg.cwCopy T C).symm (v'.1, c))).next (SPBCS.padQuery (kS := kS))
    rw [extractionProg_withTest_congr cv Psim Q T c (congrArg (fun r => r.1.2) hv)]
  · let Fn : Claim X Pf → Set (DReg A.W A.width (Bits (queryBits k kN kS L)) (XOut k e) X'
        R) → ℝ≥0∞ := fun o Sd => ∑ y, (@ite _ (F o y.1.1.1.1.chal
          (slotsDB (outEquiv k e) y.2) ∧ T.ok y.1.1.1.1.adv.workspace.1)
          (Classical.dec _) 1 0) *
        ENNReal.ofReal (((liftKraus (kq + Q * Psim.q)
          (AdaptiveIAlg.testOnComposed T C)).tensorId _)
          (cutTo {y | (A.cntSplit y.1.1.1.1.adv).1 ∈ Sd}
            (densityRun (outEquiv k e) (expKraus (outEquiv k e)
              (simExtractionExpansionFor A.toTPKindAlg Psim Q cv.prog) (kq + Q * Psim.q) 𝒜.step
              fun v => (some (𝒜.out v)).getD 𝒜.defaultOut)
              ((𝒜.init.mat ⊗ₖ Matrix.single (fresh (X := (Bits (queryBits k kN kS L))) (Y := (XOut k e))
                (kq + Q * Psim.q)) (fresh _) (1 : ℂ)).submatrix
                (registerSplit _ 𝒜.V) (registerSplit _ 𝒜.V))
                (𝒜.depth + (kq + Q * Psim.q)))) y y).re
    have h0 : ∀ o, Fn o ∅ = 0 := fun o => by
      refine Finset.sum_eq_zero fun y _ => ?_
      rw [cutTo_eq_zero_of_forall_notMem (S := {y : SimRegister (ExpansionRegister
        (X := (Bits (queryBits k kN kS L))) (Y := (XOut k e)) (kq + Q * Psim.q) 𝒜.V) (Fin (k + e))
        (Fin 8) (queryBits k kN kS L) (𝒜.depth + (kq + Q * Psim.q)) |
        (A.cntSplit y.1.1.1.1.adv).1 ∈ (∅ : Set (DReg A.W A.width (Bits (queryBits k kN kS L)) (XOut k e)
          X' R))}) fun x hx => hx]
      simp [KrausMap.apply]
    refine (Finset.sum_congr rfl fun c _ => ?_).trans
      ((AdaptiveIAlg.sum_repIs (A₀ := A) Fn h0).trans (Finset.sum_congr rfl fun o _ => ?_))
    · rfl
    · rfl

open Classical in
/-- **The fresh variant**: with the statement fresh in the extraction experiment as well (no proof query
of the challenger's registers reads as the measured statement). -/
theorem extractQFTestProbAt_extractsFresh [DecidableEq X] (hA : A.TracePreserving) (T : A.QFTest)
    (fx : X' → X) {Wit : Type} (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit) :
    extractQFTestProbAt cv A Psim Q kq T (fun o u D => M.extractsAt rel E o.stmt D ∧
        ∀ x' ∈ (A.toTPKindAlg.stateAt (simExtChallenger Psim Q) u A.slots).history.map
          HistoryEntry.request, fx x' ≠ o.stmt) =
      cv.extractFreshTestProb M (A.withTest T.toQTest) Psim Q kq fx rel E fun w => T.ok w.1 := by
  rw [extractQFTestProbAt_eq_simProb cv A Psim Q kq hA, ClaimCheck.extractFreshTestProb,
    NARG.ClaimCheck.extractFreshTestProb, simProb, simProb]
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, and_assoc]
  rfl

variable {A Psim Q}

variable {tq : ℕ}

variable (M) in
open Classical in
/-- **Unruh's Extract with a query-free test, with freshness in the extraction experiment, at the
coherent database extractor of the spBCS compiler**, averaged over the auxiliary input (Unruh
2017, Definition 14, p. 21, eq. (6), left-hand side, weak variant, for a test without oracle
queries). -/
noncomputable def extractsFreshQFTest [DecidableEq X] (𝒜 : SimExtractionAdversaryOf k kN kS L e X
    R Pf X' tq Q)
    (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R SC) (kq : ℕ)
    (fx : X' → X) {Wit : Type} (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit)
    (T : 𝒜.QFTest) : ℝ≥0∞ :=
  ∑' a, 𝒜.aux a * extractQFTestProbAt cv (𝒜.alg a) Psim Q kq (T a) fun o u D =>
    M.extractsAt rel E o.stmt D ∧
      ∀ x' ∈ ((𝒜.alg a).toTPKindAlg.stateAt (simExtChallenger Psim Q) u (𝒜.alg a).slots).history.map
        HistoryEntry.request, fx x' ≠ o.stmt

/-- **Test absorption in Extract, averaged, for the spBCS compiler**: for an adversary whose
steps are channels, Unruh's Extract with a query-free test at `extAdv`, with freshness, is the fresh
extraction event of the adversary followed by the test. -/
theorem extractsFreshQFTest_eq [DecidableEq X] (𝒜 : SimExtractionAdversaryOf k kN kS L e X R Pf X'
    tq Q)
    (h𝒜 : ∀ a, (𝒜.alg a).TracePreserving)
    (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R SC) (kq : ℕ)
    (fx : X' → X) {Wit : Type} (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit)
    (T : 𝒜.QFTest) :
    extractsFreshQFTest M cv 𝒜 Psim kq fx rel E T =
      cv.extractsFreshTest M (𝒜.withTest T.toQTest) Psim kq fx rel E T.toQTest.okWithTest := by
  refine tsum_congr fun a => ?_
  rw [extractQFTestProbAt_extractsFresh cv _ Psim Q kq (h𝒜 a)]
  rfl

variable (M) in
/-- **Weak simulation-sound extractability for query-free tests, in Unruh's form, at the claim
check `cv`**: as `SimulationSoundExtractableQueryFreeUnruh`, with acceptance by `cv` and the
coherent database extractor reading `cv`'s queries. -/
def ClaimCheck.SimulationSoundExtractableQueryFreeUnruh [DecidableEq X] {Wit : Type}
    (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit) (kq : ℕ)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X R SC)
    (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  ∀ (X' : Type) [Fintype X'] [DecidableEq X'] (fx : X' → X) (tq Q : ℕ)
    (𝒜 : QueryBoundedAdversary (Bits (queryBits k kN kS L)) (XOut k e) X' R (Claim X Pf) tq)
    (T : (SimExtractionAdversaryOf.ofQB Q 𝒜).QFTest),
    cv.acceptsQFTest (SimExtractionAdversaryOf.ofQB Q 𝒜) (Sim.comap fx) fx T ≤
      extractsFreshQFTest M cv (SimExtractionAdversaryOf.ofQB Q 𝒜) (Sim.comap fx) kq fx rel E T +
        ε tq Q

variable {C : Type} [Fintype C] [DecidableEq (SaltedCoins (FiatShamirSalt kS) C)]

/-- **Simulation-sound extractability for query-free tests, in Unruh's form, against a claim
check refining the spBCS verifier** (`ClaimCheck.SimulationSoundExtractableQueryFreeUnruh`): the
bound of `simulation_sound_extractability_query_free_unruh` with acceptance by `cv`.
Hypotheses: `hcv`, `cv` refines the spBCS verifier on `Qs`; `hkq`, accepting runs of `cv` make at
most `kq` queries; `hA`, the simulator assigns only at the keys of its chain inputs. -/
theorem ClaimCheck.simulation_sound_extractability_query_free_unruh [DecidableEq X] {kq : ℕ}
    {Qs : ∀ x, M.IOPQueries V x} {u : Pf → M.NIProof} (hcv : cv.Refines Qs u)
    (hkq : cv.QueriesAtMost kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X R
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeysOf Sim id) :
    cv.SimulationSoundExtractableQueryFreeUnruh M rel E kq Sim
      (M.simExtractionError kq (maxError ε) Sim.q) :=
  fun X' _ _ fx tq Q 𝒜 Tt => by
    rw [← cv.acceptsQTest_toQTest, extractsFreshQFTest_eq cv _ 𝒜.tracePreserving]
    exact cv.simulation_sound_extractability_game_of hcv hkq hrbr _ _
      (fun _ => M.condInstab_bad_le rel E St hrbr) Sim hA X' fx (tq + 0) Q
      ((SimExtractionAdversaryOf.ofQB Q 𝒜).withTest Tt.toQTest) Tt.toQTest.okWithTest

variable (M B) in
/-- **Weak simulation-sound extractability of the spBCS compiler for query-free tests, in
Unruh's form** (Unruh 2017, Definition 14, p. 21, eq. (6) with `d = 1`, `p = 1`, weak variant, for
residual-state tests without oracle queries, with freshness in both experiments): for every finite type `X'` of queried statements, every query-bounded adversary with
at most `tq` queries of its own and every query-free test of its residual state, the probability of
Unruh's Prove with the test (`acceptsQFTest`) is at most the probability of Unruh's Extract with the
test at the coherent database extractor (`extractsFreshQFTest`), plus `ε tq Q`. -/
abbrev SimulationSoundExtractableQueryFreeUnruh [DecidableEq X] {Wit : Type} (rel : Set (X × Wit))
    (E : CausalExtractor P t X Wit) (kq : ℕ)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B) SC)
    (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  (M.claimCheck Qs).SimulationSoundExtractableQueryFreeUnruh M rel E kq Sim ε

/-- **Simulation-sound extractability of the spBCS compiler for query-free tests, in Unruh's
form** (`SimulationSoundExtractableQueryFreeUnruh`): at the hypotheses of
`simulation_sound_extractability`, for every query-bounded adversary with at most `tq` queries and
`Q` proof queries and every query-free test of its residual state, the probability of
Unruh's Prove with the test is at most the probability of Unruh's Extract with the test at the
coherent database extractor (the extractor runs, the statement is measured, then the test acts on
the unmeasured registers; `dbExtract` returns a witness, the statement is fresh and the test
accepts), plus `simExtractionError kq (max_c ε c) q tq Q` with
`q` the queries of one run of `Sim`. -/
theorem simulation_sound_extractability_query_free_unruh [DecidableEq X] {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B)
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeys B Sim id) :
    M.SimulationSoundExtractableQueryFreeUnruh B Qs rel E kq
      Sim
      (M.simExtractionError kq (maxError ε)
        Sim.q) :=
  ClaimCheck.simulation_sound_extractability_query_free_unruh (M.claimCheck Qs)
    (claimCheck_refines Qs) (QueriesAtMost.claimCheck hkq) hrbr Sim hA

end

end GordieHowe.SPBCS
