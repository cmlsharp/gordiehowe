-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.NARG.Argument
public import GordieHowe.Applications.Ring.KeyFreeMain
public import GordieHowe.Applications.Ring.RingInsider

@[expose] public section

/-!
# The zero-knowledge hop of the key-free route

The zero-knowledge hop of the key-free unforgeability route, generic in the adversary: against the
main challenger `kfMain` (`GordieHowe/Applications/Ring/KeyFreeMain.lean`) with the real
challenger of the prover of a non-interactive argument `Ar`, an adversary passes a classical test
of its output and its requests, run at the final oracle in force, with at most the probability
against the simulated main challenger `kfMainSim` with a simulator `S`, plus `εzk t Q`, for an
argument that is everlasting zero knowledge with `S` at error `εzk` (`Argument.ZeroKnowledge`).
The multi-user requests are absorbed into dummy proof queries outside the relation (L1,
`outLaw_kfMain`, `outLaw_kfMainSim`), so the distinguisher is the adversary absorbed and followed
by the test.

- `kfAbsorbed`, `kfTest`, `kfDist`: the distinguisher at one auxiliary value.
  `outLaw_kfDist_real`, `outLaw_kfDist_sim`: its acceptance at each oracle is the test's against
  `kfMain` and `kfMainSim`. `acceptProb_kfDist`, `acceptProb_kfDist_le_one`.
- `acceptKAt`, `acceptK`: the probability that the test accepts, at one auxiliary value and
  averaged over the auxiliary input, the oracle uniform.
- `acceptKAt_kfMain_le`, `acceptK_kfMain_le` (**the hop**).
-/

namespace GordieHowe

open Quantum Signature
open scoped ENNReal

namespace RingSignature

open GordieHowe.QROM

section Argument

variable {m k e N n t kq : ℕ} {Xb Yb : Type} [DecidableEq Xb] [DecidableEq Yb]
  {TS : Signature.SchemeTypes} {RMsg : Type} [Fintype TS.PK] [DecidableEq TS.PK]
  [Fintype TS.BSig] [DecidableEq TS.BSig]
  [Fintype TS.KeyCoins] [DecidableEq TS.KeyCoins]
  {B : BaseSigner Xb Yb N TS RMsg}
  {Qy X₀ Inp Proof Pf Coins : Type} [Fintype Proof] [DecidableEq Proof] [Fintype Coins]
  [DecidableEq Coins] [Nonempty Coins] {Ar : NARG.QROM.Argument m k e Qy X₀ Inp Proof Pf Coins}
  {Stmt Wit : Type} [Fintype Stmt] [DecidableEq Stmt] [Fintype Wit] [DecidableEq Wit]
  [Inhabited (ProofQuery Stmt Wit)] {stmtX : Stmt → X₀} {fw : Wit → Inp}
  {relH : Set (X₀ × Inp)} {rel : Stmt → Wit → Prop} [DecidableRel rel]
  {Rq O : Type} [Fintype Rq] [DecidableEq Rq]
  {enc : MURequest (SignOracle.none B.core) n ⊕ Rq → ProofQuery Stmt Wit}

variable (A' : QueryBoundedAdversary (Bits m) (XOut k e)
    (MURequest (SignOracle.none B.core) n ⊕ Rq) (MUResponse B.core ⊕ Option Proof) O t)
  (test : O → List (MURequest (SignOracle.none B.core) n ⊕ Rq) →
    OracleProg (Bits m) (XOut k e) Bool)

/-- **The adversary at the auxiliary value `a` with its multi-user requests absorbed** into dummy
proof queries (`SideRelay.dummyRelay` at the replies `keyReplyNone keys`).

Running time: that of `AdaptiveIAlg.absorb` (its paragraph) of `A'`'s algorithm at `a` through
`SideRelay.dummyRelay`. Its query count is its shape's (`AlgShape.absorbS` keeps the width, budget
and post batches). The local computation is argued here, not proved in Lean. -/
abbrev kfAbsorbed (keys : Fin n → B.KeyCoins) (Q : ℕ) (a : A'.Aux) :=
  AdaptiveIAlg.absorb (A'.alg a) (SideRelay.dummyRelay (keyReplyNone B keys) enc Q)

/-- **The test on an absorbed workspace**: `test` at its output and its logged requests. -/
abbrev kfTest (keys : Fin n → B.KeyCoins) (Q : ℕ) (a : A'.Aux)
    (w : (kfAbsorbed A' (enc := enc) keys Q a).W) :
    OracleProg (Bits m) (XOut k e) Bool :=
  test ((A'.alg a).out w.work) (Quantum.requests w.logs)

/-- **The distinguisher of the key-free route's zero-knowledge hop** at the auxiliary value `a`:
the adversary with its multi-user requests absorbed (`kfAbsorbed`), followed by the test
(`kfTest`).

Running time: `A'`'s algorithm at `a` with its multi-user requests absorbed through
`SideRelay.dummyRelay` (`AdaptiveIAlg.absorb`, its paragraph), then the program `test` at its output
and logged requests with at most `kq` queries per branch (`AdaptiveIAlg.thenProg`). The bound `width
· (budget + post) + width · kq` is the result type's. The local computation is argued here, not
proved in Lean. -/
noncomputable def kfDist (henc : Function.Injective enc)
    (htest : ∀ o rs, (test o rs).QueriesLE kq) (keys : Fin n → B.KeyCoins) (Q : ℕ) (a : A'.Aux) :
    QueryBoundedAdversary (Bits m) (XOut k e) (ProofQuery Stmt Wit)
      (Option Proof) Bool
      ((A'.alg a).width * ((A'.alg a).budget + (A'.alg a).post) + (A'.alg a).width * kq) where
  Aux := Unit
  aux := PMF.pure ()
  sh _ := (A'.sh a).absorbS.thenProgS kq
  alg _ := (kfAbsorbed A' (enc := enc) keys Q a).thenProg (kfTest A' test keys Q a) kq
    fun _ => htest _ _
  tracePreserving _ := AdaptiveIAlg.thenProg_tracePreserving (kfAbsorbed A' (enc := enc) keys Q a)
    (kfTest A' test keys Q a) kq (fun _ => htest _ _)
    (AdaptiveIAlg.absorb_tracePreserving (A'.alg a) _ (A'.tracePreserving a))
  withinBudget _ := AdaptiveIAlg.withinBudget_thenProg (kfAbsorbed A' (enc := enc) keys Q a)
    (kfTest A' test keys Q a) kq (fun _ => htest _ _)
    (AdaptiveIAlg.absorb_withinBudget (A'.alg a) _ (fun _ => henc) (A'.withinBudget a))
  queries_le _ := (AdaptiveIAlg.thenProg_queries (kfAbsorbed A' (enc := enc) keys Q a)
    (kfTest A' test keys Q a) kq (fun _ => htest _ _)).le

/-- **The probability that the test accepts at one auxiliary value**: the oracle uniform, the
test run on the output and the requests at the final oracle in force. -/
noncomputable def acceptKAt (C : Challenger (Bits m) (XOut k e)
      (MURequest (SignOracle.none B.core) n ⊕ Rq) (MUResponse B.core ⊕ Option Proof))
    (a : A'.Aux) : ℝ≥0∞ :=
  ∑' H, PMF.uniformOfFintype (Bits m → XOut k e) H *
    (((A'.alg a).toKindAlg.composeBothOut C id).outLaw H).toOuterMeasure
      {o | ∃ v ∈ o, (test ((A'.alg a).out v.adv.workspace.1) (Quantum.requests v.chal.logs)).run
        (H.reprogram ((A'.alg a).toKindAlg.postAss C v.chal)) = true}

/-- **The probability that the test accepts**, averaged over the auxiliary input. -/
noncomputable def acceptK (C : Challenger (Bits m) (XOut k e)
      (MURequest (SignOracle.none B.core) n ⊕ Rq) (MUResponse B.core ⊕ Option Proof)) :
    ℝ≥0∞ :=
  ∑' a, A'.aux a * acceptKAt A' test C a

/-- **The acceptance probability of the distinguisher** is the oracle average of its output law
at `true`. -/
theorem acceptProb_kfDist (henc : Function.Injective enc)
    (htest : ∀ o rs, (test o rs).QueriesLE kq) (keys : Fin n → B.KeyCoins) (Q : ℕ) (a : A'.Aux)
    (C : Challenger (Bits m) (XOut k e) (ProofQuery Stmt Wit)
      (Option Proof)) :
    (kfDist A' test henc htest keys Q a).acceptProb C =
      ∑' H, PMF.uniformOfFintype (Bits m → XOut k e) H *
        (((kfDist A' test henc htest keys Q a).alg ()).compose C).outLaw H (some true) := by
  simp only [QueryBoundedAdversary.acceptProb, kfDist]
  rw [tsum_eq_single () fun u hu => absurd (Subsingleton.elim u ()) hu]
  erw [PMF.pure_apply_self, one_mul]
  rw [Alg.realLaw, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun H => ?_
  congr 1
  rw [PMF.toOuterMeasure_map_apply]
  have : (fun o => (⟨o, Equiv.refl _ ∘ H⟩ :
      Outcome (Option Bool) (Bits m) (XOut k e))) ⁻¹'
      {p | p.out = some true} = {some true} := by
    ext o
    simp
  rw [this, PMF.toOuterMeasure_apply_singleton]

/-- The acceptance probability of the distinguisher is at most `1`. -/
theorem acceptProb_kfDist_le_one (henc : Function.Injective enc)
    (htest : ∀ o rs, (test o rs).QueriesLE kq) (keys : Fin n → B.KeyCoins) (Q : ℕ) (a : A'.Aux)
    (C : Challenger (Bits m) (XOut k e) (ProofQuery Stmt Wit)
      (Option Proof)) :
    (kfDist A' test henc htest keys Q a).acceptProb C ≤ 1 := by
  rw [acceptProb_kfDist]
  calc _ ≤ ∑' H, PMF.uniformOfFintype (Bits m → XOut k e) H * 1 :=
        ENNReal.tsum_le_tsum fun H => mul_le_mul_of_nonneg_left (PMF.coe_le_one _ _) zero_le
    _ = 1 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

/-- **The distinguisher against the real challenger is the test against `kfMain`** at every
oracle (L1, `outLaw_kfMain`). -/
theorem outLaw_kfDist_real (henc : Function.Injective enc)
    (htest : ∀ o rs, (test o rs).QueriesLE kq) (keys : Fin n → B.KeyCoins) (Q : ℕ) (a : A'.Aux)
    (H : Bits m → XOut k e) :
    (((kfDist A' test henc htest keys Q a).alg ()).compose
        (realChallenger rel (Ar.prover.comap stmtX fw) (PMF.uniformOfFintype _) Q)).outLaw H (some true) =
      (((A'.alg a).toKindAlg.composeBothOut (kfMain B rel (Ar.prover.comap stmtX fw) (PMF.uniformOfFintype _) enc keys Q)
          id).outLaw H).toOuterMeasure
        {o | ∃ v ∈ o, (test ((A'.alg a).out v.adv.workspace.1) (Quantum.requests v.chal.logs)).run
          (H.reprogram ((A'.alg a).toKindAlg.postAss
            (kfMain B rel (Ar.prover.comap stmtX fw) (PMF.uniformOfFintype _) enc keys Q) v.chal)) = true} := by
  have h := outLaw_kfMain B rel (Ar.prover.comap stmtX fw) (PMF.uniformOfFintype _) enc henc keys Q
      (A'.alg a) H
    fun adv lg _ _ G => (test ((A'.alg a).out adv.workspace.1) (Quantum.requests lg)).run G = true
  refine Eq.trans ?_ h.symm
  change (((kfAbsorbed A' (enc := enc) keys Q a).thenProg (kfTest A' test keys Q a) kq
    fun _ => htest _ _).compose _).outLaw H (some true) = _
  rw [AdaptiveIAlg.outLaw_thenProg]
  congr 2

/-- **The distinguisher against the simulated challenger is the test against `kfMainSim`** at
every oracle (L1, `outLaw_kfMainSim`), for dummy proof queries outside the relation (`hd`). -/
theorem outLaw_kfDist_sim (henc : Function.Injective enc)
    (hd : ∀ r, ¬ rel (enc (.inl r)).stmt (enc (.inl r)).wit)
    (htest : ∀ o rs, (test o rs).QueriesLE kq) (keys : Fin n → B.KeyCoins) (Q : ℕ) (a : A'.Aux)
    {SC : Type} [Fintype SC] [DecidableEq SC]
    (S : NARG.Simulator (Bits m) (XOut k e) Stmt (Option Proof) SC)
    (H : Bits m → XOut k e) :
    (((kfDist A' test henc htest keys Q a).alg ()).compose (simChallenger rel S Q)).outLaw H
        (some true) =
      (((A'.alg a).toKindAlg.composeBothOut (kfMainSim B rel S enc keys Q) id).outLaw
          H).toOuterMeasure
        {o | ∃ v ∈ o, (test ((A'.alg a).out v.adv.workspace.1) (Quantum.requests v.chal.logs)).run
          (H.reprogram ((A'.alg a).toKindAlg.postAss (kfMainSim B rel S enc keys Q) v.chal)) =
            true} := by
  have h := outLaw_kfMainSim B rel S enc henc hd keys Q (A'.alg a) H
    fun adv lg _ _ G => (test ((A'.alg a).out adv.workspace.1) (Quantum.requests lg)).run G = true
  refine Eq.trans ?_ h.symm
  change (((kfAbsorbed A' (enc := enc) keys Q a).thenProg (kfTest A' test keys Q a) kq
    fun _ => htest _ _).compose _).outLaw H (some true) = _
  rw [AdaptiveIAlg.outLaw_thenProg]
  congr 2

/-- **The key-free route's zero-knowledge hop at one auxiliary value**: the test accepts against
`kfMain` (the real challenger of the argument's prover at the statements `stmtX` and the decoded
witnesses `fw`, uniform coins) with at most its probability against `kfMainSim` (the simulator `S`
at `stmtX`) plus `εzk t Q`, for a relation `rel` that is `relH` read through `stmtX` and `fw`
(`hrel`), an injective `enc` with dummy proof queries outside `rel` (`hd`), a test of at most `kq`
queries (`htest`) and an argument that is everlasting zero knowledge for `relH` with `S` at error
`εzk` (`hzk`). -/
theorem acceptKAt_kfMain_le (hrel : ∀ x w, rel x w ↔ (stmtX x, fw w) ∈ relH)
    (henc : Function.Injective enc) (hd : ∀ r, ¬ rel (enc (.inl r)).stmt (enc (.inl r)).wit)
    (htest : ∀ o rs, (test o rs).QueriesLE kq)
    {SC : Type} [Fintype SC] [DecidableEq SC]
    {S : NARG.Simulator (Bits m) (XOut k e) X₀ (Option Proof) SC} {εzk : ℕ → ℕ → ℝ}
    (hzk : Ar.ZeroKnowledge (PMF.uniformOfFintype Coins) relH S εzk)
    (keys : Fin n → B.KeyCoins) (Q : ℕ) (a : A'.Aux) :
    acceptKAt A' test (kfMain B rel (Ar.prover.comap stmtX fw) (PMF.uniformOfFintype _) enc keys Q) a ≤
      acceptKAt A' test (kfMainSim B rel
        (S.comap stmtX) enc keys Q) a +
        ENNReal.ofReal (εzk t Q) := by
  have hzk := hzk Stmt Wit stmtX fw
  unfold GordieHowe.QROM.EverlastingZeroKnowledge at hzk
  have hD : (kfDist A' test henc htest keys Q a).QueriesBeforeLastProofQuery t := fun _ =>
    ⟨(A'.alg a).budget,
      (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (A'.queries_le a),
      AdaptiveIAlg.requestsAfterAtMost_thenProg (kfAbsorbed A' (enc := enc) keys Q a)
        (kfTest A' test keys Q a) _ fun _ => htest _ _⟩
  have key : ∀ x y : ℝ≥0∞, x ≤ 1 → y ≤ 1 →
      GordieHowe.advantage x.toReal y.toReal ≤ εzk t Q →
      x ≤ y + ENNReal.ofReal (εzk t Q) := fun x y hx hy h => by
    have h' : |x.toReal - y.toReal| ≤ εzk t Q := h
    have hz : 0 ≤ εzk t Q := (abs_nonneg _).trans h'
    have hr : x.toReal ≤ y.toReal + εzk t Q := by
      linarith [le_abs_self (x.toReal - y.toReal)]
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hx),
      ← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top hy),
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg hz]
    exact ENNReal.ofReal_le_ofReal hr
  have h := hzk t Q _ (kfDist A' test henc htest keys Q a) hD
  have hle : (kfDist A' test henc htest keys Q a).acceptProb
      (realChallenger rel (Ar.prover.comap stmtX fw) (PMF.uniformOfFintype _) Q) ≤
      (kfDist A' test henc htest keys Q a).acceptProb
        (simChallenger rel (S.comap stmtX) Q) +
        ENNReal.ofReal (εzk t Q) := by
    convert key _ _ (acceptProb_kfDist_le_one A' test henc htest keys Q a _)
      (acceptProb_kfDist_le_one A' test henc htest keys Q a _) h using 3
    · exact funext fun x => funext fun w => propext (hrel x w)
    · exact QROM.simChallenger_congr _ _ _ _ _ _ _ _ hrel _ Q
  rw [acceptProb_kfDist, acceptProb_kfDist] at hle
  simp only [outLaw_kfDist_real, outLaw_kfDist_sim A' test henc hd] at hle
  exact hle

/-- **The key-free route's zero-knowledge hop**: `acceptKAt_kfMain_le` averaged over the
auxiliary input. -/
theorem acceptK_kfMain_le (hrel : ∀ x w, rel x w ↔ (stmtX x, fw w) ∈ relH)
    (henc : Function.Injective enc) (hd : ∀ r, ¬ rel (enc (.inl r)).stmt (enc (.inl r)).wit)
    (htest : ∀ o rs, (test o rs).QueriesLE kq)
    {SC : Type} [Fintype SC] [DecidableEq SC]
    {S : NARG.Simulator (Bits m) (XOut k e) X₀ (Option Proof) SC} {εzk : ℕ → ℕ → ℝ}
    (hzk : Ar.ZeroKnowledge (PMF.uniformOfFintype Coins) relH S εzk)
    (keys : Fin n → B.KeyCoins) (Q : ℕ) :
    acceptK A' test (kfMain B rel (Ar.prover.comap stmtX fw) (PMF.uniformOfFintype _) enc keys Q) ≤
      acceptK A' test (kfMainSim B rel
        (S.comap stmtX) enc keys Q) +
        ENNReal.ofReal (εzk t Q) := by
  unfold acceptK
  calc _ ≤ ∑' a, (A'.aux a * acceptKAt A' test (kfMainSim B rel
          (S.comap stmtX) enc keys Q) a +
          A'.aux a * ENNReal.ofReal (εzk t Q)) :=
        ENNReal.tsum_le_tsum fun a => by
          rw [← mul_add]
          exact mul_le_mul_of_nonneg_left
            (acceptKAt_kfMain_le A' test hrel henc hd htest hzk keys Q a) zero_le
    _ = _ := by rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end Argument

end RingSignature

end GordieHowe
