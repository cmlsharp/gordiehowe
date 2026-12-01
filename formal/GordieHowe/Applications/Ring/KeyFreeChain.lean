-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.KeyFreeChainFull
public import GordieHowe.Applications.Ring.ArgumentSplit

@[expose] public section

/-!
# The key-free chain

The key-free unforgeability route composed: the full-oracle half
(`kfChainFull_le`, `GordieHowe/Applications/Ring/KeyFreeChainFull.lean`: the key-free relay
absorbed into the adversary, the oracle split into a base component `ω` and a second component)
followed, at each `ω`, by the chain against `kfMain` on the second component (`kfChainAt_le`,
`GordieHowe/Applications/Ring/KeyFreeChainAt.lean`: zero knowledge, then simulation extraction),
for the proof system of a non-interactive argument on the second component
(`Argument.splitRingProofSystem`, `GordieHowe/Applications/Ring/ArgumentSplit.lean`).

The test of a key-free win at the final oracle replaces the transcript event through
`QueryBoundedAdversary.transcriptLaw_eq_tsum_test`
(`GordieHowe/Model/RingSignature/Transcript.lean`),
for the absorbed adversary with its table dropped (`QueryBoundedAdversary.mapOut`).

- `kfChain_le` (**the key-free chain**): the key-free ring game at fixed keys and side coins is
  at most the average over `ω` of the forger's win in the extraction run of the adversary with a
  relay `G₂ ω` absorbed that agrees with the key-free relay, plus the simulation-extraction error and
  the zero-knowledge error, with a caller's side condition on the main requests at `ω` transported from one on
  the outer requests at the final oracle (`fun _ _ _ => True` for none).
-/

open scoped ENNReal

namespace GordieHowe

open Quantum Signature QROM OracleProg RingSignature.OracleSplit

/-! ### The chain -/

namespace RingSignature.KeyFree

open RingSignature.Insider
open NARG (Claim)

section Chain

variable {m k e N n t : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁] [Fintype Y]
  [DecidableEq Y] [Nonempty Y] [Fintype Y₁] [DecidableEq Y₁] [Nonempty Y₁]
  {sp : OracleSplit Y Y₁ (XOut k e)} {TS : Signature.SchemeTypes} {RMsg : Type} [Fintype TS.PK]
  [DecidableEq TS.PK]
  [Fintype TS.BSig]
  [DecidableEq TS.BSig] [Fintype TS.KeyCoins]
  [DecidableEq TS.KeyCoins]
  {B : BaseSigner (Bits m) Y N TS RMsg}
  {Qy X₀ Inp Proof Pf Coins : Type} [Fintype Proof] [DecidableEq Proof] [Fintype Coins]
  [DecidableEq Coins] [Nonempty Coins] {Ar : NARG.QROM.Argument m k e Qy X₀ Inp Proof Pf Coins}
  {dec : ∀ h, DecidablePred (Ar.verifier.Accepted h)}
  {Stmt Wit Rq Frg : Type} {rel : Stmt → Wit → Prop}
  {enc : MURequest (SignOracle.none B.core) n ⊕ Rq → ProofQuery Stmt Wit} {stmtX : Stmt → X₀}
  [DecidableEq X₀] [Fintype Stmt] [DecidableEq Stmt] [Inhabited Stmt] [Fintype Wit]
  [DecidableEq Wit] [Inhabited (ProofQuery Stmt Wit)] [Fintype Rq] [DecidableEq Rq] [Inhabited Rq]
  [DecidableRel rel] [Inhabited Pf] {dummyS : Stmt} {isDummy : X₀ → Bool}

variable [Fintype RMsg] [DecidableEq RMsg] [Fintype TS.BMsg] [DecidableEq TS.BMsg]
  [Fintype TS.Pub] [DecidableEq TS.Pub] [Nonempty TS.KeyCoins] [Fintype TS.Coins]
  [DecidableEq TS.Coins] [Nonempty TS.Coins]

omit [Fintype RMsg] [DecidableEq RMsg] [Fintype TS.BMsg] [DecidableEq TS.BMsg] [Fintype TS.Pub]
  [DecidableEq TS.Pub] [Nonempty TS.KeyCoins] [Fintype TS.Coins] [DecidableEq TS.Coins]
  [Nonempty TS.Coins] in
/-- **The key-free chain** at fixed users' key coins `keys` and side coins
`sc`. For the proof system of the argument `Ar` on the second component
(`Argument.splitRingProofSystem`) and an
adversary `𝒜` of the key-free ring game (`kfGame` of the key-free relay over `kfMainFull` with the
argument's prover), an event `Ev H` of the output `p = (o, x₀)`, the answered requests and the
final oracle in force has, with the oracle `H` uniform, at most the average over a uniform base
component `ω` of the forger's win (`forgerWinsKF` at the goal `Goal ω`) in the extraction run of
`seAlgKF` for the absorbed adversary at `ω` with its table dropped, plus the simulation-extraction error and
the zero-knowledge error, at `t + Q · qG + Q · qP` queries. The absorbed relay `G₂ ω` is any relay agreeing with
the key-free relay at every oracle of base component `ω` (`hag`, `AssignRelay.AgreeAt`), with at
most `qG` oracle reads and `qP` pad sub-slots per request, whose programs make only main requests
from signed requests (`hA`) and main corruptions only for corruptions (`hAc`); the key-free relay
itself is one (`AssignRelay.AgreeAt.refl`).

Hypotheses on the relay (`kfChainFull_le`): `Ev H` gives the check `checkX`, the claim of `x₀`
with the proof of `o` accepted against the final oracle's second component, that no request
signed `x₀`'s ring and message, and the honest ring (`hE`), and the outer side condition
`sideRing` at the final oracle and `base sp H` (`hEside`); `sideRing` at the oracle read through
the absorbed table, with the table and the main history explained by the tagged requests
(`AssignRelay.Explains` for `G₂`), gives the side condition `side` of the main requests
(`hside`); the signer's
assignments keep the second component (`hpatch`); the main-request encoding is well formed
(`hkf`, `KFEncoding`).
Hypotheses at a fixed base component (`kfChainAt_le`): `rel` is `relH` read through `stmtX` and
`fw` (`hrel`); `enc` is injective (`henc`); the dummy statements satisfy `DummyStmts` (`hd`) and
differ from every checked statement (`hdisj`); the argument is everlasting zero knowledge
(`hzk`); the argument is simulation-sound extractable at the aborting simulator
(`hse`); a witness at a checked output with `kfFresh` at `ω` (the freshness, the honest ring and `side`)
gives the goal (`hgoal`). The side conditions are the caller's; they should read only statements,
tags and the base component, and nothing here enforces that. -/
theorem kfChain_le (hcov : Ar.CheckCovers)
    (stmtProg : RingStmt B → OracleProg (Bits m) Y₁ X₀) (qS : ℕ)
    (hS : ∀ x, (stmtProg x).QueriesLE qS) (check : RingStmt B → Bool)
    (input : RingStmt B → RingWit B → Option Inp) {adm : KeyRing B.PK N → Prop}
    [DecidablePred adm]
    [Fintype
      (Req B (Ar.splitRingProofSystem sp dec stmtProg qS hS check input) adm n)]
    [DecidableEq
      (Req B (Ar.splitRingProofSystem sp dec stmtProg qS hS check input) adm n)]
    [Fintype
      (Resp B (Ar.splitRingProofSystem sp dec stmtProg qS hS check input) adm)]
    [DecidableEq
      (Resp B (Ar.splitRingProofSystem sp dec stmtProg qS hS check input) adm)]
    [Inhabited
      (Req B (Ar.splitRingProofSystem sp dec stmtProg qS hS check input) adm n)]
    [Inhabited (MURequest (SignOracle.none B.core) n ⊕ Rq)]
    {SC : Type} (pks : Fin n → B.PK)
    (ksign : B.PK → KeyRing B.PK N → ℕ → B.Msg → SC →
      OracleProg (Bits m) Y
        (Option (B.Pub × B.BSig × List (Assignment (Bits m) Y))))
    (stmtP : RingStmt B → OracleProg (Bits m) Y X₀)
    (toR : X₀ →
      Req B (Ar.splitRingProofSystem sp dec stmtProg qS hS check input) adm n × ℕ →
      B.BSig → Rq)
    (dummyR :
      Req B (Ar.splitRingProofSystem sp dec stmtProg qS hS check input) adm n × ℕ →
      Rq)
    {Q : ℕ} (sc : Fin Q → SC) {qk qs : ℕ} (keys : Fin n → B.KeyCoins)
    (hks : ∀ pk Rg c msg s, (ksign pk Rg c msg s).QueriesLE qk)
    (hst : ∀ x, (stmtP x).QueriesLE qs) (idle : MURequest (SignOracle.none B.core) n ⊕ Rq)
    (fstX : X₀ → RingStmt B)
    {Xs Ys : Type} [AddGroup Ys] [Fintype Ys] [DecidableEq Ys]
    (G₂ : (Bits m → Y₁) →
      AssignRelay (Bits m) Y
        (Req B (Ar.splitRingProofSystem sp dec stmtProg qS hS check input) adm n)
        (Resp B (Ar.splitRingProofSystem sp dec stmtProg qS hS check input) adm)
        (MURequest (SignOracle.none B.core) n ⊕ Rq)
        (MUResponse B.core ⊕ Option Proof) Xs Ys)
    (qG qP : ℕ) (hG : ∀ ω, (G₂ ω).qG ≤ qG) (hP : ∀ ω, (G₂ ω).qP ≤ qP)
    (hag : ∀ H, (kfRelay B pks ksign stmtP toR dummyR sc hks hst idle).AgreeAt H
      (G₂ (base sp H)))
    (hA : ∀ ω (p : AssignRelay.TaggedReq (Bits m) Y
        (Req B (Ar.splitRingProofSystem sp dec stmtProg qS hS check input) adm n) Q),
      MultiRelay.AsksIn (MUResponse B.core ⊕ Option Proof) (((G₂ ω).relayOf Q).prog p)
        (FromSigned B enc stmtX fstX isDummy p.req))
    (hAc : ∀ ω (p : AssignRelay.TaggedReq (Bits m) Y
        (Req B (Ar.splitRingProofSystem sp dec stmtProg qS hS check input) adm n) Q),
      MultiRelay.AsksIn (MUResponse B.core ⊕ Option Proof) (((G₂ ω).relayOf Q).prog p)
        fun r' => ∀ i, r' = .inl (.corrupt i) → p.req = .corrupt i)
    {fw : Wit → Inp} {relH : Set (X₀ × Inp)}
    (hrel : ∀ x w, rel x w ↔ (stmtX x, fw w) ∈ relH) (henc : Function.Injective enc)
    (prfOf : Frg → Option Pf) (checkX : X₀ → Frg → Bool)
    (hd : DummyStmts B rel enc dummyS stmtX isDummy)
    (hdisj : ∀ x, isDummy x = true → ∀ p : Frg × X₀, checkX p.2 p.1 = true → x ≠ p.2)
    {SC' : Type} [Fintype SC'] [DecidableEq SC']
    {S : NARG.Simulator (Bits m) (XOut k e) X₀ (Option Proof) SC'} {εzk : ℕ → ℕ → ℝ}
    (hzk : Ar.ZeroKnowledge (PMF.uniformOfFintype Coins) relH S εzk)
    {WitK W : Type} {relK : Set (X₀ × WitK)} {ext : X₀ → DB (Bits m) (Out k e) → Multiset WitK}
    (wit : X₀ → WitK → W)
    (side : (Bits m → Y₁) → Frg × X₀ →
      List (MURequest (SignOracle.none B.core) n ⊕ Rq) → Prop)
    (Goal : (Bits m → Y₁) → Frg × X₀ →
      List (MURequest (SignOracle.none B.core) n ⊕ Rq) → W → Prop)
    (hgoal : ∀ ω p rs w, checkX p.2 p.1 = true →
      kfFresh enc stmtX isDummy (fun i => B.pk (keys i)) fstX side ω p rs → (p.2, w) ∈ relK →
      Goal ω p rs (wit p.2 w))
    (p₀ : Option Proof) {εse : ℕ → ℕ → ℝ≥0∞}
    (hse : Ar.SimExtractable relK ext (S.abortOn isDummy p₀) εse)
    (𝒜 : QueryBoundedAdversary (Bits m) Y
      (Req B (Ar.splitRingProofSystem sp dec stmtProg qS hS check input) adm n)
      (Resp B (Ar.splitRingProofSystem sp dec stmtProg qS hS check input) adm)
      (Frg × X₀) t)
    (hpatch : ∀ pk Rg c msg s H p, (ksign pk Rg c msg s).run H = some p →
      prf sp (H.reprogram p.2.2) = prf sp H)
    (hkf : KFEncoding enc stmtX isDummy idle dummyR toR stmtP fstX)
    (Ev : (Bits m → Y) → (Frg × X₀) ×
      List
        (Req B (Ar.splitRingProofSystem sp dec stmtProg qS hS check input) adm n) ×
        (Bits m → Y) → Prop)
    (sideRing : (Bits m → Y) → (Bits m → Y₁) →
      Frg × X₀ →
      List
        (Req B (Ar.splitRingProofSystem sp dec stmtProg qS hS check input) adm n) →
      Prop)
    (hE : ∀ H p rs G, Ev H (p, rs, G) →
      (∃ π ∈ prfOf p.1, Ar.verifier.Accepted (outEquiv k e ∘ prf sp G) ⟨p.2, π⟩) ∧
        checkX p.2 p.1 = true ∧ (∀ s, UnforgeRequest.sign s (fstX p.2).ring (fstX p.2).msg ∉ rs) ∧
        (∀ pk ∈ (fstX p.2).ring.1, ∃ i, B.pk (keys i) = pk ∧ UnforgeRequest.corrupt i ∉ rs))
    (hEside : ∀ H p rs G, Ev H (p, rs, G) → sideRing G (base sp H) p rs)
    (hside : ∀ H T hP hist' p,
      sideRing (reprogT T H) (base sp H) p (hP.map AssignRelay.TaggedReq.req) →
      (G₂ (base sp H)).Explains Q H T hP hist' →
      side (base sp H) p (hist'.map HistoryEntry.request)) :
    ∑' H, PMF.uniformOfFintype (Bits m → Y) H *
        (𝒜.assignLaw (kfGame (kfMainFull sp B rel (Ar.prover.comap stmtX fw) (PMF.uniformOfFintype _)
          enc keys Q) (kfRelay B pks ksign stmtP toR dummyR sc hks hst idle) Q) H).toOuterMeasure
          {x | ∃ p ∈ x, Ev H p} ≤
      ∑' ω, PMF.uniformOfFintype (Bits m → Y₁) ω *
        (∑' a, (((𝒜.absorbAssign (PMF.pure ())
            (fun _ => G₂ ω) qG (fun _ => hG ω) qP (fun _ => hP ω) Q).restrictAt sp ω).mapOut
              Prod.fst).aux a *
          simProb (outEquiv k e)
            (Ar.check.extAdv Ar.enc Ar.pad (seAlgKF (rel := rel) (enc := enc) (dummyS := dummyS) prfOf keys Q
              ((((𝒜.absorbAssign (PMF.pure ())
            (fun _ => G₂ ω) qG (fun _ => hG ω) qP (fun _ => hP ω) Q).restrictAt sp ω).mapOut
              Prod.fst).alg a))
              ((S.abortOn isDummy p₀).comap
                (stmtX ∘ Prod.fst)) Q Ar.verifier.kq)
            (forgerWinsKF (rel := rel) (enc := enc) (dummyS := dummyS) prfOf keys Q
              ((((𝒜.absorbAssign (PMF.pure ())
            (fun _ => G₂ ω) qG (fun _ => hG ω) qP (fun _ => hP ω) Q).restrictAt sp ω).mapOut
              Prod.fst).alg a)
              ((S.abortOn isDummy p₀).comap
                (stmtX ∘ Prod.fst)) ext wit (Goal ω)) +
          εse (t + Q * qG + Q * qP) Q +
          ENNReal.ofReal (εzk (t + Q * qG + Q * qP) Q)) := by
  refine (kfChainFull_le sp B pks ksign stmtP toR dummyR sc hks hst idle enc rel stmtX fstX
    (Ar.prover.comap stmtX fw)
      (PMF.uniformOfFintype _) keys 𝒜 hpatch hkf G₂ qG qP hG hP hag hA hAc Ev
    (fun p h => ∃ π ∈ prfOf p.1, Ar.verifier.Accepted (outEquiv k e ∘ h) ⟨p.2, π⟩)
    (fun p => checkX p.2 p.1 = true) sideRing side
    (fun H p rs G h => ⟨(hE H p rs G h).1, (hE H p rs G h).2.1, (hE H p rs G h).2.2.1,
      (hE H p rs G h).2.2.2, hEside H p rs G h⟩) hside).trans ?_
  refine ENNReal.tsum_le_tsum fun ω => mul_le_mul_of_nonneg_left (le_of_eq_of_le ?_
    (kfChainAt_le _ hcov hrel henc prfOf checkX hd hdisj (fun i => B.pk (keys i)) fstX side ω
      hzk wit Goal (hgoal ω) p₀ hse keys Q)) zero_le
  unfold acceptK acceptKAt
  have hbr := fun h => Quantum.QueryBoundedAdversary.transcriptLaw_eq_tsum_test
    (QueryBoundedAdversary.restrictAt sp ω (𝒜.absorbAssign (PMF.pure ())
      (fun _ => G₂ ω) qG (fun _ => hG ω) qP (fun _ => hP ω) Q))
    (C := kfMain B rel (Ar.prover.comap stmtX fw) (PMF.uniformOfFintype _) enc keys Q)
    (kfMain_noAssign B rel _ _ enc keys Q) h
    (fun o rs => (∃ π ∈ prfOf o.1, Ar.verifier.Accepted (outEquiv k e ∘ h) ⟨o.2, π⟩) ∧
      checkX o.2 o.1 = true ∧ kfFresh enc stmtX isDummy (fun i => B.pk (keys i)) fstX side ω o rs)
    (kfWinTest Ar enc stmtX isDummy (fun i => B.pk (keys i)) fstX side prfOf checkX Q ω)
    fun o rs => by
      rw [run_kfWinTest]
      exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩⟩
  -- TODO(unbundle-M4): at default transparency the match of `hbr`'s side against the goal
  -- unfolds `QueryBoundedAdversary.sh` through `absorbAssign`/`restrictAt` (224k unfolds); the
  -- two sides agree up to reducible unfolding.
  with_reducible refine (tsum_congr fun h => congrArg (PMF.uniformOfFintype _ h * ·) (hbr h)).trans ?_
  rw [GordieHowe.tsum_mul_tsum_mul_comm]

end Chain

end RingSignature.KeyFree

end GordieHowe
