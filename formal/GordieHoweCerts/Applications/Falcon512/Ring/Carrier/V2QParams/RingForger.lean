-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.Falcon512.Ring.Carrier.V2QParams.RingScheme
public import GordieHowe.Applications.Ring.BaseSignerFacts
public import GordieHowe.Applications.Ring.RingSignsStdFacts
public import GordieHowe.Applications.Ring.ArgumentExtractor
public import GordieHowe.Applications.Ring.RingForgerZK

@[expose] public section

/-!
# The Falcon-512 ring signatures of `Falcon512.Ring.Carrier.V2QParams` from MU-EUF-CMA^corr

The unforgeability headlines of the ring signatures of
`GordieHoweCerts/Applications/Falcon512/Ring/Carrier/V2QParams/RingScheme.lean`, each an instance of
a generic ring theorem over a non-interactive argument
(`GordieHowe/Applications/Ring/RingForgerGames.lean`,
`GordieHowe/Applications/Ring/RingForgerZK.lean`) at the sealed argument of the configuration
(`Configuration.ringArgument`) and its properties (`Configuration.RingArgument.ringArgumentFacts`).

- `bindingV`, `bindingPS`, `bindingQ'`, `bindingExtractor`: the statement map and the proof system
  of `bindingScheme`, the number of multi-user requests of the reduction (`ringStdRequests`) and the
  binding route's extractor (`Argument.ringExtractor` at the sealed argument's knowledge bound and
  the list extractor `SPBCS.dbExtractBitsList`).
- `bindingScheme.insiderForgeProb_le`, `bindingScheme.jointForgeProb_le`
  (`insiderForgeProb_le_muEufProbWithin_std`, `jointForgeProb_le_muEufProbWithin_std` at
  `bindsRing_encodeRingMsg` and `bindingExtractor`; the Falcon-512 base signer is oracle-free,
  `falconBaseSigner_oracleFree`, and signs a ring as the ordinary signer on the base message,
  `falconBaseSigner_ringSignsStd`): the forgery probability of BKM06 Definition 7 and of the
  joint-security game against `bindingScheme` is at most the success probability of the binding
  route's base-scheme forger in the base scheme's standard game `SignOracle.std`, with at most `Q`
  signing and corruption requests, plus the read verifier's knowledge error at the sealed
  argument's database bound `ringDbBound`, at the default fallback forgery (the `_of` forms for
  every fallback forgery).
- `convertedV`, `convertedV_zkFacts`: the statement map of `convertedScheme` and the facts of the
  zero-knowledge route at it (the statement map is injective, the base message is the ring message,
  and no statement of the empty ring is honest, `Ring.ringOk` needs `64` keys); `convertedSim`,
  `convertedExtL`: the sealed simulator and the list extractor.
- `convertedScheme.insiderForgeProb_le`
  (`RingSignature.Insider.insiderForgeProb_le_zk_muEufProb` at
  `Configuration.RingArgument.ringArgumentFacts`): for a signer carrying the salt and with
  correctness error `εc`, the forgery probability of BKM06 Definition 7 against `convertedScheme` is
  at most the success of the zero-knowledge route's multi-user forger `zkForger`, plus the sealed
  setting's zero-knowledge error at completeness error `0`, the sealed simulation-extraction error,
  the read verifier's knowledge error at `ringDbBound` and `2Q · εc`, at the default fallback
  forgery; `convertedScheme.insiderForgeProb_le_of` for every fallback forgery.
-/

namespace GordieHowe.Falcon512.Ring.Carrier.V2QParams

open RealizedProgram.Export RealizedProgram.ProofSystem.PhaseLayout IOP RelativePacking
  GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations GordieHowe.Ring GordieHowe.RingSignature
  GordieHowe.Configuration
open Generated.Falcon512.Ring.Carrier.V2QParams.Program (program)
open Generated.Falcon512.Ring.Carrier.V2QParams (interp ProofSystems)
open _root_.GordieHowe.Falcon512.Ring.Native (CoreWit)
open scoped NNReal ENNReal

variable (C : ProofSystems)

/-! ## The ring-binding scheme -/

/-- **The statement map of `bindingScheme`** (`ringStmtVerifies` at the ring-binding base message
`encodeRingMsg`). -/
noncomputable abbrev bindingV (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] :=
  ringStmtVerifies G C ringMsgLen_le encodeRingMsg

/-- **The proof system of `bindingScheme`**: the sealed argument of `configurationAt G` read at the
ring statements of the ring-binding base signer. -/
noncomputable abbrev bindingPS (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] :=
  (ringArg G C ringMsgLen_le).ringProofSystem (ringDecAt G C ringMsgLen_le)
    (bindingV C G).stmt (bindingV C G).check (bindingV C G).input

/-- **The number of multi-user requests of the reduction** for `bindingScheme`: `ringStdRequests`
at the read verifier, for `Q` requests and the schedule bound `S`, `w`, `P`. -/
noncomputable abbrev bindingQ' (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] (Q S w P : ℕ) : ℕ :=
  ringStdRequests (bindingBase C G) (bindingPS C G)
    (NARG.Verifier.comap (ringArg G C ringMsgLen_le).verifier (bindingV C G).stmt
      (bindingV C G).check)
    Q S w P

/-- **The default multi-user forgery of `bindingBase`**, an explicit computable value: the all-zero
public key (`Falcon512.PublicKey`'s default), the all-zero base message and the signature of zero
bytes (`Falcon512.Sig`'s default); the fallback forgery of the binding-route headlines. -/
instance bindingBase_inhabited (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] :
    Inhabited (bindingBase C G).MUForgery :=
  ⟨(default, fun _ => 0, default)⟩

/-- **The binding route's extractor of `bindingScheme`** (`Argument.ringExtractor` at `bindingV`):
the sealed argument's list database extractor (`SPBCS.dbExtractBitsList` at the sealed extractor
`At.sealedExtractor`) with the knowledge bound of the sealed argument (`At.ringArgumentFacts`, the
instance of `Configuration.RingArgument.ringArgumentFacts` at `configurationAt G`) at the database
bound `ringDbBound`, the default claim `c₀` and the fallback forgery `f₀`. -/
noncomputable def bindingExtractor (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins]
    (c₀ : RingSignature.RingStmt (bindingBase C G) ×
      NARG.Claim (Ring.RStmt G)
        (Sealed.setting (configurationAt G) (configurationAt_facts G ringMsgLen_le)
          C).model.SealedProof)
    (f₀ : (bindingBase C G).MUForgery) :=
  (ringArg G C ringMsgLen_le).ringExtractor (ringDecAt G C ringMsgLen_le) (bindingV C G)
    ((At.sealedSetting (msgLen := ringMsgLen) G ringMsgLen_le C).model.dbExtractBitsList
      (At.sealedExtractor (msgLen := ringMsgLen) G C))
    (fun x D => SPBCS.coe_dbExtractBitsList _ _ x D)
    (At.ringArgumentFacts G ringMsgLen_le C (configurationAt G).strategy
      (fun _ => false) none).knowledge.some c₀ f₀

/-- **Joint-security unforgeability of the ring-binding Falcon-512 ring signature from the standard
MU-EUF-CMA^corr game** (`jointForgeProb_le_muEufProbWithin_std` at `bindsRing_encodeRingMsg` and
`bindingExtractor`; the base signer is oracle-free, `falconBaseSigner_oracleFree`, and signs a ring
as the ordinary signer on the base message, `falconBaseSigner_ringSignsStd`): for an adversary with
the schedule bound `S`, `w`, `P` (`hS`), the forgery probability is at most the success probability
of the binding route's base-scheme forger `jointStdForger` at `bindingExtractor` in the base
scheme's own game (`SignOracle.std`), with `bindingQ'` requests and at most `Q` signing and
corruption requests, plus the read verifier's knowledge error at the sealed argument's database
bound `ringDbBound` and `ringSignQueries + kq` queries. This holds for every fallback forgery `f₀`;
the headline `bindingScheme.jointForgeProb_le` is its instance at `default`. -/
theorem bindingScheme.jointForgeProb_le_of (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] {n t : ℕ}
    (c₀ : RingSignature.RingStmt (bindingBase proofSystem G) ×
      NARG.Claim (Ring.RStmt G)
        (Sealed.setting (configurationAt G) (configurationAt_facts G ringMsgLen_le)
          proofSystem).model.SealedProof)
    (f₀ : (bindingBase proofSystem G).MUForgery)
    (A : JointAdversary (bindingBase proofSystem G) (bindingPS proofSystem G) Falcon512.Ring.adm64
      n (OracleView.queriesOnly _ _) t)
    {S w P : ℕ} (hS : GameAdversary.ScheduleLE A S w P) (Q : ℕ) :
    jointForgeProb A Q ≤
      Signature.muEufProbWithin (jointStdForger (bindingExtractor proofSystem G c₀ f₀) A Q S w P)
          (bindingQ' proofSystem G Q S w P) Q +
        NARG.QROM.Verifier.knowledgeError
          (NARG.Verifier.comap (ringArg G proofSystem ringMsgLen_le).verifier
            (bindingV proofSystem G).stmt (bindingV proofSystem G).check)
          ((configurationAt G).ringDbBound (configurationAt_facts G ringMsgLen_le) proofSystem)
          (ringSignQueries (bindingBase proofSystem G) (bindingPS proofSystem G) t Q +
            (ringArg G proofSystem ringMsgLen_le).verifier.kq) :=
  GordieHowe.jointForgeProb_le_muEufProbWithin_std (bindsRing_encodeRingMsg G)
    (Ring.falconBaseSigner_oracleFree G encodeRingMsg)
    (Ring.falconBaseSigner_ringSignsStd G encodeRingMsg)
    (bindingExtractor proofSystem G c₀ f₀) A hS Q

/-- **Joint-security unforgeability of the ring-binding Falcon-512 ring signature from the standard
MU-EUF-CMA^corr game**: the bound of `bindingScheme.jointForgeProb_le_of` at the default fallback
forgery. -/
@[headline]
theorem bindingScheme.jointForgeProb_le (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] {n t : ℕ}
    (c₀ : RingSignature.RingStmt (bindingBase proofSystem G) ×
      NARG.Claim (Ring.RStmt G)
        (Sealed.setting (configurationAt G) (configurationAt_facts G ringMsgLen_le)
          proofSystem).model.SealedProof)
    (A : JointAdversary (bindingBase proofSystem G) (bindingPS proofSystem G) Falcon512.Ring.adm64
      n (OracleView.queriesOnly _ _) t)
    {S w P : ℕ} (hS : GameAdversary.ScheduleLE A S w P) (Q : ℕ) :
    jointForgeProb A Q ≤
      Signature.muEufProbWithin
          (jointStdForger (bindingExtractor proofSystem G c₀ default) A Q S w P)
          (bindingQ' proofSystem G Q S w P) Q +
        NARG.QROM.Verifier.knowledgeError
          (NARG.Verifier.comap (ringArg G proofSystem ringMsgLen_le).verifier
            (bindingV proofSystem G).stmt (bindingV proofSystem G).check)
          ((configurationAt G).ringDbBound (configurationAt_facts G ringMsgLen_le) proofSystem)
          (ringSignQueries (bindingBase proofSystem G) (bindingPS proofSystem G) t Q +
            (ringArg G proofSystem ringMsgLen_le).verifier.kq) :=
  bindingScheme.jointForgeProb_le_of G c₀ default A hS Q

/-- **Unforgeability with respect to insider corruption (BKM06 Definition 7) of the ring-binding
Falcon-512 ring signature from the standard MU-EUF-CMA^corr game**
(`insiderForgeProb_le_muEufProbWithin_std` at `bindsRing_encodeRingMsg` and `bindingExtractor`):
the bound of `bindingScheme.jointForgeProb_le_of` for the game of BKM06 Definition 7, with the
binding route's forger `insiderStdForger`. This holds for every fallback forgery `f₀`; the headline
`bindingScheme.insiderForgeProb_le` is its instance at `default`. -/
theorem bindingScheme.insiderForgeProb_le_of (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] {n t : ℕ}
    (c₀ : RingSignature.RingStmt (bindingBase proofSystem G) ×
      NARG.Claim (Ring.RStmt G)
        (Sealed.setting (configurationAt G) (configurationAt_facts G ringMsgLen_le)
          proofSystem).model.SealedProof)
    (f₀ : (bindingBase proofSystem G).MUForgery)
    (A : InsiderAdversary (bindingScheme proofSystem G) n (OracleView.queriesOnly _ _) t)
    {S w P : ℕ} (hS : GameAdversary.ScheduleLE A S w P) (Q : ℕ) :
    insiderForgeProb A Q ≤
      Signature.muEufProbWithin (insiderStdForger (bindingExtractor proofSystem G c₀ f₀) A Q S w P)
          (bindingQ' proofSystem G Q S w P) Q +
        NARG.QROM.Verifier.knowledgeError
          (NARG.Verifier.comap (ringArg G proofSystem ringMsgLen_le).verifier
            (bindingV proofSystem G).stmt (bindingV proofSystem G).check)
          ((configurationAt G).ringDbBound (configurationAt_facts G ringMsgLen_le) proofSystem)
          (ringSignQueries (bindingBase proofSystem G) (bindingPS proofSystem G) t Q +
            (ringArg G proofSystem ringMsgLen_le).verifier.kq) :=
  GordieHowe.insiderForgeProb_le_muEufProbWithin_std (bindsRing_encodeRingMsg G)
    (Ring.falconBaseSigner_oracleFree G encodeRingMsg)
    (Ring.falconBaseSigner_ringSignsStd G encodeRingMsg)
    (bindingExtractor proofSystem G c₀ f₀) A hS Q

/-- **Unforgeability with respect to insider corruption (BKM06 Definition 7) of the ring-binding
Falcon-512 ring signature from the standard MU-EUF-CMA^corr game**: the bound of
`bindingScheme.insiderForgeProb_le_of` at the default fallback forgery. -/
@[headline]
theorem bindingScheme.insiderForgeProb_le (G : Signer ringMsgLen) [Fintype G.KeyCoins]
    [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins]
    [Nonempty G.SignCoins] {n t : ℕ}
    (c₀ : RingSignature.RingStmt (bindingBase proofSystem G) ×
      NARG.Claim (Ring.RStmt G)
        (Sealed.setting (configurationAt G) (configurationAt_facts G ringMsgLen_le)
          proofSystem).model.SealedProof)
    (A : InsiderAdversary (bindingScheme proofSystem G) n (OracleView.queriesOnly _ _) t)
    {S w P : ℕ} (hS : GameAdversary.ScheduleLE A S w P) (Q : ℕ) :
    insiderForgeProb A Q ≤
      Signature.muEufProbWithin
          (insiderStdForger (bindingExtractor proofSystem G c₀ default) A Q S w P)
          (bindingQ' proofSystem G Q S w P) Q +
        NARG.QROM.Verifier.knowledgeError
          (NARG.Verifier.comap (ringArg G proofSystem ringMsgLen_le).verifier
            (bindingV proofSystem G).stmt (bindingV proofSystem G).check)
          ((configurationAt G).ringDbBound (configurationAt_facts G ringMsgLen_le) proofSystem)
          (ringSignQueries (bindingBase proofSystem G) (bindingPS proofSystem G) t Q +
            (ringArg G proofSystem ringMsgLen_le).verifier.kq) :=
  bindingScheme.insiderForgeProb_le_of G c₀ default A hS Q

/-! ## The converted scheme -/

variable {msgLen : ℕ} (G : Signer msgLen) [Fintype G.KeyCoins] [DecidableEq G.KeyCoins]
  [Nonempty G.KeyCoins] [Fintype G.SignCoins] [DecidableEq G.SignCoins] [Nonempty G.SignCoins]
  (hmsg : msgLen ≤ 2 ^ 19)

/-- **The statement map of `convertedScheme`** (`ringStmtVerifies` at the ring message as the base
message). -/
noncomputable abbrev convertedV :=
  ringStmtVerifies G C hmsg (RMsg := Fin msgLen → UInt8) fun _ m => m

/-- **The facts of the zero-knowledge route at `convertedV`**: the test of the statements of the
empty ring (`SchemeView.stmtVerifiesRing_emptyRingTest`), the injectivity of the statement map
(`SchemeView.toStmt_injective`, the base message is the ring message) and no honest statement of
the empty ring (`SchemeView.not_mem_of_nil`: `Ring.ringOk` needs `64` keys). -/
noncomputable def convertedV_zkFacts : (convertedV C G hmsg).ZKFacts :=
  ⟨(Falcon512.Ring.schemeView G _ _ _).stmtVerifiesRing_emptyRingTest (schemeVerifies G)
      Falcon512.Ring.adm64_iff,
    (Falcon512.Ring.schemeView G _ _ _).toStmt_injective (fun _ => Function.injective_id)
      Function.injective_id,
    (Falcon512.Ring.schemeView G _ _ _).not_mem_of_nil (fun x' _ h hnil => by
      have hlen := (Falcon512.Ring.ringOk_iff.1 h.1).1
      rw [hnil] at hlen
      exact absurd hlen (by simp))⟩

/-- **The sealed simulator of `configurationAt G`** (`At.sealedSimulatorQROM`, the instance of
`Configuration.Sealed.simulatorQROM`), the zero-knowledge route's simulator, with compiled code.

Running time: that of `At.sealedSimulatorQROM` (its Running time paragraph). This running time is
argued there, not proved in Lean. -/
abbrev convertedSim :=
  At.sealedSimulatorQROM (msgLen := msgLen) G hmsg C

/-- **The list database extractor of `configurationAt G`'s sealed argument**
(`SPBCS.dbExtractBitsList` at the sealed extractor), the zero-knowledge route's extractor. -/
noncomputable abbrev convertedExtL :=
  (At.sealedSetting (msgLen := msgLen) G hmsg C).model.dbExtractBitsList
    (At.sealedExtractor (msgLen := msgLen) G C)

omit [Fintype G.KeyCoins] [DecidableEq G.KeyCoins] [Nonempty G.KeyCoins] [Fintype G.SignCoins]
  [DecidableEq G.SignCoins] [Nonempty G.SignCoins] in
/-- **The sealed proofs of `configurationAt G` are inhabited**
(`Configuration.Sealed.nonempty_sealedProof` at the ring statement `default`). A theorem, not an
instance: instance search cannot supply the proof `hmsg`. -/
theorem convertedSealedProof_nonempty :
    Nonempty
      (Sealed.setting (configurationAt G) (configurationAt_facts G hmsg) C).model.SealedProof :=
  haveI : Nonempty (configurationAt G).Stmt := ⟨(default : Ring.RStmt G)⟩
  Sealed.nonempty_sealedProof (configurationAt G) (configurationAt_facts G hmsg) C

/-- **The default multi-user forgery of `convertedBase`**, an explicit computable value: the
all-zero public key (`Falcon512.PublicKey`'s default), the all-zero base message and the signature
of zero bytes (`Falcon512.Sig`'s default); the fallback forgery of the converted forgery
headlines. -/
instance convertedBase_inhabited : Inhabited (convertedBase G C hmsg).MUForgery :=
  ⟨(default, fun _ => 0, default)⟩

/-- **Unforgeability with respect to insider corruption (BKM06 Definition 7) of the converted
Falcon-512 ring signature from zero knowledge, simulation extraction and MU-EUF-CMA^corr**
(`RingSignature.Insider.insiderForgeProb_le_zk_muEufProb` at
`Configuration.RingArgument.ringArgumentFacts`; no ring-binding base message needed): for a signer
whose signatures carry the drawn salt (`hG`), with correctness error `εc` (`hcorr`), and an
adversary with the schedule bound `S`, `w`, `P'` (`hS`), the forgery probability is at most the
success of the zero-knowledge route's multi-user forger `zkForger` (no refusals predicted, the
public value of a signature its salt) with `zkQ'` requests, plus the sealed setting's
zero-knowledge error at completeness error `0` (`strategy_err`), the sealed simulation-extraction
error `Sealed.simExtractionErrorQROM`, the sealed verifier's knowledge error at `ringDbBound` and
`t + Q · q + kq` queries, and `2Q · εc`. This holds for every fallback forgery `f₀`; the headline
`convertedScheme.insiderForgeProb_le` is its instance at `default`. -/
theorem convertedScheme.insiderForgeProb_le_of (hG : G.CarriesSalt) {εc : ℝ≥0∞}
    (hcorr : (convertedBase G proofSystem hmsg).CorrectWithin εc) {n t : ℕ} [NeZero n]
    (A : InsiderAdversary (convertedScheme G proofSystem hmsg) n (OracleView.queriesOnly _ _) t)
    (Q : ℕ) (f₀ : (convertedBase G proofSystem hmsg).MUForgery)
    {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') :
    haveI := convertedSealedProof_nonempty proofSystem G hmsg
    insiderForgeProb A Q ≤
      Signature.muEufProb
          (Insider.zkForger A (wit := (convertedV proofSystem G hmsg).wit)
            (convertedBase G proofSystem hmsg).noRefusal Prod.fst Q
            (Insider.zkPsim (convertedV_zkFacts proofSystem G hmsg).emptyTest
              (convertedSim proofSystem G hmsg) none)
            (convertedExtL proofSystem G hmsg) (ringArg G proofSystem hmsg).verifier.kq f₀)
          (Insider.zkQ' A (convertedV_zkFacts proofSystem G hmsg).emptyTest
            (convertedSim proofSystem G hmsg) none Q S w P') +
        ENNReal.ofReal
          ((Sealed.setting (configurationAt G) (configurationAt_facts G hmsg)
            proofSystem).model.zkError 0 t Q) +
        Sealed.simExtractionErrorQROM (configurationAt G) (configurationAt_facts G hmsg) proofSystem
          t Q +
        (ringArg G proofSystem hmsg).verifier.knowledgeError
          ((configurationAt G).ringDbBound (configurationAt_facts G hmsg) proofSystem)
          (t + Q * (convertedScheme G proofSystem hmsg).q +
            (ringArg G proofSystem hmsg).verifier.kq) +
        2 * Q * εc := by
  have := convertedSealedProof_nonempty proofSystem G hmsg
  have facts := RingArgument.ringArgumentFacts (configurationAt G) (configurationAt_facts G hmsg)
    (configurationAt_sealedFacts G) proofSystem (configurationAt G).strategy
    (convertedV_zkFacts proofSystem G hmsg).emptyTest.isNil none
  rw [strategy_err] at facts
  exact RingSignature.Insider.insiderForgeProb_le_zk_muEufProb A
    (convertedV_zkFacts proofSystem G hmsg).emptyTest (falconBaseSigner_oracleFree G _)
    (falconBaseSigner_pubOfCoins G _ hG) (falconBaseSigner_refusalOfCoins G _) hcorr
    (convertedV_zkFacts proofSystem G hmsg).zkRingHyps facts
    _ (fun x D => SPBCS.coe_dbExtractBitsList _ _ x D) Q f₀ hS

/-- **Unforgeability with respect to insider corruption (BKM06 Definition 7) of the converted
Falcon-512 ring signature from zero knowledge, simulation extraction and MU-EUF-CMA^corr**: the
bound of `convertedScheme.insiderForgeProb_le_of` at the default fallback forgery. -/
@[headline]
theorem convertedScheme.insiderForgeProb_le (hG : G.CarriesSalt) {εc : ℝ≥0∞}
    (hcorr : (convertedBase G proofSystem hmsg).CorrectWithin εc) {n t : ℕ} [NeZero n]
    (A : InsiderAdversary (convertedScheme G proofSystem hmsg) n (OracleView.queriesOnly _ _) t)
    (Q : ℕ) {S w P' : ℕ} (hS : GameAdversary.ScheduleLE A S w P') :
    haveI := convertedSealedProof_nonempty proofSystem G hmsg
    insiderForgeProb A Q ≤
      Signature.muEufProb
          (Insider.zkForger A (wit := (convertedV proofSystem G hmsg).wit)
            (convertedBase G proofSystem hmsg).noRefusal Prod.fst Q
            (Insider.zkPsim (convertedV_zkFacts proofSystem G hmsg).emptyTest
              (convertedSim proofSystem G hmsg) none)
            (convertedExtL proofSystem G hmsg) (ringArg G proofSystem hmsg).verifier.kq
            (default : (convertedBase G proofSystem hmsg).MUForgery))
          (Insider.zkQ' A (convertedV_zkFacts proofSystem G hmsg).emptyTest
            (convertedSim proofSystem G hmsg) none Q S w P') +
        ENNReal.ofReal
          ((Sealed.setting (configurationAt G) (configurationAt_facts G hmsg)
            proofSystem).model.zkError 0 t Q) +
        Sealed.simExtractionErrorQROM (configurationAt G) (configurationAt_facts G hmsg) proofSystem
          t Q +
        (ringArg G proofSystem hmsg).verifier.knowledgeError
          ((configurationAt G).ringDbBound (configurationAt_facts G hmsg) proofSystem)
          (t + Q * (convertedScheme G proofSystem hmsg).q +
            (ringArg G proofSystem hmsg).verifier.kq) +
        2 * Q * εc :=
  convertedScheme.insiderForgeProb_le_of G hmsg hG hcorr A Q default hS

end GordieHowe.Falcon512.Ring.Carrier.V2QParams
