-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.RingForgerZK
public import GordieHowe.Applications.Ring.Instance.SPBCSArgument

@[expose] public section

/-!
# The zero-knowledge route at the spBCS argument

The converted (zero-knowledge and simulation-extraction) route of
`GordieHowe/Applications/Ring/RingInsider.lean` and `RingForgerZK.lean`, stated over an argument, at
the spBCS argument `SPBCS.toArgument` with the verifier's query count `kqOf Mg nr b b` and the
decision `SPBCS.decAcceptedQ`; its ring proof system is `Argument.ringProofSystem` there.

- `encProver`: the compiled honest prover (the argument's prover).
- `SPBCS.RingSimulator`, `RingArgument`: the honest-verifier zero-knowledge simulator of a
  compiled IOP and the proof-system side of the route (simulator, round-by-round extractor, test of
  the statements of the empty ring, fallback forgery).
- `zkRouteTerm`, `zkRouteForger`, `zkRouteRequests`, `ringZkError`, `ringSimExtError`: the route's
  objects at the spBCS argument: the extraction forger's term, the multi-user forger, its requests,
  the zero-knowledge error and the simulation-extraction error at the slot constant.

The theorems of the route are the generic ones (`insiderForgeProb_le_zk`,
`insiderForgeProb_le_zk_muEufProb`) at the spBCS argument, with its properties from
`GordieHowe/Applications/Ring/Instance/SPBCSArgument.lean`.
-/

namespace GordieHowe

namespace RingSignature.Insider

open GordieHowe.QROM GordieHowe.SPBCS IOP SPTerm Signature
open scoped ENNReal NNReal

section SPBCS

variable {k kN kS L e N n t : ℕ} {TS : Signature.SchemeTypes} {RMsg : Type} [DecidableEq TS.PK]
  {B : BaseSigner (Bits (queryBits k kN kS L)) (XOut k e) N TS RMsg}
  {ι : Type} {τ : SPTerm ι} {Mg : Merges τ} {nr : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (nr j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)]
  {γ : GrindRoles nr} {X₀ Wit₀ : Type} (M : SPBCS Mg (withGrindingP P γ) X₀ k kN kS L e)
  (Λ : SiteLayout Mg) {b : ℕ} [∀ j i, Fintype ((M.comp j).MessageWrite i)]
  (E : (j : ι) → (M.comp j).Encoder) {Vr : X₀ → FullTr P τ → Bool}
  {Qs : ∀ x, M.IOPQueries (withGrindingV Vr γ) x} (hb : M.FormatBounds Qs b b)
  (Gs : Internal.GrindSearch M) {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  (honest : Wit₀ → R → CausalProver P τ X₀)

/-- **The compiled honest prover at the program's statements**: the spBCS prover `niProver`
grinding over `honest` with the honest search `Gs`, with proofs in the format `b`, run through
`queryEncoding` (the prover of `SPBCS.toArgument`). -/
abbrev encProver :
    NARG.Prover (Bits (queryBits k kN kS L)) (XOut k e) X₀ Wit₀ (M.Response b)
      (SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R)) :=
  ((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) Gs E hb).mapOutput some).encode
    queryEncoding

variable (Qs) in
/-- **An honest-verifier zero-knowledge simulator of the compiled argument** for `relH` at error
`δ` (`IOP.CausalHVZK`, the paper's `def:zk` for composites): encoders whose columns ignore the
nonce, the views of the composite without grinding, the view encoder of their views with grinding
(`CausalViews.withGrinding`), the joint simulator of the public part `pub` of a statement on the
views without grinding, and the preimage samplers of the challenge samplers. `Pub` and `pub` are
parameters. -/
structure _root_.GordieHowe.SPBCS.RingSimulator (relH : Set (X₀ × Wit₀)) {Pub : Type}
    (pub : X₀ → Pub) (δ : NNReal) where
  /-- The encoders' columns ignore the nonce. -/
  hc : ColsIgnoreNonce E
  /-- The views of the composite without grinding. -/
  MV₀ : CausalViews P τ
  /-- The view encoder of the views with grinding. -/
  VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)
  /-- The joint simulator. -/
  Sim : CausalJointSimulator MV₀ Pub
  /-- The preimage samplers. -/
  T : M.Preimages
  /-- Honest-verifier zero knowledge at error `δ`. -/
  hvzk : CausalHVZK MV₀ relH honest pub Sim δ

section Grinding

variable {M₀ : SPBCS Mg P X₀ k kN kS L e} [∀ j i, Fintype ((M₀.comp j).MessageWrite i)]
  (S : M₀.Grinding γ) (E₀ : (j : ι) → (M₀.comp j).Encoder) (Qs₀ : ∀ x, M₀.IOPQueries Vr x)
  (honest₀ : Wit₀ → R → CausalProver P τ X₀)

/-- **An honest-verifier zero-knowledge simulator of the compiled argument of a grinding** for
`relH` at error `δ` (`IOP.CausalHVZK`, the paper's `def:zk` for composites): the views of the
composite without grinding, the view encoder of the model without grinding, the joint simulator of
the public part `pub` of a statement on the views without grinding, and the preimage samplers of
the challenge samplers of `S`. `Pub` and `pub` are parameters. -/
structure _root_.GordieHowe.SPBCS.Grinding.RingSimulator (relH : Set (X₀ × Wit₀)) {Pub : Type}
    (pub : X₀ → Pub) (δ : NNReal) where
  /-- The views of the composite without grinding. -/
  MV₀ : CausalViews P τ
  /-- The view encoder of the model without grinding. -/
  VE₀ : M₀.ViewEncoder E₀ Qs₀ MV₀
  /-- The joint simulator. -/
  Sim : CausalJointSimulator MV₀ Pub
  /-- The preimage samplers. -/
  T : S.Preimages
  /-- Honest-verifier zero knowledge at error `δ`. -/
  hvzk : CausalHVZK MV₀ relH honest₀ pub Sim δ

variable {S E₀ Qs₀ honest₀} in
/-- **The simulator at the compiled model**: the encoders with grinding, whose columns ignore the
nonce (`colsIgnoreNonce_withGrinding`), and the view encoder with grinding
(`ViewEncoder.withGrinding`). -/
def _root_.GordieHowe.SPBCS.Grinding.RingSimulator.toRingSimulator {relH : Set (X₀ × Wit₀)}
    {Pub : Type} {pub : X₀ → Pub} {δ : NNReal}
    (sim : S.RingSimulator E₀ Qs₀ honest₀ relH pub δ) :
    SPBCS.RingSimulator S.model (S.encoders E₀) (fun x => (Qs₀ x).withGrinding γ S) honest₀ relH
      pub δ :=
  ⟨M₀.colsIgnoreNonce_withGrinding γ S E₀, sim.MV₀, sim.VE₀.withGrinding γ S, sim.Sim, sim.T,
    sim.hvzk⟩

end Grinding

variable (Qs) in
/-- **The proof-system side of the zero-knowledge route**: the zero-knowledge simulator
`simulator`, a round-by-round extractor `extractor` for `rel`, the decided test of the statements
of the empty ring at `stmt` (the route's simulator answers a request on the empty ring without
reading it), and the forgery `forgery₀` the multi-user forger outputs where extraction fails. -/
structure RingArgument (stmt : RingStmt B → X₀) (relH : Set (X₀ × Wit₀)) {WitK : Type}
    (rel : Set (X₀ × WitK)) {Pub : Type} (pub : X₀ → Pub) (δ : NNReal) where
  /-- The zero-knowledge simulator. -/
  simulator : SPBCS.RingSimulator M E Qs honest relH pub δ
  /-- The round-by-round extractor. -/
  extractor : GordieHowe.IOP.RBRKnowledgeExtractor rel (withGrindingV Vr γ)
  /-- The test of the statements of the empty ring. -/
  emptyTest : EmptyRingTest stmt
  /-- The fallback forgery. -/
  forgery₀ : B.MUForgery

variable (stmt : RingStmt B → X₀) (check : RingStmt B → Bool)
  (input : RingStmt B → RingWit B → Option Wit₀) (adm : KeyRing B.PK N → Prop) [DecidablePred adm]
  {relH : Set (X₀ × Wit₀)} {WitK : Type} {rel : Set (X₀ × WitK)}

-- `set_option hygiene false`: the notation names the section variables `M`, `Λ`, …
set_option hygiene false in
local notation "𝒫" => (M.toArgument Λ E hb Gs honest (kqOf Mg nr b b)).ringProofSystem
  (fun h => M.decAcceptedQ hb h) stmt check input

variable [Fintype TS.PK] [Fintype RMsg] [DecidableEq RMsg] [Fintype TS.BSig] [DecidableEq TS.BSig]
  [Fintype TS.Pub] [DecidableEq TS.Pub] [Fintype TS.KeyCoins] [DecidableEq TS.KeyCoins]
  [Nonempty TS.KeyCoins] [Fintype TS.Coins] [DecidableEq TS.Coins] [Nonempty TS.Coins]

variable {M Λ E hb Gs honest stmt check input adm}

variable (A : InsiderAdversary (ofBase B 𝒫 adm) n
    (OracleView.queriesOnly (Bits (queryBits k kN kS L)) (XOut k e)) t)
  [Nonempty B.Msg] [Nonempty B.Pub] [DecidableEq X₀]

/-- **The extraction forger's term at the spBCS argument** (`zkForgerTerm` at
`SPBCS.toArgument … (kqOf Mg nr b b)`, the simulator with grinding `niGrindSimulatorProg` aborting
with no proof on the statements of the empty ring, and the database extractor
`dbExtractBits Ext`). -/
noncomputable abbrev zkRouteTerm [Nonempty B.BSig] (ert : EmptyRingTest stmt)
    (wit : RingStmt B → WitK → RingWit B)
    (refuses : KeyRing B.PK N → ℕ → B.Msg → B.Coins → Prop) [B.DecidableRefusal refuses]
    (pubOf : B.Coins → B.Pub) {MV₀ : CausalViews P τ} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ))
    {Pub : Type} (pub : X₀ → Pub) (Sim : CausalJointSimulator MV₀ Pub)
    (T : M.Preimages) (Ext : CausalExtractor (withGrindingP P γ) τ X₀ WitK) (Q : ℕ) : ℝ≥0∞ :=
  zkForgerTerm (Ar := M.toArgument Λ E hb Gs honest (kqOf Mg nr b b))
    (dec := fun h => M.decAcceptedQ hb h) (stmt := stmt) (check := check) (input := input) A ert
    wit refuses pubOf (M.niGrindSimulatorProg Λ VE.toViewRead b Gs pub Sim T) none
    (M.dbExtractBits Ext) Q

/-- **The multi-user forger of the zero-knowledge route** (`zkForger` at the spBCS argument, the
simulator `zkPsim` of `G.simulator` aborting on `G`'s test of the empty ring, the extractor
`G.extractor.Ext` with the decoding `wit`, and the fallback `G.forgery₀`).

Running time: that of `zkForger` (its paragraph) at the simulator `zkPsim`, the extractor
`G.extractor.Ext` and the fallback `G.forgery₀`. The bound `0` on oracle queries is the result
type's (`MUAdversary`). The local computation is argued here, not proved in Lean. -/
noncomputable abbrev zkRouteForger [NeZero n] [Nonempty M.NIProof]
    (wit : RingStmt B → WitK → RingWit B) {Pub : Type}
    {pub : X₀ → Pub} {δ : NNReal} (G : RingArgument M E Qs honest stmt relH rel pub δ)
    (refuses : KeyRing B.PK N → ℕ → B.Msg → B.Coins → Prop) [B.DecidableRefusal refuses]
    (pubOf : B.Coins → B.Pub) (Q : ℕ) :
    MUAdversary (SignOracle.ring B) n (OracleView.queriesOnly (Bits (queryBits k kN kS L))
      (XOut k e)) 0 :=
  haveI : Nonempty B.BSig := ⟨G.forgery₀.2.2⟩
  zkForger (Ar := M.toArgument Λ E hb Gs honest (kqOf Mg nr b b))
    (dec := fun h => M.decAcceptedQ hb h) (stmt := stmt) (check := check) (input := input) A
    (wit := wit) refuses pubOf Q
    (zkPsim G.emptyTest (M.niGrindSimulatorProg Λ G.simulator.VE.toViewRead b Gs pub
      G.simulator.Sim G.simulator.T) none)
    (M.dbExtractBitsList G.extractor.Ext) (kqOf Mg nr b b) G.forgery₀

/-- **The multi-user requests of the zero-knowledge route's forger** (`zkQ'` at the spBCS
argument). The adversary argument fixes the proof system and the query budget and is otherwise not
read. -/
noncomputable abbrev zkRouteRequests [NeZero n] [Nonempty M.NIProof]
    (_A : InsiderAdversary (ofBase B 𝒫 adm) n
      (OracleView.queriesOnly (Bits (queryBits k kN kS L)) (XOut k e)) t)
    {Pub : Type} {pub : X₀ → Pub} {δ : NNReal}
    (G : RingArgument M E Qs honest stmt relH rel pub δ) (Q S w P' : ℕ) : ℕ :=
  zkQ' (Ar := M.toArgument Λ E hb Gs honest (kqOf Mg nr b b))
    (dec := fun h => M.decAcceptedQ hb h) (stmt := stmt) (check := check) (input := input) _A
    G.emptyTest (M.niGrindSimulatorProg Λ G.simulator.VE.toViewRead b Gs pub G.simulator.Sim
      G.simulator.T) none
    Q S w P'

/-- **The zero-knowledge error of the route** (`SPBCS.zkError` at `t` queries and `Q`
requests). -/
noncomputable abbrev ringZkError (M : SPBCS Mg (withGrindingP P γ) X₀ k kN kS L e) (δ : NNReal)
    (t Q : ℕ) :
    ENNReal :=
  ENNReal.ofReal (M.zkError δ t Q)

/-- **The simulation-extraction error of the route** at the slot constant
(`SPBCS.simExtractionErrorSlot` at the query count of the simulator with grinding, the extractor's
largest error, the adversary's query budget `t` and `Q` requests). The adversary argument fixes the
proof system and the query budget and is otherwise not read. -/
noncomputable abbrev ringSimExtError [NeZero n] [Nonempty M.NIProof]
    (_A : InsiderAdversary (ofBase B 𝒫 adm) n
      (OracleView.queriesOnly (Bits (queryBits k kN kS L)) (XOut k e)) t)
    {Pub : Type} {pub : X₀ → Pub} {δ : NNReal}
    (G : RingArgument M E Qs honest stmt relH rel pub δ) (Q : ℕ) : ENNReal :=
  M.simExtractionErrorSlot (kqOf Mg nr b b) (maxError G.extractor.ε)
    (M.niGrindSimulatorProg Λ G.simulator.VE.toViewRead b Gs pub G.simulator.Sim
      G.simulator.T).q t Q

end SPBCS

end RingSignature.Insider

end GordieHowe
