-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.SealedZK
public import GordieHowe.SPBCS.ZeroKnowledgeROMProver
public import GordieHowe.SPBCS.ZeroKnowledgeSampler

@[expose] public section

/-!
# The sealed spBCS prover and simulator programs

The prover program `niProver` and the simulator program `niGrindSimulatorBounded` followed by the seal program
(`NARG.Prover.post`, `NARG.Simulator.post`): on a bounded proof, the seal program over the
compiler's oracle (`sealProgB`), read as a sealed proof by `SealedProof.ofBounded`; on a refused
proof query, nothing (`sealProgOpt`). Run through `queryEncoding` they are the sealed prover and
simulator functions of `GordieHowe/SPBCS/SealedZK.lean` (`toFn_encode_niProver_sealed`,
`toFn_encode_niGrindSimulator_sealed`), so the zero-knowledge theorems of the sealed argument hold at the
programs, at the errors of the unsealed argument: `everlastingZeroKnowledge_qrom_sealed`
(`zkError δ`) and `everlastingZeroKnowledge_rom_sealed` (`zkErrorROM δ`).
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm
open scoped ENNReal NNReal BigOperators

variable {ι : Type} {k kN kS L e : ℕ} {t : SPTerm ι}

section Seal

variable {Mg : Merges t} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {X : Type}
  (M : SPBCS Mg P X k kN kS L e) (z : t.Leaf) (B : ℕ)

/-- **The sealed proof of a bounded proof and a digest**: the proof and the digest as its seal,
the claim map of the sealed prover's output. -/
def SealedProof.ofBounded {M : SPBCS Mg P X k kN kS L e} {B : ℕ} (p : M.BProof B × Digest k) :
    M.SealedProof :=
  ⟨p.1.val, p.2⟩

/-- **The seal program on a bounded proof**: the proof with its seal. -/
def sealProgB (x : X) (π : M.BProof B) :
    GordieHowe.OracleProg (Query k kN kS L) (Out k e) (M.BProof B × Digest k) :=
  (M.sealProg z x π.1).mapOutput fun d => (π, d)

/-- **The seal program on a response**: nothing on a refused proof query. -/
def sealProgOpt (x : X) : Option (M.BProof B) →
    GordieHowe.OracleProg (Query k kN kS L) (Out k e) (Option (M.BProof B × Digest k))
  | none => .pure none
  | some π => (M.sealProgB z B x π).mapOutput some

theorem sealProgB_queriesLE (x : X) (π : M.BProof B) :
    (M.sealProgB z B x π).QueriesLE (sealQueries (Mg := Mg) (n := n)) :=
  (M.sealProg_queriesLE z x π.1).mapOutput _

/-- **The seal program after the prover posts the prover's proof with its seal**
(`run_sealProg`). -/
theorem prove_post_sealProgB {Wit C : Type}
    (Pv : NARG.Prover (Query k kN kS L) (Out k e) X Wit (M.BProof B) C)
    (h : Query k kN kS L → Out k e) (x : X) (w : Wit) (c : C) :
    (Pv.post (M.sealProgB z B) (M.sealProgB_queriesLE z B)).toFn.prove h x w c =
      (Pv.toFn.prove h x w c, M.sealOf z h x (Pv.toFn.prove h x w c).1) := by
  rw [NARG.Prover.toFn_post]
  simp only [NARG.ProverFn.post, sealProgB, GordieHowe.OracleProg.run_mapOutput, run_sealProg]

/-- **The claim of the sealed prover's output is the honest sealing of the prover's proof**: the
seal program posts the digest of the oracle's answer at the seal input
(`prove_post_sealProgB`). -/
theorem ofBounded_prove_post_sealProgB {Wit C : Type}
    (Pv : NARG.Prover (Query k kN kS L) (Out k e) X Wit (M.BProof B) C)
    (h : Query k kN kS L → Out k e) (x : X) (w : Wit) (c : C) :
    SealedProof.ofBounded
        ((Pv.post (M.sealProgB z B) (M.sealProgB_queriesLE z B)).toFn.prove h x w c) =
      M.sealProof z h x (Pv.toFn.prove h x w c).val := by
  rw [M.prove_post_sealProgB z B]
  rfl

theorem sealProgOpt_queriesLE (x : X) (r : Option (M.BProof B)) :
    (M.sealProgOpt z B x r).QueriesLE (sealQueries (Mg := Mg) (n := n)) := by
  cases r with
  | none => exact GordieHowe.OracleProg.QueriesLE.pure _ _
  | some π => exact (M.sealProgB_queriesLE z B x π).mapOutput _

/-- **The seal post-processing is the seal program on the decoded oracle.** -/
theorem run_sealPost_eq (x : X) (r : M.Response B)
    (H : Bits (queryBits k kN kS L) → XOut k e) :
    (M.sealPost z B x r).run H = (M.sealProgOpt z B x r).run (chainOracle H) := by
  cases r with
  | none => rfl
  | some π =>
    rw [run_sealPost]
    simp only [sealProgOpt, sealProgB, GordieHowe.OracleProg.run_mapOutput, run_sealProg]

end Seal

section Programs

variable {Mg : Merges t} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {γ : GrindRoles n} {X : Type}
  {M : SPBCS Mg (withGrindingP P γ) X k kN kS L e} [∀ j i, Fintype ((M.comp j).MessageWrite i)]
  (Λ : SiteLayout Mg) {E : (j : ι) → (M.comp j).Encoder} (hc : ColsIgnoreNonce E)
  {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x}
  {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) {B : ℕ} (hb : M.FormatBounds Qs B B) (G : Internal.GrindSearch M)
  {Wit R : Type} [Fintype R] [Nonempty R] (honest : Wit → R → CausalProver P t X) {Pub : Type}
  (pub : X → Pub) {Sim : CausalJointSimulator MV₀ Pub} (T : M.Preimages) {rel : Set (X × Wit)} {δ : ℝ≥0}
  (z : t.Leaf)

include VE hc in
/-- **The sealed prover program run through `queryEncoding` is the sealed prover function**, for
every causal prover `prv` of the composite with grinding. -/
theorem toFn_encode_niProver_sealed (prv : Wit → R → CausalProver (withGrindingP P γ) t X) :
    ((((Internal.niProverOf M Λ prv G E hb).post (M.sealProgB z B) (M.sealProgB_queriesLE z B)).mapOutput
      some).encode queryEncoding).toFn =
      (M.niProverZKM B prv G E Qs).post (M.sealPost z B) := by
  have h0 := M.toFn_encode_niProver Λ prv G E hc VE hb
  have hp : ∀ H x w a,
      ((((Internal.niProverOf M Λ prv G E hb).post (M.sealProgB z B) (M.sealProgB_queriesLE z B)).mapOutput
        some).encode queryEncoding).toFn.prove H x w a =
      ((M.niProverZKM B prv G E Qs).post (M.sealPost z B)).prove H x w a := by
    intro H x w a
    rw [← h0]
    change _ = (M.sealPost z B x _).run H
    rw [NARG.Prover.toFn_encode_prove, NARG.Prover.toFn_mapOutput_prove, NARG.Prover.toFn_post,
      NARG.Prover.toFn_encode_prove, NARG.Prover.toFn_mapOutput_prove, run_sealPost_eq]
    simp only [NARG.ProverFn.post, sealProgOpt, GordieHowe.OracleProg.run_mapOutput,
      decode_queryEncoding]
  unfold NARG.Prover.toFn
  congr 1
  funext H x w a
  exact hp H x w a

/-- **The sealed simulator program run through `queryEncoding` is the sealed simulator
function.** -/
theorem toFn_encode_niGrindSimulator_sealed :
    (((Internal.niSimulatorOf VE Λ hb G pub Sim T).post (M.sealProgOpt z B)
      (M.sealProgOpt_queriesLE z B)).encode queryEncoding).toFn =
      (niGrindSimulator VE.toViewRead B G pub Sim T).post (M.sealPost z B) := by
  have h0 := toFn_niGrindSimulatorProg (M := M) Λ VE.toViewRead B G pub Sim T
  rw [← M.encode_niGrindSimulatorBounded Λ E VE hb G pub Sim T] at h0
  have hrun : ∀ H x c,
      (((Internal.niSimulatorOf VE Λ hb G pub Sim T).post (M.sealProgOpt z B)
        (M.sealProgOpt_queriesLE z B)).encode queryEncoding).toFn.run H x c =
      ((niGrindSimulator VE.toViewRead B G pub Sim T).post (M.sealPost z B)).run H x c := by
    intro H x c
    rw [← h0]
    simp only [NARG.SimulatorFn.post]
    rw [NARG.Simulator.toFn_encode_run, NARG.Simulator.toFn_post, NARG.Simulator.toFn_encode_run,
      run_sealPost_eq]
    simp only [NARG.SimulatorFn.post, decode_queryEncoding]
    congr 2
    rw [← decode_queryEncoding]
    exact (NARG.OracleEncoding.decode_reprogram queryEncoding H _).symm
  unfold NARG.Simulator.toFn
  congr 1
  funext H x c
  exact hrun H x c

include hc in
/-- **Everlasting zero knowledge of the sealed spBCS argument in the QROM** at the prover and
simulator programs (`PrivacyGuarantees.zeroKnowledge` for the sealed argument), at the error
`zkError δ` of the unsealed argument (`everlastingZeroKnowledge_sealed`). -/
theorem everlastingZeroKnowledge_qrom_sealed [DecidablePred (· ∈ rel)] [DecidableEq R]
    (hz : 0 < n z.label)
    {X' W' : Type} [Fintype X'] [DecidableEq X'] [Fintype W'] [DecidableEq W'] (fx : X' → X)
    (fw : W' → Wit) (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    GordieHowe.NARG.QROM.EverlastingZeroKnowledge (fun x w => (fx x, fw w) ∈ rel) queryEncoding
      (((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb).post (M.sealProgB z B)
        (M.sealProgB_queriesLE z B)).comap fx fw)
      (PMF.uniformOfFintype _)
      (((Internal.niSimulatorOf VE Λ hb G pub Sim T).post (M.sealProgOpt z B)
        (M.sealProgOpt_queriesLE z B)).comap fx)
      (M.zkError δ) := by
  classical
  apply EverlastingZeroKnowledgePure.everlastingZeroKnowledge
  rw [NARG.Prover.mapOutput_comap, NARG.Prover.encode_comap, NARG.Simulator.encode_comap,
    NARG.Prover.toFn_comap, NARG.Simulator.toFn_comap,
    toFn_encode_niProver_sealed Λ hc VE hb G z, toFn_encode_niGrindSimulator_sealed Λ VE hb G pub T z]
  exact everlastingZeroKnowledge_sealed VE B G honest pub T z hz fx fw hc hvzk

include hc in
/-- **Everlasting zero knowledge of the sealed spBCS argument in the classical random-oracle
model** at the prover and simulator programs (`PrivacyGuarantees.zeroKnowledgeROM` for the sealed
argument), at the error `zkErrorROM δ` of the unsealed argument. -/
theorem everlastingZeroKnowledge_rom_sealed [DecidablePred (· ∈ rel)]
    (hz : 0 < n z.label)
    (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    NARG.ROM.EverlastingZeroKnowledge (fun x w => (x, w) ∈ rel)
      ((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb).post (M.sealProgB z B)
        (M.sealProgB_queriesLE z B))
      (PMF.uniformOfFintype _)
      ((Internal.niSimulatorOf VE Λ hb G pub Sim T).post (M.sealProgOpt z B)
        (M.sealProgOpt_queriesLE z B))
      (M.zkErrorROM δ) := by
  refine NARG.ROM.EverlastingZeroKnowledge.of_encode queryEncoding ?_
  rw [toFn_encode_niProver_sealed Λ hc VE hb G z,
    toFn_encode_niGrindSimulator_sealed Λ VE hb G pub T z]
  exact everlastingZeroKnowledge_rom_games_sealed VE B G honest pub T z hz hc hvzk

include hc in
/-- **Everlasting zero knowledge of the sealed spBCS argument at drawn witnesses** (QROM, the
prover and simulator functions): `everlastingZeroKnowledge_of_sampler` for the sealed pair, at
`zkError δ tq Q + Q · η`. -/
theorem everlastingZeroKnowledge_of_sampler_sealed (hz : 0 < n z.label) {U : Type}
    (D : WitnessSampler U Wit) {relU : Set (X × U)} [DecidablePred (· ∈ relU)] {η : ℝ≥0}
    (hD : D.MissesAtMost rel relU η)
    {X' W' : Type} [Fintype X'] [DecidableEq X'] [Fintype W'] [DecidableEq W'] (fx : X' → X)
    (fw : W' → U) (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    EverlastingZeroKnowledgePure (fun x u => (fx x, fw u) ∈ relU)
      (((M.niProverZKM B (drawProver (fun w r => (honest w r).withGrinding γ) D.draw) G E
        Qs).post (M.sealPost z B)).comap fx fw)
      (PMF.uniformOfFintype _)
      (((niGrindSimulator VE.toViewRead B G pub Sim T).post (M.sealPost z B)).comap fx)
      (fun tq Q => M.zkError δ tq Q + Q * η) := by
  have hcl := SliceClose.of_draw (e := M.drawCoinsEquiv D.Coins R)
    (P' := (M.niProverZKM B (drawProver (fun w r => (honest w r).withGrinding γ) D.draw) G E
      Qs).post (M.sealPost z B))
    (fun _ _ _ _ _ _ => rfl)
    (((sliceCloseAt VE B G honest pub T hc hvzk).post (M.sealPost z B)).sliceClose) hD
  have hloc := (saltedLocal B G VE (drawProver honest D.draw) pub Sim T).post (M.sealPost z B)
    (fun H x w c O O' hO => M.sealPost_congr z B hz x
      (fun π hπ => niProverZKM_salt B G (drawProver honest D.draw) H x w c π hπ) hO)
    (fun H x s O O' hO => M.sealPost_congr z B hz x
      (fun π hπ => niGrindSimulator_salt VE B G pub T H x s π hπ) hO)
  have hzk := everlastingZeroKnowledgePure_of_sliceClose _ _ _ _ _ (hloc.comap fx fw)
    (hcl.comap fx fw)
  refine EverlastingZeroKnowledgePure.mono hzk fun tq Q => ?_
  unfold SPBCS.zkError
  have hsalt : (Fintype.card (FiatShamirSalt kS) : ℝ) = 2 ^ (8 * kS) := by
    rw [show Fintype.card (FiatShamirSalt kS) = 2 ^ (8 * kS) from Out.card_digest]
    push_cast
    ring
  have hsqrt : √(Fintype.card (FiatShamirSalt kS) : ℝ) = 2 ^ (4 * kS) := by
    rw [hsalt, show 8 * kS = 4 * kS * 2 by ring, pow_mul, Real.sqrt_sq (by positivity)]
  have hE := M.expect_oneProofBound_le δ
  rw [hsqrt, hsalt, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty]
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hE hQ]

include hc in
/-- **Zero knowledge of the sealed spBCS argument at witnesses drawn by a sampler** at the prover
and simulator programs (`PrivacyGuarantees.zeroKnowledgeOfSampler` for the sealed argument), at
`zkError δ tq Q + Q · η`. -/
theorem zeroKnowledgeOfSampler_sealed (hz : 0 < n z.label) {U : Type} (D : WitnessSampler U Wit)
    [DecidableEq (DrawnCoins D.Coins R)] {relU : Set (X × U)} {η : ℝ≥0}
    (hD : D.MissesAtMost rel relU η) (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    EverlastingZeroKnowledgeOfFinite
      ((Internal.niProverOf M Λ (drawProver (fun w r => (honest w r).withGrinding γ) D.draw) G E hb).post
        (M.sealProgB z B) (M.sealProgB_queriesLE z B))
      ((Internal.niSimulatorOf VE Λ hb G pub Sim T).post (M.sealProgOpt z B)
        (M.sealProgOpt_queriesLE z B))
      relU (fun tq Q => M.zkError δ tq Q + Q * η) := by
  intro X' W' _ _ _ _ fx fw
  classical
  apply EverlastingZeroKnowledgePure.everlastingZeroKnowledge
  rw [NARG.Prover.mapOutput_comap, NARG.Prover.encode_comap, NARG.Simulator.encode_comap,
    NARG.Prover.toFn_comap, NARG.Simulator.toFn_comap,
    toFn_encode_niProver_sealed Λ hc VE hb G z,
    toFn_encode_niGrindSimulator_sealed Λ VE hb G pub T z]
  exact everlastingZeroKnowledge_of_sampler_sealed (VE := VE) (honest := honest) (pub := pub)
    (T := T) (z := z) hc G hz D hD fx fw hvzk

end Programs

end GordieHowe.SPBCS
