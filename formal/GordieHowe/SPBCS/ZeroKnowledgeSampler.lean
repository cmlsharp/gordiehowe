-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.ProverProg
public import GordieHowe.SPBCS.WitnessSampler

@[expose] public section

/-!
# Zero knowledge of the spBCS compiler at witnesses drawn by the prover

Zero knowledge of the spBCS compiler when the prover draws its witness with a witness sampler
(`WitnessSampler`), at the error of `everlastingZeroKnowledge` plus `Q · η`
(`GordieHowe/SPBCS/WitnessSampler.lean`).
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM
open scoped ENNReal NNReal BigOperators

variable {ι : Type} {k kN kS L e : ℕ} {t : SPTerm ι}

section

variable {Mg : Merges t} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {γ : GrindRoles n} {X : Type}
  {M : SPBCS Mg (withGrindingP P γ) X k kN kS L e} (Λ : SiteLayout Mg)

variable [∀ j i, Fintype ((M.comp j).MessageWrite i)]

open Classical in
/-- **Everlasting zero knowledge of the spBCS compiler at drawn witnesses** (QROM): the zero
knowledge of `everlastingZeroKnowledge` when each proof query `(x, u)` of
`relU` is answered at a witness the prover draws with the sampler `D`, which misses `rel` with
probability at most `η` (`hD`): the honest prover with grinding of
`drawProver honest D.draw` against the simulator `niGrindSimulator`, with error
`zkError δ tq Q + Q · η` (`GordieHowe.QROM.SliceClose.of_draw`). -/
theorem everlastingZeroKnowledge_of_sampler {E : (j : ι) → (M.comp j).Encoder}
    {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x}
    {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) (B : ℕ) (G : Internal.GrindSearch M) {Wit R U : Type} [Fintype R]
    [Nonempty R] {honest : Wit → R → CausalProver P t X} {Pub : Type} {pub : X → Pub}
 {Sim : CausalJointSimulator MV₀ Pub}
    (T : M.Preimages) {rel : Set (X × Wit)} {δ : ℝ≥0}
    (D : WitnessSampler U Wit) {relU : Set (X × U)} {η : ℝ≥0} (hD : D.MissesAtMost rel relU η)
    {X' W' : Type} [Fintype X'] [DecidableEq X'] [Fintype W'] [DecidableEq W'] (fx : X' → X)
    (fw : W' → U) (hc : ColsIgnoreNonce E) (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    EverlastingZeroKnowledgePure (fun x u => (fx x, fw u) ∈ relU)
      ((M.niProverZKM B (drawProver (fun w r => (honest w r).withGrinding γ) D.draw) G E
        Qs).comap fx fw) (PMF.uniformOfFintype _)
      ((niGrindSimulator VE.toViewRead B G pub Sim T).comap fx)
      (fun tq Q => M.zkError δ tq Q + Q * η) := by
  have hcl : SliceClose M.saltOfBits (fun x u => (x, u) ∈ relU)
      (M.niProverZKM B (drawProver (fun w r => (honest w r).withGrinding γ) D.draw) G E Qs)
      (niGrindSimulator VE.toViewRead B G pub Sim T) fun H => M.oneProofBound δ H + η :=
    SliceClose.of_draw (e := M.drawCoinsEquiv D.Coins R) (fun _ _ _ _ _ _ => rfl)
      (sliceClose B G VE honest pub Sim T hc hvzk) hD
  have hzk := everlastingZeroKnowledgePure_of_sliceClose _ _ _ _ _
    ((saltedLocal B G VE (drawProver honest D.draw) pub Sim T).comap fx fw) (hcl.comap fx fw)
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

open Classical in
/-- **Everlasting zero knowledge at every finite type of statements and proof queries**
(`NARG.QROM.EverlastingZeroKnowledge` of the prover program `Pv`, with uniform coins, against the
simulator program `Sm`, both read through maps `fx`, `fw` from finite types, on the proof queries
of `relU`, with error `ε`). At drawn witnesses (`zeroKnowledgeOfSampler`), `Pv` is `niProver` at
`drawProver` of the honest prover with grinding, which answers a proof query `u` at the witness
`D.draw u r` for fresh coins `r`, and `Sm` is `niGrindSimulatorBounded`. -/
def EverlastingZeroKnowledgeOfFinite {U Proof Coins SimCoins : Type} [Fintype Proof]
    [DecidableEq Proof]
    [Fintype Coins] [DecidableEq Coins] [Nonempty Coins] [Fintype SimCoins]
    [DecidableEq SimCoins] (Pv : NARG.Prover (Query k kN kS L) (Out k e) X U Proof Coins)
    (Sm : NARG.Simulator (Query k kN kS L) (Out k e) X (Option Proof) SimCoins)
    (relU : Set (X × U)) (ε : ℕ → ℕ → ℝ) : Prop :=
  ∀ (X' W' : Type) [Fintype X'] [DecidableEq X'] [Fintype W'] [DecidableEq W'] (fx : X' → X)
    (fw : W' → U),
    GordieHowe.NARG.QROM.EverlastingZeroKnowledge (fun x u => (fx x, fw u) ∈ relU) queryEncoding
      (Pv.comap fx fw) (PMF.uniformOfFintype _) (Sm.comap fx) ε

open Classical in
/-- **Zero knowledge of the spBCS compiler at drawn witnesses, in the statement form**
(`EverlastingZeroKnowledgeOfFinite`), at `zkError δ + Q · η`
(`everlastingZeroKnowledge_of_sampler`). -/
theorem zeroKnowledgeOfSampler {E : (j : ι) → (M.comp j).Encoder}
    {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x}
    {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) {B : ℕ} (hb : M.FormatBounds Qs B B) (G : Internal.GrindSearch M)
    {Wit R U : Type} [Fintype R] [Nonempty R]
    {honest : Wit → R → CausalProver P t X} {Pub : Type} {pub : X → Pub}
 {Sim : CausalJointSimulator MV₀ Pub}
    (T : M.Preimages) {rel : Set (X × Wit)} {δ : ℝ≥0}
    (D : WitnessSampler U Wit) {relU : Set (X × U)} {η : ℝ≥0} (hD : D.MissesAtMost rel relU η)
    (hc : ColsIgnoreNonce E) (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    EverlastingZeroKnowledgeOfFinite
      (Internal.niProverOf M Λ (drawProver (fun w r => (honest w r).withGrinding γ) D.draw) G E hb)
      (Internal.niSimulatorOf VE Λ hb G pub Sim T) relU
      (fun tq Q => M.zkError δ tq Q + Q * η) := by
  intro X' W' _ _ _ _ fx fw
  apply EverlastingZeroKnowledgePure.everlastingZeroKnowledge
  rw [NARG.Prover.mapOutput_comap, NARG.Prover.encode_comap, NARG.Simulator.encode_comap,
    NARG.Prover.toFn_comap, NARG.Simulator.toFn_comap,
    M.toFn_encode_niProver Λ (drawProver (fun w r => (honest w r).withGrinding γ) D.draw) G E hc
      VE hb,
    M.encode_niGrindSimulatorBounded Λ E VE hb G pub Sim T, toFn_niGrindSimulatorProg]
  exact everlastingZeroKnowledge_of_sampler VE B G T D hD fx fw hc hvzk
end

end GordieHowe.SPBCS
