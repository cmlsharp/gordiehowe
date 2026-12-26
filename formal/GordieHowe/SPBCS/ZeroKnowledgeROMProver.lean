-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.ProverProg
public import GordieHowe.Headline
public import GordieHowe.SPBCS.ZeroKnowledgeROMQuery
public import GordieHowe.Model.NARG.ROM

@[expose] public section

/-!
# Zero knowledge of the spBCS compiler's prover in the ROM

The classical zero-knowledge theorems of the compiler (`GordieHowe/SPBCS/ZeroKnowledgeROM.lean`,
`GordieHowe/SPBCS/ZeroKnowledgeROMQuery.lean`) are proved for the prover and simulator of the games,
functions of an oracle on query bits. Through the bridges `toFn_encode_niProver` and
`encode_niGrindSimulatorBounded` they are the prover `niProver` with grinding and the simulator
`niGrindSimulatorBounded` run through
`queryEncoding`, and zero knowledge transfers to the compiler's oracle `Query → Out`
(`NARG.ROM.ZeroKnowledge.of_encode`).
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm
open scoped ENNReal NNReal

variable {ι : Type} {k kN kS L e : ℕ} {t : SPTerm ι}

section

variable {Mg : Merges t} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {γ : GrindRoles n} {X : Type}
  {M : SPBCS Mg (withGrindingP P γ) X k kN kS L e}
  [∀ j i, Fintype ((M.comp j).MessageWrite i)] (Λ : SiteLayout Mg)
  {E : (j : ι) → (M.comp j).Encoder} {V : X → FullTr (withGrindingP P γ) t → Bool}
  {Qs : ∀ x, M.IOPQueries V x} {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) {B : ℕ} (hb : M.FormatBounds Qs B B)
  (G : Internal.GrindSearch M) {Wit R : Type} [Fintype R] [Nonempty R]
  (honest : Wit → R → CausalProver P t X) {Pub : Type} (pub : X → Pub) {Sim : CausalJointSimulator MV₀ Pub} (T : M.Preimages)
  {rel : Set (X × Wit)} {δ : ℝ≥0}

open Classical in
/-- **Everlasting zero knowledge of the spBCS compiler in the classical random-oracle model**
(`NARG.ROM.EverlastingZeroKnowledge`; paper `thm:bcs-zk`(2)): against classical adversaries with a
budget of `tq` queries before each proof query, the prover `niProver` with grinding at the base
causal prover `honest` and the simulator `niGrindSimulatorBounded` at the joint simulator `Sim`
of the base composite's views `MV₀` (`CausalHVZK`, CY24 Definition 23.1.8), the compiled views
their views with grinding, with proofs in the format `B` of the format bounds `hb`, are
indistinguishable with error `zkErrorROM δ`, where the encoders' columns ignore the nonce
(`hc`).

The proof device that the headline `everlastingZeroKnowledge_rom` at a grinding instantiates. -/
theorem Internal.everlastingZeroKnowledge_rom (hc : ColsIgnoreNonce E)
    (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    NARG.ROM.EverlastingZeroKnowledge (fun x w => (x, w) ∈ rel)
      (Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb)
        (PMF.uniformOfFintype _)
      (Internal.niSimulatorOf VE Λ hb G pub Sim T)
      (M.zkErrorROM δ) := by
  refine NARG.ROM.EverlastingZeroKnowledge.of_encode queryEncoding ?_
  rw [M.toFn_encode_niProver Λ (fun w r => (honest w r).withGrinding γ) G E hc VE hb,
    M.encode_niGrindSimulatorBounded Λ E VE hb G pub Sim T, toFn_niGrindSimulatorProg]
  exact everlastingZeroKnowledge_rom_games VE B G honest pub T hc hvzk

open Classical in
/-- **Zero knowledge of the spBCS compiler in the classical random-oracle model**
(`NARG.ROM.ZeroKnowledge`, Unruh 2017 Definition 6, p. 14, with classical adversaries all of whose
queries are counted), at the error `zkErrorROMQuery δ`, with proofs in the format `B` of the
format bounds `hb`. -/
theorem zeroKnowledge_rom (hc : ColsIgnoreNonce E) (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    NARG.ROM.ZeroKnowledge (fun x w => (x, w) ∈ rel)
      (Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb)
        (PMF.uniformOfFintype _)
      (Internal.niSimulatorOf VE Λ hb G pub Sim T)
      (M.zkErrorROMQuery δ) := by
  refine NARG.ROM.ZeroKnowledge.of_encode queryEncoding ?_
  rw [M.toFn_encode_niProver Λ (fun w r => (honest w r).withGrinding γ) G E hc VE hb,
    M.encode_niGrindSimulatorBounded Λ E VE hb G pub Sim T, toFn_niGrindSimulatorProg]
  exact zeroKnowledgeROMQuery_games VE B G honest pub T hc hvzk
end

section Grinding

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t} {X : Type}
  {M : SPBCS Mg P X k kN kS L e} [∀ j i, Fintype ((M.comp j).MessageWrite i)] {ρ : GrindRoles n}
  (S : M.Grinding ρ) (Λ : SiteLayout Mg) {E : (j : ι) → (M.comp j).Encoder}
  {V : X → FullTr P t → Bool} {Qs : ∀ x, M.IOPQueries V x} {MV : CausalViews P t}
  (VE : M.ViewEncoder E Qs MV) {B : ℕ} (hb : M.FormatBounds Qs B B) {Wit R : Type} [Fintype R]
  [Nonempty R] {honest : Wit → R → CausalProver P t X} {Pub : Type} {pub : X → Pub}
  {Sim : CausalJointSimulator MV Pub} {rel : Set (X × Wit)} {δ : ℝ≥0}

open Classical in
/-- **Everlasting zero knowledge of the spBCS compiler in the classical random-oracle model**
(`NARG.ROM.EverlastingZeroKnowledge`; paper `thm:bcs-zk`(2)): against classical adversaries with a
budget of `tq` queries before each proof query, the prover `S.niProver` and the simulator
`S.niSimulator`, the compiled grinding prover and simulator of `S.model = M.withGrinding ρ S`
(ethSTARK v1.2 §6.3; ArkLib PR #1807, `withGrinding`), with proofs in the format `B` of the format
bounds `hb`, are indistinguishable with error `S.zkErrorROM δ`. Hypothesis: `hvzk`,
honest-verifier zero knowledge of the base IOP on its views `MV` (`CausalHVZK`, CY24 Definition
23.1.8) at the joint simulator `Sim`. -/
@[headline]
theorem everlastingZeroKnowledge_rom (T : S.Preimages) (hvzk : CausalHVZK MV rel honest pub Sim δ) :
    NARG.ROM.EverlastingZeroKnowledge (fun x w => (x, w) ∈ rel) (S.niProver Λ honest E hb)
      (PMF.uniformOfFintype _) (S.niSimulator Λ VE hb pub Sim T) (S.zkErrorROM δ) :=
  Internal.everlastingZeroKnowledge_rom Λ (VE.withGrinding ρ S) (hb.withGrinding ρ S)
    (M.grindSearch ρ S) honest pub T (M.colsIgnoreNonce_withGrinding ρ S E) hvzk

end Grinding

end GordieHowe.SPBCS
