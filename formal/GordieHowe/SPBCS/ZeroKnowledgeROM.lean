-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.ZeroKnowledge
public import GordieHowe.Model.ROM.SaltedZKLastProofQuery
public import GordieHowe.Model.ROM.InteractiveNIZKLastProofQuery

@[expose] public section

/-!
# Zero knowledge of the spBCS compiler in the ROM

Adaptive multi-theorem statistical zero knowledge of the spBCS compiler against classical
adversaries with a budget of `t` queries before each proof query (`GordieHowe.ROM.NIZK.EverlastingZeroKnowledge`),
with the prover `niProverZKM` with grinding and the simulator `niGrindSimulator` of the quantum
theorem
(`GordieHowe/SPBCS/ZeroKnowledge.lean`) and the same hypothesis `GordieHowe.IOP.CausalHVZK`. The proof is the
generic classical argument (`GordieHowe.ROM.NIZK.everlastingZeroKnowledge_of_sliceCloseAt`) at the
locality in the salt (`saltedLocal`) and the one-proof bound at every fixed salt
(`sliceCloseAt`). The error is the compiler's `zkErrorROM δ`:
`Q t / 2^(8 kS) + Q (Q - 1) / (2 · 2^(8 kS)) + Q · (keyCollisionBound + overrun + δ +
|Pos| · leafBound k kN L)`.
-/

/-!
## The zero-knowledge error in the ROM

`zkErrorROM`: the error of adaptive multi-theorem statistical zero knowledge of the compiled
composite against classical adversaries with a budget of `t` queries before each proof query
(`GordieHowe.ROM.NIZK.EverlastingZeroKnowledge`). The theorem is `zeroKnowledgeROM` (below), with the prover
`GordieHowe.SPBCS.niProverZKM`, the simulator `GordieHowe.SPBCS.niGrindSimulator` and the hypothesis
`GordieHowe.IOP.CausalHVZK`, by the generic classical argument
(`GordieHowe.ROM.NIZK.everlastingZeroKnowledge_of_sliceCloseAt`) at the locality in the salt
(`GordieHowe.SPBCS.saltedLocal`) and the one-proof bound at every fixed salt (`GordieHowe.SPBCS.sliceCloseAt`).
The error `zkErrorROM` is
`Q t / 2^(8kS) + Q (Q - 1) / (2 · 2^(8kS)) + Q · (keyCollisionBound + overrun + δ +
|Pos| · leafBound k kN L)`.
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM
open scoped ENNReal NNReal BigOperators

variable {k kN kS L e : ℕ}

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t}
  {γ : GrindRoles n} {X : Type} (M : SPBCS Mg (withGrindingP P γ) X k kN kS L e)

/-- **The zero-knowledge error of the composite in the classical random-oracle model.** -/
noncomputable def zkErrorROM (δ : ℝ≥0) (tq Q : ℕ) : ℝ :=
  Q * tq / 2 ^ (8 * kS) + Q * (Q - 1) / (2 * 2 ^ (8 * kS)) +
    Q * (M.keyCollisionBound.toReal + M.overrun.toReal + δ +
      Fintype.card M.Pos * SPBCS.leafBound k kN L)

end
end GordieHowe.SPBCS

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM
open scoped ENNReal NNReal BigOperators

variable {ι : Type} {k kN kS L e : ℕ} {t : SPTerm ι}

section

variable {Mg : Merges t} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {γ : GrindRoles n}
  {X : Type} {M : SPBCS Mg (withGrindingP P γ) X k kN kS L e} [∀ j i, Nonempty ((P j).Challenge i)]
  {E : (j : ι) → (M.comp j).Encoder} {V : X → FullTr (withGrindingP P γ) t → Bool}
  {Qs : ∀ x, M.IOPQueries V x} {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) (B : ℕ) (G : Internal.GrindSearch M)
  [∀ j i, Fintype ((M.comp j).MessageWrite i)] {Wit R : Type} [Fintype R] [Nonempty R]
  (honest : Wit → R → CausalProver P t X) {Pub : Type} (pub : X → Pub) {Sim : CausalJointSimulator MV₀ Pub} (T : M.Preimages)
  {rel : Set (X × Wit)} {δ : ℝ≥0}

open Classical in
/-- **One merge proof is simulated on a fresh slice at every salt.** -/
theorem sliceCloseAt (hc : ColsIgnoreNonce E) (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    ROM.NIZK.SliceCloseAt M.saltOfBits (fun x w => (x, w) ∈ rel)
      (M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs)
      (niGrindSimulator VE.toViewRead B G pub Sim T) (M.oneProofBound δ) where
  close σ H x w hw := by
    change PMF.tvDist
      (innerR (E := E) (Qs := Qs) G B H x (fun r => (honest w r).withGrinding γ) σ)
      (innerSG B G VE pub Sim T H x σ) ≤ _
    exact tvDist_innerR_innerSG_le B G VE honest pub Sim T H x w hc hvzk hw σ
  nonneg := (sliceClose B G VE honest pub Sim T hc hvzk).nonneg
  congr := (sliceClose B G VE honest pub Sim T hc hvzk).congr

open Classical in
/-- **Everlasting zero knowledge of the spBCS compiler in the classical random-oracle model**:
against adversaries with a budget of `tq` queries before each proof query, the prover
`niProverZKM` with grinding and the simulator `niGrindSimulator` at the joint simulator `Sim` of
the base composite's views `MV₀` (`CausalHVZK`, CY24 Definition 23.1.8), the compiled views their
views with grinding, are indistinguishable with error `zkErrorROM δ`, where the encoders' columns
ignore the nonce (`hc`). -/
theorem zeroKnowledgeROM (hc : ColsIgnoreNonce E) (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    ROM.NIZK.EverlastingZeroKnowledge (fun x w => (x, w) ∈ rel)
      (M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs)
        (PMF.uniformOfFintype _)
      (niGrindSimulator VE.toViewRead B G pub Sim T) (M.zkErrorROM δ) := by
  refine (ROM.NIZK.everlastingZeroKnowledge_of_sliceCloseAt
    (saltedLocal B G VE honest pub Sim T)
    (sliceCloseAt VE B G honest pub T hc hvzk)).mono fun tq Q => ?_
  have hsalt : (Fintype.card (FiatShamirSalt kS) : ℝ) = 2 ^ (8 * kS) := by
    rw [show Fintype.card (FiatShamirSalt kS) = 2 ^ (8 * kS) from Out.card_digest]
    push_cast
    ring
  rw [hsalt, SPBCS.zkErrorROM]
  gcongr
  exact M.expect_oneProofBound_le δ

open Classical in
/-- **Zero knowledge of the spBCS compiler in the classical random-oracle model against
query-bounded adversaries** (`ROM.QueryBoundedAdversary`, Unruh 2017 Definition 6, p. 14, with
classical adversaries and the query bound of `def:narg-zk-post`), from `zeroKnowledgeROM`. -/
theorem everlastingZeroKnowledge_rom_games (hc : ColsIgnoreNonce E)
    (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    GordieHowe.ROM.EverlastingZeroKnowledge (fun x w => (x, w) ∈ rel)
      (M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs) (PMF.uniformOfFintype _)
        (niGrindSimulator VE.toViewRead B G pub Sim T)
      (M.zkErrorROM δ) :=
  ROM.QueryBoundedAdversary.everlastingZeroKnowledge_of_nizk
    (zeroKnowledgeROM VE B G honest pub T hc hvzk)

end

/-- **The zero-knowledge error of a grinding in the ROM**: `zkErrorROM` of its compiled model `S.model`. -/
noncomputable abbrev Grinding.zkErrorROM {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
    [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
    {t : SPTerm ι} {Mg : Merges t} {X : Type} {M : SPBCS Mg P X k kN kS L e} {ρ : GrindRoles n}
    (S : M.Grinding ρ) (δ : ℝ≥0) (tq Q : ℕ) : ℝ :=
  S.model.zkErrorROM δ tq Q

end GordieHowe.SPBCS
