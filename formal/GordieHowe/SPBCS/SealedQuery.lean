-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.SealedPrograms
public import GordieHowe.Model.ROM.LeafZKPost
public import GordieHowe.SPBCS.ZeroKnowledgeQuery

@[expose] public section

/-!
# Query-counted zero knowledge of the sealed spBCS argument in the ROM

The leaf-kernel argument of `zeroKnowledgeROMQuery` for the sealed prover and simulator: the seal
program reads no `leaf` query (`sealPost_congr_leafSalt`), so the leaf kernel followed by it keeps
its laws (`LeafKernel.Laws.post`); the lazy kernel's proofs carry the coins' salt
(`lazyKernel_salt`), so the post-processed lazy pair is local in its salt (`SaltedLocal.post`);
the reply laws are the original ones post-processed by one function (`kernelReply_post`):
`zeroKnowledgeROMQuery_sealed` at the error `zkErrorROMQuery δ` of the unsealed argument.
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm
open scoped ENNReal NNReal BigOperators

variable {ι : Type} {k kN kS L e : ℕ} {t : SPTerm ι} {Mg : Merges t} {n : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (n j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] {X : Type}

section Seal

variable (M : SPBCS Mg P X k kN kS L e) (z : t.Leaf) (B : ℕ)

/-- **The seal post-processing reads no `leaf` query**: it agrees on two oracles that agree at the
inputs without a Merkle salt. -/
theorem sealPost_congr_leafSalt (hz : 0 < n z.label) (x : X) (r : M.Response B)
    {O O' : Bits (queryBits k kN kS L) → XOut k e}
    (hO : ∀ y, leafSaltOfBits y = none → O y = O' y) :
    (M.sealPost z B x r).run O = (M.sealPost z B x r).run O' := by
  cases r with
  | none => rfl
  | some π =>
    rw [run_sealPost, run_sealPost, ← run_sealProg, ← run_sealProg]
    congr 2
    refine GordieHowe.OracleProg.run_congr _ fun q hq => ?_
    have hs := M.querySalt_mem_trace_sealProg z hz _ x π.1 hq
    have hl : q.leafSalt = none := by
      cases q with
      | leaf ν c => simp [querySalt] at hs
      | _ => rfl
    simp only [chainOracle]
    rw [hO _ (by rw [leafSaltOfBits_toBits]; exact hl)]

end Seal

variable {γ : GrindRoles n} {M : SPBCS Mg (withGrindingP P γ) X k kN kS L e}
  [∀ j i, Nonempty ((P j).Challenge i)] {E : (j : ι) → (M.comp j).Encoder}
  {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x}
  {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) (B : ℕ) (G : Internal.GrindSearch M)
  [∀ j i, Fintype ((M.comp j).MessageWrite i)] {Wit R : Type} [Fintype R] [Nonempty R]
  (honest : Wit → R → CausalProver P t X) {Pub : Type} (pub : X → Pub) {Sim : CausalJointSimulator MV₀ Pub} (T : M.Preimages)
  {rel : Set (X × Wit)} {δ : ℝ≥0} (z : t.Leaf)

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] [∀ j i, Nonempty ((P j).Challenge i)]
  [Fintype R] in
/-- **The lazy kernel's proof carries the coins' salt.** -/
theorem lazyKernel_salt (H : Bits (queryBits k kN kS L) → XOut k e) (r : ProofQuery X Wit)
    (c : SaltedCoins (FiatShamirSalt kS) (M.LazyCoins R)) (π : M.BProof B)
    (hπ : ((lazyKernel VE B G honest).toSimulator.run H r c).proof = some π) : π.1.salt = c.salt := by
  change SPBCS.Internal.encodeTotal M B _ = some π at hπ
  unfold SPBCS.Internal.encodeTotal at hπ
  split_ifs at hπ
  cases hπ
  rfl

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The sealed lifted prover and the sealed lazy kernel are local in their salt.** -/
theorem saltedLocal_lazy_sealed (hz : 0 < n z.label) :
    SaltedLocal M.saltOfBits ((M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs).post (M.sealPost z B)).liftReq
      (PMF.uniformOfFintype _) ((lazyKernel VE B G honest).post (M.sealPost z B)).toSimulator := by
  have h := (saltedLocal_lazy VE B G honest).post (fun r => M.sealPost z B r.stmt)
    (fun H r w c O O' hO => M.sealPost_congr z B hz r.stmt
      (fun π hπ => niProverZKM_salt B G honest H r.stmt r.wit c π hπ) hO)
    (fun H r c O O' hO => M.sealPost_congr z B hz r.stmt
      (fun π hπ => lazyKernel_salt VE B G honest H r c π hπ) hO)
  rw [← NARG.ProverFn.liftReq_post, ← ROM.NIZK.Kernel.toSimulator_post] at h
  exact h

/-- **The sealed lifted prover and the sealed lazy kernel are slice-close** at the bound of the
unsealed pair. -/
theorem sliceCloseAt_lazy_sealed (hc : ColsIgnoreNonce E) :
    ROM.NIZK.SliceCloseAt M.saltOfBits (ROM.NIZK.liftRel fun x w => (x, w) ∈ rel)
      ((M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs).post (M.sealPost z B)).liftReq
      ((lazyKernel VE B G honest).post (M.sealPost z B)).toSimulator
      fun _ => M.keyCollisionBound.toReal := by
  have h := (sliceCloseAt_lazy VE B G honest hc (rel := rel)).post (fun r => M.sealPost z B r.stmt)
  rw [← NARG.ProverFn.liftReq_post, ← ROM.NIZK.Kernel.toSimulator_post] at h
  exact h

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] [Fintype R] [Nonempty R] in
/-- **The laws of the sealed leaf kernel.** -/
theorem leafKernel_laws_sealed (hz : 0 < n z.label) :
    ((leafKernel VE B G honest).post (M.sealPost z B)).Laws leafSaltOfBits {defaultSalt} :=
  (leafKernel_laws VE B G honest).post (M.sealPost z B)
    (fun x π _ _ hO => M.sealPost_congr_leafSalt z B hz x π hO)

/-- **The sealed uniform-digest kernel against the sealed simulator**: within `overrun + δ`, as
the unsealed ones (`tvDist_kD_grind_le`), the replies being post-processed by one function. -/
theorem tvDist_kD_grind_le_sealed [DecidablePred (· ∈ rel)]
    (hvzk : CausalHVZK MV₀ rel honest pub Sim δ)
    (req : ProofQuery X Wit) (O : Bits (queryBits k kN kS L) → XOut k e)
    (hr : (req.stmt, req.wit) ∈ rel) :
    PMF.tvDist ((PMF.uniformOfFintype (ROM.NIZK.LeafCoins (M.LeafMain R)
        M.Pos (MerkleSalt kN) (XOut k e))).map fun c =>
          ROM.NIZK.kernelReply (fun x w => (x, w) ∈ rel)
            ((leafKernel VE B G honest).post (M.sealPost z B)).kD c req O)
      ((PMF.uniformOfFintype (SaltedCoins (FiatShamirSalt kS)
        (GrindSimCoins G T Sim))).map
        fun c => ROM.NIZK.kernelReply (fun x w => (x, w) ∈ rel)
          (((niGrindSimulator VE.toViewRead B G pub Sim T).post (M.sealPost z B)).toKernel
            (Wit := Wit)) c req O) ≤
      M.overrun.toReal + δ := by
  have := PMF.tvDist_map_le
    ((PMF.uniformOfFintype (ROM.NIZK.LeafCoins (M.LeafMain R) M.Pos
      (MerkleSalt kN) (XOut k e))).map fun c =>
        ROM.NIZK.kernelReply (fun x w => (x, w) ∈ rel) (leafKernel VE B G honest).kD c req O)
    ((PMF.uniformOfFintype (SaltedCoins (FiatShamirSalt kS)
      (GrindSimCoins G T Sim))).map fun c =>
        ROM.NIZK.kernelReply (fun x w => (x, w) ∈ rel)
          ((niGrindSimulator VE.toViewRead B G pub Sim T).toKernel (Wit := Wit)) c req O)
    (fun r : Quantum.EnvReply (M.Response B) (Bits (queryBits k kN kS L) → XOut k e) =>
      (⟨r.response.map fun π => (M.sealPost z B req.stmt π).run r.state, r.state⟩ :
        Quantum.EnvReply (M.SealedResponse B) (Bits (queryBits k kN kS L) → XOut k e)))
  rw [PMF.map_comp, PMF.map_comp] at this
  refine le_trans (le_of_eq ?_) (this.trans ?_)
  · rw [ROM.NIZK.LeafKernel.kD_post, NARG.SimulatorFn.toKernel_post]
    congr 1 <;> congr 1 <;> funext c <;> exact ROM.NIZK.kernelReply_post _ _ _ _ _ _
  · convert tvDist_kD_grind_le VE B G honest pub T hvzk req O hr

/-- **Query-counted zero knowledge of the sealed spBCS argument in the classical random-oracle
model** (the prover and simulator functions), at the error `zkErrorROMQuery δ` of the unsealed
argument (module docstring). -/
theorem zeroKnowledgeROMQuery_sealed [DecidablePred (· ∈ rel)] (hz : 0 < n z.label)
    (hc : ColsIgnoreNonce E) (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    ROM.NIZK.ZeroKnowledgeQueryBounded (fun x w => (x, w) ∈ rel)
      ((M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs).post (M.sealPost z B)) (PMF.uniformOfFintype _)
      ((niGrindSimulator VE.toViewRead B G pub Sim T).post (M.sealPost z B))
      (M.zkErrorROMQuery δ) := by
  have h1 := ROM.NIZK.zeroKnowledge_of_sliceCloseAt (saltedLocal_lazy_sealed VE B G honest z hz)
    (sliceCloseAt_lazy_sealed VE B G honest z hc (rel := rel))
  have hε₃ : (0 : ℝ) ≤ M.overrun.toReal + δ := add_nonneg ENNReal.toReal_nonneg δ.2
  refine (ROM.NIZK.zeroKnowledgeQueryBounded_of_leafKernel
    (leafKernel_laws_sealed VE B G honest z hz)
    (M.lazyEquiv R) (K₁ := (lazyKernel VE B G honest).post (M.sealPost z B)) (fun _ _ _ => rfl)
    h1 hε₃ fun req O hr => tvDist_kD_grind_le_sealed VE B G honest pub T z hvzk req O hr).mono
    fun tq Q => ?_
  have hsalt : (Fintype.card (FiatShamirSalt kS) : ℝ) = 2 ^ (8 * kS) := by
    rw [show Fintype.card (FiatShamirSalt kS) = 2 ^ (8 * kS) from Out.card_digest]
    push_cast
    ring
  have hN : (Fintype.card (MerkleSalt kN) : ℝ) = 2 ^ (8 * kN) := by
    rw [show Fintype.card (MerkleSalt kN) = 2 ^ (8 * kN) from Out.card_digest]
    push_cast
    ring
  have hE : 𝔼 _H : Bits (queryBits k kN kS L) → XOut k e,
      M.keyCollisionBound.toReal =
      M.keyCollisionBound.toReal :=
    Finset.expect_const Finset.univ_nonempty _
  rw [hsalt, hN, hE, Finset.card_singleton, SPBCS.zkErrorROMQuery]
  apply le_of_eq
  push_cast
  ring

/-- **Query-counted zero knowledge of the sealed spBCS argument in the QROM, pure form**, at the
error `zkErrorQuery δ` of the unsealed argument (`zeroKnowledgeQuery`), from the same sealed
pieces through `zeroKnowledgeQueryBoundedPure_comap_of_leafKernel`. -/
theorem zeroKnowledgeQuery_sealed [DecidablePred (· ∈ rel)] (hz : 0 < n z.label)
    {X' W' : Type} [Fintype X']
    [DecidableEq X'] [Fintype W'] [DecidableEq W'] (fx : X' → X) (fw : W' → Wit)
    (hc : ColsIgnoreNonce E) (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    ZeroKnowledgeQueryBoundedPure (fun x w => (fx x, fw w) ∈ rel)
      (((M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs).post (M.sealPost z B)).comap fx fw) (PMF.uniformOfFintype _)
      (((niGrindSimulator VE.toViewRead B G pub Sim T).post (M.sealPost z B)).comap fx)
      (M.zkErrorQuery δ) := by
  have hε₃ : (0 : ℝ) ≤ M.overrun.toReal + δ := add_nonneg ENNReal.toReal_nonneg δ.2
  refine (zeroKnowledgeQueryBoundedPure_comap_of_leafKernel (rel₀ := fun x w => (x, w) ∈ rel)
    (P := (M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs).post (M.sealPost z B))
    (S := (niGrindSimulator VE.toViewRead B G pub Sim T).post (M.sealPost z B))
    (L := (leafKernel VE B G honest).post (M.sealPost z B))
    (K₁ := (lazyKernel VE B G honest).post (M.sealPost z B)) (leafKernel_laws_sealed VE B G honest z hz)
    (M.lazyEquiv R) (fun _ _ _ => rfl) (saltedLocal_lazy_sealed VE B G honest z hz)
    (sliceCloseAt_lazy_sealed VE B G honest z hc) hε₃
    (fun req O hr => tvDist_kD_grind_le_sealed VE B G honest pub T z hvzk req O hr) fx fw).mono
    fun tq Q => le_of_eq ?_
  have hsalt : (Fintype.card (FiatShamirSalt kS) : ℝ) = 2 ^ (8 * kS) := by
    rw [show Fintype.card (FiatShamirSalt kS) = 2 ^ (8 * kS) from Out.card_digest]
    push_cast
    ring
  have hN : (Fintype.card (MerkleSalt kN) : ℝ) = 2 ^ (8 * kN) := by
    rw [show Fintype.card (MerkleSalt kN) = 2 ^ (8 * kN) from Out.card_digest]
    push_cast
    ring
  have hE : 𝔼[_H ← (Bits (queryBits k kN kS L) → XOut k e) :
      M.keyCollisionBound.toReal] =
      M.keyCollisionBound.toReal :=
    Finset.expect_const Finset.univ_nonempty _
  rw [hsalt, hN, hE, Finset.card_singleton, Real.sqrt_div' _ (by positivity),
    sqrt_two_pow_eight_mul, sqrt_two_pow_eight_mul,
    SPBCS.zkErrorQuery]
  push_cast
  ring

/-- **Query-counted zero knowledge of the sealed spBCS argument in the classical random-oracle
model over query-bounded adversaries**, from `zeroKnowledgeROMQuery_sealed`. -/
theorem zeroKnowledgeROMQuery_games_sealed [DecidablePred (· ∈ rel)] (hz : 0 < n z.label)
    (hc : ColsIgnoreNonce E) (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    GordieHowe.ROM.ZeroKnowledge (fun x w => (x, w) ∈ rel)
      ((M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs).post (M.sealPost z B)) (PMF.uniformOfFintype _)
      ((niGrindSimulator VE.toViewRead B G pub Sim T).post (M.sealPost z B))
      (M.zkErrorROMQuery δ) :=
  ROM.QueryBoundedAdversary.zeroKnowledge_of_queryBounded
    (zeroKnowledgeROMQuery_sealed VE B G honest pub T z hz hc hvzk)

/-- **Query-counted zero knowledge of the sealed spBCS argument in the classical random-oracle
model** at the prover and simulator programs (`PrivacyGuarantees.zeroKnowledgeROMQuery` for the
sealed argument), at the error `zkErrorROMQuery δ` of the unsealed argument. -/
theorem zeroKnowledge_rom_sealed [DecidablePred (· ∈ rel)] (Λ : SiteLayout Mg) {B : ℕ}
    (hb : M.FormatBounds Qs B B)
    (hz : 0 < n z.label) (hc : ColsIgnoreNonce E) (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    NARG.ROM.ZeroKnowledge (fun x w => (x, w) ∈ rel)
      ((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb).post (M.sealProgB z B) (M.sealProgB_queriesLE z B))
      (PMF.uniformOfFintype _)
      ((Internal.niSimulatorOf VE Λ hb G pub Sim T).post (M.sealProgOpt z B) (M.sealProgOpt_queriesLE z B))
      (M.zkErrorROMQuery δ) := by
  refine NARG.ROM.ZeroKnowledge.of_encode queryEncoding ?_
  rw [toFn_encode_niProver_sealed Λ hc VE hb G z, toFn_encode_niGrindSimulator_sealed Λ VE hb G pub T z]
  exact zeroKnowledgeROMQuery_games_sealed VE B G honest pub T z hz hc hvzk

/-- **Query-counted zero knowledge of the sealed spBCS argument in the QROM** at the prover and
simulator programs (`PrivacyGuarantees.zeroKnowledgeQueryCounted` for the sealed argument), at the
error `zkErrorQuery δ` of the unsealed argument. -/
theorem zeroKnowledgeQuery_queryBounded_sealed [DecidablePred (· ∈ rel)] [DecidableEq R]
    (Λ : SiteLayout Mg) {B : ℕ}
    (hb : M.FormatBounds Qs B B) (hz : 0 < n z.label) {X' W' : Type} [Fintype X'] [DecidableEq X']
    [Fintype W'] [DecidableEq W'] (fx : X' → X) (fw : W' → Wit) (hc : ColsIgnoreNonce E)
    (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    GordieHowe.NARG.QROM.ZeroKnowledge (fun x w => (fx x, fw w) ∈ rel) queryEncoding
      (((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb).post (M.sealProgB z B) (M.sealProgB_queriesLE z B)).comap fx fw)
      (PMF.uniformOfFintype _)
      (((Internal.niSimulatorOf VE Λ hb G pub Sim T).post (M.sealProgOpt z B)
        (M.sealProgOpt_queriesLE z B)).comap fx)
      (M.zkErrorQuery δ) := by
  apply ZeroKnowledgeQueryBoundedPure.zeroKnowledgeQueryBounded
  rw [NARG.Prover.mapOutput_comap, NARG.Prover.encode_comap, NARG.Simulator.encode_comap,
    NARG.Prover.toFn_comap, NARG.Simulator.toFn_comap, toFn_encode_niProver_sealed Λ hc VE hb G z,
    toFn_encode_niGrindSimulator_sealed Λ VE hb G pub T z]
  exact zeroKnowledgeQuery_sealed VE B G honest pub T z hz fx fw hc hvzk

end GordieHowe.SPBCS
