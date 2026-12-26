-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.RingUnforgeability
public import GordieHowe.Applications.Ring.PubWIComap
public import GordieHowe.Applications.Ring.RingAnonymity
public import GordieHowe.SPBCS.ProverProg
public import GordieHowe.SPBCS.Online
public import GordieHowe.SPBCS.Merkle.LeafHidingAdaptive
public import GordieHowe.SPBCS.CompleteNARG
public import GordieHowe.SPBCS.Extraction.CompletenessAdaptive
public import GordieHowe.Model.RingSignature.BaseCompleteness
public import GordieHowe.Model.ROM.AdaptiveCompletenessProg
public import GordieHowe.Headline
public import GordieHowe.Applications.Ring.ArgumentRing
public import GordieHowe.Model.NARG.Argument
public import GordieHowe.SPBCS.SimExtractBridge
public import GordieHowe.SPBCS.SealedQROMSE
public import GordieHowe.SPBCS.SealedPrograms
public import GordieHowe.SPBCS.SealedComplete
public import GordieHowe.SPBCS.WitnessIndistAdaptive
public import GordieHowe.SPBCS.KnowledgeTheorems

@[expose] public section

/-!
# The spBCS instance of the ring proof-system interfaces

- `Ring.spbcsPST`: the types of the spBCS proof systems (proofs in the format `b` or none, coins
  the Fiat–Shamir salt with the prover's coins).
- `Ring.chainSplit`, `Ring.chainSplit_snd`: the quantum oracle
  `Bits (queryBits k kN kS L) → XOut k e` as its values off the image of `Query.toBits` and the oracle `chainOracle H` the compiled proofs
  read. `Ring.toResponse`: a compiled proof in the format `b`, or none if it does not fit.

The spBCS compilation `M` of a causal IOP over statements `X` as a non-interactive argument
(`NARG.QROM.Argument`, `GordieHowe/Model/NARG/Argument.lean`), unsealed and sealed, with its
properties from the spBCS theorems. The verifier's query count `kq` is a parameter; a property that
needs it takes a query budget of the accepting runs (`QueriesAtMost`).

- `SPBCS.toArgument M Λ E hb G honest kq`: the honest prover `niProver` grinding over `honest`
  with the honest search `G` (proofs in the format `B`) run through `queryEncoding`, the verifier `toQVerifier` with `kq` queries, the claim check
  `claimCheck`, the encoding `Query.toBits` and the pad point `padQuery`.
- `SPBCS.toArgumentSealed M z Λ E hb G honest kq`: the same followed by the seal program
  (`sealProgB`), with the sealed verifier `toQVerifierSealed`, the sealed claim check
  `claimCheckSealed`, and the sealed proof `SealedProof.ofBounded` of a sent proof.
- Their properties: `checkCovers_toArgument`, `checkCovers_toArgumentSealed` (the verifier's
  acceptance implies the claim check's); `completeFor_of_verifies` (adaptive completeness of an
  argument whose honest proofs are accepted when the composite accepts the compiled proof), with
  `completeFor_toArgument`, `completeFor_toArgumentSealed`; `zeroKnowledge_toArgument`,
  `zeroKnowledge_toArgumentSealed`; `simExtractable_toArgument` (the error `simExtractionError`,
  digests per input), `simExtractable_toArgument_slot` and `simExtractable_toArgumentSealed_slot`
  (the slot error), each at a simulator aborting on the statements of `isNil`;
  `knowledgeBound_toArgument` (digests per input), `knowledgeBound_toArgument_slot`,
  `knowledgeBound_toArgumentSealed_slot`; `witnessIndistinguishable_toArgument`,
  `witnessIndistinguishable_toArgumentSealed` (the choice-count form).
- `ringArgumentFacts_toArgument`, `ringArgumentFacts_toArgument_slot`,
  `ringArgumentFacts_toArgumentSealed_slot`: the bundle `RingArgumentFacts`.
-/

namespace GordieHowe

namespace Ring

open Quantum GordieHowe.QROM GordieHowe.SPBCS IOP SPTerm GordieHowe.RingSignature

/-! ### The types of the spBCS proof systems, and the oracle the compiled proofs read -/

section Types

variable {k kN kS L e : ℕ} {ι : Type} {τ : SPTerm ι} {Mg : Merges τ} {nr : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (nr j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)] {X₀ : Type}

/-- **The types of the spBCS proof systems** of `M` in the format `b` with causal-prover coins `R`:
proofs in the format `b` (or none), and coins the Fiat–Shamir salt with the prover's coins. -/
abbrev spbcsPST (M : SPBCS Mg P X₀ k kN kS L e) (b : ℕ) (R : Type) : PSTypes :=
  ⟨M.Response b, SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R)⟩

/-- **A compiled proof in the format `b`**, or none if it does not fit. -/
def toResponse (M : SPBCS Mg P X₀ k kN kS L e) {b : ℕ} (π : M.NIProof) : M.Response b :=
  if h : M.Bounded b π then some ⟨π, h⟩ else none

end Types

section Split

variable {k kN kS L e : ℕ}

/-- **The quantum oracle split into the oracle of the compiled proofs and the rest**: an oracle `H`
is its values off the image of `Query.toBits` and the oracle `chainOracle H` on queries. -/
noncomputable def chainSplit :
    (Bits (queryBits k kN kS L) → XOut k e) ≃
      ({b // b ∉ Set.range (Query.toBits (k := k) (kN := kN) (kS := kS) (L := L))} → XOut k e) ×
        (Query k kN kS L → Out k e) where
  toFun H := (fun c => H c.1, chainOracle H)
  invFun p b := if hb : b ∈ Set.range (Query.toBits (k := k) (kN := kN) (kS := kS) (L := L)) then
      (outEquiv k e).symm (p.2 (Classical.choose hb)) else p.1 ⟨b, hb⟩
  left_inv H := by
    funext b
    by_cases hb : b ∈ Set.range (Query.toBits (k := k) (kN := kN) (kS := kS) (L := L))
    · simp only [hb, dite_true, chainOracle, Equiv.symm_apply_apply]
      rw [Classical.choose_spec hb]
    · simp [hb]
  right_inv p := by
    refine Prod.ext (funext fun c => by simp [c.2]) (funext fun q => ?_)
    have hq : Query.toBits q ∈ Set.range (Query.toBits (k := k) (kN := kN) (kS := kS) (L := L)) :=
      ⟨q, rfl⟩
    simp only [chainOracle, hq, dite_true, Equiv.apply_symm_apply]
    rw [Query.toBits.injective (Classical.choose_spec hq)]

/-- **The second part of `chainSplit H` is `chainOracle H`.** -/
theorem chainSplit_snd (H : Bits (queryBits k kN kS L) → XOut k e) :
    (chainSplit H).2 = chainOracle H :=
  rfl

end Split

end Ring

namespace SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm
open scoped ENNReal NNReal

variable {ι : Type} {k kN kS L e : ℕ} {t : SPTerm ι} {Mg : Merges t} {n : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (n j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)]
  {γ : GrindRoles n} {X Wit : Type} (M : SPBCS Mg (withGrindingP P γ) X k kN kS L e)

/-! ### Adaptive completeness from the composite's -/

section Complete

variable (G : Internal.GrindSearch M) {R : Type} [Fintype R] [Nonempty R]
  (honest : Wit → R → CausalProver P t X) (E : (j : ι) → (M.comp j).Encoder)
  {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries (withGrindingV V γ) x)

/-- **Adaptive completeness of an argument whose honest proofs are accepted when the composite
accepts the compiled proof**: for an argument `A` on the compiled oracle with spBCS's prover coins,
whose honest proof of a pair of `rel` at the oracle `H` is accepted whenever the composite verifier
accepts the compiled proof of the causal honest prover with grinding (the honest search `G`)
against `chainOracle H` at the same coins (`hacc`), and a composite verifier without grinding that
rejects the run of the causal honest prover on a pair of `rel` with probability at most `εp` over
uniform coins and challenges (`hε`), the completeness error against programs with `T` queries is
`completenessError εp + T / 2^(8 kS)` (`ringCompletenessError`). -/
theorem completeFor_of_verifies {Qy Proof Pf : Type}
    (A : NARG.QROM.Argument (queryBits k kN kS L) k e Qy X Wit Proof Pf
      (SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R)))
    {rel : Set (X × Wit)} {εp : ℝ≥0∞} (hε : CausalCompletenessError rel V honest εp)
    (hacc : ∀ (H : Bits (queryBits k kN kS L) → XOut k e) (x : X) (w : Wit)
      (a : SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R)), (x, w) ∈ rel →
      M.Accepts (chainOracle H) x
        (Internal.prove G ((honest w a.coins.iop).withGrinding γ) x a.salt E a.coins.merkleSalts
          (chainOracle H) (Qs x))
        (Qs x) →
      A.Verifies H x ((A.prover.prog x w a).run H)) :
    A.CompleteFor rel (M.ringCompletenessError εp) := by
  classical
  intro T C _ _ Gq hG
  have hcard : (Fintype.card (FiatShamirSalt kS) : ℝ≥0∞) = 2 ^ (8 * kS) := by
    rw [show Fintype.card (FiatShamirSalt kS) = 2 ^ (8 * kS) from Out.card_digest]
    push_cast
    rfl
  let Bad : M.ProverCoins R → FiatShamirSalt kS → (Bits (queryBits k kN kS L) → XOut k e) →
      Option (X × Wit) → Prop := fun r σ H o =>
    ∃ p, o = some p ∧ p ∈ rel ∧
      ¬ M.Accepts (chainOracle H) p.1
        (Internal.prove G ((honest p.2 r.iop).withGrinding γ) p.1 σ E r.merkleSalts (chainOracle H)
          (Qs p.1)) (Qs p.1)
  have hslice : ∀ σ g o, Pr[q ← M.ProverCoins R × (Bits (queryBits k kN kS L) → XOut k e) :
      Bad q.1 σ (replaceSlice M.saltOfBits σ g q.2) o] ≤ M.completenessError εp := by
    intro σ g o
    rcases o with _ | p
    · rw [QROM.probUniform_eq_zero fun q hq => by
        obtain ⟨p, hp, -⟩ := hq
        exact absurd hp (by simp)]
      exact zero_le
    · refine (QROM.probUniform_mono fun q hq => ?_).trans
        (freshSlice_coins_comp_toBits (saltQ := M.querySalt) M.saltOfBits_toBits
          (Bad := fun (c : M.ProverCoins R) σ h (o : ProofQuery X Wit) =>
            (o.stmt, o.wit) ∈ rel ∧ ¬ M.Accepts h o.stmt
              (Internal.prove G ((honest o.wit c.iop).withGrinding γ) o.stmt σ E c.merkleSalts h
                (Qs o.stmt)) (Qs o.stmt))
          (prob_not_accepts_prove_proverCoins_replaceSlice_le M G honest E Qs
            (rel := fun x w => (x, w) ∈ rel) hε) σ g ⟨p.1, p.2⟩)
      obtain ⟨p', hp', hr, hna⟩ := hq
      obtain rfl := Option.some.inj hp'
      exact ⟨hr, hna⟩
  let eqv : C × (M.ProverCoins R × (FiatShamirSalt kS × (Bits (queryBits k kN kS L) → XOut k e))) ≃
      (Bits (queryBits k kN kS L) → XOut k e) × C ×
        SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R) :=
    { toFun := fun z => (z.2.2.2, z.1, ⟨z.2.2.1, z.2.1⟩)
      invFun := fun d => (d.2.1, d.2.2.coins, d.2.2.salt, d.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change probUniform _ (fun d : (Bits (queryBits k kN kS L) → XOut k e) × C ×
      SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R) =>
    ∃ p, (Gq d.2.1).run d.1 = some p ∧ p ∈ rel ∧
      ¬ A.Verifies d.1 p.1 ((A.prover.prog p.1 p.2 d.2.2).run d.1)) ≤
    M.completenessError εp + (T : ℝ≥0∞) / 2 ^ (8 * kS)
  refine (QROM.probUniform_mono (E' := fun d => Bad d.2.2.coins d.2.2.salt d.1 ((Gq d.2.1).run d.1))
    fun d hd => ?_).trans ?_
  · obtain ⟨p, hp, hrel, hv⟩ := hd
    exact ⟨p, hp, hrel, fun h => hv (hacc d.1 p.1 p.2 d.2.2 hrel h)⟩
  · rw [← QROM.probUniform_equiv eqv]
    refine ROM.probUniform_prod_le fun c => ?_
    rw [ROM.probUniform_prod_eq_sum]
    refine ((Gq c).prob_bad_coins_le M.saltOfBits (hG c) hslice).trans_eq ?_
    rw [hcard]

end Complete

/-! ### The unsealed argument -/

section Unsealed

variable (Λ : SiteLayout Mg) (E : (j : ι) → (M.comp j).Encoder) {V : X → FullTr P t → Bool}
  {Qs : ∀ x, M.IOPQueries (withGrindingV V γ) x} {B : ℕ} (hb : M.FormatBounds Qs B B)
  (G : Internal.GrindSearch M) {R : Type} [Fintype R] [Nonempty R] (honest : Wit → R → CausalProver P t X)

/-- **The spBCS argument with `kq` verifier queries**: the honest prover `niProver` grinding over
`honest` with the honest search `G` (proofs in the format `B` of the format bounds `hb`) run
through `queryEncoding`, every proof sent; the verifier `toQVerifier` with `kq` queries; the
spBCS verifier as a claim check (`claimCheck`) with the encoding `Query.toBits` and the pad point
`padQuery`; the bounded proof read as its proof. -/
def toArgument (kq : ℕ) :
    NARG.QROM.Argument (queryBits k kN kS L) k e (Query k kN kS L) X Wit (M.BProof B) M.NIProof
      (SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R)) where
  prover :=
    ((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb).mapOutput some).encode
      queryEncoding
  verifier := M.toQVerifier Qs kq
  check := M.claimCheck Qs
  enc := Query.toBits
  pad := padQuery
  toPf := Subtype.val
  verifier_stmt _ := rfl

variable {M Λ E hb G honest}

/-- **The honest proof of the spBCS argument is the compiled proof**: at the oracle `H` it is the
bounded proof whose proof is the compiled proof of the causal honest prover with grinding against
`chainOracle H`, for encoders whose columns ignore the nonce (`hc`) and a query phase with view
laws `VE`. -/
theorem run_prover_toArgument (hc : ColsIgnoreNonce E) {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) (kq : ℕ)
    (H : Bits (queryBits k kN kS L) → XOut k e) (x : X) (w : Wit)
    (a : SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R)) :
    ((M.toArgument Λ E hb G honest kq).prover.prog x w a).run H =
        some ((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb).toFn.prove
          (chainOracle H) x w a) ∧
      ((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb).toFn.prove
          (chainOracle H) x w a).1 =
        Internal.prove G ((honest w a.coins.iop).withGrinding γ) x a.salt E a.coins.merkleSalts
          (chainOracle H) (Qs x) := by
  refine ⟨?_, M.toFn_niProver Λ _ G E hc VE hb (chainOracle H) x w a⟩
  have h := NARG.Prover.toFn_encode_prove queryEncoding
    ((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb).mapOutput some) H x w a
  simp only [NARG.Prover.toFn_prove, decode_queryEncoding] at h
  exact h.trans (OracleProg.run_mapOutput _ _ _)

omit [Fintype R] [Nonempty R] in
/-- **The spBCS argument's verifier covers its claim check**, for a query budget `kq` of every
accepting run (`hkq`; `accepted_toQVerifier_iff`). -/
theorem checkCovers_toArgument {kq : ℕ} (hkq : M.QueriesAtMost Qs kq) :
    (M.toArgument Λ E hb G honest kq).CheckCovers :=
  fun _ _ hv => (M.accepted_toQVerifier_iff hkq).1 hv

/-- **The spBCS argument accepts the honest proof when the composite accepts the compiled
proof**, for encoders whose columns ignore the nonce (`hc`) and a query phase with view laws
`VE`. -/
theorem verifies_toArgument (hc : ColsIgnoreNonce E) {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) (kq : ℕ)
    (H : Bits (queryBits k kN kS L) → XOut k e) (x : X) (w : Wit)
    (a : SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R))
    (hacc : M.Accepts (chainOracle H) x
      (Internal.prove G ((honest w a.coins.iop).withGrinding γ) x a.salt E a.coins.merkleSalts
        (chainOracle H) (Qs x))
      (Qs x)) :
    (M.toArgument Λ E hb G honest kq).Verifies H x
      (((M.toArgument Λ E hb G honest kq).prover.prog x w a).run H) := by
  obtain ⟨hp, hpv⟩ := run_prover_toArgument hc VE kq H x w a
  rw [hp]
  refine ⟨_, rfl, NARG.Verifier.ofOracle_accepted_of ?_⟩
  change M.Accepts (chainOracle H) x
    ((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb).toFn.prove
      (chainOracle H) x w a).1 (Qs x)
  rw [hpv]
  exact hacc

/-- **Adaptive completeness of the spBCS argument** (`completeFor_of_verifies`,
`verifies_toArgument`): for encoders whose columns ignore the nonce (`hc`) and a composite
verifier without grinding that rejects the run of the causal honest prover on a pair of `rel` with
probability at most `εp` (`hε`), at `ringCompletenessError εp`. -/
theorem completeFor_toArgument (hc : ColsIgnoreNonce E) {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) (kq : ℕ)
    {rel : Set (X × Wit)} {εp : ℝ≥0∞} (hε : CausalCompletenessError rel V honest εp) :
    (M.toArgument Λ E hb G honest kq).CompleteFor rel (M.ringCompletenessError εp) :=
  M.completeFor_of_verifies G honest E Qs _ hε fun H x w a _ hacc =>
    verifies_toArgument hc VE kq H x w a hacc

/-- **The law of an honest proof of the spBCS argument** is the spBCS proof law at
`chainOracle H`, each proof put in the format (`proverProofLaw_niProver`). -/
theorem proofLaw_toArgument (hc : ColsIgnoreNonce E) {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) (kq : ℕ)
    (H : Bits (queryBits k kN kS L) → XOut k e) (x : X) (w : Wit) :
    (M.toArgument Λ E hb G honest kq).proofLaw H x w =
      (proofLaw G E Qs (chainOracle H) x fun r => (honest w r).withGrinding γ).map
        (Ring.toResponse M (b := B)) := by
  rw [← M.proverProofLaw_niProver Λ G hc VE hb (fun w r => (honest w r).withGrinding γ),
    proverProofLaw, PMF.map_comp, NARG.QROM.Argument.proofLaw_eq]
  congr 1
  funext a
  rw [(run_prover_toArgument hc VE kq H x w a).1, Function.comp_apply, Ring.toResponse,
    dite_eq_left ((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb).toFn.prove
      (chainOracle H) x w a).2]
  rfl

/-- **Choice-count witness indistinguishability of the spBCS proof law** at the oracle
`Query → Out` (`SPBCS.witnessIndistinguishable` read as `NARG.WitnessIndistinguishable`): for
encoders whose columns ignore the nonce (`hc`) and a composite without grinding with
honest-verifier zero knowledge at error `δ` on views `MV₀` (`hvzk`), the compiled views those of
`MV₀` with grinding (`VE`), at `wiError δ`. -/
theorem witnessIndistinguishable_proofLaw (hc : ColsIgnoreNonce E) {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ))
    {Pub : Type} {pub : X → Pub} {Sim : CausalJointSimulator MV₀ Pub} {rel : Set (X × Wit)} {δ : ℝ≥0}
    (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    NARG.WitnessIndistinguishable
      (fun h x w => proofLaw G E Qs h x fun r => (honest w r).withGrinding γ) rel (M.wiError δ) :=
  fun Q C A hC D => SPBCS.witnessIndistinguishable (M := M) VE.toReveal G hc
    (obsClose_of_causalHVZK hvzk) Q C A hC D

/-- **Choice-count witness indistinguishability of the spBCS argument's proof law**
(`witnessIndistinguishable_proofLaw` through the format, `WitnessIndistinguishable.map`, and the
oracle split into the part the proofs read and the rest, `WitnessIndistinguishable.of_split` at
`chainSplit`), at `wiError δ`. -/
theorem witnessIndistinguishable_toArgument (hc : ColsIgnoreNonce E) {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ))
    (kq : ℕ) {Pub : Type} {pub : X → Pub} {Sim : CausalJointSimulator MV₀ Pub} {rel : Set (X × Wit)} {δ : ℝ≥0}
    (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    NARG.WitnessIndistinguishable (M.toArgument Λ E hb G honest kq).proofLaw rel
      (M.wiError δ) := by
  refine NARG.WitnessIndistinguishable.of_split Ring.chainSplit
    (law₁ := fun h x w =>
      (proofLaw G E Qs h x fun r => (honest w r).withGrinding γ).map (Ring.toResponse M (b := B)))
    (fun ω₂ h₁ => funext fun x => funext fun w => by
      rw [proofLaw_toArgument hc VE kq, ← Ring.chainSplit_snd, Equiv.apply_symm_apply]) ?_
  exact (witnessIndistinguishable_proofLaw hc VE hvzk).map fun _ _ => Ring.toResponse M

variable [∀ j i, Fintype ((M.comp j).MessageWrite i)] [DecidableEq R]

/-- **Everlasting zero knowledge of the spBCS argument** (`everlastingZeroKnowledge_qrom`,
`encode_niGrindSimulatorBounded`) with the simulator with grinding `niGrindSimulatorProg` of the
joint simulator `Sim` of the composite without grinding, for encoders whose columns ignore the
nonce (`hc`) and a composite with honest-verifier zero knowledge at error `δ` on views `MV₀`
(`hvzk`), the compiled views those of `MV₀` with grinding (`VE`), at `zkError δ`. -/
theorem zeroKnowledge_toArgument (hc : ColsIgnoreNonce E) {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) (kq : ℕ)
    {Pub : Type} {pub : X → Pub} {Sim : CausalJointSimulator MV₀ Pub} (Tp : M.Preimages) {rel : Set (X × Wit)} {δ : ℝ≥0}
    (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    (M.toArgument Λ E hb G honest kq).ZeroKnowledge (PMF.uniformOfFintype _) rel
      (M.niGrindSimulatorProg Λ VE.toViewRead B G pub Sim Tp) (M.zkError δ) := by
  intro X' W' _ _ _ _ fx fw
  have h := Internal.everlastingZeroKnowledge_qrom M Λ G E hc VE hb Tp fx fw hvzk
  unfold NARG.QROM.EverlastingZeroKnowledge at h
  rw [NARG.Prover.mapOutput_comap, NARG.Prover.encode_comap, NARG.Simulator.encode_comap,
    M.encode_niGrindSimulatorBounded Λ E VE hb G pub Sim Tp] at h
  exact h

variable [DecidableEq X]

/-- **The knowledge bound of the spBCS argument's verifier, digests per input**
(`SPBCS.knowledgeBound`), for a query budget `kq` (`hkq`). -/
noncomputable def knowledgeBound_toArgument {W : Type} {rel : Set (X × W)}
    {Ex : CausalExtractor (withGrindingP P γ) t X W} {St : CausalStateFn (withGrindingP P γ) t X}
    {ε : ChIdx (withGrindingP P γ) t → ℝ≥0}
    (hrbr : CausalRBRKnowledgeSound rel (withGrindingV V γ) Ex St ε) {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) :
    (M.toArgument Λ E hb G honest kq).verifier.KnowledgeBound rel (M.dbExtractBits Ex)
      (M.dbBound ε) :=
  M.knowledgeBound rel Ex St hrbr Qs kq hkq

/-- **The knowledge bound of the spBCS argument's verifier at the slot constant**
(`SPBCS.knowledgeBoundSlot`), for a query budget `kq` (`hkq`). -/
noncomputable def knowledgeBound_toArgument_slot {W : Type} {rel : Set (X × W)}
    {Ex : CausalExtractor (withGrindingP P γ) t X W} {St : CausalStateFn (withGrindingP P γ) t X}
    {ε : ChIdx (withGrindingP P γ) t → ℝ≥0}
    (hrbr : CausalRBRKnowledgeSound rel (withGrindingV V γ) Ex St ε) {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) :
    (M.toArgument Λ E hb G honest kq).verifier.KnowledgeBound rel (M.dbExtractBits Ex)
      (M.dbBoundSlot ε) :=
  M.knowledgeBoundSlot rel Ex St hrbr Qs kq hkq

omit [Fintype R] [Nonempty R] [DecidableEq R] in
/-- **Simulation-sound extractability of the spBCS argument, digests per input**, at a simulator
`Sim` assigning only at the keys of its chain inputs (`hA`) and aborting on the statements of
`isNil` (`simulation_sound_extractability` at `Sim.abortOn isNil p₀`, read as the generic notion,
`ClaimCheck.simulationSoundExtractableFresh_iff`), for a query budget `kq` (`hkq`), at
`simExtractionError kq (maxError ε) Sim.q`. -/
theorem simExtractable_toArgument {W : Type} {rel : Set (X × W)}
    {Ex : CausalExtractor (withGrindingP P γ) t X W} {St : CausalStateFn (withGrindingP P γ) t X}
    {ε : ChIdx (withGrindingP P γ) t → ℝ≥0}
    (hrbr : CausalRBRKnowledgeSound rel (withGrindingV V γ) Ex St ε)
    {kq : ℕ} (hkq : M.QueriesAtMost Qs kq) {C : Type} [Fintype C] [DecidableEq C]
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B)
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeys B Sim id) (isNil : X → Bool)
    (p₀ : M.Response B) :
    (M.toArgument Λ E hb G honest kq).SimExtractable rel (M.dbExtractBits Ex)
      (Sim.abortOn isNil p₀) (M.simExtractionError kq (maxError ε) Sim.q) :=
  (ClaimCheck.simulationSoundExtractableFresh_iff _).1
    (simulation_sound_extractability (M := M) (B := B) Qs hkq hrbr (Sim.abortOn isNil p₀)
      (hA.abortOn isNil p₀))

omit [Fintype R] [Nonempty R] [DecidableEq R] in
/-- **Simulation-sound extractability of the spBCS argument at the slot constant**, at a simulator
`Sim` assigning only at the keys of its chain inputs (`hA`) and aborting on the statements of
`isNil` (`simulation_sound_extractability_slot_abortOn`, read as the generic notion), for a query
budget `kq` (`hkq`). -/
theorem simExtractable_toArgument_slot {W : Type} {rel : Set (X × W)}
    {Ex : CausalExtractor (withGrindingP P γ) t X W} {St : CausalStateFn (withGrindingP P γ) t X}
    {ε : ChIdx (withGrindingP P γ) t → ℝ≥0}
    (hrbr : CausalRBRKnowledgeSound rel (withGrindingV V γ) Ex St ε) {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {C : Type} [Fintype C] [DecidableEq C]
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B)
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeys B Sim id) (isNil : X → Bool)
    (p₀ : M.Response B) :
    (M.toArgument Λ E hb G honest kq).SimExtractable rel (M.dbExtractBits Ex)
      (Sim.abortOn isNil p₀) (M.simExtractionErrorSlot kq (maxError ε) Sim.q) :=
  (ClaimCheck.simulationSoundExtractableFresh_iff _).1
    (simulation_sound_extractability_slot_abortOn (M := M) (B := B) Qs hkq hrbr Sim hA isNil p₀)

/-- **The properties the ring theorems read, at the spBCS argument, digests per input**: for
encoders whose columns ignore the nonce (`hc`), a query phase with view laws `VE`, a nonzero digest
length (`hk`), a query budget `kq` (`hkq`), a composite without grinding with honest-verifier zero
knowledge at error `δ` for the honest inputs `relH` on views `MV₀` (`hvzk`; the compiled views
those of `MV₀` with grinding) whose verifier rejects the honest run with probability at most `εp`
(`hε`), and causal round-by-round knowledge soundness of the composite with grinding for `rel`
(`hrbr`): `RingArgumentFacts` at the simulator with grinding `niGrindSimulatorProg`, the database
extractor `dbExtractBits`, and the errors of `completeFor_toArgument`, `zeroKnowledge_toArgument`,
`simExtractable_toArgument`, `knowledgeBound_toArgument` and
`witnessIndistinguishable_toArgument`. -/
theorem ringArgumentFacts_toArgument (hc : ColsIgnoreNonce E) {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ))
    (hk : 0 < k) {kq : ℕ} (hkq : M.QueriesAtMost Qs kq) {Pub : Type} {pub : X → Pub}
    {Sim : CausalJointSimulator MV₀ Pub}
    (Tp : M.Preimages) {relH : Set (X × Wit)} {δ : ℝ≥0}
    (hvzk : CausalHVZK MV₀ relH honest pub Sim δ) {εp : ℝ≥0∞}
    (hε : CausalCompletenessError relH V honest εp) {W : Type} {rel : Set (X × W)}
    {Ex : CausalExtractor (withGrindingP P γ) t X W} {St : CausalStateFn (withGrindingP P γ) t X}
    {ε : ChIdx (withGrindingP P γ) t → ℝ≥0}
    (hrbr : CausalRBRKnowledgeSound rel (withGrindingV V γ) Ex St ε) (isNil : X → Bool)
    (p₀ : M.Response B) :
    NARG.QROM.RingArgumentFacts (M.toArgument Λ E hb G honest kq) rel relH
      (M.niGrindSimulatorProg Λ VE.toViewRead B G pub Sim Tp) isNil p₀ (M.dbExtractBits Ex)
      (M.ringCompletenessError εp) (M.zkError δ)
      (M.simExtractionError kq (maxError ε)
        (M.niGrindSimulatorProg Λ VE.toViewRead B G pub Sim Tp).q)
      (M.dbBound ε) (M.wiError δ) where
  covers := checkCovers_toArgument hkq
  complete := completeFor_toArgument hc VE kq hε
  zk := zeroKnowledge_toArgument hc VE kq Tp hvzk
  se := simExtractable_toArgument hrbr hkq _
    (M.simAssignsAtKeys_niGrindSimulatorProg hk Λ VE B G pub Sim Tp) isNil p₀
  knowledge := ⟨knowledgeBound_toArgument hrbr hkq⟩
  wi := witnessIndistinguishable_toArgument hc VE kq hvzk

/-- **The properties the ring theorems read, at the spBCS argument, at the slot constant**: as
`ringArgumentFacts_toArgument`, with the simulation-extraction error and the database bound at the
collision coefficient `max 2 T + 1`, `T` the Merkle trees (`simExtractable_toArgument_slot`,
`knowledgeBound_toArgument_slot`). -/
theorem ringArgumentFacts_toArgument_slot (hc : ColsIgnoreNonce E) {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ))
    (hk : 0 < k) {kq : ℕ} (hkq : M.QueriesAtMost Qs kq) {Pub : Type} {pub : X → Pub}
    {Sim : CausalJointSimulator MV₀ Pub}
    (Tp : M.Preimages) {relH : Set (X × Wit)} {δ : ℝ≥0}
    (hvzk : CausalHVZK MV₀ relH honest pub Sim δ) {εp : ℝ≥0∞}
    (hε : CausalCompletenessError relH V honest εp) {W : Type} {rel : Set (X × W)}
    {Ex : CausalExtractor (withGrindingP P γ) t X W} {St : CausalStateFn (withGrindingP P γ) t X}
    {ε : ChIdx (withGrindingP P γ) t → ℝ≥0}
    (hrbr : CausalRBRKnowledgeSound rel (withGrindingV V γ) Ex St ε) (isNil : X → Bool)
    (p₀ : M.Response B) :
    NARG.QROM.RingArgumentFacts (M.toArgument Λ E hb G honest kq) rel relH
      (M.niGrindSimulatorProg Λ VE.toViewRead B G pub Sim Tp) isNil p₀ (M.dbExtractBits Ex)
      (M.ringCompletenessError εp) (M.zkError δ)
      (M.simExtractionErrorSlot kq (maxError ε)
        (M.niGrindSimulatorProg Λ VE.toViewRead B G pub Sim Tp).q)
      (M.dbBoundSlot ε) (M.wiError δ) where
  covers := checkCovers_toArgument hkq
  complete := completeFor_toArgument hc VE kq hε
  zk := zeroKnowledge_toArgument hc VE kq Tp hvzk
  se := simExtractable_toArgument_slot hrbr hkq _
    (M.simAssignsAtKeys_niGrindSimulatorProg hk Λ VE B G pub Sim Tp) isNil p₀
  knowledge := ⟨knowledgeBound_toArgument_slot hrbr hkq⟩
  wi := witnessIndistinguishable_toArgument hc VE kq hvzk

end Unsealed

/-! ### The sealed argument -/

section Sealed

variable (z : t.Leaf) (Λ : SiteLayout Mg) (E : (j : ι) → (M.comp j).Encoder)
  {V : X → FullTr P t → Bool} {Qs : ∀ x, M.IOPQueries (withGrindingV V γ) x} {B : ℕ}
  (hb : M.FormatBounds Qs B B) (G : Internal.GrindSearch M) {R : Type} [Fintype R] [Nonempty R]
  (honest : Wit → R → CausalProver P t X)

/-- **The sealed spBCS argument with `kq` verifier queries**: the honest prover `niProver`
grinding over `honest` with the honest search `G`, followed by the seal program `sealProgB`
(proofs in the format `B` with their seal), run through `queryEncoding`, every proof sent; the
sealed verifier `toQVerifierSealed` with `kq` queries; the sealed verifier as a claim check
(`claimCheckSealed`) with the encoding `Query.toBits` and the pad point `padQuery`; a bounded proof
with its seal read as a sealed proof (`SealedProof.ofBounded`). -/
def toArgumentSealed (kq : ℕ) :
    NARG.QROM.Argument (queryBits k kN kS L) k e (Query k kN kS L) X Wit (M.BProof B × Digest k)
      M.SealedProof (SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R)) where
  prover := (((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb).post
    (M.sealProgB z B) (M.sealProgB_queriesLE z B)).mapOutput some).encode queryEncoding
  verifier := M.toQVerifierSealed z Qs kq
  check := M.claimCheckSealed z Qs
  enc := Query.toBits
  pad := padQuery
  toPf := SealedProof.ofBounded
  verifier_stmt _ := rfl

variable {M z Λ E hb G honest}

omit [Fintype R] [Nonempty R] in
/-- **The honest proof of the sealed spBCS argument** at the oracle `H` is the sealed prover's
proof against `chainOracle H`. -/
theorem run_prover_toArgumentSealed (kq : ℕ) (H : Bits (queryBits k kN kS L) → XOut k e) (x : X)
    (w : Wit) (a : SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R)) :
    ((M.toArgumentSealed z Λ E hb G honest kq).prover.prog x w a).run H =
      some (((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb).post
        (M.sealProgB z B) (M.sealProgB_queriesLE z B)).toFn.prove (chainOracle H) x w a) := by
  have h := NARG.Prover.toFn_encode_prove queryEncoding
    (((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb).post (M.sealProgB z B)
      (M.sealProgB_queriesLE z B)).mapOutput some) H x w a
  simp only [NARG.Prover.toFn_prove, decode_queryEncoding] at h
  exact h.trans (OracleProg.run_mapOutput _ _ _)

omit [Fintype R] [Nonempty R] in
/-- **The sealed spBCS argument's verifier covers its claim check**, for a seal leaf with a round
(`hz`) and a query budget `kq` (`hkq`; `accepted_toQVerifierSealed_iff`). -/
theorem checkCovers_toArgumentSealed (hz : 0 < n z.label) {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) : (M.toArgumentSealed z Λ E hb G honest kq).CheckCovers :=
  fun _ _ hv => (M.accepted_toQVerifierSealed_iff z hz hkq).1 hv

/-- **The sealed spBCS argument accepts the honest proof when the composite accepts the compiled
proof** (`ofBounded_prove_post_sealProgB`, `acceptsSealed_seal_iff`), for encoders whose columns
ignore the nonce (`hc`) and a query phase with view laws `VE`. -/
theorem verifies_toArgumentSealed (hc : ColsIgnoreNonce E) {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) (kq : ℕ)
    (H : Bits (queryBits k kN kS L) → XOut k e) (x : X) (w : Wit)
    (a : SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R))
    (hacc : M.Accepts (chainOracle H) x
      (Internal.prove G ((honest w a.coins.iop).withGrinding γ) x a.salt E a.coins.merkleSalts
        (chainOracle H) (Qs x))
      (Qs x)) :
    (M.toArgumentSealed z Λ E hb G honest kq).Verifies H x
      (((M.toArgumentSealed z Λ E hb G honest kq).prover.prog x w a).run H) := by
  rw [run_prover_toArgumentSealed]
  refine ⟨_, rfl, M.accepted_toQVerifierSealed_of z Qs kq ?_⟩
  change M.AcceptsSealed z (chainOracle H) x (SealedProof.ofBounded _) (Qs x)
  rw [M.ofBounded_prove_post_sealProgB z B, acceptsSealed_seal_iff,
    M.toFn_niProver Λ _ G E hc VE hb]
  exact hacc

/-- **Adaptive completeness of the sealed spBCS argument** (`completeFor_of_verifies`,
`verifies_toArgumentSealed`), at the error of `completeFor_toArgument` at the sealed composite. -/
theorem completeFor_toArgumentSealed (hc : ColsIgnoreNonce E) {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) (kq : ℕ)
    {rel : Set (X × Wit)} {εp : ℝ≥0∞} (hε : CausalCompletenessError rel V honest εp) :
    (M.toArgumentSealed z Λ E hb G honest kq).CompleteFor rel (M.ringCompletenessError εp) :=
  M.completeFor_of_verifies G honest E Qs _ hε fun H x w a _ hacc =>
    verifies_toArgumentSealed hc VE kq H x w a hacc

/-- **The law of an honest proof of the sealed spBCS argument** is the spBCS proof law at
`chainOracle H`, each proof put in the format with its seal. -/
theorem proofLaw_toArgumentSealed (hc : ColsIgnoreNonce E) {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) (kq : ℕ)
    (H : Bits (queryBits k kN kS L) → XOut k e) (x : X) (w : Wit) :
    (M.toArgumentSealed z Λ E hb G honest kq).proofLaw H x w =
      (proofLaw G E Qs (chainOracle H) x fun r => (honest w r).withGrinding γ).map fun π =>
        (Ring.toResponse M (b := B) π).map fun p => (p, M.sealOf z (chainOracle H) x π) := by
  rw [← M.proverProofLaw_niProver Λ G hc VE hb (fun w r => (honest w r).withGrinding γ),
    proverProofLaw, PMF.map_comp, NARG.QROM.Argument.proofLaw_eq]
  congr 1
  funext a
  rw [run_prover_toArgumentSealed, prove_post_sealProgB, Function.comp_apply, Ring.toResponse,
    dite_eq_left ((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb).toFn.prove
      (chainOracle H) x w a).2]
  rfl

/-- **Choice-count witness indistinguishability of the sealed spBCS argument's proof law**
(`witnessIndistinguishable_proofLaw` through the format and the seal,
`WitnessIndistinguishable.map`, and the oracle split `chainSplit`), at `wiError δ`. -/
theorem witnessIndistinguishable_toArgumentSealed (hc : ColsIgnoreNonce E)
    {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) (kq : ℕ) {Pub : Type} {pub : X → Pub} {Sim : CausalJointSimulator MV₀ Pub} {rel : Set (X × Wit)} {δ : ℝ≥0}
    (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    NARG.WitnessIndistinguishable (M.toArgumentSealed z Λ E hb G honest kq).proofLaw rel
      (M.wiError δ) := by
  refine NARG.WitnessIndistinguishable.of_split Ring.chainSplit
    (law₁ := fun h x w => (proofLaw G E Qs h x fun r => (honest w r).withGrinding γ).map fun π =>
      (Ring.toResponse M (b := B) π).map fun p => (p, M.sealOf z h x π))
    (fun ω₂ h₁ => funext fun x => funext fun w => by
      rw [proofLaw_toArgumentSealed hc VE kq, ← Ring.chainSplit_snd, Equiv.apply_symm_apply]) ?_
  exact (witnessIndistinguishable_proofLaw hc VE hvzk).map fun h x π =>
    (Ring.toResponse M (b := B) π).map fun p => (p, M.sealOf z h x π)

variable [∀ j i, Fintype ((M.comp j).MessageWrite i)] [DecidableEq R]

variable (z Λ hb G) in
/-- **The sealed simulator**: the spBCS simulator with grinding of the joint simulator `Sim` of the
composite without grinding (on the views `MV₀` of `VE`) followed by the seal program
`sealProgOpt`, run through `queryEncoding` (the simulator of
`everlastingZeroKnowledge_qrom_sealed`).

Running time: that of `Grinding.niSimulator` and of the seal program, each query
encoded by `queryEncoding`. This running time is argued here, not proved in Lean. -/
abbrev niSimulatorSealed {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) {Pub : Type} (pub : X → Pub)
    (Sim : CausalJointSimulator MV₀ Pub)
    (Tp : M.Preimages) :=
  ((Internal.niSimulatorOf VE Λ hb G pub Sim Tp).post (M.sealProgOpt z B)
    (M.sealProgOpt_queriesLE z B)).encode queryEncoding

/-- **Everlasting zero knowledge of the sealed spBCS argument**
(`everlastingZeroKnowledge_qrom_sealed`) with the sealed simulator `niSimulatorSealed`, for a seal
leaf with a round (`hz`), encoders whose columns ignore the nonce (`hc`) and a composite without
grinding with honest-verifier zero knowledge at error `δ` on views `MV₀` (`hvzk`), at
`zkError δ`. -/
theorem zeroKnowledge_toArgumentSealed (hz : 0 < n z.label) (hc : ColsIgnoreNonce E)
    {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) (kq : ℕ) {Pub : Type} {pub : X → Pub} {Sim : CausalJointSimulator MV₀ Pub} (Tp : M.Preimages)
    {rel : Set (X × Wit)} {δ : ℝ≥0} (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    (M.toArgumentSealed z Λ E hb G honest kq).ZeroKnowledge (PMF.uniformOfFintype _) rel
      (niSimulatorSealed z Λ hb G VE pub Sim Tp) (M.zkError δ) := by
  classical
  intro X' W' _ _ _ _ fx fw
  have h := everlastingZeroKnowledge_qrom_sealed (M := M) (Λ := Λ) (hc := hc) (VE := VE)
    (hb := hb) (G := G) (honest := honest) (pub := pub) (T := Tp) (z := z) hz fx fw
    hvzk
  unfold NARG.QROM.EverlastingZeroKnowledge at h
  rw [NARG.Prover.mapOutput_comap, NARG.Prover.encode_comap, NARG.Simulator.encode_comap] at h
  exact h

/-- **The sealed simulator assigns only at the keys of its chain inputs**, for a nonzero digest
length (`hk`; `assignsAtKeys_post`, `assignsAtKeys_niGrindSimulatorBounded`). -/
theorem simAssignsAtKeys_niSimulatorSealed (hk : 0 < k) {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) {Pub : Type}
    (pub : X → Pub) (Sim : CausalJointSimulator MV₀ Pub) (Tp : M.Preimages) :
    M.SimAssignsAtKeysOf (niSimulatorSealed z Λ hb G VE pub Sim Tp) id :=
  SimAssignsAtKeysOf.encode fun r c => assignsAtKeys_post (fx := id)
    (fun r c => M.assignsAtKeys_niGrindSimulatorBounded Λ _ _ _ _ _ _ hk _ r c) _ _ r c

variable [DecidableEq X]

/-- **The knowledge bound of the sealed spBCS argument's verifier at the slot constant**
(`SPBCS.knowledgeBoundSlot` at the unsealed claims, `KnowledgeBound.strengthen`), for a query
budget `kq` (`hkq`). -/
noncomputable def knowledgeBound_toArgumentSealed_slot {W : Type} {rel : Set (X × W)}
    {Ex : CausalExtractor (withGrindingP P γ) t X W} {St : CausalStateFn (withGrindingP P γ) t X}
    {ε : ChIdx (withGrindingP P γ) t → ℝ≥0}
    (hrbr : CausalRBRKnowledgeSound rel (withGrindingV V γ) Ex St ε) {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) :
    (M.toArgumentSealed z Λ E hb G honest kq).verifier.KnowledgeBound rel (M.dbExtractBits Ex)
      (M.dbBoundSlot ε) :=
  (M.knowledgeBoundSlot rel Ex St hrbr Qs kq hkq).strengthen M.unsealClaim _
    (M.acceptsOn_toQVerifierSealed z Qs kq)

omit [Fintype R] [Nonempty R] [DecidableEq R] in
/-- **Simulation-sound extractability of the sealed spBCS argument at the slot constant**, at a
simulator `Sim` assigning only at the keys of its chain inputs (`hA`) and aborting on the
statements of `isNil` (`simulation_sound_extractability_sealed_abortOn`, read as the generic
notion), for a query budget `kq` (`hkq`). -/
theorem simExtractable_toArgumentSealed_slot {W : Type} {rel : Set (X × W)}
    {Ex : CausalExtractor (withGrindingP P γ) t X W} {St : CausalStateFn (withGrindingP P γ) t X}
    {ε : ChIdx (withGrindingP P γ) t → ℝ≥0}
    (hrbr : CausalRBRKnowledgeSound rel (withGrindingV V γ) Ex St ε) {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {C : Type} [Fintype C] [DecidableEq C]
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.SealedResponse B)
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeysOf Sim id) (isNil : X → Bool)
    (p₀ : M.SealedResponse B) :
    (M.toArgumentSealed z Λ E hb G honest kq).SimExtractable rel (M.dbExtractBits Ex)
      (Sim.abortOn isNil p₀)
      (M.simExtractionErrorSlot kq (maxError ε) Sim.q) :=
  (ClaimCheck.simulationSoundExtractableFresh_iff _).1
    (simulation_sound_extractability_sealed_abortOn (M := M) z hkq hrbr Sim hA isNil p₀)

/-- **The properties the ring theorems read, at the sealed spBCS argument, at the slot
constant**: for a seal leaf with a round (`hz`), encoders whose columns ignore the nonce (`hc`), a
query phase with view laws `VE`, a nonzero digest length (`hk`), a query budget `kq` (`hkq`), a
composite without grinding with honest-verifier zero knowledge at error `δ` for the honest inputs
`relH` on views `MV₀` (`hvzk`; the compiled views those of `MV₀` with grinding) whose verifier rejects
the honest run with probability at most `εp` (`hε`), and causal round-by-round knowledge soundness
of the composite with grinding for `rel` (`hrbr`): `RingArgumentFacts` at the sealed simulator
`niSimulatorSealed`, the database extractor `dbExtractBits`, and the errors of
`completeFor_toArgumentSealed`, `zeroKnowledge_toArgumentSealed`,
`simExtractable_toArgumentSealed_slot`, `knowledgeBound_toArgumentSealed_slot` and
`witnessIndistinguishable_toArgumentSealed`. -/
theorem ringArgumentFacts_toArgumentSealed_slot (hz : 0 < n z.label) (hc : ColsIgnoreNonce E)
    {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) (hk : 0 < k) {kq : ℕ} (hkq : M.QueriesAtMost Qs kq) {Pub : Type}
    {pub : X → Pub} {Sim : CausalJointSimulator MV₀ Pub} (Tp : M.Preimages) {relH : Set (X × Wit)} {δ : ℝ≥0}
    (hvzk : CausalHVZK MV₀ relH honest pub Sim δ) {εp : ℝ≥0∞}
    (hε : CausalCompletenessError relH V honest εp) {W : Type} {rel : Set (X × W)}
    {Ex : CausalExtractor (withGrindingP P γ) t X W} {St : CausalStateFn (withGrindingP P γ) t X}
    {ε : ChIdx (withGrindingP P γ) t → ℝ≥0}
    (hrbr : CausalRBRKnowledgeSound rel (withGrindingV V γ) Ex St ε) (isNil : X → Bool)
    (p₀ : M.SealedResponse B) :
    NARG.QROM.RingArgumentFacts (M.toArgumentSealed z Λ E hb G honest kq) rel relH
      (niSimulatorSealed z Λ hb G VE pub Sim Tp) isNil p₀ (M.dbExtractBits Ex)
      (M.ringCompletenessError εp) (M.zkError δ)
      (M.simExtractionErrorSlot kq (maxError ε) (niSimulatorSealed z Λ hb G VE pub Sim Tp).q)
      (M.dbBoundSlot ε) (M.wiError δ) where
  covers := checkCovers_toArgumentSealed hz hkq
  complete := completeFor_toArgumentSealed hc VE kq hε
  zk := zeroKnowledge_toArgumentSealed hz hc VE kq Tp hvzk
  se := simExtractable_toArgumentSealed_slot hrbr hkq _
    (simAssignsAtKeys_niSimulatorSealed hk VE pub Sim Tp) isNil p₀
  knowledge := ⟨knowledgeBound_toArgumentSealed_slot hrbr hkq⟩
  wi := witnessIndistinguishable_toArgumentSealed hc VE kq hvzk

end Sealed

end SPBCS

end GordieHowe
