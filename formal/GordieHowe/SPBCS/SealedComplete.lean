-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.SealedQROM
public import GordieHowe.SPBCS.SealedPrograms
public import GordieHowe.SPBCS.CompleteNARG

@[expose] public section

/-!
# Completeness of the sealed spBCS argument

Completeness in the form of Unruh 2017 (ePrint 2017/398), Definition 5, p. 14, for the sealed
argument: the honest prover `niProver` grinding over `prv` followed by the seal program
`sealProgB` (run through `queryEncoding` in the quantum random-oracle model), the sealed verifiers `toRVerifierSealed`,
`toQVerifierSealed`, and the claim reading the bounded proof and its digest as a sealed proof
(`SealedProof.ofBounded`, `GordieHowe/SPBCS/SealedPrograms.lean`).

- `complete_rom_sealed`: error `completenessError ε + T / 2^(8kS)`, the error of `complete_rom`:
  the honest prover's digest is the oracle's answer at the seal input the verifier recomputes
  (`run_sealProg`), so the digest comparison costs nothing;
- `complete_qrom_sealed`: error `completenessError ε + 2 T / 2^(4kS)`, the error of
  `complete_qrom`.
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm
open scoped ENNReal NNReal

variable {ι : Type} {k kN kS L e : ℕ} {t : SPTerm ι} {Mg : Merges t} {n : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (n j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)] {ρ : GrindRoles n}
  {X : Type}

variable (M : SPBCS Mg (withGrindingP P ρ) X k kN kS L e) (z : t.Leaf) (G : Internal.GrindSearch M)
  {V : X → FullTr P t → Bool}

variable {Wit : Type} {R : Type} [Fintype R] [Nonempty R]
  (prv : Wit → R → CausalProver P t X) (E : (j : ι) → (M.comp j).Encoder)
  (Q : (x : X) → M.IOPQueries (withGrindingV V ρ) x) (rel : Set (X × Wit))

open Classical in
/-- **Completeness of the sealed spBCS argument in the classical random-oracle model**
(`def:narg-complete`, `NARG.ROM.Complete`; Unruh 2017 Definition 5, p. 14): under the hypothesis
of `complete_rom`, the honest prover `niProver` grinding over `prv` followed by the seal program
`sealProgB`, with uniform coins, Merkle salts and Fiat–Shamir salt, is complete for the sealed verifier
`toRVerifierSealed` with `kq` queries at the error of `complete_rom`,
`completenessError ε + T / 2^(8kS)`, against classical `T`-query adversaries. -/
theorem complete_rom_sealed (Λ : SiteLayout Mg) {MV : CausalViews (withGrindingP P ρ) t} (VE : M.ViewEncoder E Q MV) {B : ℕ}
    (hb : M.FormatBounds Q B B) (hc : ColsIgnoreNonce E) {ε : ℝ≥0∞}
    (hε : CausalCompletenessError rel V prv ε)
    (kq : ℕ) :
    NARG.ROM.Complete
      ((Internal.niProverOf M Λ (fun w r => (prv w r).withGrinding ρ) G E hb).post (M.sealProgB z B)
        (M.sealProgB_queriesLE z B))
      (PMF.uniformOfFintype _) (M.toRVerifierSealed z Q kq)
      (fun x p => Claim.mk x (SealedProof.ofBounded p)) rel
      fun T => M.completenessError ε + T / 2 ^ (8 * kS) := by
  intro T 𝒜
  have hcard : (Fintype.card (FiatShamirSalt kS) : ℝ≥0∞) = 2 ^ (8 * kS) := by
    rw [show Fintype.card (FiatShamirSalt kS) = 2 ^ (8 * kS) from Out.card_digest]
    push_cast
    rfl
  beta_reduce
  rw [← hcard]
  refine le_trans ?_ (𝒜.adaptiveCompleteness_coins M.querySalt (R := M.ProverCoins R)
    (Bad := fun (c : M.ProverCoins R) σ h (o : ProofQuery X Wit) =>
      (o.stmt, o.wit) ∈ rel ∧ ¬ M.Accepts h o.stmt
      (Internal.prove G ((prv o.wit c.iop).withGrinding ρ) o.stmt σ E c.merkleSalts h (Q o.stmt))
        (Q o.stmt))
    (prob_not_accepts_prove_proverCoins_replaceSlice_le M G prv E Q (rel := fun x w => (x, w) ∈ rel)
      hε))
  unfold NARG.ROM.Adversary.rejectsHonest
  refine ENNReal.tsum_le_tsum fun a => mul_le_mul_of_nonneg_left ?_ zero_le
  rw [tsum_fintype, ← Equiv.sum_comp (SaltedCoins.equivProd _ _).symm, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [ROM.probUniform_prod_eq_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [uniform_saltedCoins_apply, mul_assoc]
  gcongr
  refine QROM.probUniform_mono fun h hh => ?_
  simp only [ofBounded_prove_post_sealProgB, M.toFn_niProver Λ _ G E hc VE hb] at hh
  change ((((𝒜.alg a).toAlg T).output h).stmt, (((𝒜.alg a).toAlg T).output h).wit) ∈ rel ∧
    ¬ M.Accepts h (((𝒜.alg a).toAlg T).output h).stmt
      (Internal.prove G ((prv (((𝒜.alg a).toAlg T).output h).wit c.iop).withGrinding ρ)
        (((𝒜.alg a).toAlg T).output h).stmt σ E c.merkleSalts h
        (Q (((𝒜.alg a).toAlg T).output h).stmt))
      (Q (((𝒜.alg a).toAlg T).output h).stmt)
  rw [(𝒜.alg a).output_toAlg ((𝒜.alg a).steps_le (𝒜.budget a))]
  exact ⟨hh.1, fun hv => hh.2 (M.accepted_toRVerifierSealed_of z Q kq
    ((M.acceptsSealed_seal_iff z h _ _ _).2 hv))⟩

open Classical in
/-- **Completeness of the sealed spBCS argument in the quantum random-oracle model**
(`def:narg-complete`, `NARG.QROM.Complete`; Unruh 2017 Definition 5, p. 14): under the
hypothesis of `complete_rom`, the honest prover `niProver` grinding over `prv` followed by the
seal program `sealProgB`, run through `queryEncoding`, with uniform coins, Merkle salts and Fiat–Shamir salt,
is complete for the sealed verifier `toQVerifierSealed` with `kq` queries at the error of
`complete_qrom`, `completenessError ε + 2 T / 2^(4kS)`, against `T`-query adversaries of
`def:adversary`. -/
theorem complete_qrom_sealed (Λ : SiteLayout Mg) {MV : CausalViews (withGrindingP P ρ) t} (VE : M.ViewEncoder E Q MV) {B : ℕ}
    (hb : M.FormatBounds Q B B) (hc : ColsIgnoreNonce E) {ε : ℝ≥0∞}
    (hε : CausalCompletenessError rel V prv ε)
    (kq : ℕ) :
    NARG.QROM.Complete queryEncoding
      ((Internal.niProverOf M Λ (fun w r => (prv w r).withGrinding ρ) G E hb).post (M.sealProgB z B)
        (M.sealProgB_queriesLE z B))
      (PMF.uniformOfFintype _) (M.toQVerifierSealed z Q kq)
      (fun x p => Claim.mk x (SealedProof.ofBounded p)) rel
      fun T => M.completenessError ε + 2 * T / 2 ^ (4 * kS) := by
  intro T 𝒜
  have h := QROM.QueryBoundedAdversary.adaptiveCompleteness_coins M.saltOfBits 𝒜 (outEquiv k e)
    (R := M.ProverCoins R)
    (Bad := fun (c : M.ProverCoins R) σ hb (o : ProofQuery X Wit) =>
      (o.stmt, o.wit) ∈ rel ∧ ¬ M.Accepts (hb ∘ Query.toBits) o.stmt
      (Internal.prove G ((prv o.wit c.iop).withGrinding ρ) o.stmt σ E c.merkleSalts (hb ∘ Query.toBits)
        (Q o.stmt))
      (Q o.stmt))
    (freshSlice_coins_comp_toBits M.saltOfBits_toBits
      (Bad := fun (c : M.ProverCoins R) σ h (o : ProofQuery X Wit) =>
        (o.stmt, o.wit) ∈ rel ∧ ¬ M.Accepts h o.stmt
        (Internal.prove G ((prv o.wit c.iop).withGrinding ρ) o.stmt σ E c.merkleSalts h (Q o.stmt))
        (Q o.stmt))
      (prob_not_accepts_prove_proverCoins_replaceSlice_le M G prv E Q
        (rel := fun x w => (x, w) ∈ rel) hε))
  rw [ofReal_two_mul_div_sqrt_card] at h
  refine le_trans ?_ h
  unfold NARG.QROM.Adversary.rejectsHonest
  refine ENNReal.tsum_le_tsum fun a => mul_le_mul_of_nonneg_left ?_ zero_le
  rw [tsum_fintype, ← Equiv.sum_comp (SaltedCoins.equivProd _ _).symm, Fintype.sum_prod_type,
    Finset.sum_comm]
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun σ _ => ?_
  rw [uniform_saltedCoins_apply, mul_assoc]
  gcongr with p o
  intro hv
  refine M.accepted_toQVerifierSealed_of z Q kq ?_
  have hco : chainOracle ((outEquiv k e).symm ∘ p.oracle) = p.oracle ∘ Query.toBits :=
    funext fun q => by simp [chainOracle]
  simp only [NARG.Prover.toFn_encode_prove, decode_queryEncoding, hco,
    ofBounded_prove_post_sealProgB, acceptsSealed_seal_iff, M.toFn_niProver Λ _ G E hc VE hb]
  exact hv

end GordieHowe.SPBCS
