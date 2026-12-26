-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.Sealed
public import GordieHowe.SPBCS.WitnessIndistAdaptive
public import GordieHowe.SPBCS.SealedPrograms

@[expose] public section

/-!
# Witness indistinguishability of the sealed spBCS argument

The sealed proof of the prover `niProver` is its proof with the seal (`sealProof`), a function of
the oracle, the statement and the proof. The witness-indistinguishability experiment gives the
distinguisher the whole oracle, so an adversary and a distinguisher of sealed proofs are an
adversary and a distinguisher of the proofs that seal them themselves
(`NARG.wiAdvantageWith_post`): `unconditionallyWitnessIndistinguishable_sealed`, at the error of
`unconditionallyWitnessIndistinguishable`. The sealed prover program, the prover followed by the
seal program (`NARG.Prover.post`, `sealProgB`), has the law of the sealed proofs
(`sealedProofLaw_post_sealProgB`), so the same bound holds at it
(`unconditionallyWitnessIndistinguishable_sealedProg`).
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm
open GordieHowe.NARG (WIChoice WIAdversaryOf wiAdvantageWith wiAdvantageWith_post postHist)
open scoped ENNReal NNReal BigOperators

variable {ι : Type} {k kN kS L e : ℕ} {t : SPTerm ι} {Mg : Merges t} {n : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (n j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)] {X W : Type}
  {γ : GrindRoles n} {M : SPBCS Mg (withGrindingP P γ) X k kN kS L e}

/-- **Witness indistinguishability of the sealed argument against adaptively chosen statements of
bounded length**: under the hypotheses of `unconditionallyWitnessIndistinguishable`, every
adversary of sealed proofs choosing its `Q` statements and witness pairs adaptively among those of
total encoding length at most `ℓ`, and every distinguisher of the oracle and the sealed proofs,
have advantage at most `Q · wiError δ (choiceCount ℓ)` between the sealed proofs of the first and
of the second witnesses. -/
theorem unconditionallyWitnessIndistinguishable_sealed
    [∀ j i, Fintype ((M.comp j).MessageWrite i)] (z : t.Leaf)
    (Λ : SiteLayout Mg) {E : (j : ι) → (M.comp j).Encoder}
    {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x}
    {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) {B : ℕ} (hb : M.FormatBounds Qs B B) (G : Internal.GrindSearch M)
    {R : Type} [Fintype R] [Nonempty R] {honest : W → R → CausalProver P t X} {Pub : Type}
    {pub : X → Pub} {Sim : CausalJointSimulator MV₀ Pub} {δ : ℝ≥0} {rel : Set (X × W)} (hc : ColsIgnoreNonce E)
    (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) (eX : SPBCS.BitEncoding X)
    (eW : SPBCS.BitEncoding W) (Q ℓ : ℕ) :
    WitnessIndistinguishableOfLength (fun h x w =>
        (M.proverProofLaw (Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb)
          (PMF.uniformOfFintype _) h x w).map
          (M.sealProof z h x)) eX eW rel Q ℓ
      (Q * M.wiError δ (SPBCS.choiceCount ℓ)) := fun A D => by
  rw [wiAdvantageWith_post]
  let A' : M.WIAdversaryOfLength eX eW rel ℓ Q :=
    { choose := fun j h πs => A.choose j h
        (postHist (fun h x => M.sealProof z h x) A.toWIAdversary h j j.2.le πs)
      admissible := fun j h πs => A.admissible j h _ }
  exact Internal.unconditionallyWitnessIndistinguishable Λ VE hb G hc hvzk eX eW Q ℓ A' _


/-- **The law of the sealed proof of a prover program** with coins drawn from `μ`: its bounded
proof and its digest. -/
noncomputable def sealedProofLaw {B : ℕ} {C : Type}
    (Pv : NARG.Prover (Query k kN kS L) (Out k e) X W (M.BProof B × Digest k) C) (μ : PMF C)
    (h : Query k kN kS L → Out k e) (x : X) (w : W) : PMF M.SealedProof :=
  μ.map fun c => SealedProof.ofBounded (Pv.toFn.prove h x w c)

/-- **The prover program followed by the seal program has the law of the sealed proofs**: the
proof law of the prover mapped by the honest sealing. -/
theorem sealedProofLaw_post_sealProgB (z : t.Leaf) {B : ℕ} {C : Type}
    (Pv : NARG.Prover (Query k kN kS L) (Out k e) X W (M.BProof B) C) (μ : PMF C)
    (h : Query k kN kS L → Out k e) (x : X) (w : W) :
    M.sealedProofLaw (Pv.post (M.sealProgB z B) (M.sealProgB_queriesLE z B)) μ h x w =
      (M.proverProofLaw Pv μ h x w).map (M.sealProof z h x) := by
  rw [sealedProofLaw, proverProofLaw, PMF.map_comp]
  congr 1
  funext c
  exact M.ofBounded_prove_post_sealProgB z B Pv h x w c

/-- **Witness indistinguishability of the sealed prover program against adaptively chosen
statements of bounded length**: `unconditionallyWitnessIndistinguishable_sealed` at the prover
followed by the seal program. -/
theorem unconditionallyWitnessIndistinguishable_sealedProg
    [∀ j i, Fintype ((M.comp j).MessageWrite i)] (z : t.Leaf)
    (Λ : SiteLayout Mg) {E : (j : ι) → (M.comp j).Encoder}
    {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x}
    {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) {B : ℕ} (hb : M.FormatBounds Qs B B) (G : Internal.GrindSearch M)
    {R : Type} [Fintype R] [Nonempty R] {honest : W → R → CausalProver P t X} {Pub : Type}
    {pub : X → Pub} {Sim : CausalJointSimulator MV₀ Pub} {δ : ℝ≥0} {rel : Set (X × W)} (hc : ColsIgnoreNonce E)
    (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) (eX : SPBCS.BitEncoding X)
    (eW : SPBCS.BitEncoding W) (Q ℓ : ℕ) :
    WitnessIndistinguishableOfLength (M.sealedProofLaw
      ((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb).post
        (M.sealProgB z B) (M.sealProgB_queriesLE z B)) (PMF.uniformOfFintype _)) eX eW rel Q ℓ
      (Q * M.wiError δ (SPBCS.choiceCount ℓ)) := fun A D => by
  have hl : M.sealedProofLaw
      ((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb).post (M.sealProgB z B)
      (M.sealProgB_queriesLE z B)) (PMF.uniformOfFintype _) = fun h x w =>
        (M.proverProofLaw (Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb)
          (PMF.uniformOfFintype _) h x w).map
          (M.sealProof z h x) :=
    funext fun h => funext fun x => funext fun w => sealedProofLaw_post_sealProgB z _ _ h x w
  rw [hl]
  exact unconditionallyWitnessIndistinguishable_sealed z Λ VE hb G hc hvzk eX eW Q ℓ A D

end GordieHowe.SPBCS
