-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.MLDSAW1ArgAnonymity
public import GordieHowe.Applications.Ring.Instance.W1SPBCS

@[expose] public section

/-!
# Anonymity of the ML-DSA ring publishing `w₁` at an spBCS compilation

The hypotheses `hPS` and `hwi` of the anonymity headlines `w1Concrete.anonAdvantage_le_coupling`
and `w1Scheme.expect_anonAdvantage_le` at the proof system `w1PS` of an spBCS compilation
(`w1ArgPS` at `SPBCS.toArgument`, `GordieHowe/Applications/Ring/Instance/W1SPBCS.lean`):

- `readsOff_w1PS`: `readsOff_w1ArgPS` at the spBCS argument.
- `pubWI_w1PS`: `pubWI_w1ArgPS` at the spBCS argument, whose queries are encoded spBCS queries
  (`SPBCS.queriesWithin_toArgument`), at `wiError δ` for a composite with honest-verifier zero
  knowledge at error `δ` for `w1ExpRel` (`SPBCS.witnessIndistinguishable_toArgument`), when no
  encoded query is a point of the base signer's oracles.
-/

namespace GordieHowe.Ring.MLDSAW1

open _root_.MLDSA GordieHowe.MLDSA GordieHowe.RingSignature GordieHowe.RingSignature.OracleSplit
open GordieHowe.QROM GordieHowe.SPBCS IOP SPTerm GordieHowe.IOP
open scoped ENNReal NNReal

section PS

variable {k kN kS L e : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁]
  {sp : OracleSplit Y Y₁ (XOut k e)} {p : Params} {prims : Primitives p} {Msg : Type} {N reps T : ℕ}
  [NeZero (bucketCount p)] [nttOps : NTTRingOps] [Fintype prims.Power2High]
  [DecidableEq prims.Power2High] [Fintype prims.Hint] [DecidableEq prims.Hint] [Fintype Msg]
  [DecidableEq Msg] {O : W1Oracles (Bits (queryBits k kN kS L)) Y p prims Msg N reps}
  {MO : MaskOracle (Bits (queryBits k kN kS L)) Y p T Msg} {βmin : ℚ≥0} {tol : ℕ}
  {enc : Vector prims.High p.k → BucketVec p}
  {CLp : Type} [Fintype CLp] [DecidableEq CLp] [Nonempty CLp]
  {Lp : W1Loop (Bits (queryBits k kN kS L)) Y p prims Msg N CLp} {RMsg : Type} [Fintype RMsg]
  [DecidableEq RMsg] {bmsg : KeyRing (PubKey p prims) N → RMsg → Msg}
  {ι : Type} {τ : SPTerm ι} {Mg : Merges τ} {nr : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (nr j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)]
  {γ : GrindRoles nr} {M : SPBCS Mg (withGrindingP P γ) (W1ExpStmt prims RMsg N) k kN kS L e}
  {Λ : SiteLayout Mg} {b : ℕ} [∀ j i, Fintype ((M.comp j).MessageWrite i)]
  {E : (j : ι) → (M.comp j).Encoder} {Vr : W1ExpStmt prims RMsg N → FullTr P τ → Bool}
  {Qs : ∀ x, M.IOPQueries (withGrindingV Vr γ) x} {hb : M.FormatBounds Qs b b}
  {G : Internal.GrindSearch M} {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  {honest : RingSignature.RingWit (w1BaseSigner prims O βmin tol enc Lp bmsg) → R →
    CausalProver P τ (W1ExpStmt prims RMsg N)}

omit [NeZero (bucketCount p)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] [Fintype R]
  [DecidableEq R] [Nonempty R] in
/-- **The prover of `w1PS` reads the base components only off the mask and check points**
(`readsOff_w1ArgPS` at the spBCS argument). -/
theorem readsOff_w1PS [Fintype Y] [Nonempty Y] [Nonempty (MaskBox p)] (h : W1OracleFacts O MO sp) :
    (w1PS sp prims O βmin tol enc Lp bmsg M Λ E hb G honest).ReadsOff sp
      (Set.range MO.pt ∪ Set.range O.gPt) :=
  readsOff_w1ArgPS h

omit [NeZero (bucketCount p)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] [DecidableEq R] in
/-- **Witness indistinguishability with public outputs of `w1PS` at the oracles with fixed values at
the base signer's points** (`pubWI_w1ArgPS` at the spBCS argument): for decodings reading only the
first component (`hO`), encoded spBCS queries that are not points of the base signer's oracles
(`hQ`), encoders whose columns ignore the nonce (`hc`), and a composite without grinding with
honest-verifier zero knowledge at error `δ` for `w1ExpRel` on views `MV₀` (`hvzk`; the compiled
views with grinding of them read by `VE`), at error
`wiError δ`. -/
theorem pubWI_w1PS [Fintype Y] [Nonempty Y] [Fintype Y₁] [Nonempty Y₁] (hO : O.ReadsFst sp)
    (hQ : ∀ q : Query k kN kS L, ¬ O.IsPt (Query.toBits q)) (hc : ColsIgnoreNonce E)
    {MV₀ : CausalViews P τ} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ))
    {adm : KeyRing (PubKey p prims) N → Prop} {Pub : Type} {pub : W1ExpStmt prims RMsg N → Pub}
    {Sim : CausalJointSimulator MV₀ Pub} {δ : ℝ≥0}
    (hvzk : CausalHVZK MV₀ (w1ExpRel prims enc bmsg adm) honest pub Sim δ)
    (ω₂ : {x // O.IsPt x} → Y) (h₁ : {x // ¬ O.IsPt x} → Y) :
    PubWI (fun h => (w1PS sp prims O βmin tol enc Lp bmsg M Λ E hb G honest).proofLaw
        (O.split.symm (ω₂, h)))
      RingSignature.RingStmtOf.pub
      (RingSignature.ringRel (w1BaseSigner prims O βmin tol enc Lp bmsg) adm
        (O.split.symm (ω₂, h₁))) (M.wiError δ) :=
  pubWI_w1ArgPS hO (SPBCS.queriesWithin_toArgument _) (by rintro _ ⟨q, rfl⟩; exact hQ q)
    (SPBCS.witnessIndistinguishable_toArgument hc VE _ hvzk) (M.wiError_nonneg δ) ω₂ h₁

end PS

end GordieHowe.Ring.MLDSAW1
