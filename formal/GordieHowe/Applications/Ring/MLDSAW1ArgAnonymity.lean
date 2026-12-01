-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.MLDSAW1AnonOracle
public import GordieHowe.Applications.Ring.W1ProofReads

@[expose] public section

/-!
# Anonymity of the ML-DSA ring publishing `w₁` over a non-interactive argument

The anonymity headlines `w1Concrete.anonAdvantage_le_coupling`
(`GordieHowe/Applications/Ring/MLDSAW1AnonQuery.lean`) and `w1Scheme.expect_anonAdvantage_le`
(`GordieHowe/Applications/Ring/MLDSAW1AnonOracle.lean`) hold for every proof system whose prover
reads the base components only off the mask and check points (`ProofSystem.ReadsOff`) and whose
proof law is witness indistinguishable with public outputs at the oracles with fixed values at the
base signer's points (`PubWI` at `O.split`). Their instances at the proof system `w1ArgPS` of a
non-interactive argument `Ar`:

- `readsOff_w1ArgPS`: the prover of `w1ArgPS` reads the base components only at the points of the
  statement program, the message and commitment-hash points, which are neither mask points nor
  check points (`Argument.readsOff_splitRingProofSystem`).
- `pubWI_w1ArgPS`: witness indistinguishability with public outputs of `w1ArgPS` at the oracles with
  fixed values at the base signer's points (the first part of `O.split`), from the choice-count
  witness indistinguishability of `Ar` for the fixed relation `w1ExpRel`, when `Ar` queries only
  points of a set `Dq` holding none of the base signer's points
  (`Argument.pubWI_splitRingProofSystem_fix` at `O.IsPt`; a ring witness is a witness of
  `w1ExpRel` at the program statement, `mem_w1ExpRel_of_ringRel`).
- `w1Concrete.anonAdvantage_le_coupling_of`: `w1Concrete.anonAdvantage_le_coupling` at `w1ArgPS`.
- `w1Scheme.expect_anonAdvantage_le_of`: `w1Scheme.expect_anonAdvantage_le` at `w1ArgPS` of a
  family of arguments indexed by the three random oracles (the points of
  `O.atRandomOracles GB GS GA` are those of `O`).
-/

namespace GordieHowe.Ring.MLDSAW1

open _root_.MLDSA GordieHowe.MLDSA GordieHowe.RingSignature GordieHowe.RingSignature.OracleSplit
open scoped ENNReal NNReal BigOperators

section PS

open GordieHowe.QROM

variable {m k e : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁]
  {sp : OracleSplit Y Y₁ (XOut k e)} {p : Params} {prims : Primitives p} {Msg : Type} {N reps T : ℕ}
  [NeZero (bucketCount p)] [nttOps : NTTRingOps] [Fintype prims.Power2High]
  [DecidableEq prims.Power2High] [Fintype prims.Hint] [DecidableEq prims.Hint] [Fintype Msg]
  [DecidableEq Msg] [Nonempty (MaskBox p)] {O : W1Oracles (Bits m) Y p prims Msg N reps}
  {M : MaskOracle (Bits m) Y p T Msg} {βmin : ℚ≥0} {tol : ℕ}
  {enc : Vector prims.High p.k → BucketVec p}
  {CLp : Type} [Fintype CLp] [DecidableEq CLp] [Nonempty CLp]
  {Lp : W1Loop (Bits m) Y p prims Msg N CLp} {RMsg : Type} [Fintype RMsg]
  [DecidableEq RMsg] {bmsg : KeyRing (PubKey p prims) N → RMsg → Msg}
  {Qy Proof Pf Coins : Type}
  {Ar : NARG.QROM.Argument m k e Qy (W1ExpStmt prims RMsg N)
    (RingSignature.RingWitOf (FIPSSignature p prims)) Proof Pf Coins}
  {dec : ∀ h, DecidablePred (Ar.verifier.Accepted h)}

omit [NeZero (bucketCount p)] in
/-- **The prover of `w1ArgPS` reads the base components only off the mask and check points**: the
statement program queries only message and commitment-hash points (`mem_trace_w1StmtProg`), which
are not mask points (`W1MaskPoints.hdisjM`) and not check points (`W1Oracles.UniformSplit`). -/
theorem readsOff_w1ArgPS [Fintype Y] [Nonempty Y] (h : W1OracleFacts O M sp) :
    (w1ArgPS sp prims O βmin tol enc Lp bmsg Ar dec).ReadsOff sp
      (Set.range M.pt ∪ Set.range O.gPt) :=
  Ar.readsOff_splitRingProofSystem sp dec _ _ _ _ _ _ fun x ω z hz => by
    rintro (hm | ⟨a, ha⟩)
    · exact h.hdisjM z (isPt_of_mem_trace_w1StmtProg sp prims O βmin tol enc Lp bmsg x ω hz) hm
    · rcases mem_trace_w1StmtProg sp prims O βmin tol enc Lp bmsg x ω hz with
        ⟨_, _, rfl⟩ | ⟨_, rfl⟩
      · exact h.uniformSplit.muPt_ne_gPt _ _ ha.symm
      · exact h.uniformSplit.chPt_ne_gPt _ _ ha.symm

omit [NeZero (bucketCount p)] [Nonempty (MaskBox p)] in
/-- **Witness indistinguishability with public outputs of `w1ArgPS` at the oracles with fixed
values at the base signer's points**: for decodings reading only the first component (`hO`), an
argument whose queries lie in a set `Dq` holding none of the base signer's points (`hD`, `hDPt`)
and whose proof law is witness indistinguishable for `w1ExpRel` at error `wi` (choice-count form,
`wi` nonnegative), the proof law of `w1ArgPS` at the oracles `O.split.symm (ω₂, h)` is witness
indistinguishable with public outputs for the ring relation at any such oracle, at error `wi`
(`Argument.pubWI_splitRingProofSystem_fix` at `O.IsPt`, whose split is `O.split`). -/
theorem pubWI_w1ArgPS [Fintype Y] [Nonempty Y] [Fintype Y₁] [Nonempty Y₁] [Fintype Coins]
    [Nonempty Coins] (hO : O.ReadsFst sp) {Dq : Set (Bits m)} (hD : Ar.QueriesWithin Dq)
    (hDPt : ∀ z ∈ Dq, ¬ O.IsPt z) {adm : KeyRing (PubKey p prims) N → Prop} {wi : ℕ → ℝ}
    (hwi : NARG.WitnessIndistinguishable Ar.proofLaw (w1ExpRel prims enc bmsg adm) wi)
    (hwi0 : ∀ c, 0 ≤ wi c) (ω₂ : {x // O.IsPt x} → Y) (h₁ : {x // ¬ O.IsPt x} → Y) :
    PubWI (fun h => (w1ArgPS sp prims O βmin tol enc Lp bmsg Ar dec).proofLaw
        (O.split.symm (ω₂, h)))
      RingSignature.RingStmtOf.pub
      (RingSignature.ringRel (w1BaseSigner prims O βmin tol enc Lp bmsg) adm
        (O.split.symm (ω₂, h₁))) wi :=
  Ar.pubWI_splitRingProofSystem_fix sp dec _ _ _ _ _ O.IsPt hwi hwi0 hD hDPt
    (fun x ω _ hz => isPt_of_mem_trace_w1StmtProg sp prims O βmin tol enc Lp bmsg x ω hz) ω₂ h₁
    fun x w hxw => ⟨w, rfl, mem_w1ExpRel_of_ringRel prims hO _ x w hxw⟩

end PS

section Concrete

open GordieHowe.QROM _root_.MLDSA.Concrete GordieHowe.MLDSA.Spec

attribute [local instance] concreteNTTRingOps

variable {m k e : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [Fintype Y₁] [DecidableEq Y₁] {p : Params} {T : ℕ} {Msg : Type} [Fintype Msg]
  [DecidableEq Msg] {N reps : ℕ} [NeZero (bucketCount p)] [Nonempty (MaskBox p)] {βmin : ℚ≥0}
  {tol kr D : ℕ} [NeZero D] {RMsg : Type} [Fintype RMsg] [DecidableEq RMsg]
  {O : W1Oracles (Bits m) Y p (concretePrimitivesKeyGen p) Msg N reps}
  {M : MaskOracle (Bits m) Y p T Msg}
  {bmsg : KeyRing (PubKey p (concretePrimitivesKeyGen p)) N → RMsg → Msg}
  {Qy Proof Pf Coins : Type} [Fintype Proof] [DecidableEq Proof] [Fintype Coins]
  [DecidableEq Coins] [Nonempty Coins]
  {Ar : NARG.QROM.Argument m k e Qy (W1ExpStmt (concretePrimitivesKeyGen p) RMsg N)
    (RingSignature.RingWitOf (FIPSSignature p (concretePrimitivesKeyGen p))) Proof Pf Coins}
  {dec : ∀ h, DecidablePred (Ar.verifier.Accepted h)}
  {adm : KeyRing (PubKey p (concretePrimitivesKeyGen p)) N → Prop} [DecidablePred adm] {n : ℕ}

/-- **Anonymity of the ML-DSA ring signature publishing `w₁` over a non-interactive argument**,
against check-oracle queries, at the concrete primitives of an approved parameter set
(`w1Concrete.anonAdvantage_le_coupling` at `w1ArgPS`, with `readsOff_w1ArgPS` and `pubWI_w1ArgPS`):
for an argument whose queries lie in a set `Dq` holding none of the base signer's points (`hD`,
`hDPt`) and whose proof law is witness indistinguishable for `w1ExpRel` at error `wi` (choice-count
form, `wi` nonnegative), every anonymity adversary with `t` superposition queries whose table reads
the base components only off the mask and check points (`hV`), and every number `Q` of challenges,
the advantage is at most `Q · w1CouplingError + Q · wi (Q · C) + w1NonceTerm k Q t +
w1SampledCheckTerm reps tol s x Q t`. -/
theorem w1Concrete.anonAdvantage_le_coupling_of (sp : RingSignature.OracleSplit Y Y₁ (XOut k e))
    (hp : p.isApproved) (hT : 0 < T) [NeZero βmin] (h : W1OracleFacts O M sp)
    {Dq : Set (Bits m)} (hD : Ar.QueriesWithin Dq) (hDPt : ∀ z ∈ Dq, ¬ O.IsPt z)
    {V : OracleView (Bits m) Y} (hV : V.ReadsOff sp (Set.range M.pt ∪ Set.range O.gPt))
    {wi : ℕ → ℝ}
    (hwi : NARG.WitnessIndistinguishable Ar.proofLaw
      (w1ExpRel (concretePrimitivesKeyGen p) (concreteEnc p) bmsg adm) wi)
    (hwi0 : ∀ c, 0 ≤ wi c) {C : ℕ}
    (hC : (w1Concrete p O M βmin tol kr D bmsg
      (w1ArgPS sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p)
        (hedgedLoop (concretePrimitivesKeyGen p) O M βmin kr D) bmsg Ar dec)
        adm).validChallengeBound n ≤ C)
    {s x : ℝ} (hx : 1 ≤ x) (cp : W1CouplingParams p βmin s) {t : ℕ}
    (A : AnonAdversary (w1Concrete p O M βmin tol kr D bmsg
      (w1ArgPS sp (concretePrimitivesKeyGen p) O βmin tol (concreteEnc p)
        (hedgedLoop (concretePrimitivesKeyGen p) O M βmin kr D) bmsg Ar dec) adm) n V t)
    (Q : ℕ) :
    anonAdvantage A Q ≤
      Q * w1CouplingError (concretePrimitivesKeyGen p) βmin N n s cp.θ C kr D cp.Lk +
        Q * wi (Q * C) +
        w1NonceTerm kr Q t +
        w1SampledCheckTerm reps tol s x Q t :=
  w1Concrete.anonAdvantage_le_coupling sp hp hT h (readsOff_w1ArgPS h) hV
    (pubWI_w1ArgPS h.hO hD hDPt hwi hwi0) hC hx cp A Q

end Concrete

section Oracles

open GordieHowe.QROM (Bits XOut)
open _root_.MLDSA.Concrete GordieHowe.MLDSA.Spec GordieHowe.MLDSA.Regularity

attribute [local instance] concreteNTTRingOps

variable {m k e : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] [Fintype Y₁] [DecidableEq Y₁] {p : Params} {T : ℕ} {Msg : Type} [Fintype Msg]
  [DecidableEq Msg] {N reps : ℕ} [NeZero (bucketCount p)] [Nonempty (MaskBox p)] {βmin : ℚ≥0}
  {tol kr D : ℕ} [NeZero D] {RMsg : Type} [Fintype RMsg] [DecidableEq RMsg]
  {O : W1Oracles (Bits m) Y p (concretePrimitivesKeyGen p) Msg N reps}
  {M : MaskOracle (Bits m) Y p T Msg}
  {bmsg : KeyRing (PubKey p (concretePrimitivesKeyGen p)) N → RMsg → Msg}
  {Qy Proof Pf Coins : Type} [Fintype Proof] [DecidableEq Proof] [Fintype Coins]
  [DecidableEq Coins] [Nonempty Coins]
  {Ar : ∀ (GB : CommitHashBytes p → ChallengeBall p.tau) (GS : Bytes 64 → SecretCoeffs p)
    (GA : Bytes 32 → TqMatrix p.k p.l),
    NARG.QROM.Argument m k e Qy (W1ExpStmt (randomOraclePrimitives GB GS GA) RMsg N)
      (RingSignature.RingWitOf (FIPSSignature p (randomOraclePrimitives GB GS GA))) Proof Pf Coins}
  {dec : ∀ GB GS GA h, DecidablePred ((Ar GB GS GA).verifier.Accepted h)}
  {adm : KeyRing (PubKey p (concretePrimitivesKeyGen p)) N → Prop} [DecidablePred adm] {n : ℕ}

/-- **Anonymity of the ML-DSA ring signature publishing `w₁` with `SampleInBall`, `ExpandS` and
`ExpandA` random oracles over non-interactive arguments** (`w1Scheme.expect_anonAdvantage_le` at
`w1ArgPS` of a family `Ar` of arguments indexed by the three oracles): for arguments whose queries
lie in a set `Dq` holding none of the base signer's points (`hD`, `hDPt`) and whose proof laws are
witness indistinguishable for `w1ExpRel` at error `wi` (choice-count form, `wi` nonnegative), the
averaged bound of the headline. The hypotheses `hPS` and `hwi` of the headline at each triple of
oracles are `readsOff_w1ArgPS` and `Argument.pubWI_splitRingProofSystem_fix` at the base signer's
points (those of `O.atRandomOracles GB GS GA` are those of `O`). -/
theorem w1Scheme.expect_anonAdvantage_le_of (sp : RingSignature.OracleSplit Y Y₁ (XOut k e))
    (hp : p.isApproved) (hT : 0 < T) [NeZero βmin] (hβ1 : (βmin : ℝ≥0∞) ≤ 1)
    (h : W1OracleFacts O M sp) {Dq : Set (Bits m)} (hD : ∀ GB GS GA, (Ar GB GS GA).QueriesWithin Dq)
    (hDPt : ∀ z ∈ Dq, ¬ O.IsPt z)
    {V : OracleView (Bits m) Y} (hV : V.ReadsOff sp (Set.range M.pt ∪ Set.range O.gPt))
    {wi : ℕ → ℝ}
    (hwi : ∀ GB GS GA, NARG.WitnessIndistinguishable (Ar GB GS GA).proofLaw
      (w1ExpRel (randomOraclePrimitives GB GS GA) (concreteEnc p) bmsg adm) wi)
    (hwi0 : ∀ c, 0 ≤ wi c) {C : ℕ}
    (hC : ∀ GB GS GA, (w1Scheme p (randomOraclePrimitives GB GS GA) (concreteEnc p)
        (O.atRandomOracles GB GS GA) M βmin tol kr D bmsg
        (w1ArgPS sp (randomOraclePrimitives GB GS GA) (O.atRandomOracles GB GS GA) βmin tol
          (concreteEnc p) (hedgedLoop (randomOraclePrimitives GB GS GA) (O.atRandomOracles GB GS GA)
            M βmin kr D) bmsg (Ar GB GS GA) (dec GB GS GA)) adm).validChallengeBound n ≤ C)
    [NeZero n] {s θ x : ℝ} (hcp : CheckParams reps tol s x) (hs0 : 0 ≤ s) (hθ0 : 0 < θ)
    (hθ1 : θ < 1) {R : ℝ}
    (hR : 𝔼 GB : CommitHashBytes p → ChallengeBall p.tau, 𝔼 GS : Bytes 64 → SecretCoeffs p,
      regGapAvg (oraclePrimitives GB GS) βmin ≤ R)
    (hCP : commitCollisionBound p ≤ (1 / 2 ^ 17) ^ ringDegree)
    (hK : 1 / 16 ≤ (standinScale p).toReal * Fintype.card (BucketVec p))
    (hW : (2 : ℝ) ^ 4100 ≤ Fintype.card (BucketVec p)) {t : ℕ}
    (A : ∀ GB GS GA,
      AnonAdversary (w1Scheme p (randomOraclePrimitives GB GS GA) (concreteEnc p)
          (O.atRandomOracles GB GS GA) M βmin tol kr D bmsg
          (w1ArgPS sp (randomOraclePrimitives GB GS GA) (O.atRandomOracles GB GS GA) βmin tol
            (concreteEnc p) (hedgedLoop (randomOraclePrimitives GB GS GA)
              (O.atRandomOracles GB GS GA) M βmin kr D) bmsg (Ar GB GS GA) (dec GB GS GA)) adm)
        n V t)
    (Q : ℕ) :
    𝔼 GB : CommitHashBytes p → ChallengeBall p.tau, 𝔼 GS : Bytes 64 → SecretCoeffs p,
      𝔼 GA : Bytes 32 → TqMatrix p.k p.l, anonAdvantage (A GB GS GA) Q ≤
      Q * (2 * (2 * (1 - s)⁻¹ / θ * (n * R) +
            √(N * n * Real.log (C + 1)) /
              (2 ^ 2000 * (θ * (1 - θ) * (1 - s) * (βmin : ℝ≥0∞).toReal))) +
          2 * (kr * (D : ℝ)⁻¹) + 2 * (1 - (βmin : ℝ≥0∞).toReal * θ * (1 - s) / 32) ^ kr) +
        Q * wi (Q * C) +
        w1NonceTerm kr Q t +
        2 * ((√Q + 2 * t) ^ 2 / 2 ^ 240) := by
  have hR' : ∀ GB GS GA, W1OracleFacts (O.atRandomOracles GB GS GA) M sp := fun GB GS GA =>
    ⟨⟨h.hMinj, h.hdisjM⟩, ⟨h.uniformSplit.atRandomOracles GB GS GA, h.hMask⟩,
      ⟨h.hO.atRandomOracles GB GS GA, h.hM⟩⟩
  refine w1Scheme.expect_anonAdvantage_le sp hp hT hβ1 h
    (fun GB GS GA => readsOff_w1ArgPS (hR' GB GS GA)) hV (fun GB GS GA ω₂ h₁ => ?_) hC hcp hs0 hθ0 hθ1 hR hCP hK hW A Q
  exact (Ar GB GS GA).pubWI_splitRingProofSystem_fix sp (dec GB GS GA) _ _ _ _ _ O.IsPt
    (hwi GB GS GA) hwi0 (hD GB GS GA) hDPt (fun x ω _ hz => isPt_of_mem_trace_w1StmtProg sp _
      (O.atRandomOracles GB GS GA) βmin tol _ _ bmsg x ω hz) ω₂ h₁
    fun x w hxw => ⟨w, rfl, mem_w1ExpRel_of_ringRel _ (h.hO.atRandomOracles GB GS GA) _ x w hxw⟩

end Oracles

end GordieHowe.Ring.MLDSAW1
