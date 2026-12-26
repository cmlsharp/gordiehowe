-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.Instance.SPBCSArgument
public import GordieHowe.Applications.Ring.MLDSAW1Unforgeability

@[expose] public section

/-!
# The spBCS instance of the ring publishing `w₁`

The spBCS argument (`SPBCS.toArgument`, `GordieHowe/Applications/Ring/Instance/SPBCSArgument.lean`)
queries the oracle only at encoded spBCS queries, and the proof system of the ring publishing `w₁`
at it.

- `SPBCS.queriesWithin_toArgument`: the prover's and the verifier's queries of the spBCS argument
  lie in the range of `Query.toBits` (`NARG.QROM.Argument.QueriesWithin`).
- `MLDSAW1.w1PS`: the proof system of the ML-DSA ring publishing `w₁` at an spBCS compilation
  (`w1ArgPS` at `SPBCS.toArgument` with `kqOf` verifier queries, acceptance decided by
  `SPBCS.decAcceptedQ`).
-/

namespace GordieHowe

namespace SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm

variable {ι : Type} {k kN kS L e : ℕ} {t : SPTerm ι} {Mg : Merges t} {n : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (n j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)] {X Wit : Type}
  {γ : GrindRoles n} {M : SPBCS Mg (withGrindingP P γ) X k kN kS L e} {Λ : SiteLayout Mg}
  {E : (j : ι) → (M.comp j).Encoder} {V : X → FullTr P t → Bool}
  {Qs : ∀ x, M.IOPQueries (withGrindingV V γ) x} {B : ℕ} {hb : M.FormatBounds Qs B B}
  {G : Internal.GrindSearch M} {R : Type} {honest : Wit → R → CausalProver P t X}

/-- **The spBCS argument queries only encoded queries**: the honest prover, run through
`queryEncoding`, and the verifier, the spBCS expansion mapped by `Query.toBits`
(`QROM.Expansion.queries_map`), query only points `Query.toBits q`. -/
theorem queriesWithin_toArgument (kq : ℕ) :
    (M.toArgument Λ E hb G honest kq).QueriesWithin
      (Set.range (Query.toBits (k := k) (kN := kN) (kS := kS) (L := L))) where
  prover x w c H z hz := by
    have htr : ((M.toArgument Λ E hb G honest kq).prover.prog x w c).trace H =
        ((((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb).mapOutput some).prog
          x w c).trace
          ((queryEncoding (k := k) (kN := kN) (kS := kS) (L := L) (e := e)).decode H)).map
            Query.toBits :=
      OracleProg.trace_mapQuery _ _ _ _
    rw [htr] at hz
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hz
    exact ⟨q, rfl⟩
  verifier h c i := ⟨_, (QROM.Expansion.queries_map _ _ Query.toBits h i).symm⟩

end SPBCS

namespace Ring.MLDSAW1

open _root_.MLDSA GordieHowe.MLDSA GordieHowe.RingSignature GordieHowe.RingSignature.OracleSplit
open GordieHowe.QROM GordieHowe.SPBCS IOP SPTerm GordieHowe.IOP

variable {k kN kS L e : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁]
  (sp : OracleSplit Y Y₁ (XOut k e)) {p : Params} (prims : Primitives p) {Msg : Type} {N reps : ℕ}
  [NeZero (bucketCount p)] [nttOps : NTTRingOps] [Fintype prims.Power2High]
  [DecidableEq prims.Power2High] [Fintype prims.Hint] [DecidableEq prims.Hint] [Fintype Msg]
  [DecidableEq Msg] (O : W1Oracles (Bits (queryBits k kN kS L)) Y p prims Msg N reps)
  (βmin : ℚ≥0) (tol : ℕ) (enc : Vector prims.High p.k → BucketVec p)
  {CLp : Type} [Fintype CLp] [DecidableEq CLp] [Nonempty CLp]
  (Lp : W1Loop (Bits (queryBits k kN kS L)) Y p prims Msg N CLp) {RMsg : Type} [Fintype RMsg]
  [DecidableEq RMsg] (bmsg : KeyRing (PubKey p prims) N → RMsg → Msg)
  {ι : Type} {τ : SPTerm ι} {Mg : Merges τ} {nr : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (nr j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)]
  {γ : GrindRoles nr} (M : SPBCS Mg (withGrindingP P γ) (W1ExpStmt prims RMsg N) k kN kS L e)
  (Λ : SiteLayout Mg) {b : ℕ} [∀ j i, Fintype ((M.comp j).MessageWrite i)]
  (E : (j : ι) → (M.comp j).Encoder) {Vr : W1ExpStmt prims RMsg N → FullTr P τ → Bool}
  {Qs : ∀ x, M.IOPQueries (withGrindingV Vr γ) x} (hb : M.FormatBounds Qs b b)
  (G : Internal.GrindSearch M) {R : Type} [Fintype R] [DecidableEq R] [Nonempty R]
  (honest : RingSignature.RingWit (w1BaseSigner prims O βmin tol enc Lp bmsg) → R →
    CausalProver P τ (W1ExpStmt prims RMsg N))

/-- **The proof system of the ML-DSA ring publishing `w₁`**: the spBCS compilation `M` of an IOP
with grinding for the fixed relation of the program statements, its honest prover grinding with the
honest search `G`, read at ring statements through the members'
commitment hashes from the base component (`w1ArgPS` at the spBCS argument `SPBCS.toArgument` with
`kqOf` verifier queries, acceptance decided by `SPBCS.decAcceptedQ`), the ring witness as the
honest input, every ring statement checked. -/
abbrev w1PS :
    ProofSystem (Bits (queryBits k kN kS L)) Y
      (RingSignature.RingStmt (w1BaseSigner prims O βmin tol enc Lp bmsg))
      (RingSignature.RingWitOf (FIPSSignature p prims)) (spbcsPST M b R) :=
  w1ArgPS sp prims O βmin tol enc Lp bmsg (M.toArgument Λ E hb G honest (kqOf Mg nr b b))
    (fun h => M.decAcceptedQ hb h)

end Ring.MLDSAW1

end GordieHowe
