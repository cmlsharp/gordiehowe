-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.ArgumentSplit
public import GordieHowe.Applications.Ring.MLDSAW1Unforgeability
public import GordieHowe.Applications.Ring.MLDSAW1HiddenPoints
public import GordieHowe.Applications.Ring.MLDSAW1KeyFreeRoute2

@[expose] public section

/-!
# Where the proof system of the ML-DSA ring publishing `w₁` reads the oracle

The proof system of a non-interactive argument `Ar` on the second component of a split oracle
(`Argument.splitRingProofSystem`, `GordieHowe/Applications/Ring/ArgumentSplit.lean`) reads the base
component through the statement program and the second component only on a set `D` holding the
argument's queries (`Argument.QueriesWithin D`).

- `Argument.run_prove_splitRing_congr`, `Argument.verify_splitRing_congr`: the prover's runs and the
  verifier agree at two oracles whose statement programs give the same value on the base components
  and whose second components agree on `D`.
- `Argument.run_prove_splitRing_eq_of_agreeOff`, `Argument.verify_splitRing_eq_of_agreeOff`: for a
  set `Bad` off `D` that the statement program never queries, the prover's runs and the verifier
  agree at two oracles agreeing outside `Bad`.
- `mem_trace_hashesProg`, `mem_trace_w1StmtProg`, `isPt_of_mem_trace_w1StmtProg`: the statement
  program `w1StmtProg` queries only the points `O.muPt (pubTr pk, bmsg R m)` of the ring's keys and
  `O.chPt (u, x.pub)`.
- `w1ArgPS_run_prove_eq_of_agreeOffRange`, `w1ArgPS_verify_eq_of_agreeOffRange`, and the same for
  `w1HPS`: the hypotheses `hPSm`, `hPSv` of `insiderForgeProb_le_w1C2` for oracles agreeing off the
  mask points, when the base signer's points and the points `D` of the argument's queries are not
  mask points.
- `w1ArgPS_run_prove_eq_of_pub`, `proverReadsPub_w1HPS`: `ProverReadsPub` for `w1HPS`, when message
  points are not commitment-hash points.
- `W1MaskQueryFacts`: the encoded spBCS queries are not mask points (the instance's hypothesis).
-/

namespace GordieHowe.NARG.QROM.Argument

open GordieHowe.QROM GordieHowe.RingSignature GordieHowe.RingSignature.OracleSplit
open scoped ENNReal

section System

variable {m k e N : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁]
  (sp : OracleSplit Y Y₁ (XOut k e)) {TS : Signature.SchemeTypes} {RMsg : Type}
  {B : BaseSigner (Bits m) Y N TS RMsg} {Qy X₀ Inp Proof Pf Coins : Type}
  (A : Argument m k e Qy X₀ Inp Proof Pf Coins)
  (dec : ∀ h, DecidablePred (A.verifier.Accepted h))
  (stmtProg : RingStmt B → OracleProg (Bits m) Y₁ X₀) (qS : ℕ)
  (hS : ∀ x, (stmtProg x).QueriesLE qS) (check : RingStmt B → Bool)
  (input : RingStmt B → RingWit B → Option Inp) {D : Set (Bits m)}

/-- **The prover of the split proof system is the same at two oracles** whose statement programs
give the same value on the base components and whose second components agree on a set `D`
holding the argument's queries (`hD`). -/
theorem run_prove_splitRing_congr (hD : A.QueriesWithin D) (x : RingStmt B) (w : RingWit B)
    (c : Coins) {H H' : Bits m → Y}
    (hbase : (stmtProg x).run (base sp H) = (stmtProg x).run (base sp H'))
    (hprf : ∀ z ∈ D, prf sp H z = prf sp H' z) :
    ((A.splitRingProofSystem sp dec stmtProg qS hS check input).prove x w c).run H =
      ((A.splitRingProofSystem sp dec stmtProg qS hS check input).prove x w c).run H' := by
  change ((((stmtProg x).mapQuery id fun y => (sp y).1).bind fun x₀ =>
    (input x w).elim (.pure none) fun y =>
      (A.prover.prog x₀ y c).mapQuery id fun y => (sp y).2)).run H =
    ((((stmtProg x).mapQuery id fun y => (sp y).1).bind fun x₀ =>
    (input x w).elim (.pure none) fun y =>
      (A.prover.prog x₀ y c).mapQuery id fun y => (sp y).2)).run H'
  rw [OracleProg.run_bind, OracleProg.run_bind, OracleProg.run_mapQuery, OracleProg.run_mapQuery]
  change ((input x w).elim (.pure none) fun y =>
      (A.prover.prog ((stmtProg x).run (base sp H)) y c).mapQuery id fun y => (sp y).2).run H =
    ((input x w).elim (.pure none) fun y =>
      (A.prover.prog ((stmtProg x).run (base sp H')) y c).mapQuery id fun y => (sp y).2).run H'
  rw [hbase]
  rcases input x w with _ | y
  · rfl
  · simp only [Option.elim_some, OracleProg.run_mapQuery]
    exact hD.run_prover_congr hprf _ y c

/-- **The verifier of the split proof system is the same at two oracles** whose statement programs
give the same value on the base components and whose second components agree on a set `D` holding
the argument's queries (`hD`). -/
theorem verify_splitRing_congr (hD : A.QueriesWithin D) (x : RingStmt B) (π : Option Proof)
    {H H' : Bits m → Y}
    (hbase : (stmtProg x).run (base sp H) = (stmtProg x).run (base sp H'))
    (hprf : ∀ z ∈ D, prf sp H z = prf sp H' z) :
    (A.splitRingProofSystem sp dec stmtProg qS hS check input).verify H x π =
      (A.splitRingProofSystem sp dec stmtProg qS hS check input).verify H' x π := by
  have hcl : A.splitClaim stmtProg (base sp H) x π = A.splitClaim stmtProg (base sp H') x π := by
    simp only [splitClaim, hbase]
  rw [Bool.eq_iff_iff, verify_splitRingProofSystem_eq_true_iff,
    verify_splitRingProofSystem_eq_true_iff, hcl]
  refine and_congr Iff.rfl (exists_congr fun c => and_congr Iff.rfl ?_)
  exact hD.accepted_congr (fun z hz => congrArg (outEquiv k e) (hprf z hz)) c

variable {sp stmtProg} in
/-- The statement program gives the same value at two oracles agreeing outside a set it never
queries. -/
theorem run_base_eq_of_agreeOff {Bad : Set (Bits m)}
    (hq : ∀ x (ω : Bits m → Y₁), ∀ z ∈ (stmtProg x).trace ω, z ∉ Bad)
    (x : RingStmt B) {H H' : Bits m → Y} (hH : ∀ z ∉ Bad, H z = H' z) :
    (stmtProg x).run (base sp H) = (stmtProg x).run (base sp H') :=
  OracleProg.run_congr (stmtProg x) fun z hz => by
    simp only [base, hH z (hq x _ z hz)]

/-- **The prover of the split proof system is the same at two oracles agreeing outside `Bad`**, a
set off the argument's queries (`hD`, `hBad`) that the statement program never queries. -/
theorem run_prove_splitRing_eq_of_agreeOff (hD : A.QueriesWithin D) (Bad : Set (Bits m))
    (hBad : ∀ z ∈ D, z ∉ Bad)
    (hq : ∀ x (ω : Bits m → Y₁), ∀ z ∈ (stmtProg x).trace ω, z ∉ Bad)
    (x : RingStmt B) (w : RingWit B) (c : Coins) {H H' : Bits m → Y}
    (hH : ∀ z ∉ Bad, H z = H' z) :
    ((A.splitRingProofSystem sp dec stmtProg qS hS check input).prove x w c).run H =
      ((A.splitRingProofSystem sp dec stmtProg qS hS check input).prove x w c).run H' :=
  A.run_prove_splitRing_congr sp dec stmtProg qS hS check input hD x w c
    (run_base_eq_of_agreeOff hq x hH) fun z hz => by simp only [prf, hH _ (hBad z hz)]

/-- **The verifier of the split proof system is the same at two oracles agreeing outside `Bad`**,
a set off the argument's queries (`hD`, `hBad`) that the statement program never queries. -/
theorem verify_splitRing_eq_of_agreeOff (hD : A.QueriesWithin D) (Bad : Set (Bits m))
    (hBad : ∀ z ∈ D, z ∉ Bad)
    (hq : ∀ x (ω : Bits m → Y₁), ∀ z ∈ (stmtProg x).trace ω, z ∉ Bad)
    (x : RingStmt B) (π : Option Proof) {H H' : Bits m → Y} (hH : ∀ z ∉ Bad, H z = H' z) :
    (A.splitRingProofSystem sp dec stmtProg qS hS check input).verify H x π =
      (A.splitRingProofSystem sp dec stmtProg qS hS check input).verify H' x π :=
  A.verify_splitRing_congr sp dec stmtProg qS hS check input hD x π
    (run_base_eq_of_agreeOff hq x hH) fun z hz => by simp only [prf, hH _ (hBad z hz)]

end System

end GordieHowe.NARG.QROM.Argument

namespace GordieHowe.Ring.MLDSAW1

open _root_.MLDSA GordieHowe.MLDSA GordieHowe.RingSignature GordieHowe.RingSignature.OracleSplit
open Quantum GordieHowe.QROM IOP SPTerm GordieHowe.IOP
open scoped ENNReal

/-! ### The points the statement program queries -/

section Stmt

variable {X Y Y₁ Y₂ : Type} [AddGroup Y] [AddGroup Y₁] [AddGroup Y₂] (sp : OracleSplit Y Y₁ Y₂)
  {p : Params} (prims : Primitives p) {Msg : Type} {N reps : ℕ}
  (O : W1Oracles X Y p prims Msg N reps)

/-- **The hash program queries only the message points of its keys and commitment-hash points at
`w₁`.** -/
theorem mem_trace_hashesProg (m : Msg) (w1 : BucketVec p) (ω : X → Y₁) :
    ∀ (l : List (PubKey p prims)) (z : X), z ∈ (hashesProg sp prims O m w1 l).trace ω →
      (∃ pk ∈ l, z = O.muPt (pubTr prims pk, m)) ∨ ∃ u, z = O.chPt (u, w1)
  | [], z, hz => by simp [hashesProg, OracleProg.trace_pure] at hz
  | pk :: l, z, hz => by
    simp only [hashesProg, OracleProg.trace_query, OracleProg.trace_mapOutput, List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · exact Or.inl ⟨pk, by simp, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
    · rcases mem_trace_hashesProg m w1 ω l z hz with ⟨pk', hpk', rfl⟩ | h
      · exact Or.inl ⟨pk', by simp [hpk'], rfl⟩
      · exact Or.inr h

variable [NeZero (bucketCount p)] [nttOps : NTTRingOps] [Fintype prims.Power2High]
  [DecidableEq prims.Power2High] [Fintype prims.Hint] [DecidableEq prims.Hint] [Fintype Msg]
  [DecidableEq Msg] (βmin : ℚ≥0) (tol : ℕ)
  (enc : Vector prims.High p.k → BucketVec p) {CL : Type} [Fintype CL] [DecidableEq CL] [Nonempty CL] (L : W1Loop X Y p prims Msg N CL) {RMsg : Type}
  [Fintype RMsg] [DecidableEq RMsg] (bmsg : KeyRing (PubKey p prims) N → RMsg → Msg)

omit [NeZero (bucketCount p)] in
/-- **The statement program queries only the message points of the ring's keys and the
commitment-hash points `O.chPt (u, x.pub)`.** -/
theorem mem_trace_w1StmtProg
    (x : RingSignature.RingStmt (w1BaseSigner prims O βmin tol enc L bmsg)) (ω : X → Y₁) {z : X}
    (hz : z ∈ (w1StmtProg sp prims O bmsg x).trace ω) :
    (∃ pk ∈ (x.ring.1 : List (PubKey p prims)), z = O.muPt (pubTr prims pk, bmsg x.ring x.msg)) ∨
      ∃ u, z = O.chPt (u, x.pub) := by
  rw [w1StmtProg, OracleProg.trace_mapOutput] at hz
  exact mem_trace_hashesProg sp prims O _ _ ω _ z hz

omit [NeZero (bucketCount p)] in
/-- **The statement program queries only points of the base signer's oracles.** -/
theorem isPt_of_mem_trace_w1StmtProg
    (x : RingSignature.RingStmt (w1BaseSigner prims O βmin tol enc L bmsg)) (ω : X → Y₁) {z : X}
    (hz : z ∈ (w1StmtProg sp prims O bmsg x).trace ω) : O.IsPt z := by
  rcases mem_trace_w1StmtProg sp prims O βmin tol enc L bmsg x ω hz with ⟨_, _, rfl⟩ | ⟨_, rfl⟩
  · exact Or.inl ⟨_, rfl⟩
  · exact Or.inr (Or.inl ⟨_, rfl⟩)

end Stmt

/-! ### The proof system of the ring off the mask points and off the other commitment hashes -/

section PS

variable {m k e : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁]
  {sp : OracleSplit Y Y₁ (XOut k e)} {p : Params} {prims : Primitives p} {Msg : Type} {N reps : ℕ}
  [NeZero (bucketCount p)] [nttOps : NTTRingOps] [Fintype prims.Power2High]
  [DecidableEq prims.Power2High] [Fintype prims.Hint] [DecidableEq prims.Hint] [Fintype Msg]
  [DecidableEq Msg] {O : W1Oracles (Bits m) Y p prims Msg N reps}
  {βmin : ℚ≥0} {tol : ℕ} {enc : Vector prims.High p.k → BucketVec p}
  {CLp : Type} [Fintype CLp] [DecidableEq CLp] [Nonempty CLp] {Lp : W1Loop (Bits m) Y p prims Msg N CLp} {RMsg : Type} [Fintype RMsg]
  [DecidableEq RMsg] {bmsg : KeyRing (PubKey p prims) N → RMsg → Msg}
  {Qy Proof Pf Coins : Type} [Fintype Proof] [DecidableEq Proof] [Fintype Coins]
  [DecidableEq Coins] [Nonempty Coins]
  {Ar : NARG.QROM.Argument m k e Qy (W1ExpStmt prims RMsg N)
    (RingSignature.RingWitOf (FIPSSignature p prims)) Proof Pf Coins}
  {dec : ∀ h, DecidablePred (Ar.verifier.Accepted h)}
  {T : ℕ} {Mo : MaskOracle (Bits m) Y p T Msg}

omit [NeZero (bucketCount p)] in
/-- The statement program never queries a mask point when the base signer's points are not mask
points. -/
theorem w1StmtProg_avoids_mask (hdisjM : ∀ x, O.IsPt x → x ∉ Set.range Mo.pt)
    (x : RingSignature.RingStmt (w1BaseSigner prims O βmin tol enc Lp bmsg))
    (ω : Bits m → Y₁) :
    ∀ z ∈ (w1StmtProg sp prims O bmsg x).trace ω, z ∉ Set.range Mo.pt :=
  fun _ hz => hdisjM _ (isPt_of_mem_trace_w1StmtProg sp prims O βmin tol enc Lp bmsg x ω hz)

omit [NeZero (bucketCount p)] in
/-- **The prover of the ring reads no mask point** (`hPSm` of `insiderForgeProb_le_w1C2`): when the
base signer's points and the points `D` of the argument's queries (`hD`) are not mask points. -/
theorem w1ArgPS_run_prove_eq_of_agreeOffRange {Dq : Set (Bits m)} (hD : Ar.QueriesWithin Dq)
    (hdisjM : ∀ x, O.IsPt x → x ∉ Set.range Mo.pt) (hdisjQ : ∀ z ∈ Dq, z ∉ Set.range Mo.pt) :
    ∀ x w c H H', Quantum.AgreeOffRange Mo.pt H H' →
      ((w1ArgPS sp prims O βmin tol enc Lp bmsg Ar dec).prove x w c).run H =
        ((w1ArgPS sp prims O βmin tol enc Lp bmsg Ar dec).prove x w c).run H' :=
  fun x w c _ _ hH => Ar.run_prove_splitRing_eq_of_agreeOff sp dec _ _ _ _ _ hD _ hdisjQ
    (fun x ω => w1StmtProg_avoids_mask hdisjM x ω) x w c hH

omit [NeZero (bucketCount p)] in
/-- **The verifier of the ring reads no mask point** (`hPSv` of `insiderForgeProb_le_w1C2`): when
the base signer's points and the points `D` of the argument's queries (`hD`) are not mask points. -/
theorem w1ArgPS_verify_eq_of_agreeOffRange {Dq : Set (Bits m)} (hD : Ar.QueriesWithin Dq)
    (hdisjM : ∀ x, O.IsPt x → x ∉ Set.range Mo.pt) (hdisjQ : ∀ z ∈ Dq, z ∉ Set.range Mo.pt) :
    ∀ x π H H', Quantum.AgreeOffRange Mo.pt H H' →
      (w1ArgPS sp prims O βmin tol enc Lp bmsg Ar dec).verify H x π =
        (w1ArgPS sp prims O βmin tol enc Lp bmsg Ar dec).verify H' x π :=
  fun x π _ _ hH => Ar.verify_splitRing_eq_of_agreeOff sp dec _ _ _ _ _ hD _ hdisjQ
    (fun x ω => w1StmtProg_avoids_mask hdisjM x ω) x π hH

omit [NeZero (bucketCount p)] in
/-- **The prover of the ring reads the base component only at the commitment hashes of the
statement's public value and off the commitment-hash points**: two oracles with the same second
components everywhere, agreeing off the commitment-hash points and at the points `chPt (u, x.pub)`,
give the same proof, when message points are not commitment-hash points. -/
theorem w1ArgPS_run_prove_eq_of_pub {Dq : Set (Bits m)} (hD : Ar.QueriesWithin Dq)
    (hdisj : ∀ a b, O.muPt a ≠ O.chPt b)
    (x : RingSignature.RingStmt (w1BaseSigner prims O βmin tol enc Lp bmsg))
    (w : RingSignature.RingWitOf (FIPSSignature p prims))
    (c : (w1ArgPS sp prims O βmin tol enc Lp bmsg Ar dec).Coins)
    (H₁ H₂ : Bits m → Y) (h2 : ∀ z, (sp (H₁ z)).2 = (sp (H₂ z)).2)
    (h1 : ∀ z, (z ∉ Set.range O.chPt ∨ ∃ u, z = O.chPt (u, x.pub)) → H₁ z = H₂ z) :
    ((w1ArgPS sp prims O βmin tol enc Lp bmsg Ar dec).prove x w c).run H₁ =
      ((w1ArgPS sp prims O βmin tol enc Lp bmsg Ar dec).prove x w c).run H₂ := by
  refine Ar.run_prove_splitRing_congr sp dec _ _ _ _ _ hD x w c ?_ fun z _ => h2 z
  refine OracleProg.run_congr _ fun z hz => ?_
  have hz' : z ∉ Set.range O.chPt ∨ ∃ u, z = O.chPt (u, x.pub) := by
    rcases mem_trace_w1StmtProg sp prims O βmin tol enc Lp bmsg x _ hz with ⟨_, _, rfl⟩ | h
    · exact Or.inl fun ⟨b', hb'⟩ => hdisj _ b' hb'.symm
    · exact Or.inr h
  simp only [base, h1 z hz']

end PS

/-! ### The hedged proof system -/

section Hedged

open GordieHowe.QROM

variable {p : Params} {T : ℕ} {Msg : Type} {N reps : ℕ}
  {m kh e : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁] [Fintype Y] [DecidableEq Y]
  [Nonempty Y] {sp : OracleSplit Y Y₁ (XOut kh e)} {prims : Primitives p}
  [NeZero (bucketCount p)] [nttOps : NTTRingOps] [Fintype prims.Power2High]
  [DecidableEq prims.Power2High] [Fintype prims.Hint] [DecidableEq prims.Hint]
  [Nonempty (MaskBox p)] [Fintype Msg] [DecidableEq Msg]
  {O : W1Oracles (Bits m) Y p prims Msg N reps}
  {Mo : MaskOracle (Bits m) Y p T Msg} {βmin : ℚ≥0} {tol : ℕ}
  {enc : Vector prims.High p.k → BucketVec p} {k D : ℕ} [NeZero D] {RMsg : Type} [Fintype RMsg]
  [DecidableEq RMsg] {bmsg : KeyRing (PubKey p prims) N → RMsg → Msg}
  {Qy Proof Pf Coins : Type} [Fintype Proof] [DecidableEq Proof] [Fintype Coins]
  [DecidableEq Coins] [Nonempty Coins]
  {Ar : NARG.QROM.Argument m kh e Qy (W1ExpStmt prims RMsg N)
    (RingSignature.RingWitOf (FIPSSignature p prims)) Proof Pf Coins}
  {dec : ∀ h, DecidablePred (Ar.verifier.Accepted h)}
  {chk : RingSignature.RingStmt (freshBase prims O Mo βmin tol enc k D bmsg) → Bool}

/-- **The hedged prover reads no mask point** (`hPSm` of `insiderForgeProb_le_w1C2` for `w1HPS`),
for any check. -/
theorem w1HPS_run_prove_eq_of_agreeOffRange {Dq : Set (Bits m)} (hD : Ar.QueriesWithin Dq)
    (hdisjM : ∀ x, O.IsPt x → x ∉ Set.range Mo.pt) (hdisjQ : ∀ z ∈ Dq, z ∉ Set.range Mo.pt) :
    ∀ x w c H H', Quantum.AgreeOffRange Mo.pt H H' →
      ((w1HPS sp prims O Mo βmin tol enc k D bmsg Ar dec chk).prove x w c).run H =
        ((w1HPS sp prims O Mo βmin tol enc k D bmsg Ar dec chk).prove x w c).run H' :=
  fun x w c _ _ hH => Ar.run_prove_splitRing_eq_of_agreeOff sp dec
    (w1StmtProg sp prims O bmsg) (2 * N)
    (w1StmtProg_queries sp prims O bmsg) chk
    (fun _ w => some w) hD
    _ hdisjQ (fun x ω => w1StmtProg_avoids_mask hdisjM x ω) x w c hH

/-- **The hedged verifier reads no mask point** (`hPSv` of `insiderForgeProb_le_w1C2` for
`w1HPS`), for any check. -/
theorem w1HPS_verify_eq_of_agreeOffRange {Dq : Set (Bits m)} (hD : Ar.QueriesWithin Dq)
    (hdisjM : ∀ x, O.IsPt x → x ∉ Set.range Mo.pt) (hdisjQ : ∀ z ∈ Dq, z ∉ Set.range Mo.pt) :
    ∀ x π H H', Quantum.AgreeOffRange Mo.pt H H' →
      (w1HPS sp prims O Mo βmin tol enc k D bmsg Ar dec chk).verify H x π =
        (w1HPS sp prims O Mo βmin tol enc k D bmsg Ar dec chk).verify H' x π :=
  fun x π _ _ hH => Ar.verify_splitRing_eq_of_agreeOff sp dec
    (w1StmtProg sp prims O bmsg) (2 * N)
    (w1StmtProg_queries sp prims O bmsg) chk
    (fun _ w => some w) hD
    _ hdisjQ (fun x ω => w1StmtProg_avoids_mask hdisjM x ω) x π hH

omit [Fintype Y] [DecidableEq Y] [Nonempty Y] in
/-- **`ProverReadsPub` for the hedged proof system**, for any check, when message points are not
commitment-hash points. -/
theorem proverReadsPub_w1HPS {Dq : Set (Bits m)} (hD : Ar.QueriesWithin Dq)
    (hdisj : ∀ a b, O.muPt a ≠ O.chPt b) :
    ProverReadsPub O (w1HPS sp prims O Mo βmin tol enc k D bmsg Ar dec chk) sp := by
  intro x w c H₁ H₂ h2 h1
  refine Ar.run_prove_splitRing_congr sp dec
    (w1StmtProg sp prims O bmsg) (2 * N)
    (w1StmtProg_queries sp prims O bmsg) chk
    (fun _ w => some w) hD
    _ _ c ?_ fun z _ => h2 z
  refine OracleProg.run_congr _ fun z hz => ?_
  have hz' : z ∉ Set.range O.chPt ∨ ∃ u, z = O.chPt (u, x.pub) := by
    rcases mem_trace_w1StmtProg sp prims O βmin tol enc _ bmsg _ _ hz with ⟨_, _, rfl⟩ | h
    · exact Or.inl fun ⟨b', hb'⟩ => hdisj _ b' hb'.symm
    · exact Or.inr h
  simp only [base, h1 z hz']

end Hedged

/-- **The spBCS queries are not mask points**: no encoded query `Query.toBits q` of the spBCS
argument with parameters `kh`, `kN`, `kS`, `L` is a point of the mask oracle `MO`. The Prop field is
a hypothesis the user supplies; `w1M_maskQueryFacts` proves it for the concrete mask oracle. -/
structure W1MaskQueryFacts {Y : Type} {p : Params} {T : ℕ} {Msg : Type} (kh kN kS L : ℕ)
    (MO : MaskOracle (Bits (queryBits kh kN kS L)) Y p T Msg) : Prop where
  /-- No encoded query is a mask point. -/
  toBits_notMem : ∀ q : Query kh kN kS L, Query.toBits q ∉ Set.range MO.pt

end GordieHowe.Ring.MLDSAW1
