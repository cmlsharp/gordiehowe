-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.ArgumentRing
public import GordieHowe.Applications.Ring.MLDSAW1Split
public import GordieHowe.Model.RingSignature.WithVerify
public import GordieHowe.Model.RingSignature.VerifiesBy
public import GordieHowe.Model.NARG.VerifierProg

@[expose] public section

/-!
# The ring proof system of an argument on the second component of a split oracle

For a ring signature whose oracle `H : X → Y` splits additively as `sp : Y ≃+ Y₁ × XOut k e`
(`GordieHowe/Applications/Ring/MLDSAW1Split.lean`), a non-interactive argument `A` over statements
`X₀` as a `RingSignature.ProofSystem` over `H`: a ring statement `x` is read as the statement
`stmtProg x` by a classical program on the base component `base sp H`, and proved and verified by
`A` on the second component `prf sp H`.

- `ProofSystem.CompiledBySplit PS sp V`: a proof system whose verifier is, at each value `ω` of the
  base component, the acceptance of the verifier `V` against the second component on claims whose
  statement is `stmtAt ω x`.
- `Argument.splitRingProofSystem sp A dec stmtProg qS hS check input`: the proof system: the prover
  runs `stmtProg x` on the base component, then `A`'s prover on that statement with the honest
  input `input x w`, on the second component; the verifier accepts when `x` passes `check` and
  `A`'s verifier accepts the claim `(stmtProg x (base), toPf π)` against the second component,
  decided by `dec`. `Argument.verify_splitRingProofSystem_eq_true_iff`,
  `Argument.run_prove_splitRingProofSystem`.
- `Argument.compiledBySplit_splitRingProofSystem`: it is given by `A`'s verifier at the statements
  `(stmtProg x).run ω`. `Argument.proofLaw_splitRingProofSystem`: the law of an honest proof is
  `A`'s proof law at the second component.
- `Argument.readsOff_splitRingProofSystem`: its prover reads the second component everywhere and
  the base component only at the queries of `stmtProg`.
- `Argument.pubWI_splitRingProofSystem_fix`: witness indistinguishability with public outputs at
  the oracles with fixed values on a set of points that the statement program reads and the
  argument does not, from the argument's choice-count witness indistinguishability.
- `Argument.splitVerifyProg`, `Argument.verifiesBy_splitRingProofSystem`: its verifier is a
  classical oracle program with at most `qS + kq` queries (`ProofSystem.VerifiesBy`).
- `Argument.verify_splitRingProofSystem_check`, `Argument.insiderForgeProb_le_splitRingProofSystem_check`,
  `Argument.jointForgeProb_le_splitRingProofSystem_check`: with a check `check'` accepting the
  statements with a nonempty ring that `check` accepts, the scheme with `check` accepts what the
  one with `check'` accepts on a nonempty ring, so its forgery probability (BKM06 Definition 7, and
  in the joint-security game) is at most that of the relabelled adversary against the scheme with
  `check'` plus the probability of a forgery on the empty ring (`forgeProb_le_withVerify`).
-/

namespace GordieHowe.RingSignature

open GordieHowe.QROM

/-- **A proof system compiled by `V` at each value of the base component** of the split `sp`: the
statement `stmtAt ω x` of a ring statement at the base component `ω`, the claims of a statement and
a proof at `ω`, whose statement is `stmtAt ω x` (`stmt_eq`), and on which `V` accepts against the
second component whenever the proof system accepts (`accepted_of_verify`). -/
structure ProofSystem.CompiledBySplit {m k e : ℕ}
    {Y Y₁ Stmt Wit Cl X₀ : Type} [AddGroup Y] [AddGroup Y₁] {TPS : PSTypes}
    (PS : ProofSystem (Bits m) Y Stmt Wit TPS) (sp : OracleSplit Y Y₁ (XOut k e))
    (V : NARG.QROM.Verifier m k e Cl X₀) where
  /-- The statement of a ring statement at a base component. -/
  stmtAt : (Bits m → Y₁) → Stmt → X₀
  /-- The claim of a statement and a proof at a base component. -/
  claim : (Bits m → Y₁) → Stmt → PS.Proof → Option Cl
  /-- The claim's statement is the statement at the base component. -/
  stmt_eq : ∀ ω x π c, c ∈ claim ω x π → V.stmt c = stmtAt ω x
  /-- An accepted proof has a claim that the verifier accepts against the second component. -/
  accepted_of_verify : ∀ H x π, PS.verify H x π = true →
    ∃ c ∈ claim (OracleSplit.base sp H) x π, V.Accepted (outEquiv k e ∘ OracleSplit.prf sp H) c

end GordieHowe.RingSignature

namespace GordieHowe.NARG.QROM.Argument

open GordieHowe.QROM GordieHowe.RingSignature GordieHowe.RingSignature.OracleSplit
open scoped ENNReal

variable {m k e N : ℕ} {Y Y₁ : Type} [AddGroup Y] [AddGroup Y₁]
  (sp : OracleSplit Y Y₁ (XOut k e)) {T : Signature.SchemeTypes} {RMsg : Type}
  {B : BaseSigner (Bits m) Y N T RMsg} {Qy X₀ Inp Proof Pf Coins : Type}
  (A : Argument m k e Qy X₀ Inp Proof Pf Coins)
  (dec : ∀ h, DecidablePred (A.verifier.Accepted h))
  (stmtProg : RingStmt B → OracleProg (Bits m) Y₁ X₀) (qS : ℕ)
  (hS : ∀ x, (stmtProg x).QueriesLE qS) (check : RingStmt B → Bool)
  (input : RingStmt B → RingWit B → Option Inp)

/-- **The claim of a ring statement and a proof at a base component** `ω`:
`(stmtProg x (ω), toPf π)` for a proof `π`, none for the missing proof. -/
def splitClaim (ω : Bits m → Y₁) (x : RingStmt B) (π : Option Proof) : Option (Claim X₀ Pf) :=
  π.map fun p => ⟨(stmtProg x).run ω, A.toPf p⟩

/-- **The argument on the second component of the split `sp` as a ring proof system**: the prover
runs `stmtProg x` on the base component and then, at the honest input `input x w` (the missing
proof when there is none), `A`'s prover on that statement, on the second component; the verifier
accepts `π` on `x` at `H` exactly when `x` passes `check` and `A`'s verifier accepts
`splitClaim (base sp H) x π` against the second component `prf sp H`, decided by `dec`. -/
def splitRingProofSystem :
    ProofSystem (Bits m) Y (RingStmt B) (RingWit B) (ringPST Proof Coins) where
  q := qS + A.prover.q
  prove x w c := ((stmtProg x).mapQuery id fun y => (sp y).1).bind fun x₀ =>
    (input x w).elim (.pure none) fun y => (A.prover.prog x₀ y c).mapQuery id fun y => (sp y).2
  prove_queries x w c := by
    refine OracleProg.QueriesLE.bind (fun H => ?_) fun x₀ => ?_
    · rw [OracleProg.length_trace_mapQuery]
      exact hS x _
    · rcases input x w with _ | y
      · exact (OracleProg.QueriesLE.pure _ _).mono (Nat.zero_le _)
      · intro H
        rw [Option.elim_some, OracleProg.length_trace_mapQuery]
        exact A.prover.prog_queries x₀ y c _
  verify H x π :=
    haveI := dec (outEquiv k e ∘ prf sp H)
    check x && decide (∃ c ∈ A.splitClaim stmtProg (base sp H) x π,
      A.verifier.Accepted (outEquiv k e ∘ prf sp H) c)

/-- **The split proof system accepts exactly the checked statements whose claims `A`'s verifier
accepts against the second component.** -/
theorem verify_splitRingProofSystem_eq_true_iff (H : Bits m → Y) (x : RingStmt B)
    (π : Option Proof) :
    (A.splitRingProofSystem sp dec stmtProg qS hS check input).verify H x π = true ↔
      check x = true ∧ ∃ c ∈ A.splitClaim stmtProg (base sp H) x π,
        A.verifier.Accepted (outEquiv k e ∘ prf sp H) c := by
  letI := dec (outEquiv k e ∘ prf sp H)
  change (check x && decide _) = true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_iff]

omit [AddGroup Y] [AddGroup Y₁] in
/-- **The statement of a claim at a base component is the statement there.** -/
theorem stmt_of_mem_splitClaim {ω : Bits m → Y₁} {x : RingStmt B} {π : Option Proof}
    {c : Claim X₀ Pf} (hc : c ∈ A.splitClaim stmtProg ω x π) :
    A.verifier.stmt c = (stmtProg x).run ω := by
  obtain ⟨p, -, rfl⟩ := Option.mem_map.1 hc
  exact A.verifier_stmt _

/-- **An honest proof is `A`'s proof of the statement on the second component**: at the honest
input `y = input x w`, the prover's proof at `H` is `A`'s proof of `(stmtProg x).run (base sp H)`
with `y`, against `prf sp H`. -/
theorem run_prove_splitRingProofSystem (H : Bits m → Y) (x : RingStmt B) (w : RingWit B)
    {y : Inp} (hy : input x w = some y) (c : Coins) :
    ((A.splitRingProofSystem sp dec stmtProg qS hS check input).prove x w c).run H =
      (A.prover.prog ((stmtProg x).run (base sp H)) y c).run (prf sp H) := by
  change ((((stmtProg x).mapQuery id fun y => (sp y).1).bind fun x₀ =>
    (input x w).elim (.pure none) fun y =>
      (A.prover.prog x₀ y c).mapQuery id fun y => (sp y).2)).run H = _
  rw [OracleProg.run_bind, OracleProg.run_mapQuery, hy, Option.elim_some, OracleProg.run_mapQuery]
  rfl

/-- **The law of an honest proof of the split proof system** at the honest input
`y = input x w` is `A`'s proof law at the second component `prf sp H` and the statement
`(stmtProg x).run (base sp H)`. -/
theorem proofLaw_splitRingProofSystem [Fintype Coins] [Nonempty Coins] (H : Bits m → Y)
    (x : RingStmt B) (w : RingWit B) {y : Inp} (hy : input x w = some y) :
    (A.splitRingProofSystem sp dec stmtProg qS hS check input).proofLaw H x w =
      A.proofLaw (prf sp H) ((stmtProg x).run (base sp H)) y := by
  rw [RingSignature.ProofSystem.proofLaw, proofLaw_eq]
  congr 1
  funext c
  exact A.run_prove_splitRingProofSystem sp dec stmtProg qS hS check input H x w hy c

/-- **The split proof system is compiled by `A`'s verifier at the statements**
`(stmtProg x).run ω`. -/
def compiledBySplit_splitRingProofSystem :
    (A.splitRingProofSystem sp dec stmtProg qS hS check input).CompiledBySplit sp A.verifier where
  stmtAt ω x := (stmtProg x).run ω
  claim ω x π := A.splitClaim stmtProg ω x π
  stmt_eq _ _ _ _ hc := A.stmt_of_mem_splitClaim stmtProg hc
  accepted_of_verify H x π h :=
    ((A.verify_splitRingProofSystem_eq_true_iff sp dec stmtProg qS hS check input H x π).1 h).2

/-- **The prover reads the base component only at the queries of the statement program**: for a
set `S` of points that `stmtProg` never queries, at any oracle, the prover meets
`ProofSystem.ReadsOff sp S`. -/
theorem readsOff_splitRingProofSystem (S : Set (Bits m))
    (hq : ∀ x (ω : Bits m → Y₁) (z : Bits m), z ∈ (stmtProg x).trace ω → z ∉ S) :
    (A.splitRingProofSystem sp dec stmtProg qS hS check input).ReadsOff sp S := by
  intro x w c H H' hp hS'
  have hprf : prf sp H = prf sp H' := funext hp
  have hbase : (stmtProg x).run (base sp H) = (stmtProg x).run (base sp H') :=
    OracleProg.run_congr (stmtProg x) fun z hz => by
      have hz' := hq x _ z hz
      simp only [base, hS' z hz']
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
    exact congrArg (fun G => (A.prover.prog ((stmtProg x).run (base sp H')) y c).run G) hprf

/-- **The verifier of the split proof system, as a program**: for a statement passing `check`, the
statement program on the base component, then for a proof `some p` the argument's verifier as a
program (`NARG.Verifier.prog`) on the claim `(x₀, toPf p)` against the second component read
through `outEquiv`; `false` otherwise. -/
noncomputable def splitVerifyProg (x : RingStmt B) (π : Option Proof) :
    OracleProg (Bits m) Y Bool :=
  if check x then
    ((stmtProg x).mapQuery id fun y => (sp y).1).bind fun x₀ =>
      π.elim (.pure false) fun p =>
        (A.verifier.prog ⟨x₀, A.toPf p⟩).mapQuery id fun y => outEquiv k e (sp y).2
  else .pure false

/-- **The verifier of the split proof system is the program `splitVerifyProg`**, with at most
`qS + kq` queries. -/
theorem verifiesBy_splitRingProofSystem :
    (A.splitRingProofSystem sp dec stmtProg qS hS check input).VerifiesBy
      (A.splitVerifyProg sp stmtProg check) (qS + A.verifier.kq) := by
  refine ⟨fun H x (π : Option Proof) => ?_, fun x (π : Option Proof) => ?_⟩
  · classical
    rw [Bool.eq_iff_iff, verify_splitRingProofSystem_eq_true_iff]
    unfold splitVerifyProg
    cases hc : check x
    · simp
    · rcases π with _ | p
      · simp [splitClaim]
      · simp only [↓reduceIte, OracleProg.run_bind, OracleProg.run_mapQuery, Option.elim_some,
          NARG.Verifier.run_prog_eq, splitClaim, Option.map_some, Option.mem_def,
          Option.some.injEq, exists_eq_left', true_and, decide_eq_true_eq]
        exact Iff.rfl
  · unfold splitVerifyProg
    split_ifs
    · refine OracleProg.QueriesLE.bind (fun H => ?_) fun x₀ => ?_
      · rw [OracleProg.length_trace_mapQuery]
        exact hS x _
      · rcases π with _ | p
        · exact OracleProg.QueriesLE.pure _ _
        · intro H
          rw [Option.elim_some, OracleProg.length_trace_mapQuery]
          exact NARG.Verifier.prog_queriesLE _ _ _
    · exact OracleProg.QueriesLE.pure _ _

section Check

variable {check} (check' : RingStmt B → Bool) {adm : KeyRing B.PK N → Prop}
  [DecidablePred adm] [DecidableEq T.PK]

/-- **The scheme with the check `check'` accepts what the scheme with `check` accepts on a
nonempty ring**, when `check'` accepts the statements with a nonempty ring that `check` accepts
(`hc`). -/
theorem verify_splitRingProofSystem_check
    (hc : ∀ x, check x = true → x.ring.1 ≠ [] → check' x = true) :
    ∀ H R m σ,
      (ofBase B (A.splitRingProofSystem sp dec stmtProg qS hS check input) adm).verify
          H R m σ = true → ¬ R.1 = [] →
        (ofBase B (A.splitRingProofSystem sp dec stmtProg qS hS check' input) adm).verify
          H R m σ = true := by
  intro H R m σ h hR
  have h' := (A.verify_splitRingProofSystem_eq_true_iff sp dec stmtProg qS hS check input
    H ⟨R, m, σ.1⟩ σ.2).1 h
  exact (A.verify_splitRingProofSystem_eq_true_iff sp dec stmtProg qS hS check' input
    H ⟨R, m, σ.1⟩ σ.2).2 ⟨hc _ h'.1 hR, h'.2⟩

variable [Fintype Proof] [DecidableEq Proof] [Fintype Coins] [DecidableEq Coins] [Nonempty Coins]
  [Fintype Y] [DecidableEq Y] [Nonempty Y] {n : ℕ} [NeZero n]
  {V : RingSignature.OracleView (Bits m) Y} {t : ℕ}
  [Fintype T.PK] [Fintype RMsg] [DecidableEq RMsg] [Fintype T.Pub] [DecidableEq T.Pub]
  [Fintype T.KeyCoins] [DecidableEq T.KeyCoins] [Nonempty T.KeyCoins] [Fintype T.Coins]
  [DecidableEq T.Coins] [Nonempty T.Coins]

/-- **BKM06 Definition 7 with the empty ring rejected** (`insiderForgeProb_le_withVerify`): for a
check `check'` accepting the statements with a nonempty ring that `check` accepts (`hc`), the
forgery probability of an adversary against the scheme of the split proof system with `check` is
at most that of the relabelled adversary against the scheme with `check'`, plus the probability of
a forgery on the empty ring. -/
theorem insiderForgeProb_le_splitRingProofSystem_check
    (hc : ∀ x, check x = true → x.ring.1 ≠ [] → check' x = true)
    (A' : InsiderAdversary
      (ofBase B (A.splitRingProofSystem sp dec stmtProg qS hS check input) adm) n V t)
    (Q : ℕ) :
    insiderForgeProb A' Q ≤
      insiderForgeProb
          (S := ofBase B (A.splitRingProofSystem sp dec stmtProg qS hS check' input) adm)
          (UnforgeAdversary.withVerify
            (S := ofBase B (A.splitRingProofSystem sp dec stmtProg qS hS check input) adm)
            (ofBase B (A.splitRingProofSystem sp dec stmtProg qS hS check' input) adm).verify
            (SideOracle.none _) A') Q +
        forgeProbOn A' Q (fun o => o.1.1 = []) :=
  insiderForgeProb_le_withVerify _
    (A.verify_splitRingProofSystem_check sp dec stmtProg qS hS input check' hc) A' Q

variable [Fintype T.BMsg] [DecidableEq T.BMsg] [Fintype T.BSig] [DecidableEq T.BSig]

/-- **The joint-security game with the empty ring rejected** (`forgeProb_le_withVerify`): for a
check `check'` accepting the statements with a nonempty ring that `check` accepts (`hc`), the
forgery probability of an adversary of the joint-security game of the scheme of the split proof
system with `check` is at most that of the relabelled adversary in the joint-security game of the
scheme with `check'`, plus the probability of a forgery on the empty ring. -/
theorem jointForgeProb_le_splitRingProofSystem_check
    (hc : ∀ x, check x = true → x.ring.1 ≠ [] → check' x = true)
    (A' : JointAdversary B (A.splitRingProofSystem sp dec stmtProg qS hS check input) adm n V t)
    (Q : ℕ) :
    jointForgeProb A' Q ≤
      jointForgeProb (PS := A.splitRingProofSystem sp dec stmtProg qS hS check' input)
          (UnforgeAdversary.withVerify
            (S := ofBase B (A.splitRingProofSystem sp dec stmtProg qS hS check input) adm)
            (ofBase B (A.splitRingProofSystem sp dec stmtProg qS hS check' input) adm).verify _ A')
          Q +
        forgeProbOn A' Q (fun o => o.1.1 = []) :=
  forgeProb_le_withVerify _
    (A.verify_splitRingProofSystem_check sp dec stmtProg qS hS input check' hc) A' Q

end Check

/-! ### Witness indistinguishability at the oracles with fixed values on a set of points -/

section WI

open GordieHowe.Ring

variable [Fintype Y] [Nonempty Y] [Fintype Y₁] [Nonempty Y₁] [Fintype Coins] [Nonempty Coins]
  {relH : Set (X₀ × Inp)} {wi : ℕ → ℝ} {D : Set (Bits m)} (Pt : Bits m → Prop) [DecidablePred Pt]

/-- **Witness indistinguishability with public outputs of the split proof system at the oracles
with fixed values on a set of points** `Pt` (the oracle split as its values on `Pt` and off `Pt`,
`Equiv.piEquivPiSubtypeProd`): for the oracles with the values `ω₂` on `Pt`, the proof law is
witness indistinguishable for a relation `rel` at the error `wi` of the argument's choice-count
witness indistinguishability for `relH` (`wi` nonnegative), when the statement program queries
only points of `Pt` (`hq`), the argument queries only points of a set `D` off `Pt` (`hD`, `hDPt`),
and every pair of `rel` has an honest input with which the statement at the oracle with the values
`ω₂` on `Pt` and `h₁` off `Pt` is in `relH` (`hrel`).

The oracles' second components off `Pt` are the uniform second components of the values off `Pt`
(`sp` is a bijection), and the argument's proof law reads only the second components on `D`, off
`Pt`; so the argument's witness indistinguishability is dropped to the second components off `Pt`
and extended to the values off `Pt` (`NARG.WitnessIndistinguishable.split_iff`, `of_split`), then
read through the statement program at the fixed values
(`PubWI.of_witnessIndistinguishable_comap`). -/
theorem pubWI_splitRingProofSystem_fix (hwi : NARG.WitnessIndistinguishable A.proofLaw relH wi)
    (hwi0 : ∀ c, 0 ≤ wi c) (hD : A.QueriesWithin D) (hDPt : ∀ z ∈ D, ¬ Pt z)
    (hq : ∀ x (ω : Bits m → Y₁), ∀ z ∈ (stmtProg x).trace ω, Pt z)
    (ω₂ : {z // Pt z} → Y) (h₁ : {z // ¬ Pt z} → Y) {rel : Set (RingStmt B × RingWit B)}
    (hrel : ∀ x w, (x, w) ∈ rel → ∃ y ∈ input x w,
      ((stmtProg x).run (base sp ((Equiv.piEquivPiSubtypeProd Pt fun _ => Y).symm (ω₂, h₁))), y) ∈
        relH) :
    PubWI (fun h => (A.splitRingProofSystem sp dec stmtProg qS hS check input).proofLaw
        ((Equiv.piEquivPiSubtypeProd Pt fun _ => Y).symm (ω₂, h)))
      RingStmtOf.pub rel wi := by
  let eY := Equiv.piEquivPiSubtypeProd Pt fun _ => Y
  let eX := Equiv.piEquivPiSubtypeProd Pt fun _ => XOut k e
  let e₁ : ({z // ¬ Pt z} → Y) ≃ ({z // ¬ Pt z} → Y₁) × ({z // ¬ Pt z} → XOut k e) :=
    { toFun := fun h => (fun z => (sp (h z)).1, fun z => (sp (h z)).2)
      invFun := fun q z => sp.symm (q.1 z, q.2 z)
      left_inv := fun h => funext fun z => by simp
      right_inv := fun q => by ext z <;> simp }
  let ω₂' : {z // Pt z} → XOut k e := fun z => (sp (ω₂ z)).2
  let σ : RingStmt B → X₀ := fun x => (stmtProg x).run (base sp (eY.symm (ω₂, h₁)))
  let law₁ : ({z // ¬ Pt z} → XOut k e) → X₀ → Inp → PMF (Option Proof) := fun g =>
    A.proofLaw (eX.symm (ω₂', g))
  let law₀ : ({z // ¬ Pt z} → Y) → X₀ → Inp → PMF (Option Proof) := fun h =>
    A.proofLaw (prf sp (eY.symm (ω₂, h)))
  have hprf : ∀ h, prf sp (eY.symm (ω₂, h)) = eX.symm (ω₂', fun z => (sp (h z)).2) := fun h => by
    funext z
    by_cases hz : Pt z <;> simp [eY, eX, ω₂', prf, Equiv.piEquivPiSubtypeProd_symm_apply, hz]
  have hstmt : ∀ h x, (stmtProg x).run (base sp (eY.symm (ω₂, h))) = σ x := fun h x =>
    OracleProg.run_congr _ fun z hz => by
      simp [eY, base, Equiv.piEquivPiSubtypeProd_symm_apply, hq x _ z hz]
  have hwi₁ : NARG.WitnessIndistinguishable law₁ relH wi :=
    (NARG.WitnessIndistinguishable.split_iff eX (law₁ := law₁) fun z g => funext fun s =>
      funext fun y => hD.proofLaw_congr (fun d hd => by
        simp [eX, Equiv.piEquivPiSubtypeProd_symm_apply, hDPt d hd]) s y).1 hwi
  have hwi₀ : NARG.WitnessIndistinguishable law₀ relH wi :=
    NARG.WitnessIndistinguishable.of_split e₁ (law₁ := law₁) (fun a g => by
      have hg : (fun z => (sp (e₁.symm (a, g) z)).2) = g := funext fun z => by simp [e₁]
      change A.proofLaw (prf sp (eY.symm (ω₂, e₁.symm (a, g)))) = A.proofLaw (eX.symm (ω₂', g))
      rw [hprf, hg]) hwi₁
  classical
  by_cases hInp : Nonempty Inp
  · let ι' : RingStmt B → RingWit B → Inp := fun x w => (input x w).getD (Classical.arbitrary _)
    have hι : ∀ x w, (x, w) ∈ rel → input x w = some (ι' x w) := fun x w hxw => by
      obtain ⟨y, hy, -⟩ := hrel x w hxw
      have hy' : input x w = some y := Option.mem_def.1 hy
      simp only [ι', hy', Option.getD_some]
    refine PubWI.congr_rel (law' := fun h x w => law₀ h (σ x) (ι' x w))
      (PubWI.of_witnessIndistinguishable_comap σ ι' RingStmtOf.pub law₀ hwi₀ hwi0
        fun x w hxw => ?_) fun h x w hxw => ?_
    · obtain ⟨y, hy, hyrel⟩ := hrel x w hxw
      rwa [show ι' x w = y from Option.some.inj ((hι x w hxw).symm.trans (Option.mem_def.1 hy))]
    · rw [A.proofLaw_splitRingProofSystem sp dec stmtProg qS hS check input _ x w (hι x w hxw),
        hstmt]
  · exact PubWI.of_forall_not_mem (fun ⟨x, w⟩ hxw => by
      obtain ⟨y, -, -⟩ := hrel x w hxw
      exact hInp ⟨y⟩) hwi0

end WI

end GordieHowe.NARG.QROM.Argument
