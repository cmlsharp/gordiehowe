-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Ring.StmtVerifies
public import GordieHowe.Applications.Ring.PubWIComap
public import GordieHowe.Applications.Ring.RingAnonymity
public import GordieHowe.Applications.Ring.RingUnforgeability
public import GordieHowe.Model.NARG.Argument
public import GordieHowe.Model.NARG.VerifierComap

@[expose] public section

/-!
# The ring proof system of a non-interactive argument

A non-interactive argument `A` (`GordieHowe/Model/NARG/Argument.lean`) over statements `X₀` read
at the ring statements of a base signer `B` through a statement map `stmt`, a statement check
`check` and honest inputs `input`: a ring statement `x` is proved as the statement `stmt x` with the
honest input `y` of the ring witness `w` when `input x w = some y`, with the missing proof when
`input x w = none`, and verified as `stmt x` after the statement check `check x`. Acceptance is
decided by an explicit decision `dec` of the verifier's acceptance. The properties of the reading
(`V : StmtVerifiesRing rel relH B adm`) enter only the theorems that need them, at
`V.stmt`, `V.check`, `V.input`.

- `Argument.ringPST`, `Argument.ringProver`, `Argument.ringClaim`, `Argument.ringProofSystem`: the
  types, the prover, the claim of a ring statement and a proof, and the proof system.
  `Argument.verify_ringProofSystem_eq_true_iff`, `Argument.stmt_of_mem_ringClaim`,
  `Argument.run_prove_ringProofSystem`, `Argument.proofLaw_ringProofSystem`.
- `Argument.compiledBy_ringProofSystem`: it is given by the argument's verifier read at ring
  statements (`NARG.Verifier.comap`).
- `Argument.CompleteFor.comap`: adaptive completeness of the argument for the honest inputs gives
  it for the ring relation.
- `Argument.pubWI_ringProofSystem`: witness indistinguishability with public outputs of the ring
  proof system from the choice-count witness indistinguishability of the argument's proof law
  (`PubWI.of_witnessIndistinguishable_comap`).
-/

namespace GordieHowe.NARG.QROM.Argument

open GordieHowe.QROM GordieHowe.RingSignature GordieHowe.Ring
open scoped ENNReal

variable {m k e N : ℕ} {Qy X₀ W Inp Proof Pf Coins : Type} {T : Signature.SchemeTypes}
  {RMsg : Type} {B : BaseSigner (Bits m) (XOut k e) N T RMsg} {adm : KeyRing B.PK N → Prop}
  {rel : Set (X₀ × W)} {relH : Set (X₀ × Inp)}
  (A : Argument m k e Qy X₀ Inp Proof Pf Coins)
  (dec : ∀ h, DecidablePred (A.verifier.Accepted h)) (stmt : RingStmt B → X₀)
  (check : RingStmt B → Bool) (input : RingStmt B → RingWit B → Option Inp)
  (V : StmtVerifiesRing rel relH B adm)

/-- **The types of the ring proof system of an argument**: proofs `Option Proof` (`none` the missing
proof) and the prover's coins `Coins`. -/
abbrev ringPST (Proof Coins : Type) : PSTypes :=
  ⟨Option Proof, Coins⟩

/-- **The honest prover read at ring statements**: on a ring statement `x` and a ring witness `w`
with the honest input `input x w = some y`, the argument's prover on `stmt x` with `y`; the
missing proof `none`, with no query, when `input x w = none`. -/
def ringProver :
    NARG.Prover (Bits m) (XOut k e) (RingStmt B) (RingWit B) (Option Proof) Coins where
  prog x w c := (input x w).elim (.pure none) fun y => A.prover.prog (stmt x) y c
  q := A.prover.q
  prog_queries x w c := match input x w with
    | none => OracleProg.QueriesLE.pure _ _
    | some _ => A.prover.prog_queries _ _ c

/-- **The claim of a ring statement and a proof**: `(stmt x, toPf π)` for a proof `π`, none for
the missing proof. -/
def ringClaim (x : RingStmt B) (π : Option Proof) :
    Option (NARG.Claim X₀ Pf) :=
  π.map fun p => ⟨stmt x, A.toPf p⟩

/-- **The argument read at ring statements as a ring proof system**: the prover `ringProver`, and
the verifier accepting `π` on `x` at the oracle `H` exactly when `x` passes the check and the
argument's verifier accepts the claim `ringClaim x π` against `outEquiv k e ∘ H`, decided by
`dec`. -/
def ringProofSystem :
    RingSignature.ProofSystem (Bits m) (XOut k e) (RingStmt B) (RingWit B) (ringPST Proof Coins) :=
  ProofSystem.ofProver (A.ringProver stmt input) fun H x π =>
    haveI := dec (outEquiv k e ∘ H)
    check x && decide (∃ c ∈ A.ringClaim stmt x π, A.verifier.Accepted (outEquiv k e ∘ H) c)

/-- **The ring proof system accepts exactly the checked statements whose claims the argument's
verifier accepts.** -/
theorem verify_ringProofSystem_eq_true_iff (H : Bits m → XOut k e) (x : RingStmt B)
    (π : Option Proof) :
    (A.ringProofSystem dec stmt check input).verify H x π = true ↔
      check x = true ∧ ∃ c ∈ A.ringClaim stmt x π, A.verifier.Accepted (outEquiv k e ∘ H) c := by
  letI := dec (outEquiv k e ∘ H)
  change (check x && decide _) = true ↔ _
  rw [Bool.and_eq_true, decide_eq_true_iff]

/-- **The ring proof system accepts a checked statement exactly when the argument does**
(`Argument.Verifies` at `stmt x`). -/
theorem verify_ringProofSystem_eq_true_iff_verifies (H : Bits m → XOut k e) (x : RingStmt B)
    (π : Option Proof) :
    (A.ringProofSystem dec stmt check input).verify H x π = true ↔
      check x = true ∧ A.Verifies H (stmt x) π := by
  rw [verify_ringProofSystem_eq_true_iff, verifies_iff]
  refine and_congr_right fun _ => ⟨fun ⟨c, hc, hacc⟩ => ?_, fun ⟨p, hp, hacc⟩ => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Option.mem_map.1 hc
    exact ⟨p, hp, hacc⟩
  · exact ⟨_, Option.mem_map_of_mem _ hp, hacc⟩

/-- **The statement of a claim is the statement of the ring statement.** -/
theorem stmt_of_mem_ringClaim {x : RingStmt B} {π : Option Proof} {c : NARG.Claim X₀ Pf}
    (hc : c ∈ A.ringClaim stmt x π) : A.verifier.stmt c = stmt x := by
  obtain ⟨p, -, rfl⟩ := Option.mem_map.1 hc
  exact A.verifier_stmt _

/-- **An honest proof at an honest input** `y = input x w` is the argument's proof of `stmt x`
with `y`. -/
theorem run_prove_ringProofSystem (H : Bits m → XOut k e) (x : RingStmt B) (w : RingWit B)
    {y : Inp} (hy : input x w = some y) (c : Coins) :
    ((A.ringProofSystem dec stmt check input).prove x w c).run H =
      (A.prover.prog (stmt x) y c).run H := by
  change ((input x w).elim (.pure none) fun y => A.prover.prog (stmt x) y c).run H = _
  rw [hy, Option.elim_some]

/-- **The ring proof system is given by the argument's verifier read at ring statements**
(`NARG.Verifier.comap` of `A.verifier`), with the claims `(x, c)` for `c` the claim
`ringClaim x π`. -/
def compiledBy_ringProofSystem :
    (A.ringProofSystem dec stmt check input).CompiledBy
      (NARG.Verifier.comap A.verifier stmt check) where
  claim x π := (A.ringClaim stmt x π).map (Prod.mk x)
  stmt_eq x π c hc := by
    obtain ⟨c', -, rfl⟩ := Option.mem_map.1 hc
    rfl
  accepted_of_verify H x π h := by
    obtain ⟨hx, c, hc, hacc⟩ :=
      (verify_ringProofSystem_eq_true_iff A dec stmt check input H x π).1 h
    exact ⟨(x, c), Option.mem_map_of_mem _ hc,
      (NARG.Verifier.accepted_comap_iff _ stmt check _ x c).2
        ⟨hx, stmt_of_mem_ringClaim A stmt hc, hacc⟩⟩

/-- **Adaptive completeness of the argument for the honest inputs gives adaptive completeness of
the ring proof system for the ring relation**, at the same error: a program choosing a ring pair
is read as one choosing the statement `V.stmt x` with the honest input of the ring witness
(`V.input_mem`), with the same queries. -/
theorem CompleteFor.comap [Fintype Coins] [Nonempty Coins] {ε : ℕ → ℝ≥0∞}
    (h : A.CompleteFor relH ε) :
    (A.ringProofSystem dec V.stmt V.check V.input).CompleteWithin (ringRel B adm) ε := by
  classical
  intro T C _ _ G hG
  let G' : C → OracleProg (Bits m) (XOut k e) (Option (X₀ × Inp)) := fun c =>
    (G c).mapOutput fun o => o.bind fun p => (V.input p.1 p.2).map fun y => (V.stmt p.1, y)
  have hG' : ∀ c, (G' c).QueriesLE T := fun c H => by
    rw [OracleProg.trace_mapOutput]
    exact hG c H
  refine le_trans (PMF.toOuterMeasure_mono _ fun d hd => ?_) (h.le G' hG')
  have hd' := hd.1
  simp only [Set.mem_ofPred_eq] at hd' ⊢
  obtain ⟨p, hp, hrel, hv⟩ := hd'
  obtain ⟨y, hy, hyrel⟩ := V.input_mem d.1 p.1 p.2 hrel
  have hy' : V.input p.1 p.2 = some y := Option.mem_def.1 hy
  refine ⟨(V.stmt p.1, y), ?_, hyrel, fun hver => ?_⟩
  · simp only [G', OracleProg.run_mapOutput, hp, Option.bind_some, hy', Option.map_some]
  · have htrue := (verify_ringProofSystem_eq_true_iff_verifies A dec V.stmt V.check V.input d.1 p.1
      (((A.ringProofSystem dec V.stmt V.check V.input).prove p.1 p.2 d.2.2).run d.1)).2
      ⟨V.check_eq_true d.1 p.1 p.2 hrel,
        by rwa [run_prove_ringProofSystem A dec V.stmt V.check V.input d.1 p.1 p.2 hy']⟩
    rw [htrue] at hv
    exact Bool.noConfusion hv

/-- **The law of an honest ring proof at an honest input** `y = V.input x w` is the argument's
proof law at `V.stmt x` and `y`. -/
theorem proofLaw_ringProofSystem [Fintype Coins] [Nonempty Coins] (H : Bits m → XOut k e)
    (x : RingStmt B) (w : RingWit B) {y : Inp} (hy : V.input x w = some y) :
    (A.ringProofSystem dec V.stmt V.check V.input).proofLaw H x w = A.proofLaw H (V.stmt x) y := by
  rw [RingSignature.ProofSystem.proofLaw, proofLaw_eq]
  congr 1
  funext c
  exact run_prove_ringProofSystem A dec V.stmt V.check V.input H x w hy c

/-- **Witness indistinguishability with public outputs of the ring proof system** for the ring
relation at every oracle, from the choice-count witness indistinguishability of the argument's
proof law for the honest inputs at error `wi` (`wi` nonnegative): the ring proofs are the
argument's proofs at `V.stmt x` with the honest input of the ring witness
(`PubWI.of_witnessIndistinguishable_comap`, `PubWI.congr_rel`). -/
theorem pubWI_ringProofSystem [Fintype Coins] [Nonempty Coins] {wi : ℕ → ℝ}
    (hwi : NARG.WitnessIndistinguishable A.proofLaw relH wi) (hwi0 : ∀ c, 0 ≤ wi c)
    (H : Bits m → XOut k e) :
    PubWI (A.ringProofSystem dec V.stmt V.check V.input).proofLaw RingStmtOf.pub
      (ringRel B adm H) wi := by
  classical
  by_cases hInp : Nonempty Inp
  · let ι' : RingStmt B → RingWit B → Inp := fun x w => (V.input x w).getD (Classical.arbitrary _)
    have hι : ∀ x w, (x, w) ∈ ringRel B adm H → V.input x w = some (ι' x w) := fun x w hxw => by
      obtain ⟨y, hy, -⟩ := V.input_mem H x w hxw
      have hy' : V.input x w = some y := Option.mem_def.1 hy
      simp only [ι', hy', Option.getD_some]
    refine PubWI.congr_rel (law' := fun h x w => A.proofLaw h (V.stmt x) (ι' x w))
      (PubWI.of_witnessIndistinguishable_comap V.stmt ι' RingStmtOf.pub A.proofLaw hwi hwi0
        fun x w hxw => ?_) fun h₀ x w hxw => proofLaw_ringProofSystem A dec V h₀ x w (hι x w hxw)
    obtain ⟨y, hy, hyrel⟩ := V.input_mem H x w hxw
    rwa [show ι' x w = y from Option.some.inj ((hι x w hxw).symm.trans (Option.mem_def.1 hy))]
  · exact PubWI.of_forall_not_mem (fun ⟨x, w⟩ hxw => by
      obtain ⟨y, -, -⟩ := V.input_mem H x w hxw
      exact hInp ⟨y⟩) hwi0

end GordieHowe.NARG.QROM.Argument
