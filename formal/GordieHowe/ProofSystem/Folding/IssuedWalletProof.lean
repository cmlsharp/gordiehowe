-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.VerifierTrace

@[expose] public section

/-!
# Ordered issued wallet proofs and their verifier traces

The public block fixes a nonempty ordered sequence of wallets and statements
and a pinned deterministic byte verifier. Proof bytes are a separate witness
`π : Fin B → ByteArray`, indexed by the *same* slots on both sides of the
reduction. A trace encoding binds that exact tuple at each active lane.

`EncodingContract` records two obligations for a concrete optimized circuit:
construct an honest literal-valid trace from accepted bytes, and extract byte
acceptance from *all* its exact local and linear-site equations. The latter
does not require each local check alone to implement the whole verifier.
These obligations must be discharged for the actual verifier program and
trace layout; they are not cryptographic security axioms. All randomized
claims below are proved from GH's projection bound for a fixed trace before
the challenge, and do not assert end-to-end proof-system security.
-/

namespace GordieHowe.Folding.IssuedWalletProof

open scoped Classical

variable {K Wallet Statement : Type} [Field K] {B b sites : ℕ}

/-- The ordered public input and pinned byte-level verifier. -/
structure PublicBlock (Wallet Statement : Type) (B : ℕ) where
  nonempty : 0 < B
  wallet : Fin B → Wallet
  statement : Fin B → Statement
  verify : Wallet → Statement → ByteArray → Bool

abbrev ProofBytes (B : ℕ) := Fin B → ByteArray

/-- Every proof byte string is read at its original public slot. -/
def accepts (P : PublicBlock Wallet Statement B) (π : ProofBytes B) : Prop :=
  ∀ j : Fin B, P.verify (P.wallet j) (P.statement j) (π j) = true

def publicAt (P : PublicBlock Wallet Statement B) (π : ProofBytes B) (j : Fin B) :
    Wallet × Statement × ByteArray :=
  (P.wallet j, P.statement j, π j)

/-- A candidate trace uses precisely the pinned public block and the
chosen proof bytes. Its endpoint tables may still be malformed. -/
structure TraceEncoding (K Wallet Statement : Type) [Field K]
    (B b sites : ℕ) (P : PublicBlock Wallet Statement B) (π : ProofBytes B) where
  trace : VerifierTrace.Block K (Wallet × Statement × ByteArray) B b sites
  public_eq : ∀ j, trace.statement j = publicAt P π j

/-- A pinned decoder chooses the trace layout and all check predicates before
the prover selects a witness. `extract` applies only to its decoded traces,
and requires both local and map checks. -/
structure EncodingContract (K Wallet Statement : Type) [Field K]
    (B b sites : ℕ) (P : PublicBlock Wallet Statement B) where
  Witness : ProofBytes B → Type
  decode : (π : ProofBytes B) → Witness π →
    TraceEncoding K Wallet Statement B b sites P π
  honestWitness : (π : ProofBytes B) → accepts P π → Witness π
  honest_valid : ∀ (π : ProofBytes B) (h : accepts P π),
    VerifierTrace.literalValid (decode π (honestWitness π h)).trace
  extract : ∀ (π : ProofBytes B) (w : Witness π),
    VerifierTrace.literalValid (decode π w).trace → accepts P π

/-- The constructed honest trace passes for every tuple of independently
chosen site challenges. -/
theorem projected_complete (P : PublicBlock Wallet Statement B)
    (C : EncodingContract K Wallet Statement B b sites P)
    (π : ProofBytes B) (h : accepts P π)
    (r : (s : Fin sites) → Fin b → K) :
    VerifierTrace.projectedValid (C.decode π (C.honestWitness π h)).trace r :=
  VerifierTrace.complete _ (C.honest_valid π h) r

/-- One fixed trace, selected before any challenges, works for all points
exactly when its literal relation holds. -/
theorem fixed_trace_iff_all_challenges
    (P : PublicBlock Wallet Statement B)
    (C : EncodingContract K Wallet Statement B b sites P)
    (π : ProofBytes B) (w : C.Witness π) :
    VerifierTrace.literalValid (C.decode π w).trace ↔
      ∀ r : (s : Fin sites) → Fin b → K,
        VerifierTrace.projectedValid (C.decode π w).trace r :=
  VerifierTrace.literalValid_iff_all_projected _

/-- Existential lifting keeps the *same* proof bytes and the *same* trace
outside the universal challenge quantifier. In particular, this is not
`∀ r, ∃ π E, ...`. -/
theorem exists_bytes_iff_exists_fixed_projected_trace
    (P : PublicBlock Wallet Statement B)
    (C : EncodingContract K Wallet Statement B b sites P) :
    (∃ π : ProofBytes B, accepts P π) ↔
      (∃ π : ProofBytes B,
        ∃ w : C.Witness π,
          ∀ r : (s : Fin sites) → Fin b → K,
            VerifierTrace.projectedValid (C.decode π w).trace r) := by
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨π, C.honestWitness π hπ, fun r => projected_complete P C π hπ r⟩
  · rintro ⟨π, w, hw⟩
    exact ⟨π, C.extract π w ((fixed_trace_iff_all_challenges P C π w).mpr hw)⟩

/-- A rejected byte witness cannot have a literal-valid encoding under
the extraction obligation. This does not claim randomized rejection. -/
theorem rejected_not_literal
    (P : PublicBlock Wallet Statement B)
    (C : EncodingContract K Wallet Statement B b sites P)
    (π : ProofBytes B) (hreject : ¬ accepts P π)
    (w : C.Witness π) :
    ¬ VerifierTrace.literalValid (C.decode π w).trace :=
  fun h => hreject (C.extract π w h)

/-- At any fixed broken site, conditional on arbitrary points at all other
sites, the false-accept count is at most a `b / |K|` fraction. -/
theorem false_accept_at_broken_site [Fintype K]
    (P : PublicBlock Wallet Statement B)
    (C : EncodingContract K Wallet Statement B b sites P)
    (π : ProofBytes B) (w : C.Witness π)
    (s : Fin sites)
    (hbad : ∃ lane : VerifierTrace.Lane b,
      (C.decode π w).trace.output s lane ≠
        (C.decode π w).trace.map s ((C.decode π w).trace.input s lane))
    (other : (s : Fin sites) → Fin b → K) :
    (Finset.univ.filter fun u : Fin b → K =>
      VerifierTrace.projectedValid (C.decode π w).trace
        (Function.update other s u)).card * Fintype.card K ≤
          b * Fintype.card K ^ b :=
  VerifierTrace.false_accept_at_site _ s hbad other

/-- For rejected bytes and one fixed candidate trace, either an exact local
check fails or some broken site has the conditional bound. A malformed map
may pass at a few points; no absolute rejection is asserted. -/
theorem rejected_fixed_trace_dichotomy [Fintype K]
    (P : PublicBlock Wallet Statement B)
    (C : EncodingContract K Wallet Statement B b sites P)
    (π : ProofBytes B) (hreject : ¬ accepts P π)
    (w : C.Witness π) :
    (∃ j : Fin B,
      ¬ (C.decode π w).trace.localCheck j
        ((C.decode π w).trace.activeLane j) ((C.decode π w).trace.statement j)) ∨
    (∃ s : Fin sites,
      (∃ lane : VerifierTrace.Lane b,
        (C.decode π w).trace.output s lane ≠
          (C.decode π w).trace.map s ((C.decode π w).trace.input s lane)) ∧
      ∀ other : (s : Fin sites) → Fin b → K,
        (Finset.univ.filter fun u : Fin b → K =>
          VerifierTrace.projectedValid (C.decode π w).trace
            (Function.update other s u)).card * Fintype.card K ≤
              b * Fintype.card K ^ b) := by
  rcases VerifierTrace.invalid_dichotomy (C.decode π w).trace
      (rejected_not_literal P C π hreject w) with hlocal | ⟨s, lane, hlane⟩
  · exact Or.inl hlocal
  · exact Or.inr ⟨s, ⟨lane, hlane⟩,
      fun other => false_accept_at_broken_site P C π w s ⟨lane, hlane⟩ other⟩

/-! ### A concrete non-vacuous one-slot decoder -/

/-- This pinned verifier accepts exactly an empty proof byte array. -/
def emptyOnlyBlock : PublicBlock Unit Unit 1 where
  nonempty := by decide
  wallet := fun _ => ()
  statement := fun _ => ()
  verify := fun _ _ bytes => decide (bytes.size = 0)

/-- The zero-site trace checks the actual proof bytes in its local check.
There are no maps to optimize in this small instance. -/
def emptyOnlyTrace (π : ProofBytes 1) :
    TraceEncoding ℚ Unit Unit 1 0 0 emptyOnlyBlock π where
  trace := {
    activeLane := fun _ j => j.elim0
    activeLane_injective := by intro i j _; exact Subsingleton.elim i j
    statement := fun j => publicAt emptyOnlyBlock π j
    localCheck := fun _ _ pub => pub.2.2.size = 0
    inputWidth := fun s => s.elim0
    outputWidth := fun s => s.elim0
    map := fun s => s.elim0
    input := fun s => s.elim0
    output := fun s => s.elim0 }
  public_eq := fun _ => rfl

theorem emptyOnly_literal_iff (π : ProofBytes 1) :
    VerifierTrace.literalValid (emptyOnlyTrace π).trace ↔
      accepts emptyOnlyBlock π := by
  constructor
  · intro h j
    have hj := h.1 j
    change (π j).size = 0 at hj
    change decide ((π j).size = 0) = true
    simpa using hj
  · intro h
    constructor
    · intro j
      have hj := h j
      change decide ((π j).size = 0) = true at hj
      change (π j).size = 0
      simpa using hj
    · intro s
      exact s.elim0

/-- A genuine inhabited contract: the witness has no freedom to replace
the pinned trace layout or its byte check. -/
def emptyOnlyContract : EncodingContract ℚ Unit Unit 1 0 0 emptyOnlyBlock where
  Witness := fun _ => PUnit
  decode := fun π _ => emptyOnlyTrace π
  honestWitness := fun _ _ => PUnit.unit
  honest_valid := fun π h => (emptyOnly_literal_iff π).mpr h
  extract := fun π _ h => (emptyOnly_literal_iff π).mp h

/-- The same concrete verifier accepts an empty proof byte array. -/
theorem emptyOnly_accepts_empty :
    accepts emptyOnlyBlock (fun _ => ByteArray.empty) := by
  intro j
  change decide (ByteArray.empty.size = 0) = true
  rfl

/-- The concrete pinned verifier also rejects a nonempty byte array. -/
theorem emptyOnly_rejects_nonempty :
    ¬ accepts emptyOnlyBlock (fun _ => ByteArray.empty.push 0) := by
  intro h
  have h₀ := h 0
  change decide ((ByteArray.empty.push 0).size = 0) = true at h₀
  norm_num at h₀

end GordieHowe.Folding.IssuedWalletProof
