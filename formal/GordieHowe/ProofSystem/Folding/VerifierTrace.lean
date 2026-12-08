-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.Projection

@[expose] public section

/-!
# Literal verifier traces and shared linear sites

This module isolates the linear-site projection used when several committed
verifier traces are checked in one block. `localCheck j (activeLane j)
(statement j)` is the rest of the literal issued-proof relation at public
active index `j` and its bound Boolean lane:
transcript, hash, signature, decoding, rejection, and copy checks. Its
security is not postulated here; it is an exact Boolean condition supplied
by the caller. `X` and `Y` are committed endpoint tables, including padded
lanes. Every map's field, dimensions, basis, and semantics are fixed by `A`.
-/

namespace GordieHowe.Folding.VerifierTrace

open scoped Classical
open GKR.ClaimEvaluation (value)

variable {K Public : Type} [Field K] {B b sites : ℕ}

abbrev Lane (b : ℕ) := Folding.Projection.Lane b

/-- One typed family of fixed linear sites. The two endpoint tables include
all Boolean lanes, so their pad values are part of the bound block. -/
structure Block (K Public : Type) [Field K] (B b sites : ℕ) where
  activeLane : Fin B → Lane b
  activeLane_injective : Function.Injective activeLane
  statement : Fin B → Public
  localCheck : Fin B → Lane b → Public → Prop
  inputWidth : Fin sites → ℕ
  outputWidth : Fin sites → ℕ
  map : (s : Fin sites) →
    (Fin (inputWidth s) → K) →ₗ[K] (Fin (outputWidth s) → K)
  input : (s : Fin sites) → Lane b → Fin (inputWidth s) → K
  output : (s : Fin sites) → Lane b → Fin (outputWidth s) → K

/-- Exact literal validity. The public statement is read at its own active
block index; every committed lane, including pads, obeys each site map. -/
def literalValid (C : Block K Public B b sites) : Prop :=
  (∀ j : Fin B, C.localCheck j (C.activeLane j) (C.statement j)) ∧
  (∀ s : Fin sites, ∀ lane : Lane b,
    C.output s lane = C.map s (C.input s lane))

/-- Projected checks with independently chosen points at the fixed sites. -/
def projectedValid (C : Block K Public B b sites)
    (r : (s : Fin sites) → Fin b → K) : Prop :=
  (∀ j : Fin B, C.localCheck j (C.activeLane j) (C.statement j)) ∧
  (∀ s : Fin sites,
    Projection.project (C.output s) (r s) =
      C.map s (Projection.project (C.input s) (r s)))

/-- Honest literal blocks pass with every choice of site challenges. -/
theorem complete (C : Block K Public B b sites) (h : literalValid C)
    (r : (s : Fin sites) → Fin b → K) : projectedValid C r := by
  refine ⟨h.1, ?_⟩
  intro s
  exact Projection.complete (C.map s) (C.input s) (C.output s) (h.2 s) (r s)

/-- At a Boolean challenge, projection recovers one committed lane exactly. -/
theorem project_boolean {n : ℕ} (T : Lane b → Fin n → K) (lane : Lane b) :
    Projection.project T (fun j => if lane j then 1 else 0) = T lane := by
  funext i
  have h := GKR.ClaimEvaluation.mle_boolean
    (F := K) (w := fun lane : Lane b => T lane i) lane
  rw [GKR.ClaimEvaluation.eval_mle] at h
  change value (fun lane : Lane b => T lane i)
    (fun j => if lane j then 1 else 0) = T lane i at h
  have hp : ∀ r : Fin b → K,
      (Projection.project T r) i = value (fun lane => T lane i) r := by
    intro r
    simp only [Projection.project, value, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro x _
    simp only [Projection.weight]
    ring
  exact (hp _).trans h

/-- Passing at every choice of challenges forces every bound endpoint pair
to satisfy its fixed map. This includes the zero-bit single-lane case. -/
theorem literalValid_of_all_projected (C : Block K Public B b sites)
    (h : ∀ r : (s : Fin sites) → Fin b → K, projectedValid C r) :
    literalValid C := by
  constructor
  · exact (h fun _ _ => 0).1
  · intro s lane
    have hs := (h fun _ j => if lane j then 1 else 0).2 s
    simpa only [project_boolean] using hs

/-- Exact, non-vacuous equivalence: a literal block is valid exactly when
the local checks and projected map checks pass at every challenge tuple. -/
theorem literalValid_iff_all_projected (C : Block K Public B b sites) :
    literalValid C ↔
      ∀ r : (s : Fin sites) → Fin b → K, projectedValid C r := by
  constructor
  · intro h r
    exact complete C h r
  · exact literalValid_of_all_projected C

/-- An invalid literal block has either an exact failed local check at a
specific public statement index or a broken endpoint at a fixed site/lane. -/
theorem invalid_dichotomy (C : Block K Public B b sites)
    (h : ¬ literalValid C) :
    (∃ j : Fin B, ¬ C.localCheck j (C.activeLane j) (C.statement j)) ∨
      (∃ s : Fin sites, ∃ lane : Lane b,
        C.output s lane ≠ C.map s (C.input s lane)) := by
  unfold literalValid at h
  push Not at h
  by_cases hloc : ∀ j : Fin B, C.localCheck j (C.activeLane j) (C.statement j)
  · exact Or.inr (h hloc)
  · push Not at hloc
    exact Or.inl hloc

/-- A failed literal check at its public statement index rejects every
projected verifier trace, regardless of the challenges. -/
theorem local_rejects (C : Block K Public B b sites)
    (j : Fin B) (hj : ¬ C.localCheck j (C.activeLane j) (C.statement j))
    (r : (s : Fin sites) → Fin b → K) : ¬ projectedValid C r := by
  intro h
  exact hj (h.1 j)

/-- Conditional soundness at one broken site. Holding every other site's
point fixed, at most `b / |K|` of this site's uniform challenges can make
the complete projected block pass. No property of the opaque local checks
is assumed. -/
theorem false_accept_at_site [Fintype K] (C : Block K Public B b sites)
    (s : Fin sites)
    (hbad : ∃ lane : Lane b,
      C.output s lane ≠ C.map s (C.input s lane))
    (other : (s : Fin sites) → Fin b → K) :
    (Finset.univ.filter fun u : Fin b → K =>
      projectedValid C (Function.update other s u)).card * Fintype.card K ≤
        b * Fintype.card K ^ b := by
  have hsubset :
      (Finset.univ.filter fun u : Fin b → K =>
        projectedValid C (Function.update other s u)) ⊆
      (Finset.univ.filter fun u : Fin b → K =>
        Projection.project (C.output s) u =
          C.map s (Projection.project (C.input s) u)) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    have hs := hu.2 s
    simpa using hs
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsubset)).trans
    (Projection.false_accept_count_of_bad_lane (C.map s) (C.input s) (C.output s) hbad)

/-- The same bound holds when all fixed sites share one uniform lane point.
The broken site is selected from the fixed endpoint tables, independently
of that point. -/
theorem false_accept_shared [Fintype K] (C : Block K Public B b sites)
    (s : Fin sites)
    (hbad : ∃ lane : Lane b,
      C.output s lane ≠ C.map s (C.input s lane)) :
    (Finset.univ.filter fun u : Fin b → K =>
      projectedValid C (fun _ => u)).card * Fintype.card K ≤
        b * Fintype.card K ^ b := by
  have hsubset :
      (Finset.univ.filter fun u : Fin b → K => projectedValid C (fun _ => u)) ⊆
      (Finset.univ.filter fun u : Fin b → K =>
        Projection.project (C.output s) u =
          C.map s (Projection.project (C.input s) u)) := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact hu.2 s
  exact (Nat.mul_le_mul_right _ (Finset.card_le_card hsubset)).trans
    (Projection.false_accept_count_of_bad_lane (C.map s) (C.input s) (C.output s) hbad)

/-- When the exact per-index checks all pass but the literal block is invalid,
some fixed site obeys the conditional false-accept bound above. -/
theorem invalid_local_passes_has_broken_site [Fintype K]
    (C : Block K Public B b sites)
    (hloc : ∀ j : Fin B, C.localCheck j (C.activeLane j) (C.statement j))
    (h : ¬ literalValid C) :
    ∃ s : Fin sites, ∀ other : (s : Fin sites) → Fin b → K,
      (Finset.univ.filter fun u : Fin b → K =>
        projectedValid C (Function.update other s u)).card * Fintype.card K ≤
          b * Fintype.card K ^ b := by
  rcases invalid_dichotomy C h with ⟨j, hj⟩ | ⟨s, lane, hlane⟩
  · exact False.elim (hj (hloc j))
  · exact ⟨s, fun other => false_accept_at_site C s ⟨lane, hlane⟩ other⟩

end GordieHowe.Folding.VerifierTrace
