-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.VerifierReplay
public import GordieHowe.Model.IOP.PhaseReduction

@[expose] public section

/-!
# One round-by-round IOP phase for an ordered issued-proof replay

The context contains the *same* ordered issued proof bytes and claimed output
tapes throughout the verifier's one random projection. `VerifierReplay.Program`
computes every projected input from those tapes by rerunning the pinned
deterministic verifier's state transitions. Thus a bad local check rejects for
all challenges; a bad map endpoint is caught except at the proved polynomial
zero set. No byte-encoding `EncodingContract` is assumed here.

The reduction is an actual `IOP.ClaimReduction`, with its prefix state and
round-by-round challenge count supplied by `IOP.chRed`. It does not by itself
constitute a GH proof: a compiled circuit must bind the context before this
challenge and prove the local checks, hash transcript, gathers, pads and all
map endpoints. An spBCS/ROM conclusion additionally needs that concrete
compiled IOP, its causal extractor and proof format.
-/

namespace GordieHowe.Folding.ReplayReduction

open GordieHowe.Folding.VerifierReplay
open GordieHowe.Folding.IssuedWalletProof
open scoped Classical NNReal

variable {K W X S : Type} [Field K] [Fintype K]
  {B b n : ℕ} (P : VerifierReplay.Program K W X S n)
  (L : VerifierReplay.Layout B b) (hB : 0 < B)
  (wallet : Fin B → W) (statement : Fin B → X)

/-- The context is fixed before the lane challenge: the ordered proof bytes
and one output tape per active verifier execution. -/
abbrev Context (B : ℕ) := ProofBytes B × (Fin B → P.Tape)

/-- The source relation accepts those exact ordered proof bytes. -/
def Source (c : Context P B) : Prop :=
  accepts (P.block hB wallet statement) c.1

/-- The actual projected replay check, including all local Boolean checks. -/
def Projected (c : Context P B) (r : Fin b → K) : Prop :=
  VerifierTrace.projectedValid
    (P.decode L hB wallet statement c.1 c.2).trace (fun _ => r)

/-- The sole bad-challenge event. Its probability is bounded below, rather
than assumed as a new soundness premise. -/
def Bad (c : Context P B) (r : Fin b → K) : Prop :=
  ¬ Source P hB wallet statement c ∧ Projected P L hB wallet statement c r

/-- A rejected, pre-bound replay context has at most a `b/|K|` fraction of
accepting lane challenges. The field need only be finite. -/
theorem bad_count (c : Context P B)
    (hdec : DecidablePred (Bad P L hB wallet statement c)) :
    ((@Finset.filter (Fin b → K) (Bad P L hB wallet statement c)
      hdec Finset.univ).card : ℝ≥0) ≤
      ((b : ℝ≥0) / Fintype.card K) * Fintype.card (Fin b → K) := by
  classical
  by_cases hrej : ¬ Source P hB wallet statement c
  · have hcount := P.rejected_shared_count L hB wallet statement c.1 c.2 hrej
    have hcount' :
        ((Finset.univ.filter (Projected P L hB wallet statement c)).card : ℝ≥0) *
          Fintype.card K ≤ b * Fintype.card K ^ b := by
      exact_mod_cast hcount
    have hK : (0 : ℝ≥0) < Fintype.card K := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card K)
    have hset : @Finset.filter (Fin b → K)
        (Bad P L hB wallet statement c) hdec Finset.univ =
        Finset.univ.filter (Projected P L hB wallet statement c) := by
      ext r
      simp [Bad, hrej]
    rw [hset]
    calc
      _ = (((Finset.univ.filter (Projected P L hB wallet statement c)).card : ℝ≥0) *
          Fintype.card K) / Fintype.card K := by field_simp
      _ ≤ (b * Fintype.card K ^ b) / Fintype.card K :=
        div_le_div_of_nonneg_right hcount' (by positivity)
      _ = ((b : ℝ≥0) / Fintype.card K) * Fintype.card (Fin b → K) := by
        rw [Fintype.card_fun, Fintype.card_fin]
        push_cast
        ring
  · have hsource : Source P hB wallet statement c := by exact not_not.mp hrej
    have hempty : @Finset.filter (Fin b → K)
        (Bad P L hB wallet statement c) hdec Finset.univ = ∅ := by
      ext r
      simp [Bad, hsource]
    simp [hempty]

/-- One actual verifier-challenge IOP reduction. Its input claim is acceptance
of the fixed ordered proof bytes; its output claim is the projected verifier
replay at the sampled point. -/
noncomputable def projectionReduction :
    IOP.ClaimReduction (IOP.one .V_to_P (Fin b → K)) (Context P B)
      (fun _ => (b : ℝ≥0) / Fintype.card K) :=
  IOP.chRed ((b : ℝ≥0) / Fintype.card K)
    (Source P hB wallet statement)
    (Projected P L hB wallet statement)
    (Bad P L hB wallet statement)
    (fun c hdec => bad_count P L hB wallet statement c hdec)
    (by
      intro c r hproject
      by_cases hs : Source P hB wallet statement c
      · exact Or.inl hs
      · exact Or.inr ⟨hs, hproject⟩)

@[simp] theorem projectionReduction_claim (c : Context P B) :
    (projectionReduction P L hB wallet statement).claim c ↔
      Source P hB wallet statement c := Iff.rfl

@[simp] theorem projectionReduction_claimOut (c : Context P B)
    (tr : (IOP.one .V_to_P (Fin b → K)).Transcript (Fin.last 1)) :
    (projectionReduction P L hB wallet statement).claimOut c tr ↔
      Projected P L hB wallet statement c (IOP.oneValue tr) := Iff.rfl

end GordieHowe.Folding.ReplayReduction
