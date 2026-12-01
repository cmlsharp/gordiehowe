-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.OneMove
public import GordieHowe.Model.IOP.ChallengeEventReduction
public import GordieHowe.Model.IOP.ClaimReductionSeq

@[expose] public section

/-!
# Claim reductions of one phase

A protocol's soundness is assembled from reductions of its phases in sequence
(`ClaimReduction.seq`):

* `passRed`: a phase with no challenge event, whose output claim implies its input claim (a
  prover message, or the empty phase);
* `chRed`: one verifier challenge in `Ch`, whose output claim is a predicate of the challenge;
  the state turns true only at a bad challenge, counted by `hcount`;
* `monoRed`: the same reduction charged at larger errors.
-/

namespace GordieHowe.IOP

open IOP.ProtocolSpec
open scoped NNReal

/-- **A phase with no challenge event**: its output claim implies its input claim.

Running time: not an algorithm (a reduction of claims). -/
noncomputable def passRed {n : ℕ} (P : ProtocolSpec n) [∀ i, Fintype (P.Challenge i)] {Ctx : Type}
    (ε : P.ChallengeIdx → ℝ≥0) (claim : Ctx → Prop) (out : Ctx → P.Transcript (Fin.last n) → Prop)
    (h : ∀ c tr, out c tr → claim c) : ClaimReduction P Ctx ε :=
  ChallengeEventReduction.reduction P (fun _ _ _ _ => False) claim out ε (fun _ _ _ => by simp)
    fun c tr ht => Or.inl (h c tr ht)

/-- **One verifier challenge in `Ch`**: the output claim is `out` at the challenge, and the state
turns true only at a challenge where `bad` holds, at most `δ |Ch|` of them.

Running time: not an algorithm (a reduction of claims). -/
noncomputable def chRed {Ch Ctx : Type} [Fintype Ch] (δ : ℝ≥0) (claim : Ctx → Prop)
    (out bad : Ctx → Ch → Prop)
    (hcount : ∀ c (_ : DecidablePred (bad c)),
      ((Finset.univ.filter (bad c)).card : ℝ≥0) ≤ δ * Fintype.card Ch)
    (hsound : ∀ c x, out c x → claim c ∨ bad c x) :
    ClaimReduction (one .V_to_P Ch) Ctx fun _ => δ :=
  ChallengeEventReduction.reduction (one .V_to_P Ch) (fun _ c _ x => bad c x) claim
    (fun c tr => out c (oneValue tr)) (fun _ => δ)
    (fun c _ _ => hcount c (Classical.decPred _))
    fun c tr ht => (hsound c (oneValue tr) ht).imp_right fun hb =>
      ⟨⟨0, rfl⟩, Nat.zero_lt_one, hb⟩

/-- **A reduction charged at larger errors.** -/
def monoRed {n : ℕ} {P : ProtocolSpec n} [∀ i, Fintype (P.Challenge i)] {Ctx : Type}
    {ε : P.ChallengeIdx → ℝ≥0} (R : ClaimReduction P Ctx ε) (ε' : P.ChallengeIdx → ℝ≥0)
    (h : ∀ i, ε i ≤ ε' i) : ClaimReduction P Ctx ε' where
  claim := R.claim
  claimOut := R.claimOut
  S := R.S
  start := R.start
  next := R.next
  full := R.full
  rbr c i tr := (R.rbr c i tr).trans (by gcongr; exact h i)

end GordieHowe.IOP
