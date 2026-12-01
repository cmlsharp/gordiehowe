-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.CausalSound
public import GordieHowe.Model.IOP.CausalHVZK

@[expose] public section

/-!
# A leaf without challenge rounds

A leaf whose component has no challenge round reduces the true claim to the true claim at every
extractor, state function and error (`CausalRBRStmt.ofNoChallenge`). Put beside a composite by any
combinator, it keeps the composite's causal round-by-round knowledge soundness at the verifier
that reads the composite's part (`CausalRBRKnowledgeSoundStmt.thenNoChallenge`, by
`CausalRBRStmt.par`).

A part the verifier does not read keeps completeness (`CausalCompleteStmt.thenUnread`), and a
part whose view the simulator produces exactly keeps zero knowledge
(`CausalHVZKStmt.thenDetermined`), each at the same error.
-/

namespace GordieHowe.IOP

open scoped NNReal
open SPTerm

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j (i : (P j).ChallengeIdx), Fintype ((P j).Challenge i)]
  [∀ j (i : (P j).ChallengeIdx), Nonempty ((P j).Challenge i)] {Stmt Wit : Type}
  {rel : Set (Stmt × Wit)}

/-- **A leaf without challenge rounds reduces the true claim to the true claim**, at every
extractor, state function and error: the claim is true, so no claim flips, and the leaf has no
challenge, so no round has an error to meet. -/
theorem CausalRBRStmt.ofNoChallenge {j : ι} (hj : IsEmpty (P j).ChallengeIdx)
    (E : CausalExtractor P (leaf j) Stmt Wit) (S : CausalStateFn P (leaf j) Stmt)
    (ε : Stmt → ChIdx P (leaf j) → ℝ≥0) :
    CausalRBRStmt rel E S ε (fun _ => True) fun _ _ => True where
  exists_flip _ _ _ h := (h trivial).elim
  rbr c := match c with
    | ⟨.here _, i⟩ => (hj.false i).elim

/-- **A composite beside a leaf without challenge rounds is causally round-by-round knowledge
sound** where the composite is, by any combinator `k`, at the verifier that reads the composite's
part, the composite's errors at its challenges. -/
theorem CausalRBRKnowledgeSoundStmt.thenNoChallenge {k : Comp} {t : SPTerm ι} {j : ι}
    (hj : IsEmpty (P j).ChallengeIdx) {V : Stmt → FullTr P t → Bool}
    {E : CausalExtractor P t Stmt Wit} {S : CausalStateFn P t Stmt} {ε : Stmt → ChIdx P t → ℝ≥0}
    (h : CausalRBRKnowledgeSoundStmt rel V E S ε)
    (E₂ : CausalExtractor P (leaf j) Stmt Wit) (S₂ : CausalStateFn P (leaf j) Stmt) :
    CausalRBRKnowledgeSoundStmt (t := SPTerm.node k t (leaf j)) rel (fun x f => V x f.left)
      (E.par E₂) (S.par S₂) fun x => errNode (ε x) fun _ => 0 :=
  (CausalRBRStmt.par (k := k) h (CausalRBRStmt.ofNoChallenge hj E₂ S₂ fun _ _ => 0)).mono
    (fun _ h => h.1) fun _ _ hV => ⟨hV, trivial⟩

/-! ### Parts the verifier does not read or the simulator produces exactly -/

section Honest

variable {k : Comp} {a b : SPTerm ι}

/-- **A composite followed by a part the verifier does not read is complete** where the composite
is, with the same error; the part's prover `prv w` may read the witness. -/
theorem CausalCompleteStmt.thenUnread {rel : Set (Stmt × Wit)} {V : Stmt → FullTr P a → Bool}
    {honest : Wit → CausalProver P a Stmt} {δ : Stmt → ℝ≥0}
    (h : CausalCompleteStmt rel V honest δ) (prv : Wit → CausalProver P b Stmt) :
    CausalCompleteStmt (t := node k a b) rel (fun x f => V x f.left)
      (fun w => (honest w).par (prv w)) δ := by
  intro x w hw
  have h₂ : CausalCompleteStmt (t := b) rel (fun _ _ => true) prv fun _ => 0 :=
    fun _ _ _ => by simp [probUniform]
  refine (probUniform_mono fun ch hc => ?_).trans
    (((CausalCompleteStmt.par (k := k) h h₂) x w ⟨hw, hw⟩).trans (by simp))
  simpa using hc

variable {R R₁ R₂ : Type} [Fintype R] [Nonempty R] [Fintype R₁] [Nonempty R₁] [Fintype R₂]
  [Nonempty R₂] {Pub : Type}

/-- **A composite followed by a part whose view the simulator produces exactly is zero
knowledge** where the composite is, with the same error: the part's honest view (`prv w` with no
coins, which may read the witness) is the law of `S₂` on every statement of `rel`. -/
theorem CausalHVZKStmt.thenDetermined {M : CausalViews P a} {M₂ : CausalViews P b}
    {rel : Set (Stmt × Wit)} {honest : Wit → R → CausalProver P a Stmt} {pub : Stmt → Pub}
    {S : CausalJointSimulator M Pub} {δ : Stmt → ℝ≥0}
    (h : CausalHVZKStmt M rel honest pub S δ) (prv : Wit → CausalProver P b Stmt)
    (S₂ : CausalJointSimulator M₂ Pub)
    (hdet : ∀ x w, (x, w) ∈ rel →
      M₂.honestView (fun w (_ : Unit) => prv w) x w = S₂.law (pub x)) :
    CausalHVZKStmt (CausalViews.node (k := k) M M₂) rel (fun w ρ => (honest w ρ).par (prv w))
      pub (S.par S₂) δ := by
  have h₂ : CausalHVZKStmt M₂ rel (fun w (_ : Unit) => prv w) pub S₂ fun _ => 0 :=
    fun x w hw => by rw [hdet x w hw, PMF.tvDist_self]; rfl
  have h' := (CausalHVZKStmt.par (k := k) h h₂).comapCoins (Equiv.prodPUnit R).symm
  intro x w hw
  have := h' x w ⟨hw, hw⟩
  simpa using this

end Honest

end GordieHowe.IOP
