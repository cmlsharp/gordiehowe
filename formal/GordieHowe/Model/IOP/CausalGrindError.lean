-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.CausalGrind
public import GordieHowe.Model.IOP.CausalSound

/-!
# The errors of a composite with grinding

T1 (`CausalRBRKnowledgeSoundStmt.withGrinding`) charges a challenge of the composite with grinding
at roles `r` its error in the composite without grinding times its round's pass probability
(`errWithGrinding`). This file computes that error through the error combinators of
`GordieHowe/Model/IOP/CausalSound.lean`: on a node (`errWithGrinding_errNode`), a leaf
(`errWithGrinding_errLeaf`) and `nodeN` (`errWithGrinding_errN`). The challenges with grinding
are those without (`ChIdx.grindEquiv`), so sums over them agree (`sum_dropGrinding`), and the
error with grinding is at most the error without (`errWithGrinding_le`, `sum_errWithGrinding_le`).
-/

@[expose] public section

namespace GordieHowe.IOP

open scoped NNReal
open SPTerm

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}

/-- **The challenges with grinding are the challenges without**: the same leaf and round
(`ChIdx.dropGrinding`). -/
def ChIdx.grindEquiv (r : GrindRoles n) (t : SPTerm ι) :
    ChIdx (withGrindingP P r) t ≃ ChIdx P t where
  toFun c := c.dropGrinding
  invFun c := ⟨c.leaf, c.idx⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **A sum over the challenges with grinding** is the sum over the challenges without. -/
theorem sum_dropGrinding (r : GrindRoles n) {t : SPTerm ι} (f : ChIdx P t → ℝ≥0) :
    ∑ c : ChIdx (withGrindingP P r) t, f c.dropGrinding = ∑ c, f c :=
  (ChIdx.grindEquiv r t).sum_comp f

variable (r : GrindRoles n)

/-- **The error with grinding of a node** is the node of its subterms' errors with grinding. -/
theorem errWithGrinding_errNode {k : Comp} {a b : SPTerm ι} (ε₁ : ChIdx P a → ℝ≥0)
    (ε₂ : ChIdx P b → ℝ≥0) :
    errWithGrinding r (errNode (k := k) ε₁ ε₂) =
      errNode (errWithGrinding r ε₁) (errWithGrinding r ε₂) := by
  funext c
  rcases c with ⟨p | p, i⟩ <;> rfl

/-- **The error with grinding of a one-component composite** is the component's error times
its rounds' pass probabilities. -/
theorem errWithGrinding_errLeaf {j : ι} (ε : (P j).ChallengeIdx → ℝ≥0) :
    errWithGrinding r (errLeaf ε) =
      errLeaf (P := withGrindingP P r) fun i => ε ⟨i.1, i.2⟩ * (r j i.1).passProb := by
  funext c
  rcases c with ⟨⟨⟩, i⟩
  rfl

/-- **The summed errors with grinding of a one-component composite** are the component's errors,
each times its round's pass probability. -/
theorem sum_errWithGrinding_errLeaf {j : ι} (ε : (P j).ChallengeIdx → ℝ≥0) :
    ∑ c, errWithGrinding r (errLeaf ε) c = ∑ i, ε i * (r j i.1).passProb := by
  rw [errWithGrinding_errLeaf, sum_errLeaf]
  exact Fintype.sum_equiv (Equiv.subtypeEquivRight fun _ => Iff.rfl) _ _ fun _ => rfl

/-- **The error with grinding of `nodeN k m c`** is `nodeN` of the composites' errors with
grinding. -/
theorem errWithGrinding_errN (k : Comp) : (m : ℕ) → {c : Fin m → SPTerm ι} →
    (ε : ∀ i, ChIdx P (c i) → ℝ≥0) →
    errWithGrinding r (errN k m ε) = errN k m fun i => errWithGrinding r (ε i)
  | 0, _, _ => funext fun ⟨p, _⟩ => nomatch p
  | m + 1, _, ε => (errWithGrinding_errNode (k := k) r (ε 0) (errN k m fun i => ε i.succ)).trans
    (congrArg (errNode (errWithGrinding r (ε 0))) (errWithGrinding_errN k m fun i => ε i.succ))

/-- **The error with grinding is at most the error without** (`GrindRound.passProb_le_one`). -/
theorem errWithGrinding_le {t : SPTerm ι} (ε : ChIdx P t → ℝ≥0)
    (c : ChIdx (withGrindingP P r) t) : errWithGrinding r ε c ≤ ε c.dropGrinding :=
  mul_le_of_le_one_right zero_le (GrindRound.passProb_le_one _)

/-- **The summed errors with grinding are at most the summed errors without**
(`errWithGrinding_le`, `sum_dropGrinding`). -/
theorem sum_errWithGrinding_le {t : SPTerm ι} (ε : ChIdx P t → ℝ≥0) :
    ∑ c, errWithGrinding r ε c ≤ ∑ c, ε c :=
  (Finset.sum_le_sum fun c _ => errWithGrinding_le r ε c).trans_eq (sum_dropGrinding r ε)

/-- **Without grinding the error is unchanged**: every pass probability is `1`. -/
theorem errWithGrinding_off {t : SPTerm ι} (ε : ChIdx P t → ℝ≥0) :
    errWithGrinding (P := P) (fun _ _ => .off) ε = ε :=
  funext fun _ => mul_one _

/-- **Without grinding the composite verifier is unchanged**: every gate passes. -/
theorem withGrindingV_off {Stmt : Type} {t : SPTerm ι} (V : Stmt → FullTr P t → Bool) :
    withGrindingV V (fun _ _ => .off) = V := by
  funext x f
  have h : decide f.GrindPasses = true := decide_eq_true fun _ _ _ => trivial
  simp only [withGrindingV, h, Bool.true_and]
  rfl

end GordieHowe.IOP
