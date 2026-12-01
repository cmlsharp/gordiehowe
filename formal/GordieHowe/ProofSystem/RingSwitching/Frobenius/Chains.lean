-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.RingSwitching.Frobenius.Response
public import GordieHowe.ProofSystem.RingSwitching.PackingStage

@[expose] public section

/-!
# Squaring-chain masks checked by the Frobenius response

A squaring-chain stage (`MaskScheme.squaringChain`) puts its squaring triples
`prev · prev = chain` among the commitment's product rows. Without product rows
(`MaskScheme.squaringChainFree`) the same masks carry no product triple; the triples become the
condition `Valid` outside the rows, so the stage's relation is "`Valid` implies the relation"
(`Sound.measureHead`), and the Frobenius response on the same cells
(`FrobCells.ofSquaringChain`) reduces `Valid` to two affine rows (`chainsAt_ofSquaringChain_iff`).

The relations of one stage are numbered by measurement `k = 1, …, d − 1`, then by step
`j = 0, …, k − 1` (`SquaringCell.chainIndex`, the one definition of the order; `tree_zk.h`,
`TreeLayout::chain_relations`). The relations of several stages, concatenated into one response,
hold exactly when each stage's hold (`Frobenius.chains_append_iff`). The product-free form is
stated for squaring chains over `GF(2)` (base degree one).
-/

namespace GordieHowe

open scoped NNReal

variable {F ι : Type} [Field F] {d : ℕ}

/-- **The numbering of the squaring cells** in the order of the relations: by measurement `k`,
then by step `j`. -/
def SquaringCell.chainIndex (d : ℕ) : Fin (∑ k : Fin d, (k : ℕ)) ≃ SquaringCell d :=
  finSigmaFinEquiv.symm.trans (SquaringCell.equivSigma d).symm

/-- **The cells of the Frobenius response of a squaring chain**: relation `i` squares the cell
before squaring cell `i` into squaring cell `i`; the mask cells `mask` and `maskSq`. -/
def Frobenius.FrobCells.ofSquaringChain (C : SquaringChainCells ι d) (mask maskSq : ι) :
    Frobenius.FrobCells ι (∑ k : Fin d, (k : ℕ)) where
  src i := C.prev (SquaringCell.chainIndex d i)
  tgt i := C.chain (SquaringCell.chainIndex d i)
  mask := mask
  maskSq := maskSq

/-- **The squaring relations of the response are the chain's squaring triples.** -/
theorem Frobenius.chainsAt_ofSquaringChain_iff (C : SquaringChainCells ι d) (mask maskSq : ι)
    (x : ι → F) :
    (Frobenius.FrobCells.ofSquaringChain C mask maskSq).ChainsAt x ↔
      Ligero.Routing.SourceProducts C.products x := by
  constructor
  · intro h q
    have hq := h ((SquaringCell.chainIndex d).symm q)
    simp only [Frobenius.FrobCells.ofSquaringChain, Equiv.apply_symm_apply] at hq
    simp only [SquaringChainCells.products, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hq, sq]
  · intro h i
    have hq := h (SquaringCell.chainIndex d i)
    simp only [SquaringChainCells.products, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hq
    show x (C.chain _) = x (C.prev _) ^ 2
    rw [← hq, sq]

/-- **The mask cells of a squaring chain's response are fresh** when they are distinct and are
neither a mask nor a squaring cell. -/
theorem Frobenius.fresh_ofSquaringChain (C : SquaringChainCells ι d) {mask maskSq : ι}
    (hne : mask ≠ maskSq) (hσ : ∀ k, C.sigma k ≠ mask ∧ C.sigma k ≠ maskSq)
    (hc : ∀ c, C.chain c ≠ mask ∧ C.chain c ≠ maskSq) :
    (Frobenius.FrobCells.ofSquaringChain C mask maskSq).Fresh := by
  have hp : ∀ c, C.prev c ≠ mask ∧ C.prev c ≠ maskSq := fun c => by
    rw [SquaringChainCells.prev]
    split_ifs
    · exact hσ _
    · exact hc _
  exact ⟨hne, fun i => ⟨(hp _).1, (hp _).2, (hc _).1, (hc _).2⟩⟩

/-- **Squaring-chain masks without product rows** (`B = GF(2)`), at a characteristic exponent `p`
and a base degree `m` known to be `2` and `1`: the masks and twists of `MaskScheme.squaringChain`,
no product triple, and the squaring triples as the condition `Valid` outside the rows, discharged by
the Frobenius response. The data do not depend on `p` and `m`; only the twist law reads `hp` and
`hm`. -/
def MaskScheme.squaringChainFree {p m : ℕ} [ExpChar F p] (hp : p = 2) (hm : m = 1)
    (C : SquaringChainCells ι d) : MaskScheme F ι p m d where
  sigma k := AffineForm.var (C.sigma k)
  twist k := AffineForm.var (C.twist k)
  Q := Empty
  products := ⟨Empty.elim⟩
  Valid x := Ligero.Routing.SourceProducts C.products x
  twist_eval x _ h k := by
    subst hp hm
    simp only [AffineForm.eval_var, RelativePacking.phi_def, one_mul]
    exact C.twist_eq_pow h k

end GordieHowe
