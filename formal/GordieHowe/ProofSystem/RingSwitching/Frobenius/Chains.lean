-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.RingSwitching.Frobenius.Response
public import GordieHowe.ProofSystem.RingSwitching.PackingStage

@[expose] public section

/-!
# Squaring-chain masks checked by the Frobenius response

A squaring-chain stage (`MaskScheme.squaringChainOver`, `B = GF(2^b)`) puts its squaring triples
`prev · prev = chain` among the commitment's product rows. Without product rows
(`MaskScheme.squaringChainFree`) the same masks carry no product triple; the triples become the
condition `Valid` outside the rows, so the stage's relation is "`Valid` implies the relation"
(`Sound.measureHead`), and the Frobenius response on the same cells
(`FrobCells.ofSquaringChain`) reduces `Valid` to two affine rows (`chainsAt_ofSquaringChain_iff`).

The relations of one stage are numbered by measurement `k = 1, …, d − 1`, then by step
`j = 0, …, b k − 1` (`ChainCell.chainIndex`, the one definition of the order; `tree_zk.h`,
`TreeLayout::chain_relations`). The relations of several stages, concatenated into one response,
hold exactly when each stage's hold (`Frobenius.chains_append_iff`).
-/

namespace GordieHowe

open scoped NNReal

variable {F ι : Type} [Field F] {b d : ℕ}

/-- **The numbering of the chain cells** in the order of the relations: by measurement `k`, then
by step `j`. -/
def ChainCell.chainIndex (b d : ℕ) : Fin (∑ k : Fin d, b * (k : ℕ)) ≃ ChainCell b d :=
  finSigmaFinEquiv.symm.trans (ChainCell.equivSigma b d).symm

/-- **The cells of the Frobenius response of a squaring chain**: relation `i` squares the cell
before chain cell `i` into chain cell `i`; the mask cells `mask` and `maskSq`. -/
def Frobenius.FrobCells.ofSquaringChain (C : ChainCells ι b d) (mask maskSq : ι) :
    Frobenius.FrobCells ι (∑ k : Fin d, b * (k : ℕ)) where
  src i := C.prev (ChainCell.chainIndex b d i)
  tgt i := C.chain (ChainCell.chainIndex b d i)
  mask := mask
  maskSq := maskSq

/-- **The squaring relations of the response are the chain's squaring triples.** -/
theorem Frobenius.chainsAt_ofSquaringChain_iff (C : ChainCells ι b d) (mask maskSq : ι)
    (x : ι → F) :
    (Frobenius.FrobCells.ofSquaringChain C mask maskSq).ChainsAt x ↔
      Ligero.Routing.SourceProducts C.products x := by
  constructor
  · intro h q
    have hq := h ((ChainCell.chainIndex b d).symm q)
    simp only [Frobenius.FrobCells.ofSquaringChain, Equiv.apply_symm_apply] at hq
    simp only [ChainCells.products, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hq, sq]
  · intro h i
    have hq := h (ChainCell.chainIndex b d i)
    simp only [ChainCells.products, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hq
    show x (C.chain _) = x (C.prev _) ^ 2
    rw [← hq, sq]

/-- **The mask cells of a squaring chain's response are fresh** when they are distinct and are
neither a mask nor a chain cell. -/
theorem Frobenius.fresh_ofSquaringChain (C : ChainCells ι b d) {mask maskSq : ι}
    (hne : mask ≠ maskSq) (hσ : ∀ k, C.sigma k ≠ mask ∧ C.sigma k ≠ maskSq)
    (hc : ∀ c, C.chain c ≠ mask ∧ C.chain c ≠ maskSq) :
    (Frobenius.FrobCells.ofSquaringChain C mask maskSq).Fresh := by
  have hp : ∀ c, C.prev c ≠ mask ∧ C.prev c ≠ maskSq := fun c => by
    rw [ChainCells.prev]
    split_ifs
    · exact hσ _
    · exact hc _
  exact ⟨hne, fun i => ⟨(hp _).1, (hp _).2, (hc _).1, (hc _).2⟩⟩

/-- **Squaring-chain masks without product rows** (`B = GF(2^m)`), at a characteristic exponent
`p` known to be `2`: the masks and twists of `MaskScheme.squaringChainOver`, no product triple,
and the squaring triples as the condition `Valid` outside the rows, discharged by the Frobenius
response. The data do not depend on `p`; only the twist law reads `hp`. -/
def MaskScheme.squaringChainFree {p m : ℕ} [ExpChar F p] (hp : p = 2)
    (C : ChainCells ι m d) : MaskScheme F ι p m d where
  sigma k := AffineForm.var (C.sigma k)
  twist k := AffineForm.var (C.twist k)
  Q := Empty
  products := ⟨Empty.elim⟩
  Valid x := Ligero.Routing.SourceProducts C.products x
  twist_eval x _ h k := by
    subst hp
    simp only [AffineForm.eval_var, RelativePacking.phi_def]
    exact C.twist_eq_pow h k

end GordieHowe
