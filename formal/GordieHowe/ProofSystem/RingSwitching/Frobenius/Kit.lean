-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.RingSwitching.Frobenius.Tail
public import GordieHowe.ProofSystem.RingSwitching.PlanTree

@[expose] public section

/-!
# Squaring-chain masks without product rows as a kit

`GordieHowe.MaskKit.bitChainFree`: the squaring chain over `GF(2)` without product rows
(`MaskScheme.squaringChainFree`), at a characteristic exponent and a base degree known to be `2`
and `1`. Its cells, pads and values are those of `MaskKit.bitChain`, and its residual condition
(`MaskKit.Residual`) is its squaring triples; the Frobenius response on the same cells supplies
them (`MaskKit.chainsAt_bitChainFree_iff`). The data do not depend on the characteristic exponent
and the base degree, so the kit needs no cast at the edge it replaces.
-/

namespace GordieHowe

open IOP PackingStage
open scoped NNReal

variable {K : Type} [Field K] [Fintype K] {d : ℕ} {S0 : Subfield K}

namespace MaskKit

/-- **Squaring-chain masks over `GF(2)` without product rows as a kit**
(`MaskScheme.squaringChainFree`), at `p = 2` and `m = 1`: the cells, pads and values of
`MaskKit.bitChain`, no product triple, and the squaring triples as the residual condition. -/
def bitChainFree [DecidableEq K] {p m : ℕ} [ExpChar K p] (hp : p = 2) (hm : m = 1) :
    MaskKit K p m d S0 where
  nPre := 0
  nOwn := d + ∑ k : Fin d, (k : ℕ)
  scheme _ co := MaskScheme.squaringChainFree hp hm (chainCells co)
  Residual _ co := Ligero.Routing.SourceProducts (chainCells co).products
  mode _ _ _ _ := fun _ _ h => h
  Pads := Fin d → K
  sigmaOf σ := σ
  uniform := IdentDistrib.refl _
  preVal _ j := j.elim0
  preVal_mem _ j := j.elim0
  ownVal := chainVal
  sigma_eval _ co σ x _ h := by
    subst hp
    exact (MaskScheme.squaringChainHonest (F := K) (chainCells co)).sigma_eval σ x
      (commits_chainVal co σ x h)
  products _ _ _ _ _ _ q := q.elim
  valid _ co σ x _ h := by
    subst hp
    exact (MaskScheme.squaringChainHonest (F := K) (chainCells co)).products σ x
      (commits_chainVal co σ x h)
  card_Q_le _ _ := by
    change Fintype.card Empty ≤ _
    simp

/-- **The free squaring chain commits no product triple.** -/
theorem productFree_bitChainFree [DecidableEq K] {p m : ℕ} [ExpChar K p] (hp : p = 2)
    (hm : m = 1) : (bitChainFree (d := d) (S0 := S0) hp hm).ProductFree :=
  fun _ _ => inferInstanceAs (IsEmpty Empty)

/-- **The Frobenius response on a free squaring chain's cells checks its residual condition**:
its squaring relations hold exactly when the chain's squaring triples do
(`Frobenius.chainsAt_ofSquaringChain_iff`). -/
theorem chainsAt_bitChainFree_iff [DecidableEq K] {p m : ℕ} [ExpChar K p] (hp : p = 2)
    (hm : m = 1) {ι : Type} (cp : Fin 0 → ι) (co : Fin (d + ∑ k : Fin d, (k : ℕ)) → ι)
    (mask maskSq : ι) (x : ι → K) :
    (Frobenius.FrobCells.ofSquaringChain (chainCells co) mask maskSq).ChainsAt x ↔
      (bitChainFree (d := d) (S0 := S0) hp hm).Residual cp co x :=
  Frobenius.chainsAt_ofSquaringChain_iff _ _ _ x

end MaskKit

namespace PEdge

/-- **A planned tree whose edges' kits commit no product triple has none at any stage**
(`RingSwitching.Tree.ProductFree`). -/
theorem productFree_path {ι : Type} [Fintype ι] {p : ℕ} [ExpChar K p] (fb : ι) :
    (pos : ℕ) → (es : List (PEdge K ι p S0)) → (nc : ℕ) → (r : Fin nc → Finset ℕ) →
      (∀ e ∈ es, e.kit.masks.ProductFree) → (path fb pos es nc r).ProductFree
  | _, [], _, _, _ => trivial
  | pos, e :: es, _, r, h => by
    letI := e.kit.order
    exact ⟨h e List.mem_cons_self e.maskPre e.maskOwn,
      productFree_path fb (pos + 1) es _ (nextReads pos e r) fun e' he' =>
        h e' (List.mem_cons_of_mem _ he')⟩

end PEdge

end GordieHowe
