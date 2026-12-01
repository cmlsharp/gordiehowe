-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.RealizedProgram.WithPlan
public import GordieHoweNative.Language.ProofParams

/-!
# GordieHowe: the compiled definitions of `GordieHowe.ProofSystem.Program.FieldDomain`

The forms check of a domain (`RealizedProgram.formsOkB`) and the squaring-chain edges a
product-free domain admits (`chainShapeOkB`), which the domain's checks (`RealizedProgram.fieldOkB`)
read, in the Mathlib-free library `GordieHoweNative`. The checks and their lemmas are in
`GordieHowe/ProofSystem/Program/FieldDomain.lean`, which imports this module.
-/

@[expose] public section

namespace GordieHowe.RealizedProgram

open Export

/-- **What the evaluation test needs of domain `d`'s forms and batches**, as a test at its
declaration `x`: the single-hand GKR, the product-free commitment, and every batch of the domain
at the linear terminal (at either point form) and unmerged. The other facts the evaluation test
needs (no quadratic predicate, the squaring-chain edges a product-free domain admits) are the
product-free commitment's own check (`FReader.commitFreeW`). -/
def evalFreeB (ir : RealizedProgram) (d : Nat) (x : DomainDecl) : Bool :=
  x.gkr == .singleHand && x.commitment == .productFree &&
    ir.batches.all fun B => B.domain != d || (B.terminal != .products && !B.merged)

/-- **What the evaluation test needs of domain `d`'s forms and batches**, as statements
(`evalFreeB`). -/
structure EvalFree (ir : RealizedProgram) (d : Nat) (x : DomainDecl) : Prop where
  /-- The single-hand GKR. -/
  singleHand : x.gkr = .singleHand
  /-- The product-free commitment. -/
  productFree : x.commitment = .productFree
  /-- Every batch of the domain is at the linear terminal, its point in either form. -/
  linear : ∀ B ∈ ir.batches, B.domain = d → B.terminal.IsLinear
  /-- No batch of the domain is merged. -/
  unmerged : ∀ B ∈ ir.batches, B.domain = d → B.merged = false

theorem evalFreeB_iff {ir : RealizedProgram} {d : Nat} {x : DomainDecl} :
    ir.evalFreeB d x = true ↔ ir.EvalFree d x := by
  unfold evalFreeB
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq,
    Bool.not_eq_true']
  constructor
  · rintro ⟨⟨hg, hc⟩, hb⟩
    refine ⟨hg, hc, fun B hB hd => ?_, fun B hB hd => ?_⟩
    · exact BatchTerminal.isLinear_iff_ne_products.mpr ((hb B hB).resolve_left (fun h => h hd)).1
    · exact ((hb B hB).resolve_left (fun h => h hd)).2
  · rintro ⟨hg, hc, hl, hu⟩
    refine ⟨⟨hg, hc⟩, fun B hB => ?_⟩
    by_cases hd : B.domain = d
    · exact Or.inr ⟨(hl B hB hd).ne_products, hu B hB hd⟩
    · exact Or.inl hd

/-- **The forms check of domain `d`**: the program declares domain `d`, every batch of the domain
fits its terminal (`BatchTerminal.fitsB` at the batch's degree), and a domain declared with the
evaluation test has what that test needs (`evalFreeB`); either opening test is admitted. False when
the program has no domain `d`. The product-free commitment's own check is `FReader.commitFreeW`;
the single-hand form's is the circuits' unique-assertion check. -/
def formsOkB (ir : RealizedProgram) (d : Nat) : Bool :=
  match ir.domains[d]? with
  | some x =>
    (ir.batches.all fun B => B.domain != d || B.terminal.fitsB B.degree) &&
      (x.opening != .eval || ir.evalFreeB d x)
  | none => false

/-- **The forms of domain `d`**, as statements (`formsOkB`): Ligero or the evaluation test, the
latter with what it needs (`EvalFree`). -/
structure FormsOk (ir : RealizedProgram) (d : Nat) : Prop where
  /-- The program declares domain `d`. -/
  domain : d < ir.domains.length
  /-- Every batch of the domain fits its terminal. -/
  fits : ∀ B ∈ ir.batches, B.domain = d → B.terminal.Fits B.degree
  /-- At the evaluation test the domain has what that test needs. -/
  evalFree : ir.domains[d].opening = .eval → ir.EvalFree d ir.domains[d]

theorem formsOkB_iff {ir : RealizedProgram} {d : Nat} : ir.formsOkB d = true ↔ ir.FormsOk d := by
  unfold formsOkB
  constructor
  · intro h
    split at h
    · rename_i x hx
      obtain ⟨hd, rfl⟩ := List.getElem?_eq_some_iff.1 hx
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true,
        bne_iff_ne, ne_eq] at h
      obtain ⟨hb, he⟩ := h
      exact ⟨hd, fun B hB hBd =>
        BatchTerminal.fitsB_iff.1 ((hb B hB).resolve_left (fun h => h hBd)),
        fun hev => evalFreeB_iff.1 (he.resolve_left (fun h => h hev))⟩
    · cases h
  · rintro ⟨hd, hb, he⟩
    rw [List.getElem?_eq_getElem hd]
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.or_eq_true, bne_iff_ne,
      ne_eq]
    refine ⟨fun B hB => ?_, ?_⟩
    · by_cases hBd : B.domain = d
      · exact Or.inr (BatchTerminal.fitsB_iff.2 (hb B hB hBd))
      · exact Or.inl hBd
    · by_cases hev : ir.domains[d].opening = .eval
      · exact Or.inr (evalFreeB_iff.2 (he hev))
      · exact Or.inl hev

/-! ### The squaring-chain edges of a product-free domain -/

/-- **The squaring-chain edges of a domain's packing.** -/
def chainEdges (es : List GordieHowe.PackingEdge) : List GordieHowe.PackingEdge :=
  es.filter fun e => e.mode == .squaringChain

/-- **The shape of the squaring-chain edges a product-free domain admits**: none outside
characteristic `2`, one over `GF(2)` in characteristic `2`. -/
def chainShapeOkB (p : Nat) : List GordieHowe.PackingEdge → Bool
  | [] => p != 2
  | [e] => p == 2 && e.childDegree == 1
  | _ => false

/-- **The squaring-chain edges a product-free domain admits**, as a statement: none outside
characteristic `2`, one over `GF(2)` in characteristic `2`. -/
inductive ChainShapeOk (p : Nat) : List GordieHowe.PackingEdge → Prop
  /-- No squaring-chain edge, outside characteristic `2`. -/
  | nil (hp : p ≠ 2) : ChainShapeOk p []
  /-- One squaring-chain edge over `GF(2)` in characteristic `2`. -/
  | single {e : GordieHowe.PackingEdge} (hp : p = 2) (he : e.childDegree = 1) :
      ChainShapeOk p [e]

theorem chainShapeOkB_iff {p : Nat} {es : List GordieHowe.PackingEdge} :
    chainShapeOkB p es = true ↔ ChainShapeOk p es := by
  constructor
  · intro h
    match es, h with
    | [], h => exact .nil (by simpa [chainShapeOkB] using h)
    | [e], h =>
      simp only [chainShapeOkB, Bool.and_eq_true, beq_iff_eq] at h
      exact .single h.1 h.2
    | _ :: _ :: _, h => simp [chainShapeOkB] at h
  · rintro (⟨hp⟩ | ⟨hp, he⟩)
    · simpa [chainShapeOkB] using hp
    · simp [chainShapeOkB, hp, he]

end GordieHowe.RealizedProgram
