-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.RingSwitching.TreeDomain
public import GordieHowe.ProofSystem.Program.Transcript.PrefixOpening

@[expose] public section

/-!
# The class of packing trees the planner builds

The planner (`PackingTree::plan`, `compiler/tree.h`) builds a rooted tree of subfields of `K` with
one stage per edge `B < T`, each edge labelled by its masking mode:

* **subfield masks** when the designated subfield `S0` lies in `B` (`stage.h:76-78`): the masks are
  `S0`-cells of the prefix (`SubfieldMasks`, whose `S0_le` is the condition `S0 ⊆ B`);
* **squaring-chain masks** in characteristic 2 (`B = GF(2)` or `S0 ⊄ B`): `σ_k` and its chain of
  `b k` squarings in root-own cells (`MaskScheme.squaringChainOver`, `B = GF(2^b)`).

The planner chooses squaring-chain masks exactly when they are available, but the theory holds for
either label whenever its condition holds; the shape rules (minimal parents, `D_max`, tie-breaks)
only select among members and play no role in soundness, completeness or hiding.

**The class `𝒯(K, S0)` as stated here** (`TreeSpec`): a tree in processing order with its routing
(`GordieHowe.RingSwitching.Tree`), nested (each stage's words are coordinates whose field lies in the stage's top `T`: a
node's words are its parent's coordinates, a root child's are cells), and a mode per stage
(`StageMode`: subfield masks over `S0` with prefix cells, or squaring-chain masks in characteristic
2). The prefix condition gives every stage's mask condition (`TreeSpec.masks_prefix`), so every
member is a `GordieHowe.RingSwitching.TreeFieldProof` once a masked reduction and an opening
test with its transcript data on the same prefix are given (`TreeSpec.domainAt`).

The stages' bases are data (`StageBasis`, the field facts certified per configuration). The tree
shape of the plan data (each child once, parents the field or a child, processing order deepest
first) is checked on the exported plan (`GordieHowe.RealizedProgram.Export.Domain.IsTree`).
-/

namespace GordieHowe

open IOP PackingStage RelativePacking
open scoped NNReal

variable {K ι : Type} [Field K]

/-- **The mode of a stage's masks** (`stage.h`): subfield masks whose subfield is the designated
`S0` (`S0 ⊆ B` by `SubfieldMasks.S0_le`) and whose cells satisfy `pre` (the prefix), or
squaring-chain masks over `GF(2^m)` in characteristic 2. -/
inductive StageMode (S0 : Subfield K) (pre : ι → Prop) :
    {p m d : ℕ} → [ExpChar K p] → MaskScheme K ι p m d → Prop
  /-- Subfield masks over `S0`, in prefix cells. -/
  | subfieldMasks {p m d r : ℕ} [ExpChar K p] (L : SubfieldMasks K ι p m d r) (hS0 : L.S0 = S0)
      (hcells : ∀ k i, pre (L.cell k i)) : StageMode S0 pre (MaskScheme.subfieldMasks L)
  /-- Squaring-chain masks over `GF(2^m)`. -/
  | squaringChain {m d : ℕ} [ExpChar K 2] (C : ChainCells ι m d) :
      StageMode S0 pre (MaskScheme.squaringChainOver C)
  /-- Squaring-chain masks over `GF(2)` in the form of domain H's bit stage
  (`MaskScheme.squaringChain`). -/
  | squaringChainBit {d : ℕ} [ExpChar K 2] (C : SquaringChainCells ι d) :
      StageMode S0 pre (MaskScheme.squaringChain C)

/-- **A stage's mask condition from the prefix condition**: subfield masks' cells are prefix cells
in `S0`; squaring-chain masks need nothing. -/
theorem StageMode.valid {S0 : Subfield K} {pre : ι → Prop} {p m d : ℕ} [ExpChar K p]
    {Ms : MaskScheme K ι p m d} (h : StageMode S0 pre Ms) {x : ι → K}
    (hx : ∀ i, pre i → x i ∈ S0) : Ms.Valid x := by
  cases h with
  | subfieldMasks L hS0 hcells =>
    intro k i
    rw [hS0]
    exact hx _ (hcells k i)
  | squaringChain C => trivial
  | squaringChainBit C => trivial

/-! ### The residual condition of a stage's masks -/

/-- **A stage's masks are valid under the residual condition `R`**: on cells whose prefix cells lie
in `S0` and on which `R` holds, the masks' condition `Valid` holds. -/
def StageCheck (S0 : Subfield K) (pre : ι → Prop) {p m d : ℕ} [ExpChar K p]
    (Ms : MaskScheme K ι p m d) (R : (ι → K) → Prop) : Prop :=
  ∀ x : ι → K, (∀ i, pre i → x i ∈ S0) → R x → Ms.Valid x

section

variable {S0 : Subfield K} {pre : ι → Prop}

/-- **Every mode of `StageMode` is valid under any residual condition** (`StageMode.valid`). -/
theorem StageMode.stageCheck {p m d : ℕ} [ExpChar K p] {Ms : MaskScheme K ι p m d}
    (h : StageMode S0 pre Ms) (R : (ι → K) → Prop) : StageCheck S0 pre Ms R :=
  fun _ hx _ => h.valid hx

/-- **A stronger residual condition checks the same masks.** -/
theorem StageCheck.mono {p m d : ℕ} [ExpChar K p] {Ms : MaskScheme K ι p m d}
    {R R' : (ι → K) → Prop} (h : StageCheck S0 pre Ms R) (hR : ∀ x, R' x → R x) :
    StageCheck S0 pre Ms R' :=
  fun x hx hr => h x hx (hR x hr)

end

/-- **Under the trivial residual condition, a stage check is validity from the prefix alone.** -/
@[simp] theorem stageCheck_true_iff {S0 : Subfield K} {pre : ι → Prop} {p m d : ℕ} [ExpChar K p]
    {Ms : MaskScheme K ι p m d} :
    StageCheck S0 pre Ms (fun _ => True) ↔ ∀ x : ι → K, (∀ i, pre i → x i ∈ S0) → Ms.Valid x :=
  ⟨fun h x hx => h x hx trivial, fun h x hx _ => h x hx⟩

namespace RingSwitching.Tree

variable {p : ℕ} [ExpChar K p]

/-- **Every stage has a mode** (`StageMode`) over `S0` with its subfield masks in `pre`. -/
def Modes (S0 : Subfield K) (pre : ι → Prop) : {V : Type} → {nc : ℕ} → Tree K p ι V nc → Prop
  | _, _, .nil => True
  | _, _, (@Tree.cons _ _ _ _ _ _ _ _ _ _ _ _ S rest) => StageMode S0 pre S.masks ∧
      rest.Modes S0 pre
  | _, _, (@Tree.route _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ rest) => StageMode S0 pre S.masks ∧
      rest.Modes S0 pre

/-- **The prefix condition gives every stage's mask condition**. -/
theorem masksValid_of_modes {S0 : Subfield K} {pre : ι → Prop} {V : Type} {nc : ℕ}
    (P : Tree K p ι V nc) (h : P.Modes S0 pre) {x : ι → K} (hx : ∀ i, pre i → x i ∈ S0) :
    P.MasksValid x := by
  induction P with
  | nil => trivial
  | cons S rest ih => exact ⟨h.1.valid hx, ih h.2⟩
  | route S R rest ih => exact ⟨h.1.valid hx, ih h.2⟩

/-- **Every stage's masks are valid under the residual condition `R`** (`StageCheck`). -/
def Checks (S0 : Subfield K) (pre : ι → Prop) (R : (ι → K) → Prop) :
    {V : Type} → {nc : ℕ} → Tree K p ι V nc → Prop
  | _, _, .nil => True
  | _, _, (@Tree.cons _ _ _ _ _ _ _ _ _ _ _ _ S rest) => StageCheck S0 pre S.masks R ∧
      rest.Checks S0 pre R
  | _, _, (@Tree.route _ _ _ _ _ _ _ _ _ _ _ _ _ _ S _ rest) => StageCheck S0 pre S.masks R ∧
      rest.Checks S0 pre R

/-- **A tree with a mode per stage is checked under any residual condition.** -/
theorem checks_of_modes {S0 : Subfield K} {pre : ι → Prop} {V : Type} {nc : ℕ}
    (P : Tree K p ι V nc) (h : P.Modes S0 pre) (R : (ι → K) → Prop) : P.Checks S0 pre R := by
  induction P with
  | nil => trivial
  | cons S rest ih => exact ⟨h.1.stageCheck R, ih h.2⟩
  | route S _ rest ih => exact ⟨h.1.stageCheck R, ih h.2⟩

/-- **A stronger residual condition checks the same tree.** -/
theorem Checks.mono {S0 : Subfield K} {pre : ι → Prop} {R R' : (ι → K) → Prop} {V : Type}
    {nc : ℕ} {P : Tree K p ι V nc} (h : P.Checks S0 pre R) (hR : ∀ x, R' x → R x) :
    P.Checks S0 pre R' := by
  induction P with
  | nil => trivial
  | cons S rest ih => exact ⟨h.1.mono hR, ih h.2⟩
  | route S _ rest ih => exact ⟨h.1.mono hR, ih h.2⟩

/-- **The prefix condition and the residual condition give every stage's mask condition.** -/
theorem masksValid_of_checks {S0 : Subfield K} {pre : ι → Prop} {R : (ι → K) → Prop} {V : Type}
    {nc : ℕ} (P : Tree K p ι V nc) (h : P.Checks S0 pre R) {x : ι → K}
    (hx : ∀ i, pre i → x i ∈ S0) (hR : R x) : P.MasksValid x := by
  induction P with
  | nil => trivial
  | cons S rest ih => exact ⟨h.1 x hx hR, ih h.2⟩
  | route S _ rest ih => exact ⟨h.1 x hx hR, ih h.2⟩

end RingSwitching.Tree

/-- **A packing tree of `K` over `S0`** (the class `𝒯(K, S0)` of the planner's trees, the paper's
`def:packing-tree`): the stages in processing order with the claims' routing (`path`), nested (each
stage's words lie at coordinates of field inside its top), and every stage's masks valid from the
prefix (`pre`, cells in `S0`) and the residual condition `Res` on the cells (`checks`). -/
structure TreeSpec (K : Type) [Field K] (p : ℕ) [ExpChar K p] (ι : Type) (S0 : Subfield K)
    (pre : ι → Prop) (Res : (ι → K) → Prop) (V : Type) (nc : ℕ) where
  /-- The stages in processing order. -/
  path : RingSwitching.Tree K p ι V nc
  /-- Each stage's words lie at coordinates of field inside its top. -/
  nested : path.Nested
  /-- Every stage's masks are valid from the prefix and `Res`. -/
  checks : path.Checks S0 pre Res

namespace TreeSpec

variable {p : ℕ} [ExpChar K p] {S0 : Subfield K} {pre : ι → Prop} {Res : (ι → K) → Prop}
  {V : Type} {nc : ℕ} (T : TreeSpec K p ι S0 pre Res V nc)

/-- **The prefix condition and the residual condition give every stage's mask condition.** -/
theorem masks_prefix {x : ι → K} (hx : ∀ i, pre i → x i ∈ S0) (hR : Res x) :
    T.path.MasksValid x :=
  T.path.masksValid_of_checks T.checks hx hR

/-- **Under the trivial residual condition the prefix condition alone gives every stage's mask
condition** (`masks_prefix` at `R = True`). -/
theorem masks_prefix_true (T : TreeSpec K p ι S0 pre (fun _ => True) V nc) {x : ι → K}
    (hx : ∀ i, pre i → x i ∈ S0) : T.path.MasksValid x :=
  T.masks_prefix hx trivial

/-- **Prefix cells in `S0` give every stage's mask condition**, when the commitment's prefix cells
`P` cover `pre` and their subfield is `S0`. -/
theorem masks_prefixCells {np : ℕ} (P : Ligero.MaskRow.PrefixCells K ι np) (hE : P.E = S0)
    (hpre : ∀ i, pre i → ∃ j, P.cell j = i) {x : ι → K} (hx : P.In x) (hR : Res x) :
    T.path.MasksValid x :=
  T.masks_prefix (fun i hi => by
    obtain ⟨j, rfl⟩ := hpre i hi
    rw [← hE]
    exact hx j) hR

/-- **A member of the class is a tree domain** at the masked reduction `maskedReduction` with the
routing obligations and at any opening test `cp` with its transcript data `D`, whose prefix cells
cover the subfield masks' cells and whose subfield is `S0`, given a residual condition holding on
all cells (`hR`; the trivial one for the packing's kits). -/
def domainAt [Fintype K] [DecidableEq K] [Fintype ι] {Pub : Type}
    (maskedReduction : FieldProof.MaskedReduction K ι Pub (ι → K) id V nc)
    (routes : T.path.Routes maskedReduction) {np : ℕ}
    (cp : FieldProof.OpeningTest K ι (T.path.close maskedReduction).products
      (T.path.close maskedReduction).Lin np (T.path.close maskedReduction).Context
      (T.path.close maskedReduction).rowsAt)
    (D : cp.Data)
    (hE : cp.pre.E = S0) (hpre : ∀ i, pre i → ∃ j, cp.pre.cell j = i) (hR : ∀ x, Res x) :
    RingSwitching.TreeFieldProof K p ι V Pub nc where
  path := T.path
  nested := T.nested
  maskedReduction := maskedReduction
  routes := routes
  np := np
  cp := cp
  cpData := D
  masks_prefix x hx := T.masks_prefixCells cp.pre hE hpre hx (hR x)

end TreeSpec

end GordieHowe
