-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.GKR.CertificateBridge
public import GordieHowe.ProofSystem.GKR.SingleHand.Charges
public import GordieHowe.ProofSystem.GKR.SingleHand.Layer
public import GordieHowe.Foundations.ToMathlib.ListCountP

@[expose] public section

/-!
# The single-hand GKR facts of a certified layered circuit

Two facts of the single-hand protocol read off a GKR certificate's layered circuit
(`Certificate.Layered`: per layer, from the inputs up, one chunk per gate, each listing its terms):

* **the layer dimensions** (`Certificate.Layered.sourceDims`): the input dimensions of the layers
  of the bridge's source circuit (`CertificateBridge.toSource`), from the output down, computed
  from the layers' lengths alone; they are `SingleHand.dims` of the source at every field and
  constant table (`dims_toSource`);
* **one assertion term per gate** (`Certificate.Layered.UniqueAsserts`, decided by the
  certificate's check `CertificateBridge.uniqueAssertsB`, `uniqueAssertsB_iff`): no gate chunk
  lists two assertion terms (constant index `0`); then every layer of the source has unique
  assertions (`allUniqueAssertions_toSource`).
-/

namespace GordieHowe.GKR.Certificate

open CertificateBridge

/-- **The input dimensions below the layers `rs`**, listed from the output down over an input of
dimension `d`: for each layer, the dimension of the wires it reads. -/
def tailDimsOf (d : ℕ) : List (List ℕ) → List ℕ
  | [] => []
  | _ :: rs => lowDim d rs :: tailDimsOf d rs

/-- **The input dimensions of the source of the layers `rs`**, listed from the output down: those
below each layer, or `[d]` for no layer (the source's squaring layer). -/
def dimsOfLayers (d : ℕ) : List (List ℕ) → List ℕ
  | [] => [d]
  | l :: rs => tailDimsOf d (l :: rs)

/-- **The single-hand layer dimensions of a layered circuit** over an input of dimension `d`:
the input dimensions of its source's layers from the output down (`dims_toSource`). -/
def Layered.sourceDims (C : Layered) (d : ℕ) : List ℕ := dimsOfLayers d C.layers.reverse

/-- **The assertion terms of a gate chunk**: its terms of constant index `0`. -/
def assertCount (w c : ℕ) : ℕ := (gateTerms w c).countP fun t => t.k == 0

/-- **Every gate chunk lists at most one assertion term**, at term width `w`: the proposition
the certificate's check `CertificateBridge.uniqueAssertsB` decides (`uniqueAssertsB_iff`). -/
def Layered.UniqueAsserts (C : Layered) (w : ℕ) : Prop :=
  ∀ l ∈ C.layers, ∀ c ∈ l, assertCount w c ≤ 1

end GordieHowe.GKR.Certificate

namespace GordieHowe.GKR.CertificateBridge

open Certificate

variable {F : Type} [Field F] [DecidableEq F]

/-- A list of terms has no assertion term exactly when it counts none. -/
theorem hasAssert_eq_false_iff :
    ∀ ts : List Term, hasAssert ts = false ↔ ts.countP (fun t => t.k == 0) = 0
  | [] => by simp [hasAssert]
  | t :: ts => by
    have ih := hasAssert_eq_false_iff ts
    by_cases h : t.k = 0
    · have hb : Nat.beq t.k 0 = true := by rw [h]; rfl
      simp [hasAssert, h]
    · have hb : Nat.beq t.k 0 = false := by
        cases hx : Nat.beq t.k 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hx) h
      simp [hasAssert, hb, h, ih]

/-- **The certificate's per-gate check counts at most one assertion term.** -/
theorem atMostOneAssert_iff :
    ∀ ts : List Term, atMostOneAssert ts = true ↔ ts.countP (fun t => t.k == 0) ≤ 1
  | [] => by simp [atMostOneAssert]
  | t :: ts => by
    by_cases h : t.k = 0
    · have hb : Nat.beq t.k 0 = true := by rw [h]; rfl
      have e : atMostOneAssert (t :: ts) = !hasAssert ts := by simp [atMostOneAssert, hb]
      have ih := hasAssert_eq_false_iff ts
      rw [e, List.countP_cons]
      cases hx : hasAssert ts
      · have h0 := ih.mp hx
        simp [h, h0]
      · have h0 : ts.countP (fun t => t.k == 0) ≠ 0 := fun h0 => by simp [ih.mpr h0] at hx
        simp only [h, Bool.not_true, Bool.false_eq_true, false_iff]
        simp only [beq_self_eq_true, ↓reduceIte, not_le]
        omega
    · have hb : Nat.beq t.k 0 = false := by
        cases hx : Nat.beq t.k 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hx) h
      have e : atMostOneAssert (t :: ts) = atMostOneAssert ts := by simp [atMostOneAssert, hb]
      rw [e, atMostOneAssert_iff ts, List.countP_cons]
      simp [h]

/-- **The certificate's assertion check decides `Layered.UniqueAsserts`.** -/
theorem uniqueAssertsB_iff (w : ℕ) (C : Layered) :
    uniqueAssertsB w C = true ↔ C.UniqueAsserts w := by
  simp only [uniqueAssertsB, layerUniqueB, List.all_eq_true, atMostOneAssert_iff,
    Layered.UniqueAsserts, assertCount]


/-- The input dimensions of the later layers of the source of the layers `rs`. -/
theorem tailDims_build (w : ℕ) (κ : ℕ → F) (d : ℕ) :
    ∀ rs : List (List ℕ), SingleHand.tailDims (build w κ d rs) = tailDimsOf d rs
  | [] => rfl
  | _ :: rs => by
    change lowDim d rs :: SingleHand.tailDims (build w κ d rs) = _
    rw [tailDims_build w κ d rs]
    rfl

/-- **The source's layer dimensions are the layered circuit's** (`Layered.sourceDims`), at every
field, term width and constant table. -/
theorem dims_toSource (C : Layered) (w : ℕ) (κ : ℕ → F) (d : ℕ) :
    SingleHand.dims (toSource C w κ d) = C.sourceDims d := by
  unfold toSource Layered.sourceDims
  generalize C.layers.reverse = rs
  cases rs with
  | nil => rfl
  | cons l rs =>
    change lowDim d rs :: SingleHand.tailDims (build w κ d rs) = _
    rw [tailDims_build]
    rfl

/-- **A source layer has unique assertions** when every chunk of its layer lists at most one
assertion term. -/
theorem uniqueAssertions_layerOf (w : ℕ) (κ : ℕ → F) (l : List ℕ) (n : ℕ)
    (h : ∀ c ∈ l, assertCount w c ≤ 1) : Layer.UniqueAssertions (layerOf w κ l n) := by
  intro i j hi hj hg
  set g := (layerOf w κ l n i).gate
  let p : Layer.Corner F (2 ^ dim l) (2 ^ n) → Bool := fun c =>
    decide (c.gate = g ∧ c.coefficient = 0)
  have hgate : ∀ g' : Fin (2 ^ dim l), ∀ c ∈ gateCorners w κ l (dim l) n g', c.gate = g' := by
    intro g' c hc
    obtain ⟨t, -, rfl⟩ := List.mem_map.mp hc
    rfl
  have hzero : (gateTerms w 0).countP (fun t => t.k == 0) = 0 := by
    simp [gateTerms, decodeTerms]
  have hone : (gateCorners w κ l (dim l) n g).countP p ≤ 1 := by
    unfold gateCorners
    rw [List.countP_map, List.countP_filter]
    refine le_trans (List.countP_mono_left (q := fun t => t.k == 0) fun t _ ht => ?_) ?_
    · obtain ⟨hc, hk⟩ : coef κ t = 0 ∧ keep κ t = true := by
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq, p] at ht
        tauto
      by_contra hne
      simp only [beq_iff_eq] at hne
      simp only [coef, if_neg hne] at hc
      simp [keep, hne, hc] at hk
    · rw [List.getD_eq_getElem?_getD]
      cases hx : l[(g : ℕ)]? with
      | none => simp [gateTerms, decodeTerms]
      | some x => exact h x (List.mem_of_getElem? hx)
  have key : (layerCorners w κ l (dim l) n).countP p ≤ 1 := by
    unfold layerCorners
    rw [List.countP_flatMap, ← Fin.sum_univ_def]
    rw [Finset.sum_eq_single g]
    · exact hone
    · intro g' _ hg'
      exact List.countP_eq_zero.mpr fun c hc hp => hg' ((hgate g' c hc).symm.trans
        (of_decide_eq_true hp).1)
    · intro hg'
      exact absurd (Finset.mem_univ g) hg'
  exact List.eq_of_countP_le_one key (decide_eq_true ⟨rfl, hi⟩) (decide_eq_true ⟨hg.symm, hj⟩)

/-- The source of layers whose chunks list at most one assertion term each has unique
assertions in every layer. -/
theorem allUniqueAssertions_build (w : ℕ) (κ : ℕ → F) (d : ℕ) :
    ∀ rs : List (List ℕ), (∀ l ∈ rs, ∀ c ∈ l, assertCount w c ≤ 1) →
      SingleHand.AllUniqueAssertions (build w κ d rs)
  | [], _ => trivial
  | l :: rs, h =>
    ⟨uniqueAssertions_layerOf w κ l _ (h l List.mem_cons_self),
      allUniqueAssertions_build w κ d rs fun l' hl' => h l' (List.mem_cons_of_mem _ hl')⟩

/-- **The source of a layered circuit whose gate chunks list at most one assertion term each has
unique assertions in every layer.** -/
theorem allUniqueAssertions_toSource (C : Layered) (w : ℕ) (κ : ℕ → F) (d : ℕ)
    (h : C.UniqueAsserts w) : SingleHand.AllUniqueAssertions (toSource C w κ d).circuit := by
  unfold toSource
  have h' : ∀ l ∈ C.layers.reverse, ∀ c ∈ l, assertCount w c ≤ 1 :=
    fun l hl => h l (List.mem_reverse.mp hl)
  generalize C.layers.reverse = rs at h'
  cases rs with
  | nil =>
    refine ⟨fun i j hi _ _ => ?_, trivial⟩
    exact absurd hi one_ne_zero
  | cons l rs =>
    exact ⟨uniqueAssertions_layerOf w κ l _ (h' l List.mem_cons_self),
      allUniqueAssertions_build w κ d rs fun l' hl' => h' l' (List.mem_cons_of_mem _ hl')⟩

end GordieHowe.GKR.CertificateBridge
