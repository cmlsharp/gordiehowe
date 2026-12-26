-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Algebra.Order.BigOperators.Group.List
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.NNReal.Basic
public import GordieHowe.Model.IOP.Append
public import GordieHowe.Model.IOP.OneMove
public import GordieHoweNative.Model.IOP.PartCharges

@[expose] public section

/-!
# The round charges of a part of a domain's proof

A part of a domain's proof (the opening test's rounds, the covered batches, GKR, the
combinations) charges its rounds by two lists (`PartCharges`): the list read for the largest round
error (`maxList`) and the list read for the summed round errors (`sumList`). A part's errors are
within its charges (`PartCharges.Bounds`) when each is at most an element of `maxList` and their
sum is at most the sum of `sumList`.

A part whose errors, read in transcript order, are bounded index by index by one list `L`
(`List.Forall₂ (· ≤ ·)`) is within the charges `PartCharges.diag L`, both lists `L`
(`PartCharges.bounds_diag_of_forall₂`). A part charging every round one value `x` for the
largest error and its summed errors `y` is within `PartCharges.pair x y`
(`PartCharges.bounds_pair`).

A domain's charges are the concatenation of its parts' lists (`PartCharges.maxOf`,
`PartCharges.sumOf`).

The charges of an error function built by the append combinators (`IOP.ProtocolSpec.appendError`),
read in transcript order: a constant error on challenges indexed by `Fin k` (`bounds_const`, `k`
copies), on one verifier move (`bounds_verifier`, one copy), on a protocol with no challenge
(`bounds_none`, no copy), and an appended protocol (`Bounds.append`, the lists concatenated). The
value of a fraction of naturals (`Frac.val`) and of the fraction charges of a part
(`PartCharges.map`).

The records and list functions (`PartCharges`, `diag`, `pair`, `append`, `maxOf`, `sumOf`, `map`,
`Frac`) are in `GordieHoweNative/Model/IOP/PartCharges.lean`, without Mathlib. Errors within
charges are within one bound of all the charges for the largest error (`Bounds.le_of_forall`) and
within their sum charged once (`bounds_pair_sum`).
-/

namespace GordieHowe.IOP

open ProtocolSpec
open scoped NNReal

namespace PartCharges

variable {α : Type}

/-- **A part's errors `e` are within its charges `c`**: each error is at most one of `maxList`,
and the errors sum to at most the sum of `sumList`. -/
structure Bounds (c : PartCharges ℝ≥0) {ι : Type} [Fintype ι] (e : ι → ℝ≥0) : Prop where
  /-- Each error is at most one of the charges for the largest error. -/
  max_le : ∀ j, ∃ x ∈ c.maxList, e j ≤ x
  /-- The errors sum to at most the sum of the charges for the summed errors. -/
  sum_le : ∑ j, e j ≤ c.sumList.sum

/-- **A list bounded index by index by another**: each element is at most one of the other's, and
the sum is at most the other's sum. -/
theorem forall₂_le {l L : List ℝ≥0} (h : List.Forall₂ (· ≤ ·) l L) :
    (∀ a ∈ l, ∃ b ∈ L, a ≤ b) ∧ l.sum ≤ L.sum := by
  induction h with
  | nil => exact ⟨fun _ h => absurd h List.not_mem_nil, le_rfl⟩
  | @cons a b l L hab _ ih =>
    refine ⟨fun x hx => ?_, ?_⟩
    · rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨b, List.mem_cons_self .., hab⟩
      · obtain ⟨y, hy, hxy⟩ := ih.1 x hx
        exact ⟨y, List.mem_cons_of_mem _ hy, hxy⟩
    · rw [List.sum_cons, List.sum_cons]
      exact add_le_add hab ih.2

/-- **Errors bounded index by index by a list are within its diagonal charges**: the errors `e`
of a part read in transcript order (`List.ofFn e`), each at most the list's element at its index. -/
theorem bounds_diag_of_forall₂ {n : ℕ} {e : Fin n → ℝ≥0} {L : List ℝ≥0}
    (h : List.Forall₂ (· ≤ ·) (List.ofFn e) L) : (diag L).Bounds e where
  max_le j := (forall₂_le h).1 (e j) (List.mem_ofFn.2 ⟨j, rfl⟩)
  sum_le := by
    rw [← List.sum_ofFn]
    exact (forall₂_le h).2

/-- **Errors each at most `x` and summing to at most `y` are within the charges `pair x y`.** -/
theorem bounds_pair {x y : ℝ≥0} {ι : Type} [Fintype ι] {e : ι → ℝ≥0} (hmax : ∀ j, e j ≤ x)
    (hsum : ∑ j, e j ≤ y) : (pair x y).Bounds e where
  max_le j := ⟨x, List.mem_singleton_self x, hmax j⟩
  sum_le := by simpa [pair] using hsum

/-- **The sum of the charges `pair x y` for the summed errors is `y`.** -/
@[simp] theorem sum_pair (x y : ℝ≥0) : (pair x y).sumList.sum = y := by simp [pair]

/-- **Errors within the charges `pair x y` are each at most `x`.** -/
theorem Bounds.le_of_pair {x y : ℝ≥0} {ι : Type} [Fintype ι] {e : ι → ℝ≥0}
    (h : (pair x y).Bounds e) (j : ι) : e j ≤ x := by
  obtain ⟨z, hz, hj⟩ := h.max_le j
  rwa [List.mem_singleton.mp hz] at hj

/-- **Errors within the charges `pair x y` sum to at most `y`.** -/
theorem Bounds.sum_le_of_pair {x y : ℝ≥0} {ι : Type} [Fintype ι] {e : ι → ℝ≥0}
    (h : (pair x y).Bounds e) : ∑ j, e j ≤ y := by
  simpa [pair] using h.sum_le

/-- **An element of a part's `maxList` is one of the domain's charges for the largest error.** -/
theorem mem_maxOf {ps : List (PartCharges α)} {c : PartCharges α} (hc : c ∈ ps) {x : α}
    (hx : x ∈ c.maxList) : x ∈ maxOf ps :=
  List.mem_flatMap.2 ⟨c, hc, hx⟩

/-- **The sum of a domain's charges for the summed errors** is the sum of its parts' sums. -/
theorem sum_sumOf (ps : List (PartCharges ℝ≥0)) :
    (sumOf ps).sum = (ps.map fun c => c.sumList.sum).sum := by
  induction ps with
  | nil => rfl
  | cons c ps ih =>
    rw [sumOf, List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ← ih]
    rfl

end PartCharges

/-- **The value of a fraction** `num / den`. At denominator `0` the value is `0` (division in
`ℝ≥0`), a zero charge: a check of a fraction's charge must test `0 < den` itself. -/
noncomputable def Frac.val (p : Frac) : ℝ≥0 := (p.num : ℝ≥0) / p.den

namespace PartCharges

variable {α : Type}

/-- **Diagonal charges mapped elementwise** are the diagonal charges of the mapped list. -/
theorem map_diag {α β : Type} (f : α → β) (L : List α) : (diag L).map f = diag (L.map f) :=
  rfl

/-- **Bounds are invariant under equal lists.** -/
theorem Bounds.of_eq {L L' : List ℝ≥0} (h : L = L') {ι : Type} [Fintype ι] {e : ι → ℝ≥0}
    (hb : (diag L).Bounds e) : (diag L').Bounds e :=
  h ▸ hb

/-- **A constant error on challenges indexed by `Fin k`** is within `k` copies of it. -/
theorem bounds_const {ι : Type} [Fintype ι] {k : ℕ} (σ : ι ≃ Fin k) (c : ℝ≥0) :
    (diag (List.replicate k c)).Bounds (fun _ : ι => c) where
  max_le j := ⟨c, List.mem_replicate.2 ⟨Fin.pos_iff_nonempty.2 ⟨σ j⟩ |>.ne', rfl⟩, le_rfl⟩
  sum_le := by
    rw [Fintype.sum_equiv σ (fun _ => c) (fun _ => c) fun _ => rfl]
    simp [diag, List.sum_replicate]

/-- **A constant error on one verifier move** is within one copy of it. -/
theorem bounds_verifier (M : Type) (c : ℝ≥0) :
    (diag [c]).Bounds (fun _ : (one .V_to_P M).ChallengeIdx => c) :=
  bounds_const ((verifierIndex M).trans (Equiv.ofUnique Unit (Fin 1))) c

/-- One verifier move has one challenge. -/
instance subsingleton_verifier (M : Type) : Subsingleton (one .V_to_P M).ChallengeIdx :=
  (verifierIndex M).subsingleton

/-- **Errors on a protocol with no challenge** are within no charge. -/
theorem bounds_none {ι : Type} [Fintype ι] [IsEmpty ι] (e : ι → ℝ≥0) : (diag []).Bounds e where
  max_le j := isEmptyElim j
  sum_le := by simp

/-- No challenge on a prover move. -/
instance isEmpty_prover (M : Type) : IsEmpty (one .P_to_V M).ChallengeIdx :=
  ⟨fun a => absurd a.2 (by simp [one])⟩

/-- **The errors of an appended protocol** are within the concatenated charges. -/
theorem Bounds.append {n₁ n₂ : ℕ} {P₁ : ProtocolSpec n₁} {P₂ : ProtocolSpec n₂}
    {e₁ : P₁.ChallengeIdx → ℝ≥0} {e₂ : P₂.ChallengeIdx → ℝ≥0} {c₁ c₂ : PartCharges ℝ≥0}
    (h₁ : c₁.Bounds e₁) (h₂ : c₂.Bounds e₂) : (c₁.append c₂).Bounds (appendError e₁ e₂) where
  max_le := appendError_of (p := fun c => ∃ x ∈ (c₁.append c₂).maxList, c ≤ x)
    (fun j => let ⟨x, hx, h⟩ := h₁.max_le j; ⟨x, List.mem_append_left _ hx, h⟩)
    (fun j => let ⟨x, hx, h⟩ := h₂.max_le j; ⟨x, List.mem_append_right _ hx, h⟩)
  sum_le := by
    rw [sum_appendError]
    change _ ≤ (c₁.sumList ++ c₂.sumList).sum
    rw [List.sum_append]
    exact add_le_add h₁.sum_le h₂.sum_le

/-- **Smaller errors are within the same charges.** -/
theorem Bounds.of_le {c : PartCharges ℝ≥0} {ι : Type} [Fintype ι] {e e' : ι → ℝ≥0}
    (h : c.Bounds e) (hle : ∀ j, e' j ≤ e j) : c.Bounds e' where
  max_le j := (h.max_le j).imp fun _ ⟨hy, hj⟩ => ⟨hy, (hle j).trans hj⟩
  sum_le := (Finset.sum_le_sum fun j _ => hle j).trans h.sum_le

/-! ### Charges with one challenge apart -/

/-- **A part's errors within its charges with the challenge `ℓ` apart**: the errors at the other
challenges within the charges `c` (each at most one of `maxList`, their sum at most the sum of
`sumList`), and the error at `ℓ` at most `x`. The challenge `ℓ` is the one whose error grinding
scales: the column point's query, which the C++ charges the column error divided by `2^w`
(`lib/gordiehowe/domain.h:758-763`; `BoundsAt.ground`). -/
structure BoundsAt (c : PartCharges ℝ≥0) {ι : Type} [Fintype ι] [DecidableEq ι] (ℓ : ι)
    (x : ℝ≥0) (e : ι → ℝ≥0) : Prop where
  /-- Each error off `ℓ` is at most one of the charges for the largest error. -/
  max_le : ∀ j, j ≠ ℓ → ∃ y ∈ c.maxList, e j ≤ y
  /-- The errors off `ℓ` sum to at most the sum of the charges for the summed errors. -/
  sum_le : ∑ j ∈ Finset.univ.erase ℓ, e j ≤ c.sumList.sum
  /-- The error at `ℓ` is at most `x`. -/
  le_at : e ℓ ≤ x

/-- **A part with one challenge** has its error at it apart, with no other charge. -/
theorem boundsAt_subsingleton {ι : Type} [Fintype ι] [DecidableEq ι] [Subsingleton ι] (ℓ : ι)
    {x : ℝ≥0} {e : ι → ℝ≥0} (h : e ℓ ≤ x) : (diag []).BoundsAt ℓ x e where
  max_le j hj := absurd (Subsingleton.elim j ℓ) hj
  sum_le := by
    rw [Finset.eq_empty_of_forall_notMem fun j hj =>
      (Finset.mem_erase.1 hj).1 (Subsingleton.elim j ℓ)]
    simp
  le_at := h

/-- **A part after another keeps its challenge apart**: the first part's errors within its charges
`c₁`, the second's within `c₂` with `ℓ` apart, the appended errors within the concatenated charges
with `ℓ` (in the second part) apart. -/
theorem BoundsAt.append_left {n₁ n₂ : ℕ} {P₁ : ProtocolSpec n₁} {P₂ : ProtocolSpec n₂}
    {e₁ : P₁.ChallengeIdx → ℝ≥0} {e₂ : P₂.ChallengeIdx → ℝ≥0} {c₁ c₂ : PartCharges ℝ≥0}
    {ℓ : P₂.ChallengeIdx} {x : ℝ≥0} (h₁ : c₁.Bounds e₁) (h₂ : c₂.BoundsAt ℓ x e₂) :
    (c₁.append c₂).BoundsAt (ChallengeIdx.inr ℓ) x (appendError e₁ e₂) where
  max_le i hi := by
    rcases h : challengeIdxEquiv i with j | j
    · obtain rfl : i = ChallengeIdx.inl j :=
        challengeIdxEquiv.injective (h.trans (challengeIdxEquiv_inl j).symm)
      obtain ⟨y, hy, hj⟩ := h₁.max_le j
      exact ⟨y, List.mem_append_left _ hy, (appendError_inl e₁ e₂ j).trans_le hj⟩
    · obtain rfl : i = ChallengeIdx.inr j :=
        challengeIdxEquiv.injective (h.trans (challengeIdxEquiv_inr j).symm)
      obtain ⟨y, hy, hj⟩ := h₂.max_le j fun e => hi (e ▸ rfl)
      exact ⟨y, List.mem_append_right _ hy, (appendError_inr e₁ e₂ j).trans_le hj⟩
  sum_le := by
    have h := sum_appendError e₁ e₂
    rw [← Finset.sum_erase_add Finset.univ (appendError e₁ e₂)
      (Finset.mem_univ (ChallengeIdx.inr ℓ)), appendError_inr,
      ← Finset.sum_erase_add Finset.univ e₂ (Finset.mem_univ ℓ), ← add_assoc] at h
    rw [add_right_cancel h]
    change _ ≤ (c₁.sumList ++ c₂.sumList).sum
    rw [List.sum_append]
    exact add_le_add h₁.sum_le h₂.sum_le
  le_at := (appendError_inr e₁ e₂ ℓ).trans_le h₂.le_at

/-- **Grinding at the challenge apart**: errors `e'` at most `e` off `ℓ` and at most `x · p` at
`ℓ` (`p` the pass probability of the grind there) are within the charges `c` and `x · p`. -/
theorem BoundsAt.ground {c : PartCharges ℝ≥0} {ι : Type} [Fintype ι] [DecidableEq ι] {ℓ : ι}
    {x p : ℝ≥0} {e e' : ι → ℝ≥0} (h : c.BoundsAt ℓ x e) (hle : ∀ j, j ≠ ℓ → e' j ≤ e j)
    (hℓ : e' ℓ ≤ x * p) : (c.append (diag [x * p])).Bounds e' where
  max_le j := by
    by_cases hj : j = ℓ
    · subst hj
      exact ⟨x * p, List.mem_append_right _ (List.mem_singleton_self _), hℓ⟩
    · obtain ⟨y, hy, hjy⟩ := h.max_le j hj
      exact ⟨y, List.mem_append_left _ hy, (hle j hj).trans hjy⟩
  sum_le := by
    rw [← Finset.sum_erase_add Finset.univ e' (Finset.mem_univ ℓ)]
    change _ ≤ (c.sumList ++ [x * p]).sum
    rw [List.sum_append, List.sum_singleton]
    exact add_le_add ((Finset.sum_le_sum fun j hj => hle j (Finset.ne_of_mem_erase hj)).trans
      h.sum_le) hℓ

/-- **Equal lists, equal charges with a challenge apart.** -/
theorem BoundsAt.of_eq {L L' : List ℝ≥0} (h : L = L') {ι : Type} [Fintype ι] [DecidableEq ι]
    {ℓ : ι} {x : ℝ≥0} {e : ι → ℝ≥0} (hb : (diag L).BoundsAt ℓ x e) : (diag L').BoundsAt ℓ x e :=
  h ▸ hb

/-- **Without grinding the challenge apart is charged `x`** (`BoundsAt.ground` at `p = 1`). -/
theorem BoundsAt.bounds {c : PartCharges ℝ≥0} {ι : Type} [Fintype ι] [DecidableEq ι] {ℓ : ι}
    {x : ℝ≥0} {e : ι → ℝ≥0} (h : c.BoundsAt ℓ x e) : (c.append (diag [x])).Bounds e := by
  simpa using h.ground (p := 1) (fun _ _ => le_rfl) (by simpa using h.le_at)

/-- **Diagonal charges in sequence** are the diagonal charges of the concatenated lists. -/
@[simp] theorem diag_append_diag (L₁ L₂ : List α) : (diag L₁).append (diag L₂) = diag (L₁ ++ L₂) :=
  rfl

/-- **A list of parts in sequence charges the first part's charges, then the rest's.** -/
theorem join_cons (c : PartCharges α) (cs : List (PartCharges α)) :
    join (c :: cs) = c.append (join cs) := by
  simp [join, append, maxOf, sumOf]

/-- **Diagonal charges in sequence** are the diagonal charges of the concatenated lists. -/
theorem join_map_diag {β : Type} (L : β → List α) :
    (l : List β) → join (l.map fun b => diag (L b)) = diag (l.flatMap L)
  | [] => rfl
  | b :: l => by
    rw [List.map_cons, join_cons, join_map_diag L l, List.flatMap_cons, diag_append_diag]

/-- **The charges of two parts in sequence, mapped**, are the mapped charges in sequence. -/
theorem map_append {β : Type} (f : α → β) (c₁ c₂ : PartCharges α) :
    (c₁.append c₂).map f = (c₁.map f).append (c₂.map f) := by
  simp [map, append]

/-- **Paired charges mapped** are the paired mapped values. -/
theorem map_pair {β : Type} (f : α → β) (x y : α) : (pair x y).map f = pair (f x) (f y) :=
  rfl

/-- **Parts in sequence, mapped**, are the mapped parts in sequence. -/
theorem map_join {β : Type} (f : α → β) (ps : List (PartCharges α)) :
    (join ps).map f = join (ps.map (map f)) := by
  simp [join, map, maxOf, sumOf, List.map_flatMap, List.flatMap_map]

/-- **The charges for the largest error of parts mapped** are the parts' charges mapped. -/
theorem maxOf_map {β : Type} (f : α → β) (ps : List (PartCharges α)) :
    maxOf (ps.map (map f)) = (maxOf ps).map f := by
  simp [map, maxOf, List.map_flatMap, List.flatMap_map]

/-- **The charges for the summed errors of parts mapped** are the parts' charges mapped. -/
theorem sumOf_map {β : Type} (f : α → β) (ps : List (PartCharges α)) :
    sumOf (ps.map (map f)) = (sumOf ps).map f := by
  simp [map, sumOf, List.map_flatMap, List.flatMap_map]

/-- **The domain's charges for the largest error of a concatenation of parts.** -/
@[simp] theorem maxOf_append (ps qs : List (PartCharges α)) :
    maxOf (ps ++ qs) = maxOf ps ++ maxOf qs :=
  List.flatMap_append

/-- **The domain's charges for the summed errors of a concatenation of parts.** -/
@[simp] theorem sumOf_append (ps qs : List (PartCharges α)) :
    sumOf (ps ++ qs) = sumOf ps ++ sumOf qs :=
  List.flatMap_append

/-- **Errors within charges each at most `δ` are each at most `δ`.** -/
theorem Bounds.le_of_forall {c : PartCharges ℝ≥0} {ι : Type} [Fintype ι] {e : ι → ℝ≥0}
    (h : c.Bounds e) {δ : ℝ≥0} (hδ : ∀ x ∈ c.maxList, x ≤ δ) (j : ι) : e j ≤ δ := by
  obtain ⟨x, hx, hj⟩ := h.max_le j
  exact hj.trans (hδ x hx)

/-- **Errors are within their sum charged once for the largest error and once for the sum.** -/
theorem bounds_pair_sum {ι : Type} [Fintype ι] (e : ι → ℝ≥0) :
    (pair (∑ j, e j) (∑ j, e j)).Bounds e :=
  bounds_pair (fun j => Finset.single_le_sum (f := e) (fun _ _ => by positivity)
    (Finset.mem_univ j))
    le_rfl

/-! ### One part's charges within another's -/

/-- **A part's charges within another's**: each of its two lists is a sublist of the other's. -/
def Sublist (c c' : PartCharges α) : Prop :=
  c.maxList.Sublist c'.maxList ∧ c.sumList.Sublist c'.sumList

/-- **A part's charges are within themselves.** -/
theorem Sublist.refl (c : PartCharges α) : c.Sublist c := ⟨.refl _, .refl _⟩

/-- **Diagonal charges of a sublist are within those of the list.** -/
theorem Sublist.diag {L L' : List α} (h : L.Sublist L') : (diag L).Sublist (diag L') := ⟨h, h⟩

/-- **The domain's charges of parts each within another part are within theirs**, for the largest
error. -/
theorem maxOf_sublist {ps ps' : List (PartCharges α)} (h : List.Forall₂ Sublist ps ps') :
    (maxOf ps).Sublist (maxOf ps') := by
  induction h with
  | nil => exact .slnil
  | cons hc _ ih =>
    simpa only [maxOf, List.flatMap_cons] using hc.1.append ih

/-- **The domain's charges of parts each within another part are within theirs**, for the summed
errors. -/
theorem sumOf_sublist {ps ps' : List (PartCharges α)} (h : List.Forall₂ Sublist ps ps') :
    (sumOf ps).Sublist (sumOf ps') := by
  induction h with
  | nil => exact .slnil
  | cons hc _ ih =>
    simpa only [sumOf, List.flatMap_cons] using hc.2.append ih

/-- **Parts in sequence, each within another part, are within those in sequence.** -/
theorem Sublist.join {ps ps' : List (PartCharges α)} (h : List.Forall₂ Sublist ps ps') :
    (join ps).Sublist (join ps') :=
  ⟨maxOf_sublist h, sumOf_sublist h⟩

/-- **Replacing one part by a part it is within** keeps the domain's charges within. -/
theorem forall₂_sublist_middle (ps qs : List (PartCharges α)) {c c' : PartCharges α}
    (h : c.Sublist c') : List.Forall₂ Sublist (ps ++ c :: qs) (ps ++ c' :: qs) :=
  List.rel_append (List.forall₂_same.2 fun x _ => Sublist.refl x)
    (.cons h (List.forall₂_same.2 fun x _ => Sublist.refl x))

end PartCharges

end GordieHowe.IOP
