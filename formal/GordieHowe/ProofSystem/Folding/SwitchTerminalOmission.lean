-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchTerminal
public import GordieHowe.ProofSystem.PolyTest.Fold

@[expose] public section

/-!
# Restoring one omitted terminal opening row

The terminal switch discloses its child before sampling parent columns. At
each opened column the disclosed child fixes one linear equation in the
sixteen parent rows. The high-to-low pivot is chosen so its four MLE factors
are nonzero, even when a challenge coordinate is Boolean.
-/

namespace GordieHowe.Folding.SwitchTerminalOmission

open GordieHowe.PolyTest
open GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.ConstrainedSwitch
open GordieHowe.Folding.SwitchLink GordieHowe.Folding.SwitchChain
open scoped Classical

variable {K : Type} [Field K]

/-- The source index whose bit at position `3-l` is one exactly when
`r_l = 1`. `Nat.ofBits` numbers its input from low to high. -/
noncomputable def pivot (r : Fin 4 → K) : Fin 16 :=
  ⟨Nat.ofBits (fun bit : Fin 4 => decide (r (Fin.rev bit) = 1)),
    Nat.ofBits_lt_two_pow _⟩

theorem pivot_bit (r : Fin 4 → K) (l : Fin 4) :
    (pivot r).val.testBit (Fin.rev l).val = decide (r l = 1) := by
  change (Nat.ofBits (fun bit : Fin 4 => decide (r (Fin.rev bit) = 1))).testBit
    (Fin.rev l).val = decide (r l = 1)
  rw [Nat.testBit_ofBits]
  simp only [Fin.isLt, dite_true]
  exact congrArg (fun x : Fin 4 => decide (r x = 1)) (Fin.rev_rev l)

/-- Every factor selected by the pivot is nonzero over any field. -/
theorem pivot_factor_ne_zero (r : Fin 4 → K) (l : Fin 4) :
    (if (pivot r).val.testBit (Fin.rev l).val then r l else 1 - r l) ≠ 0 := by
  rw [pivot_bit]
  by_cases h : r l = 1
  · simp [h]
  · simp only [h, decide_false, Bool.false_eq_true, ↓reduceIte]
    intro heq
    exact h (sub_eq_zero.mp heq).symm

/-- The pivot's complete multilinear coefficient never vanishes. -/
theorem pivot_weight_ne_zero (r : Fin 4 → K) :
    Fold.eqWeight r (pivot r).val ≠ 0 := by
  unfold Fold.eqWeight
  apply (Finset.prod_ne_zero_iff).2
  intro l _
  exact pivot_factor_ne_zero r l

/-- Native high-to-low folding of all row bits. -/
def nativeFold : (ν : ℕ) → (Fin (2 ^ ν) → K) → (Fin ν → K) → K
  | 0, t, _ => t ⟨0, by decide⟩
  | ν + 1, t, r => nativeFold ν (Fold.fold (r 0) t) (Fin.tail r)

/-- The four native row folds are exactly the MLE weighted sum of all
sixteen original entries. -/
theorem nativeFold_eq_mle : ∀ (ν : ℕ) (t : Fin (2 ^ ν) → K)
    (r : Fin ν → K), nativeFold ν t r = Fold.mle t r := by
  intro ν
  induction ν with
  | zero =>
    intro t r
    simp [nativeFold, Fold.mle, Fold.eqWeight]
  | succ ν ih =>
    intro t r
    change nativeFold ν (Fold.fold (r 0) t) (Fin.tail r) = Fold.mle t r
    rw [ih, Fold.mle_fold]

theorem nativeFold_four (full : Fin 16 → K) (r : Fin 4 → K) :
    nativeFold 4 full r = ∑ i : Fin 16, Fold.eqWeight r i.val * full i := by
  change nativeFold 4 full r = Fold.mle full r
  exact nativeFold_eq_mle 4 full r

abbrev OtherRows := Fin 15 → K

/-- The fifteen values in the wire, in their original relative order. -/
noncomputable def erase (r : Fin 4 → K) (full : Fin 16 → K) : OtherRows (K := K) :=
  (pivot r).removeNth full

/-- Put one field value back into the omitted position. -/
noncomputable def insert (r : Fin 4 → K) (other : OtherRows (K := K)) (value : K) :
    Fin 16 → K :=
  (pivot r).insertNth value other

theorem erase_insert (r : Fin 4 → K) (other : OtherRows (K := K))
    (value : K) : erase r (insert r other value) = other :=
  Fin.removeNth_insertNth _ _ _

theorem insert_erase (r : Fin 4 → K) (full : Fin 16 → K)
    (value : K) :
    insert r (erase r full) value = Function.update full (pivot r) value :=
  Fin.insertNth_removeNth _ _ _

/-- The contribution of the fifteen transmitted rows. -/
noncomputable def knownSum (r : Fin 4 → K) (other : OtherRows (K := K)) : K :=
  ∑ i : Fin 15,
    Fold.eqWeight r ((pivot r).succAbove i).val * other i

/-- Restoring any candidate column separates its pivot coefficient from
the fifteen values sent in the packet. -/
theorem mle_insert (r : Fin 4 → K) (other : OtherRows (K := K))
    (value : K) :
    Fold.mle (insert r other value) r =
      Fold.eqWeight r (pivot r).val * value + knownSum r other := by
  unfold Fold.mle knownSum insert
  simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using
    (Fin.sum_univ_succAbove
      (fun m : Fin 16 => Fold.eqWeight r m.val *
        ((pivot r).insertNth (α := fun _ => K) value other) m) (pivot r))

/-- Unique field element forced by the disclosed child's evaluation. -/
noncomputable def missing (r : Fin 4 → K) (other : OtherRows (K := K)) (target : K) : K :=
  (target - knownSum r other) / Fold.eqWeight r (pivot r).val

noncomputable def restore (r : Fin 4 → K) (other : OtherRows (K := K))
    (target : K) : Fin 16 → K :=
  insert r other (missing r other target)

theorem restore_mle (r : Fin 4 → K) (other : OtherRows (K := K))
    (target : K) : Fold.mle (restore r other target) r = target := by
  rw [restore, mle_insert]
  unfold missing
  field_simp [pivot_weight_ne_zero r]
  ring

theorem restore_nativeFold (r : Fin 4 → K) (other : OtherRows (K := K))
    (target : K) : nativeFold 4 (restore r other target) r = target := by
  rw [nativeFold_eq_mle, restore_mle]

theorem unique_missing (r : Fin 4 → K) (other : OtherRows (K := K))
    (target value : K)
    (h : Fold.mle (insert r other value) r = target) :
    value = missing r other target := by
  rw [mle_insert] at h
  unfold missing
  apply (eq_div_iff (pivot_weight_ne_zero r)).2
  linear_combination h

theorem honest_restore (r : Fin 4 → K) (full : Fin 16 → K)
    (target : K) (h : Fold.mle full r = target) :
    restore r (erase r full) target = full := by
  have hvalue : full (pivot r) = missing r (erase r full) target := by
    apply unique_missing r (erase r full) target
    rw [insert_erase]
    simp only [Function.update_eq_self]
    exact h
  rw [restore, ← hvalue, insert_erase, Function.update_eq_self]

theorem unique_full (r : Fin 4 → K) (other : OtherRows (K := K))
    (target : K) (full : Fin 16 → K)
    (hwire : erase r full = other) (hcheck : Fold.mle full r = target) :
    full = restore r other target := by
  rw [← hwire, honest_restore r full target hcheck]

theorem restore_eq_iff (r : Fin 4 → K) (other : OtherRows (K := K))
    (target : K) (full : Fin 16 → K) :
    restore r other target = full ↔
      erase r full = other ∧ Fold.mle full r = target := by
  constructor
  · intro h
    rw [← h]
    exact ⟨erase_insert r other _, restore_mle r other target⟩
  · rintro ⟨hwire, hcheck⟩
    exact (unique_full r other target full hwire hcheck).symm

section OrderedWire

variable {B : Type}

/-- Serialize the fifteen field-codec values in the native row order,
omitting only `pivot r`. A codec value may itself be a fixed-width byte array. -/
noncomputable def encode15 (encode : K → B) (r : Fin 4 → K) (full : Fin 16 → K) : List B :=
  List.ofFn (fun i : Fin 15 => encode (full ((pivot r).succAbove i)))

theorem encode15_length (encode : K → B) (r : Fin 4 → K)
    (full : Fin 16 → K) : (encode15 encode r full).length = 15 := by
  simp [encode15]

theorem encode15_get? (encode : K → B) (r : Fin 4 → K)
    (full : Fin 16 → K) (i : Fin 15) :
    (encode15 encode r full)[i.val]? =
      some (encode (full ((pivot r).succAbove i))) := by
  simp only [encode15, List.getElem?_ofFn, i.isLt, dite_true]

/-- Read the ordered fifteen codec values after an exact-length check. -/
def decode15 (decode : B → K) (bytes : List B) (hlen : bytes.length = 15) :
    OtherRows (K := K) :=
  fun i => decode (bytes.get ⟨i.val, by simpa [hlen] using i.isLt⟩)

theorem decode15_encode15 (encode : K → B) (decode : B → K)
    (hcodec : ∀ x, decode (encode x) = x)
    (r : Fin 4 → K) (full : Fin 16 → K) :
    decode15 decode (encode15 encode r full) (encode15_length encode r full) =
      erase r full := by
  funext i
  change decode ((encode15 encode r full).get _) =
    full ((pivot r).succAbove i)
  rw [List.get_eq_getElem?]
  change decode (((encode15 encode r full)[i.val]?).get _) = _
  simpa only [encode15_get?, Option.get_some] using
    (hcodec (full ((pivot r).succAbove i)))

/-- For fixed challenges and disclosed child value, two accepted full
columns with identical ordered wire bytes are equal. -/
theorem unique_of_encoded15 (encode : K → B) (decode : B → K)
    (hcodec : ∀ x, decode (encode x) = x)
    (r : Fin 4 → K) (target : K) (full₁ full₂ : Fin 16 → K)
    (hwire : encode15 encode r full₁ = encode15 encode r full₂)
    (h₁ : Fold.mle full₁ r = target)
    (h₂ : Fold.mle full₂ r = target) : full₁ = full₂ := by
  have herase : erase r full₁ = erase r full₂ := by
    funext i
    have hget := congrArg (fun bytes : List B => bytes[i.val]?) hwire
    rw [encode15_get? encode r full₁ i, encode15_get? encode r full₂ i] at hget
    have hval : encode (full₁ ((pivot r).succAbove i)) =
        encode (full₂ ((pivot r).succAbove i)) := Option.some.inj hget
    change full₁ ((pivot r).succAbove i) = full₂ ((pivot r).succAbove i)
    calc
      full₁ ((pivot r).succAbove i) =
          decode (encode (full₁ ((pivot r).succAbove i))) := (hcodec _).symm
      _ = decode (encode (full₂ ((pivot r).succAbove i))) := by rw [hval]
      _ = full₂ ((pivot r).succAbove i) := hcodec _
  calc
    full₁ = restore r (erase r full₁) target :=
      unique_full r (erase r full₁) target full₁ rfl h₁
    _ = restore r (erase r full₂) target := by rw [herase]
    _ = full₂ := honest_restore r full₂ target h₂

end OrderedWire

/-- Re-encoding, hashing the leaf, and recomputing any parent root have
the exact same inputs after honest restoration. -/
theorem honest_outputs (r : Fin 4 → K) (full : Fin 16 → K)
    (target : K) (h : Fold.mle full r = target)
    {Row Root Hash : Type} (row : (Fin 16 → K) → Row)
    (root : Row → Root) (hash : Root → Hash) :
    row (restore r (erase r full) target) = row full ∧
      root (row (restore r (erase r full) target)) = root (row full) ∧
      hash (root (row (restore r (erase r full) target))) =
        hash (root (row full)) := by
  rw [honest_restore r full target h]
  exact ⟨rfl, rfl, rfl⟩

/-- A verifier that decodes fifteen values and tests the resulting complete
column checks exactly the baseline terminal row equation. -/
theorem decoded_baseline (r : Fin 4 → K)
    (other : OtherRows (K := K)) (target : K) :
    Fold.mle (restore r other target) r = target :=
  restore_mle r other target

/-- The decoded canonical columns satisfy precisely the column equations of
`SwitchTerminal.Accepts`. The binding premise identifies the canonical
column checked by the Merkle verifier with the strategy's parent opening. -/
theorem accepts_of_decoded {state : State K} (T : Strategy state)
    (weights : Fin state.num → K) (point : Fin 4 → K)
    (Q : AdaptiveSwitchProtocol.Query state.O.n)
    (wire : {j : Fin state.O.n // j ∈ Q.val} → OtherRows (K := K))
    (hclaim :
      childClaim state.O.nodes (T.step weights point Q).merged.weights
        (T.step weights point Q).merged.target (T.step weights point Q).roundMsg
        point (reassemble (T.step weights point Q).place state.O.nodes
          (T.disclose weights point)))
    (hbound : ∀ j : {j : Fin state.O.n // j ∈ Q.val},
      T.openParent weights point Q j =
        restore point (wire j)
          ((reassemble (T.step weights point Q).place state.O.nodes
            (T.disclose weights point)).eval (state.O.code.D j.val))) :
    Accepts T weights point Q := by
  constructor
  · exact hclaim
  · intro j
    rw [hbound j]
    exact restore_mle point (wire j) _

end GordieHowe.Folding.SwitchTerminalOmission
