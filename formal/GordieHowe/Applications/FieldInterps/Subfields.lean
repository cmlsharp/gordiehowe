-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.FieldModel
public import GordieHoweNative.Language.Subfields
public import GordieHowe.Foundations.Algebra.FiniteFieldStages

/-!
# GordieHowe: the subfield nodes of a field interpretation

Every field interpretation has the same nodes, fixed by the field alone: the node named `s` is
the subfield `F_{p^k}` (the fixed field of `x ↦ x^(p^k)`) for the degree `k` the compiler gives
that name (`Subfields.nodeDegN`, mirroring `node_name`), the whole field for any other name
(`subfieldNode`). A binary field reads the bits of a node's value in the node's basis
(`binaryCoord`): at the designated subfield `GF(2^16)` by the reading each binary field gives, at
any other degree `k` in the basis of `SubfieldInfo`, the powers of `g_k = x^((2^n − 1) / (2^k − 1))`
(`Subfields.bitN`, `Subfields.basisN`).

## Main results

* `subfieldNode_eq`, `mem_subfieldNode_iff`: a node with a degree is its subfield;
* `subfieldNode_name`: the node of the field's own name is the whole field;
* `mem_fixedField_two_one_iff`: the subfield `GF(2)` is `{0, 1}`;
* `binaryCoord_bitsAdditive`: the bit coordinates of a binary field are additive, from its
  integer reading's exclusive or and the designated reading's additivity;
* `binaryCoord_basis`: the bits of a code of a node's basis are the unit vector.
-/

@[expose] public section

namespace GordieHowe.RealizedProgram

open RelativePacking

/-! ## The nodes -/

section Nodes

variable (K : Type) [Field K] (p : ℕ) [ExpChar K p] (n : ℕ) (name : String)

/-- **The node named `s`** of a field `K` of characteristic `p`, degree `n` and name `name`: the
subfield `F_{p^k}`, the fixed field of `x ↦ x^(p^k)`, for the degree `k` of the name
(`Subfields.nodeDegN`); the whole field for a name of no degree. -/
def subfieldNode (s : String) : AddSubgroup K :=
  match Subfields.nodeDegN p n name s with
  | some k => (fixedField K p k).toSubring.toAddSubgroup
  | none => ⊤

/-- Membership in a node is decidable (one exponentiation, `decidableMemFixedField`). -/
instance subfieldNodeDec [DecidableEq K] (s : String) : DecidablePred (· ∈ subfieldNode K p n name s) :=
  fun x => by
    unfold subfieldNode
    split
    · exact decidableMemFixedField (p := p) x
    · exact isTrue (AddSubgroup.mem_top x)

variable {K p n name}

/-- **A node with a degree is its subfield.** -/
theorem mem_subfieldNode_iff {s : String} {k : ℕ} (h : Subfields.nodeDegN p n name s = some k)
    {x : K} : x ∈ subfieldNode K p n name s ↔ x ∈ fixedField K p k := by
  rw [subfieldNode, h]
  rfl

/-- **A node with a degree is its subfield**, as sets. -/
theorem subfieldNode_eq {s : String} {k : ℕ} (h : Subfields.nodeDegN p n name s = some k) :
    ((subfieldNode K p n name s : AddSubgroup K) : Set K) = fixedField K p k :=
  Set.ext fun _ => mem_subfieldNode_iff h

/-- The field's own name has the field's degree. -/
theorem nodeDegN_self : Subfields.nodeDegN p n name name = some n := by
  simp [Subfields.nodeDegN]

/-- **The node of the field's own name is the whole field.** -/
theorem subfieldNode_name [Fintype K] (hcard : Fintype.card K = p ^ n) :
    subfieldNode K p n name name = ⊤ := by
  ext x
  rw [mem_subfieldNode_iff nodeDegN_self, RelativePacking.fixedField_eq_top hcard]
  simp

end Nodes

/-- **The bits' node is `{0, 1}`** in any field: the fixed field of `x ↦ x^2`. -/
theorem mem_fixedField_two_one_iff {K : Type} [Field K] [Fintype K] [CharP K 2] {x : K} :
    x ∈ fixedField K 2 1 ↔ x = 0 ∨ x = 1 := by
  rw [mem_fixedField_iff_pow, pow_one]
  constructor
  · intro h
    exact eq_zero_or_one_of_sq_eq_self h
  · rintro (rfl | rfl) <;> simp

/-! ## The bit coordinates of a binary field -/

section Binary

variable {K : Type}

/-- **Bit `j` of a binary field's element at a node** (`SubfieldInfo::bits`): at the designated
subfield `GF(2^16)` the field's designated reading `packed`, at a node of any other degree `k`
its coordinate in the basis of `GF(2^k)` (`Subfields.bitN`, on the integer reading `toNat`); no
bits at a name of no degree. -/
def binaryCoord (ar : GKR.Fold.CodeArith) (n : ℕ) (name : String) (toNat : K → ℕ)
    (packed : K → ℕ → Bool) (s : String) (x : K) (j : ℕ) : Bool :=
  match Subfields.nodeDegN 2 n name s with
  | some k => if k = 16 then packed x j else Subfields.bitN ar n k (toNat x) j
  | none => false

variable {ar : GKR.Fold.CodeArith} {n : ℕ} {name : String} {toNat : K → ℕ} {packed : K → ℕ → Bool}

/-- At a node of degree `16`, the bits are the designated reading. -/
theorem binaryCoord_of_eq_16 {s : String} (h : Subfields.nodeDegN 2 n name s = some 16) (x : K)
    (j : ℕ) : binaryCoord ar n name toNat packed s x j = packed x j := by
  simp only [binaryCoord, h, if_true]

/-- At a node of degree `k ≠ 16`, the bits are the coordinates in the basis of `GF(2^k)`. -/
theorem binaryCoord_of_ne_16 {s : String} {k : ℕ} (h : Subfields.nodeDegN 2 n name s = some k)
    (hk : k ≠ 16) (x : K) (j : ℕ) :
    binaryCoord ar n name toNat packed s x j = Subfields.bitN ar n k (toNat x) j := by
  simp only [binaryCoord, h, if_neg hk]

/-- **The bit coordinates of a binary field are additive**: its integer reading adds as exclusive
or (`hadd`, the decoder is linear, `Subfields.bitN_xor`) and its designated reading is additive
(`hpacked`). -/
theorem binaryCoord_bitsAdditive (F : FieldInterp) [CharP F.K 2]
    {ar : GKR.Fold.CodeArith} {n : ℕ} {packed : F.K → ℕ → Bool}
    (hc : F.coord = binaryCoord ar n F.spec.name F.toNat packed)
    (hadd : ∀ x y, F.toNat (x + y) = F.toNat x ^^^ F.toNat y)
    (hpacked : ∀ j x y, F.ofBool (packed (x + y) j) = F.ofBool (packed x j) + F.ofBool (packed y j)) :
    F.BitsAdditive := fun s j x y => by
  rw [hc]
  unfold binaryCoord
  split
  · split
    · exact hpacked j x y
    · rw [hadd, Subfields.bitN_xor]
      cases Subfields.bitN ar n _ (F.toNat x) j <;> cases Subfields.bitN ar n _ (F.toNat y) j <;>
        simp [FieldInterp.ofBool, CharTwo.add_self_eq_zero]
  · simp [FieldInterp.ofBool]

/-- **The bits of a code of a node's basis are the unit vector**: at a node of degree `k ≠ 16`
whose basis is `b` (`Subfields.basisN`), the decoding of code `i` (read back by the integer
reading below `2^n`, `hdec`) has bit `j` exactly when `i = j`. -/
theorem binaryCoord_basis (F : FieldInterp) {ar : GKR.Fold.CodeArith} {n : ℕ}
    {packed : F.K → ℕ → Bool} (hc : F.coord = binaryCoord ar n F.spec.name F.toNat packed)
    (hdec : ∀ b, F.toNat (F.decode b) = b % 2 ^ n) {s : String} {k : ℕ}
    (hs : Subfields.nodeDegN 2 n F.spec.name s = some k) (hk : k ≠ 16) {b : List ℕ}
    (hb : Subfields.basisN ar n k = some b) (i : ℕ) (hi : i < b.length) (j : ℕ) :
    F.coord s (F.decode b[i]) j = decide (i = j) := by
  rw [hc, binaryCoord_of_ne_16 hs hk, hdec, Nat.mod_eq_of_lt ((Subfields.basisN_spec hb).2 i hi).1,
    Subfields.bitN_basis hb i hi]

end Binary

end GordieHowe.RealizedProgram
