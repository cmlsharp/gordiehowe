-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.EdgeBasis

/-!
# GordieHowe: the subfield nodes of a field, by degree

A packing tree's node is a subfield `F_{p^k}` of the field `F_{p^n}`, named as the compiler names
it (`nodeName`, mirroring `node_name` in `lib/gordiehowe/compiler/plan_export.h`): the field's own
name for `k = n`, `bit` for `GF(2)`, `GF(2^k)` or `GF(p^k)` otherwise. `nodeDegN` reads a name's
degree back, for any `k ∣ n`, so a field's nodes are never listed by hand.

In characteristic two the bits of a node's value are its coordinates in the basis of
`SubfieldInfo` (`lib/gordiehowe/subfield.h`), mirrored by `basisN`: at every degree `k`, the
designated `16` included, the powers `1, g_k, …, g_k^(k−1)` of `g_k = x^((2^n − 1) / (2^k − 1))`
(`generatorN`), computed in the field's code arithmetic. A decoder (`decoderOf`) reads a value's
coordinates from its code; its check (`decoderOkB`) is that it reads the basis's `i`-th element as
the `i`-th unit vector.

This module is in the Mathlib-free library `GordieHoweNative`, so native mode runs the
computations compiled; the kernel evaluates the same definitions (structural recursions, the
kernel's arithmetic on naturals).
-/

local notation "ℕ" => Nat

@[expose] public section

namespace GordieHowe.Subfields


/-! ## Node names -/

/-- The decimal digit `d < 10`, as a string. -/
def digit : ℕ → String
  | 0 => "0" | 1 => "1" | 2 => "2" | 3 => "3" | 4 => "4"
  | 5 => "5" | 6 => "6" | 7 => "7" | 8 => "8" | _ => "9"

/-- The decimal digits of `k` before `acc`, at most `fuel` of them. -/
def decimalAux (k : ℕ) : ℕ → String → String
  | 0, acc => acc
  | fuel + 1, acc =>
    if k < 10 then digit k ++ acc else decimalAux (k / 10) fuel (digit (k % 10) ++ acc)

/-- **The decimal rendering of `k`** (`toString k`, by a structural recursion the kernel
evaluates: the core rendering's body is not exposed to modules). -/
def decimal (k : ℕ) : String := decimalAux k (k + 1) ""

/-- **The name of the node of degree `k`** below the field (mirrors `node_name`,
`lib/gordiehowe/compiler/plan_export.h`, for `k` below the field's degree): `bit` for `GF(2)`,
`GF(2^k)` in characteristic two, `GF(p^k)` otherwise. -/
def nodeName (p k : ℕ) : String :=
  if Nat.beq p 2 then (if Nat.beq k 1 then "bit" else "GF(2^" ++ decimal k ++ ")")
  else "GF(p^" ++ decimal k ++ ")"

/-- **The degree of the node named `s`** in a field of characteristic `p`, degree `n` and name
`name`: `n` for the field's own name, `k` for the name of a degree `k ∣ n`, `k < n`
(`nodeName`); no degree for any other name. -/
def nodeDegN (p n : ℕ) (name s : String) : Option ℕ :=
  if s == name then some n
  else (List.range n).find? fun k => !Nat.beq k 0 && Nat.beq (n % k) 0 && s == nodeName p k

/-! ## The basis of a binary subfield (`SubfieldInfo`) -/

/-- **The generator `g_k = x^((2^n − 1) / (2^k − 1))` of `GF(2^k)`** in a field of degree `n`
over `GF(2)`, on codes (`x` is the code `2`; `SubfieldInfo::generator`). -/
def generatorN (ar : GKR.Fold.CodeArith) (n k : ℕ) : ℕ :=
  EdgeBasis.pow ar 2 ((2 ^ n - 1) / (2 ^ k - 1))

/-! ## The decoder of a basis -/

/-- **A row added to a reduced system** of pairs (vector, combination): the pair is reduced by
the rows at their leading bits; when the vector is nonzero, its leading bit is cleared from the
other rows and the pair joins them. -/
def addRow (rows : List (ℕ × ℕ)) (v c : ℕ) : List (ℕ × ℕ) :=
  let r := rows.foldl (fun (a : ℕ × ℕ) (x : ℕ × ℕ) =>
    cond (a.1.testBit x.1.log2) (a.1 ^^^ x.1, a.2 ^^^ x.2) a) (v, c)
  if Nat.beq r.1 0 then rows
  else r :: rows.map fun x => cond (x.1.testBit r.1.log2) (x.1 ^^^ r.1, x.2 ^^^ r.2) x

/-- **The decoder of a basis** `β`: its elements with the unit vectors `2^i` as combinations,
reduced (`addRow`). -/
def decoderOf (β : List ℕ) : List (ℕ × ℕ) :=
  (β.zipIdx.foldl fun rows x => addRow rows x.1 (2 ^ x.2)) []

/-- **The coordinates a decoder reads from a code**: the combinations of the rows whose leading
bit the code has, summed (as `SubfieldInfo::bits` sums its decoder rows at the pivot bits). -/
def decodeN : List (ℕ × ℕ) → ℕ → ℕ
  | [], _ => 0
  | r :: rs, x => cond (x.testBit r.1.log2) r.2 0 ^^^ decodeN rs x

/-- **A basis's decoder reads its elements as the unit vectors**: element `i` as `2^i`. -/
def decoderOkB (β : List ℕ) : Bool :=
  β.zipIdx.all fun x => Nat.beq (decodeN (decoderOf β) x.1) (2 ^ x.2)

/-! ## The bits of a value in a binary subfield -/

/-- **The basis of `GF(2^k)` in a field of degree `n` over `GF(2)`**, for `0 < k ≤ 64` dividing
`n` (mirrors `SubfieldInfo(k).basis`, `SubfieldInfo::power_basis`): the powers `1, g_k, …,
g_k^(k−1)` of `generatorN`, when they are `k` codes below `2^n` that their decoder reads
(`decoderOkB`); none otherwise. -/
def basisN (ar : GKR.Fold.CodeArith) (n k : ℕ) : Option (List ℕ) :=
  if Nat.blt 0 k && Nat.ble k 64 && Nat.beq (n % k) 0 then
    let b := EdgeBasis.powers ar (generatorN ar n k) k 1
    if Nat.beq b.length k && b.all (fun x => Nat.blt x (2 ^ n)) && decoderOkB b then some b
    else none
  else none

/-- **Bit `j` of the value of code `x` in `GF(2^k)`**: its coordinate `j` in the basis `basisN`,
read by the basis's decoder (`decodeN`, as `SubfieldInfo::bits` reads it); no bits without a
basis. -/
def bitN (ar : GKR.Fold.CodeArith) (n k x j : ℕ) : Bool :=
  match basisN ar n k with
  | some b => (decodeN (decoderOf b) x).testBit j
  | none => false

/-! ## Their facts -/

/-- **A decoder is linear**: it reads an exclusive or as the exclusive or of the readings. -/
theorem decodeN_xor : ∀ (rows : List (ℕ × ℕ)) (x y : ℕ),
    decodeN rows (x ^^^ y) = decodeN rows x ^^^ decodeN rows y
  | [], _, _ => by simp only [decodeN, Nat.xor_self]
  | r :: rs, x, y => by
    simp only [decodeN, Nat.testBit_xor, decodeN_xor rs x y]
    cases x.testBit r.1.log2 <;> cases y.testBit r.1.log2 <;>
      simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Bool.cond_true,
        Bool.cond_false, Nat.zero_xor]
    all_goals
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_xor]
      cases r.2.testBit i <;> cases (decodeN rs x).testBit i <;> cases (decodeN rs y).testBit i <;>
        rfl

/-- **The bits are linear**: bit `j` of an exclusive or is the exclusive or of the bits. -/
theorem bitN_xor (ar : GKR.Fold.CodeArith) (n k x y j : ℕ) :
    bitN ar n k (x ^^^ y) j = (bitN ar n k x j ^^ bitN ar n k y j) := by
  unfold bitN
  split
  · rw [decodeN_xor, Nat.testBit_xor]
  · rfl

/-- **A basis has `k` codes below `2^n` that its decoder reads as the unit vectors.** -/
theorem basisN_spec {ar : GKR.Fold.CodeArith} {n k : ℕ} {b : List ℕ} (h : basisN ar n k = some b) :
    b.length = k ∧ ∀ (i : ℕ) (hi : i < b.length),
      b[i] < 2 ^ n ∧ decodeN (decoderOf b) b[i] = 2 ^ i := by
  unfold basisN at h
  split at h
  · generalize EdgeBasis.powers ar (generatorN ar n k) k 1 = c at h
    dsimp only at h
    split at h
    · rename_i hc
      simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true, Nat.beq_eq, List.all_eq_true, Nat.blt_eq] at hc
      obtain ⟨⟨hl, hlt⟩, hd⟩ := hc
      refine ⟨hl, fun i hi => ⟨hlt _ (List.getElem_mem hi), ?_⟩⟩
      have := List.all_eq_true.1 hd (c[i], i)
        (List.mem_zipIdx_iff_getElem?.2 (List.getElem?_eq_getElem hi))
      simpa using this
    · cases h
  · cases h

/-- **A basis is the powers of the generator.** -/
theorem basisN_eq {ar : GKR.Fold.CodeArith} {n k : ℕ} {b : List ℕ} (h : basisN ar n k = some b) :
    b = EdgeBasis.powers ar (generatorN ar n k) k 1 := by
  unfold basisN at h
  split at h
  · dsimp only at h
    split at h
    · exact (Option.some.inj h).symm
    · cases h
  · cases h

/-- **The bits of a basis's `i`-th code are the unit vector `i`.** -/
theorem bitN_basis {ar : GKR.Fold.CodeArith} {n k : ℕ} {b : List ℕ} (h : basisN ar n k = some b)
    (i : ℕ) (hi : i < b.length) (j : ℕ) : bitN ar n k b[i] j = decide (i = j) := by
  unfold bitN
  rw [h]
  simp only [(basisN_spec h).2 i hi |>.2, Nat.testBit_two_pow]

end GordieHowe.Subfields
