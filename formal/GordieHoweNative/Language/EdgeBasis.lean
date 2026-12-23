-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.ProofSystem.GKR.Codes
public import GordieHoweNative.Language.Export

/-!
# GordieHowe: the check of an exported stage basis

A packing edge `F_{p^m} <d F_{p^(m d)}` of a program's plan carries the basis `β` of its stage and
the trace-dual basis `δ` as the compiler's stage computed them (`lib/gordiehowe/compiler/stage.h`,
`PackingStage`), as codes of the field (`GKR.Fold.CodeArith`). `edgeBasisOkB` checks, in the code
arithmetic alone, that they are a stage basis of the edge:

* `β` and `δ` have `d` elements;
* every element is fixed by `x ↦ x^(p^(m d))`, so it lies in `F_{p^(m d)}`;
* `Tr_{F_{p^(m d)}/F_{p^m}}(δ_i β_j)` is the code of `1` when `i = j` and the code of `0` otherwise.

The trace is `Σ_{k<d} φ^k(δ_i) φ^k(β_j)` with `φ = x ↦ x^(p^m)`, a ring homomorphism, so each
element's Frobenius orbit is computed once (`orbit`). The Mathlib side
(`GordieHowe/ProofSystem/Program/EdgeBasis.lean`) reads the check through a homomorphism of the
code arithmetic into the field and builds the edge's stage basis from it.

This module is in the Mathlib-free library `GordieHoweNative`, so native mode runs the check as
compiled code. The kernel evaluates the same definitions: each recursion is structural, and the
arithmetic on naturals is the kernel's.
-/

local notation "ℕ" => Nat

@[expose] public section

namespace GordieHowe.EdgeBasis

open GKR.Fold RealizedProgram

/-- **`b^e` on codes** by square-and-multiply over `fuel` bits of `e`, accumulating into `acc`. -/
def powAux (ar : CodeArith) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _ => acc
  | fuel + 1, acc, b, e =>
    powAux ar fuel (cond (Nat.beq (e % 2) 1) (ar.mul acc b) acc) (ar.mul b b) (e / 2)

/-- **`x^e` on codes.** -/
def pow (ar : CodeArith) (x e : ℕ) : ℕ := powAux ar (Nat.log2 e + 1) 1 x e

/-- **`x ↦ x^(p^m)` on codes**: `m` powers by `p`. -/
def frob (ar : CodeArith) (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | m + 1, x => frob ar p m (pow ar x p)

/-- **The Frobenius orbit** `x, φ(x), …, φ^(k−1)(x)` with `φ = x ↦ x^(p^m)`, followed by
`φ^k(x)`. -/
def orbit (ar : CodeArith) (p m : ℕ) : ℕ → ℕ → List ℕ × ℕ
  | 0, x => ([], x)
  | k + 1, x =>
    let r := orbit ar p m k (frob ar p m x)
    (x :: r.1, r.2)

/-- **The sum of the products of two lists of codes**, pairwise. -/
def dot (ar : CodeArith) : List ℕ → List ℕ → ℕ
  | x :: xs, y :: ys => ar.add (ar.mul x y) (dot ar xs ys)
  | _, _ => 0

/-- **An orbit closes**: `φ^d(x) = x` for the orbit's first element `x`, so `x` lies in
`F_{p^(m d)}`. -/
def closesB (o : List ℕ × ℕ) : Bool := Nat.beq o.2 (o.1.headD 0)

/-- **The check of an exported stage basis** `β`, `δ` of the edge `F_{p^m} <d F_{p^(m d)}` in the
code arithmetic `ar` (see the module docstring): each orbit is computed once, entry `(i, j)` of the
duality is `Σ_k φ^k(δ_i) φ^k(β_j)`. -/
def edgeBasisOkB (ar : CodeArith) (p m d : ℕ) (β δ : List ℕ) : Bool :=
  let z := orbit ar p m d 0
  let oβ := β.map (orbit ar p m d)
  let oδ := δ.map (orbit ar p m d)
  Nat.beq β.length d && Nat.beq δ.length d && oβ.all closesB && oδ.all closesB &&
    (List.range d).all fun i => (List.range d).all fun j =>
      Nat.beq (dot ar (oδ.getD i z).1 (oβ.getD j z).1) (cond (Nat.beq i j) 1 0)

/-! ## The exported edges of a field -/

/-- **The exported stage bases of a field's edges**: for each edge, its child degree `m`, relative
degree `d`, mode, basis `β` and trace-dual basis `δ`, as codes. -/
abbrev EdgeBases := List (ℕ × ℕ × Export.PackingMode × List ℕ × List ℕ)

/-- **The exported bases of the edge** of child degree `m`, relative degree `d` and mode `mode`:
the first entry's. -/
def basesOf (B : EdgeBases) (m d : ℕ) (mode : Export.PackingMode) : Option (List ℕ × List ℕ) :=
  (B.find? fun e => Nat.beq e.1 m && Nat.beq e.2.1 d && e.2.2.1 == mode).map (·.2.2.2)

/-- **The powers `1, g, …, g^(k−1)`** of a code `g`. -/
def powers (ar : CodeArith) (g : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, x => x :: powers ar g k (ar.mul x g)

/-- **The masks of a mode are available** at child degree `m`: subfield masks over `F_{p^s0}` when
`s0 ∣ m`, squaring-chain masks over `F_{2^m}` in characteristic two. -/
def masksB (p s0 m : ℕ) : Export.PackingMode → Bool
  | .subfieldMasks => decide (s0 ∣ m)
  | .squaringChain => Nat.beq p 2

/-- **A bit edge's basis is the field's bit basis**: at a squaring-chain edge of child degree `1`
and relative degree `d`, `β` is the basis the field reads the bits of `F_{2^d}` in
(`bitBasis d = some b`), and no basis when the field reads no bits at degree `d`. Other edges have
no condition. -/
def bitOkB (bitBasis : ℕ → Option (List ℕ)) (m d : ℕ) (β : List ℕ) :
    Export.PackingMode → Bool
  | .subfieldMasks => true
  | .squaringChain =>
    if m = 1 then
      match bitBasis d with
      | some b => β == b
      | none => false
    else true

/-- **The check of an edge's exported bases**: a stage basis of the edge (`edgeBasisOkB`) and, at
a bit edge, the interpretation's bit basis (`bitOkB`). -/
def edgeOkB (ar : CodeArith) (p : ℕ) (bitBasis : ℕ → Option (List ℕ)) (m d : ℕ)
    (mode : Export.PackingMode) (β δ : List ℕ) : Bool :=
  edgeBasisOkB ar p m d β δ && bitOkB bitBasis m d β mode

/-- **Every exported edge of a field passes its check** (`edgeOkB`). -/
def edgeBasesB (ar : CodeArith) (p : ℕ) (bitBasis : ℕ → Option (List ℕ)) (B : EdgeBases) :
    Bool :=
  B.all fun e => edgeOkB ar p bitBasis e.1 e.2.1 e.2.2.1 e.2.2.2.1 e.2.2.2.2

/-- **The shape of an exported edge**: it has bases, `m d ∣ n`, and its mode's masks are
available (`masksB`). With every entry passing its check (`edgeBasesB`), the field realizes
exactly the edges of this shape. -/
def shapeB (p n s0 : ℕ) (B : EdgeBases) (m d : ℕ) (mode : Export.PackingMode) : Bool :=
  (basesOf B m d mode).isSome && decide (m * d ∣ n) && masksB p s0 m mode

end GordieHowe.EdgeBasis
