-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Algebra.Field.Basic

@[expose] public section

/-!
# Native tree root linear rows

The verifier's `TreeRows::root_rhs`, `root_accumulate`, and
`frobenius_accumulate`, expressed without prover forms. The coefficient
vector supplied to a child includes expanded word parts; native H defers
some product parts and applies an equivalent linear map at accumulation.
A child form is
`Σ_j dual_j * phi⁻ᵏ(c[g,j])`, the identity used by the native
`StageCoefficients` implementation. The data below are the compiled tree's
coordinate maps, not claimed row answers.
-/

namespace GordieHowe.Folding.V2WalletWireRoot

variable {K : Type} [Field K]
variable {L κ g : ℕ}

/-- A sparse linear row before the root's random combination. -/
structure Row (K : Type) (L : ℕ) where
  rhs : K
  terms : List (Fin L × K)

/-- The root's weighted sparse coefficient at a coordinate. -/
def coeff (rows : List (Row K L)) (weights : List K) (i : Fin L) : K :=
  ((rows.zip weights).map fun (r, w) =>
    w * ((r.terms.filter (fun t => t.1 = i)).map Prod.snd).sum).sum

/-- The root's weighted right-hand side. -/
def target (rows : List (Row K L)) (weights : List K) : K :=
  ((rows.zip weights).map fun (r, w) => w * r.rhs).sum

/-- Refuse a shortened row or challenge vector before forming the native
root combination. -/
def combine (rows : List (Row K L)) (weights : List K) :
    Option (K × (Fin L → K)) :=
  if rows.length = weights.length then
    some (target rows weights, coeff rows weights)
  else none

theorem combine_lengths {rows : List (Row K L)} {weights : List K}
    {out : K × (Fin L → K)} (h : combine rows weights = some out) :
    rows.length = weights.length := by
  by_contra hn
  simp [combine, hn] at h

/-- A root child with compiled coordinate routing and stage basis. `at`
indexes its region before packing; `groupAt` indexes committed words.
`maskAt` indexes committed mask cells. -/
structure Child (K : Type) (L κ : ℕ) where
  degree : ℕ
  baseDegree : ℕ
  extensionDegree : ℕ
  characteristic : ℕ
  groups : ℕ
  coordAt : Fin groups → Fin degree → Option (Fin L)
  groupAt : Fin groups → Fin κ
  dual : Fin degree → K
  maskAt : ℕ → Option (Fin κ)
  gamma : List K
  gammaPhi : List K
  squaringChain : Bool
  sigma : ℕ → ℕ
  twist : ℕ → ℕ

/-- Native `phi⁻ᵏ`, with Frobenius exponent reduced modulo the extension
degree. The compiled child has `baseDegree * degree = extensionDegree`. -/
def inverseTwist (c : Child K L κ) (k : ℕ) (x : K) : K :=
  x ^ (c.characteristic ^
    ((c.extensionDegree - (c.baseDegree * k) % c.extensionDegree) %
      c.extensionDegree))

/-- The verifier-side child form of the fully expanded coefficient vector.
This is the value computed by `PackingStage::add_forms` and, after deferred
product parts are included, `StageCoefficients::add`. -/
def form (c : Child K L κ) (C : Fin L → K)
    (k : Fin c.degree) (g : Fin c.groups) : K :=
  ((List.finRange c.degree).map fun j =>
    c.dual j * inverseTwist c k.val ((c.coordAt g j).map C |>.getD 0)).sum

/-- Root measurements are the first linear right-hand sides; the last is
the weighted root target minus all their native Frobenius twists. -/
def twistedSum : List (Child K L κ) → List K → K
  | [], _ => 0
  | c :: cs, measurements =>
      ((List.finRange c.degree).map fun k =>
        (measurements[k.val]?.getD 0) ^
          (c.characteristic ^ (c.baseDegree * k.val))).sum +
        twistedSum cs (measurements.drop c.degree)

def rhs (T : K) (children : List (Child K L κ))
    (measurements : List K) : List K :=
  measurements ++ [T - twistedSum children measurements]

/-- Refuse missing or surplus root measurements before appending the last
right-hand side. -/
def checkedRhs (T : K) (children : List (Child K L κ))
    (measurements : List K) : Option (List K) :=
  if measurements.length = (children.map (·.degree)).sum then
    some (rhs T children measurements)
  else none

/-- A routed coefficient contributes to a committed coordinate. -/
def atCell (xs : List (Fin κ × K)) (j : Fin κ) : K :=
  ((xs.filter fun x => x.1 = j).map Prod.snd).sum

/-- One child's measurement and last-row coefficients, including its
subfield masks or squaring-chain mask cells. -/
def childCells (c : Child K L κ) (C : Fin L → K)
    (alpha : List K) (last : K) : List (Fin κ × K) := Id.run do
  let mut out := []
  for g in List.finRange c.groups do
    let value := (List.finRange c.degree).map (fun k =>
      (alpha[k.val]?.getD 0) * form c C k g)
    out := (c.groupAt g, value.sum) :: out
  for k in List.finRange c.degree do
    if c.squaringChain then
      if let some pos := c.maskAt (c.sigma k.val) then
        out := (pos, alpha[k.val]?.getD 0) :: out
      if let some pos := c.maskAt (c.twist k.val) then
        out := (pos, -last) :: out
    else
      for i in [:c.gamma.length] do
        if let some pos := c.maskAt (k.val * c.gamma.length + i) then
          let direct := (alpha[k.val]?.getD 0) * (c.gamma[i]?.getD 0)
          let lastPart := last * (c.gammaPhi[k.val * c.gamma.length + i]?.getD 0)
          out := (pos, direct - lastPart) :: out
  return out

/-- Native `root_accumulate`: child form rows, child masks, and the last
root row's own, prefix, and flat committed coordinates. -/
def accumulate (children : List (Child K L κ)) (C : Fin L → K)
    (lastCells : List (Fin κ × K)) (alpha : List K) (j : Fin κ) : K :=
  let last := alpha[(children.map (·.degree)).sum]?.getD 0
  let fromChildren := (children.zipIdx).flatMap fun (c, ci) =>
    childCells c C (alpha.drop ((children.take ci).map (·.degree)).sum) last
  atCell (fromChildren ++ lastCells.map (fun (i, v) => (i, last * v))) j

/-- Native `frobenius_accumulate`: two rows for the committed response
cells and each ordered squaring relation. -/
def frobeniusCells (response square : Fin κ)
    (relations : List (Fin κ × Fin κ)) (delta : List K)
    (a0 a1 : K) : List (Fin κ × K) :=
  [(response, a0), (square, a1)] ++
    ((relations.zip delta).flatMap fun ((x, y), d) =>
      [(x, a0 * d), (y, a1 * d * d)])

def frobeniusRhs (response : K) : List K :=
  [response, response * response]

/-- The native evaluation test treats the committed vector as witness rows
of width `w`; the final row is zero padded. This projects a full committed
coefficient vector to the `Fin g → Fin w` accumulator used by the opening. -/
def rowCoefficient (w nw : ℕ) (C : Fin nw → K)
    (i : Fin g) (j : Fin w) : K :=
  if h : i.val * w + j.val < nw then C ⟨i.val * w + j.val, h⟩ else 0

theorem rowCoefficient_padding (w nw : ℕ) (C : Fin nw → K)
    (i : Fin g) (j : Fin w) (h : nw ≤ i.val * w + j.val) :
    rowCoefficient w nw C i j = 0 := by
  simp [rowCoefficient, Nat.not_lt.mpr h]

theorem frobeniusRhs_length (response : K) :
    (frobeniusRhs response).length = 2 := by simp [frobeniusRhs]

end GordieHowe.Folding.V2WalletWireRoot
