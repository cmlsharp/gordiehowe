-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.Realizations.Derivation.Basic

/-!
# GordieHowe: the compiled definitions of `GordieHowe.Language.Realizations.Derivation.Mac`

The definitions of `GordieHowe.Language.Realizations.Derivation.Mac` that the certificate checkers run, and the
facts their bodies use, in the Mathlib-free library `GordieHoweNative`, which Lake compiles to
a shared library (`precompileModules`): native mode runs the checkers as compiled code. The
declarations keep their names. Their lemmas are in
`GordieHowe/Language/Realizations/Derivation/Mac.lean`, which imports this module.
-/

local notation "ℕ" => Nat

@[expose] public section

namespace GordieHowe.RealizedProgram

open Export

section

variable (ir : RealizedProgram)

/-- **Fact `k` reads `e` within `[0, 1]` in domain `d`.** -/
def bitsAtB (fs : List Fact) (k d : ℕ) (e : Expr) : Bool :=
  match fs[k]? with
  | some f => f.beq (.ivl d e 0 1)
  | none => false

/-- **The H predicate cited is the realization's**, of smaller rank. -/
def macHCiteB (ctx : DerivCtx) (self : ℕ) (real : MacRealization) (h : Option ℕ) : Bool :=
  match real.hPredicate, h with
  | none, none => true
  | some p, some q => p == q && decide (q < ir.predicates.length) && decide (ctx.rank q < self)
  | _, _ => false

/-- **`mac ts h ivs`** for predicate `pid` of body `body`, at rank `self`, by the tail: the
hosted tail cites its tail predicate `[q]` and the bits of `y` and of the blind `[iy, ib]`; the
two-tail cites its two tail predicates `[qx, qy]` and the bits of both operands and both blinds
`[ix, ibx, iy, ib]`; the modular tail cites its rows `[q]` and the bits of `y` `[iy]`. Citations
of another shape conclude nothing, and so does a link. -/
def macFact (primeNodes : ℕ → List String) (ctx : DerivCtx) (self pid : ℕ) (body : PredBody)
    (fs : List Fact) (ts : List ℕ) (h : Option ℕ) (ivs : List ℕ) : Option Fact :=
  match body with
  | .cross c =>
    match c.real with
    | .mac _ =>
      if ir.macHCiteB ctx self c.mac h then
        match c.mac.tail, ts, ivs with
        | .hosted t, [q], [iy, ib] =>
          if ir.macHostedCoreB pid c = true ∧
              ir.valueField t.blind = ir.domainField c.dy ∧ (ir.value t.blind).size = c.mac.width ∧
              q < ir.predicates.length ∧ ctx.rank q < self ∧ ir.macTailB pid c t q = true ∧
              bitsAtB fs iy c.dy c.y = true ∧ bitsAtB fs ib c.dy (.leaf t.blind) = true then
            some (.holds pid)
          else none
        | .twoTail t, [qx, qy], [ix, ibx, iy, ib] =>
          if ir.macTwoCoreB pid c = true ∧
              ir.valueField t.blindX = ir.domainField c.dx ∧
              (ir.value t.blindX).size = c.mac.width ∧
              ir.valueField t.blind = ir.domainField c.dy ∧ (ir.value t.blind).size = c.mac.width ∧
              qx < ir.predicates.length ∧ ctx.rank qx < self ∧ qy < ir.predicates.length ∧
              ctx.rank qy < self ∧ ir.sideTailB pid c.dx c.x t.blindX c.mac qx = true ∧
              ir.sideTailB pid c.dy c.y t.blind c.mac qy = true ∧
              bitsAtB fs ix c.dx c.x = true ∧ bitsAtB fs ibx c.dx (.leaf t.blindX) = true ∧
              bitsAtB fs iy c.dy c.y = true ∧ bitsAtB fs ib c.dy (.leaf t.blind) = true then
            some (.holds pid)
          else none
        | .modular t, [q], [iy] =>
          if ir.macModularCoreB pid c t = true ∧ q = t.rows ∧ q < ir.predicates.length ∧
              ctx.rank q < self ∧ bitsAtB fs iy c.dy c.y = true then
            some (.holds pid)
          else none
        | .hosted _, _, _ => none
        | .twoTail _, _, _ => none
        | .modular _, _, _ => none
      else none
    | .link _ => none
  | .equal _ _ _ _ => none
  | .mem _ _ _ _ => none
  | .mod _ _ _ _ _ => none

end

end GordieHowe.RealizedProgram
