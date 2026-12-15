-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.RealizedProgram

/-!
# GordieHowe: the links of a program

The cross-field `equal`s of a program realized by the link in the exponent
(`CrossRealization.link`), in predicate order (`RealizedProgram.linkSites`). Their check is
`RealizedProgram.linksB` (`GordieHoweNative/Language/RealizedProgram/Links.lean`).
-/

@[expose] public section

namespace GordieHowe.RealizedProgram

/-- **The values of a concatenation of leaves** (the `y` operand of a link): `none` at anything
else. -/
def Expr.plainLeaves? : Expr → Option (List Nat)
  | .leaf v => some [v]
  | .concat a b =>
    match a.plainLeaves?, b.plainLeaves? with
    | some l, some r => some (l ++ r)
    | _, _ => none
  | _ => none

section

variable (ir : RealizedProgram)

/-- **The links of the program**: predicate `p`, its cross predicate and its link realization, for
each predicate whose body is a cross-field `equal` realized by the link, in predicate order. -/
def linkSitesFrom : Nat → List Predicate → List (Nat × CrossPred × LinkRealization)
  | _, [] => []
  | p, q :: qs =>
    match q.body with
    | .cross c =>
      match c.real with
      | .link L => (p, c, L) :: linkSitesFrom (p + 1) qs
      | .mac _ => linkSitesFrom (p + 1) qs
    | _ => linkSitesFrom (p + 1) qs

/-- **The links of the program** (`linkSitesFrom` from predicate `0`). -/
def linkSites : List (Nat × CrossPred × LinkRealization) := linkSitesFrom 0 ir.predicates

/-- **The link site of predicate `p`**: its cross predicate and link realization when `p` is a
predicate of the program whose body is a cross-field `equal` realized by the link. -/
def linkSiteOf? (p : Nat) : Option (CrossPred × LinkRealization) :=
  if p < ir.predicates.length then
    match (ir.predicate p).body with
    | .cross c =>
      match c.real with
      | .link L => some (c, L)
      | .mac _ => none
    | _ => none
  else none

/-- **Value `v` is a key pad of a link with domain `d`**: a key pad of `d` owned by a predicate
realized by the link (`linkSiteOf?`), as the link's mask or one-time pad. -/
def linkKeyPadB (d v : Nat) : Bool :=
  (ir.value v).domain == d && (ir.value v).kind.isKeyPad &&
    match (ir.value v).role with
    | .realization p =>
      match ir.linkSiteOf? p with
      | some (_, L) => L.mask == v || L.otp == v
      | none => false
    | _ => false

/-- **Value `v` is a value of the `y` operand of a link whose `y` domain is `d`** (`X_A`). -/
def linkedOperandB (d v : Nat) : Bool :=
  ir.linkSites.any fun s =>
    s.2.1.dy == d && match s.2.1.y.plainLeaves? with
      | some ys => ys.contains v
      | none => false

/-- **Value `v`'s type is enforced by the link of predicate `q`** (`X_A`, design note F1 §6.2
items 3–4): `q` is realized by the link, its operands have width `1`, `v` is a value of its `y`
operand, and `y`'s domain has `v`'s field. The source relation's cross-field `equal` of bits then
makes `v` a Bit value. -/
def linkTypeB (v q : Nat) : Bool :=
  match ir.linkSiteOf? q with
  | some (c, _) =>
    c.kind.width == 1 && decide (ir.domainField c.dy = ir.valueField v) &&
      match c.y.plainLeaves? with
      | some ys => ys.contains v
      | none => false
  | none => false

/-- **Value `v`'s type is enforced by a link** (`linkTypeB` at its type predicate). -/
def linkTypedB (v : Nat) : Bool :=
  match (ir.value v).typeSource with
  | .pred q => ir.linkTypeB v q
  | _ => false

/-- **Block `b` reads value `v`**: a public, committed, pad, view or linked block of `v`. -/
def _root_.GordieHowe.RealizedProgram.InputBlock.readsValueB (v : Nat) : InputBlock → Bool
  | .pub u _ _ | .committed u _ _ | .pad u _ _ | .view u _ _ | .linked u _ _ => u == v
  | _ => false

/-- **Exactly one block of the program's circuits reads value `v`** (`InputBlock.readsValueB`). -/
def soleBlockB (v : Nat) : Bool :=
  (ir.circuits.flatMap (·.inputs)).countP (·.readsValueB v) == 1

/-- **The link pads of predicate `p` may sit in circuit `c` of domain `d`**: `p` is realized by
the link, `d` its `x` operand's domain (`H`), and `c` is not the link circuit. -/
def linkPadsOkB (d c p : Nat) : Bool :=
  match ir.linkSiteOf? p with
  | some (x, L) => x.dx == d && L.circuit != c
  | none => false

/-- **The shared bits of predicate `p` may sit in circuit `c` of domain `d`, `n` inputs**: `p` is
realized by the link, `d` its `x` operand's domain (`H`), `c` the link circuit, and `n` the
shape's shared bits. -/
def linkSharedOkB (d c p n : Nat) : Bool :=
  match ir.linkSiteOf? p with
  | some (x, L) => x.dx == d && L.circuit == c && n == L.shape.shared
  | none => false

/-- **Tree `t` of the link circuit of predicate `p`**: `p` is realized by the link and `t` is one
of its shape's trees. -/
def linkTreeOkB (p t : Nat) : Bool :=
  match ir.linkSiteOf? p with
  | some (_, L) => decide (t < L.shape.trees)
  | none => false

end

end GordieHowe.RealizedProgram
