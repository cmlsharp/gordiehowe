-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.FieldCodes
public import GordieHoweNative.Language.RealizedProgram.Check
public import GordieHoweNative.Language.RealizedProgram.LinkSites

/-!
# GordieHowe: the check of a program's links in the exponent

`RealizedProgram.linksB key`, the checker of every cross-field `equal` realized by the link in the
exponent (`CrossRealization.link`, design note F1 §6.2), at the field keys `key` of the field
identifiers (`FieldTable.interp.key`):

1. the program has at most one link;
2. the binary domain `H` (the `x` operand's) has characteristic `2` and degree `m ∈ {128, 256}`,
   its key the field `GF(2^m)`; the odd domain `A` (the `y` operand's) has odd characteristic;
3. the `y` operand's values `X_A` are Bit values of `A`, committed in phase `0` with no packing
   node, read only by predicates placed in `A`'s GKR circuits (no lookup, batch, bit view or table
   column);
4. the `x` operand's values `X_H`, the mask's bits `R_H` and the one-time pad `O` are Bit values of
   `H` whose type is enforced;
5. the mask `R` is a key pad of `A` of one Field cell, `R_H` is `padCopy R .canonicalBits` with
   `coords * bits` coordinates, `O` a key pad of `H` with `trees * qbits` coordinates; the three
   are owned by the link's predicate, and no predicate reads any of them;
6. the shape is `Link.shapeOf` of the shared bits and `A`'s field (C++ `link::shape_of`),
   `exact = false` only with one coordinate, the stride at least the mask's bits;
7. the order certificate: Pratt certificates of primes (`Link.prattOkB`) whose product is
   `2^m - 1`, and the generator's powers at `(2^m - 1) / f` differ from `1` in `H`'s code
   arithmetic (`Link.genOkB`);
8. the link circuit is a circuit of `H` whose entries are the link's `trees` trees.

The Prop form and the soundness lemmas (`linksB_iff`, the primality of the certified primes, the
generator's order) are in `GordieHowe/Language/RealizedProgram/Links.lean` and
`GordieHowe/Applications/FieldInterps/LinkOrder.lean`.
-/

@[expose] public section

namespace GordieHowe.RealizedProgram

namespace Link

/-! ## The shape (C++ `link::shape_of`) -/

/-- The rescalings of a rescaled link (C++ `link::kRescalings`): two trees. -/
def rescalings : Nat := 2

/-- The binary digits of `n`, with fuel `f` (structural, for the kernel). -/
def bitWidthF : Nat → Nat → Nat
  | 0, _ => 0
  | f + 1, n => if n = 0 then 0 else bitWidthF f (n / 2) + 1

/-- **The bit width of `n`** (C++ `WideUint::bit_width`): the number of its binary digits, `0` at
`0`. -/
def bitWidth (n : Nat) : Nat := bitWidthF n n

/-- **The least `q` with `n ≤ 2^q`**: `0` for `n ≤ 1`, the bit width of `n - 1` otherwise. -/
def ceilLog2 (n : Nat) : Nat := if n ≤ 1 then 0 else bitWidth (n - 1)

/-- **The shape of a link** (C++ `link::shape_of`) of `shared` bits between `GF(2^m)` and a field
of `coords` coordinates over `F_p`, serialized `stride` bits apart (`0`: the width of `p` rounded
up to bytes): `qbits` the least `q` with `2^q` at or above the data leaves, exact when
`2^qbits p < 2^m - 1`, one tree per coordinate when exact and `rescalings` trees otherwise. -/
def shapeOf (shared p coords m stride : Nat) : LinkShape :=
  let bits := bitWidth p
  let qbits := ceilLog2 (shared + bits)
  let exact := decide (2 ^ qbits * p < 2 ^ m - 1)
  { shared, bits, coords, trees := if exact then coords else rescalings, qbits, exact,
    groupBits := m, stride := if stride = 0 then 8 * ((bits + 7) / 8) else stride }

/-! ## Pratt certificates -/

/-- **The product of a list of naturals** (structural, for the kernel). -/
def prod : List Nat → Nat
  | [] => 1
  | a :: l => a * prod l

/-- `acc · b^e` modulo `m`, with fuel `f`, by squaring (least significant bit first). -/
def powModF : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc, _ => acc
  | f + 1, b, e, acc, m =>
    if e = 0 then acc else powModF f (b * b % m) (e / 2) (if e % 2 = 0 then acc else acc * b % m) m

/-- **`a^e` modulo `m`**, by squaring. -/
def powMod (a e m : Nat) : Nat := powModF e (a % m) e 1 m % m

/-- **A step of a Pratt certificate is valid** after the primes `earlier`: `2 ≤ p`,
`a^(p-1) ≡ 1 (mod p)`, the factors multiply to `p - 1`, each factor is `2` or an earlier prime, and
`a^((p-1)/f) ≢ 1 (mod p)` for each factor `f` (Lucas's test). -/
def stepOkB (s : PrattStep) (earlier : List Nat) : Bool :=
  decide (2 ≤ s.p) && powMod s.a (s.p - 1) s.p == 1 && prod s.factors == s.p - 1 &&
    s.factors.all fun f =>
      (f == 2 || earlier.contains f) && powMod s.a ((s.p - 1) / f) s.p != 1

/-- **A Pratt certificate is valid** after the primes `earlier`: each step valid after the earlier
primes and the primes of the steps before it. -/
def prattOkB : List Nat → List PrattStep → Bool
  | _, [] => true
  | ps, s :: ss => stepOkB s ps && prattOkB (s.p :: ps) ss

/-- **An order certificate is valid for `M`**: its Pratt certificate is valid, its factors multiply
to `M`, and each factor is `2` or the prime of a step. -/
def certOkB (oc : OrderCert) (M : Nat) : Bool :=
  prattOkB [] oc.primes && prod oc.factors == M &&
    oc.factors.all fun f => f == 2 || (oc.primes.map (·.p)).contains f

/-! ## The generator's order -/

/-- `acc · b^e` in the code arithmetic `ar`, with fuel `f`, by squaring. -/
def codePowF (ar : GKR.Fold.CodeArith) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | f + 1, b, e, acc =>
    if e = 0 then acc
    else codePowF ar f (ar.mul b b) (e / 2) (if e % 2 = 0 then acc else ar.mul acc b)

/-- **The code of `g^e`** in the code arithmetic `ar`. -/
def codePow (ar : GKR.Fold.CodeArith) (g e : Nat) : Nat := codePowF ar e g e 1

/-- **The code `c` is not the code of `1`, witnessed**: with `1 + 1 = 0` in the codes (`-1 = 1`),
`c + 1` has the inverse `(c + 1)^(M - 1)` (the field having `M + 1` elements). -/
def neOneB (ar : GKR.Fold.CodeArith) (M c : Nat) : Bool :=
  let c1 := ar.add c 1
  ar.mul c1 (codePow ar c1 (M - 1)) == 1

/-- **The generator `g` has order `M`**, as a check in the code arithmetic `ar`: `1 + 1 = 0`,
`g^M = 1`, and `g^(M / f) ≠ 1` (`neOneB`) for each factor `f`. -/
def genOkB (ar : GKR.Fold.CodeArith) (g M : Nat) (fs : List Nat) : Bool :=
  ar.add 1 1 == 0 && codePow ar g M == 1 && fs.all fun f => neOneB ar M (codePow ar g (M / f))

end Link

/-- **The degree of a binary field key**: `128` and `256` for `GF(2^128)` and `GF(2^256)`, `none`
for every other key. -/
def _root_.GordieHowe.FieldKey.binaryDegree? : FieldKey → Option Nat
  | .gf128 => some 128
  | .gf256 => some 256
  | _ => none

/-- Whether a kind is the canonical bits of key pad `u` (`padCopy u .canonicalBits`). -/
def Kind.isCanonicalBitsOf (u : Nat) : Kind → Bool
  | .padCopy v .canonicalBits => v == u
  | _ => false

/-- Whether a kind is a bit view of value `u`'s words. -/
def Kind.isBitsOf (u : Nat) : Kind → Bool
  | .bits w _ => w == u
  | _ => false

/-- **The value of a link operand's part**: `.leaf v` or `.reindex _ (.leaf v)`. -/
def Expr.linkLeaf? : Expr → Option Nat
  | .leaf v => some v
  | .reindex _ (.leaf v) => some v
  | _ => none

/-- Whether a circuit entry is the placed predicate `q`. -/
def CircuitEntry.isPredOf (q : Nat) : CircuitEntry → Bool
  | .pred p => p == q
  | _ => false

section

variable (ir : RealizedProgram)

/-- **The values of a concatenation of parts** (the `x` operand of a link): each part a leaf, a
reindexed leaf, or a shared expression that is one (`Expr.linkLeaf?`). -/
def linkLeaves? : Expr → Option (List Nat)
  | .concat a b =>
    match linkLeaves? a, linkLeaves? b with
    | some l, some r => some (l ++ r)
    | _, _ => none
  | .ref k => (ir.exprs.getD k default).linkLeaf?.map ([·])
  | e => e.linkLeaf?.map ([·])

/-- The field declaration of domain `d`. -/
def domainFieldDecl (d : Nat) : FieldDecl := ir.fields.getD (ir.domainField d) default

/-- **Predicate `q` may read a linked value of domain `a`**: it is no lookup, its target is a GKR
circuit `c` of `a` (`.gkr c`, no affine, quadratic or batch row) whose entries place it, and it is
no part of a batch. -/
def linkedReaderB (a q : Nat) : Bool :=
  !(ir.predicate q).body.isMem &&
    (match (ir.predicate q).body.target with
      | some (.gkr c) =>
        decide (c < ir.circuits.length) && (ir.circuit c).domain == a &&
          (ir.circuit c).entries.any (·.isPredOf q)
      | _ => false) &&
    !ir.batches.any (fun B => B.parts.contains q)

/-- **A Bit value of domain `d` whose type is enforced** (a packing node or a type predicate). -/
def enforcedBitB (d v : Nat) : Bool :=
  decide (v < ir.values.length) && (ir.value v).domain == d && (ir.value v).type == .bit &&
    (ir.value v).typeSource != .none

/-- **A linked value of domain `a`**: a Bit value of `a`, committed in phase `0`, with no packing
node, no bit view of it and no table reading it as a column. -/
def linkedValueB (a v : Nat) : Bool :=
  decide (v < ir.values.length) && (ir.value v).domain == a && (ir.value v).kind.isPriv &&
    (ir.value v).type == .bit && (ir.value v).phase == 0 && (ir.value v).node.isNone &&
    !ir.values.any (fun w => w.kind.isBitsOf v) &&
    !ir.tables.any (fun t => match t.rows with
      | .columns cols => cols.contains v
      | _ => false)

/-- **The values the link `(p, c, L)` owns**: the mask, its bits and the one-time pad. -/
def LinkRealization.owned (L : LinkRealization) : List Nat := [L.mask, L.maskBits, L.otp]

/-- **The readers of a link's values are allowed**: no predicate reads the mask, its bits or the
one-time pad, and every predicate but `p` reading a value of `ys` may read a linked value of
domain `a` (`linkedReaderB`). -/
def linkReadersB (p a : Nat) (L : LinkRealization) (ys : List Nat) : Bool :=
  (List.range ir.predicates.length).all fun q =>
    (ir.predNodesM (ir.predicate q).body).all fun v =>
      !(LinkRealization.owned L).contains v &&
        (q == p || !ys.contains v || ir.linkedReaderB a q)

/-- **The values of the link realization**: the mask a key pad of `a` of one Field cell, its bits
`padCopy R .canonicalBits` of `coords * bits` coordinates in `h`, the one-time pad a key pad of `h`
of `trees * qbits` coordinates; each owned by predicate `p`, the bits and the pad Bit values of `h`
whose type is enforced. -/
def linkValuesB (p h a : Nat) (L : LinkRealization) : Bool :=
  let R := ir.value L.mask
  let RH := ir.value L.maskBits
  let O := ir.value L.otp
  decide (L.mask < ir.values.length) && R.domain == a && R.kind.isKeyPad && R.type == .field &&
    R.size == 1 && R.node.isSome && R.role == .realization p &&
    ir.enforcedBitB h L.maskBits && RH.kind.isCanonicalBitsOf L.mask &&
    RH.size == L.shape.coords * L.shape.bits && RH.role == .realization p &&
    ir.enforcedBitB h L.otp && O.kind.isKeyPad && O.size == L.shape.trees * L.shape.qbits &&
    O.role == .realization p

/-- **The fields of a link**: `h`'s field of characteristic `2` and degree the shape's `m`, keyed
`GF(2^m)`; `a`'s of odd characteristic. -/
def linkFieldsB (key : Nat → FieldKey) (h a : Nat) (sh : LinkShape) : Bool :=
  (ir.domainFieldDecl h).characteristic == 2 && (ir.domainFieldDecl h).degree == sh.groupBits &&
    (key (ir.domainField h)).binaryDegree? == some sh.groupBits &&
    (ir.domainFieldDecl a).characteristic % 2 == 1

/-- **The shape of a link** is `Link.shapeOf` of its shared bits and `a`'s field: exact only with
one coordinate when rescaled, the stride at least the mask's bits. -/
def linkShapeB (a : Nat) (sh : LinkShape) : Bool :=
  Link.shapeOf sh.shared (ir.domainFieldDecl a).characteristic (ir.domainFieldDecl a).degree
      sh.groupBits sh.stride == sh &&
    (sh.exact || sh.coords == 1) && decide (sh.bits ≤ sh.stride)

/-- **The link circuit**: a circuit of `h` whose entries are the link's trees, in order. -/
def linkCircuitB (p h : Nat) (L : LinkRealization) : Bool :=
  decide (L.circuit < ir.circuits.length) && (ir.circuit L.circuit).domain == h &&
    (ir.circuit L.circuit).entries ==
      (List.range L.shape.trees).map fun t => .realization (.linkTree p t)

/-- **The generator's order** `2^m - 1` in `h`'s code arithmetic, and its certificate. -/
def linkOrderB (key : Nat → FieldKey) (h : Nat) (L : LinkRealization) : Bool :=
  Link.certOkB L.orderCert (2 ^ L.shape.groupBits - 1) &&
    Link.genOkB (key (ir.domainField h)).code L.generator (2 ^ L.shape.groupBits - 1)
      L.orderCert.factors

/-- **The check of link `(p, c, L)`** (module docstring, items 2–8), the program-wide scan of the
readers last. -/
def linkSiteB (key : Nat → FieldKey) (p : Nat) (c : CrossPred) (L : LinkRealization) : Bool :=
  match ir.linkLeaves? c.x, c.y.plainLeaves? with
  | some xs, some ys =>
    c.kind.width == 1 && ir.linkFieldsB key c.dx c.dy L.shape && ir.linkShapeB c.dy L.shape &&
      ir.linkValuesB p c.dx c.dy L && ys.all (ir.linkedValueB c.dy) &&
      (ys.map fun v => (ir.value v).size).sum == L.shape.shared &&
      xs.all (ir.enforcedBitB c.dx) && ir.linkOrderB key c.dx L && ir.linkCircuitB p c.dx L &&
      ir.linkReadersB p c.dy L ys
  | _, _ => false

/-- **The check of the program's links** (module docstring): at most one, each passing
`linkSiteB`. -/
def linksB (key : Nat → FieldKey) : Bool :=
  decide (ir.linkSites.length ≤ 1) && ir.linkSites.all fun s => ir.linkSiteB key s.1 s.2.1 s.2.2

end

end GordieHowe.RealizedProgram
