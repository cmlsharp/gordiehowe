-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Data
public import GordieHoweNative.Language.Export
public import GordieHoweNative.Language.DescriptionFormat
public import GordieHoweNative.Language.RealizedProgram.NatTrie
public import GordieHoweNative.Language.ProofForms

/-!
# GordieHowe: the compiled definitions of `GordieHowe.Language.RealizedProgram`

The definitions of `GordieHowe.Language.RealizedProgram` that the certificate checkers run, and the
facts their bodies use, in the Mathlib-free library `GordieHoweNative`, which Lake compiles to
a shared library (`precompileModules`): native mode runs the checkers as compiled code. The
declarations keep their names. Their lemmas are in
`GordieHowe/Language/RealizedProgram.lean`, which imports this module.
-/

@[expose] public section

namespace GordieHowe.RealizedProgram

open Export

/-- **A field of the program**: a domain's field, or a MAC field no domain commits. `name` is the
`FieldSpec.name` of the plan and of the registry (`Export.fieldRegistry`). -/
structure FieldDecl where
  /-- The field's name. -/
  name : String
  /-- The characteristic. -/
  characteristic : Nat
  /-- The degree over the prime field. -/
  degree : Nat
  deriving Repr, DecidableEq, Inhabited

/-- **A domain of the program**: its name, its field (an identifier in
`RealizedProgram.fields`), and the forms of its proof: the GKR form of its circuits, the
commitment form of its packing stages and the kind of its opening test. The terminal of each of
its batches is the batch's (`Batch.terminal`). -/
structure DomainDecl where
  /-- The domain's name (a label). -/
  name : String
  /-- The domain's field. -/
  field : Nat
  /-- The GKR form of the domain's circuits. -/
  gkr : GkrForm
  /-- The commitment form of the domain's packing stages. -/
  commitment : StageCommitment
  /-- The kind of the domain's opening test. -/
  opening : OpeningKind
  deriving Repr, DecidableEq

/-- **A space of field elements**: the whole field, or the packing-tree node named `name` (a
declared subfield, or `bit`, the prime subfield `GF(2)` of a binary field). Challenges are drawn
uniformly from a space, and pads are uniform in one. -/
inductive Space where
  /-- The whole field. -/
  | full
  /-- The packing-tree node `name`. -/
  | node (name : String)
  deriving Repr, DecidableEq, Inhabited

/-- **A Logic builder** (`circuits/logic/logic.h`) on words of `w` bits along the last axis, bit `0`
the least significant: `lt`, `leq`, `eq` on two word arguments; `any`, `all` on one argument, over
the last axis. -/
inductive LogicOp where
  /-- `a < b`. -/
  | lt
  /-- `a ≤ b`. -/
  | leq
  /-- `a = b`. -/
  | eq
  /-- Some bit is set. -/
  | any
  /-- Every bit is set. -/
  | all
  deriving Repr, DecidableEq, Inhabited

namespace IndexMap

/-- **The number of entries** of an index map. -/
def size (m : IndexMap) : Nat := (m.map (·.2.2)).sum

/-- **Entry `i`** of an index map: `start + step · (i − o)` of the run with `o ≤ i < o + count`, `o`
the earlier runs' counts (`0` past the end). -/
def entry : IndexMap → Nat → Nat
  | [], _ => 0
  | (s, d, c) :: rest, i => if i < c then ((s : Int) + d * i).toNat else entry rest (i - c)

/-- **The entries** of an index map, in order. -/
def toList (m : IndexMap) : List Nat :=
  m.flatMap fun r => (List.range r.2.2).map fun t : Nat => ((r.1 : Int) + r.2.1 * t).toNat

/-- **Every entry is a natural below `n`**: each run's first and last entries (the entries of a run
lie between them) are in `[0, n)`. -/
def inRange (m : IndexMap) (n : Nat) : Bool :=
  m.all fun r => r.2.2 == 0 ||
    (0 ≤ (r.1 : Int) + r.2.1 * (r.2.2 - 1 : Nat) && r.1 < n &&
      (r.1 : Int) + r.2.1 * (r.2.2 - 1 : Nat) < n)

end IndexMap

/-- **An expression** over the values of one field: a vector of field elements.

* `leaf v`: the coordinates of value `v`;
* `add`, `sub`, `mul`: coordinatewise, on vectors of one length;
* `scale c e`: the constant or public multiple `c · e`;
* `reindex idx e`: coordinate `j` is coordinate `idx[j]` of `e` (slices, rotations, index maps,
  reshapes and broadcasting);
* `concat e e'`: the coordinates of `e`, then those of `e'`;
* `linear rows e`: the linear map with sparse rows `rows[j] = [(column, coefficient), …]`;
* `prod n e`: the product along the last axis of length `n` (coordinate `j` is
  `Π_{t < n} e[j n + t]`);
* `mux b t e`: `b · t + (1 − b) · e`, for `b` a `Bit` expression;
* `apply op e`: the named operator `op` along the last axis of `e`, batched over the leading axes;
* `ref k`: shared expression `k` (`RealizedProgram.exprs`);
* `logic op w args`: the Logic builder `op` on words of `w` bits (`LogicOp`). -/
inductive Expr where
  /-- The coordinates of value `v`. -/
  | leaf (v : Nat)
  /-- The sum. -/
  | add (e e' : Expr)
  /-- The difference. -/
  | sub (e e' : Expr)
  /-- A constant or public multiple. -/
  | scale (c : Coef) (e : Expr)
  /-- The coordinatewise product. -/
  | mul (e e' : Expr)
  /-- A view by an index map. -/
  | reindex (idx : IndexMap) (e : Expr)
  /-- The concatenation. -/
  | concat (e e' : Expr)
  /-- A linear map with constant or public coefficients, by sparse rows. -/
  | linear (rows : List (List (Nat × Coef))) (e : Expr)
  /-- The product along the last axis of length `n`. -/
  | prod (n : Nat) (e : Expr)
  /-- The multiplexer `b · t + (1 − b) · e`. -/
  | mux (b t e : Expr)
  /-- A named operator along the last axis. -/
  | apply (op : NamedOp) (e : Expr)
  /-- Shared expression `k`. -/
  | ref (k : Nat)
  /-- A Logic builder on words of `w` bits. -/
  | logic (op : LogicOp) (w : Nat) (args : List Expr)
  deriving Repr, Inhabited

mutual

/-- **Structural equality of expressions**, a `Bool` function (`Expr` has no derived decidable
equality: it is a nested inductive; the decidable equality of `Expr` is decided by it). -/
def Expr.beq : Expr → Expr → Bool
  | .leaf v, .leaf v' => v == v'
  | .add a b, .add a' b' => a.beq a' && b.beq b'
  | .sub a b, .sub a' b' => a.beq a' && b.beq b'
  | .scale c a, .scale c' a' => decide (c = c') && a.beq a'
  | .mul a b, .mul a' b' => a.beq a' && b.beq b'
  | .reindex idx a, .reindex idx' a' => decide (idx = idx') && a.beq a'
  | .concat a b, .concat a' b' => a.beq a' && b.beq b'
  | .linear rows a, .linear rows' a' => decide (rows = rows') && a.beq a'
  | .prod n a, .prod n' a' => n == n' && a.beq a'
  | .mux b t a, .mux b' t' a' => b.beq b' && t.beq t' && a.beq a'
  | .apply op a, .apply op' a' => decide (op = op') && a.beq a'
  | .ref k, .ref k' => k == k'
  | .logic op w args, .logic op' w' args' =>
      decide (op = op') && w == w' && Expr.beqList args args'
  | _, _ => false

/-- Structural equality of lists of expressions. -/
def Expr.beqList : List Expr → List Expr → Bool
  | [], [] => true
  | e :: es, e' :: es' => e.beq e' && Expr.beqList es es'
  | _, _ => false

end

mutual

/-- **Structurally equal expressions are equal.** -/
theorem Expr.eq_of_beq : ∀ {e e' : Expr}, e.beq e' = true → e = e'
  | .leaf _, e', h => by
    cases e' <;> first | exact absurd h Bool.false_ne_true | skip
    simp only [Expr.beq, beq_iff_eq] at h
    rw [h]
  | .add _ _, e', h => by
    cases e' <;> first | exact absurd h Bool.false_ne_true | skip
    simp only [Expr.beq, Bool.and_eq_true] at h
    rw [Expr.eq_of_beq h.1, Expr.eq_of_beq h.2]
  | .sub _ _, e', h => by
    cases e' <;> first | exact absurd h Bool.false_ne_true | skip
    simp only [Expr.beq, Bool.and_eq_true] at h
    rw [Expr.eq_of_beq h.1, Expr.eq_of_beq h.2]
  | .mul _ _, e', h => by
    cases e' <;> first | exact absurd h Bool.false_ne_true | skip
    simp only [Expr.beq, Bool.and_eq_true] at h
    rw [Expr.eq_of_beq h.1, Expr.eq_of_beq h.2]
  | .concat _ _, e', h => by
    cases e' <;> first | exact absurd h Bool.false_ne_true | skip
    simp only [Expr.beq, Bool.and_eq_true] at h
    rw [Expr.eq_of_beq h.1, Expr.eq_of_beq h.2]
  | .scale _ _, e', h => by
    cases e' <;> first | exact absurd h Bool.false_ne_true | skip
    simp only [Expr.beq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, Expr.eq_of_beq h.2]
  | .reindex _ _, e', h => by
    cases e' <;> first | exact absurd h Bool.false_ne_true | skip
    simp only [Expr.beq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, Expr.eq_of_beq h.2]
  | .linear _ _, e', h => by
    cases e' <;> first | exact absurd h Bool.false_ne_true | skip
    simp only [Expr.beq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, Expr.eq_of_beq h.2]
  | .apply _ _, e', h => by
    cases e' <;> first | exact absurd h Bool.false_ne_true | skip
    simp only [Expr.beq, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [h.1, Expr.eq_of_beq h.2]
  | .prod _ _, e', h => by
    cases e' <;> first | exact absurd h Bool.false_ne_true | skip
    simp only [Expr.beq, Bool.and_eq_true, beq_iff_eq] at h
    rw [h.1, Expr.eq_of_beq h.2]
  | .mux _ _ _, e', h => by
    cases e' <;> first | exact absurd h Bool.false_ne_true | skip
    simp only [Expr.beq, Bool.and_eq_true] at h
    rw [Expr.eq_of_beq h.1.1, Expr.eq_of_beq h.1.2, Expr.eq_of_beq h.2]
  | .ref _, e', h => by
    cases e' <;> first | exact absurd h Bool.false_ne_true | skip
    simp only [Expr.beq, beq_iff_eq] at h
    rw [h]
  | .logic _ _ _, e', h => by
    cases e' <;> first | exact absurd h Bool.false_ne_true | skip
    simp only [Expr.beq, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    rw [h.1.1, h.1.2, Expr.eq_of_beqList h.2]

/-- **Structurally equal lists of expressions are equal.** -/
theorem Expr.eq_of_beqList : ∀ {es es' : List Expr}, Expr.beqList es es' = true → es = es'
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
    simp only [Expr.beqList, Bool.and_eq_true] at h
    rw [Expr.eq_of_beq h.1, Expr.eq_of_beqList h.2]
  | [], _ :: _, h | _ :: _, [], h => absurd h Bool.false_ne_true

end

mutual

/-- **Every expression is structurally equal to itself.** -/
theorem Expr.beq_self : ∀ e : Expr, e.beq e = true
  | .leaf _ => by simp [Expr.beq]
  | .add a b => by simp [Expr.beq, Expr.beq_self a, Expr.beq_self b]
  | .sub a b => by simp [Expr.beq, Expr.beq_self a, Expr.beq_self b]
  | .scale _ a => by simp [Expr.beq, Expr.beq_self a]
  | .mul a b => by simp [Expr.beq, Expr.beq_self a, Expr.beq_self b]
  | .reindex _ a => by simp [Expr.beq, Expr.beq_self a]
  | .concat a b => by simp [Expr.beq, Expr.beq_self a, Expr.beq_self b]
  | .linear _ a => by simp [Expr.beq, Expr.beq_self a]
  | .prod _ a => by simp [Expr.beq, Expr.beq_self a]
  | .mux b t a => by simp [Expr.beq, Expr.beq_self b, Expr.beq_self t, Expr.beq_self a]
  | .apply _ a => by simp [Expr.beq, Expr.beq_self a]
  | .ref _ => by simp [Expr.beq]
  | .logic _ _ args => by simp [Expr.beq, Expr.beqList_self args]

/-- **Every list of expressions is structurally equal to itself.** -/
theorem Expr.beqList_self : ∀ es : List Expr, Expr.beqList es es = true
  | [] => rfl
  | e :: es => by simp [Expr.beqList, Expr.beq_self e, Expr.beqList_self es]

end

/-- **Decidable equality of expressions**, by structural equality (`Expr.beq`). -/
instance : DecidableEq Expr := fun a b =>
  decidable_of_iff (a.beq b = true) ⟨Expr.eq_of_beq, fun h => h ▸ Expr.beq_self a⟩

/-- **A value type**. -/
inductive VType where
  /-- `0` or `1`. -/
  | bit
  /-- An element of the subfield named `E`. -/
  | sub (E : String)
  /-- Any element. -/
  | field
  deriving Repr, DecidableEq, Inhabited

/-- **How a public value is given**: a statement member, an opaque named function of statement
members and messages `args` (hash-to-field, decoding; it never reads a challenge), or an expression
over statement members, constants and challenges (a challenge-dependent public value, evaluated by
both parties). -/
inductive PubDef where
  /-- A statement member. -/
  | input
  /-- An opaque named function of the values `args`. -/
  | opaque (name : String) (args : List Nat)
  /-- An expression. -/
  | expr (e : Expr)
  deriving Repr, Inhabited

/-- **A pad-copy map**: `polynomialBits`, the pad's coefficient bits in the binary field's
polynomial basis (a MAC's blind); `modularBits`, a bit of the pad in the polynomial basis plus
twice a coordinate of the range pad after it (a modular MAC tail's cells); `canonicalBits`, the
canonical integers of a key pad's coordinates over `F_p`, in bits (a link's mask bits, their width
and stride the link's shape). -/
inductive PadCopyMap where
  /-- The pad's coefficient bits in the polynomial basis. -/
  | polynomialBits
  /-- A polynomial-basis bit of the pad plus twice a coordinate of the range pad after it. -/
  | modularBits
  /-- The bits of the canonical integers of a key pad's coordinates over `F_p`. -/
  | canonicalBits
  deriving Repr, DecidableEq, Inhabited

/-- **The kind of a value**: committed in phase `0` (`priv`), public, a constant (its coordinates in
the C++ encoding), the challenge `c` (an identifier in `RealizedProgram.challenges`), late (sent masked in
its phase), a bit view (`bits w sel`: the canonical bits of the committed `Sub(E)` words `sel` of
value `w`, `deg E` bits per word, bit `j` the coefficient of the subfield's basis element `j`;
`Domain::bits`), a pad copy (`padCopy v map`: the image of late value `v`'s pad, or of key pad `v`,
under the named map, committed in phase `0`; `polynomialBits`, the pad's coefficient bits in the binary field's
polynomial basis, the MAC's blind), a message (`message v`: the masked message `v + pad(v)` of late
value `v`, public in its phase), or a value bound to its digits (`bound e`: a source value the range
lowering bound to its digits, with no cell; the source program `Π_P` commits it in phase `0`, and
the realized program reads it as the expression `e` over the digits), or the public value of a
range message (`rangeMessage r`: the masked coordinates of range message `r`, naturals below its
`half + 1`, public in its phase), or a key pad (`keyPad`: a committed value of phase `0` drawn
uniformly by the prover, masking no message, owned by a realization: a link's mask and one-time
pad). -/
inductive Kind where
  /-- A committed value of phase `0`. -/
  | priv
  /-- A public value. -/
  | pub (d : PubDef)
  /-- A constant. -/
  | constant (entries : List Nat)
  /-- The challenge `c`. -/
  | challenge (c : Nat)
  /-- A late value. -/
  | late
  /-- The bit view of the words `sel` of value `w`. -/
  | bits (w : Nat) (sel : IndexMap)
  /-- The image of late value `v`'s pad under the map `map`. -/
  | padCopy (v : Nat) (map : PadCopyMap)
  /-- The masked message of late value `v`. -/
  | message (v : Nat)
  /-- A source value bound to its digits, read as `e` in the realized program. -/
  | bound (e : Expr)
  /-- The public value of range message `r`. -/
  | rangeMessage (r : Nat)
  /-- A key pad. -/
  | keyPad
  deriving Repr, Inhabited

/-- Whether a kind is `late`. -/
def Kind.isLate : Kind → Bool
  | .late => true
  | _ => false

/-- **Whether a kind may lie in a field no domain commits**: a challenge, a public expression, a
late value or a message (the odd–odd MAC's key, chunk powers, tag and the tag's message). -/
def Kind.allowsField : Kind → Bool
  | .challenge _ => true
  | .pub (.expr _) => true
  | .late => true
  | .message _ => true
  | _ => false

/-- Whether a kind is the public value of range message `m`. -/
def Kind.isRangeMessageOf (m : Nat) : Kind → Bool
  | .rangeMessage r => r == m
  | _ => false

/-- Whether a kind is `bound`. -/
def Kind.isBound : Kind → Bool
  | .bound _ => true
  | _ => false

/-- **Where a value's type is enforced** (`RealizedProgram.TypeSources`): by its packing-tree node, or by
the realized program's predicate `p`. -/
inductive TypeSource where
  /-- Stored at a packing-tree node of that subfield. -/
  | node
  /-- Enforced by predicate `p`. -/
  | pred (p : Nat)
  /-- No source (a public value, or a `Field` value). -/
  | none
  deriving Repr, DecidableEq, Inhabited

/-- **How a late value is realized**: masked by a pad uniform over `padSpace` (the whole field or a
node of its domain's packing tree, which the locality part of the program's check confirms), sent as
`x + P`; or committed in a Ligero commitment of its own phase `k` (reserved: no exporter writes
it). -/
inductive LateRealization where
  /-- A pad over `padSpace`. -/
  | pad (padSpace : Space)
  /-- A commitment of phase `k`. -/
  | commitment (k : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- **What a late value or a predicate reads from the run and the pads**: the challenge `c`, the
late value `v` (as message minus pad), the pad of late value `v`, range message `r` (its message, a
public coefficient fixed in the message's phase), or the pad of range message `r`. -/
inductive Read where
  /-- The challenge `c`. -/
  | chal (c : Nat)
  /-- The late value `v`. -/
  | late (v : Nat)
  /-- The pad of late value `v`. -/
  | pad (v : Nat)
  /-- The message of range message `r`. -/
  | range (r : Nat)
  /-- The pad of range message `r`. -/
  | rangePad (r : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- **What a value of kind `k` reads from the run by itself**, at value `v`: a challenge its
challenge, a late value itself (`v`), a message its late value, a range message's public value
its range message; every other kind nothing (the values a public expression or a bit view reads
are read through them). -/
def Kind.ownReads : Kind → Nat → List Read
  | .challenge c, _ => [.chal c]
  | .late, v => [.late v]
  | .message u, _ => [.late u]
  | .rangeMessage r, _ => [.range r]
  | _, _ => []

@[simp] theorem Kind.ownReads_challenge (c v : Nat) : (Kind.challenge c).ownReads v = [.chal c] :=
  rfl

@[simp] theorem Kind.ownReads_late (v : Nat) : Kind.late.ownReads v = [.late v] := rfl

@[simp] theorem Kind.ownReads_message (u v : Nat) : (Kind.message u).ownReads v = [.late u] :=
  rfl

@[simp] theorem Kind.ownReads_rangeMessage (r v : Nat) :
    (Kind.rangeMessage r).ownReads v = [.range r] :=
  rfl

/-- **No kind reads a pad by itself**: `Kind.ownReads` holds no pad of a late value. -/
theorem Kind.pad_not_mem_ownReads (k : Kind) (v u : Nat) : Read.pad u ∉ k.ownReads v := by
  cases k <;> simp [Kind.ownReads]

/-- **No kind reads a range message's pad by itself**: `Kind.ownReads` holds no range pad. -/
theorem Kind.rangePad_not_mem_ownReads (k : Kind) (v r : Nat) :
    Read.rangePad r ∉ k.ownReads v := by
  cases k <;> simp [Kind.ownReads]

/-- **The position of a committed value in its domain's packing tree**: the node. -/
structure NodeRef where
  /-- The node's name. -/
  name : String
  deriving Repr, DecidableEq, Inhabited

/-- **The role of a value**: a value of the source program, or a value the compiler introduced to
realize predicate `owner` (a range request's digits and the table groups' histograms: the `in`; the
domain's `alpha`: the first member of its first table group). The source program `Π_P` is the values
and predicates of role `source`. -/
inductive ValueRole where
  /-- A value of the source program. -/
  | source
  /-- A value realizing predicate `owner`. -/
  | realization (owner : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- **A value node**. For a late value, `reads` lists the challenges and pads its honest computation
reads (never its own pad) and `realization` its realization; for a challenge-dependent public
expression, `degree` lists its degree in each challenge, as `(challenge, degree)`. A value of a
field that no domain commits (the odd–odd MAC's key powers, tag and message) names that field in
`field`, and `domain` is then not read (`RealizedProgram.valueField`); validity admits such a
value only of a kind `Kind.allowsField` allows (`RealizedProgram.FieldOk`). -/
structure Value where
  /-- The C++ node name. -/
  name : String
  /-- The domain (an identifier in `RealizedProgram.domains`; not read when `field` is set). -/
  domain : Nat
  /-- The shape. -/
  shape : List Nat
  /-- The kind. -/
  kind : Kind
  /-- The type. -/
  type : VType
  /-- The phase. -/
  phase : Nat := 0
  /-- The packing-tree node of a committed value. -/
  node : Option NodeRef := none
  /-- Where the type is enforced. -/
  typeSource : TypeSource := .none
  /-- What the honest computation of a late value reads. -/
  reads : List Read := []
  /-- The realization of a late value. -/
  realization : LateRealization := .pad .full
  /-- The degree in each challenge of a public expression. -/
  degree : List (Nat × Nat) := []
  /-- **The statement bound** `N` of a bounded public value (`v := stmt(N)`): the statements are
  the assignments with every coordinate of the value in `[0, N − 1]` (`RealizedProgram.StmtBounded`); the
  verifier rejects any other before the transcript starts. -/
  bound : Option Nat := none
  /-- The role. -/
  role : ValueRole
  /-- The field (in `RealizedProgram.fields`) of a value that no domain holds. -/
  field : Option Nat := none
  deriving Repr, Inhabited

/-- The number of coordinates of a value. -/
def Value.size (x : Value) : Nat := x.shape.prod

/-- The pad space of a value (the whole field for a value that is not pad-realized). -/
def Value.padSpace (x : Value) : Space :=
  match x.realization with
  | .pad s => s
  | .commitment _ => .full

/-- **The target of a field `equal`**: affine rows, the quadratic test, the
batch `id` (an identifier in `RealizedProgram.batches`), the GKR circuit `circuit` (in
`RealizedProgram.circuits`), or the realization predicate `pred`: an `equal` whose sides are this
predicate's sides with each convolution read through its spectral realization
(`RealizedProgram.SpectralConv`, compiler/conv.h). -/
inductive Target where
  /-- Affine rows of the linear test. -/
  | affine
  /-- The quadratic test. -/
  | quadratic
  /-- The batch `id`. -/
  | batch (id : Nat)
  /-- The GKR circuit `circuit`. -/
  | gkr (circuit : Nat)
  /-- The field equation of predicate `pred`, the sides' convolutions read through their
  spectral realizations. -/
  | realized (pred : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- **The set of an `in` predicate**: the range `[0, n)`, the rows of lookup table `t`, or the
entries of an expression `e'` (the set of the paper's `in(e, e')`, `def:o-preds`). -/
inductive InSet where
  /-- The range `[0, n)`. -/
  | range (n : Nat)
  /-- The rows of table `t`. -/
  | table (t : Nat)
  /-- The entries of expression `e'`. -/
  | expr (e' : Expr)
  deriving Repr, DecidableEq, Inhabited

/-- **The kind of a lookup realization** (`RealizationKind`, `lib/gordiehowe/core.h`): a direct
lookup, a scaled or shifted needle, the needle's digits, two digit sets (`e` and `e + (T^k − n)`),
or the complement. -/
inductive LookupKind where
  /-- A direct lookup. -/
  | direct
  /-- A scaled needle; the realization states no scale. -/
  | scaled
  /-- A shifted needle; the realization states no shift. -/
  | shifted
  /-- The digits. -/
  | digits
  /-- Two digit sets. -/
  | twoSided
  /-- The complement. -/
  | complement
  deriving Repr, DecidableEq, Inhabited

/-- **A lookup realization of an `in` predicate**: lookups of `digits` digits in base `base` into
group `group` of table `table`, of kind `kind`; the digits committed as the values `digitValues`
(one per position, `range.<r>.d<j>`) and the second digit set as the values `second`
(`range.<r>.h<j>`, two-sided); the needles, the expressions looked up in the table in order
(`direct`: the value; `scaled`, `shifted`: a needle whose scale or shift the realization does not
state; `complement`: `(n − 1) − v`; `digits`: the digits; `twoSided`: the digits, then those of `(n − 1) − v`). -/
structure LookupRealization where
  /-- The table. -/
  table : Nat
  /-- The group of the first needle. -/
  group : Nat
  /-- The kind. -/
  kind : LookupKind
  /-- The digit count `k`. -/
  digits : Nat
  /-- The base `T`. -/
  base : Nat
  /-- The digit values. -/
  digitValues : List Nat := []
  /-- The second digit set. -/
  second : List Nat := []
  /-- The needles. -/
  needles : List Expr
  deriving Repr, Inhabited

/-- **The realization of an `in` predicate**: lookups (`LookupRealization`), or implied by interval
propagation, `v ∈ [lo, hi]` (no lookup). -/
inductive InRealization where
  /-- Lookups into a table group. -/
  | lookup (r : LookupRealization)
  /-- Implied by the intervals. -/
  | implied (lo hi : Int)
  deriving Repr, Inhabited

/-- **The form of a `mod_q` realization** (`lib/gordiehowe/compiler/mod.h`):
`e − e' = q (quotientLo + Q)` with `Q` zero (`constant`), a Boolean derived quotient (`bit`), a
derived quotient bounded by one `in` (`oneDigit`), digits in base `radix` with the top one derived
(`digits`) or all committed (`committedDigits`), the field equation itself for `q = p` (`field`),
the grouped form when the left side reaches `p` (`grouped`), integer equality (`integer`,
`q = 0`, `assert_int_equal`: the field equation `e = e'` with the sides' intervals and their span
below `p`). -/
inductive ModForm where
  /-- The field equation, `q = p`. -/
  | field
  /-- `Q = 0`. -/
  | constant
  /-- A Boolean quotient. -/
  | bit
  /-- A quotient bounded by one `in`. -/
  | oneDigit
  /-- Digits, the top one derived. -/
  | digits
  /-- Digits, all committed. -/
  | committedDigits
  /-- The grouped form. -/
  | grouped
  /-- Integer equality, `q = 0` (`assert_int_equal`). -/
  | integer
  deriving Repr, DecidableEq, Inhabited

/-- **The grouped form of a `mod_q`**: per group `g` of units `(first, count)` the accumulator `S_g`,
its quotient digits in base `base` (`digitCount` digits, `groupDigits`), the residue
`r_g = S_g − q · from_digits(gq_g)` (`residues`), each group sum below `groupBound`. -/
structure GroupedMod where
  /-- The base `T` of the quotient digits. -/
  base : Nat
  /-- The digit count `k`. -/
  digitCount : Nat
  /-- The groups `(first, count)`. -/
  groups : List (Nat × Nat)
  /-- The bound on a group's sum. -/
  groupBound : Nat
  /-- The groups' quotient digits. -/
  groupDigits : Expr
  /-- The residues. -/
  residues : Expr
  /-- The accumulators. -/
  accumulators : Option Expr
  deriving Repr, Inhabited

/-- **The realization of a `mod_q`**: with `[lhsLo, lhsHi]` and `[rhsLo, rhsHi]` the sides'
intervals, `e − e' = q (quotientLo + Q)` with `Q ∈ [0, qmax]` given by `form`: the derived quotient
`quotient`, or the digits `digits` in base `radix`; `ranges` the `in` predicates bounding the
quotient or its digits; the grouped form; the target of the field
equation (`q = 0`, or `q = p`); and for the integer form the span
`max(lhsHi, rhsHi) − min(lhsLo, rhsLo)` of the sides' intervals (`none` for the other forms). -/
structure ModRealization where
  /-- The form. -/
  form : ModForm
  /-- The left side's interval. -/
  lhsLo : Int := 0
  lhsHi : Int := 0
  /-- The right side's interval. -/
  rhsLo : Int := 0
  rhsHi : Int := 0
  /-- The quotient's lower end `⌈(lhsLo − rhsHi)/q⌉`. -/
  quotientLo : Int := 0
  /-- The quotient's range `qmax`. -/
  qmax : Nat := 0
  /-- The derived quotient. -/
  quotient : Option Expr := none
  /-- The quotient's digits. -/
  digits : List Expr := []
  /-- The digits' radix. -/
  radix : Nat := 0
  /-- The `in` predicates bounding the quotient or its digits. -/
  ranges : List Nat := []
  /-- The grouped form. -/
  grouped : Option GroupedMod := none
  /-- The target of the field equation. -/
  target : Option Target := none
  /-- The span of the sides' intervals (the integer form). -/
  span : Option Nat := none
  deriving Repr, Inhabited

/-- **What a cross-field `equal` states**: the same bits (`width = 1`), or the same integers of
`width` bits. -/
structure CrossKind where
  /-- The width in bits of each coordinate. -/
  width : Nat
  deriving Repr, DecidableEq

/-- The value a read at an index out of range returns: the same bits. -/
instance : Inhabited CrossKind := ⟨{ width := 1 }⟩

/-- **The quotient's modulus of a modular MAC tail** at accumulator bound `a`: `a / 2 + 1`, a
successor, so the quotient's type is `Fin (a / 2 + 1)`. -/
def _root_.GordieHowe.ModularMac.qbar (a : Nat) : Nat := (a / 2).succ

/-- **The least characteristic of a modular MAC tail** at accumulator bound `a`, at which a cell
fixes its parity: `4 qbar a + a - 1`. -/
def _root_.GordieHowe.ModularMac.threshold (a : Nat) : Nat := 4 * ModularMac.qbar a + a - 1

/-- **The tail of a MAC that `x`'s domain hosts**: the blind of the check over `y`'s field (a
committed value of `y`'s domain, the pad copy of the tag's pad) and the accumulators of that
check's reduction modulo `2` (values). -/
structure HostedTail where
  /-- The blind. -/
  blind : Nat
  /-- The accumulators. -/
  accumulators : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- **The tail of a MAC that no domain hosts** (two odd domains, or an `x` domain of
characteristic `2` other than the MAC field): one blind per operand's field, and the accumulators
of the two checks (values). -/
structure TwoTail where
  /-- The blind of the check over `x`'s field. -/
  blindX : Nat
  /-- The blind of the check over `y`'s field. -/
  blind : Nat
  /-- The accumulators. -/
  accumulators : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- **The modular tail of a MAC** (compiler/mac.h, `mac_modular_tail`): the accumulator bound,
the value holding the key form's weights, the reduction taps of the rows' convolution, and the
identifiers of the tail's four objects: the cells (the pad copy `padCopy tag .modularBits`, one
coordinate per tag bit), the quotient (a range message), the carries (a late Bit value) and the
rows (the affine predicate tying them to the accumulator). -/
structure ModularTail where
  /-- The accumulator bound: one more than the largest accumulator coordinate. -/
  accMax : Nat
  /-- The value holding the key form's weights, which the rows read. -/
  weights : Nat
  /-- The reduction taps of the rows' convolution. -/
  taps : List Nat
  /-- The cells (a value). -/
  cells : Nat
  /-- The quotient (a range message). -/
  quotient : Nat
  /-- The carries (a value). -/
  carries : Nat
  /-- The rows (a predicate). -/
  rows : Nat
  deriving Repr, DecidableEq, Inhabited

/-- **The quotient's modulus of a modular tail**: `ModularMac.qbar` at its accumulator bound. -/
def ModularTail.modulus (t : ModularTail) : Nat := ModularMac.qbar t.accMax

/-- **The least characteristic of a modular tail's domain**: `ModularMac.threshold` at its
accumulator bound. -/
def ModularTail.minCharacteristic (t : ModularTail) : Nat := ModularMac.threshold t.accMax

/-- **How a MAC's tail is realized**: hosted by `x`'s domain with one blind, hosted by no domain
with two blinds, or the modular tail with no blind. -/
inductive TailRealization where
  /-- `x`'s domain hosts the MAC. -/
  | hosted (t : HostedTail)
  /-- No domain hosts the MAC. -/
  | twoTail (t : TwoTail)
  /-- The modular tail. -/
  | modular (t : ModularTail)
  deriving Repr, DecidableEq, Inhabited

/-- **The blinds of a tail**: one (hosted), two (two-tail), none (modular). -/
def TailRealization.blinds : TailRealization → List Nat
  | .hosted t => [t.blind]
  | .twoTail t => [t.blindX, t.blind]
  | .modular _ => []

/-- **`x`'s domain hosts the MAC**: at the hosted and the modular tail. -/
def TailRealization.hostedByX : TailRealization → Bool
  | .hosted _ => true
  | .twoTail _ => false
  | .modular _ => true

/-- **The realization of a cross-field `equal`** (the polynomial MAC): the MAC field (in
`RealizedProgram.fields`), the key (a challenge) and its form, the tag (a late value), the H half
(`hPredicate`), the chunking (`chunks` chunks of `width` bits) and the tail. -/
structure MacRealization where
  /-- The MAC field. -/
  macField : Nat
  /-- The key. -/
  key : Nat
  /-- The key form: the powers of one key, or one independent key per chunk. -/
  keys : MacKeyForm
  /-- The tag. -/
  tag : Nat
  /-- The H half: the predicate `<mac>.H` (an ordinary `equal` with its own target), if any. -/
  hPredicate : Option Nat
  /-- The chunks. -/
  chunks : Nat
  /-- The chunk width. -/
  width : Nat
  /-- The tail. -/
  tail : TailRealization
  deriving Repr, DecidableEq, Inhabited

/-- **Structural equality of hosted tails**: the blinds by `==`, the accumulators by
`List.beq`. -/
def HostedTail.beq (a b : HostedTail) : Bool :=
  a.blind == b.blind && a.accumulators == b.accumulators

/-- **Structural equality of two-tails**: the blinds by `==`, the accumulators by `List.beq`. -/
def TwoTail.beq (a b : TwoTail) : Bool :=
  a.blindX == b.blindX && a.blind == b.blind && a.accumulators == b.accumulators

/-- **Structural equality of modular tails**: the numbers by `==`, the taps by `List.beq`. -/
def ModularTail.beq (a b : ModularTail) : Bool :=
  a.accMax == b.accMax && a.weights == b.weights && a.taps == b.taps && a.cells == b.cells &&
    a.quotient == b.quotient && a.carries == b.carries && a.rows == b.rows

/-- **Structural equality of tail realizations**: the same case with structurally equal
records. -/
def TailRealization.beq : TailRealization → TailRealization → Bool
  | .hosted a, .hosted b => a.beq b
  | .twoTail a, .twoTail b => a.beq b
  | .modular a, .modular b => a.beq b
  | .hosted _, .twoTail _ | .hosted _, .modular _ => false
  | .twoTail _, .hosted _ | .twoTail _, .modular _ => false
  | .modular _, .hosted _ | .modular _, .twoTail _ => false

/-- **Structural equality of MAC realizations**: the numbers by `==`, the key form and the H
predicate by `==`, the tails by `TailRealization.beq`. -/
def MacRealization.beq (a b : MacRealization) : Bool :=
  a.macField == b.macField && a.key == b.key && a.keys == b.keys && a.tag == b.tag &&
    a.hPredicate == b.hPredicate && a.chunks == b.chunks && a.width == b.width &&
    a.tail.beq b.tail

theorem HostedTail.eq_of_beq {a b : HostedTail} (h : a.beq b = true) : a = b := by
  cases a; cases b
  simp only [HostedTail.beq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨rfl, rfl⟩ := h
  rfl

theorem TwoTail.eq_of_beq {a b : TwoTail} (h : a.beq b = true) : a = b := by
  cases a; cases b
  simp only [TwoTail.beq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
  rfl

theorem ModularTail.eq_of_beq {a b : ModularTail} (h : a.beq b = true) : a = b := by
  cases a; cases b
  simp only [ModularTail.beq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩ := h
  rfl

theorem TailRealization.eq_of_beq : ∀ {a b : TailRealization}, a.beq b = true → a = b
  | .hosted _, .hosted _, h => by rw [HostedTail.eq_of_beq h]
  | .twoTail _, .twoTail _, h => by rw [TwoTail.eq_of_beq h]
  | .modular _, .modular _, h => by rw [ModularTail.eq_of_beq h]
  | .hosted _, .twoTail _, h | .hosted _, .modular _, h | .twoTail _, .hosted _, h
  | .twoTail _, .modular _, h | .modular _, .hosted _, h | .modular _, .twoTail _, h =>
    absurd h Bool.false_ne_true

theorem MacRealization.eq_of_beq {a b : MacRealization} (h : a.beq b = true) : a = b := by
  cases a; cases b
  simp only [MacRealization.beq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, rfl⟩, ht⟩ := h
  rw [TailRealization.eq_of_beq ht]

/-- **A MAC realization names an H predicate** `<mac>.H` (an ordinary `equal`). -/
def MacRealization.namesH (r : MacRealization) : Bool := r.hPredicate.isSome

/-- **The H predicate a MAC realization names is `q`.** -/
def MacRealization.hPredIs (q : Nat) (r : MacRealization) : Bool := r.hPredicate == some q

/-- **`x`'s domain hosts a MAC** (`TailRealization.hostedByX`). -/
def MacRealization.hosted (r : MacRealization) : Bool := r.tail.hostedByX

/-- **The compiler states the H half of a MAC by its own circuit**: the realization names no H
predicate `<mac>.H` and `x`'s domain hosts the MAC (`MacRealization.hosted`), whatever the
tail. -/
def MacRealization.ownH (r : MacRealization) : Bool := r.hPredicate.isNone && r.hosted

/-- **The shape of a link in the exponent** (C++ `link::Shape`): `shared` linked bits between
`GF(2^groupBits)` and a field of `coords` coordinates over `F_p`, `bits` the width of `p` (the
mask's bits per coordinate), serialized `stride` bits apart; `trees` product trees of `qbits`
quotient bits each; `exact` when `2^qbits p < 2^groupBits - 1` (one tree per coordinate, no
rescaling). -/
structure LinkShape where
  /-- The linked bits. -/
  shared : Nat
  /-- The width of `p`: the mask's bits per coordinate. -/
  bits : Nat
  /-- The coordinates of the odd field over `F_p`. -/
  coords : Nat
  /-- The product trees. -/
  trees : Nat
  /-- The quotient bits of each tree. -/
  qbits : Nat
  /-- Whether the link is exact (no rescaling). -/
  exact : Bool
  /-- The degree `m` of the binary field. -/
  groupBits : Nat
  /-- The distance in bits between the mask's coordinates. -/
  stride : Nat
  deriving Repr, DecidableEq, Inhabited

/-- **The public values of a link** (C++ `link::Shape::publics`): per tree, a constant per data
leaf (`shared + bits`), a constant per quotient leaf and the target. -/
def LinkShape.publics (sh : LinkShape) : Nat := sh.trees * (sh.shared + sh.bits + sh.qbits + 1)

/-- **A step of a Pratt certificate** (Pratt 1975): the prime `p`, a witness `a` of order `p - 1`
modulo `p`, and the prime factors of `p - 1` with multiplicity; every factor but `2` is the prime
of an earlier step. -/
structure PrattStep where
  /-- The prime. -/
  p : Nat
  /-- The witness. -/
  a : Nat
  /-- The prime factors of `p - 1`, with multiplicity. -/
  factors : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- **The order certificate of a link's generator**: the prime factors of `2^m - 1`, increasing,
and a Pratt certificate of each. -/
structure OrderCert where
  /-- The prime factors of `2^m - 1`. -/
  factors : List Nat
  /-- Their Pratt certificate. -/
  primes : List PrattStep
  deriving Repr, DecidableEq, Inhabited

/-- **The realization of a cross-field `equal` by the link in the exponent**: the mask `R` (a key
pad of `y`'s domain), its canonical bits `R_H` and the one-time pad `O` of the quotients (in
`x`'s domain), the link circuit (a program circuit of `x`'s domain), the shape, the generator `g`
of `GF(2^m)^*` (a field element of `x`'s domain, as a natural) and its order certificate. -/
structure LinkRealization where
  /-- The mask `R`. -/
  mask : Nat
  /-- The mask's canonical bits `R_H`. -/
  maskBits : Nat
  /-- The one-time pad `O` of the quotients. -/
  otp : Nat
  /-- The link circuit. -/
  circuit : Nat
  /-- The shape. -/
  shape : LinkShape
  /-- The generator. -/
  generator : Nat
  /-- The generator's order certificate. -/
  orderCert : OrderCert
  deriving Repr, DecidableEq, Inhabited

/-- **The realization of a cross-field `equal`**: the polynomial MAC or the link in the
exponent. -/
inductive CrossRealization where
  /-- The polynomial MAC. -/
  | mac (r : MacRealization)
  /-- The link in the exponent. -/
  | link (r : LinkRealization)
  deriving Repr, Inhabited

/-- **Structural equality of cross realizations**: MACs by `MacRealization.beq`, links by
`decide`. -/
def CrossRealization.beq : CrossRealization → CrossRealization → Bool
  | .mac a, .mac b => a.beq b
  | .link a, .link b => decide (a = b)
  | .mac _, .link _ | .link _, .mac _ => false

theorem CrossRealization.eq_of_beq : ∀ {a b : CrossRealization}, a.beq b = true → a = b
  | .mac _, .mac _, h => by rw [MacRealization.eq_of_beq h]
  | .link _, .link _, h => by rw [of_decide_eq_true h]
  | .mac _, .link _, h | .link _, .mac _, h => absurd h Bool.false_ne_true

/-- **Whether a cross realization is a MAC.** -/
def CrossRealization.isMac : CrossRealization → Bool
  | .mac _ => true
  | .link _ => false

/-- **A cross-field `equal`**: `x` in domain `dx` and `y` in domain `dy` are the same bits or
integers (`kind`), realized by `real`, the MAC or the link. -/
structure CrossPred where
  /-- The `x` operand's domain. -/
  dx : Nat
  /-- The `x` operand. -/
  x : Expr
  /-- The `y` operand's domain. -/
  dy : Nat
  /-- The `y` operand. -/
  y : Expr
  /-- What the equality states. -/
  kind : CrossKind
  /-- The realization. -/
  real : CrossRealization
  deriving Repr, Inhabited

/-- **The MAC realization of a cross-field `equal`**: `real`'s MAC, `default` for a link. The
default is never read at a MAC site: every check of a MAC realization first requires
`c.real = .mac _` (it dispatches on `c.real`, a link failing), and the proofs read the accessor
through `CrossPred.mac_of_real_eq_mac`. -/
@[reducible] def CrossPred.mac (c : CrossPred) : MacRealization :=
  match c.real with
  | .mac r => r
  | .link _ => default

@[simp] theorem CrossPred.mac_mk_mac (dx : Nat) (x : Expr) (dy : Nat) (y : Expr) (k : CrossKind)
    (r : MacRealization) : (CrossPred.mk dx x dy y k (.mac r)).mac = r := rfl

/-- A link-realized cross predicate reads the default MAC realization. -/
@[simp] theorem CrossPred.mac_mk_link (dx : Nat) (x : Expr) (dy : Nat) (y : Expr) (k : CrossKind)
    (r : LinkRealization) : (CrossPred.mk dx x dy y k (.link r)).mac = default := rfl

/-- **The accessor at a MAC**: where `c` is realized by the MAC `r`, `c.mac` is `r`. -/
theorem CrossPred.mac_of_real_eq_mac {c : CrossPred} {r : MacRealization}
    (h : c.real = .mac r) : c.mac = r := by
  unfold CrossPred.mac
  rw [h]

/-- **A MAC-realized cross predicate**: `c.real.isMac` holds exactly at a MAC. -/
theorem CrossPred.isMac_iff {c : CrossPred} : c.real.isMac = true ↔ ∃ r, c.real = .mac r := by
  cases c.real <;> simp [CrossRealization.isMac]

/-- **A MAC-realized cross predicate is realized by its accessor.** -/
theorem CrossPred.real_eq_mac_of_isMac {c : CrossPred} (h : c.real.isMac = true) :
    c.real = .mac c.mac := by
  obtain ⟨r, hr⟩ := CrossPred.isMac_iff.1 h
  rw [hr, CrossPred.mac_of_real_eq_mac hr]

/-- The default MAC realization has a hosted tail. -/
@[simp] theorem MacRealization.default_tail : (default : MacRealization).tail = .hosted default :=
  rfl

/-- The default MAC realization has no chunks. -/
@[simp] theorem MacRealization.default_chunks : (default : MacRealization).chunks = 0 := rfl

/-- The default MAC realization has chunk width `0`. -/
@[simp] theorem MacRealization.default_width : (default : MacRealization).width = 0 := rfl

/-- **A MAC-realized cross predicate is its fields with its MAC.** -/
theorem CrossPred.eta_mac {c : CrossPred} (h : c.real = .mac c.mac) :
    (⟨c.dx, c.x, c.dy, c.y, c.kind, .mac c.mac⟩ : CrossPred) = c := by
  rw [← h]

/-- **A cross predicate whose realization has a modular tail is a MAC** (a link's default
realization has a hosted tail). -/
theorem CrossPred.real_eq_mac_of_tail_modular {c : CrossPred} {t : ModularTail}
    (h : c.mac.tail = .modular t) : c.real = .mac c.mac := by
  cases hc : c.real with
  | mac r => rw [CrossPred.mac_of_real_eq_mac hc]
  | link l => simp [CrossPred.mac, hc] at h

/-- **A core predicate** with its realization:

* `equal d e e' target`: `e = e'` in domain `d`'s field;
* `mem d records set real`: every record (the coordinates of `records` at one index) is in the
  set; the records of a range are of arity one;
* `mod d q e e' real`: `⟦e⟧ ≡ ⟦e'⟧ (mod q)` on integers, `q = 0` meaning integer equality;
* `cross c`: `x` in domain `dx` and `y` in domain `dy` are the same bits or integers
  (`CrossPred`). -/
inductive PredBody where
  /-- A field equality. -/
  | equal (domain : Nat) (lhs rhs : Expr) (target : Target)
  /-- A lookup. -/
  | mem (domain : Nat) (records : List Expr) (set : InSet) (real : InRealization)
  /-- An integer congruence. -/
  | mod (domain : Nat) (q : Nat) (lhs rhs : Expr) (real : ModRealization)
  /-- A cross-field equality. -/
  | cross (c : CrossPred)
  deriving Repr, Inhabited

/-- **A cross-field `equal` with a given realization has some realization**: the form of a body
fact that leaves the realization unnamed. -/
theorem PredBody.exists_real_of_eq_cross {b : PredBody} {dx : Nat} {x : Expr} {dy : Nat}
    {y : Expr} {k : CrossKind} {r : CrossRealization} (h : b = .cross ⟨dx, x, dy, y, k, r⟩) :
    ∃ r', b = .cross ⟨dx, x, dy, y, k, r'⟩ :=
  ⟨r, h⟩

/-- **The role of a predicate**: written in the source program; part of the realization of predicate
`owner` (the H half `<mac>.H` of a cross-field `equal`, a MAC tail's rows and quotient ranges, a
range's reconstruction and top rows); or the type check of value `v` (`v · v = v`). A realization's
part reads the late values its realization sends in the phase of its challenge (the MAC tag after
the key), so the predicate order of `RealizedProgram.ChallengeOrder` (`preds`: a predicate reads the late values
each challenge of positive degree tests before it) applies to source predicates
only; its phase conditions are its owner's (`ChallengeOrder.realizations`). -/
inductive PredRole where
  /-- Written in the source program. -/
  | source
  /-- Part of the realization of predicate `owner`. -/
  | realization (owner : Nat)
  /-- The type check of value `v`. -/
  | type (v : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- **A predicate of the realized program**: its body, the challenges and late values it reads (`Read.chal`,
`Read.late`), its degree in each challenge it reads, as `(challenge, degree)` (data: the C++'s
`deg_c(p)`), and its role. -/
structure Predicate where
  /-- The C++ name. -/
  name : String
  /-- The body. -/
  body : PredBody
  /-- The reads. -/
  reads : List Read
  /-- The degree in each challenge. -/
  degree : List (Nat × Nat)
  /-- The role. -/
  role : PredRole
  deriving Repr, Inhabited

/-- **The rows of a lookup table**: the range `[0, size)`, the rows of the values `columns`
(one per record field, public or committed, of one length), or the coordinates of an expression `e`
(the table of an `in` whose set is the entries of `e`, `InSet.expr`). -/
inductive TableRows where
  /-- The range `[0, size)`. -/
  | range (size : Nat)
  /-- The rows of the columns. -/
  | columns (cols : List Nat)
  /-- The coordinates of expression `e`. -/
  | expr (e : Expr)
  deriving Repr, DecidableEq, Inhabited

/-- **A group of a lookup table**: its multiplicity values (the static histogram, committed in phase `0`, and the
late histogram, a late value), and the members of its LogUp sum. -/
structure TableGroup where
  /-- The static histogram. -/
  staticMult : Option Nat
  /-- The late histogram. -/
  lateMult : Option Nat
  /-- The members of its LogUp sum, in sum order (static needles first):
  `(pred, needle, first, count)`, coordinates `[first, first + count)` of needle `needle` of the
  `in` predicate `pred`. -/
  members : List (Nat × Nat × Nat × Nat)
  deriving Repr, DecidableEq, Inhabited

/-- **A lookup table** of a domain: its rows, its challenge `α` (one per domain), and its groups. -/
structure Table where
  /-- The name. -/
  name : String
  /-- The domain. -/
  domain : Nat
  /-- The rows. -/
  rows : TableRows
  /-- The challenge `α`. -/
  alpha : Nat
  /-- The groups. -/
  groups : List TableGroup
  deriving Repr, DecidableEq, Inhabited

/-- **How the packed rows of a public table are packed**: by the powers of the fixed element of
natural `kappa` (C++ encoding), or by the powers of challenge `g` (`in.gamma:<D>`). -/
inductive ExcludedPacking where
  /-- Powers of a fixed element. -/
  | fixed (kappa : Nat)
  /-- Powers of challenge `g`. -/
  | gamma (g : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- **A public table whose packed rows a challenge avoids**: the public value holding its rows
(`count` rows of `arity` coordinates, row-major) and the packing. -/
structure ExcludedTable where
  /-- The value holding the rows. -/
  rows : Nat
  /-- The number of rows. -/
  count : Nat
  /-- The coordinates of a row. -/
  arity : Nat
  /-- The packing. -/
  packing : ExcludedPacking
  deriving Repr, DecidableEq, Inhabited

/-- **The values a LogUp challenge avoids**: the integers `[0, tmax)` (`alpha:<D>`), or the packed
rows of the domain's public `assert_in` tables (`in.alpha:<D>`), or the union of two such sets
(`alpha:<D>` when the domain has both range tables and a public `assert_in` table:
`.union (.range tmax) (.packedRows tables)`). -/
inductive Excluded where
  /-- `[0, tmax)`. -/
  | range (tmax : Nat)
  /-- The packed rows of public tables. -/
  | packedRows (tables : List ExcludedTable)
  /-- The union of the values `a` and `b` avoid. -/
  | union (a b : Excluded)
  deriving Repr, DecidableEq, Inhabited

/-- **The distribution a challenge coordinate is drawn from**: uniform in the field, in the
packing-tree node `E`, or in the field minus the values `U` (LogUp's `α`, by rejection). The
exported plan writes these as the constructors of `Space`; a separate type keeps `Space` the
additive subgroups that pads and messages range over. -/
inductive Sampler where
  /-- Uniform in the field. -/
  | full
  /-- Uniform in the node `E`. -/
  | node (E : String)
  /-- Uniform in the field minus `U`. -/
  | fieldMinusTables (U : Excluded)
  deriving Repr, DecidableEq, Inhabited

/-- **The role of a challenge**: a challenge the source program declares; a challenge a core
realization draws, owned by the predicate `owner` whose realization draws it (`alpha:<D>`: the first
member `in` of the domain's first table group; the MAC key `<mac>.beta`: the cross-field `equal`);
or a realization challenge whose owner the program does not export (`assert_in`'s `in.alpha:<D>`,
`in.gamma:<D>`), which validity rejects. -/
inductive ChallengeRole where
  /-- A challenge of the source program. -/
  | source
  /-- A challenge the realization of predicate `owner` draws. -/
  | realization (owner : Nat)
  /-- A realization challenge whose owner the program does not export. -/
  | unmodeled
  deriving Repr, DecidableEq, Inhabited

/-- **A challenge**: its field (a domain's field, or a MAC field), its phase, its number of
coordinates (`size ≥ 1`), the distribution each coordinate is drawn from, and its role. -/
structure Challenge where
  /-- The name. -/
  name : String
  /-- The field. -/
  field : Nat
  /-- The phase. -/
  phase : Nat
  /-- The coordinates. -/
  size : Nat
  /-- The sampler. -/
  sampler : Sampler
  /-- The role. -/
  role : ChallengeRole
  deriving Repr, DecidableEq

/-- The value a read at an index out of range returns: one coordinate. -/
instance : Inhabited Challenge :=
  ⟨{ name := "", field := 0, phase := 0, size := 1, sampler := .full, role := .source }⟩

/-- **A message**: the late value it sends, its domain, phase, size, space, whether it lies in a
packed subfield, its codec, and its late realization: the pad uniform over a packing-tree node, the
prover sending `value + pad`, and the pad's C++ name (provenance). Messages are listed in
`MsgBefore` order. The tag of a MAC between two odd domains has `field`, the MAC field, and no
domain; validity rejects it. -/
structure Message where
  /-- The late value. -/
  value : Nat
  /-- The domain (not read when `field` is set). -/
  domain : Nat
  /-- The phase. -/
  phase : Nat
  /-- The elements. -/
  size : Nat
  /-- The space. -/
  space : Space
  /-- The message lies in a packed subfield. -/
  subfieldMessage : Bool
  /-- The codec. -/
  codec : String := ""
  /-- The late realization. -/
  realization : LateRealization
  /-- The pad's name. -/
  pad : String
  /-- The field (in `RealizedProgram.fields`) of a message no domain holds. -/
  field : Option Nat := none
  deriving Repr, DecidableEq, Inhabited

/-- **The operand map of a batch**: table columns, or affine forms in the bits of table words
(characteristic two). -/
inductive OperandMap where
  /-- Columns. -/
  | columns
  /-- Affine in bits. -/
  | bits
  deriving Repr, DecidableEq, Inhabited

/-- **The instances of a lane** of an operand map: one coordinate on columns, `64` coordinates on
bits (`BitOperandMap`'s bit-sliced lanes; the batch's `instances` counts lanes). -/
def OperandMap.lane : OperandMap → Nat
  | .columns => 1
  | .bits => 64

/-- **A batch** of a domain: its operand map, degree `D`, instances `N`, skip width `w`, rounds
`n`, pads and skip domain; the predicates sharing it, and the challenge `γ`
merging them (when there are several). -/
structure Batch where
  /-- The name. -/
  name : String
  /-- The domain. -/
  domain : Nat
  /-- The operand map. -/
  operands : OperandMap
  /-- The relation's degree `D`. -/
  degree : Nat
  /-- The instances `N`. -/
  instances : Nat
  /-- The skip width `w`. -/
  width : Nat
  /-- The rounds `n`. -/
  rounds : Nat
  /-- The pads. -/
  pads : Nat
  /-- The skip domain. -/
  skipDomain : String
  /-- The predicates sharing the batch. -/
  parts : List Nat
  /-- Whether the batch merges its parts' relations into one by a challenge `γ`
  (`Σ_i γ^i Q_i`), which the verifier draws with the zerocheck point. -/
  merged : Bool
  /-- The terminal of the batch's zerocheck: the product terminal or the linear terminal. The
  batch check counts the batch's pads at it (`terminalPads`). -/
  terminal : BatchTerminal
  deriving Repr, DecidableEq

/-- The value an out-of-range read of a batch's numbers (`RealizedProgram.batch`) returns. No
batch check (`batchOkB`) passes past the batches, and nothing reads its terminal: a batch's
terminal is read only in range (`Batch.padsAt` at a batch in hand, the domain's forms). -/
instance : Inhabited Batch :=
  ⟨{ name := "", domain := 0, operands := .columns, degree := 0, instances := 0, width := 0,
     rounds := 0, pads := 0, skipDomain := "", parts := [], merged := false,
     terminal := .products }⟩

/-- **A realization circuit**: a lowering's own circuit, not a predicate of the realized program.
`logup table group`: the LogUp sum of group `group` of lookup table `table` at the table's
challenge `α` (`range.lookup:<D>.<T>[.g<k>]`); `macH pred`: the H part of the cross-field `equal`
`pred` stated by the compiler's own circuit (the non-affine `<mac>.H`); `named name`: a realization
circuit by its C++ name; `unmodeled k`: a realization circuit the program does not model (an
`assert_in` lookup, `<table>.lookup`). -/
inductive RealCircuit where
  /-- The LogUp sum of a table group at the table's challenge. -/
  | logup (table group : Nat)
  /-- The H part of a cross-field `equal`. -/
  | macH (pred : Nat)
  /-- A realization circuit by its C++ name. -/
  | named (name : String)
  /-- The `k`-th realization circuit the program does not model (an `assert_in` lookup). -/
  | unmodeled (k : Nat)
  /-- Tree `tree` of the link realizing cross-field `equal` `pred`. -/
  | linkTree (pred tree : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- **A public input only a realization circuit reads**: `weights table`, the weights
`1/(α − i)`, `i < T`, of lookup table `table`, `α` the table's challenge
(`range.weights:<D>.<T>`); `named name`:
a realization input by its C++ name; `unmodeled k`: an input only an unmodeled realization circuit
reads. -/
inductive RealPub where
  /-- The lookup weights of a table at the table's challenge. -/
  | weights (table : Nat)
  /-- A realization input by its C++ name. -/
  | named (name : String)
  /-- The `k`-th input only an unmodeled realization circuit reads. -/
  | unmodeled (k : Nat)
  /-- The public values of the link realizing cross-field `equal` `pred`. -/
  | linkPublics (pred : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- **A block of a GKR circuit's input layout**, with its first input `at` and length `n`: a public
input (a statement value, a constant value, a public computation or expression, a challenge, or the
message of late value `v`), a public input only a realization circuit reads (`realizationPub`: the
lookups' weights), the committed coordinates of a value (a phase-0 cell or the MAC's blind), the pad
of late value `v`, the bits of a bit view, the pads of a batch's zerocheck, or alignment filler
(each input zero). -/
inductive InputBlock where
  /-- A public input. -/
  | pub (v «at» n : Nat)
  /-- A public input of a realization circuit. -/
  | realizationPub (w : RealPub) («at» n : Nat)
  /-- Committed coordinates. -/
  | committed (v «at» n : Nat)
  /-- The pad of a late value. -/
  | pad (v «at» n : Nat)
  /-- A bit view. -/
  | view (v «at» n : Nat)
  /-- The pads of batch `b`. -/
  | batchPads (b «at» n : Nat)
  /-- Filler. -/
  | filler («at» n : Nat)
  /-- The coordinates of value `v`, which its domain does not commit: a link's `X_A`. -/
  | linked (v «at» n : Nat)
  /-- The pads of the link circuit of cross-field `equal` `pred`: inputs of its binary domain's own
  circuit that no gate reads. -/
  | linkPads (pred «at» n : Nat)
  /-- The coordinates of the `x` operand of cross-field `equal` `pred`: the link's shared bits as
  its binary domain holds them, inputs of the link circuit. -/
  | linkShared (pred «at» n : Nat)
  deriving Repr, DecidableEq, Inhabited

namespace InputBlock

/-- The first input of a block. -/
def first : InputBlock → Nat
  | .pub _ a _ | .realizationPub _ a _ | .committed _ a _ | .pad _ a _ | .view _ a _
  | .batchPads _ a _ | .filler a _ | .linked _ a _ | .linkPads _ a _ | .linkShared _ a _ => a

/-- The length of a block. -/
def len : InputBlock → Nat
  | .pub _ _ n | .realizationPub _ _ n | .committed _ _ n | .pad _ _ n | .view _ _ n
  | .batchPads _ _ n | .filler _ n | .linked _ _ n | .linkPads _ _ n | .linkShared _ _ n => n

/-- Whether a block is public. -/
def isPublic : InputBlock → Bool
  | .pub _ _ _ | .realizationPub _ _ _ => true
  | _ => false

/-- Whether a block is the public input of value `v`. -/
def isPubOf (v : Nat) : InputBlock → Bool
  | .pub u _ _ => u == v
  | _ => false

/-- Whether a block is the committed coordinates of value `v`. -/
def isCommittedOf (v : Nat) : InputBlock → Bool
  | .committed u _ _ => u == v
  | _ => false

/-- Whether a block is the linked block of value `v` (`.linked`: `v`'s coordinates, which its
domain does not commit). -/
def isLinkedOf (v : Nat) : InputBlock → Bool
  | .linked u _ _ => u == v
  | _ => false

/-- Whether a block is the pad of late value `v`. -/
def isPadOf (v : Nat) : InputBlock → Bool
  | .pad u _ _ => u == v
  | _ => false

/-- Whether a block is bit view `v`. -/
def isViewOf (v : Nat) : InputBlock → Bool
  | .view u _ _ => u == v
  | _ => false

end InputBlock

/-- **An entry of a GKR circuit's emission order**: a Boolean check (the realized program's predicate `p`), the zero
checks of `n` alignment inputs, a predicate placed in the circuit, or a lowering's own circuit
(`RealCircuit`). -/
inductive CircuitEntry where
  /-- A Boolean check. -/
  | typeCheck (p : Nat)
  /-- Alignment zero checks. -/
  | alignment (n : Nat)
  /-- A placed predicate. -/
  | pred (p : Nat)
  /-- A realization circuit. -/
  | realization (r : RealCircuit)
  deriving Repr, DecidableEq, Inhabited

/-- **The pads of a batch's zerocheck at a terminal**, for skip width `w`, `n` rounds, degree
`D`, `k` operands and `cells` product cells: the product terminal's `(D − 1)(w − 1) + nD + k`
and one per product cell (`BatchedZerocheck.PadIdx`), or the linear terminal's
`(D − 1)(w − 1) + nD + k + (D − 1) + 1` (`BatchedZerocheck.PadIdxLin`: the skip pads, `D` per
round, the operand pads, the `D − 1` masks `p_D` and `p_top`). -/
def terminalPads (w n D k cells : Nat) : BatchTerminal → Nat
  | .products => (D - 1) * (w - 1) + (n * D + (k + cells))
  | .linear _ => (D - 1) * (w - 1) + (n * D + (k + ((D - 1) + 1)))

theorem terminalPads_products (w n D k cells : Nat) :
    terminalPads w n D k cells .products = (D - 1) * (w - 1) + (n * D + (k + cells)) := rfl

/-- **The pads of batch `B`** at `k` operands and `cells` product cells: the zerocheck's at the
batch's terminal (`terminalPads`), and on bits the bit sumcheck's two per round of its `4`
rounds. -/
def Batch.padsAt (B : Batch) (k cells : Nat) : Nat :=
  terminalPads B.width B.rounds B.degree k cells B.terminal +
    (if B.operands = .bits then 2 * 4 else 0)

/-- **A GKR circuit** of a domain: the predicates it enforces, exhaustively, in emission order; the
whole emission order; its input layout as positioned blocks, contiguous from input `1` (input `0` is
the constant one), the public blocks being inputs `1` to `publicInputs − 1`; its input count; and its
shape for `ShapeAtMost`. -/
structure Circuit where
  /-- The name. -/
  name : String
  /-- The domain. -/
  domain : Nat
  /-- The predicates. -/
  predicates : List Nat
  /-- The emission order. -/
  entries : List CircuitEntry
  /-- The input layout. -/
  inputs : List InputBlock
  /-- The public inputs, the constant one included. -/
  publicInputs : Nat
  /-- The input count. -/
  inputCount : Nat
  /-- The layers. -/
  layers : Nat
  /-- The wires. -/
  wires : Nat
  deriving Repr, DecidableEq

/-- The value a read at an index out of range returns: the empty circuit with one input, the
constant one, which is public. -/
instance : Inhabited Circuit :=
  ⟨{ name := "", domain := 0, predicates := [], entries := [], inputs := [], publicInputs := 1,
     inputCount := 1, layers := 0, wires := 0 }⟩

/-- **A member check of the statement**: a statement member's codec check `m.check(id, pred)`
(`lib/gordiehowe/relation.h`): the member's name (`hhat`, `ring`; a record's member dotted), its
canonical bytes `[offset, offset + bytes)` in the statement's bytes, and the check's id and naturals
(`computes(check, args)`). The meaning of the known ids is `MemberCheck.kind?` and
`RealizedProgram.MemberHolds`. -/
structure MemberCheck where
  /-- The member's name. -/
  member : String
  /-- The first byte of the member in the statement's bytes. -/
  offset : Nat
  /-- The member's number of bytes. -/
  bytes : Nat
  /-- The check's id. -/
  check : String
  /-- The check's naturals. -/
  args : List Nat
  deriving Repr, DecidableEq, Inhabited

/-- **The meaning of a member check**: the C++ codec check `m.check(id, pred)` that its id and
naturals name (`MemberCheck.kind?`).

* `below q w`: every coordinate of the member's value, read as a natural, is below `q`, the member
  stored in `w`-byte entries;
* `p256Point`: the member's value is the two coordinates `(x, y)` of an affine point of P-256,
  `y² = x³ + a x + b` (`p256A`, `p256B`), in 32-byte entries;
* `limbBits b w L`: the value is `L` limbs `n_i` below `2^w` of an integer
  `N = Σ_i n_i 2^(w i)` of exactly `b` bits, `2^(b−1) ≤ N < 2^b`, decoded from the member's
  `b / 8` bytes. -/
inductive MemberCheck.Kind where
  /-- Every coordinate below `q`, in `w`-byte entries. -/
  | below (q w : Nat)
  /-- An affine point of P-256. -/
  | p256Point
  /-- `L` limbs of `w` bits of a `b`-bit integer. -/
  | limbBits (b w L : Nat)
  deriving Repr, DecidableEq, Inhabited

/-- **The kind of a member check** (`MemberCheck.Kind`), from the C++ checks:

* the Falcon statements' (`lib/gordiehowe/examples/falcon/falcon_emulated.h`, `falcon_ring.h`):
  `falcon_key_canonical [q]`, `falcon_challenge_canonical [q]` and `falcon_ring_key_u16le [n, q]`
  (`n` the coefficients of one key) accept 16-bit little-endian entries below `q`;
* the ECDSA mDL's (`lib/gordiehowe/examples/mdoc/mdoc_signatures.h`, `mdoc_signature_inputs`):
  `p256_affine_point []` accepts the issuer key `(x, y)` when `p256.is_on_curve(x, y)`
  (`third_party/longfellow/lib/ec/elliptic_curve.h`: `y² = x³ + a x + b` in `F_p256`), and
  `u128_halves []` accepts `e2`'s halves when the two upper 64-bit limbs of each canonical
  element are zero, that is each below `2^128`;
* RSA's (`lib/gordiehowe/examples/rsa/rsa_pkcs1.h`, `rsa_key`): `rsa_modulus_2048 [2048, w, L]`
  accepts the modulus's 256 big-endian bytes when the top bit is set, recorded against the
  statement value `key.n` the verifier computes from them, its `L` limbs of `w` bits
  (`rsa_digits`): `N` has exactly 2048 bits.

Any other check gives `none`, which validity rejects. -/
def MemberCheck.kind? (m : MemberCheck) : Option MemberCheck.Kind :=
  match m.check, m.args with
  | "falcon_key_canonical", [q] => some (.below q 2)
  | "falcon_challenge_canonical", [q] => some (.below q 2)
  | "falcon_ring_key_u16le", [_, q] => some (.below q 2)
  | "u128_halves", [] => some (.below (2 ^ 128) 32)
  | "p256_affine_point", [] => some .p256Point
  | "rsa_modulus_2048", [b, w, L] => some (.limbBits b w L)
  | _, _ => none

/-- **The prime of P-256's base field** `F_p256` (SEC 2 v2.0, §2.4.2, `secp256r1`;
`third_party/longfellow/lib/ec/p256.h`). -/
def p256Prime : Nat :=
  115792089210356248762697446949407573530086143415290314195533631308867097853951

/-- **The statement's parameters**: the member checks in declaration order (`[]` when no member has one). A statement a check refuses is rejected before
the transcript starts (`RealizedProgram.StatementOk`). -/
structure StatementHeader where
  /-- The member checks. -/
  checks : List MemberCheck
  deriving Repr, DecidableEq, Inhabited

/-- **A convolution realized through a negacyclic transform** (compiler/conv.h, the batch form):
`B` acyclic convolutions `conv(a, b)` of operand rows of lengths `la` and `lb`, the shared
expression `source` (`.apply (.sum la) (.mul (.reindex (IndexMap.convLeft B la lb) (.concat a 0))
(.reindex (IndexMap.convRight B la lb) (.concat b 0)))`), read as the shared expression `read`,
the first `la + lb − 1` coordinates of each block of `INTT_M(z)` (`.reindex (IndexMap.blockPrefix B
M (la + lb − 1)) (.apply (.batched B (.inverseNtt M ψ)) (.leaf z))`), where the predicate
`products` states `z = NTT_M(a) · NTT_M(b)` on the operands zero-extended to `M`, at the root `ψ`
(the natural of the C++ encoding). In a predicate not affine in its convolutions the compiler commits
`C` with the affine row `C = read` and the predicate reads `C`: `committed` names the shared
expression `kc` (`C`'s leaf) it reads and the row `r` (`.equal d (.ref kc) (.ref read) _`). The
checks are `RealizedProgram.convOkAtB`. A `direct` convolution (compiler/conv.h, the direct form)
is read as its committed `C` (`read`, `C`'s leaf), which its `products` predicate, in the circuit,
states as `Σ_{u+v=k} a_u b_v` (`RealizedProgram.DirectOkAt`). -/
structure SpectralConv where
  /-- The shared expression of the source convolution. -/
  source : Nat
  /-- The shared expression reading it through the transform. -/
  read : Nat
  /-- The predicate of the spectral products. -/
  products : Nat
  /-- The blocks `B`. -/
  blocks : Nat
  /-- The left operand's length `la`. -/
  left : Nat
  /-- The right operand's length `lb`. -/
  right : Nat
  /-- The transform length `M`. -/
  length : Nat
  /-- The root `ψ`. -/
  root : Nat
  /-- The committed `C`'s shared leaf and its row `C = read`, in a predicate not affine in its
  convolutions. -/
  committed : Option (Nat × Nat) := none
  /-- The direct realization: `read` is the committed `C`'s leaf and `products` the predicate
  `C = Σ_{u+v=k} a_u b_v` (`RealizedProgram.DirectOkAt`); the transform's `length` and `root` are
  unused. -/
  direct : Bool
  /-- The direct realization's blocks that sum a square once (`a` and `b` reading one row of one
  value): the products `a_u b_v` for `u ≤ v`, twice for `u < v`. -/
  squares : List Bool := []
  deriving Repr, DecidableEq, Inhabited

/-- **A range message**: a sent vector of `size` integers in `[0, half]` of phase `phase`, masked by
a pad uniform in `ZMod (half + 1)`, sent right after late value `after` in the message order. Its
honest value reads the challenges and pads `reads`. It is no value: it has no cell and no pad
cell. -/
structure RangeMessage where
  /-- The C++ name. -/
  name : String
  /-- The phase. -/
  phase : Nat
  /-- The number of coordinates. -/
  size : Nat
  /-- The largest coordinate: the coordinates are integers below `half + 1`. -/
  half : Nat
  /-- The late value it follows in the message order. -/
  after : Nat
  /-- What its honest value reads. -/
  reads : List Read
  deriving Repr, DecidableEq, Inhabited

/-- **The base-`256` length of `n`**: the number of bytes of its little-endian encoding, at least
one. -/
def byteLength (n : Nat) : Nat := if n < 256 then 1 else byteLength (n / 256) + 1
decreasing_by omega

/-- **The bytes of a coordinate of range message `m`**: the base-`256` length of `half`, and at
least two. -/
def RangeMessage.bytes (m : RangeMessage) : Nat := max 2 (byteLength m.half)

/-- A range message whose `half` is below `2 ^ 16` has two bytes per coordinate. The compiler
writes a fixed two bytes per coordinate for every range message (also when `half` is below `256`)
and refuses a range above `2 ^ 16`, so the two agree wherever a program exists; outside that
domain the codec stays correct with no hypothesis. -/
theorem RangeMessage.bytes_eq_two_of_lt (m : RangeMessage) (h : m.half < 2 ^ 16) :
    m.bytes = 2 := by
  unfold RangeMessage.bytes
  rw [byteLength]
  split
  · rfl
  · rw [byteLength, if_pos (by omega)]; rfl

/-- **The realized program of a plan**: the phases, the statement's parameters, fields, domains,
values, shared expressions, predicates, lookup tables, challenges, messages (in `MsgBefore`
order), batches, GKR circuits, the realization circuits (the compiler's own circuits,
with their domains; not predicates of the realized program), the spectrally realized
convolutions, and the range messages. -/
structure _root_.GordieHowe.RealizedProgram where
  /-- The number of challenge phases. -/
  phases : Nat
  /-- The statement's parameters. -/
  statement : StatementHeader
  /-- The fields. -/
  fields : List FieldDecl
  /-- The domains. -/
  domains : List DomainDecl
  /-- The values. -/
  values : List Value
  /-- The shared expressions. -/
  exprs : List Expr
  /-- The predicates. -/
  predicates : List Predicate
  /-- The lookup tables. -/
  tables : List Table
  /-- The challenges. -/
  challenges : List Challenge
  /-- The messages. -/
  messages : List Message
  /-- The batches. -/
  batches : List Batch
  /-- The GKR circuits. -/
  circuits : List Circuit
  /-- The realization circuits, with their domains. -/
  realizationCircuits : List (RealCircuit × Nat)
  /-- The convolutions realized through a transform. -/
  convs : List SpectralConv
  /-- The range messages. -/
  rangeMessages : List RangeMessage
  /-- Whether the argument is sealed. -/
  sealing : SealForm
  /-- The ground phases (`Export.PhaseGrind`, `CompilePlan::phase_grind` in
  lib/gordiehowe/compiler/round_target.h; empty: none). -/
  phaseGrinds : List Export.PhaseGrind := []
  deriving Repr

section

variable (ir : RealizedProgram)

/-- **The grinds of phase `k + 1`** (`phaseGrinds`): one when it is ground, none otherwise
(`GrindsOk`). -/
def phaseGrindList (k : Nat) : List Export.PhaseGrind :=
  ir.phaseGrinds.filter fun g => g.phase == k + 1

/-- **The grind bits of phase `k + 1`** (`phaseGrinds`; `0` when it is not ground). -/
def phaseBits (k : Nat) : Nat :=
  ((ir.phaseGrindList k).map Export.PhaseGrind.bits).sum

/-- **The ground phases are well formed**: each a phase of the program (from `1`), in increasing
phase order (the order `CompilePlan::phase_grind` keeps them in, a `std::map`), its nonce within
the transcript's message bound `2^20` with its byte string's 9-byte header (the C++ writes the
nonce as one byte string, `lib/random/transcript.h:403-408` at v2-grind f34e391a7), and of at most
`2^8` bytes (the C++ nonce width `grind_nonce_bytes(w, k)` is at most `4` at
`w ≤ kMaxGrindBits = 16` and `k ≤ 48`, `lib/random/transcript.h:176`, `:198-209`). -/
def GrindsOk : Prop :=
  (ir.phaseGrinds.map Export.PhaseGrind.phase).Pairwise (· < ·) ∧
    ∀ g ∈ ir.phaseGrinds, 1 ≤ g.phase ∧ g.phase ≤ ir.phases ∧ 9 + g.nonceBytes ≤ 2 ^ 20 ∧
      g.nonceBytes ≤ 2 ^ 8

instance : Decidable ir.GrindsOk := by unfold GrindsOk; infer_instance

/-- Value `v` (a default value when out of range): entry `v` of the values (`value_eq_getD`), read
through their trie (`NatTrie.ofSeq`), so the kernel reads `O(log v)` nodes where a list lookup
reads `v` cells. -/
def value (v : Nat) : Value := (NatTrie.ofSeq ir.values).getD v default

/-- Predicate `p`: entry `p` of the predicates (`predicate_eq_getD`), read through their trie. -/
def predicate (p : Nat) : Predicate := (NatTrie.ofSeq ir.predicates).getD p default

/-- **The link realizing predicate `p`**: its realization when its body is a cross-field `equal`
realized by the link, `none` otherwise. -/
def linkOf? (p : Nat) : Option LinkRealization :=
  match (ir.predicate p).body with
  | .cross c =>
    match c.real with
    | .link L => some L
    | .mac _ => none
  | _ => none

/-- **The place of a realization public block** at input `a`, `n` inputs: a link's public values
(`linkPublics p`) at input `1`, its shape's `publics` long, at a predicate realized by the link;
every other realization public input at input `1` or later. -/
def realPubPlaceB (w : RealPub) (a n : Nat) : Bool :=
  match w with
  | .linkPublics p =>
    match ir.linkOf? p with
    | some L => a == 1 && n == L.shape.publics
    | none => false
  | _ => decide (1 ≤ a)

/-- A realization public block placed by `realPubPlaceB` starts at input `1` or later. -/
theorem one_le_of_realPubPlaceB {w : RealPub} {a n : Nat} (h : ir.realPubPlaceB w a n = true) :
    1 ≤ a := by
  unfold realPubPlaceB at h
  split at h
  · split at h
    · simp only [Bool.and_eq_true, beq_iff_eq] at h; omega
    · cases h
  · exact of_decide_eq_true h

/-- Challenge `c`. -/
def challenge (c : Nat) : Challenge := ir.challenges.getD c default

/-- Range message `r` (a default message when out of range). -/
def rangeMessage (r : Nat) : RangeMessage := ir.rangeMessages.getD r default

/-- **The range message after late value `u`**: the first range message whose `after` is `u`
(`none` if there is none). A two-pad copy `padCopy u .modularBits` reads this message's pad. -/
def rangeAfter (u : Nat) : Option (Fin ir.rangeMessages.length) :=
  ir.rangeMessages.findFinIdx? fun m => m.after == u

/-- **The cell count of a modular tail**: the size of its cells value. -/
def tailCellCount (t : ModularTail) : Nat := (ir.value t.cells).size

/-- **The byte length of a modular tail's quotient message**: its range message's bytes. -/
def tailMessageBytes (t : ModularTail) : Nat := (ir.rangeMessage t.quotient).bytes

/-- **Exactly one range message follows late value `u`**, as a check: the condition under which
`rangeAfter u` names the only range message whose `after` is `u`. -/
def rangeAfterOneB (u : Nat) : Bool := ir.rangeMessages.countP (fun m => m.after == u) == 1

/-- **A cross-field `equal` with a modular tail**: the predicate `pid`, its operands `x` (domain
`dx`) and `y` (domain `dy`), its realization and the realization's modular tail. -/
structure ModularSite where
  /-- The predicate. -/
  pid : Nat
  /-- The `x` operand's domain. -/
  dx : Nat
  /-- The `x` operand. -/
  x : Expr
  /-- The `y` operand's domain. -/
  dy : Nat
  /-- The `y` operand. -/
  y : Expr
  /-- The realization. -/
  real : MacRealization
  /-- The realization's modular tail. -/
  tail : ModularTail

/-- **The modular site of predicate `p`**: `p`'s cross-field `equal` with its modular tail;
`none` for any other predicate. -/
def modularSiteOf? (p : Nat) : Option ModularSite :=
  match (ir.predicate p).body with
  | .cross c =>
    match c.mac.tail with
    | .modular t =>
      some { pid := p, dx := c.dx, x := c.x, dy := c.dy, y := c.y, real := c.mac, tail := t }
    | .hosted _ => none
    | .twoTail _ => none
  | .equal .. | .mem .. | .mod .. => none

/-- **The modular sites of the program**, in predicate order. -/
def modularSites : List ModularSite :=
  (List.range ir.predicates.length).filterMap ir.modularSiteOf?

/-- **The modular site of range message `r`, with its size**: a modular site whose tail's quotient
message is `r`, and the fact that the message has one coordinate per bit of the site's width. -/
structure RangeSite (r : Nat) where
  /-- The modular site. -/
  site : ModularSite
  /-- The message has one coordinate per bit of the width. -/
  size_eq : (ir.rangeMessage r).size = site.real.width

/-- **The modular site of range message `r`**: the first modular site whose tail's quotient
message is `r`, when the message's size is the site's width; `none` otherwise (`rangeTailsB` and
the record check exclude that, `rangeSite?_isSome`). -/
def rangeSite? (r : Nat) : Option (ir.RangeSite r) :=
  match ir.modularSites.find? fun s => s.tail.quotient == r with
  | some s => if h : (ir.rangeMessage r).size = s.real.width then some ⟨s, h⟩ else none
  | none => none

/-- Field `f`. -/
def field (f : Nat) : FieldDecl := ir.fields.getD f default

/-- Lookup table `t`. -/
def table (t : Nat) : Table := ir.tables.getD t default

/-- Shared expression `k`: entry `k` of the shared expressions (`expr_eq_getD`), read through their
trie. -/
def expr (k : Nat) : Expr := (NatTrie.ofSeq ir.exprs).getD k default

theorem value_eq_getD (v : Nat) : ir.value v = ir.values.getD v default :=
  NatTrie.getD_ofSeq _ _ _

theorem predicate_eq_getD (p : Nat) : ir.predicate p = ir.predicates.getD p default :=
  NatTrie.getD_ofSeq _ _ _

theorem expr_eq_getD (k : Nat) : ir.expr k = ir.exprs.getD k default :=
  NatTrie.getD_ofSeq _ _ _

/-- **Value `v` by a walk of the values**: the code compiled for `value`. -/
def valueC (v : Nat) : Value := ir.values.getD v default

/-- **Predicate `p` by a walk of the predicates**: the code compiled for `predicate`. -/
def predicateC (p : Nat) : Predicate := ir.predicates.getD p default

/-- **Shared expression `k` by a walk of the shared expressions**: the code compiled for `expr`. -/
def exprC (k : Nat) : Expr := ir.exprs.getD k default

@[csimp] theorem value_csimp : @value = @valueC := by
  funext ir v
  exact value_eq_getD ir v

@[csimp] theorem predicate_csimp : @predicate = @predicateC := by
  funext ir p
  exact predicate_eq_getD ir p

@[csimp] theorem expr_csimp : @expr = @exprC := by
  funext ir k
  exact expr_eq_getD ir k

/-- Batch `b`. -/
def batch (b : Nat) : Batch := ir.batches.getD b default

/-- **Batch `b` has its pads** at `k` operands and `cells` product cells (`Batch.padsAt`); false
past the batches. -/
def batchPadsOkB (b k cells : Nat) : Bool :=
  match ir.batches[b]? with
  | some B => B.pads == B.padsAt k cells
  | none => false

theorem batchPadsOkB_iff {b k cells : Nat} (h : b < ir.batches.length) :
    ir.batchPadsOkB b k cells = true ↔ ir.batches[b].pads = ir.batches[b].padsAt k cells := by
  simp only [batchPadsOkB, List.getElem?_eq_getElem h, beq_iff_eq]

/-- Circuit `c`. -/
def circuit (c : Nat) : Circuit := ir.circuits.getD c default

/-- The field of domain `d`, `0` past the domains. -/
def domainField (d : Nat) : Nat := ((ir.domains[d]?).map (·.field)).getD 0

/-- The field of value `v`: `Value.field` for a value of a field no domain commits (the odd–odd
MAC's key powers, tag and message: a kind `Kind.allowsField` allows), its domain's field otherwise.
A value of any other kind has its domain's field whatever its `field` (validity rejects a `field` on
it, `RealizedProgram.FieldOk`). -/
def valueField (v : Nat) : Nat :=
  match (ir.value v).kind.allowsField, (ir.value v).field with
  | true, some f => f
  | _, _ => ir.domainField (ir.value v).domain

/-- The field of challenge `c`. -/
def chalField (c : Nat) : Nat := (ir.challenge c).field

/-- **Whether value `v` is the statement member `member`**: a public opaque value of no argument
named `statement.<member>` (the member decoded from its slice of the statement's bytes; the export
names a statement member's value so), or named `member` itself (a statement value the verifier
computes from a member, against which the export records the member's check, `In::check_value`). -/
def isMemberOf (member : String) (v : Nat) : Bool :=
  match (ir.value v).kind with
  | .pub (.«opaque» name []) => name == "statement." ++ member || name == member
  | _ => false

end

/-- Whether a kind is `priv`. -/
def Kind.isPriv : Kind → Bool
  | .priv => true
  | _ => false

/-- Whether a kind is a key pad. -/
def Kind.isKeyPad : Kind → Bool
  | .keyPad => true
  | _ => false

/-- Whether a value role is a realization's (`ValueRole.realization`). -/
def ValueRole.isRealization : ValueRole → Bool
  | .realization _ => true
  | .source => false

/-- The packing-tree node of a value type (`bit`, or the subfield's name); none for `Field`. -/
def VType.nodeName : VType → Option String
  | .bit => some "bit"
  | .sub E => some E
  | .field => none

end GordieHowe.RealizedProgram
