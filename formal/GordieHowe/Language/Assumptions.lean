-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Realizations.Realized
public import GordieHowe.ProofSystem.GKR.SourceCircuit
public import GordieHowe.ProofSystem.GKR.SingleHand.Layer
public import GordieHoweNative.Language.Assumptions

@[expose] public section

/-!
# GordieHowe: what a program's GKR circuits enforce

The interface between the plan's GKR circuits and the realized program (the paper's
`sec:formal-assumptions`), in two directions, both proved for every exported program from its
checked GKR certificates (`ProgramCerts.circuitsEnforce`, `ProgramCerts.circuitsAccept`):

* **soundness** (`GordieHowe.RealizedProgram.CircuitsEnforce`): for every circuit `c` of the program, a GKR source
  circuit (`GordieHowe.RealizedProgram.CircuitSource`: input dimension `d`, the source `S`, its nodes and `hfit`, the
  circuit's inputs fit) whose satisfaction, on every input vector whose public positions hold the
  verifier's public input (`GordieHowe.RealizedProgram.publicInput`) and on which the proof system's premises hold
  (`GordieHowe.RealizedProgram.InputPremises`: the bit views read the decoded words' bits), gives the meaning of every entry of the circuit
  (`GordieHowe.RealizedProgram.CircuitHolds`) at the valuation decoded from the vector (`GordieHowe.RealizedProgram.inputValuation`); and
  the source has the circuit's shape (`ShapeAtMost` at the width `GordieHowe.RealizedProgram.circuitWidth` and the
  circuit's layers);
* **completeness** (`GordieHowe.RealizedProgram.CircuitsAccept`): the honest prover only. At every
  committed assignment whose pads are zero off the late values' coordinates
  (`GordieHowe.RealizedProgram.PadsAgreeOff`), wherever the circuit's entries hold at the reader of
  an environment of the layout, the source accepts the honest input vector
  (`GordieHowe.RealizedProgram.circuitInput`).

**The meaning of a circuit** (`GordieHowe.RealizedProgram.CircuitHolds`, entry by entry, `GordieHowe.RealizedProgram.EntryHolds`): a
Boolean check or a placed predicate holds (`GordieHowe.RealizedProgram.PlacedHolds`: a field `equal`, or a `mod_q`'s
field equation); a realization circuit holds (`GordieHowe.RealizedProgram.RealHolds`: the LogUp identity of a table
group at the weights `1/(α − j)`, or the H half of a cross-field `equal`). The alignment entries
constrain filler inputs, which no value reads; they carry no meaning here.

**Decoding an input vector** (`GordieHowe.RealizedProgram.inputValuation` at the statement `x` and the run `r`): a
committed value's coordinates are read from its committed block, a bit view's from its view block,
a public value's (a statement value, a constant, a public expression, a challenge value, a message)
from its public block; a late value is the run's message minus its pad, read from its pad block.
Every other coordinate (a value no block holds, a coordinate past a block, a value bound to its
digits) is the semantics' own reading (`GordieHowe.RealizedProgram.reader`) at the realized assignment
(`GordieHowe.RealizedProgram.bindAsg`) of the committed assignment decoded from the vector
(`GordieHowe.RealizedProgram.inputAssignment`). There is no Boolean or subfield restriction on the private inputs.

The definitions are in `GordieHoweNative/Language/Assumptions.lean`
(the compiled library `GordieHoweNative`); this module has their lemmas.
-/

namespace GordieHowe.RealizedProgram

open Export

/-! ## Casts between field identifiers -/


theorem castElt_of_ne {I : Interp} {a b : ℕ} (h : a ≠ b) (x : (I a).K) :
    (castElt x : (I b).K) = 0 :=
  dif_neg h


/-! ## Input blocks -/

namespace InputBlock

/-- **The input of coordinate `i` of value `v`** in a committed or linked block of `v` holding
it. -/
def committedPos (v i : ℕ) : InputBlock → Option ℕ
  | .committed u a n => if u = v ∧ i < n then some (a + i) else none
  | .linked u a n => if u = v ∧ i < n then some (a + i) else none
  | _ => none

/-- **The input of coordinate `i` of late value `v`'s pad** in a pad block of `v` holding it. -/
def padPos (v i : ℕ) : InputBlock → Option ℕ
  | .pad u a n => if u = v ∧ i < n then some (a + i) else none
  | _ => none

/-- **The input of coordinate `i` of value `v`** in a public block of `v` holding it. -/
def pubPos (v i : ℕ) : InputBlock → Option ℕ
  | .pub u a n => if u = v ∧ i < n then some (a + i) else none
  | _ => none

/-- **The input of coordinate `i` of bit view `v`** in a view block of `v` holding it. -/
def viewPos (v i : ℕ) : InputBlock → Option ℕ
  | .view u a n => if u = v ∧ i < n then some (a + i) else none
  | _ => none

/-- **The value of public input `j`** in a public block holding it: coordinate `j − at` of the
block's value read by `pv`, or of the realization input read by `rp`. -/
def pubValue? {K : Type} (pv : ℕ → ℕ → K) (rp : RealPub → ℕ → K) (j : ℕ) : InputBlock → Option K
  | .pub u a n => if a ≤ j ∧ j < a + n then some (pv u (j - a)) else none
  | .realizationPub w a n => if a ≤ j ∧ j < a + n then some (rp w (j - a)) else none
  | _ => none

/-- **The value of private input `j`** in a block holding it: a committed coordinate read by `cv`, a
pad by `pv`, a bit view by `vv`; zero for filler and batch pads. A linked block's coordinates are
read like a committed block's. -/
def privValue? {K : Type} [Zero K] (cv pv vv : ℕ → ℕ → K) (j : ℕ) : InputBlock → Option K
  | .committed u a n => if a ≤ j ∧ j < a + n then some (cv u (j - a)) else none
  | .linked u a n => if a ≤ j ∧ j < a + n then some (cv u (j - a)) else none
  | .pad u a n => if a ≤ j ∧ j < a + n then some (pv u (j - a)) else none
  | .view u a n => if a ≤ j ∧ j < a + n then some (vv u (j - a)) else none
  | .batchPads _ a n => if a ≤ j ∧ j < a + n then some 0 else none
  | .filler a n => if a ≤ j ∧ j < a + n then some 0 else none
  | _ => none

end InputBlock

namespace Circuit

/-- The input of coordinate `i` of committed value `v` (its first committed block holding it). -/
def committedPos (c : Circuit) (v i : ℕ) : Option ℕ := c.inputs.findSome? (·.committedPos v i)

/-- The input of coordinate `i` of late value `v`'s pad. -/
def padPos (c : Circuit) (v i : ℕ) : Option ℕ := c.inputs.findSome? (·.padPos v i)

/-- The public input of coordinate `i` of value `v`. -/
def pubPos (c : Circuit) (v i : ℕ) : Option ℕ := c.inputs.findSome? (·.pubPos v i)

/-- The input of coordinate `i` of bit view `v`. -/
def viewPos (c : Circuit) (v i : ℕ) : Option ℕ := c.inputs.findSome? (·.viewPos v i)

/-- **Input `i` is public**: the constant one or a public block (`i < publicInputs`). -/
def IsPublicPos (c : Circuit) (i : ℕ) : Prop := i < c.publicInputs

instance (c : Circuit) (i : ℕ) : Decidable (c.IsPublicPos i) := inferInstanceAs (Decidable (_ < _))

end Circuit

/-- **Input `p` of a vector of `2^d` inputs**, `0` past its end. -/
def vecRead {K : Type} [Zero K] {d : ℕ} (v : Fin (2 ^ d) → K) (p : ℕ) : K :=
  if h : p < 2 ^ d then v ⟨p, h⟩ else 0

section

variable (ir : RealizedProgram) (I : Interp)

/-! ## Realization circuits -/

/-- **The value holding challenge `j`**: the first value of kind `challenge j`. -/
def chalNode (j : ℕ) : Option ℕ :=
  (List.range ir.values.length).find? fun v =>
    match (ir.value v).kind with
    | .challenge c => c == j
    | _ => false

variable {I}

/-- **The LogUp identity of group `g` of table `t`** read by `rd` (`range.lookup:<D>.<T>[.g<k>]`):
`RealizedProgram.logupAt` at `α` coordinate `0` of the value holding the table's challenge (`chalNode`):
for a range, `Range.rangeArgument` on the group's needles and histograms (`RealizedProgram.groupNeedles`,
`RealizedProgram.staticHist`, `RealizedProgram.lateHist`) at the weights `(α − j)⁻¹`; for a committed table, the
identity with its denominators cleared (`Range.committedArgument`, the C++
`assert_log_derivative_committed`, `lib/gordiehowe/compiler/log_derivative.h`), every value read in
`α`'s field; the same identity as `RealizedProgram.LogupHolds` at an environment's reader
(`logupHoldsAt_reader_iff`). Copy `redraw` of the identity reads the value holding the challenge
of that copy (`copyChal`: `α` for `none`, the second draw `j` for `some j`). True when no value
holds the challenge. -/
def LogupHoldsAt (rd : ir.Valuation I) (t g : ℕ) (redraw : Option ℕ) : Prop :=
  match ir.chalNode (ir.copyChal t redraw) with
  | some v => ir.logupAt rd t g (castElt (rd v 0)) = true
  | none => True

/-- **The value holding a challenge reads the challenge.** -/
theorem reader_chalNode (e : ir.Env I) {j v : ℕ} (hv : ir.chalNode j = some v)
    (hf : ir.valueField v = ir.chalField j) {i : ℕ} :
    (castElt (ir.reader e v i) : (I (ir.chalField j)).K) = e.chal j i := by
  have hp := List.find?_some hv
  have hk : (ir.value v).kind = .challenge j := by
    revert hp
    cases (ir.value v).kind <;> simp
  simp only [reader, fuel, read, hk]
  exact castElt_castElt_of_eq hf.symm _

/-- **The LogUp identity at an environment's reader is `RealizedProgram.LogupHolds`**, when a value of the
challenge's field holds the table's challenge. -/
theorem logupHoldsAt_reader_iff (e : ir.Env I) {t g v : ℕ} (hv : ir.chalNode (ir.alphaOf t) = some v)
    (hf : ir.valueField v = ir.chalField (ir.alphaOf t)) :
    ir.LogupHoldsAt (ir.reader e) t g none ↔ ir.LogupHolds e t g none := by
  simp only [LogupHoldsAt, copyChal, Option.getD_none, hv, LogupHolds,
    reader_chalNode (ir := ir) e hv hf]

/-- **The second copy of the LogUp identity at an environment's reader is
`RealizedProgram.LogupHolds` at the redraw**, when a value of the redraw's field holds the redraw
`j`. -/
theorem logupHoldsAt_reader_iff_redraw (e : ir.Env I) {t g j v : ℕ} (hv : ir.chalNode j = some v)
    (hf : ir.valueField v = ir.chalField j) :
    ir.LogupHoldsAt (ir.reader e) t g (some j) ↔ ir.LogupHolds e t g (some j) := by
  have hc : ∀ {a b c : ℕ} (h : a = b) (x : (I a).K),
      (castElt (castElt x : (I b).K) : (I c).K) = castElt x := by
    intro a b c h x; subst h; simp
  simp only [LogupHoldsAt, copyChal, Option.getD_some, hv, LogupHolds,
    ← reader_chalNode (ir := ir) e hv hf, hc hf]

/-- **The H half of cross-field `equal` `p` stated by the compiler's own circuit** at `rd`
(`RealCircuit.macH`, `MacRealization.ownH`): `MacHHoldsAt` at the key vector of the key form
read from the value holding the key (`chalNode`); false when no value holds the key; true when the
compiler does not state the H half by its own circuit, `p` is a link or no cross-field `equal`. -/
def MacHHolds (rd : ir.Valuation I) (p : ℕ) : Prop :=
  match (ir.predicate p).body with
  | .cross c =>
    match c.real with
    | .mac _ =>
      match c.mac.ownH, ir.chalNode c.mac.key with
      | true, some v =>
        ir.MacHHoldsAt rd c (c.mac.keys.keyVec c.mac.chunks fun i => castElt (rd v i))
      | true, none => False
      | false, _ => True
    | .link _ => True
  | _ => True

/-- **The link tree `t` of a link holds** at the link circuit's inputs: its public values `pub`
(`LinkShape.publics` of them, tree after tree), its shared bits `x`, its mask's bits `mask` and its
one-time pad `otp` (C++ `link::link_tree`). With `n_d = shared + bits` data leaves and `q = qbits`
quotient leaves, tree `t` reads its publics from `a = t · (n_d + q + 1)`: the product of its leaves
is its target `pub (a + n_d + q)`. Data leaf `i` is `1 + pub (a + i) · b_i`, `b_i` the shared bit
`i` then the tree's mask bit (from bit `t · bits` of the mask when the link is exact, from bit `0`
otherwise). Quotient leaf `j` is `pub (a + n_d + j) + (Q ^ 2 ^ j − 1) · otp (q · t + j)`, where
`Q = g ^ (M − p mod M)`, `g` the generator, `p` the odd field's characteristic and `M = 2 ^ m − 1`
the order of the binary field's group. -/
def LinkTreeHolds {K : Type*} [CommRing K] (sh : LinkShape) (g : K) (p t : ℕ)
    (pub x mask otp : ℕ → K) : Prop :=
  let nd := sh.shared + sh.bits
  let a := t * (nd + sh.qbits + 1)
  let m0 := if sh.exact then t * sh.bits else 0
  let M := 2 ^ sh.groupBits - 1
  let Q := g ^ (M - p % M)
  (∏ i ∈ Finset.range (nd + sh.qbits),
    if i < nd then 1 + pub (a + i) * (if i < sh.shared then x i else mask (m0 + (i - sh.shared)))
    else pub (a + i) + (Q ^ 2 ^ (i - nd) - 1) * otp (sh.qbits * t + (i - nd))) =
    pub (a + nd + sh.qbits)

/-- **Some public values make every link tree hold**: the target is one of them, so the public
values that are zero but for the target, the product of the leaves at them, make `LinkTreeHolds`
hold. -/
theorem exists_linkTreeHolds {K : Type*} [CommRing K] (sh : LinkShape) (g : K) (p t : ℕ)
    (x mask otp : ℕ → K) : ∃ pub, LinkTreeHolds sh g p t pub x mask otp := by
  classical
  refine ⟨fun j => if j = t * (sh.shared + sh.bits + sh.qbits + 1) + (sh.shared + sh.bits) +
      sh.qbits then ∏ i ∈ Finset.range (sh.shared + sh.bits + sh.qbits),
      (if i < sh.shared + sh.bits then (1 : K) else
        ((g ^ (2 ^ sh.groupBits - 1 - p % (2 ^ sh.groupBits - 1))) ^ 2 ^ (i - (sh.shared + sh.bits))
          - 1) * otp (sh.qbits * t + (i - (sh.shared + sh.bits)))) else 0, ?_⟩
  simp only [LinkTreeHolds]
  rw [if_true]
  refine Finset.prod_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  have hne : t * (sh.shared + sh.bits + sh.qbits + 1) + i ≠
      t * (sh.shared + sh.bits + sh.qbits + 1) + (sh.shared + sh.bits) + sh.qbits := by
    omega
  by_cases hd : i < sh.shared + sh.bits <;> simp [hd, hne]

/-- **A realization circuit holds** at `rd`: a LogUp identity (`LogupHoldsAt`), the H half of a
cross-field `equal` (`MacHHolds`). A circuit named only by its C++ name (`RealCircuit.named`) or not
modeled (`RealCircuit.unmodeled`) is given no meaning; this is the one function that reads them.

A link's tree (`RealCircuit.linkTree p t`) holds when some public values make `LinkTreeHolds` hold
at the H operand's coordinates, the mask's bits and the one-time pad. This is vacuous: the target is
one of the public values, so the public values with every other entry zero and the target the
product of the leaves always make it hold (`realHolds_linkTree`). The link's public values are not
values of the program: they are computed from A's GKR branch (`eta`, A's input weights, `mu`, the
rescalings and the masked quotients), which the run does not carry (`realPubValue`). What an
accepted link tree enforces is stated at the circuit's input vector
(`linkTreeHolds_of_linkTreeB`); its meaning at the program's values is M2's. -/
def RealHolds (rd : ir.Valuation I) : RealCircuit → Prop
  | .logup t g r => ir.LogupHoldsAt rd t g r
  | .macH p => ir.MacHHolds rd p
  | .named _ => True
  | .unmodeled _ => True
  | .linkTree p t =>
    match (ir.predicate p).body with
    | .cross c =>
      match c.real with
      | .link L =>
        ∃ pub : ℕ → (I (ir.domainField c.dx)).K,
          LinkTreeHolds L.shape ((I (ir.domainField c.dx)).decode L.generator)
            (ir.field (ir.domainField c.dy)).characteristic t pub (ir.evalWith rd c.dx c.x)
            (fun i => castElt (rd L.maskBits i)) (fun i => castElt (rd L.otp i))
      | .mac _ => True
    | _ => True

/-- **Every link tree holds** at any valuation: `RealHolds` at a link tree is vacuous
(`exists_linkTreeHolds`). -/
theorem realHolds_linkTree (rd : ir.Valuation I) (p t : ℕ) : ir.RealHolds rd (.linkTree p t) := by
  simp only [RealHolds]
  split
  · split
    · exact exists_linkTreeHolds _ _ _ _ _ _ _
    · trivial
  · trivial

/-! ## The meaning of a circuit -/

/-- **A predicate placed in a circuit holds** at `rd`: a `mod_q`'s field equation (`e = e'` in the
field, for `q = 0` or the field form; the other forms' equations are given no meaning), any other
predicate itself (`RealizedProgram.HoldsWith`). -/
def PlacedHolds (rd : ir.Valuation I) : PredBody → Prop
  | .mod d q e e' real =>
    if q = 0 ∨ real.form = .field then
      ∀ i < ir.exprLen e, ir.evalWith rd d e i = ir.evalWith rd d e' i
    else True
  | b => ir.HoldsWith rd b

/-- **A `mod_0` placed in a circuit holds** exactly when its field equation does. -/
theorem placedHolds_mod_zero_iff (rd : ir.Valuation I) (d : ℕ) (e e' : Expr)
    (real : ModRealization) : ir.PlacedHolds rd (.mod d 0 e e' real) ↔
      ∀ i < ir.exprLen e, ir.evalWith rd d e i = ir.evalWith rd d e' i := by
  simp [PlacedHolds]

/-- **An entry of a circuit's emission order holds** at `rd`: a Boolean check or a placed predicate
(`PlacedHolds`), a realization circuit (`RealHolds`); an alignment entry constrains filler inputs,
which no value reads. -/
def EntryHolds (rd : ir.Valuation I) : CircuitEntry → Prop
  | .typeCheck p => ir.PlacedHolds rd (ir.predicate p).body
  | .alignment _ => True
  | .pred p => ir.PlacedHolds rd (ir.predicate p).body
  | .realization rc => ir.RealHolds rd rc

variable (I)

/-- **The meaning of circuit `c`** at the valuation `rd`: every entry of its emission order holds
(`EntryHolds`). -/
def CircuitHolds (c : ℕ) (rd : ir.Valuation I) : Prop :=
  ∀ e ∈ (ir.circuit c).entries, ir.EntryHolds rd e

/-! ## The public input -/

/-- **A realization input's coordinate `j`** at the run `r`, in circuit `c`'s field: the weight
`1/(α − j)` of table `t`, `α` the run's challenge of the copy (`copyChal`: the table's challenge, or
the challenge of its second draw) (`0` for an input named only by its C++ name, read only by an
unmodeled circuit, or a link's publics). A link's public values are supplied by A's GKR branch
(C++ `link::encode` of `eta`, A's input weights, `mu`, the rescalings and the masked quotients),
which the run does not carry; M2 must prove they are that encoding once the run carries A's link
transcript. -/
def realPubValue (c : ℕ) (r : (ir.layout I).Run) : RealPub → ℕ → (I (ir.circField c)).K
  | .weights t w, j =>
    (castElt (ir.chalRead I r.chal (ir.copyChal t w) 0) - (j : (I (ir.circField c)).K))⁻¹
  | .named _, _ => 0
  | .unmodeled _, _ => 0
  | .linkPublics _, _ => 0

/-- **The verifier's public input `j` of circuit `c`** at the statement `x` and the run `r`: `1` at
input `0`; in a public block, the block's value read by the semantics at the zero committed
assignment (a message is the run's message), or a realization input (`realPubValue`); `0`
elsewhere. -/
def publicInput (c : ℕ) (x : ir.Valuation I) (r : (ir.layout I).Run) (j : ℕ) :
    (I (ir.circField c)).K :=
  if j = 0 then 1
  else ((ir.circuit c).inputs.findSome?
    (·.pubValue? (fun u i => castElt (ir.reader (ir.layoutEnv I x ⟨0, 0⟩ r) u i))
      (ir.realPubValue I c r) j)).getD 0

/-! ## Decoding an input vector -/

/-- **The committed assignment decoded from the inputs `w` of circuit `c`**: committed coordinates
from their committed blocks, pads from their pad blocks, `0` elsewhere. -/
def inputAssignment (c : ℕ) (w : ℕ → (I (ir.circField c)).K) : ir.Assignment I where
  val u i := (((ir.circuit c).committedPos u i).map fun p => castElt (w p)).getD 0
  pad u i := (((ir.circuit c).padPos u i).map fun p => castElt (w p)).getD 0

/-- **The valuation decoded from an input vector `v` of circuit `c`** at the statement `x` and the
run `r` (see the module docstring): committed values, bit views and public values from their
blocks; every other coordinate, a late value included (the run's message minus its pad from the
pad block), from the semantics' reader at the realized assignment of the decoded committed
assignment. -/
def inputValuation (c : ℕ) (x : ir.Valuation I) (r : (ir.layout I).Run) {d : ℕ}
    (v : Fin (2 ^ d) → (I (ir.circField c)).K) : ir.Valuation I := fun u i =>
  let base := ir.reader (ir.layoutEnv I x (ir.bindAsg (ir.inputAssignment I c (vecRead v))) r)
  let fromBlock (o : Option ℕ) := ((o.map fun p => castElt (vecRead v p)).getD (base u i))
  match (ir.value u).kind with
  | .priv => fromBlock ((ir.circuit c).committedPos u i)
  | .padCopy _ _ => fromBlock ((ir.circuit c).committedPos u i)
  | .late => base u i
  | .bits _ _ => fromBlock ((ir.circuit c).viewPos u i)
  | _ => fromBlock ((ir.circuit c).pubPos u i)

/-- **The semantics' reading of an input vector `v` of circuit `c`** at the statement `x` and the
run `r`: the reader (`reader`) at the realized assignment (`bindAsg`) of the committed assignment
decoded from `v` (`inputAssignment`). `inputValuation` reads every coordinate no block holds from
it. -/
def inputBase (c : ℕ) (x : ir.Valuation I) (r : (ir.layout I).Run) {d : ℕ}
    (v : Fin (2 ^ d) → (I (ir.circField c)).K) : ir.Valuation I :=
  ir.reader (ir.layoutEnv I x (ir.bindAsg (ir.inputAssignment I c (vecRead v))) r)

/-- **The premises the proof system gives on a circuit's input vector** `v` at the statement `x` and
the run `r`, beyond its public inputs: every bit view's inputs read the bits of the committed words
the vector decodes to (`views`: the decoded valuation `inputValuation` agrees with the semantics'
reading `inputBase` at every bit view). The packing tree gives them: a view's inputs are the
coordinates of the committed words they alias (`circuitHolds_of_treeInput`). -/
structure InputPremises (c : ℕ) (x : ir.Valuation I) (r : (ir.layout I).Run) {d : ℕ}
    (v : Fin (2 ^ d) → (I (ir.circField c)).K) : Prop where
  /-- Every bit view reads the bits of the decoded words. -/
  views : ∀ u w sel, (ir.value u).kind = .bits w sel → ∀ i,
    ir.inputValuation I c x r v u i = ir.inputBase I c x r v u i

/-- **The honest input vector of circuit `c`** at the statement `x`, the committed assignment `a`
and the run `r`: the public input (`publicInput`) at the public inputs; committed coordinates and
pads from `a`, bit views as the semantics reads them at the realized assignment; zero at filler,
batch pads and past the layout. -/
def circuitInput (c : ℕ) (x : ir.Valuation I) (r : (ir.layout I).Run) (a : ir.Assignment I)
    {d : ℕ} : Fin (2 ^ d) → (I (ir.circField c)).K := fun j =>
  if (ir.circuit c).IsPublicPos j then ir.publicInput I c x r j
  else ((ir.circuit c).inputs.findSome?
    (·.privValue? (fun u i => castElt (a.val u i)) (fun u i => castElt (a.pad u i))
      (fun u i => castElt (ir.reader (ir.layoutEnv I x (ir.bindAsg a) r) u i)) j)).getD 0

/-! ## The circuits' correspondence -/

/-- **The width bound of circuit `c`**: `⌈log₂⌉` of the larger of its wires and its inputs, so
the compiled circuit's output layer and every layer's inputs have at most `2^width` wires. -/
def circuitWidth (c : ℕ) : ℕ := Nat.clog 2 (max (ir.circuit c).wires (ir.circuit c).inputCount)

/-- **The GKR source of circuit `c`**: the input dimension `d`, the source circuit `S` over the
circuit's field, its sumcheck nodes, and `hfit`: the circuit's inputs fit in `2^d`. -/
structure CircuitSource (c : ℕ) where
  /-- The input dimension. -/
  d : ℕ
  /-- The source circuit. -/
  S : GordieHowe.GKR.LayeredCircuit (I (ir.domainField (ir.circuit c).domain)).K d
  /-- The sumcheck nodes. -/
  nodes : Sumcheck.Nodes (I (ir.domainField (ir.circuit c).domain)).K
  /-- The circuit's inputs fit. -/
  hfit : (ir.circuit c).inputCount ≤ 2 ^ d

/-- **The program's GKR circuits enforce their entries** (proved by `ProgramCerts.circuitsEnforce`;
the soundness direction of the circuits' correspondence, the paper's first and third assumptions
on the GKR circuits in `sec:formal-assumptions`): for every circuit `c`, every
statement `x` and run `r`, every input vector `v` whose public inputs are the verifier's
(`publicInput`), on which the proof system's premises hold (`InputPremises`: the bit views read the
decoded words' bits) and that satisfies the source circuit gives the meaning of every entry of `c`
(`CircuitHolds`) at the valuation decoded from `v` (`inputValuation`); and every source has the
circuit's shape (`circuitWidth`, the circuit's layers): its output and every layer's inputs have at
most `2^circuitWidth` wires; and every circuit of a domain declared single-hand has one assertion
term per gate (`uniqueSingleHand`), which bounds the single-hand GKR's weights points. The vector is
otherwise arbitrary: no Boolean or subfield restriction on the private inputs, and no condition on
the source circuit beyond its shape and, at a single-hand domain, one assertion term per gate (any
number of assertions per gate at a two-hand domain, any output dimension within the width). -/
structure CircuitsEnforce (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) : Prop where
  /-- The circuits enforce their entries. -/
  enforce : ∀ (c : Fin ir.circuits.length) (x : ir.Valuation I) (r : (ir.layout I).Run)
    (v : Fin (2 ^ (src c).d) → (I (ir.circField c)).K),
    (∀ i : Fin (2 ^ (src c).d), (ir.circuit c).IsPublicPos i → v i = ir.publicInput I c x r i) →
    ir.InputPremises I c x r v →
    (src c).S.Satisfied v → ir.CircuitHolds I c (ir.inputValuation I c x r v)
  /-- The sources have the circuits' shapes. -/
  shape : ∀ c, (src c).S.ShapeAtMost (ir.circuitWidth c) (ir.circuit c).layers
  /-- **One assertion term per gate at the single-hand form**: the source of every circuit of a
  domain declared single-hand has one assertion term per gate (as `CircuitsAccept.uniqueSingleHand`;
  vacuous at two-hand domains). -/
  uniqueSingleHand : ∀ (c : Fin ir.circuits.length) (x : DomainDecl),
    ir.domains[(ir.circuit c).domain]? = some x → x.gkr = .singleHand →
    GKR.SingleHand.AllUniqueAssertions (src c).S.circuit

/-- **Two committed assignments agree off the late values' coordinates**: their pads agree at every
coordinate that is not a coordinate of a late value. -/
def PadsAgreeOff (a a' : ir.Assignment I) : Prop :=
  ∀ u i, ¬ (u < ir.values.length ∧ ir.IsLate u ∧ i < (ir.value u).size) → a.pad u i = a'.pad u i

/-- **The program's GKR circuits accept honest inputs** (proved by `ProgramCerts.circuitsAccept`;
the completeness direction of the circuits' correspondence, the paper's second assumption on the
GKR circuits in `sec:formal-assumptions`): at every committed assignment `a` whose pads are zero off
the late values' coordinates (`PadsAgreeOff` with the zero assignment), wherever every entry of
circuit `c` holds at the reader of the layout's environment at the realized assignment
(`bindAsg`), the source accepts the honest input vector (`circuitInput`). The honest prover's
assignment, read from its cells, meets the premise: a pad cell is a coordinate of a late value.
Every circuit of a domain declared single-hand has one assertion term per gate
(`uniqueSingleHand`), which the single-hand GKR's completeness needs. -/
structure CircuitsAccept (src : ∀ c : Fin ir.circuits.length, ir.CircuitSource I c) : Prop where
  /-- The circuits accept honest inputs. -/
  accept : ∀ (c : Fin ir.circuits.length) (x : ir.Valuation I) (r : (ir.layout I).Run)
    (a : ir.Assignment I), ir.PadsAgreeOff I ⟨0, 0⟩ a →
    ir.CircuitHolds I c (ir.reader (ir.layoutEnv I x (ir.bindAsg a) r)) →
    (src c).S.Satisfied (ir.circuitInput I c x r a)
  /-- **The single-hand GKR's completeness precondition**: the source of every circuit of a
  domain declared single-hand has one assertion term per gate. -/
  uniqueSingleHand : ∀ (c : Fin ir.circuits.length) (x : DomainDecl),
    ir.domains[(ir.circuit c).domain]? = some x → x.gkr = .singleHand →
    GKR.SingleHand.AllUniqueAssertions (src c).S.circuit

/-! ## Public values do not read the committed assignment -/

variable {ir I}

/-- **A value reading nothing of the committed assignment reads the same at two assignments**
whose pads agree off the late values' coordinates (a message is its run's message). -/
theorem read_eq_of_pubB {x : ir.Valuation I} {r : (ir.layout I).Run} {a a' : ir.Assignment I}
    (ha : ir.PadsAgreeOff I a a') :
    ∀ n v, ir.pubB n v = true →
      ir.read (ir.layoutEnv I x a r) n v = ir.read (ir.layoutEnv I x a' r) n v
  | 0, _, _ => rfl
  | n + 1, v, h => by
    funext i
    rcases hk : (ir.value v).kind with _ | ⟨_ | ⟨name, args⟩ | e⟩ | es | c | _ | ⟨w, sel⟩ | ⟨u, m⟩ |
      u <;> simp only [pubB, hk, Bool.false_eq_true] at h <;>
      simp only [read, hk, layoutEnv]
    case pub.opaque =>
      have hargs : args.map (fun u j => (I (ir.valueField u)).toNat
            (ir.read (ir.layoutEnv I x a r) n u j)) =
          args.map (fun u j => (I (ir.valueField u)).toNat (ir.read (ir.layoutEnv I x a' r) n u j)) :=
        List.map_congr_left fun u hu => by
          rw [read_eq_of_pubB ha n u (List.all_eq_true.1 h u hu)]
      simp only [layoutEnv] at hargs
      rw [hargs]
    case pub.expr =>
      exact congrFun (evalE_congr fun u hu => read_eq_of_pubB ha n u (List.all_eq_true.1 h u hu)) i
    case message =>
      rw [decide_eq_true_iff] at h
      by_cases hi : i < (ir.value u).size
      · rw [if_pos ⟨h.1, h.2, hi⟩, if_pos ⟨h.1, h.2, hi⟩, sub_add_cancel, sub_add_cancel]
      · rw [if_neg fun h' => hi h'.2.2, if_neg fun h' => hi h'.2.2,
          ha u i fun h' => hi h'.2.2]

/-- **The reader at a value reading nothing of the committed assignment** is the same at two
assignments whose pads agree off the late values' coordinates. -/
theorem reader_eq_of_pubB {x : ir.Valuation I} {r : (ir.layout I).Run} {a a' : ir.Assignment I}
    (ha : ir.PadsAgreeOff I a a') {v : ℕ} (h : ir.pubB ir.fuel v = true) :
    ir.reader (ir.layoutEnv I x a r) v = ir.reader (ir.layoutEnv I x a' r) v :=
  read_eq_of_pubB ha _ v h

end

end GordieHowe.RealizedProgram
