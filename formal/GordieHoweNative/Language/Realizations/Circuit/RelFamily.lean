-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.Realizations.Circuit.RelTable

/-!
# GordieHowe: the compiled definitions of `GordieHowe.Language.Realizations.Circuit.RelFamily`

The definitions of `GordieHowe.Language.Realizations.Circuit.RelFamily` that the certificate checkers run, and the
facts their bodies use, in the Mathlib-free library `GordieHoweNative`, which Lake compiles to
a shared library (`precompileModules`): native mode runs the checkers as compiled code. The
declarations keep their names. Their lemmas are in
`GordieHowe/Language/Realizations/Circuit/RelFamily.lean`, which imports this module.
-/

local notation "ℕ" => Nat

public section

namespace GordieHowe.GKR.Rel

open GordieHowe.RealizedProgram (PTree teW)

/-- **The first leaf of fraction `i`'s span**, with `fuel` levels: a leaf (`i < n`) itself, an inner
node its left kid's first leaf. `T` holds the inner nodes. -/
@[expose] def fracLo (T : PTree Frac) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | f + 1, i => cond (Nat.blt i n) i (fracLo T n f (T.get (i - n)).l)

/-- **One past the last leaf of fraction `i`'s span**, with `fuel` levels. -/
@[expose] def fracHi (T : PTree Frac) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i + 1
  | f + 1, i => cond (Nat.blt i n) (i + 1) (fracHi T n f (T.get (i - n)).r)

/-- **Inner node `k` of a tree of `n` leaves is well placed**: its kids lie below it (fraction
`n + k`), and the left kid's span ends where the right kid's begins. -/
@[expose] def fracNodeOkB (T : PTree Frac) (n : ℕ) (f : Frac) (k : ℕ) : Bool :=
  Nat.blt f.l (n + k) && Nat.blt f.r (n + k) &&
    Nat.beq (fracHi T n (n + k) f.l) (fracLo T n (n + k) f.r)

/-- **The tree is well formed**: at least one leaf, every inner node well placed, and the root (the
last fraction) spanning every leaf. -/
@[expose] def FracTree.okB (tr : FracTree) : Bool :=
  let n := tr.dens.length
  let m := tr.inner.length
  let T := PTree.ofList tr.inner
  Nat.blt 0 n && tr.inner.zipIdx.all (fun p => fracNodeOkB T n p.1 p.2) &&
    Nat.beq (fracLo T n (n + m) (n + m - 1)) 0 && Nat.beq (fracHi T n (n + m) (n + m - 1)) n

/-- **The fractions by index**: per leaf no numerator (one) and its denominator, then per inner node
its numerator and denominator. -/
@[expose] def FracTree.fracs (tr : FracTree) : PTree (Option Wire × Wire) :=
  PTree.ofList (tr.dens.map (fun d => (none, d)) ++ tr.inner.map fun f => (some f.num, f.den))

/-- **`n_a · d_b`** over the fractions `F`: `d_b` alone when `a`'s numerator is one. -/
@[expose] def fracTerm (F : PTree (Option Wire × Wire)) (a b : ℕ) : TE :=
  match (F.get a).1 with
  | none => teW (F.get b).2
  | some na => .mul (teW na) (teW (F.get b).2)

/-- **The cuts of the inner nodes**: the numerator against `n_l·d_r + n_r·d_l`, the denominator
against `d_l·d_r`. -/
@[expose] def FracTree.cuts (tr : FracTree) : List (Wire × TE) :=
  let F := tr.fracs
  tr.inner.flatMap fun f =>
    [(f.num, .add (fracTerm F f.l f.r) (fracTerm F f.r f.l)),
     (f.den, .mul (teW (F.get f.l).2) (teW (F.get f.r).2))]

/-- **The root's numerator and denominator** as tree expressions (a leaf root's numerator: one). -/
@[expose] def FracTree.rootTE (tr : FracTree) : TE × TE :=
  let x := tr.fracs.get (tr.dens.length + tr.inner.length - 1)
  (match x.1 with
    | none => .const 1
    | some w => teW w, teW x.2)

/-- **The first leaf of node `i`'s span** in a link's product tree, with `fuel` levels: a leaf
(`i < n`) itself, an inner node its left kid's first leaf. `T` holds the inner nodes. -/
@[expose] def linkLo (T : PTree LinkProd) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | f + 1, i => cond (Nat.blt i n) i (linkLo T n f (T.get (i - n)).l)

/-- **One past the last leaf of node `i`'s span** in a link's product tree, with `fuel` levels. -/
@[expose] def linkHi (T : PTree LinkProd) (n : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i + 1
  | f + 1, i => cond (Nat.blt i n) (i + 1) (linkHi T n f (T.get (i - n)).r)

/-- **Inner node `k` of a product tree of `n` leaves is well placed**: its kids lie below it (node
`n + k`), and the left kid's span ends where the right kid's begins. -/
@[expose] def linkNodeOkB (T : PTree LinkProd) (n : ℕ) (f : LinkProd) (k : ℕ) : Bool :=
  Nat.blt f.l (n + k) && Nat.blt f.r (n + k) &&
    Nat.beq (linkHi T n (n + k) f.l) (linkLo T n (n + k) f.r)

/-- **The product tree is well formed**: at least one leaf, every inner node well placed, and the
root (the last node) spanning every leaf. -/
@[expose] def LinkProdTree.okB (tr : LinkProdTree) : Bool :=
  let n := tr.leaves.length
  let m := tr.inner.length
  let T := PTree.ofList tr.inner
  Nat.blt 0 n && tr.inner.zipIdx.all (fun p => linkNodeOkB T n p.1 p.2) &&
    Nat.beq (linkLo T n (n + m) (n + m - 1)) 0 && Nat.beq (linkHi T n (n + m) (n + m - 1)) n

/-- **The wires of a product tree's nodes by index**: the leaves', then the inner nodes'. -/
@[expose] def LinkProdTree.wires (tr : LinkProdTree) : PTree Wire :=
  PTree.ofList (tr.leaves ++ tr.inner.map (·.out))

/-- **The cuts of a product tree's inner nodes**: each product against its kids' product. -/
@[expose] def LinkProdTree.cuts (tr : LinkProdTree) : List (Wire × TE) :=
  let W := tr.wires
  tr.inner.map fun f => (f.out, .mul (teW (W.get f.l)) (teW (W.get f.r)))

/-- **The root's wire** of a product tree: its last node's. -/
@[expose] def LinkProdTree.root (tr : LinkProdTree) : Wire :=
  tr.wires.get (tr.leaves.length + tr.inner.length - 1)

end GordieHowe.GKR.Rel

namespace GordieHowe.RealizedProgram

open GordieHowe.GKR.Certificate GordieHowe.GKR.Fold GordieHowe.Twin
open GordieHowe.GKR.Rel (Wire TE EntryCert Assert Frac FracTree LogupCert MacHCert FamCert relOkE
  LinkTreeCert LinkProdTree)

/-- **Wire `i` of table node `k`.** -/
@[expose] def wireAt (E : ETable) (k i : ℕ) : Wire := (E.get k).wires.getD i default

/-- **Table node `k`'s wires as a positional tree**, with their count: read many times, a node's wires are
looked up by key (`wireAtT`), not walked as a list. -/
@[expose] def wiresT (E : ETable) (k : ℕ) : PTree Wire × ℕ :=
  (PTree.ofList (E.get k).wires, (E.get k).wires.length)

/-- **Wire `i` of a node's wire tree** (the default past its count). -/
@[expose] def wireAtT (T : PTree Wire × ℕ) (i : ℕ) : Wire := cond (Nat.blt i T.2) (T.1.get i) default

/-- **The needle coordinates of a group**: per member, in order, its node `y` and each coordinate
`first, …, first + count − 1` it reads. -/
@[expose] def needleCoords (ms : List Member) (ys : List ℕ) : List (ℕ × ℕ) :=
  (ms.zip ys).flatMap fun p => (List.range (Member.count p.1)).map fun j =>
    (p.2, Member.first p.1 + j)

/-- **The needles' wires of a group**: per member, its node's wires at its coordinates, read through
the node's wire tree (`needleCoords`' wires, `needleWires_eq`). -/
@[expose] def needleWires (E : ETable) (ms : List Member) (ys : List ℕ) : List Wire :=
  (ms.zip ys).flatMap fun p =>
    let T := wiresT E p.2
    (List.range (Member.count p.1)).map fun j => wireAtT T (Member.first p.1 + j)

section

variable (ir : RealizedProgram)

/-- **The histogram values of group `g` of table `t`**: the static, then the late one, the present
ones. -/
@[expose] def histVals (t g : ℕ) : List ℕ :=
  [(ir.groupOf t g).staticMult, (ir.groupOf t g).lateMult].filterMap id

/-- **Whether table `t`'s rows are a range.** -/
@[expose] def rangeRowsB (t : ℕ) : Bool :=
  match (ir.table t).rows with
  | .range _ => true
  | _ => false

/-- **Every challenge's value lies in the challenge's field** (a sweep of the values). -/
@[expose] def chalFieldsB : Bool :=
  (List.range ir.values.length).all fun v =>
    match (ir.value v).kind with
    | .challenge j => Nat.beq (ir.valueField v) (ir.chalField j)
    | _ => true

variable (c : ℕ) (ar : CodeArith) (cd : CircuitData)

/-- **The cuts of a range LogUp entry** (group `g` of table `t`): per needle coordinate, its leaf's
denominator against `α − needle`; the fraction tree's inner nodes; the sum against the histograms'
coordinates times the weights' inputs. -/
@[expose] def logupCuts (t g : ℕ) (lc : LogupCert) : List (Wire × TE) :=
  let E := cd.table
  let aT := teW (wireAt E lc.alpha 0)
  let leaves := (lc.tree.dens.zip (needleCoords (ir.members t g) lc.needles)).map fun p =>
    (p.1, TE.add aT (.scale cd.neg1 (teW (wireAt E p.2.1 p.2.2))))
  let a := ((ir.circuit c).inputs.getD lc.weights default).first
  let sumT := TE.sumL (lc.hists.flatMap fun h =>
    (List.range (E.get h).len).map fun j => TE.mul (teW (wireAt E h j)) (.wire 0 1 (a + j)))
  leaves ++ lc.tree.cuts ++ [(lc.sum, sumT)]

/-- **The assertion item of a range LogUp entry**: `N − D·S` at its one assertion pair. -/
@[expose] def logupItem (lc : LogupCert) (as : List Assert) : ℕ × ℕ × TE :=
  let a := as.headD default
  (a.Z, a.U, .add lc.tree.rootTE.1 (.scale cd.neg1 (.mul lc.tree.rootTE.2 (teW lc.sum))))

/-- **The guards of a range LogUp entry** of copy `w` (`none`: at the table's challenge; `some j`:
at the challenge `j` of its second draw): each pointer of the record against the printed program
(see the module docstring); the copy is one the program draws (`copyOkB`), its challenge node holds
the copy's challenge (`copyChal`) and its weights block is the copy's. A table whose rows are not a
range is refused through its groups' entries (`rangeRowsB`): a table with no group has no such
entry, asserts nothing and passes. -/
@[expose] def logupGuardE (k t g : ℕ) (w : Option ℕ) (lc : LogupCert) (as : List Assert) :
    Except CertFailure Unit :=
  let E := cd.table
  let env := cd.env ar
  let T := ir.tableSize t
  let fail (r : FamReason) : CertFailure := ⟨k, 0, .family r⟩
  seqE (guardE (Nat.blt t ir.tables.length && Nat.blt g (ir.groupCountOf t) && ir.rangeRowsB t &&
      Nat.beq (ir.chalField (ir.alphaOf t)) (ir.circField c) && ir.copyOkB t w) (fail .kind))
    (seqE (guardE (Nat.blt lc.alpha E.size && (E.get lc.alpha).cut &&
        Nat.ble 1 (E.get lc.alpha).len &&
        match (E.get lc.alpha).node with
        | .value u _ =>
          Nat.blt u ir.values.length && Nat.beq (ir.valueField u) (ir.circField c) &&
            E.eqB env lc.alpha (.leaf u) &&
            match (ir.value u).kind with
            | .challenge j => Nat.beq j (ir.copyChal t w)
            | _ => false
        | _ => false) (fail .alpha))
      (seqE (guardE (Nat.beq lc.needles.length (ir.members t g).length &&
          ((ir.members t g).zip lc.needles).all fun p =>
            Nat.blt p.2 E.size && (E.get p.2).cut &&
              E.eqB env p.2 (ir.needleExpr (Member.pred p.1) (Member.needle p.1)) &&
              Nat.ble (Member.first p.1 + Member.count p.1) (E.get p.2).len) (fail .needles))
        (seqE (guardE (Nat.beq lc.hists.length (ir.histVals t g).length &&
            ((ir.histVals t g).zip lc.hists).all fun p =>
              Nat.blt p.1 ir.values.length && Nat.blt p.2 E.size && (E.get p.2).cut &&
                E.eqB env p.2 (.leaf p.1) && Nat.beq (E.get p.2).len (ir.value p.1).size &&
                Nat.ble (ir.value p.1).size T) (fail .hists))
          (seqE (guardE (Nat.blt lc.weights (ir.circuit c).inputs.length &&
              match (ir.circuit c).inputs.getD lc.weights default with
              | .realizationPub (.weights t' w') a n =>
                Nat.beq t' t && w' == w && Nat.beq n T && Nat.ble 1 a &&
                  Nat.ble (a + n) (ir.circuit c).publicInputs
              | _ => false) (fail .weights))
            (seqE (guardE (Nat.beq lc.tree.dens.length (ir.groupCount t g) && lc.tree.okB)
                (fail .tree))
              (guardE (Nat.beq as.length 1) (fail .asserts)))))))

/-- **A range LogUp entry of copy `w` checks**, as its twin: its guards, its cuts, its item. -/
@[expose] def logupE (k t g : ℕ) (w : Option ℕ) (lc : LogupCert) (as : List Assert) :
    Except CertFailure Unit :=
  seqE (ir.logupGuardE c ar cd k t g w lc as)
    (seqE (mapE (fun r => ⟨k, 0, .rel r⟩)
      (relOkE cd.w cd.dag cd.consts ar (ir.logupCuts c cd t g lc) []))
      (mapE (fun r => ⟨k, 0, .rel r⟩) (relOkE cd.w cd.dag cd.consts ar [] [logupItem cd lc as])))

/-- **The assertion item of a MAC H entry**: `U − Σ_c chunk_c · r_c` at its one assertion pair. -/
@[expose] def macHItem (mc : MacHCert) (as : List Assert) : ℕ × ℕ × TE :=
  let a := as.headD default
  (a.Z, a.U, .add (teW (wireAt cd.table mc.tag 0)) (.scale cd.neg1 (TE.sumL
    (mc.chunks.zipIdx.map fun q => TE.mul (teW q.1) (teW (wireAt cd.table mc.powers q.2))))))

/-- **The guards of a MAC H entry**: each pointer of the record against the printed program (see
the module docstring). -/
@[expose] def macHGuardE (k p : ℕ) (mc : MacHCert) (as : List Assert) : Except CertFailure Unit :=
  let E := cd.table
  let env := cd.env ar
  let fail (r : FamReason) : CertFailure := ⟨k, 0, .family r⟩
  match (ir.predicate p).body with
  | .cross ⟨dx, x, _, _, _, .mac real⟩ =>
    seqE (guardE (Nat.blt p ir.predicates.length && real.ownH &&
        Nat.beq dx (ir.circuit c).domain && Nat.beq real.macField (ir.circField c) &&
        Nat.blt real.macField ir.fields.length && Nat.blt 1 (ir.charOf real.macField)) (fail .kind))
      (seqE (guardE (Nat.blt mc.powers E.size && (E.get mc.powers).cut &&
          Nat.ble real.chunks (E.get mc.powers).len &&
          match (E.get mc.powers).node with
          | .value r _ => E.eqB env mc.powers (.leaf r) &&
              ir.macWeightsB r real
          | _ => false) (fail .powers))
        (seqE (guardE (Nat.blt mc.tag E.size && (E.get mc.tag).cut &&
            Nat.ble 1 (E.get mc.tag).len &&
            E.eqB env mc.tag (.leaf real.tag) && ir.macTagB real) (fail .tag))
          (seqE (guardE (Nat.blt mc.bits E.size && (E.get mc.bits).cut &&
              Nat.beq (E.get mc.bits).len (real.chunks * real.width) &&
              ir.zeroPadB (ir.domainField dx) (real.chunks * real.width) (E.print env mc.bits) x)
              (fail .bits))
            (seqE (guardE (Nat.beq mc.chunks.length real.chunks) (fail .chunks))
              (guardE (Nat.beq as.length 1) (fail .asserts))))))
  | _ => .error (fail .kind)

/-- **The quotient leaves' coefficients of a link** with characteristic `p` (C++
`link::quotient_coefficients`): the codes of `Q ^ (2 ^ j) − 1`, `j < qbits`, where
`Q = g ^ (M − p mod M)`, `g` the link's generator and `M = 2 ^ m − 1` the order of the binary
field's group (`codePow`). -/
@[expose] def linkQuotCoefs (L : LinkRealization) (p : ℕ) : List ℕ :=
  let M := 2 ^ L.shape.groupBits - 1
  let q := codePow ar L.generator (M - p % M)
  (List.range L.shape.qbits).map fun j => ar.add (codePow ar q (2 ^ j)) cd.neg1

/-- **The cuts of tree `t` of link `L`'s circuit** at the input blocks of `lt` (C++
`link::link_tree`): data leaf `i` against `1 + pub_i · b_i` (`b_i` shared bit `i`, then the
tree's mask bits), quotient leaf `j` against `pub_j + qc_j · o_j` (`o_j` the tree's pad bit `j`),
and the inner nodes' products. -/
@[expose] def linkTreeCuts (L : LinkRealization) (p t : ℕ) (lt : LinkTreeCert) :
    List (Wire × TE) :=
  let ins := (ir.circuit c).inputs
  let sh := L.shape
  let nd := sh.shared + sh.bits
  let a := (ins.getD lt.pub default).first + t * (nd + sh.qbits + 1)
  let s0 := (ins.getD lt.shared default).first
  let m0 := (ins.getD lt.maskBits default).first + cond sh.exact (t * sh.bits) 0
  let o0 := (ins.getD lt.otp default).first + sh.qbits * t
  let qc := linkQuotCoefs ar cd L p
  let leaves := lt.tree.leaves.zipIdx.map fun q =>
    (q.1, cond (Nat.blt q.2 nd)
      (TE.add (.const 1) (.mul (.wire 0 1 (a + q.2))
        (.wire 0 1 (cond (Nat.blt q.2 sh.shared) (s0 + q.2) (m0 + (q.2 - sh.shared))))))
      (TE.add (.wire 0 1 (a + q.2)) (.scale (qc.getD (q.2 - nd) 0) (.wire 0 1 (o0 + (q.2 - nd))))))
  leaves ++ lt.tree.cuts

/-- **The assertion item of tree `t` of link `L`**: the root minus the tree's target public. -/
@[expose] def linkTreeItem (L : LinkRealization) (t : ℕ) (lt : LinkTreeCert) (as : List Assert) :
    ℕ × ℕ × TE :=
  let a := as.headD default
  let sh := L.shape
  let nl := sh.shared + sh.bits + sh.qbits
  let pa := ((ir.circuit c).inputs.getD lt.pub default).first + t * (nl + 1)
  (a.Z, a.U, .add (teW lt.tree.root) (.scale cd.neg1 (.wire 0 1 (pa + nl))))

/-- **The link realizing predicate `p` from circuit `c`'s side**, with the characteristic of its
odd field: `p` a cross-field `equal` of the circuit's domain realized by a link whose circuit is
`c`. -/
@[expose] def linkOfCirc? (p : ℕ) : Option (LinkRealization × ℕ) :=
  match (ir.predicate p).body with
  | .cross ⟨dx, _, dy, _, _, .link L⟩ =>
    cond (Nat.blt p ir.predicates.length && Nat.beq dx (ir.circuit c).domain &&
        Nat.beq L.circuit c && Nat.blt dy ir.domains.length)
      (some (L, ir.charOf (ir.domainField dy))) none
  | _ => none

/-- **The guards of tree `t` of the link realizing `p`**: the link is the circuit's
(`linkOfCirc?`) and `t` one of its trees; the record's input blocks are the link's publics (from
input `1`, `trees · (n + 1)` long, `n` the leaves of a tree), its shared bits, its mask's bits and
its one-time pad; the product tree has one leaf per data and quotient leaf and is well formed; one
assertion pair. -/
@[expose] def linkTreeGuardE (k p t : ℕ) (lt : LinkTreeCert) (as : List Assert) :
    Except CertFailure Unit :=
  let fail (r : FamReason) : CertFailure := ⟨k, 0, .family r⟩
  let ins := (ir.circuit c).inputs
  match ir.linkOfCirc? c p with
  | none => .error (fail .kind)
  | some (L, _) =>
    let sh := L.shape
    let nl := sh.shared + sh.bits + sh.qbits
    seqE (guardE (Nat.blt t sh.trees) (fail .kind))
      (seqE (guardE (Nat.blt lt.pub ins.length && Nat.blt lt.shared ins.length &&
          Nat.blt lt.maskBits ins.length && Nat.blt lt.otp ins.length &&
          (match ins.getD lt.pub default with
           | .realizationPub (.linkPublics p') a n =>
             Nat.beq p' p && Nat.beq n (sh.trees * (nl + 1)) && Nat.ble 1 a &&
               Nat.ble (a + n) (ir.circuit c).publicInputs
           | _ => false) &&
          (match ins.getD lt.shared default with
           | .linkShared p' _ n => Nat.beq p' p && Nat.beq n sh.shared
           | _ => false) &&
          (match ins.getD lt.maskBits default with
           | .committed u _ n => Nat.beq u L.maskBits && Nat.beq n (sh.coords * sh.bits)
           | _ => false) &&
          (match ins.getD lt.otp default with
           | .committed u _ n => Nat.beq u L.otp && Nat.beq n (sh.trees * sh.qbits)
           | _ => false)) (fail .linkBlocks))
        (seqE (guardE (Nat.beq lt.tree.leaves.length nl && lt.tree.okB) (fail .tree))
          (guardE (Nat.beq as.length 1) (fail .asserts))))

/-- **An alignment entry's pairs read its filler block** `b`, in order: `n` pairs, pair `i` reading
input `a + i` of the block `.filler a n`. -/
@[expose] def fillerGuardB (n b : ℕ) (as : List Assert) : Bool :=
  Nat.blt b (ir.circuit c).inputs.length &&
    match (ir.circuit c).inputs.getD b default with
    | .filler a n' => Nat.beq n' n && Nat.beq as.length n &&
        as.zipIdx.all fun q => Nat.beq q.1.U (a + q.2)
    | _ => false

/-- **`logupCuts`, its wires read by key**: the needles' and the histograms' wires through their
nodes' wire trees (`logupCutsT_eq`). -/
@[expose] def logupCutsT (t g : ℕ) (lc : LogupCert) : List (Wire × TE) :=
  let E := cd.table
  let aT := teW (wireAt E lc.alpha 0)
  let leaves := (lc.tree.dens.zip (needleWires E (ir.members t g) lc.needles)).map fun p =>
    (p.1, TE.add aT (.scale cd.neg1 (teW p.2)))
  let a := ((ir.circuit c).inputs.getD lc.weights default).first
  let sumT := TE.sumL (lc.hists.flatMap fun h =>
    let T := wiresT E h
    (List.range (E.get h).len).map fun j => TE.mul (teW (wireAtT T j)) (.wire 0 1 (a + j)))
  leaves ++ lc.tree.cuts ++ [(lc.sum, sumT)]

/-- **`macHCuts`, the operand's wires read by key** (`macHCutsT_eq`). -/
@[expose] def macHCutsT (p : ℕ) (mc : MacHCert) : List (Wire × TE) :=
  match (ir.predicate p).body with
  | .cross ⟨_, _, _, _, _, .mac real⟩ =>
    let w := real.width
    let G := PTree.ofList (powList ar 2 w 1)
    let B := wiresT cd.table mc.bits
    mc.chunks.zipIdx.map fun q =>
      (q.1, TE.sumL ((List.range w).map fun i =>
        TE.scale (G.get i) (teW (wireAtT B (q.2 * w + i)))))
  | _ => []

/-- **The family cuts of entry `k`**: a range LogUp's, a MAC H's, a link tree's; none for any
other entry. Wires are read by key (`logupCutsT`, `macHCutsT`), so a slice's cost does not grow with
its offset. A LogUp entry's cuts ignore its copy on purpose: they are the group's, the same for both copies; the
copy is checked by the entry's guard (`logupGuardE`, used by `logupAt_of_logupB`). -/
@[expose] def famCuts (k : ℕ) : List (Wire × TE) :=
  match (ir.circuit c).entries.getD k default, (cd.entries.getD k default).fam with
  | .realization (.logup t g _), some (.logup lc) => ir.logupCutsT c cd t g lc
  | .realization (.macH p), some (.macH mc) => ir.macHCutsT ar cd p mc
  | .realization (.linkTree p t), some (.linkTree lt) =>
    match ir.linkOfCirc? c p with
    | some (L, q) => ir.linkTreeCuts c ar cd L q t lt
    | none => []
  | _, _ => []

/-- **The head of a family entry `k`** with family record `f`: the guards, and the relational
check of its assertion items (an alignment entry's pairs read their inputs). -/
@[expose] def famHeadE (k : ℕ) (f : FamCert) : Except CertFailure Unit :=
  let en := cd.entries.getD k default
  let rel (zs : List (ℕ × ℕ × TE)) : Except CertFailure Unit :=
    mapE (fun r => ⟨k, 0, .rel r⟩) (relOkE cd.w cd.dag cd.consts ar [] zs)
  match (ir.circuit c).entries.getD k default, f with
  | .alignment n, .alignment b =>
    seqE (guardE (ir.fillerGuardB c n b en.asserts) ⟨k, 0, .family .filler⟩)
      (rel (en.asserts.map fun a => (a.Z, a.U, .wire 0 1 a.U)))
  | .realization (.logup t g w), .logup lc =>
    seqE (ir.logupGuardE c ar cd k t g w lc en.asserts) (rel [logupItem cd lc en.asserts])
  | .realization (.macH p), .macH mc =>
    seqE (ir.macHGuardE c ar cd k p mc en.asserts) (rel [macHItem cd mc en.asserts])
  | .realization (.linkTree p t), .linkTree lt =>
    match ir.linkOfCirc? c p with
    | some (L, _) =>
      seqE (ir.linkTreeGuardE c k p t lt en.asserts) (rel [ir.linkTreeItem c cd L t lt en.asserts])
    | none => .error ⟨k, 0, .family .kind⟩
  | _, _ => .error ⟨k, 0, .family .kind⟩

/-- **Family cuts `s, …, s + n − 1` of entry `k`** (`n = 0`: every cut from `s` on), accepted by the
relational check: a large family is checked in slices. -/
@[expose] def famSliceE (k s n : ℕ) : Except CertFailure Unit :=
  let cs := ir.famCuts c ar cd k
  mapE (fun r => ⟨k, s, .rel r⟩)
    (relOkE cd.w cd.dag cd.consts ar (cond (Nat.beq n 0) (cs.drop s) ((cs.drop s).take n)) [])

end

end GordieHowe.RealizedProgram
