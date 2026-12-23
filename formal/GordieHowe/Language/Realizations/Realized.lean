-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Realizations.MAC
public import GordieHowe.Language.Realizations.MACKeys
public import GordieHowe.Language.Realizations.ModularMac
public import GordieHowe.Language.Realizations.CommittedLookup
public import GordieHowe.Language.RealizedProgram.Protocol
public import GordieHoweNative.Language.Realizations.Realized
public import GordieHowe.Language.Realizations.Link

@[expose] public section

/-!
# GordieHowe: the realized semantics of the plan's program

The realization step of the plan-level theorem (phase 3, stage A) lowers the program's predicates
(`GordieHowe.RealizedProgram.Pred`, `GordieHowe/Language/RealizedProgram/Semantics.lean`) to the constraint the proof system enforces, on
the same committed assignment. This file states that constraint and its events.

* **Group membership** (`Member`, `GordieHowe.RealizedProgram.members`): each table group's LogUp sum reads the
  coordinates `[first, first + count)` of needle `needle` of the `in` predicate `pred`, its members
  in sum order (`TableGroup.members`).
* **The LogUp identity of a group** (`GordieHowe.RealizedProgram.LogupHolds`, `GordieHowe.RealizedProgram.logupAt`): for a range table
  `[0, T)`, `Range.rangeArgument` on the group's needles (`GordieHowe.RealizedProgram.groupNeedles`), its static
  histogram and its late histogram (`GordieHowe.RealizedProgram.histRead`), at the verifier's weights `(α − j)⁻¹`
  (`Range.logupTcoef`); for any other table, whose rows are the coordinates of a value or of an
  expression (`GordieHowe.RealizedProgram.tableRow`), the identity with its denominators cleared (`Range.committedArgument`),
  its counts the two histograms' sum. `α` is the table's challenge (`GordieHowe.RealizedProgram.alphaOf`). Every value
  is read in `α`'s field.
* **The realized semantics** (`GordieHowe.RealizedProgram.RealizedAt`): every field `equal` holds (source and
  realization rows, type checks), every `mod_0` has its field equation `e = e'` (the integer
  equality follows from the sides' intervals, `GordieHowe/Language/Realizations/RealizeInteger.lean`), every
  group's LogUp identity holds, every node-typed value lies in its type, and the H half of every
  hosted cross-field `equal` the compiler states by its own circuit holds (`GordieHowe.RealizedProgram.MacHHoldsAt`: the tag
  is `Σ_c β^(c+1) · chunk_c(X_H)`). A `mod_q` in the one-digit or the digit form needs no field: its
  quotient (top digit) is derived from the sides, so its field equation holds at every reader, and
  its ranges are `in`s of the program. `GordieHowe.RealizedProgram.Realized` is the constraint of the layout, at the
  realized assignment (`GordieHowe.RealizedProgram.bindAsg`: a value bound to its digits read through them).
* **The events** (`GordieHowe.RealizedProgram.RealEvent`): at a table's challenge `α`, `α` is a root of the lookup
  polynomial of one of the table's groups (`GordieHowe.RealizedProgram.LookupEvent`, `Range.lookupEvent`,
  `Range.committedEvent`); at a MAC's key, the key form's bad event at the MAC's two sides
  (`GordieHowe.RealizedProgram.MacEvent`, `GordieHowe.RealizedProgram.MacBad`,
  `GordieHowe.RealizedProgram.macSides`: per tail, each side's chunks with its pad).
  Their error at challenge `j` is `GordieHowe.RealizedProgram.realError`, a sum over the groups at `j` of
  `(N_g + T − 1)/(|F| − tmax)` and over the MACs keyed by `j` of their key form's numerator over `|F| − tmax`
  (`GordieHowe.RealizedProgram.realErrorTerms`).
* **Sampled environments** (`GordieHowe.RealizedProgram.Env.Sampled`): every challenge coordinate is a value of its
  sampler, as in the layout's environments (`GordieHowe.RealizedProgram.layoutEnv_sampled`); the lookup challenge then
  avoids the table values by its type (`Range.LookupChallenge`).

The definitions are in `GordieHoweNative/Language/Realizations/Realized.lean`
(the compiled library `GordieHoweNative`); this module has their lemmas.
-/

namespace GordieHowe.RealizedProgram

open Export Range IOP
open scoped NNReal ENNReal

/-! ## Group membership -/

section

variable (ir : RealizedProgram)

/-! ## The data of a lookup -/

variable {I : Interp}

/-- **The coordinates of a member** in field `f`, reading values by `rd`: coordinates
`first, …, first + count − 1` of its needle. -/
def memberVals (rd : ir.Valuation I) (f : ℕ) (m : Member) : List (I f).K :=
  (List.range m.count).map fun c => ir.evalE rd f (ir.needleExpr m.pred m.needle) (m.first + c)

/-- **The needles of group `g` of table `t`** in field `f`, reading values by `rd`: its members'
coordinates in sum order. -/
def groupNeedles (rd : ir.Valuation I) (f t g : ℕ) : List (I f).K :=
  (ir.members t g).flatMap (ir.memberVals rd f)

variable {ir} in
/-- **A group has its members' coordinates as needles.** -/
theorem length_groupNeedles (rd : ir.Valuation I) (f t g : ℕ) :
    (ir.groupNeedles rd f t g).length = ir.groupCount t g := by
  simp only [groupNeedles, groupCount, List.length_flatMap, memberVals,
    List.length_map, List.length_range]

/-- **A histogram on `[0, T)`** in field `f`, reading values by `rd`: entry `j` is coordinate `j`
of the value `v` below its size, `0` past it or without a value. -/
def histRead (rd : ir.Valuation I) (f T : ℕ) : Option ℕ → Fin T → (I f).K
  | none, _ => 0
  | some v, j => if (j : ℕ) < (ir.value v).size then castElt (rd v j) else 0

/-- **The static histogram of group `g` of table `t`** in field `f`. -/
def staticHist (rd : ir.Valuation I) (f t g : ℕ) : Fin (ir.tableSize t) → (I f).K :=
  ir.histRead rd f (ir.tableSize t) (ir.groupOf t g).staticMult

/-- **The late histogram of group `g` of table `t`** in field `f`. -/
def lateHist (rd : ir.Valuation I) (f t g : ℕ) : Fin (ir.tableSize t) → (I f).K :=
  ir.histRead rd f (ir.tableSize t) (ir.groupOf t g).lateMult

/-- **Row `j` of table `t`** in field `f`, reading values by `rd`: `j` for a range; coordinate `j`
of the first column for a committed table; coordinate `j` of the expression for a table of an
expression's coordinates. -/
def tableRow (rd : ir.Valuation I) (f t : ℕ) (j : Fin (ir.tableSize t)) : (I f).K :=
  match (ir.table t).rows with
  | .range _ => (j : (I f).K)
  | .columns cols => castElt (rd (cols.headD 0) j)
  | .expr e' => ir.evalE rd f e' j

/-- **The lookup polynomial of group `g` of table `t`** in field `f`, from its needles, its rows and
its histograms read by `rd`: for a range, the range argument's (`Range.lookupEvent`); for any
other table, the cleared identity's (`Range.committedEvent`), its counts the static plus the late
histogram (`Range.combined`). -/
noncomputable def groupEvent (rd : ir.Valuation I) (f t g : ℕ) :
    ChallengeEvent (I f).K :=
  match (ir.table t).rows with
  | .range _ => lookupEvent (ir.groupNeedles rd f t g) (ir.staticHist rd f t g) (ir.lateHist rd f t g)
  | .columns _ => committedEvent (ir.groupNeedles rd f t g) (ir.tableRow rd f t)
      (combined (ir.staticHist rd f t g) (ir.lateHist rd f t g))
  | .expr _ => committedEvent (ir.groupNeedles rd f t g) (ir.tableRow rd f t)
      (combined (ir.staticHist rd f t g) (ir.lateHist rd f t g))

/-- **A group's lookup polynomial has degree at most `N_g + T − 1`**, for a range or a committed
table. -/
theorem groupEvent_deg (rd : ir.Valuation I) (f t g : ℕ) :
    (ir.groupEvent rd f t g).deg = ir.groupCount t g + ir.tableSize t - 1 := by
  have hl := length_groupNeedles rd f t g
  unfold groupEvent
  split <;> simp [lookupEvent, committedEvent, hl]

/-- **The LogUp identity of group `g` of table `t`** at `α`, reading values by `rd`, every value read
in `α`'s field: for a range, the range argument at the verifier's weights `(α − j)⁻¹`
(`Range.rangeArgument`, `Range.logupTcoef`); for any other table, the identity with its
denominators cleared (`Range.committedArgument`, the paper's `lem:logup-point`(3)), its counts the
static plus the late histogram. -/
def logupAt (rd : ir.Valuation I) (t g : ℕ) (α : (I (ir.chalField (ir.alphaOf t))).K) : Bool :=
  match (ir.table t).rows with
  | .range _ => rangeArgument le_rfl (ir.groupNeedles rd (ir.chalField (ir.alphaOf t)) t g)
      (logupTcoef (ir.tableSize t) α) (ir.staticHist rd (ir.chalField (ir.alphaOf t)) t g)
      (ir.lateHist rd (ir.chalField (ir.alphaOf t)) t g) α
  | .columns _ => committedArgument (ir.groupNeedles rd (ir.chalField (ir.alphaOf t)) t g)
      (ir.tableRow rd (ir.chalField (ir.alphaOf t)) t)
      (combined (ir.staticHist rd (ir.chalField (ir.alphaOf t)) t g)
        (ir.lateHist rd (ir.chalField (ir.alphaOf t)) t g)) α
  | .expr _ => committedArgument (ir.groupNeedles rd (ir.chalField (ir.alphaOf t)) t g)
      (ir.tableRow rd (ir.chalField (ir.alphaOf t)) t)
      (combined (ir.staticHist rd (ir.chalField (ir.alphaOf t)) t g)
        (ir.lateHist rd (ir.chalField (ir.alphaOf t)) t g)) α

/-! ## The realized semantics -/

/-- **The LogUp identity of group `g` of table `t`** in the environment `e` (`logupAt`), `α`
coordinate `0` of the table's challenge (`redraw = none`) or of the challenge `j` of its second draw
(`redraw = some j`), read in the table's challenge's field. -/
def LogupHolds (e : ir.Env I) (t g : ℕ) (redraw : Option ℕ) : Prop :=
  ir.logupAt (ir.reader e) t g (match redraw with
    | none => e.chal (ir.alphaOf t) 0
    | some j => castElt (e.chal j 0)) = true

/-! ## The MAC of a cross-field `equal` -/

/-- **Coordinate `i` of the expression `e` padded by zeros** (compiler/mac.h: a MAC's operand of
fewer than `chunks · width` bits is padded to them), in domain `d`, reading values by `rd`: the
coordinate below `e`'s length, `0` past it. -/
def evalPad (rd : ir.Valuation I) (d : ℕ) (e : Expr) (i : ℕ) : (I (ir.domainField d)).K :=
  if i < ir.exprLen e then ir.evalWith rd d e i else 0

/-- **Chunk `c` of the H operand** `x` (domain `dx`) of a cross-field `equal`, read into the MAC
field `f`: `Σ_{i<w} g^i · x[c w + i]`, `g` the field's polynomial generator (the encoding `2`;
`fromDigits w x` of compiler/mac.h), `x` padded by zeros past its length (`evalPad`). -/
def macChunkH (rd : ir.Valuation I) (f dx : ℕ) (x : Expr) (w c : ℕ) : (I f).K :=
  ∑ i : Fin w, (I f).decode 2 ^ (i : ℕ) * castElt (ir.evalPad rd dx x (c * w + i))

variable (I) in
/-- **The bits of a MAC field's element**, as the interpretation reads them: bit `j` of its integer
reading (`toNat`). -/
def macUnpack (real : MacRealization) : (I real.macField).K → Fin real.width → Bool :=
  fun z j => ((I real.macField).toNat z).testBit j

variable {ir} in
/-- **The `A`-side bits of a MAC's operand** `y` (domain `dy`) at the reader `rd`: chunk `c`'s
bit `j` is `1` where coordinate `c · width + j` of `y` padded by zeros (`evalPad`) is `1`, `0`
elsewhere (`ModularMac.natBits`). -/
def macOperandBits (rd : ir.Valuation I) (dy : ℕ) (y : Expr) (real : MacRealization) :
    Fin real.chunks → Fin real.width → ℕ :=
  ModularMac.natBits fun c j => ir.evalPad rd dy y (c * real.width + j)

variable {ir} in
/-- **The tag's pad of a MAC** in the environment `e`: coordinate `0` of the committed pad of the
tag, in the MAC field. -/
def macTagPad (e : ir.Env I) (real : MacRealization) : (I real.macField).K :=
  castElt (e.asg.pad real.tag 0)

/-- **The hosted sum of a MAC** of a cross-field `equal` with H operand `x` in domain `dx`, at the
reader `rd` and the key vector `ρ`: `Σ_c ρ_c · chunk_c(X_H)` (`macChunkH`), the tag of a MAC that
`x`'s domain hosts (`MacHHoldsAt`, `tagGen`). -/
def macHostedSum (rd : ir.Valuation I) (dx : ℕ) (x : Expr) (real : MacRealization)
    (ρ : Fin real.chunks → (I real.macField).K) : (I real.macField).K :=
  ∑ c : Fin real.chunks, ρ c * ir.macChunkH rd real.macField dx x real.width c

/-- **The H half of the MAC** of the cross-field `equal` `c` (`<mac>.H`, compiler/mac.h) at the
reader `rd` and the key vector `ρ`: the tag `U` is the hosted sum `Σ_c ρ_c · chunk_c(X_H)`
(`macHostedSum`). -/
def MacHHoldsAt (rd : ir.Valuation I) (c : CrossPred)
    (ρ : Fin c.mac.chunks → (I c.mac.macField).K) : Prop :=
  (castElt (rd c.mac.tag 0) : (I c.mac.macField).K) = ir.macHostedSum rd c.dx c.x c.mac ρ

/-- **Chunk `c` of the A operand** `y` (domain `dy`) of a cross-field `equal`, its coordinates equal
to `1` read into the MAC field `f`: `Σ_{i<w} g^i · [y[c w + i] = 1]`, `y` padded by zeros past its
length (`evalPad`). -/
def macChunkA (rd : ir.Valuation I) (f dy : ℕ) (y : Expr) (w c : ℕ) : (I f).K :=
  ∑ i : Fin w, (I f).decode 2 ^ (i : ℕ) * if ir.evalPad rd dy y (c * w + i) = 1 then 1 else 0

/-- **A MAC realization whose H half the compiler states by its own circuit is hosted.** -/
theorem _root_.GordieHowe.RealizedProgram.MacRealization.hosted_of_ownH
    {r : MacRealization} (h : r.ownH = true) : r.hosted = true := by
  simp only [MacRealization.ownH, Bool.and_eq_true] at h
  exact h.2

/-- **A MAC realization whose H half the compiler states by its own circuit names no H
predicate.** -/
theorem _root_.GordieHowe.RealizedProgram.MacRealization.namesH_eq_false_of_ownH
    {r : MacRealization} (h : r.ownH = true) : r.namesH = false := by
  simp only [MacRealization.ownH, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
  simp [MacRealization.namesH, h.1]

/-- **The tag of a MAC** at its tail `p`, the reader `rd` and the key vector `ρ`
(compiler/mac.h): `Σ_c ρ_c · chunk_c(X_H)` (`MacHHoldsAt`) where `x`'s domain hosts the MAC, at
the hosted and at the modular tail (whose tag's message is this sum plus the tag's pad,
`modularTagMsg`); `Σ_c ρ_c · chunk_c(X_A)`, the chunks of the coordinates of `x` equal to `1`
(compiler/mac.h, `mac_odd`: `U = Σ_c chunk_c(X_A) r_c`; its message is `T = U + P`, `P` the tag's
pad, and both blinds are the pad copy `polynomialBits` of `P`), where no domain does. -/
def tagGen (rd : ir.Valuation I) (dx : ℕ) (x : Expr) (real : MacRealization)
    (p : TailRealization) (ρ : Fin real.chunks → (I real.macField).K) : (I real.macField).K :=
  match p with
  | .hosted _ => ir.macHostedSum rd dx x real ρ
  | .twoTail _ => ∑ c : Fin real.chunks, ρ c * ir.macChunkA rd real.macField dx x real.width c
  | .modular _ => ir.macHostedSum rd dx x real ρ

variable {ir} in
/-- **The hosted arm of `tagGen` is the hosted sum** (`macHostedSum`). -/
theorem tagGen_of_hosted {rd : ir.Valuation I} {dx : ℕ} {x : Expr} {real : MacRealization}
    {p : TailRealization} (h : p.hostedByX = true) (ρ : Fin real.chunks → (I real.macField).K) :
    ir.tagGen rd dx x real p ρ = ir.macHostedSum rd dx x real ρ := by
  cases p <;> simp_all [tagGen, TailRealization.hostedByX]

variable {ir} in
/-- **The arm of `tagGen` where no domain hosts the MAC is the `x` side's chunks.** -/
theorem tagGen_of_not_hosted {rd : ir.Valuation I} {dx : ℕ} {x : Expr} {real : MacRealization}
    {p : TailRealization} (h : p.hostedByX = false) (ρ : Fin real.chunks → (I real.macField).K) :
    ir.tagGen rd dx x real p ρ =
      ∑ c : Fin real.chunks, ρ c * ir.macChunkA rd real.macField dx x real.width c := by
  cases p <;> simp_all [tagGen, TailRealization.hostedByX]

variable {ir} in
/-- **The blind's tag of a MAC** in the environment `e`: the coordinates of the blind `b` equal to
`1` read into the MAC field, `Σ_{i<w} g^i · [b_i = 1]`. -/
def macBlindTag (e : ir.Env I) (real : MacRealization) (b : ℕ) : (I real.macField).K :=
  ∑ i : Fin real.width, (I real.macField).decode 2 ^ (i : ℕ) *
    if ir.reader e b i = 1 then 1 else 0

variable {ir} in
/-- **The key coordinates of a MAC** in `e`: the coordinates of its key challenge, in the MAC
field. -/
def macKeyCoords (e : ir.Env I) (real : MacRealization) :
    Fin (real.keys.keySize real.chunks) → (I real.macField).K :=
  fun i => castElt (e.chal real.key i)

/-- **The key vector of a MAC** in `e`: its key form's weights at its key coordinates
(`MacKeyForm.keyVec`). -/
def macKeyVec (e : ir.Env I) (real : MacRealization) : Fin real.chunks → (I real.macField).K :=
  real.keys.keyVec real.chunks (macKeyCoords e real)

variable {ir} in
/-- **The key vector of a MAC of power keys is the ladder of its key's coordinate `0`.** -/
theorem macKeyVec_powers (e : ir.Env I) {real : MacRealization} (h : real.keys = .powers) :
    ir.macKeyVec e real = MAC.ladder real.chunks (castElt (e.chal real.key 0)) := by
  unfold macKeyVec macKeyCoords
  revert h
  generalize real.keys = F
  rintro rfl
  rfl

variable {ir} in
/-- **The key vector of a MAC of independent keys is its key's coordinates.** -/
theorem macKeyVec_independent (e : ir.Env I) {real : MacRealization}
    (h : real.keys = .independent) :
    ir.macKeyVec e real = fun c : Fin real.chunks =>
      (castElt (e.chal real.key c) : (I real.macField).K) := by
  unfold macKeyVec macKeyCoords
  revert h
  generalize real.keys = F
  rintro rfl
  rfl

/-- **The `x` operand's chunks of the cross-field `equal` `c`** in `e`, in the MAC field
(`macChunkH`). -/
def chunksH (e : ir.Env I) (c : CrossPred) : Fin c.mac.chunks → (I c.mac.macField).K :=
  fun i => ir.macChunkH (ir.reader e) c.mac.macField c.dx c.x c.mac.width i

/-- **The chunks of the operand `z` of domain `d`** of the MAC `real` in `e`, its coordinates
equal to `1` read into the MAC field (`macChunkA`). -/
def chunksA (e : ir.Env I) (d : ℕ) (z : Expr) (real : MacRealization) :
    Fin real.chunks → (I real.macField).K :=
  fun i => ir.macChunkA (ir.reader e) real.macField d z real.width i

variable {ir} in
/-- **The tag's message of a MAC** in `e`, in the MAC field: coordinate `0` of the tag's late
value plus its pad. -/
def macTagMsg (e : ir.Env I) (real : MacRealization) : (I real.macField).K :=
  castElt (e.late real.tag 0 + e.asg.pad real.tag 0)

/-- **The packed parities of a modular tail's cells** in `e`, in the MAC field:
`Σ_i g^i · par(accMax, cell_i)` (`ModularMac.par`), `g` the decoding of `2`, the cells read in
`y`'s field. -/
def modularParTag (e : ir.Env I) (c : CrossPred) (t : ModularTail) : (I c.mac.macField).K :=
  ∑ i : Fin c.mac.width, (I c.mac.macField).decode 2 ^ (i : ℕ) *
    ((ModularMac.par t.accMax
      (castElt (ir.reader e t.cells i) : (I (ir.domainField c.dy)).K) : ℕ) :
        (I c.mac.macField).K)

/-- **The two sides of the MAC of `c`** in `e`. Hosted and modular: the `x` side is the hash
operand's chunks with the tag's pad. Two-tail: each side is its operand's chunks with its
blind's tag. The `y` pad is the blind's tag (hosted, two-tail) or the packed parities of the
cells (modular). -/
def macSides (e : ir.Env I) (c : CrossPred) : MacSides (I c.mac.macField).K c.mac.chunks :=
  match c.mac.tail with
  | .hosted t => ⟨ir.chunksH e c, ir.chunksA e c.dy c.y c.mac, macTagPad e c.mac,
      macBlindTag e c.mac t.blind⟩
  | .twoTail t => ⟨ir.chunksA e c.dx c.x c.mac, ir.chunksA e c.dy c.y c.mac,
      macBlindTag e c.mac t.blindX, macBlindTag e c.mac t.blind⟩
  | .modular t => ⟨ir.chunksH e c, ir.chunksA e c.dy c.y c.mac, macTagPad e c.mac,
      ir.modularParTag e c t⟩

variable {ir} in
/-- **The sides of a hosted MAC**: the hash operand's chunks with the tag's pad, `y`'s chunks with
the blind's tag. -/
theorem macSides_hosted (e : ir.Env I) {c : CrossPred} {t : HostedTail}
    (ht : c.mac.tail = .hosted t) :
    ir.macSides e c = ⟨ir.chunksH e c, ir.chunksA e c.dy c.y c.mac, macTagPad e c.mac,
      macBlindTag e c.mac t.blind⟩ := by
  rw [macSides, ht]

variable {ir} in
/-- **The sides of a two-tail MAC**: each operand's chunks with its blind's tag. -/
theorem macSides_twoTail (e : ir.Env I) {c : CrossPred} {t : TwoTail}
    (ht : c.mac.tail = .twoTail t) :
    ir.macSides e c = ⟨ir.chunksA e c.dx c.x c.mac, ir.chunksA e c.dy c.y c.mac,
      macBlindTag e c.mac t.blindX, macBlindTag e c.mac t.blind⟩ := by
  rw [macSides, ht]

variable {ir} in
/-- **The sides of a modular MAC**: the hash operand's chunks with the tag's pad, `y`'s chunks with
the packed parities of the cells. -/
theorem macSides_modular (e : ir.Env I) {c : CrossPred} {t : ModularTail}
    (ht : c.mac.tail = .modular t) :
    ir.macSides e c = ⟨ir.chunksH e c, ir.chunksA e c.dy c.y c.mac, macTagPad e c.mac,
      ir.modularParTag e c t⟩ := by
  rw [macSides, ht]

/-- **Both sides' checks hold** in `e`: each side's masked MAC at the key vector is the tag's
message. -/
def MacSidesCheck (e : ir.Env I) (c : CrossPred) : Prop :=
  (ir.macSides e c).CheckAt (ir.macKeyVec e c.mac) (macTagMsg e c.mac)

/-- **The bad event of the MAC of `c`** in `e` at the key coordinates `κ`: the key form's bad
event at the MAC's sides. -/
def MacBad (e : ir.Env I) (c : CrossPred)
    (κ : Fin (c.mac.keys.keySize c.mac.chunks) → (I c.mac.macField).K) : Prop :=
  c.mac.keys.Bad (ir.macSides e c) κ

/-- **Predicate `pid` is the cross-field `equal` `c`.** -/
structure CrossAt (pid : ℕ) (c : CrossPred) : Prop where
  /-- The predicate exists. -/
  lt : pid < ir.predicates.length
  /-- Its body is the cross-field `equal`. -/
  body : (ir.predicate pid).body = .cross c

/-- **The MAC event of predicate `p` at the challenge `j`**: `p` is a cross-field `equal` keyed
by `j` whose bad event holds at the coordinates of `j`. -/
def MacEventOf (j p : ℕ) (e : ir.Env I) : Prop :=
  ∃ c, ir.CrossAt p c ∧ c.real.isMac = true ∧ c.mac.key = j ∧
    ir.MacBad e c (macKeyCoords e c.mac)

/-- **The MAC event at the challenge `j`.** -/
def MacEvent (j : ℕ) (e : ir.Env I) : Prop := ∃ p, ir.MacEventOf j p e

/-- **The range messages' coordinates are bounded in the environment `e`**: coordinate `i` of
every range message `m` is at most its `half` (a range message's coordinates are the integers
below `half + 1`, `RangeMessage.half`). -/
def RangesBounded (e : ir.Env I) : Prop :=
  ∀ m < ir.rangeMessages.length, ∀ i < (ir.rangeMessage m).size,
    e.ranges m i ≤ (ir.rangeMessage m).half

/-- **The layout's environment bounds the range messages' coordinates**: it reads them from the
run's range messages (`rangeRead`), each coordinate a natural below `half + 1`. -/
theorem ranges_layoutEnv (x : ir.Valuation I) (a : ir.Assignment I) (r : (ir.layout I).Run) :
    ir.RangesBounded (ir.layoutEnv I x a r) := by
  intro m hm i hi
  change ir.rangeRead I r m i ≤ _
  unfold rangeRead
  split
  · rename_i h
    have heq : ir.rangeMessage m = ir.rangeMessages.get ⟨m, h.1⟩ := by
      simp [rangeMessage, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h.1]
    rw [heq]
    exact Nat.le_of_lt_succ
      ((show ir.RangeMask ⟨⟨m, h.1⟩, h.2.1⟩ from r.msg (Sum.inr ⟨⟨m, h.1⟩, h.2.1⟩)) ⟨i, h.2.2⟩).isLt
  · exact Nat.zero_le _

/-- **The realized program holds in the environment `e`**: every field `equal` holds, every
`mod_0` has its field equation, every table group's LogUp identity holds (at the second draw too,
for a table whose challenge has a redraw), every node-typed value lies in its type, the H half of
every hosted cross-field `equal` the compiler states by its own circuit holds (`MacHHoldsAt` at the
key vector `macKeyVec`; an `<mac>.H` predicate is a field `equal`; a MAC that no domain hosts (the
two-tail) has no H half; `MacRealization.ownH`),
the range messages' coordinates are bounded (`RangesBounded`, which the layout's environment
satisfies, `ranges_layoutEnv`), and the environment's reader is linked (`Linked`: at every link in
the exponent, `X_A`'s coordinates are `X_H`'s read in `A`; at a program without links, every
reader is, `linked_of_linkSites_eq_nil`). -/
structure RealizedAt (e : ir.Env I) : Prop where
  /-- Every field `equal` holds. -/
  equal : ∀ p ∈ ir.predicates, p.body.isEqual = true → ir.HoldsAt e p.body
  /-- Every `mod_0` has its field equation. -/
  integer : ∀ p ∈ ir.predicates, ∀ d lhs rhs real, p.body = .mod d 0 lhs rhs real →
    ∀ i < ir.exprLen lhs, ir.evalWith (ir.reader e) d lhs i = ir.evalWith (ir.reader e) d rhs i
  /-- Every group's LogUp identity holds. -/
  logup : ∀ t < ir.tables.length, ∀ g < ir.groupCountOf t, ir.LogupHolds e t g none
  /-- Every group of a table whose challenge is drawn twice has its LogUp identity at the second
  draw. -/
  redraw : ∀ t < ir.tables.length, ∀ g < ir.groupCountOf t, ∀ j,
    ir.redrawOf (ir.alphaOf t) = some j → ir.LogupHolds e t g (some j)
  /-- Every node-typed value lies in its type. -/
  types : ir.TypesHold e
  /-- The H half of every hosted MAC-realized cross-field `equal` without an `<mac>.H` predicate
  holds. -/
  macH : ∀ p ∈ ir.predicates, ∀ c, p.body = .cross c → c.real.isMac = true → c.mac.ownH = true →
    ir.MacHHoldsAt (ir.reader e) c (ir.macKeyVec e c.mac)
  /-- Every range message's coordinates are at most its `half`. -/
  ranges : ir.RangesBounded e
  /-- The reader is linked: every link's `X_A` reads `X_H` in `A`. -/
  linked : ir.Linked (ir.reader e)

variable (I) in
/-- **The realized program as a constraint of the layout**: `RealizedAt` at the layout's
environment of the realized assignment (`bindAsg`). -/
def Realized : (ir.layout I).Constraint (ir.Valuation I) (ir.Assignment I) :=
  fun x a r => ir.RealizedAt (ir.layoutEnv I x (ir.bindAsg a) r)

/-! ## The events -/

/-- **The lookup event at challenge `j`** in the environment `e`: `j` is the challenge of a table
one of whose groups has `α` (coordinate `0` of `j`) as a root of its lookup polynomial, and, where
`j` has a redraw `j'` (`redrawOf`), coordinate `0` of `j'` too (the group fails at both draws). -/
def LookupEvent (j : ℕ) (e : ir.Env I) : Prop :=
  ∃ t < ir.tables.length, ir.alphaOf t = j ∧ ∃ g < ir.groupCountOf t,
    (ir.groupEvent (ir.reader e) (ir.chalField j) t g).BadAt (e.chal j 0) ∧
      ∀ j', ir.redrawOf j = some j' →
        (ir.groupEvent (ir.reader e) (ir.chalField j) t g).BadAt (castElt (e.chal j' 0))

/-- **The realization event at challenge `j`**: the lookup event or the MAC event at `j`. -/
def RealEvent (j : ℕ) (e : ir.Env I) : Prop :=
  ir.LookupEvent j e ∨ ir.MacEvent j e

variable (I) in
/-- **The error at challenge `j`**: the sum over the error terms `(n, u)` of `n / (|F| − u)`, `F`
the field of `j`; at a challenge with a redraw (`redrawOf`), whose event needs both draws, the sum
of the terms' squares. -/
noncomputable def realError (j : ℕ) : ℝ≥0 :=
  match ir.redrawOf j with
  | none => ((ir.realErrorTerms j).map fun nu =>
      ((nu.1 : ℝ≥0) / (Fintype.card (I (ir.chalField j)).K - nu.2 : ℕ))).sum
  | some _ => ((ir.realErrorTerms j).map fun nu =>
      ((nu.1 : ℝ≥0) / (Fintype.card (I (ir.chalField j)).K - nu.2 : ℕ)) ^ 2).sum

variable {ir} in
/-- **The error at a challenge drawn once** is the groups' degree bounds over `|F| − tmax`. -/
theorem realError_eq {j : ℕ} (hj : ir.redrawOf j = none) :
    ir.realError I j =
      (((ir.realErrorTerms j).map Prod.fst).sum : ℝ≥0) /
        (Fintype.card (I (ir.chalField j)).K - ir.tmaxOf j : ℕ) := by
  rw [realError, hj]
  have key : ∀ L : List (ℕ × ℕ), (∀ nu ∈ L, nu.2 = ir.tmaxOf j) →
      (L.map fun nu => ((nu.1 : ℝ≥0) / (Fintype.card (I (ir.chalField j)).K - nu.2 : ℕ))).sum =
        ((L.map Prod.fst).sum : ℝ≥0) / (Fintype.card (I (ir.chalField j)).K - ir.tmaxOf j : ℕ) := by
    intro L hL
    induction L with
    | nil => simp
    | cons nu L ih =>
      rw [List.map_cons, List.sum_cons, ih fun x hx => hL x (List.mem_cons_of_mem _ hx),
        hL nu List.mem_cons_self, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
  refine key _ fun nu hnu => ?_
  simp only [realErrorTerms, List.mem_append, List.mem_map] at hnu
  rcases hnu with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl

variable {ir} in
/-- **The error at a doubled challenge** is the sum of its terms' squares. -/
theorem realError_of_redraw {j j' : ℕ} (hj : ir.redrawOf j = some j') :
    ir.realError I j = ((ir.realErrorTerms j).map fun nu =>
      ((nu.1 : ℝ≥0) / (Fintype.card (I (ir.chalField j)).K - nu.2 : ℕ)) ^ 2).sum := by
  rw [realError, hj]

variable {ir} in
/-- **A challenge without error terms has no error.** -/
theorem realError_of_nil {j : ℕ} (h : ir.realErrorTerms j = []) : ir.realError I j = 0 := by
  rw [realError]
  split <;> simp [h]

/-! ## Sampled environments -/

/-- **Every challenge coordinate is a value of its sampler** in the environment `e`, at every
challenge of a phase the program has. The layout's environments are sampled
(`layoutEnv_sampled`). -/
def Env.Sampled (e : ir.Env I) : Prop :=
  ∀ j, ir.IsPhaseChal j → ∀ i < (ir.challenge j).size,
    ∃ x : (I (ir.chalField j)).SamplerTy (ir.challenge j).sampler,
      e.chal j i = (I (ir.chalField j)).samplerVal _ x

variable {ir}

/-- **The layout's environments are sampled**: their challenges are the run's. -/
theorem layoutEnv_sampled (x : ir.Valuation I) (a : ir.Assignment I) (r : (ir.layout I).Run) :
    Env.Sampled ir (ir.layoutEnv I x a r) := by
  intro j hj i hi
  refine ⟨(show ir.ChalVal I j from r.chal ⟨(ir.challenge j).phase - 1, by
    have := hj.2.1; have := hj.2.2; omega⟩ ⟨⟨j, hj.1⟩, by have := hj.2.1; simp only; omega⟩)
    ⟨i, hi⟩, ?_⟩
  change ir.chalRead I r.chal j i = _
  unfold chalRead
  rw [dite_eq_left_of_eq_true (eq_true ⟨hj.1, hj.2.1, hj.2.2, hi⟩)]

end

end GordieHowe.RealizedProgram
