-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Realizations.ModularMac
public import GordieHowe.Language.Realizations.RealizeMac
public import GordieHowe.Language.Realizations.Realize

/-!
# GordieHowe: the modular MAC tail's soundness

The left side of a modular tail's rows (`modularRowLhs`, `ModularRowsOk`) at a valuation is the
cast of the integer accumulator of the `0`/`1` reading of the operand (`macConvAcc`), where the
operand reads bits (`Bits01`; `MacModularCore.row_eq_acc`). Without that hypothesis the two
differ (`ModularMac.fieldRow_ne_acc_of_two`). The rows then read as the checks `ModularMac.Tail`
(`MacModularCore.tail_holds`, `ModularTailAt`), which give both sides' checks of the MAC
(`MacModularCore.sidesCheck`, `MacModularCore.sidesCheckAt`).
-/

@[expose] public section

namespace GordieHowe.RealizedProgram

open Conv IOP
open scoped BigOperators NNReal ENNReal

section

variable {ir : RealizedProgram} {I : Interp} {primeNodes : ℕ → List String}

/-- **The program reads the weights' bits as the basis does**: where the basis `B` of the
weights' field has as coordinates the bits of the integer reading (`toNat`, the property
`FieldInterp.MacFieldOk.basis` of the model), the bits `R_c` that the MAC convolution reads of
weight `c` (`NamedOp.macRb`) are `bitsNat B` of that weight's value. -/
theorem NamedOp.macRb_eq_bitsNat {rd : ir.Valuation I} {r w : ℕ}
    (B : MACBasis w (I (ir.valueField r)).K)
    (hunp : ∀ x j, B.unpack x j = ((I (ir.valueField r)).toNat x).testBit j) (c : ℕ) :
    NamedOp.macRb ir rd r w c = bitsNat B (rd r c) := by
  funext j
  simp only [NamedOp.macRb, bitsNat, hunp]

/-- **A MAC's operands read alike in two environments equal up to its key**
(`reader_eq_of_eqUpTo`). -/
theorem MacOperands.reader_eq {x y : Expr} {real : MacRealization} (h : ir.MacOperands x y real)
    {e e' : ir.Env I} (hE : Env.EqUpTo real.key e e') :
    (∀ v ∈ ir.exprNodes x, ir.reader e v = ir.reader e' v) ∧
      ∀ v ∈ ir.exprNodes y, ir.reader e v = ir.reader e' v :=
  ⟨fun v hv => reader_eq_of_eqUpTo (h.readsX v hv) hE,
    fun v hv => reader_eq_of_eqUpTo (h.readsY v hv) hE⟩

/-- **A modular MAC's operands meet the operand conditions** (`MacOperands.of_B`). -/
theorem MacModularCore.macOperands (hwf : ir.WellFormed) {pid : ℕ} {c : CrossPred}
    {t : ModularTail} (hc : ir.CrossAt pid c) (h : ir.MacModularCore pid c t) :
    ir.MacOperands c.x c.y c.real :=
  MacOperands.of_B hwf hc h.operands

/-- **A modular tail's operands read neither the quotient message nor a late value of the key's
phase or later nor a challenge at or after the key** (`not_readBefore_range`,
`not_readBefore_late`, `not_readBefore_chal`); the tag is of the key's phase or later by the
challenge order (`ChallengeOrder.realizations`, `BodyOrdered` at a cross-field `equal`). No value
reads a pad at all (`pad_not_mem_nodeReads`, `rangePad_not_mem_nodeReads`). -/
theorem MacModularCore.operand_not_reads (hwf : ir.WellFormed) {pid : ℕ} {c : CrossPred}
    {t : ModularTail} (hc : ir.CrossAt pid c) (h : ir.MacModularCore pid c t)
    (hco : ir.ChallengeOrder) {v : ℕ} (hv : v ∈ ir.exprNodes c.x ++ ir.exprNodes c.y) :
    Read.range t.quotient ∉ ir.nodeReads ir.fuel v ∧
      (∀ u, (ir.challenge c.real.key).phase ≤ (ir.value u).phase →
        Read.late u ∉ ir.nodeReads ir.fuel v) ∧
      ∀ j, j = c.real.key ∨ ¬ ir.ChalBefore j c.real.key →
        Read.chal j ∉ ir.nodeReads ir.fuel v := by
  have hops := h.macOperands hwf hc
  have htag : (ir.challenge c.real.key).phase ≤ (ir.value c.real.tag).phase := by
    have ho := hco.realizations _ (predicate_mem hc.lt)
    unfold RealizationOrdered at ho
    rw [hc.body] at ho
    exact ho.1
  have hr : ir.ReadsBefore c.real.key v := by
    rcases List.mem_append.1 hv with hv | hv
    · exact hops.readsX v hv
    · exact hops.readsY v hv
  have hph : (ir.challenge c.real.key).phase ≤ (ir.rangeMessage t.quotient).phase := by
    rw [h.tailOk.phase]; exact htag
  exact ⟨fun hm => not_readBefore_range hph (hr _ hm),
    fun u hu hm => not_readBefore_late hu (hr _ hm),
    fun j hj hm => not_readBefore_chal hj (hr _ hm)⟩

/-- **The rows of a modular tail read its quotient message**: the right side of the rows reads a
public value of the message (`ModularRhs.quotient_mem`), which reads the message
(`Kind.ownReads`). -/
theorem ModularTailOk.range_mem_predReads {pid : ℕ} {c : CrossPred} {t : ModularTail}
    (h : ir.ModularTailOk pid c t) :
    Read.range t.quotient ∈ ir.predReads (ir.predicate t.rows).body := by
  obtain ⟨y', rhs, hbody, -, hs⟩ := h.rows.body
  obtain ⟨tb, q, hq⟩ := hs.rhs
  unfold predReads
  rw [hbody]
  refine List.mem_flatMap.2 ⟨q, ?_, ?_⟩
  · simp [predNodes, PredBody.exprs, tableCols, hq.quotient_mem]
  · rw [show ir.fuel = ir.values.length + 1 from rfl]
    simp [nodeReads, hq.quotientKind]

/-- **A modular MAC's characteristic exceeds `2`** (`ModularTailOk.char`). -/
theorem MacModularCore.char_gt_two {pid : ℕ} {c : CrossPred} {t : ModularTail}
    (h : ir.MacModularCore pid c t) : 2 < ir.charOf (ir.domainField c.dy) := by
  have hc := h.tailOk.char
  unfold ModularTail.minCharacteristic ModularMac.threshold ModularMac.qbar at hc
  omega

/-- **The rows' operand of a modular tail reads `c.y` padded by zeros** to `chunks · width`
coordinates (`PadsTo`), at a reader reading constants as constants: `c.y` itself, or its zero
extension, whose appended coordinate is the constant `0`. -/
theorem ModularOperand.padsTo (hI : I.Registered ir) (hL : I.Lawful ir primeNodes)
    {rd : ir.Valuation I} (hK : ir.ReadsConstants rd) {c : CrossPred} {y' : Expr}
    (hdF : ir.domainField c.dy < ir.fields.length) (hc0 : 0 < ir.charOf (ir.domainField c.dy))
    (h : ir.ModularOperand c y') :
    ir.PadsTo rd c.dy y' c.y (c.real.chunks * c.real.width) := by
  have hl' := h.len
  cases h with
  | self hl => exact ⟨hl, hl.le, fun _ => rfl, fun i hi => by rw [if_pos (hl ▸ hi)]⟩
  | @zeroExtend idx z hlt hm hsz hz =>
    have hent : ∀ i < c.real.chunks * c.real.width,
        idx.entry i = if i < ir.exprLen c.y then i else ir.exprLen c.y := by
      intro i hi
      rw [IndexMap.entry_eq_getD_toList, hm, ← IndexMap.entry_eq_getD_toList]
      simpa using IndexMap.entry_zeroExtend (B := 1) (blk := 0) hlt.le Nat.zero_lt_one hi
    unfold constAll at hz
    split at hz
    · rename_i es hk
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hz
      obtain ⟨⟨hlen1, hall⟩, hvf⟩ := hz
      have hes : es.getD 0 0 = 0 := by
        rcases es with _ | ⟨a, es⟩
        · simp at hlen1
        · simpa using hall a (by simp)
      have hzF : ir.evalE rd (ir.domainField c.dy) (.leaf z) 0 = 0 := by
        simp only [evalE, Expr.eval]
        rw [hK z es hk 0, hes, hL.decode_natCast _ (hvf ▸ hdF) 0 (by rw [hvf]; exact hc0)]
        simp
      have hzI : ir.evalIntWith rd c.dy (.leaf z) 0 = 0 := by
        simp only [evalIntWith, Expr.evalInt, intOf, hk, hes, FieldInterp.centered]
        have hch := hI.characteristic _ (hvf ▸ hdF)
        simp only [charOf] at hc0
        rw [if_pos (by rw [hch, hvf]; omega)]
        rfl
      refine ⟨hl', hlt.le, fun i => ?_, fun i hi => ?_⟩
      · by_cases hi : i < c.real.chunks * c.real.width
        · rw [evalPad_of_lt (hl' ▸ hi)]
          simp only [evalWith]
          rw [evalE_reindex, hent i hi, evalE_concat]
          by_cases hy : i < ir.exprLen c.y
          · rw [if_pos hy, if_pos hy, evalPad_of_lt hy]
            rfl
          · rw [if_neg hy, if_neg (lt_irrefl _), Nat.sub_self, hzF,
              evalPad_of_le (Nat.le_of_not_lt hy)]
        · rw [evalPad_of_le (by omega), evalPad_of_le (by omega)]
      · rw [evalIntWith_reindex, hent i hi, evalIntWith_concat]
        by_cases hy : i < ir.exprLen c.y
        · rw [if_pos hy, if_pos hy, if_pos hy]
        · rw [if_neg hy, if_neg (lt_irrefl _), Nat.sub_self, hzI, if_neg hy]
    · cases hz

/-- **The flat index of a chunk's coordinate is below the operand's length**: coordinate `j < w`
of chunk `c < n` sits at `c · w + j < n · w`. -/
theorem chunkIndex_lt {n w : ℕ} (c : Fin n) (j : Fin w) : (c : ℕ) * w + j < n * w :=
  calc (c : ℕ) * w + j < c * w + w := Nat.add_lt_add_left j.2 _
    _ = (c + 1) * w := (Nat.succ_mul _ _).symm
    _ ≤ n * w := Nat.mul_le_mul_right _ c.2

variable (ir) in
/-- **Coordinate `i` of the left side of a modular tail's rows**: the convolution at the tail's
weights and taps of the rows' operand `y'` (`ModularOperand`), read at `rd`. -/
def modularRowLhs (rd : ir.Valuation I) (c : CrossPred) (t : ModularTail) (y' : Expr)
    (i : Fin c.real.width) : (I (ir.domainField c.dy)).K :=
  ir.evalWith rd c.dy (.apply (.macConv t.weights c.real.width c.real.chunks t.taps) y') i

variable (ir) in
/-- **The integer accumulator of a modular tail's rows** at `rd`, coordinate `i`:
`ModularMac.accU` at the taps, the bits of the integer reading of the weights and the `0`/`1`
reading (`ModularMac.natBits`) of `y`'s chunks, chunk `c`'s coordinate `j` being coordinate
`c · width + j` of `y` padded by zeros (`evalPad`). -/
def macConvAcc (rd : ir.Valuation I) (c : CrossPred) (t : ModularTail) (i : Fin c.real.width) :
    ℕ :=
  ModularMac.accU t.taps.toFinset (fun z j => ((I (ir.valueField t.weights)).toNat z).testBit j)
    (fun k : Fin c.real.chunks => rd t.weights k)
    (ModularMac.natBits fun (k : Fin c.real.chunks) (j : Fin c.real.width) =>
      ir.evalPad rd c.dy c.y (k * c.real.width + j)) i

/-- **A modular tail's row is the cast of its integer accumulator** where the operand reads
bits. -/
theorem MacModularCore.row_eq_acc (F : ir.MacFacts I primeNodes) {pid : ℕ} {c : CrossPred}
    {t : ModularTail} (hc : ir.CrossAt pid c) (h : ir.MacModularCore pid c t) {y' rhs : Expr}
    (hbody : (ir.predicate t.rows).body =
      .equal c.dy (.apply (.macConv t.weights c.real.width c.real.chunks t.taps) y') rhs
        .affine)
    {rd : ir.Valuation I} (hrd : ir.ReadsConstants rd) (hy : Bits01 ir rd c.dy c.y)
    (i : Fin c.real.width) :
    ir.modularRowLhs rd c t y' i = (ir.macConvAcc rd c t i : (I (ir.domainField c.dy)).K) := by
  have hyok := hc.operand_y F.wf
  have hdF := domainField_lt F.wf hyok.1
  have hc0 : 0 < ir.charOf (ir.domainField c.dy) := by
    have := h.char_gt_two
    omega
  have hpad := (h.tailOk.rows.sides hbody).1.padsTo F.registered F.lawful hrd hdF hc0
  have hB := bits01_of_padsTo hpad hy
  have hlen := hpad.1
  obtain ⟨hFk, -⟩ := F.model.modular pid c t hc h.tail y' rhs hbody
  obtain ⟨B, hunp, -⟩ := hFk.basis
  have hnat : (fun (k : Fin c.real.chunks) (j : Fin c.real.width) =>
      ir.evalPad rd c.dy c.y (k * c.real.width + j)) =
        fun (k : Fin c.real.chunks) (j : Fin c.real.width) =>
          ir.evalWith rd c.dy y' (k * c.real.width + j) := by
    funext k j
    rw [← hpad.2.2.1, evalPad_of_lt (by rw [hlen]; exact chunkIndex_lt k j)]
  unfold modularRowLhs
  simp only [evalWith, evalE_apply]
  rw [NamedOp.apply_macConv_block ir rd _ i.2]
  have hx :
      Ops.macConv c.real.width c.real.chunks t.taps (NamedOp.macRb ir rd t.weights c.real.width)
          (ir.evalE rd (ir.domainField c.dy) y') i =
        Ops.macConv c.real.width c.real.chunks t.taps (NamedOp.macRb ir rd t.weights c.real.width)
          (fun s => ((if ir.evalE rd (ir.domainField c.dy) y' s = 1 then 1 else 0 : ℕ) :
            (I (ir.domainField c.dy)).K)) i := by
    unfold Ops.macConv
    rw [dif_pos i.2, dif_pos i.2]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hlt : (k : ℕ) * c.real.width + j < ir.exprLen y' := by
      rw [hlen]
      exact chunkIndex_lt k j
    rcases hB.bit hlt with h0 | h1
    · simp only [evalWith] at h0
      simp [h0]
    · simp only [evalWith] at h1
      simp [h1]
  rw [hx, Ops.macConv_natCast _ _ _ _ _ i.2, macConvAcc, hnat,
    ModularMac.accU_eq_acc (B := B.toMACBasis) (fun k j => (hunp _ j).symm)]
  refine congrArg Nat.cast (Finset.sum_congr rfl fun k _ => ?_)
  rw [NamedOp.macRb_eq_bitsNat B.toMACBasis hunp k]
  rfl

/-! ## The rows read as `ModularMac.Tail` -/

variable (ir) in
/-- **The H-side bits of a MAC's operand** `x` (domain `dx`) at the reader `rd`, in the MAC field:
chunk `c`'s coordinate `i` is coordinate `c · width + i` of `x` padded by zeros (`evalPad`). -/
def modularXH (rd : ir.Valuation I) (dx : ℕ) (x : Expr) (real : MacRealization) :
    Fin real.chunks → Fin real.width → (I real.macField).K :=
  fun c i => castElt (ir.evalPad rd dx x (c * real.width + i))

variable (ir) in
/-- **The A-side operand of a MAC** `y` (domain `dy`) at the reader `rd`: chunk `c`'s coordinate
`j` is coordinate `c · width + j` of `y` padded by zeros (`evalPad`). -/
def modularXA (rd : ir.Valuation I) (dy : ℕ) (y : Expr) (real : MacRealization) :
    Fin real.chunks → Fin real.width → (I (ir.domainField dy)).K :=
  fun c j => ir.evalPad rd dy y (c * real.width + j)

variable (ir) in
/-- **The cells of a modular tail** at the reader `rd`, coordinates below `w`, in domain `dy`'s
field. -/
def modularCellsAt (rd : ir.Valuation I) (dy : ℕ) (t : ModularTail) (w : ℕ) :
    Fin w → (I (ir.domainField dy)).K :=
  fun i => castElt (rd t.cells i)

variable (ir) in
/-- **The carries of a modular tail** at the reader `rd`, coordinates below `w`, in domain `dy`'s
field. -/
def modularCarriesAt (rd : ir.Valuation I) (dy : ℕ) (t : ModularTail) (w : ℕ) :
    Fin w → (I (ir.domainField dy)).K :=
  fun i => castElt (rd t.carries i)

/-- **The right side of a modular tail's rows, evaluated** (`ModularRhs`): coordinate `i` of the
rows' right side `rhs` at the reader of `e` is
`2 qbar(accMax) · carry_i + bit_i(tag's message) − cell_i + 2 · ranges(message, i)`: the exported
shape (`ModularRhs`) evaluated at the target's bits (`reader_targetBits`) and the quotient
value. -/
theorem MacModularCore.rhs_eval (F : ir.MacFacts I primeNodes) {pid : ℕ} {c : CrossPred}
    {t : ModularTail} (hc : ir.CrossAt pid c) (h : ir.MacModularCore pid c t) {y' rhs : Expr}
    (hbody : (ir.predicate t.rows).body =
      .equal c.dy (.apply (.macConv t.weights c.real.width c.real.chunks t.taps) y') rhs
        .affine)
    (e : ir.Env I) (i : Fin c.real.width) :
    ir.evalWith (ir.reader e) c.dy rhs i =
      2 * (ModularMac.qbar t.accMax : (I (ir.domainField c.dy)).K) *
          ir.modularCarriesAt (ir.reader e) c.dy t c.real.width i +
        (if macUnpack I c.real (macTagMsg e c.real) i then 1 else 0) -
        ir.modularCellsAt (ir.reader e) c.dy t c.real.width i +
        2 * ((e.ranges t.quotient i : ℕ) : (I (ir.domainField c.dy)).K) := by
  obtain ⟨tb, q, hR⟩ := (h.tailOk.rows.sides hbody).2.rhs
  have hrhs := hR.eq
  have htbB := hR.targetBits
  have hqF := hR.quotientField
  have hk := hR.quotientKind
  have htag' := h.tag
  unfold macTagB at htag'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htag'
  obtain ⟨⟨⟨-, htag⟩, -⟩, -⟩ := htag'
  have hyok := hc.operand_y F.wf
  have hdF := domainField_lt F.wf hyok.1
  have hchar := charP_field F.registered hdF
  have hc' := hc
  have hc := h.tailOk.char
  unfold ModularTail.minCharacteristic ModularMac.threshold ModularMac.qbar at hc
  have htb : tb ∈ ir.exprNodes rhs := by
    rw [hrhs]
    simp [exprNodes, closure, Expr.directNodes, RealizedProgram.modularRhs, Coef.nodes]
  obtain ⟨-, htf⟩ := F.model.modular pid c t hc' h.tail y' rhs hbody
  obtain ⟨bt, hbt, hrd, hiff⟩ := reader_targetBits F.wf F.lawful e htbB hyok.1
    (by unfold charOf at *; omega) (htf tb htb) i
  have htbF : ir.valueField tb = ir.domainField c.dy := targetBitsB_field htbB
  have hq : ir.reader e q i = ((e.ranges t.quotient i : ℕ) : (I (ir.valueField q)).K) := by
    simp only [reader, fuel, read, hk]
  have hdec : ∀ n < ir.charOf (ir.domainField c.dy),
      (I (ir.domainField c.dy)).decode n = (n : (I (ir.domainField c.dy)).K) :=
    fun n hn => F.lawful.decode_natCast _ hdF n hn
  have hm1 : (I (ir.domainField c.dy)).decode (ir.modularCellCoef c.dy) = -1 := by
    have hlt : ir.modularCellCoef c.dy < ir.charOf (ir.domainField c.dy) := by
      unfold modularCellCoef; omega
    rw [hdec _ hlt]
    have h0 : ((ir.modularCellCoef c.dy + 1 : ℕ) : (I (ir.domainField c.dy)).K) = 0 := by
      rw [show ir.modularCellCoef c.dy + 1 = ir.charOf (ir.domainField c.dy) by
        unfold modularCellCoef; omega]
      exact CharP.cast_eq_zero _ _
    push_cast at h0
    linear_combination h0
  have hbit : (castElt (ir.reader e tb i) : (I (ir.domainField c.dy)).K) =
      if macUnpack I c.real (macTagMsg e c.real) i then 1 else 0 := by
    rw [hrd]
    rw [castElt_natCast htbF]
    have hu : macUnpack I c.real (macTagMsg e c.real) i =
        ((I (ir.valueField c.real.tag)).toNat
          (e.late c.real.tag 0 + e.asg.pad c.real.tag 0)).testBit i := by
      unfold macUnpack macTagMsg
      rw [toNat_castElt_of_eq htag]
    rw [hu]
    rcases (by omega : bt = 0 ∨ bt = 1) with rfl | rfl
    · have : ¬ ((I (ir.valueField c.real.tag)).toNat
          (e.late c.real.tag 0 + e.asg.pad c.real.tag 0)).testBit i := fun hh => by
        have := hiff.2 hh
        omega
      simp [this]
    · simp [hiff.1 rfl]
  subst hrhs
  simp only [evalWith, evalE, modularRhs, Expr.eval, Coef.eval, modularCarriesAt, modularCellsAt]
  rw [hbit, hm1, hdec 2 (by unfold charOf at *; omega),
    hdec t.carryCoef (by
      unfold ModularTail.carryCoef ModularTail.modulus ModularMac.qbar charOf at *; omega),
    hq]
  rw [castElt_natCast hqF]
  unfold ModularTail.carryCoef ModularTail.modulus
  push_cast
  ring

variable (ir) in
/-- **What a modular MAC's soundness reads of the environment beyond the field `equal`s**: `y`
reads bits, the H half holds at the key vector where there is no H predicate, and the quotient's
coordinates are below the quotient's modulus. The rows and the carries' type predicate are field
`equal`s (`ModularTailOk.rows_holds`, `ModularTailOk.carries_bool`). -/
structure ModularTailHolds (e : ir.Env I) (c : CrossPred) (t : ModularTail) : Prop where
  /-- `y` reads bits. -/
  yBits : Bits01 ir (ir.reader e) c.dy c.y
  /-- The H half holds at the key vector, where there is no H predicate. -/
  macH : c.real.hPredicate = none → ir.MacHHoldsAt (ir.reader e) c (ir.macKeyVec e c.real)
  /-- The quotient's coordinates are below `qbar accMax`. -/
  ranges : ∀ i < c.real.width, e.ranges t.quotient i < ModularMac.qbar t.accMax

/-- **The MAC field of a checked modular tail is a binary MAC field** of the MAC's width and the
record's taps (`Interp.ModularTailModel` at the rows' weights, which lie in the MAC field,
`valueField_of_macWeightsB`). -/
theorem MacModularCore.macFieldOk (F : ir.MacFacts I primeNodes) {pid : ℕ} {c : CrossPred}
    {t : ModularTail} (hc : ir.CrossAt pid c) (h : ir.MacModularCore pid c t) :
    I.MacFieldOk c.real.macField c.real.width t.taps.toFinset := by
  obtain ⟨y', rhs, hbody, -, hs⟩ := h.tailOk.rows.body
  obtain ⟨hMF, -⟩ := F.model.modular pid c t hc h.tail y' rhs hbody
  rw [valueField_of_macWeightsB hs.weights] at hMF
  exact hMF

/-- **The accumulator bound of a checked modular tail** is `ModularMac.accMax` of the MAC's width
and chunks and the record's taps (`ModularRowSides.accMax`, `convMax_of_macConvMax?`). -/
theorem ModularTailOk.accMax_eq {pid : ℕ} {c : CrossPred} {t : ModularTail}
    (h : ir.ModularTailOk pid c t) :
    t.accMax = ModularMac.accMax c.real.width c.real.chunks t.taps.toFinset := by
  obtain ⟨y', rhs, -, -, hs⟩ := h.rows.body
  obtain ⟨m, hm, hacc⟩ := hs.accMax
  rw [hacc, ModularMac.accMax, convMax_of_macConvMax? hm]

variable (ir) in
/-- **The field-level tail relation of a modular tail** in `e`: the MAC field has a basis for the
tail's taps whose coordinates are the bits of the integer reading and whose elements are the
powers of the generator, the accumulator bound is `ModularMac.accMax`, and some
quotient equal to the quotient message's coordinates gives `ModularMac.Tail` at the key vector
and the values read in `e`. -/
structure ModularTailAt (e : ir.Env I) (c : CrossPred) (t : ModularTail) : Prop where
  /-- The accumulator bound is `ModularMac.accMax`. -/
  accMax : t.accMax = ModularMac.accMax c.real.width c.real.chunks t.taps.toFinset
  /-- A basis, a quotient and the tail's checks. -/
  tail : ∃ Bs : Conv.ConvBasis c.real.width t.taps.toFinset (I c.real.macField).K,
    (∀ z j, Bs.unpack z j = macUnpack I c.real z j) ∧
    (∀ j, Bs.e j = (I c.real.macField).decode 2 ^ (j : ℕ)) ∧
    ∃ m : Fin c.real.width → Fin (ModularMac.qbar t.accMax),
      (∀ i, (m i : ℕ) = e.ranges t.quotient i) ∧
      ModularMac.Tail t.taps.toFinset Bs.toMACBasis t.accMax (ir.macKeyVec e c.real)
        (ir.modularXH (ir.reader e) c.dx c.x c.real) (ir.modularXA (ir.reader e) c.dy c.y c.real)
        (macTagPad e c.real) (ir.modularCellsAt (ir.reader e) c.dy t c.real.width) 0
        (macTagMsg e c.real) m (ir.modularCarriesAt (ir.reader e) c.dy t c.real.width)

/-- **The rows of a modular tail read as the field-level tail relation**, where the rows hold,
the carries are bits, the H half holds at the key vector and the quotient's coordinates are below
`qbar accMax`. -/
theorem MacModularCore.tail_holds (F : ir.MacFacts I primeNodes) {pid : ℕ} {c : CrossPred}
    {t : ModularTail} {e : ir.Env I} (hc : ir.CrossAt pid c) (h : ir.MacModularCore pid c t)
    (hy : Bits01 ir (ir.reader e) c.dy c.y)
    (hrows : ir.HoldsWith (ir.reader e) (ir.predicate t.rows).body)
    (hcar : ∀ i < c.real.width, ir.reader e t.carries i = 0 ∨ ir.reader e t.carries i = 1)
    (hH : ir.MacHHoldsAt (ir.reader e) c (ir.macKeyVec e c.real))
    (hR : ∀ i < c.real.width, e.ranges t.quotient i < ModularMac.qbar t.accMax) :
    ir.ModularTailAt e c t := by
  classical
  obtain ⟨y', rhs, hbody, -, hs⟩ := h.tailOk.rows.body
  have hMF := h.macFieldOk F hc
  have := hMF.charTwo
  obtain ⟨Bs, hunp, heB⟩ := hMF.basis
  have htk := late_of_macTagB h.tag
  have hrf := valueField_of_macWeightsB hs.weights
  have hch2 := charOf_eq_two_of_macFieldOk F.registered h.field hMF
  have hacc : ∀ i, ir.macConvAcc (ir.reader e) c t i =
      ModularMac.acc t.taps.toFinset Bs.toMACBasis (ir.macKeyVec e c.real)
        (ModularMac.natBits (ir.modularXA (ir.reader e) c.dy c.y c.real)) i := by
    intro i
    simp only [macConvAcc]
    rw [ModularMac.accU_eq_acc (B := Bs.toMACBasis) (r' := ir.macKeyVec e c.real)
      (fun k j => by
        rw [hunp, ← reader_macWeights F.lawful e h.field (by rw [hch2]; omega) hs.weights k,
          toNat_castElt_of_eq hrf])]
    rfl
  refine ⟨h.tailOk.accMax_eq, Bs, hunp, heB,
    fun i => ⟨e.ranges t.quotient i, hR i i.2⟩, fun i => rfl, ?_, ?_, ?_⟩
  · unfold MacHHoldsAt macHostedSum at hH
    rw [reader_of_late e htk] at hH
    unfold macTagMsg macTagPad
    rw [castElt_add, add_assoc, CharTwo.add_self_eq_zero, add_zero, hH]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    unfold macChunkH MAC.pack modularXH
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [heB j]
    ring
  · intro i
    have hhold := hrows
    rw [hbody] at hhold
    have hlen0 := (h.tailOk.rows.sides hbody).1.len
    have hlen : (i : ℕ) < ir.exprLen
        (.apply (.macConv t.weights c.real.width c.real.chunks t.taps) y') := by
      have hL' : ir.exprLen (.apply (.macConv t.weights c.real.width c.real.chunks t.taps) y') =
          ir.exprLen y' / (c.real.chunks * c.real.width) * c.real.width := rfl
      rw [hL', hlen0, Nat.div_self (Nat.mul_pos h.chunksPos (by have := i.2; omega))]
      simp
    have hi := hhold i hlen
    change ir.modularRowLhs (ir.reader e) c t y' i = _ at hi
    rw [h.row_eq_acc F hc hbody (fun _ _ hk j => reader_of_constant e hk j) hy i,
      hacc i, h.rhs_eval F hc hbody e i] at hi
    have hu : Bs.toMACBasis.unpack (macTagMsg e c.real) i =
        macUnpack I c.real (macTagMsg e c.real) i := hunp _ _
    simp only [Pi.zero_apply, sub_zero, hu]
    linear_combination -hi
  · intro i
    have hb := castElt_bit (b := ir.domainField c.dy) (hcar i i.2)
    simp only [Pi.zero_apply, sub_zero, modularCarriesAt]
    rcases hb with hb | hb <;> rw [hb] <;> ring

/-- **The rows of a modular tail hold where the field-level tail relation does** (the converse of
`MacModularCore.tail_holds`'s rows): coordinate `i` of the rows' left side is the cast of the
integer accumulator (`row_eq_acc`), its right side the evaluated shape (`rhs_eval`), and the
relation's row (A_i) at carry pads `0` equates them. -/
theorem MacModularCore.rows_holds (F : ir.MacFacts I primeNodes) {pid : ℕ} {c : CrossPred}
    {t : ModularTail} {e : ir.Env I} (hc : ir.CrossAt pid c) (h : ir.MacModularCore pid c t)
    (hy : Bits01 ir (ir.reader e) c.dy c.y) (hta : ir.ModularTailAt e c t) :
    ir.HoldsWith (ir.reader e) (ir.predicate t.rows).body := by
  classical
  obtain ⟨y', rhs, hbody, -, hs⟩ := h.tailOk.rows.body
  obtain ⟨Bs, hunp, -, m, hm, hT⟩ := hta.tail
  have hMF := h.macFieldOk F hc
  have := hMF.charTwo
  have hrf := valueField_of_macWeightsB hs.weights
  have hch2 := charOf_eq_two_of_macFieldOk F.registered h.field hMF
  have hacc : ∀ i, ir.macConvAcc (ir.reader e) c t i =
      ModularMac.acc t.taps.toFinset Bs.toMACBasis (ir.macKeyVec e c.real)
        (ModularMac.natBits (ir.modularXA (ir.reader e) c.dy c.y c.real)) i := by
    intro i
    simp only [macConvAcc]
    rw [ModularMac.accU_eq_acc (B := Bs.toMACBasis) (r' := ir.macKeyVec e c.real)
      (fun k j => by
        rw [hunp, ← reader_macWeights F.lawful e h.field (by rw [hch2]; omega) hs.weights k]
        simp only [macUnpack]
        rw [toNat_castElt_of_eq hrf])]
    rfl
  rw [hbody]
  intro i hi
  have hlen0 := (h.tailOk.rows.sides hbody).1.len
  have hiw : i < c.real.width := by
    have hL' : ir.exprLen (.apply (.macConv t.weights c.real.width c.real.chunks t.taps) y') =
        ir.exprLen y' / (c.real.chunks * c.real.width) * c.real.width := rfl
    rw [hL', hlen0] at hi
    rcases Nat.eq_zero_or_pos (c.real.chunks * c.real.width) with h0 | h0
    · rw [h0] at hi
      simp at hi
    · rwa [Nat.div_self h0, one_mul] at hi
  change ir.modularRowLhs (ir.reader e) c t y' ⟨i, hiw⟩ = _
  rw [h.row_eq_acc F hc hbody (fun _ _ hk j => reader_of_constant e hk j) hy ⟨i, hiw⟩,
    hacc ⟨i, hiw⟩]
  have hr : ir.evalWith (ir.reader e) c.dy rhs i = _ := h.rhs_eval F hc hbody e ⟨i, hiw⟩
  rw [hr]
  have hrow := hT.rows ⟨i, hiw⟩
  have hu : Bs.toMACBasis.unpack (macTagMsg e c.real) ⟨i, hiw⟩ =
      macUnpack I c.real (macTagMsg e c.real) ⟨i, hiw⟩ := hunp _ _
  rw [← hm ⟨i, hiw⟩]
  simp only [Pi.zero_apply, sub_zero, hu] at hrow
  linear_combination -hrow

/-- **A coordinate of a modular MAC's `x` operand is a bit, `1` exactly where `y`'s is**, at a
reader where the cross-field `equal` holds, `x` reads bits and `y` reads within `[0, 1]`: both
padded by zeros past their common length. -/
theorem MacModularCore.x_iff (F : ir.MacFacts I primeNodes) {pid : ℕ} {c : CrossPred}
    {t : ModularTail} (hc : ir.CrossAt pid c) (h : ir.MacModularCore pid c t)
    {rd : ir.Valuation I} (hx : ir.HoldsWith rd (.cross c))
    (hxb : ∀ i < ir.exprLen c.x, ir.evalWith rd c.dx c.x i = 0 ∨ ir.evalWith rd c.dx c.x i = 1)
    (hy : Bits01 ir rd c.dy c.y) (j : ℕ) :
    (ir.evalPad rd c.dx c.x j = 0 ∨ ir.evalPad rd c.dx c.x j = 1) ∧
      (ir.evalPad rd c.dx c.x j = 1 ↔ ir.evalPad rd c.dy c.y j = 1) := by
  have hMF := h.macFieldOk F hc
  have hch2 := charOf_eq_two_of_macFieldOk F.registered h.field hMF
  have hdyF := domainField_lt F.wf (hc.operand_y F.wf).1
  have hcy := h.char_gt_two
  have hdxF : ir.domainField c.dx < ir.fields.length := h.hostField ▸ h.field
  have hcx : ir.charOf (ir.domainField c.dx) = 2 := h.hostField ▸ hch2
  have hz : ∀ {a : ℕ}, a < ir.fields.length → 1 < ir.charOf a → (I a).toNat 0 = 0 :=
    fun ha h1 => by simpa using F.lawful.toNat_natCast _ ha 0 (by unfold charOf at h1; omega)
  have ho : ∀ {a : ℕ}, a < ir.fields.length → 1 < ir.charOf a → (I a).toNat 1 = 1 :=
    fun ha h1 => by simpa using F.lawful.toNat_natCast _ ha 1 (by unfold charOf at h1; omega)
  have hlen := h.lenY
  have hbits := h.bits
  rcases c with ⟨dx, x, dy, y, k, real⟩
  dsimp only at *
  by_cases hj : j < ir.exprLen x
  · rw [evalPad_of_lt hj, evalPad_of_lt (hlen ▸ hj)]
    have hxlt : ∀ i < ir.exprLen x,
        (I (ir.domainField dx)).toNat (ir.evalWith rd dx x i) < 2 ^ k.width := by
      intro i hi
      rw [hbits, pow_one]
      rcases hxb i hi with h0 | h0 <;> rw [h0]
      · rw [hz hdxF (by omega)]; norm_num
      · rw [ho hdxF (by omega)]; norm_num
    have heq := hx.2 hxlt j hj
    refine ⟨hxb j hj, ?_⟩
    rcases hxb j hj with h0 | h0 <;> rcases hy.bit (hlen ▸ hj) with h1 | h1 <;>
      rw [h0, h1] at heq ⊢
    · simp
    · rw [hz hdxF (by omega), ho hdyF (by omega)] at heq
      exact absurd heq (by norm_num)
    · rw [ho hdxF (by omega), hz hdyF (by omega)] at heq
      exact absurd heq (by norm_num)
    · simp
  · rw [evalPad_of_le (Nat.le_of_not_lt hj),
      evalPad_of_le (by rw [hlen]; exact Nat.le_of_not_lt hj)]
    simp

/-- **A modular MAC's checks give both sides' checks, where `y` reads bits**, the rows hold, the
carries are bits, the H half holds and the quotient is bounded: the field-level tail relation
(`MacModularCore.tail_holds`) gives the `x` side by its tag row (`ModularMac.Tail.tag`) and the
`y` side by `ModularMac.tag_eq_maskedMAC`. -/
theorem MacModularCore.sidesCheckAt (F : ir.MacFacts I primeNodes) {pid : ℕ} {c : CrossPred}
    {t : ModularTail} {e : ir.Env I} (hc : ir.CrossAt pid c) (h : ir.MacModularCore pid c t)
    (hy : Bits01 ir (ir.reader e) c.dy c.y)
    (hrows : ir.HoldsWith (ir.reader e) (ir.predicate t.rows).body)
    (hcar : ∀ i < c.real.width, ir.reader e t.carries i = 0 ∨ ir.reader e t.carries i = 1)
    (hH : ir.MacHHoldsAt (ir.reader e) c (ir.macKeyVec e c.real))
    (hR : ∀ i < c.real.width, e.ranges t.quotient i < ModularMac.qbar t.accMax) :
    ir.MacSidesCheck e c := by
  classical
  have hta := h.tail_holds F hc hy hrows hcar hH hR
  obtain ⟨Bs, hunp, heB, m, -, hTail⟩ := hta.tail
  have hMF := h.macFieldOk F hc
  have := hMF.charTwo
  have hyok := hc.operand_y F.wf
  have hdF := domainField_lt F.wf hyok.1
  have := charP_field F.registered hdF
  have hy6 := ModularMac.tag_eq_maskedMAC Bs hta.accMax
    (p := (ir.field (ir.domainField c.dy)).characteristic) h.tailOk.char hTail
  have hch : ∀ k, ir.chunksH e c k =
      MAC.pack Bs.toMACBasis (ir.modularXH (ir.reader e) c.dx c.x c.real k) := by
    intro k
    simp only [chunksH, macChunkH, MAC.pack, modularXH]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [heB j]
    ring
  have hA : ir.chunksA e c.dy c.y c.real =
      ModularMac.packBits Bs.toMACBasis (ir.modularXA (ir.reader e) c.dy c.y c.real) := by
    funext k
    simp only [chunksA, macChunkA, ModularMac.packBits, MAC.pack, modularXA]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [heB j]
    exact mul_comm _ _
  have hP : ir.modularParTag e c t = ModularMac.parPad Bs.toMACBasis t.accMax
      (ir.modularCellsAt (ir.reader e) c.dy t c.real.width) := by
    simp only [modularParTag, ModularMac.parPad, MAC.pack, modularCellsAt]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [heB j]
    ring
  unfold MacSidesCheck
  rw [macSides_modular e h.tail]
  refine ⟨?_, ?_⟩
  · show MAC.sharedWitnessMAC (ir.chunksH e c) (ir.macKeyVec e c.real) + macTagPad e c.real =
      macTagMsg e c.real
    have hsw : MAC.sharedWitnessMAC (ir.chunksH e c) (ir.macKeyVec e c.real) =
        ∑ k, ir.macKeyVec e c.real k *
          MAC.pack Bs.toMACBasis (ir.modularXH (ir.reader e) c.dx c.x c.real k) := by
      unfold MAC.sharedWitnessMAC
      exact Finset.sum_congr rfl fun k _ => by rw [hch k, mul_comm]
    rw [hsw, ← hTail.tag, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · show MAC.sharedWitnessMAC (ir.chunksA e c.dy c.y c.real) (ir.macKeyVec e c.real) +
      ir.modularParTag e c t = macTagMsg e c.real
    rw [hA, hP]
    exact hy6

/-- **A modular MAC's checks give both sides' checks**: the rows and the carries' type predicate
are field `equal`s (`ValueFacts`), the H predicate too where the realization names one. -/
theorem MacModularCore.sidesCheck (F : ir.MacFacts I primeNodes) {e : ir.Env I}
    (hV : ir.ValueFacts (ir.reader e)) {pid : ℕ} {c : CrossPred} (hc : ir.CrossAt pid c)
    {t : ModularTail} (hok : ir.MacModularCore pid c t)
    (hT : ir.ModularTailHolds e c t) : ir.MacSidesCheck e c := by
  have hH := hok.toMacHosted.macH F ⟨_, hok.macFieldOk F hc⟩ hT.macH fun q hq => by
    have hh := hok.half
    simp only [macHalfB, hq] at hh
    obtain ⟨hpl, heq⟩ := macHPredB_pred hh
    exact hV.equals q hpl heq
  exact hok.sidesCheckAt F hc hT.yBits (hok.tailOk.rows_holds hV.equals)
    (hok.tailOk.carries_bool hV.equals) hH hT.ranges

end

end GordieHowe.RealizedProgram
