-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Realizations.RealizeMod
public import GordieHowe.Language.Realizations.MACEquality
public import GordieHowe.Language.RealizedProgram.Affine
public import GordieHoweNative.Language.Realizations.RealizeMac

@[expose] public section

/-!
# GordieHowe: the MAC of a cross-field `equal`, realized

The lemmas of the MAC realization of a cross-field `equal` at each of its three tails (hosted
by the `x` domain, `GordieHowe.RealizedProgram.MacHostedOk`; by no domain,
`GordieHowe.RealizedProgram.MacTwoTailOk`; the modular tail, in
`GordieHowe/Language/Realizations/ModularMacBridge.lean`; compiler/mac.h):

* **The model** (`Interp.MacModel`, a property of the interpretation, three named clauses): the
  field of every MAC tail's powers is a binary field with a polynomial basis of the tail's width
  and taps whose coordinates are the bits of the integer reading and whose elements are the
  powers of the generator (the decoding of `2`), and whose constants `2^j` decode to the
  generator's powers; the opaque function computing the target's bits returns the bits of its
  argument.
* **The powers** (`GordieHowe.RealizedProgram.reader_powers`): the powers value reads `β^(c+1)`
  (`powersB`).
* **Each side's check** (the tag's message is the masked MAC at the key of the side's chunks
  with the side's pad): the `x` side of a hosted MAC by its H half
  (`GordieHowe.RealizedProgram.checkH_of_macH`), a side over a field of odd characteristic by its
  tail `mod_2` (`GordieHowe.RealizedProgram.checkA_of_odd`), a side over a field of
  characteristic `2` by its field `equal` (`GordieHowe.RealizedProgram.checkA_of_two`).
* **Both sides** (`MacHostedOk.sidesCheck`, `MacTwoTailOk.sidesCheck`: `MacSidesCheck`) bind
  (`MacSidesCheck.agree_or_bad`, `MacKeyForm.binding`); agreeing chunks give the cross-field
  `equal` (`MacHosted.holds_of_chunks`, `MacTwoCore.holds_of_chunks`).

The H operand's Booleanity is not established here: the cross-field `equal`'s meaning
(`GordieHowe.RealizedProgram.HoldsWith`, the compiler's contract) concludes the operands' equality only where every
coordinate of the H operand reads below `2`. ML-DSA's H operand `c_enc² + c_enc` is made with
`bit_from_unchecked`; its Booleanity is established by the source program (the shuffle) and proved
in the round-by-round soundness of `Π_P₀`.

The definitions are in `GordieHoweNative/Language/Realizations/RealizeMac.lean`
(the compiled library `GordieHoweNative`); this module has their lemmas.
-/

namespace GordieHowe.RealizedProgram

open Export IOP
open scoped NNReal ENNReal

/-- **A binary MAC field of width `w` and reduction taps `taps`** (a property of the field's
representation in Lean): characteristic `2`, a polynomial basis (`Conv.ConvBasis`) whose coordinates
are the bits of the integer reading (`toNat`, bit `j` the coefficient of `g^j`) and whose elements
are the powers of the generator `g`, the decoding of `2`, and constants `2^j` decoding to `g^j` (the
H predicate's coefficients, `RealizedProgram.macHPredB`). -/
structure FieldInterp.MacFieldOk (F : FieldInterp) (w : ℕ) (taps : Finset ℕ) : Prop where
  /-- Characteristic `2`. -/
  charTwo : CharP F.K 2
  /-- The polynomial basis. -/
  basis : ∃ B : Conv.ConvBasis w taps F.K,
    (∀ x j, B.unpack x j = (F.toNat x).testBit j) ∧ ∀ j, B.e j = F.decode 2 ^ (j : ℕ)
  /-- A constant `2^j`, `j < w`, decodes to the `j`-th power of the generator (the constants are
  the polynomial-basis bits). -/
  decodePow : ∀ j < w, F.decode (2 ^ j) = F.decode 2 ^ j

/-- **Field `f` of the interpretation is a binary MAC field** of width `w` and reduction taps `taps`
(`FieldInterp.MacFieldOk`). -/
abbrev Interp.MacFieldOk (I : Interp) (f w : ℕ) (taps : Finset ℕ) : Prop := (I f).MacFieldOk w taps

/-- **The model of the tails `mod_2`** (a property of the model): for every MAC tail
`mod_2(b + macConv(r, w, nch, taps)(y), tb)`, the field of the powers `r` is a binary MAC field of
width `w` and taps `taps` (`MacFieldOk`), and the opaque function computing `tb` returns bit `i`
of its argument's first coordinate (`<mac>.target_bits`). -/
def Interp.ModTailModel (I : Interp) (ir : RealizedProgram) : Prop :=
  ∀ t < ir.predicates.length, ∀ d b r w nch taps y tb real,
    (ir.predicate t).body =
        .mod d 2 (.add (.leaf b) (.apply (.macConv r w nch taps) y)) (.leaf tb) real →
      I.MacFieldOk (ir.valueField r) w taps.toFinset ∧
        ∀ nm args, (ir.value tb).kind = .pub (.opaque nm args) → ∀ xs i,
          I.opaqueFn nm xs i = if ((xs.headD 0) 0).testBit i then 1 else 0

/-- **The model of the tails of characteristic `2`** (a property of the model): for every field
`equal` `b + macConv(r, w, nch, taps)(y) = tb`, the field of the powers `r` is a binary MAC field
of width `w` and taps `taps`, and the opaque function computing `tb` returns bit `i` of its
argument's first coordinate. -/
def Interp.CharTwoTailModel (I : Interp) (ir : RealizedProgram) : Prop :=
  ∀ t < ir.predicates.length, ∀ d b r w nch taps y tb tgt,
    (ir.predicate t).body =
        .equal d (.add (.leaf b) (.apply (.macConv r w nch taps) y)) (.leaf tb) tgt →
      I.MacFieldOk (ir.valueField r) w taps.toFinset ∧
        ∀ nm args, (ir.value tb).kind = .pub (.opaque nm args) → ∀ xs i,
          I.opaqueFn nm xs i = if ((xs.headD 0) 0).testBit i then 1 else 0

/-- **The model of the modular tails** (a property of the model): for every cross-field `equal`
`c` with a modular tail `t` whose rows are `macConv(t.weights, width, chunks, t.taps)(y') = rhs`
(`y'` the rows' operand, `ModularOperand`),
the field of the weights is a binary MAC field of the MAC's width and the record's taps, and the
opaque function of every opaque public value `rhs` reads (the tag's bits, `targetBitsB`) returns
bit `i` of its argument's first coordinate. -/
def Interp.ModularTailModel (I : Interp) (ir : RealizedProgram) : Prop :=
  ∀ p c t, ir.CrossAt p c → c.mac.tail = .modular t → ∀ y' rhs,
    (ir.predicate t.rows).body =
        .equal c.dy (.apply (.macConv t.weights c.mac.width c.mac.chunks t.taps) y') rhs
          .affine →
      I.MacFieldOk (ir.valueField t.weights) c.mac.width t.taps.toFinset ∧
        ∀ v ∈ ir.exprNodes rhs, ∀ nm args, (ir.value v).kind = .pub (.opaque nm args) →
          ∀ xs i, I.opaqueFn nm xs i = if ((xs.headD 0) 0).testBit i then 1 else 0

/-- **The interpretation of a program's MACs** (a property of the model): the model of its tails
`mod_2` (`Interp.ModTailModel`), of its tails of characteristic `2`
(`Interp.CharTwoTailModel`) and of its modular tails (`Interp.ModularTailModel`). -/
structure Interp.MacModel (I : Interp) (ir : RealizedProgram) : Prop where
  /-- The tails `mod_2`. -/
  mod : I.ModTailModel ir
  /-- The tails of characteristic `2`. -/
  two : I.CharTwoTailModel ir
  /-- The modular tails. -/
  modular : I.ModularTailModel ir

/-- **The MAC model of a program without modular tails** is its two clauses on the hosted and
two-tail tails: the clause on modular tails holds vacuously. -/
theorem Interp.macModel_iff_of_noModular {I : Interp} {ir : RealizedProgram}
    (h : ∀ p c, ir.CrossAt p c → ∀ t, c.mac.tail ≠ .modular t) :
    I.MacModel ir ↔ I.ModTailModel ir ∧ I.CharTwoTailModel ir :=
  ⟨fun hM => ⟨hM.mod, hM.two⟩, fun ⟨hmod, htwo⟩ =>
    ⟨hmod, htwo, fun p c t hc ht => absurd ht (h p c hc t)⟩⟩

section

/-- **Whether predicate `t` is a MAC tail** `mod_2(b + macConv(r, w, nch, taps)(y), tb)`, a MAC
tail of characteristic `2`, `equal(b + macConv(r, w, nch, taps)(y), tb)`, or a cross-field `equal`
whose realization has a modular tail: the predicates `Interp.MacModel` reads. -/
def isMacTail (ir : RealizedProgram) (t : ℕ) : Bool :=
  match (ir.predicate t).body with
  | .mod _ 2 (.add (.leaf _) (.apply (.macConv _ _ _ _) _)) (.leaf _) _ => true
  | .equal _ (.add (.leaf _) (.apply (.macConv _ _ _ _) _)) (.leaf _) _ => true
  | .cross ⟨_, _, _, _, _, .mac real⟩ =>
    match real.tail with
    | .hosted _ => false
    | .twoTail _ => false
    | .modular _ => true
  | _ => false

/-- **Whether a predicate body is a MAC tail**: `isMacTail` at a predicate read from a walk of the
predicates (`isMacTail_eq`). -/
def PredBody.isMacTail : PredBody → Bool
  | .mod _ 2 (.add (.leaf _) (.apply (.macConv _ _ _ _) _)) (.leaf _) _ => true
  | .equal _ (.add (.leaf _) (.apply (.macConv _ _ _ _) _)) (.leaf _) _ => true
  | .cross ⟨_, _, _, _, _, .mac real⟩ =>
    match real.tail with
    | .hosted _ => false
    | .twoTail _ => false
    | .modular _ => true
  | _ => false

theorem isMacTail_eq (ir : RealizedProgram) (t : ℕ) :
    ir.isMacTail t = (ir.predicate t).body.isMacTail := rfl

/-- **Every MAC tail of the program has its powers in field `f`, chunk width `w` and taps `taps`,
and its target's bits computed by the opaque function `nm`, no tail has characteristic `2`, and
the rows of every modular tail are an affine `macConv` equality with its weights in field `f`,
width `w` and taps `taps` and every opaque public value their right side reads computed by `nm`**
(decided; a modular tail whose rows have another shape fails): the program's part of
`Interp.MacModel` (`Interp.macModel_of_tails`). -/
def macTailsAt (ir : RealizedProgram) (f w : ℕ) (taps : Finset ℕ) (nm : String) : Bool :=
  ir.predicates.all fun p =>
    match p.body with
    | .mod _ 2 (.add (.leaf _) (.apply (.macConv r w' _ taps') _)) (.leaf tb) _ =>
      ir.valueField r == f && w' == w && decide (taps'.toFinset = taps) &&
        match (ir.value tb).kind with
        | .pub (.opaque nm' _) => nm' == nm
        | _ => false
    | .equal _ (.add (.leaf _) (.apply (.macConv _ _ _ _) _)) (.leaf _) _ => false
    | .cross ⟨_, _, _, _, _, .mac real⟩ =>
      match real.tail with
      | .modular t =>
        match (ir.predicate t.rows).body with
        | .equal _ (.apply (.macConv r w' _ taps') _) rhs .affine =>
          ir.valueField r == f && w' == w && decide (taps'.toFinset = taps) &&
            (ir.exprNodes rhs).all fun v =>
              match (ir.value v).kind with
              | .pub (.opaque nm' _) => nm' == nm
              | _ => true
        | _ => false
      | .hosted _ => true
      | .twoTail _ => true
    | _ => true

end

/-- **The MAC model from the program's MAC tails** (`RealizedProgram.macTailsAt`): where every MAC tail has
its powers in field `f` of width `w` and taps `taps` and its target's bits computed by `nm`, the
interpretation is a MAC model when `f` is a binary MAC field of that width and those taps
(`MacFieldOk`) and `nm` returns the bits of its argument. -/
theorem Interp.macModel_of_tails {I : Interp} {ir : RealizedProgram} {f w : ℕ} {taps : Finset ℕ}
    {nm : String} (h : ir.macTailsAt f w taps nm = true) (hF : I.MacFieldOk f w taps)
    (hop : ∀ xs i, I.opaqueFn nm xs i = if ((xs.headD 0) 0).testBit i then 1 else 0) :
    I.MacModel ir := by
  refine ⟨fun t ht d b r w' nch taps' y tb real hb => ?_,
    fun t ht d b r w' nch taps' y tb tgt hb => ?_, fun p c t hc hmt y' rhs hr => ?_⟩
  · have h1 := List.all_eq_true.1 h _ (predicate_mem ht)
    simp only [hb, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨hr, rfl⟩, rfl⟩, hk⟩ := h1
    refine ⟨hr ▸ hF, fun nm' args hk' xs i => ?_⟩
    rw [hk'] at hk
    simp only [beq_iff_eq] at hk
    rw [hk]
    exact hop xs i
  · have h1 := List.all_eq_true.1 h _ (predicate_mem ht)
    simp [hb] at h1
  · have h1 := List.all_eq_true.1 h _ (predicate_mem hc.lt)
    have hcb := hc.body
    rcases c with ⟨dx, x, dy, y, k, real | real⟩
    -- a link's default MAC realization has a hosted tail
    swap
    · simp at hmt
    dsimp only [CrossPred.mac_mk_mac] at hmt hr ⊢
    simp only [hcb, hmt, hr, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h1
    obtain ⟨⟨⟨hr', rfl⟩, rfl⟩, hall⟩ := h1
    refine ⟨hr' ▸ hF, fun v hv nm' args hk xs i => ?_⟩
    have hv' := List.all_eq_true.1 hall v hv
    rw [hk] at hv'
    simp only [beq_iff_eq] at hv'
    rw [hv']
    exact hop xs i

/-- **A program without MAC tails constrains no interpretation's MACs** (`Interp.MacModel` holds
vacuously), checked in one walk of the predicates. -/
theorem Interp.macModel_of_noTail {I : Interp} {ir : RealizedProgram}
    (hw : ir.predicates.all (fun p => !p.body.isMacTail) = true) : I.MacModel ir := by
  have h : ∀ t < ir.predicates.length, ir.isMacTail t = false := fun t ht => by
    have := List.all_eq_true.1 hw _ (predicate_mem ht)
    rw [isMacTail_eq]
    simpa using this
  refine ⟨fun t ht d b r w nch taps y tb real hb => ?_, fun t ht d b r w nch taps y tb tgt hb => ?_,
    fun p c t hc hmt y' rhs hr => ?_⟩
  · have := h t ht
    simp [RealizedProgram.isMacTail, hb] at this
  · have := h t ht
    simp [RealizedProgram.isMacTail, hb] at this
  · have := h p hc.lt
    have hcb := hc.body
    rcases c with ⟨dx, x, dy, y, k, real | real⟩
    · dsimp only [CrossPred.mac_mk_mac] at hmt
      simp [RealizedProgram.isMacTail, hcb, hmt] at this
    -- a link's default MAC realization has a hosted tail
    · simp at hmt

section

variable {ir : RealizedProgram} {I : Interp} {primeNodes : ℕ → List String} {L : ℕ → ℕ → Option Ivl}

/-! ## Reading values -/

/-- **A public expression reads its expression** one level down. -/
theorem reader_of_pubExpr (e : ir.Env I) {v : ℕ} {E : Expr} (hk : (ir.value v).kind = .pub (.expr E))
    (i : ℕ) : ir.reader e v i = ir.evalE (ir.read e ir.values.length) (ir.valueField v) E i := by
  simp only [reader, fuel, read, hk]

/-- **A public expression's leaf** reads its expression one level down, in its field. -/
theorem evalE_leaf_pubExpr (e : ir.Env I) {v f : ℕ} {E : Expr}
    (hk : (ir.value v).kind = .pub (.expr E)) (hf : ir.valueField v = f) (i : ℕ) :
    ir.evalE (ir.reader e) f (.leaf v) i = ir.evalE (ir.read e ir.values.length) f E i := by
  rw [evalE_leaf, reader_of_pubExpr e hk, castElt_evalE hf]

/-- **A challenge value reads its challenge** at any positive level. -/
theorem read_of_challenge (e : ir.Env I) {v c n : ℕ} (hk : (ir.value v).kind = .challenge c)
    (hn : 0 < n) (i : ℕ) : ir.read e n v i = castElt (e.chal c i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [read, hk]

/-- **A constant reads its entries** at any positive level. -/
theorem read_of_constant (e : ir.Env I) {v n : ℕ} {es : List ℕ}
    (hk : (ir.value v).kind = .constant es) (hn : 0 < n) (i : ℕ) :
    ir.read e n v i = (I (ir.valueField v)).decode (es.getD i 0) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [read, hk]

/-- **A message reads its late value plus its pad** at any positive level. -/
theorem read_of_message (e : ir.Env I) {v u n : ℕ} (hk : (ir.value v).kind = .message u)
    (hn : 0 < n) (i : ℕ) : ir.read e n v i = castElt (e.late u i + e.asg.pad u i) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [read, hk]

/-! ## The powers -/

/-- **The powers map's entries**: entry `c · nch + t` is `0` for `t ≤ c` and `1` otherwise. -/
theorem powersMap_getD {nch c t : ℕ} (hc : c < nch) (ht : t < nch) :
    (powersMap nch).getD (c * nch + t) 0 = if t ≤ c then 0 else 1 := by
  have hlt : c * nch + t < nch * nch := by nlinarith
  rw [List.getD_eq_getElem?_getD, powersMap, List.getElem?_map, List.getElem?_range hlt]
  simp only [Option.map_some, Option.getD_some]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht,
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt ht, Nat.zero_add]

/-- **A product of `β` at the first `c + 1` of `n` positions and `1` elsewhere** is `β^(c+1)`. -/
theorem prod_range_ite {K : Type*} [CommMonoid K] (β : K) (c : ℕ) :
    ∀ n, c < n → ((List.range n).map fun t => if t ≤ c then β else 1).prod = β ^ (c + 1)
  | 0, h => absurd h (Nat.not_lt_zero _)
  | n + 1, h => by
    rw [List.range_succ, List.map_append, List.prod_append]
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h | rfl
    · rw [prod_range_ite β c n h]
      simp [show ¬ n ≤ c by omega]
    · have hall : ((List.range c).map fun t => if t ≤ c then β else 1) =
          List.replicate c β := by
        rw [List.eq_replicate_iff]
        refine ⟨by simp, fun b hb => ?_⟩
        obtain ⟨t, ht, rfl⟩ := List.mem_map.1 hb
        rw [if_pos (by simp at ht; omega)]
      simp [hall, List.prod_replicate, pow_succ]

/-- **The powers value reads the key's powers** (`powersB`) at every level from `2` on:
coordinate `c < nch` is `β^(c+1)`, `β` coordinate `0` of the key, read in the powers' field. -/
theorem read_powers (hL : I.Lawful ir primeNodes) (e : ir.Env I) {r key nch f : ℕ}
    (hf : f < ir.fields.length) (h2 : 1 < ir.charOf f) (h : ir.powersB r key nch f = true) {n : ℕ}
    (hn : 0 < n) {c : ℕ} (hc : c < nch) :
    (castElt (ir.read e (n + 1) r c) : (I f).K) = (castElt (e.chal key 0) : (I f).K) ^ (c + 1) := by
  unfold powersB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hr, hrf⟩, hkf⟩, h⟩ := h
  split at h
  · rename_i m idx kv one hk
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, hidx⟩, hkv⟩, hsz⟩, hkvf⟩, hkey⟩, hone⟩ := h
    replace hidx := (IndexMap.toList_of_sameB _ _ _ hidx).trans (toList_powersRuns _)
    -- the key's value
    have hkv' : ∀ i, (castElt (ir.read e n kv i) : (I f).K) = castElt (e.chal key i) := by
      intro i
      revert hkey
      cases hkk : (ir.value kv).kind <;> simp
      rename_i c'
      rintro rfl
      rw [read_of_challenge e hkk hn, castElt_castElt_eq, if_pos (hkf.trans hkvf.symm)]
    -- the constant one
    have hone' : (castElt (ir.read e n one 0) : (I f).K) = 1 := by
      unfold constAll at hone
      split at hone
      · rename_i es hk1
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hone
        obtain ⟨⟨hn1, hall⟩, hof⟩ := hone
        have h0 : es.getD 0 0 = 1 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact hall _ (List.getElem_mem _)
        rw [read_of_constant e hk1 hn, h0, hL.decode_natCast _ (hof ▸ hf) 1 (hof ▸ h2)]
        exact_mod_cast castElt_natCast hof 1
      · cases hone
    have hlenkv : Expr.len ir (ir.refLen ir.exprs.length) (.leaf kv) = 1 := by
      simp [Expr.len, hsz]
    have hrd : ir.read e (n + 1) r c = ir.evalE (ir.read e n) (ir.valueField r)
        (.prod m (.reindex idx (.concat (.leaf kv) (.leaf one)))) c := by
      simp only [read, hk]
    rw [hrd, castElt_evalE hrf]
    simp only [evalE, Expr.eval]
    rw [← prod_range_ite _ c m hc]
    congr 1
    refine List.map_congr_left fun t ht => ?_
    rw [List.mem_range] at ht
    rw [IndexMap.entry_eq_getD_toList, hidx, powersMap_getD hc ht]
    split_ifs with htc h0 h1
    · exact hkv' 0
    · rw [hlenkv] at h0
      omega
    · rw [hlenkv] at h1
      omega
    · rw [hlenkv]
      exact hone'
  · cases h

/-- **The powers value reads the key's powers** (`powersB`): coordinate `c < nch` is `β^(c+1)`, `β`
coordinate `0` of the key, read in the powers' field. -/
theorem reader_powers (hL : I.Lawful ir primeNodes) (e : ir.Env I) {r key nch f : ℕ}
    (hf : f < ir.fields.length) (h2 : 1 < ir.charOf f) (h : ir.powersB r key nch f = true) {c : ℕ}
    (hc : c < nch) :
    (castElt (ir.reader e r c) : (I f).K) = (castElt (e.chal key 0) : (I f).K) ^ (c + 1) := by
  have hr : r < ir.values.length := by
    unfold powersB at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1
  exact read_powers hL e hf h2 h (n := ir.values.length) (by omega) hc

/-- **The weights value reads the key vector** (`macWeightsB`): coordinate `c` is the weight `r_c`
of the key form (`macKeyVec`), the key's powers for `powers` (`reader_powers`), the key's
coordinate `c` for `independent`. -/
theorem reader_macWeights (hL : I.Lawful ir primeNodes) (e : ir.Env I) {r : ℕ}
    {real : MacRealization} (hf : real.macField < ir.fields.length)
    (h2 : 1 < ir.charOf real.macField) (h : ir.macWeightsB r real = true) (c : Fin real.chunks) :
    (castElt (ir.reader e r c) : (I real.macField).K) = ir.macKeyVec e real c := by
  unfold macWeightsB keyWeightsB at h
  cases hk : real.keys <;> simp only [hk] at h
  · rw [macKeyVec_powers e hk, reader_powers hL e hf h2 h c.2]
    rfl
  · unfold keyValueB at h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨-, hrf⟩, hkf⟩, -⟩, hrk⟩ := h
    split at hrk
    · rename_i j hj
      simp only [beq_iff_eq] at hrk
      subst hrk
      rw [macKeyVec_independent e hk]
      exact castElt_reader_of_challenge e hj (hkf.trans hrf.symm) c
    · cases hrk

/-! ## Casts between equal field identifiers -/

theorem toNat_castElt_of_eq {a b : ℕ} (h : a = b) (x : (I a).K) :
    (I b).toNat (castElt x) = (I a).toNat x := by
  subst h
  simp

theorem castElt_inj_of_eq {a b : ℕ} (h : a = b) {x y : (I a).K} :
    (castElt x : (I b).K) = castElt y ↔ x = y := by
  subst h
  simp

theorem castElt_one_of_eq {a b : ℕ} (h : a = b) : (castElt (1 : (I a).K) : (I b).K) = 1 := by
  subst h
  simp

/-! ## Bits from intervals -/

/-- **An expression read within `[0, 1]`** at the reader `rd` in domain `d`: every coordinate's
integer reading lies in `[0, 1]` and casts to its value (a derivation's `ivl d e 0 1` fact). -/
def Bits01 (ir : RealizedProgram) (rd : ir.Valuation I) (d : ℕ) (e : Expr) : Prop :=
  ∀ i < ir.exprLen e, 0 ≤ ir.evalIntWith rd d e i ∧ ir.evalIntWith rd d e i ≤ 1 ∧
    ((ir.evalIntWith rd d e i : ℤ) : (I (ir.domainField d)).K) = ir.evalWith rd d e i

/-- **An expression read within `[0, 1]` reads bits.** -/
theorem Bits01.bit {rd : ir.Valuation I} {d : ℕ} {e : Expr} (h : Bits01 ir rd d e) {i : ℕ}
    (hi : i < ir.exprLen e) : ir.evalWith rd d e i = 0 ∨ ir.evalWith rd d e i = 1 := by
  obtain ⟨h0, h1, hc⟩ := h i hi
  rw [← hc]
  rcases (by omega : ir.evalIntWith rd d e i = 0 ∨ ir.evalIntWith rd d e i = 1) with h | h <;>
    simp [h]

/-- **An expression read within `[0, 1]` reads its indicator on the integers.** -/
theorem Bits01.ite {rd : ir.Valuation I} {d : ℕ} {e : Expr} (h : Bits01 ir rd d e) {i : ℕ}
    (hi : i < ir.exprLen e) :
    ir.evalIntWith rd d e i = if ir.evalWith rd d e i = 1 then 1 else 0 := by
  obtain ⟨h0, h1, hc⟩ := h i hi
  rcases (by omega : ir.evalIntWith rd d e i = 0 ∨ ir.evalIntWith rd d e i = 1) with h | h
  · rw [h, if_neg]
    rw [← hc, h]
    simp
  · rw [h, if_pos]
    rw [← hc, h]
    simp

/-- **A value read within `[0, 1]` reads its indicator on the integers.** -/
theorem Bits01.leaf_ite {rd : ir.Valuation I} {d b : ℕ} (h : Bits01 ir rd d (.leaf b)) {i : ℕ}
    (hi : i < (ir.value b).size) :
    ir.intOf rd b i = if (castElt (rd b i) : (I (ir.domainField d)).K) = 1 then 1 else 0 :=
  h.ite hi

/-- **An expression with an interval within `[0, 1]` reads bits** (`exprIvl`, at `p > 2`), under the
leaf facts. -/
theorem bits_of_ivl (hwf : ir.WellFormed) (hI : I.Registered ir) (hL : I.Lawful ir primeNodes)
    {rd : ir.Valuation I} (hF : ir.LeafFacts rd) {sr : List (ℕ × ℕ)} (hK : ir.ShiftFacts rd sr)
    (hLok : ir.LeafIvlsOk primeNodes sr L) {d : ℕ} (hd : d < ir.domains.length)
    (h2 : 2 < ir.charOf (ir.domainField d)) {e : Expr} (he : ir.ExprOk (ir.domainField d) e)
    (hw : IvlWithin (ir.exprIvl L (ir.domainField d) e) 0 1) {i : ℕ}
    (hi : i < ir.exprLen e) : ir.evalWith rd d e i = 0 ∨ ir.evalWith rd d e i = 1 := by
  obtain ⟨⟨h0, h1⟩, hc⟩ := exprIvl_within hwf hI hL hF hK hLok hd h2 he hw hi
  rw [← hc]
  rcases (by omega : ir.evalIntWith rd d e i = 0 ∨ ir.evalIntWith rd d e i = 1) with h | h <;>
    simp [h]

/-- **An expression with an interval within `[0, 1]` is read within `[0, 1]`** (`Bits01`), under
the leaf facts. -/
theorem bits01_of_ivl (hwf : ir.WellFormed) (hI : I.Registered ir) (hL : I.Lawful ir primeNodes)
    {rd : ir.Valuation I} (hF : ir.LeafFacts rd) {sr : List (ℕ × ℕ)} (hK : ir.ShiftFacts rd sr)
    (hLok : ir.LeafIvlsOk primeNodes sr L) {d : ℕ} (hd : d < ir.domains.length)
    (h2 : 2 < ir.charOf (ir.domainField d)) {e : Expr} (he : ir.ExprOk (ir.domainField d) e)
    (hw : IvlWithin (ir.exprIvl L (ir.domainField d) e) 0 1) : Bits01 ir rd d e := fun i hi => by
  obtain ⟨⟨h0, h1⟩, hc⟩ := exprIvl_within hwf hI hL hF hK hLok hd h2 he hw hi
  exact ⟨h0, h1, hc⟩

/-! ## Shared expressions on the integers -/

/-- **A shared expression's integer value does not depend on the levels** past its index, when the
shared expressions read only entries of smaller index. -/
theorem refInt_stable (ho : ir.RefsOrdered) (rd : ir.Valuation I) (f : ℕ) :
    ∀ k, k < ir.exprs.length → ∀ n m, k < n → k < m → ir.refInt rd f n k = ir.refInt rd f m k
  | k, hk, n + 1, m + 1, hn, hm => by
    funext i
    simp only [refInt]
    exact congrFun (Expr.evalInt_congr ir (ir.expr k) (fun _ _ => ⟨rfl, rfl⟩) fun k' hk' =>
      have := ho k hk k' hk'
      refInt_stable ho rd f k' (by omega) n m (by omega) (by omega)) i

/-- **A reference reads its shared expression on the integers.** -/
theorem evalInt_ref (ho : ir.RefsOrdered) (rd : ir.Valuation I) (f : ℕ) {k : ℕ}
    (hk : k < ir.exprs.length) :
    Expr.evalInt ir f rd (ir.intOf rd) (ir.refInt rd f ir.exprs.length) (ir.refLen ir.exprs.length)
        (.ref k) =
      Expr.evalInt ir f rd (ir.intOf rd) (ir.refInt rd f ir.exprs.length) (ir.refLen ir.exprs.length)
        (ir.expr k) := by
  funext i
  simp only [Expr.evalInt]
  rw [refInt_stable ho rd _ k hk _ (k + 1) hk (by omega)]
  simp only [refInt]
  exact congrFun (Expr.evalInt_congr ir (ir.expr k) (fun _ _ => ⟨rfl, rfl⟩) fun k' hk' =>
    have := ho k hk k' hk'
    refInt_stable ho rd _ k' (by omega) _ _ (by omega) (by omega)) i

/-- **A reference reads its shared expression on the integers.** -/
theorem evalIntWith_ref (ho : ir.RefsOrdered) (rd : ir.Valuation I) (d : ℕ) {k : ℕ}
    (hk : k < ir.exprs.length) : ir.evalIntWith rd d (.ref k) = ir.evalIntWith rd d (ir.expr k) :=
  evalInt_ref ho rd _ hk

/-! ## Operands padded by zeros -/

/-- **A coordinate below the length reads unpadded.** -/
theorem evalPad_of_lt {rd : ir.Valuation I} {d : ℕ} {e : Expr} {i : ℕ} (h : i < ir.exprLen e) :
    ir.evalPad rd d e i = ir.evalWith rd d e i := if_pos h

/-- **A coordinate past the length reads `0` padded.** -/
theorem evalPad_of_le {rd : ir.Valuation I} {d : ℕ} {e : Expr} {i : ℕ} (h : ir.exprLen e ≤ i) :
    ir.evalPad rd d e i = 0 := if_neg (by omega)

/-- **`z'` reads `z` followed by zeros to `N` coordinates** at the reader `rd` in domain `d` (a fact
about values: the realization of a MAC reads its operand of at most `chunks · width` coordinates
through `z'`): `z'` has `N` coordinates and `z` at most `N`; padded by zeros (`evalPad`), they read
alike; on the integers, coordinate `i < N` of `z'` is `z`'s below `z`'s length and `0` past it. -/
def PadsTo (rd : ir.Valuation I) (d : ℕ) (z' z : Expr) (N : ℕ) : Prop :=
  ir.exprLen z' = N ∧ ir.exprLen z ≤ N ∧ (∀ i, ir.evalPad rd d z' i = ir.evalPad rd d z i) ∧
    ∀ i < N, ir.evalIntWith rd d z' i = if i < ir.exprLen z then ir.evalIntWith rd d z i else 0

/-- **The value a view source reads**: `g b j` at coordinate `j` of `b`, `z` at a zero. -/
def srcVal {α : Type*} (g : Expr → ℕ → α) (z : α) : Option (Expr × ℕ) → α
  | some (b, j) => g b j
  | none => z

/-- **A view reads where `viewSrc` says**, in field `f`, at a reader reading constants as
constants: coordinate `j` of `b` (on the field and on the integers), or `0`. -/
theorem viewSrc_sound (ho : ir.RefsOrdered) (hI : I.Registered ir) (hL : I.Lawful ir primeNodes)
    {rd : ir.Valuation I}
    (hK : ∀ v es, (ir.value v).kind = .constant es → ∀ i,
      rd v i = (I (ir.valueField v)).decode (es.getD i 0))
    {f : ℕ} (hf : f < ir.fields.length) (hc0 : 0 < ir.charOf f) :
    ∀ n e i, ir.evalE rd f e i = srcVal (ir.evalE rd f) 0 (ir.viewSrc f n e i) ∧
      Expr.evalInt ir f rd (ir.intOf rd) (ir.refInt rd f ir.exprs.length)
          (ir.refLen ir.exprs.length) e i =
        srcVal (Expr.evalInt ir f rd (ir.intOf rd) (ir.refInt rd f ir.exprs.length)
          (ir.refLen ir.exprs.length)) 0 (ir.viewSrc f n e i)
  | 0, e, i => ⟨rfl, rfl⟩
  | n + 1, e, i => by
    cases e with
    | reindex idx e' =>
      simp only [viewSrc]
      exact viewSrc_sound ho hI hL hK hf hc0 n e' _
    | concat a b =>
      simp only [viewSrc]
      split_ifs with hia
      · have := viewSrc_sound ho hI hL hK hf hc0 n a i
        simp only [evalE, Expr.eval, Expr.evalInt] at this ⊢
        rw [if_pos (show i < Expr.len ir (ir.refLen ir.exprs.length) a from hia),
          if_pos (show i < Expr.len ir (ir.refLen ir.exprs.length) a from hia)]
        exact this
      · have := viewSrc_sound ho hI hL hK hf hc0 n b (i - ir.exprLen a)
        simp only [evalE, Expr.eval, Expr.evalInt] at this ⊢
        rw [if_neg (show ¬ i < Expr.len ir (ir.refLen ir.exprs.length) a from hia),
          if_neg (show ¬ i < Expr.len ir (ir.refLen ir.exprs.length) a from hia)]
        exact this
    | leaf c =>
      simp only [viewSrc]
      split
      · rename_i es hk
        split_ifs with hc
        · obtain ⟨hes, hvf, -⟩ := hc
          simp only [srcVal]
          refine ⟨?_, ?_⟩
          · simp only [evalE, Expr.eval]
            rw [hK c es hk i, hes, hL.decode_natCast _ (hvf ▸ hf) 0 (by
              simp only [charOf] at hc0; rw [hvf]; exact hc0)]
            simp
          · simp only [Expr.evalInt, intOf, hk, hes, FieldInterp.centered]
            have hch := hI.characteristic _ (hvf ▸ hf)
            simp only [charOf] at hc0
            rw [if_pos (by rw [hch, hvf]; omega)]
            rfl
        · exact ⟨rfl, rfl⟩
      · exact ⟨rfl, rfl⟩
    | ref k =>
      simp only [viewSrc]
      split_ifs with hk
      · have := viewSrc_sound ho hI hL hK hf hc0 n (ir.expr k) i
        rw [congrFun (evalE_ref ho rd f hk) i, congrFun (evalInt_ref ho rd f hk) i]
        exact this
      · exact ⟨rfl, rfl⟩
    | _ => exact ⟨rfl, rfl⟩

/-- **Agreeing view sources read alike** (`srcEqB`). -/
theorem srcEqB_eval {α : Type*} {o o' : Option (Expr × ℕ)} (h : srcEqB o o' = true)
    (g : Expr → ℕ → α) (z : α) : srcVal g z o = srcVal g z o' := by
  rcases o with _ | ⟨a, i⟩ <;> rcases o' with _ | ⟨b, j⟩ <;> simp only [srcEqB, Bool.and_eq_true,
    beq_iff_eq, Bool.false_eq_true] at h
  · rfl
  · obtain ⟨hab, rfl⟩ := h
    rw [Expr.eq_of_beq hab]

/-- **`zeroPadWalkB` is sound**: `z'` reads `z` followed by zeros (`PadsTo`), at a reader reading
constants as constants. -/
theorem padsTo_of_zeroPadWalkB (ho : ir.RefsOrdered) (hI : I.Registered ir) (hL : I.Lawful ir primeNodes)
    {rd : ir.Valuation I}
    (hK : ∀ v es, (ir.value v).kind = .constant es → ∀ i,
      rd v i = (I (ir.valueField v)).decode (es.getD i 0))
    {d N : ℕ} {z' z : Expr} (hdF : ir.domainField d < ir.fields.length)
    (hc0 : 0 < ir.charOf (ir.domainField d)) (h : ir.zeroPadWalkB (ir.domainField d) N z' z = true) :
    ir.PadsTo rd d z' z N := by
  unfold zeroPadWalkB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at h
  obtain ⟨⟨hl', hl⟩, hall⟩ := h
  have hv := viewSrc_sound ho hI hL hK hdF hc0 padFuel
  refine ⟨hl', hl, fun i => ?_, fun i hi => ?_⟩
  · unfold evalPad
    by_cases hiN : i < N
    · rw [if_pos (hl' ▸ hiN)]
      have he := srcEqB_eval (hall i hiN) (ir.evalE rd (ir.domainField d)) 0
      simp only [evalWith]
      rw [(hv z' i).1, he]
      by_cases hin : i < ir.exprLen z
      · rw [if_pos hin, if_pos hin, (hv z i).1]
      · rw [if_neg hin, if_neg hin]
        rfl
    · rw [if_neg (by omega), if_neg (by omega)]
  · have he := srcEqB_eval (hall i hi) (Expr.evalInt ir (ir.domainField d) rd
      (ir.intOf rd) (ir.refInt rd (ir.domainField d) ir.exprs.length) (ir.refLen ir.exprs.length)) 0
    simp only [evalIntWith]
    rw [(hv z' i).2, he]
    by_cases hin : i < ir.exprLen z
    · rw [if_pos hin, if_pos hin, (hv z i).2]
    · rw [if_neg hin, if_neg hin]
      rfl

/-- **`zeroPadB` is sound**: `z'` reads `z` followed by zeros (`PadsTo`), at a reader reading
constants as constants. -/
theorem padsTo_of_zeroPadB (ho : ir.RefsOrdered) (hI : I.Registered ir) (hL : I.Lawful ir primeNodes)
    {rd : ir.Valuation I}
    (hK : ∀ v es, (ir.value v).kind = .constant es → ∀ i,
      rd v i = (I (ir.valueField v)).decode (es.getD i 0))
    {d N : ℕ} {z' z : Expr} (hdF : ir.domainField d < ir.fields.length)
    (hc0 : 0 < ir.charOf (ir.domainField d)) (h : ir.zeroPadB (ir.domainField d) N z' z = true) :
    ir.PadsTo rd d z' z N := by
  unfold zeroPadB at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hb, hl⟩ | h
  · obtain rfl := Expr.eq_of_beq hb
    refine ⟨hl, hl.le, fun _ => rfl, fun i hi => ?_⟩
    rw [if_pos (hl ▸ hi)]
  · exact padsTo_of_zeroPadWalkB ho hI hL hK hdF hc0 h

/-- **An operand read padded by zeros is read within `[0, 1]`** where the operand is (`PadsTo`). -/
theorem bits01_of_padsTo {rd : ir.Valuation I} {d N : ℕ} {z' z : Expr}
    (h : ir.PadsTo rd d z' z N) (hz : Bits01 ir rd d z) : Bits01 ir rd d z' := by
  obtain ⟨hl', -, hv, hint⟩ := h
  intro i hi
  have hiN : i < N := hl' ▸ hi
  have hev := hv i
  rw [evalPad_of_lt hi] at hev
  rw [hev, hint i hiN]
  by_cases hin : i < ir.exprLen z
  · rw [if_pos hin, evalPad_of_lt hin]
    exact hz i hin
  · rw [if_neg hin, evalPad_of_le (Nat.le_of_not_lt hin)]
    simp

/-- **The chunks of an operand padded by zeros are the operand's** (`PadsTo`). -/
theorem macChunkA_of_padsTo {rd : ir.Valuation I} {d N : ℕ} {z' z : Expr}
    (h : ir.PadsTo rd d z' z N) (f w c : ℕ) : ir.macChunkA rd f d z' w c = ir.macChunkA rd f d z w c := by
  simp only [macChunkA, h.2.2.1]

/-- **The H chunks of an operand padded by zeros are the operand's** (`PadsTo`). -/
theorem macChunkH_of_padsTo {rd : ir.Valuation I} {d N : ℕ} {z' z : Expr}
    (h : ir.PadsTo rd d z' z N) (f w c : ℕ) : ir.macChunkH rd f d z' w c = ir.macChunkH rd f d z w c := by
  simp only [macChunkH, h.2.2.1]

/-- **The target's bits read the bits of the tag's message** (`targetBitsB`), under the model's
opaque function: coordinate `m` is the cast of bit `m` of the message's integer reading. -/
theorem reader_targetBits (hwf : ir.WellFormed) (hL : I.Lawful ir primeNodes) (e : ir.Env I)
    {tb dy tag : ℕ} (h : ir.targetBitsB tb dy tag = true) (hd : dy < ir.domains.length)
    (h2 : 1 < ir.charOf (ir.domainField dy))
    (htf : ∀ nm args, (ir.value tb).kind = .pub (.opaque nm args) → ∀ xs i,
      I.opaqueFn nm xs i = if ((xs.headD 0) 0).testBit i then 1 else 0) (m : ℕ) :
    ∃ bt : ℕ, bt < 2 ∧ ir.reader e tb m = (bt : (I (ir.valueField tb)).K) ∧
      (bt = 1 ↔ ((I (ir.valueField tag)).toNat (e.late tag 0 + e.asg.pad tag 0)).testBit m) := by
  unfold targetBitsB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨htbl, htf'⟩, -⟩, h⟩ := h
  split at h
  · rename_i nm msg hk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hml, hmf⟩, h⟩ := h
    split at h
    · rename_i u hmk
      simp only [beq_iff_eq] at h
      subst h
      have hf := domainField_lt hwf hd
      have hlen : 0 < ir.values.length := by omega
      refine ⟨if ((I (ir.valueField u)).toNat (e.late u 0 + e.asg.pad u 0)).testBit m
        then 1 else 0, by split_ifs <;> omega, ?_, by split_ifs <;> simp_all⟩
      rw [show ir.reader e tb m = _ from by simp only [reader, fuel, read, hk]; rfl]
      simp only [List.cons_ne_nil, ↓reduceIte]
      rw [htf nm [msg] hk, List.map_cons, List.headD_cons, read_of_message e hmk hlen,
        toNat_castElt_of_eq hmf.symm]
      rw [htf']
      split_ifs
      · exact hL.decode_natCast _ hf 1 (by simp only [charOf] at h2; omega)
      · exact hL.decode_natCast _ hf 0 (by simp only [charOf] at h2; omega)
    · cases h
  · cases h

/-- **An element reading below `2` is `0` or `1`** in a field with a basis whose coordinates are
the bits of the integer reading (`MacFieldOk`) and whose first element is `1`: its bits above `0`
vanish, so it is `0` or the first basis element. -/
theorem eq_zero_or_one_of_toNat_lt_two {f w : ℕ} (hw : 0 < w) (B : MACBasis w (I f).K)
    (hunp : ∀ z j, B.unpack z j = ((I f).toNat z).testBit j) (he : B.e ⟨0, hw⟩ = 1)
    {z : (I f).K} (hz : (I f).toNat z < 2) : z = 0 ∨ z = 1 := by
  rw [← B.pack_unpack z, Finset.sum_eq_single (⟨0, hw⟩ : Fin w)]
  · by_cases h : B.unpack z ⟨0, hw⟩
    · right
      rw [if_pos h, he]
    · left
      rw [if_neg h]
  · intro j _ hj
    have hj0 : 0 < (j : ℕ) := Nat.pos_of_ne_zero fun h => hj (Fin.ext h)
    rw [if_neg]
    rw [hunp, Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hz
      (by simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) hj0))]
    exact Bool.false_ne_true
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **Equal chunks of bits give the cross-field `equal`**: where the chunks of the H operand (in the
MAC field `dx`'s, of characteristic `2`, with a basis whose coordinates are the bits of the integer
reading and whose first element is `1`) and of the A operand's bits read into it agree, and the A
operand reads bits, the cross-field `equal` holds in the compiler's contract: the A operand's
readings are bits, and where every coordinate of the H operand reads below `2` (so is a bit,
`eq_zero_or_one_of_toNat_lt_two`), the operands' readings agree. -/
theorem crossHolds_of_chunks (hL : I.Lawful ir primeNodes) {rd : ir.Valuation I} {dx dy : ℕ}
    {x y : Expr} {k : CrossKind} {real : MacRealization}
    (hfx : ir.domainField dx = real.macField) (hmf : real.macField < ir.fields.length)
    (hdF : ir.domainField dy < ir.fields.length) (hch2 : ir.charOf real.macField = 2)
    (h2 : 2 < ir.charOf (ir.domainField dy)) (hw1 : k.width = 1) (hw0 : 0 < real.width)
    (hlenX : ir.exprLen x ≤ real.chunks * real.width)
    (hlenY : ir.exprLen y = ir.exprLen x)
    (hyb : ∀ i < ir.exprLen y, ir.evalWith rd dy y i = 0 ∨ ir.evalWith rd dy y i = 1)
    (B : MACBasis real.width (I real.macField).K)
    (hunp : ∀ z j, B.unpack z j = ((I real.macField).toNat z).testBit j)
    (he : B.e ⟨0, hw0⟩ = 1) (hch : ∀ c : Fin real.chunks,
      MAC.pack B (fun i => castElt (ir.evalPad rd dx x (c * real.width + i))) =
        MAC.pack B fun j => if ir.evalPad rd dy y (c * real.width + j) = 1 then 1 else 0) :
    ir.HoldsWith rd (.cross ⟨dx, x, dy, y, k, .mac real⟩) := by
  have hdxf : ir.domainField dx < ir.fields.length := hfx ▸ hmf
  have hcx : 1 < (ir.field (ir.domainField dx)).characteristic := by
    rw [hfx]
    simp only [charOf] at hch2
    omega
  have hcy : 1 < (ir.field (ir.domainField dy)).characteristic := by
    simp only [charOf] at h2
    omega
  have hone1 : ∀ {a : ℕ}, a < ir.fields.length → 1 < (ir.field a).characteristic →
      (I a).toNat 1 = 1 := fun ha h1 => by simpa using hL.toNat_natCast _ ha 1 h1
  have hzero0 : ∀ {a : ℕ}, a < ir.fields.length → 0 < (ir.field a).characteristic →
      (I a).toNat 0 = 0 := fun ha h0 => by simpa using hL.toNat_natCast _ ha 0 h0
  refine ⟨fun i hi => ?_, fun hx i hi => ?_⟩
  · rw [hw1, pow_one]
    rcases hyb i (by rw [hlenY]; exact hi) with hy0 | hy1
    · rw [hy0, hzero0 hdF (by omega)]
      norm_num
    · rw [hy1, hone1 hdF hcy]
      norm_num
  -- the H operand reads bits
  have hxb : ∀ i < ir.exprLen x, ir.evalWith rd dx x i = 0 ∨ ir.evalWith rd dx x i = 1 := by
    intro i hi
    have h := hx i hi
    rw [hw1, pow_one, ← toNat_castElt_of_eq hfx] at h
    rcases eq_zero_or_one_of_toNat_lt_two hw0 B hunp he h with h0 | h1
    · exact .inl ((castElt_inj_of_eq hfx).1 (h0.trans castElt_zero.symm))
    · exact .inr ((castElt_inj_of_eq hfx).1 (h1.trans (castElt_one_of_eq hfx).symm))
  have hiN : i < real.chunks * real.width := lt_of_lt_of_le hi hlenX
  have hc : i / real.width < real.chunks := by
    rw [Nat.div_lt_iff_lt_mul hw0]
    exact hiN
  have hij : i / real.width * real.width + i % real.width = i := Nat.div_add_mod' i real.width
  have hxb' : ∀ j' : Fin real.width,
      (castElt (ir.evalPad rd dx x ((⟨_, hc⟩ : Fin real.chunks) * real.width + j')) :
          (I real.macField).K) = 0 ∨
        (castElt (ir.evalPad rd dx x ((⟨_, hc⟩ : Fin real.chunks) * real.width + j')) :
          (I real.macField).K) = 1 := by
    intro j'
    by_cases hlt : i / real.width * real.width + j' < ir.exprLen x
    · rw [evalPad_of_lt hlt]
      rcases hxb _ hlt with h0 | h1
      · left
        rw [h0, castElt_zero]
      · right
        rw [h1, castElt_one_of_eq hfx]
    · left
      rw [evalPad_of_le (Nat.le_of_not_lt hlt), castElt_zero]
  have hpk := MAC.pack_injective B hxb' (fun j' => by split_ifs <;> simp) (hch ⟨_, hc⟩)
  have hcj := congrFun hpk ⟨i % real.width, Nat.mod_lt _ hw0⟩
  simp only [hij] at hcj
  rw [evalPad_of_lt hi, evalPad_of_lt (show i < ir.exprLen y by rw [hlenY]; exact hi)] at hcj
  have hyb' := hyb i (by rw [hlenY]; exact hi)
  have hxbi := hxb i hi
  rcases hyb' with hy0 | hy1
  · have hx0 : ir.evalWith rd dx x i = 0 := by
      rw [hy0, if_neg zero_ne_one] at hcj
      rcases hxbi with h | h
      · exact h
      · rw [h, castElt_one_of_eq hfx] at hcj
        exact absurd hcj one_ne_zero
    rw [hx0, hy0, hzero0 hdxf (by omega), hzero0 hdF (by omega)]
  · have hx1 : ir.evalWith rd dx x i = 1 := by
      rw [hy1, if_pos rfl] at hcj
      rcases hxbi with h | h
      · rw [h, castElt_zero] at hcj
        exact absurd hcj.symm one_ne_zero
      · exact h
    rw [hx1, hy1, hone1 hdxf hcx, hone1 hdF hcy]

/-! ## The H predicate -/

/-- **A sum of groups along the last axis**: output coordinate `j` of `sum w` is the sum of the
operand's coordinates `j w, …, j w + w − 1`. -/
theorem NamedOp.apply_sum (ir : RealizedProgram) {f : ℕ} (leaf : ir.Valuation I) (w : ℕ)
    (x : ℕ → (I f).K) (j : ℕ) :
    NamedOp.apply ir f leaf (.sum w) x j = ∑ t : Fin w, x (j * w + t) := by
  simp [NamedOp.apply, NamedOp.block, NamedOp.rows, NamedOp.cols, Ops.sum, Nat.mod_one]

/-- **The generator powers' index map**: entry `c · w + t` is `t`. -/
theorem genPowsMap_getD {nch w c t : ℕ} (hc : c < nch) (ht : t < w) :
    (genPowsMap nch w).getD (c * w + t) 0 = t := by
  have hlt : c * w + t < nch * w := by nlinarith
  rw [List.getD_eq_getElem?_getD, genPowsMap, List.getElem?_map, List.getElem?_range hlt]
  simp only [Option.map_some, Option.getD_some]
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ht]

/-- **A constant read in an equal field identifier** is its decoding there. -/
theorem castElt_decode_of_eq {a b : ℕ} (h : a = b) (n : ℕ) :
    (castElt ((I a).decode n) : (I b).K) = (I b).decode n := by
  subst h
  simp

/-- **The generator powers read their decodings** (`genPowsB`): coordinate `t < w` of `g`, read in
field `f`, is the decoding of `2^t`. -/
theorem reader_genPows (e : ir.Env I) {g w f : ℕ} (h : ir.genPowsB g w f = true) {t : ℕ}
    (ht : t < w) : (castElt (ir.reader e g t) : (I f).K) = (I f).decode (2 ^ t) := by
  unfold genPowsB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨-, hgf⟩, h⟩ := h
  split at h
  · rename_i es hk
    simp only [beq_iff_eq] at h
    rw [reader_of_constant e hk, castElt_decode_of_eq hgf, h, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range ht]
    rfl
  · cases h

/-- **The generator's powers' view reads the powers** (`genViewB`): coordinate `c w + t`, `c < nch`,
`t < w`, is `2^t` decoded. -/
theorem evalE_genView (e : ir.Env I) {nch w f : ℕ} {G : Expr} (h : ir.genViewB nch w f G = true)
    {c t : ℕ} (hc : c < nch) (ht : t < w) :
    ir.evalE (ir.reader e) f G (c * w + t) = (I f).decode (2 ^ t) := by
  unfold genViewB at h
  split at h
  · rename_i idx g
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    change castElt (ir.reader e g (idx.entry (c * w + t))) = _
    rw [IndexMap.entry_eq_getD_toList, h.1, genPowsMap_getD hc ht, reader_genPows e h.2 ht]
  · rename_i g
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hg⟩ := h
    have hc0 : c = 0 := by omega
    subst hc0
    change castElt (ir.reader e g (0 * w + t)) = _
    rw [zero_mul, zero_add, reader_genPows e hg ht]
  · cases h

/-- `macHHolds_of_pred` at a MAC-realized cross predicate. -/
private theorem macHHolds_of_pred_mac (ho : ir.RefsOrdered) (hI : I.Registered ir)
    (hL : I.Lawful ir primeNodes) (e : ir.Env I) {pid : ℕ} {c : CrossPred} {p : ℕ}
    (hHp : ir.HoldsWith (ir.reader e) (ir.predicate p).body)
    (hp : ir.macHPredB pid c p = true) (hfx : ir.domainField c.dx = c.mac.macField)
    (hmf : c.mac.macField < ir.fields.length) (htag : ir.macTagB c.mac = true)
    (hpow2 : ∀ j < c.mac.width,
      (I c.mac.macField).decode (2 ^ j) = (I c.mac.macField).decode 2 ^ j)
    (hc : c.real = .mac c.mac) :
    ir.MacHHoldsAt (ir.reader e) c (ir.macKeyVec e c.mac) := by
  rcases c with ⟨dx, x, dy, y, k, real | lr⟩
  swap
  · cases hc
  dsimp only [CrossPred.mac_mk_mac] at hfx hmf htag hpow2 hp ⊢
  unfold macHPredB at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  obtain ⟨⟨⟨hpl, -⟩, hch2⟩, hp⟩ := hp
  replace hch2 : ir.charOf real.macField = 2 := hch2
  split at hp
  · rename_i d u n r w x' G z tgt hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨⟨⟨⟨⟨⟨hd, rfl⟩, rfl⟩, rfl⟩, hx⟩, hpow⟩, hgv⟩, hz⟩ := hp
    rw [hd] at hb
    have hdxF : ir.domainField dx < ir.fields.length := hfx ▸ hmf
    have hcx0 : 0 < ir.charOf (ir.domainField dx) := by rw [hfx, hch2]; omega
    have hKe : ∀ v es, (ir.value v).kind = .constant es → ∀ i,
        ir.reader e v i = (I (ir.valueField v)).decode (es.getD i 0) :=
      fun _ _ hk i => reader_of_constant e hk i
    have hpx := padsTo_of_zeroPadB ho hI hL hKe hdxF hcx0 hx
    have hlx' := hpx.1
    have hH := hHp
    rw [hb] at hH
    unfold macTagB at htag
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htag
    obtain ⟨⟨⟨-, -⟩, htsz⟩, -⟩ := htag
    have h0 := hH 0 (by simpa [exprLen, Expr.len] using htsz)
    have h1 := congrArg (fun v => (castElt v : (I real.macField).K)) h0
    simp only [evalWith, castElt_evalE hfx] at h1
    have : CharP (I real.macField).K 2 := by
      have := charP_field hI hmf
      simp only [charOf] at hch2
      rwa [hch2] at this
    have hz0 : ir.evalE (ir.reader e) real.macField (.leaf z) 0 = 0 := by
      have := evalE_leaf_constAll_of hL (fun _ _ hk i => reader_of_constant e hk i) hz hmf
        (by rw [hch2]; omega) Nat.zero_lt_one
      simpa using this
    have hap : ∀ (op : NamedOp) (E : Expr) (i : ℕ), ir.evalE (ir.reader e) real.macField (.apply op E) i =
        NamedOp.apply ir real.macField (ir.reader e) op (ir.evalE (ir.reader e) real.macField E) i :=
      fun _ _ _ => rfl
    have hmul : ∀ (E E' : Expr) (i : ℕ), ir.evalE (ir.reader e) real.macField (.mul E E') i =
        ir.evalE (ir.reader e) real.macField E i * ir.evalE (ir.reader e) real.macField E' i :=
      fun _ _ _ => rfl
    have hre : ∀ (m : IndexMap) (E : Expr) (i : ℕ),
        ir.evalE (ir.reader e) real.macField (.reindex m E) i =
          ir.evalE (ir.reader e) real.macField E (m.entry i) := fun _ _ _ => rfl
    rw [hz0] at h1
    simp only [evalE_add, hap, hmul, hre, evalE_leaf, NamedOp.apply_sum, zero_mul, zero_add] at h1
    have hsum : (∑ c : Fin real.chunks, (castElt (ir.reader e r c) : (I real.macField).K) *
        ∑ t : Fin real.width, ir.evalE (ir.reader e) real.macField x' (c * real.width + t) *
          ir.evalE (ir.reader e) real.macField G (c * real.width + t)) =
        ∑ c : Fin real.chunks, ir.macKeyVec e real c *
          ir.macChunkH (ir.reader e) real.macField dx x real.width c := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [reader_macWeights hL e hmf (by omega) hpow c, ← macChunkH_of_padsTo hpx]
      congr 1
      simp only [macChunkH]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [evalPad_of_lt (by rw [hlx']; have := c.2; have := t.2; nlinarith)]
      rw [evalE_genView e hgv c.2 t.2, hpow2 t t.2, evalWith, castElt_evalE hfx, mul_comm]
    rw [hsum] at h1
    unfold MacHHoldsAt macHostedSum
    rw [eq_neg_of_add_eq_zero_left h1, CharTwo.neg_eq]
  · cases hp

/-- **The H predicate states the H half** (`macHPredB`): under the leaf facts (every field `equal`
holds), the predicate `U + Σ_c r_c · Σ_i X_H[c w + i] · g_i = 0` gives, in characteristic `2`, with
`r_c` the key vector's weights (`reader_macWeights`) and the constants `g_i` decoding to the
generator's powers (`hpow2`, the model's `MacFieldOk.decodePow`), the tag
`U = Σ_c r_c · chunk_c(X_H)` at the key vector (`MacHHoldsAt`, `macKeyVec`). -/
theorem macHHolds_of_pred (ho : ir.RefsOrdered) (hI : I.Registered ir)
    (hL : I.Lawful ir primeNodes) (e : ir.Env I) {pid : ℕ} {c : CrossPred} {p : ℕ}
    (hHp : ir.HoldsWith (ir.reader e) (ir.predicate p).body)
    (hp : ir.macHPredB pid c p = true) (hfx : ir.domainField c.dx = c.mac.macField)
    (hmf : c.mac.macField < ir.fields.length) (htag : ir.macTagB c.mac = true)
    (hpow2 : ∀ j < c.mac.width,
      (I c.mac.macField).decode (2 ^ j) = (I c.mac.macField).decode 2 ^ j) :
    ir.MacHHoldsAt (ir.reader e) c (ir.macKeyVec e c.mac) := by
  rcases c with ⟨dx, x, dy, y, k, real | lr⟩
  · exact macHHolds_of_pred_mac ho hI hL e hHp hp hfx hmf htag hpow2 rfl
  -- a link reads the default MAC realization, as the cross predicate realized by it
  · exact macHHolds_of_pred_mac (c := ⟨dx, x, dy, y, k, .mac default⟩) ho hI hL e hHp hp hfx hmf
      htag hpow2 rfl

/-! ## Soundness -/

/-! ## Soundness -/

/-- **An expression reading bits reads its indicator on the integers** (`exprIvl` within `[0, 1]`,
at `p > 2`): its integer reading is `1` where its value is `1`, and `0` elsewhere. -/
theorem evalIntWith_eq_ite_of_bits (hwf : ir.WellFormed) (hI : I.Registered ir)
    (hL : I.Lawful ir primeNodes) {rd : ir.Valuation I} (hF : ir.LeafFacts rd) {sr : List (ℕ × ℕ)}
    (hK : ir.ShiftFacts rd sr) (hLok : ir.LeafIvlsOk primeNodes sr L) {d : ℕ}
    (hd : d < ir.domains.length) (h2 : 2 < ir.charOf (ir.domainField d)) {e : Expr}
    (he : ir.ExprOk (ir.domainField d) e)
    (hw : IvlWithin (ir.exprIvl L (ir.domainField d) e) 0 1) {i : ℕ}
    (hi : i < ir.exprLen e) :
    ir.evalIntWith rd d e i = if ir.evalWith rd d e i = 1 then 1 else 0 := by
  obtain ⟨⟨h0, h1⟩, hc⟩ := exprIvl_within hwf hI hL hF hK hLok hd h2 he hw hi
  rcases (by omega : ir.evalIntWith rd d e i = 0 ∨ ir.evalIntWith rd d e i = 1) with h | h
  · rw [h, if_neg]
    rw [← hc, h]
    simp
  · rw [h, if_pos]
    rw [← hc, h]
    simp

/-- **A value reading bits reads its indicator on the integers** (`exprIvl` of a leaf within
`[0, 1]`): its integer reading is `1` where it reads `1` in field `f`, and `0` elsewhere. -/
theorem intOf_eq_ite_of_leafIvl (hwf : ir.WellFormed) (hI : I.Registered ir)
    (hL : I.Lawful ir primeNodes) {rd : ir.Valuation I} (hF : ir.LeafFacts rd) {sr : List (ℕ × ℕ)}
    (hK : ir.ShiftFacts rd sr) (hLok : ir.LeafIvlsOk primeNodes sr L) {f b : ℕ}
    (hw : IvlWithin (ir.exprIvl L f (.leaf b)) 0 1) {i : ℕ} (hi : i < (ir.value b).size) :
    ir.intOf rd b i = if (castElt (rd b i) : (I f).K) = 1 then 1 else 0 := by
  unfold exprIvl ivlOf at hw
  simp only [Expr.ivl] at hw
  revert hw
  cases hJ : L f b with
  | none => simp [IvlWithin]
  | some J =>
    intro hw
    have hm := Ivl.mem_of_within hw (hLok.sound hwf hI hL (hF.ivlFacts hK) trivial hJ i hi)
    have hc := hLok.cast hwf hI hL (hF.ivlFacts hK) trivial hJ i hi
    rcases (by omega : ir.intOf rd b i = 0 ∨ ir.intOf rd b i = 1) with h | h
    · rw [h, if_neg]
      rw [← hc, h]
      simp
    · rw [h, if_pos]
      rw [← hc, h]
      simp

/-- **The H half gives the check of the `x` side** (`MacHHoldsAt`): the tag is
`Σ_c r_c chunk_c(X_H)` at the key vector, so its message is the masked MAC of the H operand's
chunks (`chunksH`) with the tag's pad (`macTagPad`). -/
theorem checkH_of_macH {e : ir.Env I} {c : CrossPred}
    (htagk : (ir.value c.mac.tag).kind = .late)
    (h : ir.MacHHoldsAt (ir.reader e) c (ir.macKeyVec e c.mac)) :
    MAC.sharedWitnessMAC (ir.chunksH e c) (ir.macKeyVec e c.mac) + macTagPad e c.mac =
      macTagMsg e c.mac := by
  have hlate : ir.reader e c.mac.tag 0 = e.late c.mac.tag 0 := by rw [reader_of_late e htagk]
  unfold MacHHoldsAt macHostedSum at h
  unfold macTagMsg macTagPad chunksH
  rw [castElt_add, ← hlate, h]
  simp only [MAC.sharedWitnessMAC]
  congr 1
  exact Finset.sum_congr rfl fun c _ => mul_comm _ _

/-- **A masked MAC of the readings of a check's blind and operand gives the check**
(`MACRows.maskedMAC`): in a basis whose elements are the powers of the generator, the masked MAC of
the witness of the check's blind `b` and operand `z` (domain `d`, `b` of `d`'s field) at the key
vector is `Σ_c r_c chunk_c(z) + tag(b)`, the chunks and the blind's tag read at the coordinates
equal to
`1` (`macChunkA`, `macBlindTag`). -/
theorem checkA_of_maskedMAC {e : ir.Env I} {d b : ℕ} {z : Expr} {real : MacRealization}
    {taps : Finset ℕ} (B : Conv.ConvBasis real.width taps (I real.macField).K)
    (heB : ∀ j, B.e j = (I real.macField).decode 2 ^ (j : ℕ))
    (hbf : ir.valueField b = ir.domainField d)
    (hlen : ir.exprLen z = real.chunks * real.width)
    (h : MACRows.maskedMAC B.toMACBasis (ir.macKeyVec e real)
        ((0, fun j => ir.evalWith (ir.reader e) d (.leaf b) j,
          fun c j => ir.evalWith (ir.reader e) d z (c * real.width + j)) :
          MACRows.Wit (I (ir.domainField d)).K real.width real.chunks) =
      castElt (e.late real.tag 0 + e.asg.pad real.tag 0)) :
    MAC.sharedWitnessMAC (ir.chunksA e d z real) (ir.macKeyVec e real) + macBlindTag e real b =
      macTagMsg e real := by
  unfold macTagMsg chunksA
  rw [← h]
  simp only [MACRows.maskedMAC, MACRows.x, MACRows.pmac, LinearMap.coe_comp, Function.comp_apply,
    LinearMap.fst_apply, LinearMap.snd_apply]
  congr 1
  · congr 1
    funext c
    simp only [macChunkA, MAC.pack]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [heB, evalPad_of_lt (by rw [hlen]; have := c.2; have := i.2; nlinarith)]
    exact mul_comm _ _
  · simp only [macBlindTag, MAC.pack]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [heB]
    refine (mul_comm _ _).trans ?_
    congr 1
    show (if ir.reader e b i = 1 then (1 : (I real.macField).K) else 0) =
      if ir.evalWith (ir.reader e) d (.leaf b) i = 1 then 1 else 0
    have hev : ir.evalWith (ir.reader e) d (.leaf b) i = castElt (ir.reader e b i) :=
      evalE_leaf _ _ _ _
    by_cases h1 : ir.reader e b i = 1
    · rw [if_pos h1, if_pos (show ir.evalWith (ir.reader e) d (.leaf b) i = 1 by
        rw [hev, h1, castElt_one_of_eq hbf])]
    · rw [if_neg h1, if_neg (show ¬ ir.evalWith (ir.reader e) d (.leaf b) i = 1 from fun h' =>
        h1 ((castElt_inj_of_eq hbf).1 ((hev.symm.trans h').trans (castElt_one_of_eq hbf).symm)))]

/-- **The model's MAC field at a MAC check over a field of odd characteristic**: the tail's powers
lie in the MAC field, which is a binary MAC field of the MAC's width (`MacFieldOk`, from
`Interp.MacModel`). -/
theorem exists_macFieldOk_of_tailAt (hM : I.MacModel ir) {pid d b t : ℕ} {z : Expr}
    {real : MacRealization} (ht : t < ir.predicates.length)
    (htB : ir.macTailAtB pid d z b real t = true) :
    ∃ taps : Finset ℕ, I.MacFieldOk real.macField real.width taps := by
  unfold macTailAtB at htB
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htB
  obtain ⟨-, htB⟩ := htB
  split at htB
  · rename_i d' b' r w nch taps z' tb real' hbt
    simp only [Bool.and_eq_true, beq_iff_eq] at htB
    obtain ⟨⟨⟨⟨⟨⟨⟨-, -⟩, rfl⟩, -⟩, -⟩, hpow⟩, -⟩, -⟩ := htB
    obtain ⟨hMF, -⟩ := hM.mod t ht _ _ _ _ _ _ _ _ _ hbt
    exact ⟨_, valueField_of_macWeightsB hpow ▸ hMF⟩
  · cases htB

/-- **The target's bits are not a constant** (`targetBitsB`). -/
theorem targetBitsB_not_constant {tb d tag : ℕ} (h : ir.targetBitsB tb d tag = true) {es : List ℕ}
    (hes : (ir.value tb).kind = .constant es) : False := by
  unfold targetBitsB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, h⟩ := h
  rw [hes] at h
  cases h

/-- **The target's bits are not bound to digits** (`targetBitsB`). -/
theorem targetBitsB_not_bound {tb d tag : ℕ} (h : ir.targetBitsB tb d tag = true) {x : Expr}
    (hx : (ir.value tb).kind = .bound x) : False := by
  unfold targetBitsB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨-, h⟩ := h
  rw [hx] at h
  cases h

/-- **The target's bits lie in their domain's field** (`targetBitsB`). -/
theorem targetBitsB_field {tb d tag : ℕ} (h : ir.targetBitsB tb d tag = true) :
    ir.valueField tb = ir.domainField d := by
  unfold targetBitsB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

/-- **A MAC check over a field of odd characteristic gives the target** (compiler/mac.h, the tail
`mod_2(b + macConv(r)(z), bits(T))`): where the check's tail holds over the integers, each bit of
`T` is the parity of the integer accumulator (`NamedOp.applyInt_macConv`), so `T` is the masked MAC
of the check's operand with its blind (`MACRows.maskedMAC_eq_of_unpack`). No bound on the
accumulator enters: the tail's realization (one group or grouped) proves its congruence over the
integers. `hM` is a property of the model (`Interp.MacModel`). -/
theorem checkA_of_odd (hwf : ir.WellFormed) (hI : I.Registered ir)
    (hL : I.Lawful ir primeNodes) (hM : I.MacModel ir) (e : ir.Env I)
    {pid d b : ℕ}
    {z : Expr} {real : MacRealization} (hd : d < ir.domains.length)
    (hlen : ir.exprLen z = real.chunks * real.width)
    (hw0 : 0 < real.width) (hmf : real.macField < ir.fields.length)
    (htag : ir.macTagB real = true) (h2 : 2 < ir.charOf (ir.domainField d))
    (hbf : ir.valueField b = ir.domainField d) (hbsz : (ir.value b).size = real.width)
    (hbI : ∀ i < (ir.value b).size, ir.intOf (ir.reader e) b i =
      if (castElt (ir.reader e b i) : (I (ir.domainField d)).K) = 1 then 1 else 0)
    (hzI : ∀ i < ir.exprLen z, ir.evalIntWith (ir.reader e) d z i =
      if ir.evalWith (ir.reader e) d z i = 1 then 1 else 0)
    {t : ℕ} (ht : t < ir.predicates.length) (htB : ir.macTailAtB pid d z b real t = true)
    (hT : ir.HoldsWith (ir.reader e) (ir.predicate t).body) :
    MAC.sharedWitnessMAC (ir.chunksA e d z real) (ir.macKeyVec e real) + macBlindTag e real b =
      macTagMsg e real := by
  obtain ⟨hpch, -, -, -⟩ := modData hwf hI hL hd h2
  have hdF := domainField_lt hwf hd
  have htag' := htag
  unfold macTagB at htag'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htag'
  obtain ⟨⟨⟨-, htagf⟩, -⟩, -⟩ := htag'
  unfold macTailAtB at htB
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htB
  obtain ⟨-, htB⟩ := htB
  split at htB
  · rename_i d' b' r w nch taps z' tb real' hbt
    simp only [Bool.and_eq_true, beq_iff_eq] at htB
    obtain ⟨⟨⟨⟨⟨⟨⟨hd', hb'⟩, hw⟩, hnch⟩, hz'⟩, hpow⟩, htb⟩, hcm⟩ := htB
    have hz'' := Expr.eq_of_beq hz'
    subst d' b' w nch z'
    split at hcm
    · simp only [decide_eq_true_eq] at hcm
      obtain ⟨hMF, htf⟩ := hM.mod t ht _ _ _ _ _ _ _ _ _ hbt
      have hrf : ir.valueField r = real.macField := valueField_of_macWeightsB hpow
      rw [hrf] at hMF
      have := hMF.charTwo
      obtain ⟨B, hunp, heB⟩ := hMF.basis
      have hch2 : ir.charOf real.macField = 2 := by
        have h1 := hI.ringChar _ hmf
        rw [ringChar.eq (I real.macField).K 2, hI.characteristic _ hmf] at h1
        exact h1.symm
      set L : Expr := .add (.leaf b) (.apply (.macConv r real.width real.chunks taps) z) with hLdef
      set rd := ir.reader e with hrd
      set Tval : (I real.macField).K := castElt (e.late real.tag 0 + e.asg.pad real.tag 0)
        with hTv
      set W : MACRows.Wit (I (ir.domainField d)).K real.width real.chunks :=
        (0, fun j => ir.evalWith rd d (.leaf b) j, fun c j => ir.evalWith rd d z (c * real.width + j))
        with hW
      have hrb : ∀ c : Fin real.chunks, NamedOp.macRb ir rd r real.width c =
          Conv.bitsNat B.toMACBasis (ir.macKeyVec e real c) := by
        intro c
        funext j
        have hpw := reader_macWeights hL e hmf (by rw [hch2]; omega) hpow c
        rw [← hrd] at hpw
        simp only [NamedOp.macRb, Conv.bitsNat, hunp, ← hpw, toNat_castElt_of_eq hrf]
      -- the tail's left side on the integers is the integer accumulator
      have hacc : ∀ m : Fin real.width, ir.evalIntWith rd d L m =
          (MACRows.accumulatorNat taps.toFinset B.toMACBasis (ir.macKeyVec e real) W m : ℤ) := by
        intro m
        have hbm : ir.intOf rd b m = if ir.evalWith rd d (.leaf b) m = 1 then 1 else 0 := by
          rw [hbI m (by rw [hbsz]; exact m.2)]
          rfl
        have hyc : ∀ c : Fin real.chunks, ∀ j : Fin real.width,
            ir.evalIntWith rd d z (c * real.width + j) =
              if ir.evalWith rd d z (c * real.width + j) = 1 then 1 else 0 := fun c j =>
          hzI _ (by
            rw [hlen]
            have := c.2
            have := j.2
            nlinarith)
        have happ := NamedOp.applyInt_macConv ir hpch
          (fun k hk => hL.toNat_natCast _ hdF k hk) rd (r := r) (nch := real.chunks) (taps := taps)
          hw0 hcm (fun j => ir.evalIntWith rd d z j) m
        have hev : ir.evalIntWith rd d L m = ir.intOf rd b m +
            NamedOp.applyInt ir (ir.domainField d) rd (.macConv r real.width real.chunks taps)
              (fun j => ir.evalIntWith rd d z j) m := rfl
        rw [hev, happ, hbm]
        simp only [MACRows.accumulatorNat, Nat.cast_add, Nat.cast_sum, Nat.mod_eq_of_lt m.2,
          Nat.div_eq_of_lt m.2, zero_mul, zero_add, Conv.applyConv_eq_mulVec, Matrix.mulVec,
          dotProduct, Nat.cast_mul, hW, MACRows.pmac, MACRows.x, LinearMap.coe_comp,
          Function.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]
        refine congrArg₂ (· + ·) ?_ ?_
        · split_ifs <;> rfl
        · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hrb c, hyc c j]
          split_ifs <;> simp
      -- each bit of the target is the parity of the integer accumulator
      have hparity : ∀ m : Fin real.width, (B.unpack Tval m ↔
          MACRows.accumulatorNat taps.toFinset B.toMACBasis (ir.macKeyVec e real) W m % 2 = 1) := by
        intro m
        have hm : (m : ℕ) < ir.exprLen L := by
          show (m : ℕ) < (ir.value b).size
          rw [hbsz]
          exact m.2
        have hT' := hT
        rw [hbt] at hT'
        have h2d := hT' m hm
        obtain ⟨bt, hbt2, hrdtb, hbtiff⟩ := reader_targetBits hwf hL e htb hd (by omega) htf m
        have hint : ir.evalIntWith rd d (.leaf tb) m = bt := by
          simp only [evalIntWith, Expr.evalInt]
          rw [intOf_of_ne_constant rd (fun es hes => targetBitsB_not_constant htb hes) _
              (fun x hx => targetBitsB_not_bound htb hx), hrd, hrdtb,
            hL.toNat_natCast _ (targetBitsB_field htb ▸ hdF) bt
              (by rw [targetBitsB_field htb]; simp only [charOf] at h2; omega)]
        rw [hint, hacc m] at h2d
        rw [hunp, hTv, toNat_castElt_of_eq htagf, ← hbtiff]
        obtain ⟨q, hq⟩ := h2d
        omega
      exact checkA_of_maskedMAC B heB hbf hlen (MACRows.maskedMAC_eq_of_unpack B hparity)
    · simp at hcm
  · cases htB

/-- **The MAC convolution along the last axis is its block** at each output coordinate below the
width. -/
theorem NamedOp.apply_macConv_block (ir : RealizedProgram) {f : ℕ} (leaf : ir.Valuation I) {r w nch : ℕ}
    {taps : List ℕ} (x : ℕ → (I f).K) {m : ℕ} (hm : m < w) :
    NamedOp.apply ir f leaf (.macConv r w nch taps) x m =
      Ops.macConv w nch taps (NamedOp.macRb ir leaf r w) x m := by
  simp only [NamedOp.apply, NamedOp.block, NamedOp.rows, NamedOp.cols, Nat.mod_eq_of_lt hm,
    Nat.div_eq_of_lt hm, zero_mul, zero_add]
  rfl

/-- **A natural reads its parity in characteristic `2`.** -/
theorem natCast_eq_mod_two {K : Type*} [Field K] [CharP K 2] (n : ℕ) :
    (n : K) = ((n % 2 : ℕ) : K) :=
  CharP.natCast_eq_natCast_mod K 2 n

/-! ### Operands read as bits -/

/-- **A bit read in another field identifier is a bit** (`castElt`: itself or `0`). -/
theorem castElt_bit {a b : ℕ} {x : (I a).K} (h : x = 0 ∨ x = 1) :
    (castElt x : (I b).K) = 0 ∨ (castElt x : (I b).K) = 1 := by
  rcases h with rfl | rfl
  · exact .inl castElt_zero
  · unfold castElt
    split
    · rename_i h
      subst h
      exact .inr rfl
    · exact .inl rfl

/-- **A view of bits reads bits** (`bitsB`): where every leaf in `bl` reads bits below its size and
every shared expression in `rb` reads bits below its length, every coordinate of the view below
its length is a bit. -/
theorem Expr.eval_bit_of_bitsB {f : ℕ} {leaf : ir.Valuation I} {R : ℕ → ℕ → (I f).K}
    {rl : ℕ → ℕ} {bl rb : ℕ → Bool}
    (hl : ∀ v, bl v = true → ∀ i < (ir.value v).size,
      (castElt (leaf v i) : (I f).K) = 0 ∨ (castElt (leaf v i) : (I f).K) = 1)
    (hr : ∀ k, rb k = true → ∀ i < rl k, R k i = 0 ∨ R k i = 1) :
    ∀ (e : Expr), ir.bitsB bl rb rl e = true → ∀ i < Expr.len ir rl e,
      Expr.eval ir f leaf R rl e i = 0 ∨ Expr.eval ir f leaf R rl e i = 1
  | .leaf v, h, i, hi => hl v h i hi
  | .reindex idx e, h, i, hi => by
    simp only [bitsB, Bool.and_eq_true] at h
    exact Expr.eval_bit_of_bitsB hl hr e h.1 _ (IndexMap.entry_lt_of_inRange h.2 hi)
  | .concat a b, h, i, hi => by
    simp only [bitsB, Bool.and_eq_true] at h
    simp only [Expr.len] at hi
    simp only [Expr.eval]
    split_ifs with hia
    · exact Expr.eval_bit_of_bitsB hl hr a h.1 i hia
    · exact Expr.eval_bit_of_bitsB hl hr b h.2 _ (by omega)
  | .ref k, h, i, hi => hr k h i hi
  | .add _ _, h, _, _ => by simp [bitsB] at h
  | .sub _ _, h, _, _ => by simp [bitsB] at h
  | .scale _ _, h, _, _ => by simp [bitsB] at h
  | .mul _ _, h, _, _ => by simp [bitsB] at h
  | .linear _ _, h, _, _ => by simp [bitsB] at h
  | .prod _ _, h, _, _ => by simp [bitsB] at h
  | .mux _ _ _, h, _, _ => by simp [bitsB] at h
  | .apply _ _, h, _, _ => by simp [bitsB] at h
  | .logic _ _ _, h, _, _ => by simp [bitsB] at h

/-- **The shared views of bits read bits** (`refBitsT`) at every level, for a program whose shared
expressions read earlier entries. -/
theorem refVal_bit_of_refBitsT {f : ℕ} {leaf : ir.Valuation I} (ho : ir.RefsOrdered)
    {bl : ℕ → Bool}
    (hl : ∀ v, bl v = true → ∀ i < (ir.value v).size,
      (castElt (leaf v i) : (I f).K) = 0 ∨ (castElt (leaf v i) : (I f).K) = 1) :
    ∀ n m k, ir.refBitsT bl m k = true → ∀ i < ir.refLen ir.exprs.length k,
      ir.refVal leaf n f k i = 0 ∨ ir.refVal leaf n f k i = 1
  | 0, _, _, _, _, _ => .inl rfl
  | _ + 1, 0, _, h, _, _ => by simp [refBitsT] at h
  | n + 1, m + 1, k, h, i, hi => by
    simp only [refBitsT, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [refLen_eq_len ho h.1] at hi
    exact Expr.eval_bit_of_bitsB hl (fun k' hk' => refVal_bit_of_refBitsT ho hl n m k' hk') _ h.2
      i hi

/-- **An expression that reads bits by the program reads bits** (`exprBitsB`), in any
characteristic: under the leaf facts, each leaf is a `Bit` value stored at its node `bit` or with its
Boolean check (`bit_of_primeRead`), and a view of such leaves reads bits. -/
theorem evalWith_bit_of_exprBitsB (hwf : ir.WellFormed) {rd : ir.Valuation I}
    (hF : ir.LeafFacts rd) {d : ℕ} {e : Expr} (h : ir.exprBitsB primeNodes e = true) {i : ℕ}
    (hi : i < ir.exprLen e) : ir.evalWith rd d e i = 0 ∨ ir.evalWith rd d e i = 1 := by
  have hl : ∀ v, ir.bitLeafB primeNodes v = true → ∀ j < (ir.value v).size,
      (castElt (rd v j) : (I (ir.domainField d)).K) = 0 ∨
        (castElt (rd v j) : (I (ir.domainField d)).K) = 1 := by
    intro v hv j hj
    simp only [bitLeafB, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact castElt_bit (bit_of_primeRead hF hv.1.1 hv.2 hv.1.2 hj)
  exact Expr.eval_bit_of_bitsB hl
    (fun k hk => refVal_bit_of_refBitsT hwf.refsOrdered hl _ _ k hk) e h i hi

/-- **A MAC check over a field of characteristic `2` gives the target** (the check `acc = bits(T)`
entrywise in a field of characteristic `2`): where the check's tail holds and the operand reads
bits, each accumulator entry computed in the field is the cast of the integer accumulator, which in
characteristic `2` is its parity; so the blind reads bits, each bit of `T` is the parity of the
integer accumulator, and `T` is the masked MAC of the check's operand with its blind
(`MACRows.maskedMAC_eq_of_unpack`). `hM` is a property of the model (`Interp.MacModel`). -/
theorem checkA_of_two (hI : I.Registered ir) (hwf : ir.WellFormed)
    (hL : I.Lawful ir primeNodes) (hM : I.MacModel ir) (e : ir.Env I) {pid d b : ℕ}
    {z : Expr} {real : MacRealization} (hd : d < ir.domains.length)
    (hlen : ir.exprLen z = real.chunks * real.width) (hmf : real.macField < ir.fields.length)
    (htag : ir.macTagB real = true)
    (hbf : ir.valueField b = ir.domainField d) (hbsz : (ir.value b).size = real.width)
    (hzb : ∀ i < ir.exprLen z, ir.evalWith (ir.reader e) d z i = 0 ∨
      ir.evalWith (ir.reader e) d z i = 1)
    {t : ℕ} (ht : t < ir.predicates.length) (htB : ir.macTailTwoB pid d z b real t = true)
    (hT : ir.HoldsWith (ir.reader e) (ir.predicate t).body) :
    MAC.sharedWitnessMAC (ir.chunksA e d z real) (ir.macKeyVec e real) + macBlindTag e real b =
      macTagMsg e real := by
  have hdF := domainField_lt hwf hd
  have htag' := htag
  unfold macTagB at htag'
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htag'
  obtain ⟨⟨⟨-, htagf⟩, -⟩, -⟩ := htag'
  unfold macTailTwoB at htB
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htB
  obtain ⟨⟨-, hc2⟩, htB⟩ := htB
  split at htB
  · rename_i d' b' r w nch taps z' tb tgt hbt
    simp only [Bool.and_eq_true, beq_iff_eq] at htB
    obtain ⟨⟨⟨⟨⟨⟨hd', hb'⟩, hw⟩, hnch⟩, hz'⟩, hpow⟩, htb⟩ := htB
    have hz'' := Expr.eq_of_beq hz'
    subst d' b' w nch z'
    obtain ⟨hMF, htf⟩ := hM.two t ht _ _ _ _ _ _ _ _ _ hbt
    have hrf : ir.valueField r = real.macField := valueField_of_macWeightsB hpow
    rw [hrf] at hMF
    have := hMF.charTwo
    obtain ⟨B, hunp, heB⟩ := hMF.basis
    have hch2 : ir.charOf real.macField = 2 := by
      have h1 := hI.ringChar _ hmf
      rw [ringChar.eq (I real.macField).K 2, hI.characteristic _ hmf] at h1
      exact h1.symm
    have hdc : CharP (I (ir.domainField d)).K 2 := by
      have := charP_field hI hdF
      simp only [charOf] at hc2
      rwa [hc2] at this
    have h01 : (1 : (I (ir.domainField d)).K) ≠ 0 := one_ne_zero
    set rd := ir.reader e with hrd
    set Tval : (I real.macField).K := castElt (e.late real.tag 0 + e.asg.pad real.tag 0)
      with hTv
    set W : MACRows.Wit (I (ir.domainField d)).K real.width real.chunks :=
      (0, fun j => ir.evalWith rd d (.leaf b) j, fun c j => ir.evalWith rd d z (c * real.width + j))
      with hW
    have hrb : ∀ c : Fin real.chunks, NamedOp.macRb ir rd r real.width c =
        Conv.bitsNat B.toMACBasis (ir.macKeyVec e real c) := by
      intro c
      funext j
      have hpw := reader_macWeights hL e hmf (by rw [hch2]; omega) hpow c
      rw [← hrd] at hpw
      simp only [NamedOp.macRb, Conv.bitsNat, hunp, ← hpw, toNat_castElt_of_eq hrf]
    -- the integer sum of the convolution
    set N : Fin real.width → ℕ := fun m => ∑ c : Fin real.chunks,
      Conv.applyConv taps.toFinset (Conv.bitsNat B.toMACBasis (ir.macKeyVec e real c))
        (fun j => if ir.evalWith rd d z (c * real.width + j) = 1 then 1 else 0) m with hN
    -- the convolution computed in the field is the cast of the integer sum
    have hconv : ∀ m : Fin real.width,
        NamedOp.apply ir (ir.domainField d) rd (.macConv r real.width real.chunks taps)
          (ir.evalE rd (ir.domainField d) z) m = ((N m : ℕ) : (I (ir.domainField d)).K) := by
      intro m
      rw [NamedOp.apply_macConv_block ir rd _ m.2]
      have hx : Ops.macConv real.width real.chunks taps (NamedOp.macRb ir rd r real.width)
            (ir.evalE rd (ir.domainField d) z) m =
          Ops.macConv real.width real.chunks taps (NamedOp.macRb ir rd r real.width)
            (fun t => ((if ir.evalE rd (ir.domainField d) z t = 1 then 1 else 0 : ℕ) :
              (I (ir.domainField d)).K)) m := by
        unfold Ops.macConv
        rw [dif_pos m.2, dif_pos m.2]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
        congr 1
        have hlt : (c : ℕ) * real.width + j < ir.exprLen z := by
          rw [hlen]
          have := c.2
          have := j.2
          nlinarith
        rcases hzb _ hlt with h0 | h1
        · simp only [evalWith] at h0
          simp [h0]
        · simp only [evalWith] at h1
          simp [h1]
      rw [hx, Ops.macConv_natCast _ _ _ _ _ m.2]
      simp only [hN]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hrb c]
      rfl
    -- each bit of the target is the parity of the integer accumulator
    have hparity : ∀ m : Fin real.width, (B.unpack Tval m ↔
        MACRows.accumulatorNat taps.toFinset B.toMACBasis (ir.macKeyVec e real) W m % 2 = 1) := by
      intro m
      have hm : (m : ℕ) < ir.exprLen (.add (.leaf b) (.apply (.macConv r real.width real.chunks
          taps) z)) := by
        show (m : ℕ) < (ir.value b).size
        rw [hbsz]
        exact m.2
      have hT' := hT
      rw [hbt] at hT'
      have h2d := hT' m hm
      obtain ⟨bt, hbt2, hrdtb, hbtiff⟩ := reader_targetBits hwf hL e htb hd (by omega) htf m
      have htbv : ir.evalWith rd d (.leaf tb) m = (bt : (I (ir.domainField d)).K) := by
        have hev : ir.evalWith rd d (.leaf tb) m = castElt (rd tb m) := evalE_leaf _ _ _ _
        rw [hev, hrd, hrdtb, castElt_natCast (targetBitsB_field htb)]
      have hadd : ir.evalWith rd d (.add (.leaf b) (.apply (.macConv r real.width real.chunks taps)
          z)) m = ir.evalWith rd d (.leaf b) m + NamedOp.apply ir (ir.domainField d) rd
            (.macConv r real.width real.chunks taps) (ir.evalE rd (ir.domainField d) z) m := rfl
      rw [hadd, hconv m, htbv] at h2d
      -- the blind's coordinate is the parity of `bt + N m`
      have hbm : ir.evalWith rd d (.leaf b) m = (((bt + N m) % 2 : ℕ) : (I (ir.domainField d)).K) := by
        rw [← natCast_eq_mod_two, Nat.cast_add, ← h2d, add_assoc, CharTwo.add_self_eq_zero,
          add_zero]
      have hind : (if ir.evalWith rd d (.leaf b) m = 1 then 1 else 0) = (bt + N m) % 2 := by
        rw [hbm]
        rcases Nat.mod_two_eq_zero_or_one (bt + N m) with h | h <;> rw [h] <;> simp [h01.symm]
      have hacc : MACRows.accumulatorNat taps.toFinset B.toMACBasis (ir.macKeyVec e real) W m =
          (bt + N m) % 2 + N m := by
        rw [← hind]
        rfl
      rw [hunp, hTv, toNat_castElt_of_eq htagf, ← hbtiff, hacc]
      omega
    exact checkA_of_maskedMAC B heB hbf hlen (MACRows.maskedMAC_eq_of_unpack B hparity)
  · cases htB

/-- **Equal chunks of bits in the checks over two fields of characteristic other than `2`'s MAC field give the
cross-field `equal`**: where both operands read bits and their chunks of the coordinates equal to
`1` agree in the MAC field (`macChunkA`, in a basis whose elements are the generator's powers),
the operands' readings agree, so the cross-field `equal` holds in the compiler's contract. -/
theorem crossHolds_of_chunksA (hL : I.Lawful ir primeNodes) {rd : ir.Valuation I} {dx dy : ℕ}
    {x y : Expr} {k : CrossKind} {real : MacRealization}
    (hdxF : ir.domainField dx < ir.fields.length) (hdyF : ir.domainField dy < ir.fields.length)
    (hcx : 1 < ir.charOf (ir.domainField dx)) (hcy : 1 < ir.charOf (ir.domainField dy))
    (hw1 : k.width = 1) (hw0 : 0 < real.width)
    (hlenX : ir.exprLen x = real.chunks * real.width)
    (hlenY : ir.exprLen y = real.chunks * real.width)
    (hxb : ∀ i < ir.exprLen x, ir.evalWith rd dx x i = 0 ∨ ir.evalWith rd dx x i = 1)
    (hyb : ∀ i < ir.exprLen y, ir.evalWith rd dy y i = 0 ∨ ir.evalWith rd dy y i = 1)
    (B : MACBasis real.width (I real.macField).K)
    (heB : ∀ j, B.e j = (I real.macField).decode 2 ^ (j : ℕ))
    (hch : ∀ c : Fin real.chunks, ir.macChunkA rd real.macField dx x real.width c =
      ir.macChunkA rd real.macField dy y real.width c) :
    ir.HoldsWith rd (.cross ⟨dx, x, dy, y, k, .mac real⟩) := by
  have hone1 : ∀ {a : ℕ}, a < ir.fields.length → 1 < ir.charOf a → (I a).toNat 1 = 1 :=
    fun ha h1 => by simpa using hL.toNat_natCast _ ha 1 h1
  have hzero0 : ∀ {a : ℕ}, a < ir.fields.length → 1 < ir.charOf a → (I a).toNat 0 = 0 :=
    fun ha h1 => by simpa using hL.toNat_natCast _ ha 0 (lt_trans Nat.zero_lt_one h1)
  have hpack : ∀ (d : ℕ) (z : Expr) (c : Fin real.chunks),
      ir.macChunkA rd real.macField d z real.width c =
        MAC.pack B fun j => if ir.evalPad rd d z (c * real.width + j) = 1 then 1 else 0 := by
    intro d z c
    simp only [macChunkA, MAC.pack]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [heB, mul_comm]
  refine ⟨fun i hi => ?_, fun _ i hi => ?_⟩
  · rw [hw1, pow_one]
    rcases hyb i (by rw [hlenY, ← hlenX]; exact hi) with hy0 | hy1
    · rw [hy0, hzero0 hdyF hcy]
      norm_num
    · rw [hy1, hone1 hdyF hcy]
      norm_num
  rw [hlenX] at hi
  have hc : i / real.width < real.chunks := by
    rw [Nat.div_lt_iff_lt_mul hw0]
    exact hi
  have hij : i / real.width * real.width + i % real.width = i := Nat.div_add_mod' i real.width
  have hpk := MAC.pack_injective B (fun j => by split_ifs <;> simp) (fun j => by split_ifs <;> simp)
    ((hpack dx x ⟨_, hc⟩).symm.trans ((hch ⟨_, hc⟩).trans (hpack dy y ⟨_, hc⟩)))
  have hcj := congrFun hpk ⟨i % real.width, Nat.mod_lt _ hw0⟩
  simp only [hij] at hcj
  rw [evalPad_of_lt (show i < ir.exprLen x by rw [hlenX]; exact hi),
    evalPad_of_lt (show i < ir.exprLen y by rw [hlenY]; exact hi)] at hcj
  rcases hxb i (by rw [hlenX]; exact hi) with hx0 | hx1 <;>
    rcases hyb i (by rw [hlenY]; exact hi) with hy0 | hy1
  · rw [hx0, hy0, hzero0 hdxF hcx, hzero0 hdyF hcy]
  · rw [hx0, hy1, if_neg zero_ne_one, if_pos rfl] at hcj
    exact absurd hcj zero_ne_one
  · rw [hx1, hy0, if_pos rfl, if_neg zero_ne_one] at hcj
    exact absurd hcj one_ne_zero
  · rw [hx1, hy1, hone1 hdxF hcx, hone1 hdyF hcy]

/-- **A MAC's tail of odd characteristic is no cross-field `equal`**: it is a `mod_2`. -/
theorem macTailAtB_not_cross {pid d t b : ℕ} {z : Expr} {real : MacRealization}
    (h : ir.macTailAtB pid d z b real t = true) {dx' dy' : ℕ} {x' y' : Expr}
    {k' : CrossKind} {real' : CrossRealization} :
    (ir.predicate t).body ≠ .cross ⟨dx', x', dy', y', k', real'⟩ := fun hb => by
  unfold macTailAtB at h
  rw [hb] at h
  simp at h

/-- **A MAC's tail of characteristic `2` is no cross-field `equal`**: it is a field `equal`. -/
theorem macTailTwoB_not_cross {pid d t b : ℕ} {z : Expr} {real : MacRealization}
    (h : ir.macTailTwoB pid d z b real t = true) {dx' dy' : ℕ} {x' y' : Expr}
    {k' : CrossKind} {real' : CrossRealization} :
    (ir.predicate t).body ≠ .cross ⟨dx', x', dy', y', k', real'⟩ := fun hb => by
  unfold macTailTwoB at h
  rw [hb] at h
  simp at h

/-- **A field of the program has characteristic above `1`**: a finite field's characteristic is
prime (`CharP.char_is_prime`). -/
theorem one_lt_charOf (hI : I.Registered ir) {f : ℕ} (hf : f < ir.fields.length) :
    1 < ir.charOf f := by
  have := charP_field hI hf
  exact (CharP.char_is_prime (I f).K (ir.field f).characteristic).one_lt

/-- **A binary MAC field of the program has characteristic `2`**
(`FieldInterp.MacFieldOk.charTwo`). -/
theorem charOf_eq_two_of_macFieldOk (hI : I.Registered ir) {f w : ℕ} {taps : Finset ℕ}
    (hf : f < ir.fields.length) (h : I.MacFieldOk f w taps) : ir.charOf f = 2 := by
  have := h.charTwo
  have h1 := hI.ringChar _ hf
  rw [ringChar.eq (I f).K 2, hI.characteristic _ hf] at h1
  exact h1.symm

/-- **A MAC's tag is a late value** (`macTagB`). -/
theorem late_of_macTagB {real : MacRealization} (h : ir.macTagB real = true) :
    (ir.value real.tag).kind = .late := by
  unfold macTagB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  revert h
  cases (ir.value real.tag).kind <;> simp

/-- **A leaf of a value of field `f` is an expression of field `f`.** -/
theorem exprOk_leaf {f b : ℕ} (hb : b < ir.values.length) (hf : ir.valueField b = f) :
    ir.ExprOk f (.leaf b) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [exprNodes, closure, Expr.directNodes, Expr.fieldNodes, Expr.pubNodes, Expr.refs,
      exprShapeOk, hb, hf]

/-- **The `x` operand of a cross-field `equal`** of a well-formed program is an expression of its
domain. -/
theorem CrossAt.operand_x (hwf : ir.WellFormed) {pid : ℕ} {c : CrossPred} (h : ir.CrossAt pid c) :
    c.dx < ir.domains.length ∧ ir.ExprOk (ir.domainField c.dx) c.x := by
  have hp := hwf.predicates _ (predicate_mem h.lt)
  rw [h.body] at hp
  rcases c with ⟨dx, x, dy, y, k, real⟩
  exact hp.1 (dx, x) (by simp [PredBody.exprs])

/-- **The `y` operand of a cross-field `equal`** of a well-formed program is an expression of its
domain. -/
theorem CrossAt.operand_y (hwf : ir.WellFormed) {pid : ℕ} {c : CrossPred} (h : ir.CrossAt pid c) :
    c.dy < ir.domains.length ∧ ir.ExprOk (ir.domainField c.dy) c.y := by
  have hp := hwf.predicates _ (predicate_mem h.lt)
  rw [h.body] at hp
  rcases c with ⟨dx, x, dy, y, k, real⟩
  exact hp.1 (dy, y) (by simp [PredBody.exprs])

/-- **A hosted MAC's tail predicate is a predicate of the program** (`macTailB`). -/
theorem macTailB_lt {pid q : ℕ} {c : CrossPred} {t : HostedTail}
    (h : ir.macTailB pid c t q = true) : q < ir.predicates.length := by
  unfold macTailB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

/-- **The tail of a hosted MAC is the tail of the check over `y`'s field, of odd characteristic**, at
its operand: `y` padded by zeros (`PadsTo`), checked by `macTailAtB` at the blind `b`. -/
theorem macTailB_pad {pid q : ℕ} {c : CrossPred} {t : HostedTail}
    (h : ir.macTailB pid c t q = true) :
    ∃ z', ir.zeroPadB (ir.domainField c.dy) (c.mac.chunks * c.mac.width) z' c.y = true ∧
      ir.macTailAtB pid c.dy z' t.blind c.mac q = true := by
  unfold macTailB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hlt, hrole⟩, h⟩ := h
  split at h
  · rename_i d b' r w nch taps y' tb real' hbt
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hd, hb'⟩, hw⟩, hnch⟩, hpad⟩, hpow⟩, htb⟩, hcm⟩ := h
    refine ⟨y', hpad, ?_⟩
    unfold macTailAtB
    simp only [hlt, decide_true, hrole, Bool.true_and, hbt, hd, hb', hw, hnch, Expr.beq_self,
      hpow, htb, beq_self_eq_true, Bool.and_true, Bool.true_and]
    rw [← hw]
    exact hcm
  · cases h

/-- **A hosted MAC is hosted by `x`'s domain** (`TailRealization.hostedByX`). -/
theorem MacHostedCore.tail_hosted {pid : ℕ} {c : CrossPred} {t : HostedTail}
    (h : ir.MacHostedCore pid c t) : c.mac.hosted = true := by
  simp [MacRealization.hosted, h.tail, TailRealization.hostedByX]

/-- **A MAC meeting `MacCommon` is a MAC realization**: a link's default realization has chunk
width `0`. -/
theorem MacCommon.real_eq_mac {pid : ℕ} {c : CrossPred} (h : ir.MacCommon pid c) :
    c.real = .mac c.mac := by
  have hw := h.widthPos
  cases hc : c.real with
  | mac r => rw [CrossPred.mac_of_real_eq_mac hc]
  | link l => simp [CrossPred.mac, hc] at hw

/-- **`MacCommon` is checked** (`macCommonB`). -/
theorem macCommonB_of_common {pid : ℕ} {c : CrossPred} (h : ir.MacCommon pid c) :
    ir.macCommonB pid c = true := by
  unfold macCommonB macBlindsBeforeB
  rw [h.real_eq_mac]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨⟨⟨⟨⟨⟨h.bits, h.widthPos⟩, h.field⟩, h.key⟩, h.tag⟩, h.operands⟩, h.blinds⟩

/-- **`MacHosted` is checked** (`macHostedB`). -/
theorem macHostedB_of_hosted {pid : ℕ} {c : CrossPred} (h : ir.MacHosted pid c) :
    ir.macHostedB pid c = true := by
  unfold macHostedB
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨⟨macCommonB_of_common h.toMacCommon, h.hostField⟩, h.lenX⟩, h.lenY⟩, h.half⟩

/-- **`macCommonB` is sound for `MacCommon`.** -/
theorem MacCommon.of_B {pid : ℕ} {c : CrossPred} (h : ir.macCommonB pid c = true) :
    ir.MacCommon pid c := by
  unfold macCommonB macBlindsBeforeB at h
  split at h
  swap
  · cases h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := h
  exact
    { bits := h1, widthPos := h2, field := h3, key := h4, tag := h5, operands := h6
      blinds := h7 }

/-- **`macHostedB` is sound for `MacHosted`.** -/
theorem MacHosted.of_B {pid : ℕ} {c : CrossPred} (h : ir.macHostedB pid c = true) :
    ir.MacHosted pid c := by
  unfold macHostedB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
  exact { toMacCommon := MacCommon.of_B h1, hostField := h2, lenX := h3, lenY := h4, half := h5 }

/-- **A checked hosted MAC at its hosted tail `t` has its interval-free shape.** -/
theorem MacHostedCore.of_B {pid : ℕ} {c : CrossPred} {t : HostedTail}
    (ht : c.mac.tail = .hosted t) (h : ir.macHostedCoreB pid c = true) :
    ir.MacHostedCore pid c t := by
  unfold macHostedCoreB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact { toMacHosted := MacHosted.of_B h.1, tail := ht, char := h.2 }

/-- **A hosted MAC's interval-free shape is checked.** -/
theorem macHostedCoreB_of_core {pid : ℕ} {c : CrossPred} {t : HostedTail}
    (h : ir.MacHostedCore pid c t) : ir.macHostedCoreB pid c = true := by
  unfold macHostedCoreB
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨macHostedB_of_hosted h.toMacHosted, h.char⟩

/-- **A checked two-tail MAC at its two-tail `t` has its interval-free shape.** -/
theorem MacTwoCore.of_B {pid : ℕ} {c : CrossPred} {t : TwoTail}
    (ht : c.mac.tail = .twoTail t) (h : ir.macTwoCoreB pid c = true) :
    ir.MacTwoCore pid c t := by
  unfold macTwoCoreB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  exact { toMacCommon := MacCommon.of_B h1, tail := ht, noH := h2, lenX := h3, lenY := h4 }

/-- **A two-tail MAC's interval-free shape is checked.** -/
theorem macTwoCoreB_of_core {pid : ℕ} {c : CrossPred} {t : TwoTail}
    (h : ir.MacTwoCore pid c t) : ir.macTwoCoreB pid c = true := by
  unfold macTwoCoreB
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨macCommonB_of_common h.toMacCommon, h.noH⟩, h.lenX⟩, h.lenY⟩

/-- **A checked modular MAC at its modular tail `t` has its interval-free shape.** -/
theorem MacModularCore.of_B {pid : ℕ} {c : CrossPred} {t : ModularTail}
    (ht : c.mac.tail = .modular t) (h : ir.macModularCoreB pid c t = true) :
    ir.MacModularCore pid c t := by
  unfold macModularCoreB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h1, h2⟩, h3⟩ := h
  exact
    { toMacHosted := MacHosted.of_B h1, tail := ht, chunksPos := h2
      tailOk := ModularTailOk.of_B h3 }

/-- **A modular MAC's interval-free shape is checked.** -/
theorem macModularCoreB_of_core {pid : ℕ} {c : CrossPred} {t : ModularTail}
    (h : ir.MacModularCore pid c t) : ir.macModularCoreB pid c t = true := by
  unfold macModularCoreB
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨macHostedB_of_hosted h.toMacHosted, h.chunksPos⟩, modularTailB_of_ok h.tailOk⟩

variable (ir) in
/-- **The operand conditions of a MAC** (`macOperandsB`): every value its operands `x` and `y`
read is fixed before its key, and is not the key (`ReadsBefore`). -/
structure MacOperands (x y : Expr) (real : MacRealization) : Prop where
  /-- The values `x` reads. -/
  readsX : ∀ v ∈ ir.exprNodes x, ir.ReadsBefore real.key v
  /-- The values `y` reads. -/
  readsY : ∀ v ∈ ir.exprNodes y, ir.ReadsBefore real.key v

/-- **`macOperandsB` decides the operand conditions** of a cross-field `equal` of the
program. -/
theorem MacOperands.of_B (hwf : ir.WellFormed) {pid : ℕ} {c : CrossPred} (hc : ir.CrossAt pid c)
    (h : ir.macOperandsB c.x c.y c.mac = true) : ir.MacOperands c.x c.y c.mac := by
  have href := hwf.bodyRefsOk (predicate_mem hc.lt)
  rw [hc.body] at href
  rcases c with ⟨dx, x, dy, y, k, real⟩
  have hrx : ∀ k ∈ x.refs, k < ir.exprs.length := href (dx, x) (by simp [PredBody.exprs])
  have hry : ∀ k ∈ y.refs, k < ir.exprs.length := href (dy, y) (by simp [PredBody.exprs])
  simp only [macOperandsB, List.all_eq_true, List.mem_append] at h
  exact ⟨fun v hv => (readsBeforeB_iff hwf _ v).1
      (h v (.inl ((mem_nodesOf hwf.refsOrdered hrx v).2 hv))),
    fun v hv => (readsBeforeB_iff hwf _ v).1
      (h v (.inr ((mem_nodesOf hwf.refsOrdered hry v).2 hv)))⟩

/-- **`macBlindsBeforeB` decides that a tail's blinds read only what is fixed before the
MAC's key.** -/
theorem readsBefore_of_macBlindsBeforeB (hwf : ir.WellFormed) {real : MacRealization}
    (h : ir.macBlindsBeforeB real = true) :
    ∀ b ∈ real.tail.blinds, ir.ReadsBefore real.key b :=
  fun b hb => (readsBeforeB_iff hwf _ b).1 (List.all_eq_true.1 h b hb)

/-- **The H predicate of a MAC is a field `equal` of the program** (`macHPredB`). -/
theorem macHPredB_pred {pid : ℕ} {c : CrossPred} {p : ℕ} (hp : ir.macHPredB pid c p = true) :
    p < ir.predicates.length ∧ (ir.predicate p).body.isEqual = true := by
  unfold macHPredB at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  obtain ⟨⟨⟨hpl, -⟩, -⟩, hp⟩ := hp
  refine ⟨hpl, ?_⟩
  split at hp
  · rename_i hb
    rw [hb]
    rfl
  · cases hp

/-! ## The facts the soundness reads -/

variable (ir I primeNodes) in
/-- **The facts the MAC's theorems read of the program and its model**: well-formedness,
registration and lawfulness of the interpretation, and the MAC model (`Interp.MacModel`, a
property of the model). -/
structure MacFacts : Prop where
  /-- The program is well formed. -/
  wf : ir.WellFormed
  /-- The interpretation registers the program's fields. -/
  registered : I.Registered ir
  /-- The interpretation is lawful. -/
  lawful : I.Lawful ir primeNodes
  /-- The MAC model. -/
  model : I.MacModel ir

variable (ir) in
/-- **The field `equal`s hold at the valuation `rd`**: what the MAC's soundness reads of `rd` (the
H predicate, the modular rows and the carries' type predicate are field `equal`s). -/
structure ValueFacts (rd : ir.Valuation I) : Prop where
  /-- Every field `equal` holds. -/
  equals : ∀ q < ir.predicates.length, (ir.predicate q).body.isEqual = true →
    ir.HoldsWith rd (ir.predicate q).body

variable (ir) in
/-- **The valuation `rd` reads every constant as its decoded entries.** -/
def ReadsConstants (rd : ir.Valuation I) : Prop :=
  ∀ v es, (ir.value v).kind = .constant es →
    ∀ i, rd v i = (I (ir.valueField v)).decode (es.getD i 0)

variable (ir) in
/-- **What a hosted MAC's soundness reads of the environment**: `y` and the blind read bits, one
tail predicate `mod_2(blind + macConv(r)(y), bits(T))` holds, and the H half holds at the key
vector where there is no H predicate. -/
structure HostedTailHolds (e : ir.Env I) (pid : ℕ) (c : CrossPred) (t : HostedTail) : Prop where
  /-- `y` reads bits. -/
  yBits : Bits01 ir (ir.reader e) c.dy c.y
  /-- The blind reads bits. -/
  blindBits : Bits01 ir (ir.reader e) c.dy (.leaf t.blind)
  /-- A tail predicate of the MAC holds. -/
  tail : ∃ q, ir.macTailB pid c t q = true ∧ ir.HoldsWith (ir.reader e) (ir.predicate q).body
  /-- The H half holds at the key vector, where there is no H predicate. -/
  macH : c.mac.hPredicate = none → ir.MacHHoldsAt (ir.reader e) c (ir.macKeyVec e c.mac)

variable (ir) in
/-- **What the check over one field of a MAC that no domain hosts reads of the environment**:
one tail predicate of the check (`sideTailB`) holds, the operand `z` reads bits in the field, and
at odd characteristic `z` and the blind `b` read bits on the integers too (`Bits01`). -/
structure MacSideHolds (e : ir.Env I) (pid d : ℕ) (z : Expr) (b : ℕ) (real : MacRealization) :
    Prop where
  /-- A tail predicate of the check holds. -/
  tail : ∃ q, ir.sideTailB pid d z b real q = true ∧
    ir.HoldsWith (ir.reader e) (ir.predicate q).body
  /-- `z` reads bits in the field. -/
  bits : ∀ i < ir.exprLen z, ir.evalWith (ir.reader e) d z i = 0 ∨
    ir.evalWith (ir.reader e) d z i = 1
  /-- At odd characteristic, `z` and the blind read bits. -/
  oddBits : 2 < ir.charOf (ir.domainField d) →
    Bits01 ir (ir.reader e) d z ∧ Bits01 ir (ir.reader e) d (.leaf b)

variable (ir) in
/-- **What a two-tail MAC's soundness reads of the environment**: the check over `x`'s field and
the check over `y`'s field (`MacSideHolds`). -/
structure TwoTailHolds (e : ir.Env I) (pid : ℕ) (c : CrossPred) (t : TwoTail) : Prop where
  /-- The check over `x`'s field. -/
  x : ir.MacSideHolds e pid c.dx c.x t.blindX c.mac
  /-- The check over `y`'s field. -/
  y : ir.MacSideHolds e pid c.dy c.y t.blind c.mac

/-! ## Soundness, per tail -/

/-- **The H half of a hosted MAC holds at the key vector**: by the compiler's own circuit
(`hnone`), or by the H predicate `<mac>.H` of the checked shape, which holds (`hsome`;
`macHHolds_of_pred`). -/
theorem MacHosted.macH (F : ir.MacFacts I primeNodes) {e : ir.Env I} {pid : ℕ} {c : CrossPred}
    (h : ir.MacHosted pid c) (hMF : ∃ taps : Finset ℕ, I.MacFieldOk c.mac.macField c.mac.width taps)
    (hnone : c.mac.hPredicate = none → ir.MacHHoldsAt (ir.reader e) c (ir.macKeyVec e c.mac))
    (hsome : ∀ q, c.mac.hPredicate = some q → ir.HoldsWith (ir.reader e) (ir.predicate q).body) :
    ir.MacHHoldsAt (ir.reader e) c (ir.macKeyVec e c.mac) := by
  obtain ⟨taps, hMF⟩ := hMF
  have hhalf := h.half
  unfold macHalfB at hhalf
  revert hhalf
  cases hhp : c.mac.hPredicate with
  | none => exact fun _ => hnone hhp
  | some q =>
    exact fun hq => macHHolds_of_pred F.wf.refsOrdered F.registered F.lawful e (hsome q hhp) hq
      h.hostField h.field h.tag hMF.decodePow

/-- **A hosted MAC's agreeing chunks give the cross-field `equal`**: where `y` reads bits and its
characteristic exceeds `2`, chunks of `x` equal to those of `y` make the operands' readings
agree. -/
theorem MacHosted.holds_of_chunks (F : ir.MacFacts I primeNodes) {e : ir.Env I} {pid : ℕ}
    {c : CrossPred} (hc : ir.CrossAt pid c) (h : ir.MacHosted pid c)
    (hch : 2 < ir.charOf (ir.domainField c.dy)) (hy : Bits01 ir (ir.reader e) c.dy c.y)
    (hMF : ∃ taps : Finset ℕ, I.MacFieldOk c.mac.macField c.mac.width taps)
    (hagree : ir.chunksH e c = ir.chunksA e c.dy c.y c.mac) :
    ir.HoldsWith (ir.reader e) (.cross c) := by
  obtain ⟨taps, hMF⟩ := hMF
  obtain ⟨B, hunp, heB⟩ := hMF.basis
  have hyok := hc.operand_y F.wf
  refine crossHolds_of_chunks F.lawful h.hostField h.field (domainField_lt F.wf hyok.1)
    (charOf_eq_two_of_macFieldOk F.registered h.field hMF) hch h.bits h.widthPos h.lenX h.lenY
    (fun i hi => hy.bit hi) B.toMACBasis hunp ((heB _).trans (pow_zero _)) fun c' => ?_
  have hc' := congrFun hagree c'
  simp only [chunksH, chunksA, macChunkH, macChunkA] at hc'
  simp only [MAC.pack]
  convert hc' using 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [heB, mul_comm]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [heB, mul_comm]

/-- **A hosted MAC's checks give both sides' checks, over the facts they read**: `y` and the
blind read bits, the tail predicate `q` holds, and the H half holds at the key vector. -/
theorem MacHostedCore.sidesCheck (F : ir.MacFacts I primeNodes) {e : ir.Env I} {pid : ℕ}
    {c : CrossPred} {t : HostedTail} (hc : ir.CrossAt pid c) (h : ir.MacHostedCore pid c t)
    (hbf : ir.valueField t.blind = ir.domainField c.dy)
    (hbsz : (ir.value t.blind).size = c.mac.width) (hy : Bits01 ir (ir.reader e) c.dy c.y)
    (hb : Bits01 ir (ir.reader e) c.dy (.leaf t.blind)) {q : ℕ} (hq : ir.macTailB pid c t q = true)
    (hT : ir.HoldsWith (ir.reader e) (ir.predicate q).body)
    (hH : ir.MacHHoldsAt (ir.reader e) c (ir.macKeyVec e c.mac)) :
    ir.MacSidesCheck e c := by
  have hyok := hc.operand_y F.wf
  have hdF := domainField_lt F.wf hyok.1
  obtain ⟨z', hpad, htB'⟩ := macTailB_pad hq
  have hKe : ∀ v es, (ir.value v).kind = .constant es → ∀ i,
      ir.reader e v i = (I (ir.valueField v)).decode (es.getD i 0) :=
    fun _ _ hk i => reader_of_constant e hk i
  have hc0 : 0 < ir.charOf (ir.domainField c.dy) := by have := h.char; omega
  have hpz := padsTo_of_zeroPadB F.wf.refsOrdered F.registered F.lawful hKe hdF hc0 hpad
  have hz01 := bits01_of_padsTo hpz hy
  have hY := checkA_of_odd F.wf F.registered F.lawful F.model e hyok.1 hpz.1 h.widthPos h.field
    h.tag h.char hbf hbsz (fun i hi => hb.leaf_ite hi) (fun i hi => hz01.ite hi)
    (macTailB_lt hq) htB' hT
  have hch : ir.chunksA e c.dy z' c.mac = ir.chunksA e c.dy c.y c.mac :=
    funext fun i => macChunkA_of_padsTo hpz _ _ _
  rw [hch] at hY
  unfold MacSidesCheck
  rw [macSides_hosted e h.tail]
  exact ⟨checkH_of_macH (late_of_macTagB h.tag) hH, hY⟩

/-- **The MAC field of a hosted MAC is a binary MAC field** of the MAC's width
(`Interp.MacModel` at its tail predicate). -/
theorem HostedTailHolds.macFieldOk (F : ir.MacFacts I primeNodes) {e : ir.Env I} {pid : ℕ}
    {c : CrossPred} {t : HostedTail} (hT : ir.HostedTailHolds e pid c t) :
    ∃ taps : Finset ℕ, I.MacFieldOk c.mac.macField c.mac.width taps := by
  obtain ⟨q, hq, -⟩ := hT.tail
  obtain ⟨_, -, htB⟩ := macTailB_pad hq
  exact exists_macFieldOk_of_tailAt F.model (macTailB_lt hq) htB

/-- **A hosted MAC's checks give both sides' checks**: the H predicate, where the realization
names one, is a field `equal` (`ValueFacts`). -/
theorem MacHostedOk.sidesCheck (F : ir.MacFacts I primeNodes) {e : ir.Env I}
    (hV : ir.ValueFacts (ir.reader e)) {pid : ℕ} {c : CrossPred} (hc : ir.CrossAt pid c)
    {t : HostedTail} (hok : ir.MacHostedOk pid c t) (hT : ir.HostedTailHolds e pid c t) :
    ir.MacSidesCheck e c := by
  obtain ⟨q, hq, hqh⟩ := hT.tail
  have hH := hok.toMacHosted.macH F (hT.macFieldOk F) hT.macH fun q' hq' => by
    have hh := hok.half
    simp only [macHalfB, hq'] at hh
    obtain ⟨hpl, heq⟩ := macHPredB_pred hh
    exact hV.equals q' hpl heq
  exact hok.toMacHostedCore.sidesCheck F hc hok.blindField hok.blindSize hT.yBits hT.blindBits
    hq hqh hH

/-- **A checked tail over one field is a predicate of the program.** -/
theorem sideTailB_lt {pid d b q : ℕ} {z : Expr} {real : MacRealization}
    (h : ir.sideTailB pid d z b real q = true) : q < ir.predicates.length := by
  by_contra hq
  unfold sideTailB macTailAtB macTailTwoB at h
  simp [hq] at h

/-- **The check over one field of a MAC that no domain hosts gives the target, over the facts it
reads** (`MacSideHolds`): by its tail `mod_2` at odd characteristic (`checkA_of_odd`), by its field
`equal` at characteristic `2` (`checkA_of_two`). -/
theorem MacSideHolds.check (F : ir.MacFacts I primeNodes) {e : ir.Env I} {pid d b : ℕ}
    {z : Expr} {real : MacRealization} (hd : d < ir.domains.length)
    (hlen : ir.exprLen z = real.chunks * real.width) (hw0 : 0 < real.width)
    (hmf : real.macField < ir.fields.length) (htag : ir.macTagB real = true)
    (hbf : ir.valueField b = ir.domainField d) (hbsz : (ir.value b).size = real.width)
    (h : ir.MacSideHolds e pid d z b real) :
    MAC.sharedWitnessMAC (ir.chunksA e d z real) (ir.macKeyVec e real) + macBlindTag e real b =
      macTagMsg e real := by
  obtain ⟨q, hqB, hT⟩ := h.tail
  have hq := sideTailB_lt hqB
  unfold sideTailB at hqB
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hqB
  rcases hqB with ⟨hA, h2⟩ | hB
  · obtain ⟨hz, hb⟩ := h.oddBits h2
    exact checkA_of_odd F.wf F.registered F.lawful F.model e hd hlen hw0 hmf htag h2 hbf hbsz
      (fun i hi => hb.leaf_ite hi) (fun i hi => hz.ite hi) hq hA hT
  · exact checkA_of_two F.registered F.wf F.lawful F.model e hd hlen hmf htag hbf hbsz
      h.bits hq hB hT

/-- **The MAC field of a checked tail over one field is a binary MAC field** of the MAC's width
(`Interp.MacModel`). -/
theorem macFieldOk_of_sideTail (F : ir.MacFacts I primeNodes) {pid d b q : ℕ} {z : Expr}
    {real : MacRealization} (hq : q < ir.predicates.length)
    (hqB : ir.sideTailB pid d z b real q = true) :
    ∃ taps : Finset ℕ, I.MacFieldOk real.macField real.width taps := by
  unfold sideTailB at hqB
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hqB
  rcases hqB with ⟨hA, -⟩ | hB
  · exact exists_macFieldOk_of_tailAt F.model hq hA
  · unfold macTailTwoB at hB
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hB
    obtain ⟨-, hB⟩ := hB
    split at hB
    · rename_i d' b' r w nch taps z' tb tgt hbt
      simp only [Bool.and_eq_true, beq_iff_eq] at hB
      obtain ⟨⟨⟨⟨⟨⟨-, -⟩, rfl⟩, -⟩, -⟩, hpow⟩, -⟩ := hB
      obtain ⟨hMF, -⟩ := F.model.two q hq _ _ _ _ _ _ _ _ _ hbt
      exact ⟨_, valueField_of_macWeightsB hpow ▸ hMF⟩
    · cases hB

/-- **A two-tail MAC's agreeing chunks give the cross-field `equal`**: where both operands read
bits and the MAC field is a binary MAC field, equal chunks make the operands' readings agree. -/
theorem MacTwoCore.holds_of_chunks (F : ir.MacFacts I primeNodes) {e : ir.Env I} {pid : ℕ}
    {c : CrossPred} {t : TwoTail} (hc : ir.CrossAt pid c) (h : ir.MacTwoCore pid c t)
    (hx : ∀ i < ir.exprLen c.x, ir.evalWith (ir.reader e) c.dx c.x i = 0 ∨
      ir.evalWith (ir.reader e) c.dx c.x i = 1)
    (hy : ∀ i < ir.exprLen c.y, ir.evalWith (ir.reader e) c.dy c.y i = 0 ∨
      ir.evalWith (ir.reader e) c.dy c.y i = 1)
    (hMF : ∃ taps : Finset ℕ, I.MacFieldOk c.mac.macField c.mac.width taps)
    (hagree : ir.chunksA e c.dx c.x c.mac = ir.chunksA e c.dy c.y c.mac) :
    ir.HoldsWith (ir.reader e) (.cross c) := by
  obtain ⟨taps, hMF⟩ := hMF
  obtain ⟨B, -, heB⟩ := hMF.basis
  have hxok := hc.operand_x F.wf
  have hyok := hc.operand_y F.wf
  have hdxF := domainField_lt F.wf hxok.1
  have hdyF := domainField_lt F.wf hyok.1
  exact crossHolds_of_chunksA F.lawful hdxF hdyF (one_lt_charOf F.registered hdxF)
    (one_lt_charOf F.registered hdyF) h.bits h.widthPos h.lenX h.lenY hx hy B.toMACBasis heB
    fun c' => congrFun hagree c'

/-- **A two-tail MAC's checks give both sides' checks** (`MacSideHolds.check` per field). -/
theorem MacTwoTailOk.sidesCheck (F : ir.MacFacts I primeNodes) {e : ir.Env I} {pid : ℕ}
    {c : CrossPred} (hc : ir.CrossAt pid c) {t : TwoTail} (hok : ir.MacTwoTailOk pid c t)
    (hT : ir.TwoTailHolds e pid c t) : ir.MacSidesCheck e c := by
  have hxok := hc.operand_x F.wf
  have hyok := hc.operand_y F.wf
  unfold MacSidesCheck
  rw [macSides_twoTail e hok.tail]
  exact ⟨hT.x.check F hxok.1 hok.lenX hok.widthPos hok.field hok.tag hok.blindXField
      hok.blindXSize,
    hT.y.check F hyok.1 hok.lenY hok.widthPos hok.field hok.tag hok.blindField hok.blindSize⟩

/-- **Checks that give one target agree, or the key is bad** (`MacKeyForm.binding` at the MAC's
sides). -/
theorem MacSidesCheck.agree_or_bad {e : ir.Env I} {c : CrossPred} (h : ir.MacSidesCheck e c) :
    (ir.macSides e c).Agree ∨ ir.MacBad e c (macKeyCoords e c.mac) :=
  c.mac.keys.binding h

/-! ## The event's probability -/

/-- **One coordinate of a challenge of one coordinate drawn from the field** is uniform in the
field. -/
theorem probUniform_fullCoord {F : FieldInterp} {n : ℕ} (hn : n = 1) (h0 : 0 < n) {s : Sampler}
    (hs : s = .full) (P : F.K → Prop) :
    Pr[c ← (Fin n → F.SamplerTy s) : P (F.samplerVal s (c ⟨0, h0⟩))] = Pr[a ← F.K : P a] := by
  subst hn hs
  exact Uniform.probUniform_comp (f := fun c : Fin 1 → F.K => c ⟨0, h0⟩)
    (Uniform.of_equiv (Equiv.funUnique (Fin 1) F.K)) P

/-- **Coordinate `i` of a set challenge**, below the challenge's size. -/
theorem setChal_chal_of_lt {j i : ℕ} (e : ir.Env I) (c : ir.ChalVal I j)
    (h : i < (ir.challenge j).size) :
    (e.setChal j c).chal j i = (I (ir.chalField j)).samplerVal _ (c ⟨i, h⟩) := by
  simp only [Env.setChal, Function.update_self]
  exact dite_eq_left_of_eq_true (eq_true h)

/-- **A vector of `k` coordinates drawn from the whole field**, read in an equal field
identifier `b`, is uniform in `Fin k → K`. -/
theorem probUniform_fullVec_cast {a b n k : ℕ} (hab : a = b) (hn : n = k) {s : Sampler}
    (hs : s = .full) (P : (Fin k → (I b).K) → Prop) :
    Pr[c ← (Fin n → (I a).SamplerTy s) :
        P fun i => castElt ((I a).samplerVal s (c ⟨i, by omega⟩))] =
      Pr[r ← (Fin k → (I b).K) : P r] := by
  subst hab hn hs
  simp only [castElt_self]
  rfl

end

end GordieHowe.RealizedProgram
