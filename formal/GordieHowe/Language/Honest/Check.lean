-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Honest.Exec
public import GordieHowe.Language.Realizations.Derivation.Events
public import GordieHowe.Language.RealizedProgram.StructureCheck
public import GordieHoweNative.Language.Honest.Check

@[expose] public section

/-!
# GordieHowe: the MAC sites and the Boolean checks on a program's values and groups

The pieces of a program the completeness certificate's checks read
(`GordieHowe/Language/Completeness/Check.lean`), each stated for any realized program:

* **the MAC sites** (`MacSite`, read at a `macSite` structure record by `macSiteAt`): the MAC check
  over `y`'s field for every cross-field `equal` its `x` domain hosts, and the checks over both
  fields for every cross-field `equal` no domain hosts (compiler/mac.h, `mac_odd`), each with its
  tail named by the record (`MacSite.tail`), the parts of the tail (`macTailParts`,
  `macGrouping`, `macLow`, `macTop`) and the site's check over a field (`macFieldCheckB`);
* **the predicates' roles** in a MAC (`MacRole`), which the completeness steps name;
* **the groups** (`staticGroupNoLateB`, `allGroupsB`): a late histogram the only one of its group or
  beside a static one;
* **the values** (`allValuesB`, `typedNoLateB`, `blindsB`, `noGenReadB`, `srcNoPadCopyB`,
  `srcNoMessageB`, `srcLatePadB`, `cellB`, `realTypeB`), each with its soundness
  lemma.

The definitions are in `GordieHoweNative/Language/Honest/Check.lean`
(the compiled library `GordieHoweNative`); this module has their lemmas.
-/

namespace GordieHowe.RealizedProgram

open Export ProofSystem.PhaseLayout IOP
open scoped NNReal

/-! ## The parts of a `mod_q` -/

theorem PredBody.eq_of_modParts? {b : PredBody} {m : ModParts} (h : b.modParts? = some m) :
    b = .mod m.d m.q m.lhs m.rhs m.real := by
  unfold modParts? at h
  split at h
  · cases h
    rfl
  · cases h

theorem Expr.eq_leaf_of_isLeaf {e : Expr} (h : e.isLeaf = true) : ∃ v, e = .leaf v := by
  cases e <;> simp_all [isLeaf]

section

variable {ir : RealizedProgram} {I : Interp} {primeNodes : ℕ → List String}
  {L : ℕ → ℕ → Option Ivl}

/-! ## The MAC of a cross-field `equal` -/

/-- **The MAC convolution's largest entry is `macConvMaxAt`** where `macConvMax?` succeeds. -/
theorem convMax_eq_macConvMaxAt {st : ir.MacSite}
    (h : (macConvMax? (ir.macUnitsAt st).width (ir.macUnitsAt st).taps).isSome = true) :
    Conv.convMax (ir.macUnitsAt st).width (ir.macUnitsAt st).taps.toFinset = ir.macConvMaxAt st := by
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
  rw [convMax_of_macConvMax? hc]
  simp [macConvMaxAt, hc]

/-! ## The groups and their histograms -/

theorem of_allGroupsB {P : ℕ → ℕ → Bool} (h : ir.allGroupsB P = true) {t g : ℕ}
    (ht : t < ir.tables.length) (hg : g < ir.groupCountOf t) : P t g = true :=
  List.all_eq_true.1 (List.all_eq_true.1 h t (List.mem_range.2 ht)) g (List.mem_range.2 hg)

/-- **The table's entries are distinct in the challenge's field** below its characteristic. -/
theorem natCast_inj_of_le_char (hI : I.Registered ir) {f n : ℕ} (hf : f < ir.fields.length)
    (hn : n ≤ ir.charOf f) {a b : ℕ} (ha : a < n) (hb : b < n)
    (h : ((a : ℕ) : (I f).K) = (b : ℕ)) : a = b := by
  have := charP_field hI hf
  exact ((CharP.natCast_eq_natCast (I f).K (ir.field f).characteristic).1 h).eq_of_lt_of_lt
    (lt_of_lt_of_le ha hn) (lt_of_lt_of_le hb hn)

variable (ir) in
/-- **`staticGroupNoLateB` at the program.** -/
theorem staticGroupNoLateB_eq (t g : ℕ) :
    ir.staticGroupNoLateB t g =
      match (ir.groupOf t g).lateMult with
      | none => (ir.members t g).all (fun m =>
            (ir.exprNodes (ir.needleExpr m.pred m.needle)).all ir.noLateReadB) &&
          (ir.groupOf t g).staticMult.toList.all ir.noLateReadB &&
          (ir.tableRowReads t).all ir.noLateReadB
      | some _ => true :=
  rfl

theorem staticGroups_of_B (hwf : ir.WellFormed) (h : ir.allGroupsB ir.staticGroupNoLateB = true) :
    ∀ t < ir.tables.length, ∀ g < ir.groupCountOf t,
      (ir.groupOf t g).lateMult = none →
        (∀ m ∈ ir.members t g, ∀ w ∈ ir.exprNodes (ir.needleExpr m.pred m.needle),
          ir.NoLateRead w) ∧ (∀ v ∈ (ir.groupOf t g).staticMult.toList, ir.NoLateRead v) ∧
          ∀ w ∈ ir.tableRowReads t, ir.NoLateRead w := by
  intro t ht g hg hv
  have hB := of_allGroupsB h ht hg
  rw [staticGroupNoLateB_eq] at hB
  rw [hv] at hB
  simp only [Bool.and_eq_true, List.all_eq_true] at hB
  exact ⟨fun m hm w hw => noLateRead_of_B hwf (hB.1.1 m hm w hw),
    fun v hv => noLateRead_of_B hwf (hB.1.2 v hv), fun w hw => noLateRead_of_B hwf (hB.2 w hw)⟩

/-! ## The values -/

section Values

variable (ir)

/-- **A property of every value of the program**, as a check. -/
def allValuesB (P : ℕ → Bool) : Bool := (List.range ir.values.length).all P

/-- **The pad space of value `v` contains the naturals by a listed node**, as a check: the whole
field, or a node of `L` in the value's field. -/
def padNatB (L : List (ℕ × String)) (v : ℕ) : Bool :=
  match (ir.value v).padSpace with
  | .full => true
  | .node S => L.contains (ir.valueField v, S)

/-- **A node-typed value that is not late reads no late value** (`CompletionFacts.typedNoLate`), as
a check at value `v`. -/
def typedNoLateB (v : ℕ) : Bool :=
  !((ir.value v).typeSource == .node) || decide (ir.IsLate v) || ir.noLateReadB v

end Values

theorem of_allValuesB {P : ℕ → Bool} (h : ir.allValuesB P = true) {v : ℕ}
    (hv : v < ir.values.length) : P v = true :=
  List.all_eq_true.1 h v (List.mem_range.2 hv)

theorem of_allPredsB {P : ℕ → Bool} (h : ir.allPredsB P = true) {q : ℕ}
    (hq : q < ir.predicates.length) : P q = true :=
  List.all_eq_true.1 h q (List.mem_range.2 hq)

theorem noGenRead_of_B (hwf : ir.WellFormed) {w : ℕ} (h : ir.noGenReadB w = true) :
    ir.NoGenRead w := by
  refine ⟨fun u hu hlt hl => ?_, fun m hm => ?_⟩
  · have := List.all_eq_true.1 h _ ((mem_readsT hwf w _).1 hu)
    simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq,
      not_and] at this
    rcases this with h1 | h1
    · exact absurd hl (h1 hlt)
    · exact h1
  · have := List.all_eq_true.1 h _ ((mem_readsT hwf w _).1 hm)
    simp at this

theorem noGenPred_of_B (hwf : ir.WellFormed) {b : PredBody}
    (hr : ir.BodyRefsOk b) (h : ir.noGenPredB b = true) :
    ir.NoGenPred b := fun w hw =>
  noGenRead_of_B hwf (List.all_eq_true.1 h w ((mem_predNodesM hwf.refsOrdered hr w).2 hw))

theorem typedNoLate_of_B (hwf : ir.WellFormed) (h : ir.allValuesB ir.typedNoLateB = true) :
    ∀ v < ir.values.length, (ir.value v).typeSource = .node → ¬ ir.IsLate v → ir.NoLateRead v := by
  intro v hv hts hl
  have hB := of_allValuesB h hv
  unfold typedNoLateB at hB
  simp only [hts, beq_self_eq_true, Bool.not_true, Bool.false_or, hl, decide_false] at hB
  exact noLateRead_of_B hwf hB

/-- **The first index satisfying `p` is the only one** where exactly one entry satisfies it. -/
theorem _root_.List.findFinIdx?_eq_some_of_countP_eq_one {α : Type} {l : List α}
    {p : α → Bool} (h : l.countP p = 1) {r : Fin l.length} (hr : p l[r] = true) :
    l.findFinIdx? p = some r := by
  rw [List.findFinIdx?_eq_some_iff]
  refine ⟨hr, fun j hj hpj => ?_⟩
  rw [← List.take_append_drop (r : ℕ) l, List.countP_append] at h
  have h1 : 0 < (l.take r).countP p := List.countP_pos_iff.2
    ⟨l[j], List.mem_iff_getElem.2 ⟨j, by simp only [List.length_take]; omega, by simp⟩, hpj⟩
  have h2 : 0 < (l.drop r).countP p := List.countP_pos_iff.2
    ⟨l[r], List.mem_iff_getElem.2 ⟨0, by simp only [List.length_drop]; omega, by simp⟩, hr⟩
  omega

/-- **Some index satisfies `p`** where exactly one entry does. -/
theorem _root_.List.isSome_findFinIdx?_of_countP_eq_one {α : Type} {l : List α}
    {p : α → Bool} (h : l.countP p = 1) : (l.findFinIdx? p).isSome := by
  rw [List.isSome_findFinIdx?, List.any_eq_true]
  obtain ⟨x, hx, hp⟩ := List.countP_pos_iff.1 (show 0 < l.countP p by omega)
  exact ⟨x, hx, hp⟩

/-- **A range message follows `u`** where exactly one does (`rangeAfterOneB`). -/
theorem rangeAfter_isSome_of_oneB {u : ℕ} (h : ir.rangeAfterOneB u = true) :
    (ir.rangeAfter u).isSome :=
  List.isSome_findFinIdx?_of_countP_eq_one (by simpa [rangeAfterOneB] using h)

/-- **The range message after `u` is the only one**: where exactly one range message follows `u`
(`rangeAfterOneB`), every range message whose `after` is `u` is `rangeAfter u`. -/
theorem rangeAfter_eq_of_oneB {u : ℕ} (h : ir.rangeAfterOneB u = true)
    {r : Fin ir.rangeMessages.length} (hr : (ir.rangeMessages.get r).after = u) :
    ir.rangeAfter u = some r :=
  List.findFinIdx?_eq_some_of_countP_eq_one (by simpa [rangeAfterOneB] using h)
    (by simpa [List.get_eq_getElem] using hr)

variable (ir) in
/-- **Every two-pad copy has its range message**: for every value `padCopy u .modularBits`,
exactly one range message follows `u` (`rangeAfterOneB`), so `rangeAfter u` names it
(`rangeAfter_isSome_of_oneB`, `rangeAfter_eq_of_oneB`). A property of the program. -/
def ModularCopiesRanged : Prop :=
  ∀ v < ir.values.length, ∀ u, (ir.value v).kind = .padCopy u .modularBits →
    ir.rangeAfterOneB u = true

theorem modularCopiesRanged_of_B (h : ir.allValuesB ir.modularCopyB = true) :
    ir.ModularCopiesRanged := by
  intro v hv u hk
  have hB := of_allValuesB h hv
  simpa [modularCopyB, hk] using hB

/-- **The range message after a checked modular tail's tag is its quotient message**, where every
two-pad copy has its range message (`ModularCopiesRanged`, from the completeness check): the
cells are the copy `padCopy tag .modularBits`, so exactly one range message follows the tag. -/
theorem ModularTailOk.rangeAfter_quotient {pid : ℕ} {c : CrossPred} {t : ModularTail}
    (hm : ir.ModularCopiesRanged) (h : ir.ModularTailOk pid c t) :
    (ir.rangeAfter c.mac.tag).map Fin.val = some t.quotient := by
  have hone := hm t.cells h.cells c.mac.tag h.cellsKind
  rw [rangeAfter_eq_of_oneB hone (r := ⟨t.quotient, h.quotientLt⟩)
    (by simpa [rangeMessage, List.getElem?_eq_getElem h.quotientLt] using h.after)]
  rfl

variable (ir) in
/-- **Every range message is the quotient message of exactly one modular tail**: for every range
message `r` of the program, exactly one modular site (`modularSites`) has `r` as its tail's
message. A property of the program; vacuous without range messages (`rangeTails_of_nil`). -/
def RangeTails : Prop :=
  ∀ r < ir.rangeMessages.length, (ir.modularSites.filter fun s => s.tail.quotient = r).length = 1

/-- **The test on a site's message as a `Bool` is the decided equality.** -/
theorem modularSite_quotient_beq (r : ℕ) :
    (fun s : ModularSite => s.tail.quotient == r) = fun s => decide (s.tail.quotient = r) := by
  funext s
  by_cases h : s.tail.quotient = r <;> simp [h]

/-- **`rangeTailsB` decides `RangeTails`.** -/
theorem rangeTails_of_B (h : ir.rangeTailsB = true) : ir.RangeTails := by
  intro r hr
  have := List.all_eq_true.1 h r (List.mem_range.2 hr)
  rw [beq_iff_eq, List.countP_eq_length_filter, modularSite_quotient_beq] at this
  exact this

/-- **A program without range messages passes `rangeTailsB`.** -/
theorem rangeTailsB_of_nil (h0 : ir.rangeMessages = []) : ir.rangeTailsB = true := by
  simp [rangeTailsB, h0]

/-- **The modular sites are the program's cross-field `equal`s with a modular tail**: a site's
predicate is one of the program, is a cross-field `equal` on the site's operands realized by the
site's realization, and that realization's tail is the site's. -/
theorem mem_modularSites {s : ModularSite} (hs : s ∈ ir.modularSites) :
    s.pid < ir.predicates.length ∧
      (∃ k, (ir.predicate s.pid).body = .cross ⟨s.dx, s.x, s.dy, s.y, k, .mac s.real⟩) ∧
      s.real.tail = .modular s.tail := by
  obtain ⟨p, hp, hsome⟩ := List.mem_filterMap.1 hs
  unfold modularSiteOf? at hsome
  split at hsome
  · rename_i c hb
    split at hsome
    · rename_i t ht
      cases hsome
      exact ⟨List.mem_range.1 hp,
        ⟨c.kind, by rw [hb, ← CrossPred.real_eq_mac_of_tail_modular ht]⟩, ht⟩
    all_goals cases hsome
  all_goals cases hsome

/-- **The site `rangeSite? r` names** is a modular site whose tail's message is `r`. -/
theorem mem_of_rangeSite? {r : ℕ} {s : ir.RangeSite r} (hs : ir.rangeSite? r = some s) :
    s.site ∈ ir.modularSites ∧ s.site.tail.quotient = r := by
  unfold rangeSite? at hs
  split at hs
  · rename_i s' hf
    split at hs
    · cases hs
      exact ⟨List.mem_of_find?_eq_some hf, by simpa using List.find?_some hf⟩
    · cases hs
  · cases hs

/-- **The modular site of a range message is unique** (`RangeTails`): every site whose tail's
message is `r` and whose width is the message's size is the one `rangeSite? r` names. -/
theorem rangeSite?_eq_some (h : ir.RangeTails) {r : ℕ} (hr : r < ir.rangeMessages.length)
    {s : ModularSite} (hs : s ∈ ir.modularSites) (hm : s.tail.quotient = r)
    (hw : (ir.rangeMessage r).size = s.real.width) :
    ir.rangeSite? r = some ⟨s, hw⟩ := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (h r hr)
  have hfa : ∀ s' ∈ ir.modularSites, s'.tail.quotient = r → s' = a := fun s' hs' hm' => by
    have : s' ∈ ir.modularSites.filter fun s => decide (s.tail.quotient = r) :=
      List.mem_filter.2 ⟨hs', decide_eq_true hm'⟩
    rwa [ha, List.mem_singleton] at this
  have hsome : (ir.modularSites.find? fun s => s.tail.quotient == r).isSome :=
    List.find?_isSome.2 ⟨s, hs, by simpa using hm⟩
  obtain ⟨s', hs'⟩ := Option.isSome_iff_exists.1 hsome
  have hs'm := List.mem_of_find?_eq_some hs'
  have hs'r : s'.tail.quotient = r := by simpa using List.find?_some hs'
  have he : s' = s := (hfa s' hs'm hs'r).trans (hfa s hs hm).symm
  subst he
  unfold rangeSite?
  rw [hs']
  simp only [hw, dite_true]

/-- **Every range message has its modular site** where every range message is exactly one
tail's (`RangeTails`) and its size is the width of every site naming it (the record check,
`ModularTailOk.quotientSize`): the `none` case of `rangeSite?` does not occur. -/
theorem rangeSite?_isSome (h : ir.RangeTails) {r : ℕ} (hr : r < ir.rangeMessages.length)
    (hw : ∀ s ∈ ir.modularSites, s.tail.quotient = r → (ir.rangeMessage r).size = s.real.width) :
    (ir.rangeSite? r).isSome := by
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.1 (h r hr)
  have : a ∈ ir.modularSites.filter fun s => decide (s.tail.quotient = r) := by
    rw [ha]; exact List.mem_singleton_self a
  simp only [List.mem_filter, decide_eq_true_eq] at this
  rw [rangeSite?_eq_some h hr this.1 this.2 (hw a this.1 this.2)]
  rfl

theorem blinds_of_B (h : ir.allPredsB ir.blindsB = true) : ir.BlindsArePadCopies := by
  intro p hp dx x dy y k real hb b hbm
  obtain ⟨q, hq, rfl⟩ := exists_index_of_mem hp
  have hB := of_allPredsB h hq
  unfold blindsB at hB
  rw [predicateT_eq, hb] at hB
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at hB
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩ := hB b hbm
  exact ⟨kind_of_isPadCopyB h1, h2, fun i hi => (ir.mem_cellKeys_val).2 ⟨h3, h4, by omega⟩, h6,
    (ir.mem_cellKeys_pad).2 ⟨h7, h8, h9, h10⟩⟩

/-! ## The value facts -/

section Honest

variable (ir)

/-- **No source value is a pad copy** (`CommittedFacts.srcNoPadCopy`), as a check at value `u`. -/
def srcNoPadCopyB (u : ℕ) : Bool := !decide (ir.IsSourceValue u) || !(ir.value u).kind.isPadCopy

/-- **No source value is a message** (`SrcNoMessage`), as a check at value `v`. -/
def srcNoMessageB (v : ℕ) : Bool := !decide (ir.IsSourceValue v) || !(ir.value v).kind.isMessage

/-- **A source late value's pad space contains its type** (`CommittedFacts.srcLatePads`), as a check
at value `v`. -/
def srcLatePadB (v : ℕ) : Bool :=
  !decide (ir.IsSourceValue v) || !decide (ir.IsLate v) || ir.latePadTypeB v

/-- **A committed cell is at a node of its source value's type, a node of `L`, or is a node-less
value typed by a link** (`X_A`, `linkTypedB`) (`CommittedFacts.cellNodes`,
`CommittedFacts.oneMem`), as a check at value `v`. -/
def cellB (L : List (ℕ × String)) (v : ℕ) : Bool :=
  !ir.isCellValue (ir.value v).domain v || (ir.cellNodeB v && ir.cellNodeInB L v) ||
    ((ir.value v).node.isNone && ir.linkTypedB v)

/-- **A program without link sites types no value by a link.** -/
theorem linkTypedB_eq_false (hl : ∀ q, ir.linkSiteOf? q = none) (v : ℕ) :
    ir.linkTypedB v = false := by
  unfold linkTypedB linkTypeB
  split <;> simp [hl]

/-- A checked committed cell of a program without link sites lies at one of the listed nodes. -/
theorem cellNodeInB_of_cellB {L : List (ℕ × String)} {v : ℕ}
    (h : ir.cellB L v = true) (hc : ir.isCellValue (ir.value v).domain v = true)
    (hl : ∀ q, ir.linkSiteOf? q = none) :
    ir.cellNodeInB L v = true := by
  simp only [cellB, hc, Bool.not_true, Bool.false_or, ir.linkTypedB_eq_false hl,
    Bool.and_false, Bool.or_false, Bool.and_eq_true] at h
  exact h.2

/-- **A node-typed value that is no source value and no late value is a committed cell or a
two-pad copy (`modularCellsB`) whose type contains the naturals by a node of `L`, or a committed
key pad or canonical-bits copy of one** (`keyPadCellB`) (`CommittedFacts.realTypes`), as a check at
value `v`. -/
def realTypeB (L : List (ℕ × String)) (v : ℕ) : Bool :=
  !((ir.value v).typeSource == .node) || decide (ir.IsLate v) || decide (ir.IsSourceValue v) ||
    ((ir.privCellB v || ir.modularCellsB v) && ir.natTypedInB L v) || ir.keyPadCellB v

end Honest

variable {Inp : Type} {relH : Set (ir.Valuation I × Inp)}

end

end GordieHowe.RealizedProgram
