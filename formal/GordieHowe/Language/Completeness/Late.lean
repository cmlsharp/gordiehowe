-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Completeness.Env
public import GordieHoweNative.Language.Completeness.Late

@[expose] public section

/-!
# GordieHowe: completeness certificates, the late generators' reads

What the late generators of a completeness certificate read, with the generators read off the
certificate (`Gens.at`): a generator reads only its inputs (`genSrcOf_congr_inputs`); the honest late
values respect the exported reads where every generated value reads only its exported reads
(`respectsReads_genLateOf`, checked by `genReadsCoveredCB`); and a late histogram counts its
group's needles at the honest environment, alone (`histogramsCount_lateC`) or beside a static
histogram (`histogramsCount_mixedC`).

The definitions are in `GordieHoweNative/Language/Completeness/Late.lean`
(the compiled library `GordieHoweNative`); this module has their lemmas.
-/

namespace GordieHowe.RealizedProgram

open Export ProofSystem.PhaseLayout IOP

section

variable {ir : RealizedProgram} {I : Interp}

/-- **A generator reads only its inputs** (`genInputsOf`). -/
theorem genSrcOf_congr_inputs {G : Gens} {e e' : ir.Env I} {v : ℕ}
    (hr : ∀ w ∈ (ir.genInputsOf G v).1, ir.reader e w = ir.reader e' w)
    (hc : ∀ j ∈ (ir.genInputsOf G v).2, e.chal j = e'.chal j)
    (hp : ∀ u ∈ ir.genPadsOf G v, e.asg.pad u = e'.asg.pad u) :
    ir.genSrcOf G e v = ir.genSrcOf G e' v := by
  have hcons : ∀ (u : MacUnits), (∀ w ∈ u.weights :: ir.exprNodes u.operand,
      ir.reader e w = ir.reader e' w) →
      ir.reader e u.weights = ir.reader e' u.weights ∧
        ∀ w ∈ ir.exprNodes u.operand, ir.reader e w = ir.reader e' w := fun u h =>
    ⟨h _ (List.mem_cons_self ..), fun w hw => h w (List.mem_cons_of_mem _ hw)⟩
  funext i
  unfold genInputsOf at hr hc
  unfold genPadsOf at hp
  unfold genSrcOf
  cases hg : G.at v <;> simp only [hg] at hr hc hp ⊢
  case tag p =>
    cases hb : (ir.predicate p).body <;> simp only [hb] at hr hc ⊢
    rename_i c
    obtain ⟨dx, x, dy, y, k, real | real⟩ := c
    -- a link generates no tag
    swap
    · simp only at hr hc ⊢
    simp only at hr hc ⊢
    have hκ : macKeyCoords e real = macKeyCoords e' real := by
      unfold macKeyCoords
      rw [hc _ (List.mem_singleton_self _)]
    rw [tagGen_congr (rd' := ir.reader e') hr, macKeyVec, macKeyVec, hκ]
  case carry p =>
    cases hs : ir.modularSiteOf? p <;> simp only [hs] at hr hc hp ⊢
    rename_i s
    rw [modularCarryNat_congr (fun w hw => hr w (by simp [hw])) (fun w hw => hr w (by simp [hw]))
      (hr _ (by simp)) (hc _ (List.mem_singleton_self _)) (hp _ (List.mem_singleton_self _))]
  case acc p =>
    cases hb : (ir.predicate p).body <;> simp only [hb] at hr hc ⊢
    rename_i L _ real
    cases hg : real.grouped <;> cases hu : macUnits? L <;> simp only [hg, hu] at hr hc ⊢
    rename_i u
    obtain ⟨h4, h5⟩ := hcons u hr
    rw [accNat_congr h4 h5]
  case quotDigit p =>
    cases hb : (ir.predicate p).body <;> simp only [hb] at hr hc ⊢
    rename_i L _ real
    cases hg : real.grouped <;> cases hu : macUnits? L <;> simp only [hg, hu] at hr hc ⊢
    rename_i u
    obtain ⟨h4, h5⟩ := hcons u hr
    rw [digitNat_congr h4 h5]
  case digitsAcc p =>
    cases hb : (ir.predicate p).body <;> simp only [hb] at hr hc ⊢
    simp only [digitsAccNat, evalIntWith_congr hr]
  case lowDigit p j =>
    cases hb : (ir.predicate p).body <;> simp only [hb] at hr hc ⊢
    simp only [lowDigitNat, digitsAccNat, evalIntWith_congr hr]

variable (ir) in
/-- **What the generator of value `v` reads is listed in `rs`** (`genInputsOf`, `genPadsOf`): its
challenges, what its values read at the source environment (`SrcCovered`), and its pads. -/
def GenCoveredC (G : Gens) (rs : List Read) (v : ℕ) : Prop :=
  (∀ j ∈ (ir.genInputsOf G v).2, Read.chal j ∈ rs) ∧
    (∀ w ∈ (ir.genInputsOf G v).1, ir.SrcCovered rs w) ∧
    ∀ u ∈ ir.genPadsOf G v, Read.pad u ∈ rs

variable (ir) in
/-- **What the late histogram `v` reads is listed in `rs`**: what its needles read at the source
environment, and what the generators of the late values they read read. -/
def HistCoveredC (G : Gens) (rs : List Read) (v : ℕ) : Prop :=
  match G.at v with
  | .lateHist t g => ∀ m ∈ ir.members t g, ∀ w ∈ ir.exprNodes (ir.needleExpr m.pred m.needle),
      ir.SrcCovered rs w ∧ ∀ u, Read.late u ∈ ir.nodeReads ir.fuel w → ir.GenCoveredC G rs u
  | _ => True

variable (ir) in
/-- **Every generated late value reads only its exported reads** (`Value.reads`). -/
def GenReadsCoveredC (G : Gens) : Prop :=
  ∀ l : ir.Late, ir.GenCoveredC G (ir.value l.1).reads l.1 ∧
    ir.HistCoveredC G (ir.value l.1).reads l.1

variable (ir) in
/-- **Every range message's honest value reads only its exported reads**: at a range message with
a modular site (`rangeSite?`), its reads list the site's key and the tag's pad, and what the site's
operands read at the source environment (`SrcCovered`). -/
def RangeCoveredC : Prop :=
  ∀ r < ir.rangeMessages.length, ∀ s : ir.RangeSite r, ir.rangeSite? r = some s →
    Read.chal s.site.real.key ∈ (ir.rangeMessage r).reads ∧
      (∀ w ∈ ir.exprNodes s.site.x ++ ir.exprNodes s.site.y,
        ir.SrcCovered (ir.rangeMessage r).reads w) ∧
      Read.pad s.site.real.tag ∈ (ir.rangeMessage r).reads

/-- **Every pad a covered generator reads is allowed by the pad order**: under the generator
coverage of late value `l` at its exported reads (`GenCoveredC`) and the pad order
(`PadOrderValid`), every pad the generator reads (`genPadsOf`) is the pad of a pad-realized late
value of a strictly earlier message. -/
theorem genPads_padsBefore (hpo : ir.PadOrderValid) {G : Gens} {l : ir.Late}
    (hc : ir.GenCoveredC G (ir.value l.1).reads l.1) {u : ℕ} (hu : u ∈ ir.genPadsOf G l.1) :
    u < ir.values.length ∧ ir.IsLate u ∧ ir.isPadRealized u = true ∧ ir.MsgBeforeId u l.1 :=
  (hpo.1 l.1 l.1.2 l.2.1).1 u (List.mem_filterMap.2 ⟨.pad u, hc.2.2 u hu, rfl⟩)

/-- **The pad a range message's honest value reads is allowed by the pad order**: under the range
coverage (`RangeCoveredC`) and the pad order (`PadOrderValid`), at a range message `r` with a
modular site `s`, the tag's pad is the pad of a pad-realized late value sent before `r`, and `r`
reads no range pad. -/
theorem rangePads_before (hpo : ir.PadOrderValid) (hrc : ir.RangeCoveredC)
    {r : Fin ir.rangeMessages.length} {s : ir.RangeSite r} (hs : ir.rangeSite? r = some s) :
    (s.site.real.tag < ir.values.length ∧ ir.IsLate s.site.real.tag ∧
      ir.isPadRealized s.site.real.tag = true ∧ ir.RangeMsgBeforeId s.site.real.tag r) ∧
      Read.rangePads (ir.rangeMessages.get r).reads = [] := by
  have hpad := (hrc r r.2 s hs).2.2
  rw [rangeMessage_get] at hpad
  exact ⟨(hpo.2 r).1 _ (List.mem_filterMap.2 ⟨.pad _, hpad, rfl⟩), (hpo.2 r).2⟩

/-- **A generator reads only what `GenCoveredC` lists**, at the source environment with two choices
of the source program's late values agreeing where `rs` lists their challenges. -/
theorem genSrcOf_congr {G : Gens} (hb : ir.BoundNoCopy) (x val : ir.Valuation I) {rs : List Read}
    {c c' : ∀ k, (ir.layout I).Ch k} {π π' : (ir.layout I).Pads}
    (hc : ∀ j, Read.chal j ∈ rs → ir.chalRead I c j = ir.chalRead I c' j)
    (hp : ∀ u : ir.Late, Read.pad u.1 ∈ rs → π u = π' u)
    (hq : ∀ r : ir.RangeMsg, Read.rangePad r.1.1 ∈ rs → π (Sum.inr r) = π' (Sum.inr r))
    {L L' : ir.Valuation I}
    (hL : ir.SrcLateAgree rs L L') {v : ℕ} (hv : ir.GenCoveredC G rs v) :
    ir.genSrcOf G (ir.srcEnvL I x val L c π) v = ir.genSrcOf G (ir.srcEnvL I x val L' c' π') v :=
  genSrcOf_congr_inputs
    (fun w hw => reader_srcLate_covered hb x val hc hp hq _ _ (hv.2.1 w hw) fun _ hu =>
      srcLateOf_congr_covered hL (hv.2.1 w hw) hu)
    (fun j hj => hc j (hv.1 j hj))
    fun u hu => honestAsg_pad_congr val (padsOf_congr_of_mem hp (hv.2.2 u hu))

/-- **The late histograms' environment agrees at a late value** whose source late values agree
and whose generator reads only what `GenCoveredC` lists. -/
theorem histEnvOf_late_congr {G : Gens} (hb : ir.BoundNoCopy) (x val : ir.Valuation I)
    {rs : List Read} {c c' : ∀ k, (ir.layout I).Ch k} {π π' : (ir.layout I).Pads}
    (hc : ∀ j, Read.chal j ∈ rs → ir.chalRead I c j = ir.chalRead I c' j)
    (hp : ∀ u : ir.Late, Read.pad u.1 ∈ rs → π u = π' u)
    (hq : ∀ r : ir.RangeMsg, Read.rangePad r.1.1 ∈ rs → π (Sum.inr r) = π' (Sum.inr r))
    {L L' : ir.Valuation I}
    (hL : ir.SrcLateAgree rs L L') {u : ℕ} (hs : ir.srcLateOf I L u = ir.srcLateOf I L' u)
    (hg : ir.GenCoveredC G rs u) :
    (ir.histEnvOf G (ir.srcEnvL I x val L c π)).late u =
      (ir.histEnvOf G (ir.srcEnvL I x val L' c' π')).late u := by
  funext k
  show (if k < (ir.value u).size then
      (if ir.IsSourceValue u then ir.srcLateOf I L u k
        else ir.genSrcOf G (ir.srcEnvL I x val L c π) u k)
      else 0) =
    (if k < (ir.value u).size then
      (if ir.IsSourceValue u then ir.srcLateOf I L' u k
        else ir.genSrcOf G (ir.srcEnvL I x val L' c' π') u k)
      else 0)
  rw [hs, genSrcOf_congr hb x val hc hp hq hL hg]

/-- **A generated value reads only what `GenCoveredC` and `HistCoveredC` list.** -/
theorem genValOf_congr {G : Gens} (hb : ir.BoundNoCopy) (x val : ir.Valuation I) {rs : List Read}
    {c c' : ∀ k, (ir.layout I).Ch k} {π π' : (ir.layout I).Pads}
    (hc : ∀ j, Read.chal j ∈ rs → ir.chalRead I c j = ir.chalRead I c' j)
    (hp : ∀ u : ir.Late, Read.pad u.1 ∈ rs → π u = π' u)
    (hq : ∀ r : ir.RangeMsg, Read.rangePad r.1.1 ∈ rs → π (Sum.inr r) = π' (Sum.inr r))
    {L L' : ir.Valuation I}
    (hL : ir.SrcLateAgree rs L L') {v : ℕ} (hv : ir.GenCoveredC G rs v)
    (hh : ir.HistCoveredC G rs v) :
    ir.genValOf G (ir.srcEnvL I x val L c π) v = ir.genValOf G (ir.srcEnvL I x val L' c' π') v := by
  funext i
  unfold genValOf
  split
  · unfold HistCoveredC at hh
    cases ho : G.at v <;> simp only [ho] at hh ⊢
    case lateHist t g =>
      rw [histNat_congr (rd := ir.reader (ir.histEnvOf G (ir.srcEnvL I x val L c π)))
        (rd' := ir.reader (ir.histEnvOf G (ir.srcEnvL I x val L' c' π'))) fun m hm w hw =>
        reader_srcLate_covered hb x val hc hp hq (ir.histEnvOf G (ir.srcEnvL I x val L c π)).late
          (ir.histEnvOf G (ir.srcEnvL I x val L' c' π')).late (hh m hm w hw).1
          fun u hu => histEnvOf_late_congr hb x val hc hp hq hL
            (srcLateOf_congr_covered hL (hh m hm w hw).1 hu) ((hh m hm w hw).2 u hu)]
    all_goals rw [genSrcOf_congr hb x val hc hp hq hL hv]
  · rfl

/-- **The honest late values of a certificate respect the exported reads** (`RespectsReads`), when
every generated value reads only its exported reads (`GenReadsCoveredC`). -/
theorem respectsReads_genLateOf {Inp : Type} {G : Gens} (hG : ir.CGenFacts I G)
    (hb : ir.BoundNoCopy) (hcov : ir.GenReadsCoveredC G) (hrc : ir.RangeCoveredC)
    (stmtOf val : Inp → ir.Valuation I) (SL : ir.SrcLate I Inp) (y : Inp) :
    ir.RespectsReads (ir.genLateOf I hG stmtOf val SL y) := by
  intro l c c' π π' hc hp hq
  rcases l with l | r
  swap
  · have hrs : Label.reads ir (Sum.inr r) = (ir.rangeMessage r.1.1).reads := by
      simp only [Label.reads, rangeMsg, rangeMessage_get]
    rw [hrs] at hc hp hq
    have hL : ir.SrcLateAgree (ir.rangeMessage r.1.1).reads (SL.late y c) (SL.late y c') :=
      fun u hsu hlu hu => SL.respects y u hsu hlu c c' fun j hj => hc j (hu j hj)
    simp only [genLateOf]
    cases hs : ir.rangeSite? r.1.1 with
    | none => rfl
    | some s =>
      obtain ⟨hk, hw, hpt⟩ := hrc r.1.1 r.1.2 s hs
      have hrd : ∀ w ∈ ir.exprNodes s.site.x ++ ir.exprNodes s.site.y,
          ir.reader (ir.srcEnvL I (stmtOf y) (val y) (SL.late y c) c π) w =
            ir.reader (ir.srcEnvL I (stmtOf y) (val y) (SL.late y c') c' π') w := fun w hw' =>
        reader_srcLate_covered hb (stmtOf y) (val y) hc hp hq _ _ (hw w hw') fun _ hu =>
          srcLateOf_congr_covered hL (hw w hw') hu
      have hq' := modularQuotientNat_congr (fun w h => hrd w (List.mem_append_left _ h))
        (fun w h => hrd w (List.mem_append_right _ h)) (hc _ hk)
        (honestAsg_pad_congr (val y) (padsOf_congr_of_mem hp hpt))
      funext i
      exact Fin.ext (by simp only [hq'])
  funext i
  apply Subtype.ext
  by_cases hs : ir.IsSourceValue l.1
  · simp only [genLateOf, Late.toLabel, dif_pos hs]
    rw [SL.respects y l.1 hs l.2 c c' hc]
  · simp only [genLateOf, Late.toLabel, dif_neg hs]
    rw [genValOf_congr hb (stmtOf y) (val y) hc hp hq
      (fun u hsu hlu hu => SL.respects y u hsu hlu c c' fun j hj => hc j (hu j hj))
      (hcov l).1 (hcov l).2]

variable (ir) in
/-- **`genCoveredCB` at the program.** -/
theorem genCoveredCB_eq (G : Gens) (MT : NatTrie ℕ) (rs : List Read) (v : ℕ) :
    ir.genCoveredCB G MT rs v = ((ir.genInputsOf G v).2.all (fun j => rs.contains (.chal j)) &&
      (ir.genInputsOf G v).1.all (ir.srcCoveredB MT rs) &&
      (ir.genPadsOf G v).all (fun u => rs.contains (.pad u))) :=
  rfl

/-- **`GenCoveredC` holds where its check does.** -/
theorem genCoveredC_of_B (hwf : ir.WellFormed) {MT : NatTrie ℕ} (hMT : ir.MessagesCovered MT)
    {G : Gens} {rs : List Read} {v : ℕ}
    (h : ir.genCoveredCB G MT rs v = true) : ir.GenCoveredC G rs v := by
  rw [genCoveredCB_eq] at h
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h
  exact ⟨h.1.1, fun w hw => srcCovered_of_B hwf hMT (h.1.2 w hw), h.2⟩

variable (ir) in
/-- **`HistCoveredC`, through the reads tables.** -/
def histCoveredCB (G : Gens) (MT : NatTrie ℕ) (rs : List Read) (v : ℕ) : Bool :=
  match G.at v with
  | .lateHist t g => (ir.members t g).all fun m =>
      (ir.exprNodes (ir.needleExpr m.pred m.needle)).all fun w =>
        ir.srcCoveredB MT rs w && (ir.readsT.getD w []).all fun r =>
          match r with
          | .late u => ir.genCoveredCB G MT rs u
          | _ => true
  | _ => true

/-- **`HistCoveredC` holds where its check does.** -/
theorem histCoveredC_of_B (hwf : ir.WellFormed) {MT : NatTrie ℕ} (hMT : ir.MessagesCovered MT)
    {G : Gens} {rs : List Read} {v : ℕ}
    (h : ir.histCoveredCB G MT rs v = true) : ir.HistCoveredC G rs v := by
  unfold histCoveredCB at h
  unfold HistCoveredC
  split
  · rename_i t g htg
    simp only [htg, List.all_eq_true, Bool.and_eq_true] at h
    intro m hm w hw
    obtain ⟨h1, h2⟩ := h m hm w hw
    exact ⟨srcCovered_of_B hwf hMT h1, fun u hu =>
      genCoveredC_of_B hwf hMT (by simpa using h2 _ ((mem_readsT hwf w _).1 hu))⟩
  · trivial

variable (ir) in
/-- **`GenReadsCoveredC`, through the reads tables.** -/
def genReadsCoveredCB (G : Gens) (MT : NatTrie ℕ) : Bool :=
  (List.range ir.values.length).all fun v =>
    !decide (ir.IsLate v) ||
      (ir.genCoveredCB G MT (ir.value v).reads v && ir.histCoveredCB G MT (ir.value v).reads v)

/-- **`GenReadsCoveredC` holds where its check does.** -/
theorem genReadsCoveredC_of_B (hwf : ir.WellFormed) {MT : NatTrie ℕ} (hMT : ir.MessagesCovered MT)
    {G : Gens} (h : ir.genReadsCoveredCB G MT = true) : ir.GenReadsCoveredC G := by
  intro l
  have := List.all_eq_true.1 h l.1 (List.mem_range.2 l.1.2)
  have hl : ir.IsLate l.1 := l.2
  simp only [hl, decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true] at this
  exact ⟨genCoveredC_of_B hwf hMT this.1, histCoveredC_of_B hwf hMT this.2⟩

variable (ir) in
/-- **`rangeCoveredCB` at the program.** -/
theorem rangeCoveredCB_eq (MT : NatTrie ℕ) :
    ir.rangeCoveredCB MT = (List.range ir.rangeMessages.length).all fun r =>
      match ir.rangeSite? r with
      | some s =>
        (ir.rangeMessage r).reads.contains (.chal s.site.real.key) &&
          (ir.exprNodes s.site.x ++ ir.exprNodes s.site.y).all
            (ir.srcCoveredB MT (ir.rangeMessage r).reads) &&
          (ir.rangeMessage r).reads.contains (.pad s.site.real.tag)
      | none => true :=
  rfl

/-- **`RangeCoveredC` holds where its check does.** -/
theorem rangeCoveredC_of_B (hwf : ir.WellFormed) {MT : NatTrie ℕ} (hMT : ir.MessagesCovered MT)
    (h : ir.rangeCoveredCB MT = true) : ir.RangeCoveredC := by
  intro r hr s hs
  rw [rangeCoveredCB_eq] at h
  have := List.all_eq_true.1 h r (List.mem_range.2 hr)
  rw [hs] at this
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at this
  exact ⟨this.1.1, fun w hw => srcCovered_of_B hwf hMT (this.1.2 w hw), this.2⟩

/-- **A program without range messages passes `rangeCoveredCB`.** -/
theorem rangeCoveredCB_of_nil (h0 : ir.rangeMessages = []) (MT : NatTrie ℕ) :
    ir.rangeCoveredCB MT = true := by
  simp [rangeCoveredCB_eq, h0]

section HonestEnv

variable {Inp : Type} {G : Gens} (hG : ir.CGenFacts I G) (stmtOf val : Inp → ir.Valuation I)
  (SL : ir.SrcLate I Inp) (y : Inp) (c : ∀ k, (ir.layout I).Ch k) (π : (ir.layout I).Pads)

set_option hygiene false in
/-- The honest environment of the honest inputs `y`. -/
local notation "HE" => ir.honestEnv I (stmtOf y) (val y) (ir.genLateOf I hG stmtOf val SL y) c π

/-- **The honest environment reads like the histograms' environment** at a value whose late reads
are late values of the program that are no late histogram: the source program's late values alike,
the generated ones as `genSrcOf`. -/
theorem reader_honestEnvC_histEnvOf {v : ℕ}
    (hv : ∀ u, Read.late u ∈ ir.nodeReads ir.fuel v →
      (u < ir.values.length ∧ ir.IsLate u) ∧ ∀ t' g', G.at u ≠ .lateHist t' g')
    (hr : ∀ m, Read.range m ∉ ir.nodeReads ir.fuel v) :
    ir.reader HE v =
      ir.reader (ir.histEnvOf G (ir.srcEnvL I (stmtOf y) (val y) (SL.late y c) c π)) v := by
  refine reader_eq_of_late (e := HE)
    (e' := ir.histEnvOf G (ir.srcEnvL I (stmtOf y) (val y) (SL.late y c) c π)) rfl rfl rfl
    (fun m hm => absurd hm (hr m)) fun u hu => ?_
  obtain ⟨hl, hh⟩ := hv u hu
  by_cases hs : ir.IsSourceValue u
  · rw [honestEnvC_late_eq_src hG stmtOf val SL y c π _ hl.1 hl.2 hs]
    funext i
    simp only [histEnvOf, hs, ite_true, srcEnvL, srcLateOf, hl.2, true_and]
    split_ifs <;> rfl
  · rw [honestEnvC_late_eq hG stmtOf val SL y c π _ hl.1 hl.2 hs]
    funext i
    simp only [genValOf, histEnvOf, hs, ite_false]

/-- **A late histogram counts its group's needles at the honest values**: for group `g` of table
`t` with a late histogram `v` (its generator `G.at v = .lateHist t g`, `v` no source value) and no
static one, the honest late histogram is the histogram of the needles read at the histograms'
environment (`histNat`), which reads the needles like the honest environment (`hneedle`: their late
reads are late values that are no late histogram). -/
theorem histogramsCount_lateC {t g v : ℕ}
    (hlate : (ir.groupOf t g).lateMult = some v) (hstatic : (ir.groupOf t g).staticMult = none)
    (hown : G.at v = .lateHist t g) (hns : ¬ ir.IsSourceValue v) (hv : v < ir.values.length)
    (hvl : ir.IsLate v) (hk : (ir.value v).kind = .late) (hsize : (ir.value v).size = ir.tableSize t)
    (hf : ir.valueField v = ir.chalField (ir.alphaOf t))
    (hneedle : ∀ m ∈ ir.members t g, ∀ w ∈ ir.exprNodes (ir.needleExpr m.pred m.needle),
      ∀ u, Read.late u ∈ ir.nodeReads ir.fuel w →
        (u < ir.values.length ∧ ir.IsLate u) ∧ ∀ t' g', G.at u ≠ .lateHist t' g')
    (hneedleR : ∀ m ∈ ir.members t g, ∀ w ∈ ir.exprNodes (ir.needleExpr m.pred m.needle),
      ∀ r, Read.range r ∉ ir.nodeReads ir.fuel w) :
    Range.combined (ir.staticHist (ir.reader HE) (ir.chalField (ir.alphaOf t)) t g)
        (ir.lateHist (ir.reader HE) (ir.chalField (ir.alphaOf t)) t g) =
      Range.histogram (ir.groupNeedles (ir.reader HE) (ir.chalField (ir.alphaOf t)) t g) := by
  set E := HE
  have hN : ir.groupNeedles (ir.reader E) (ir.chalField (ir.alphaOf t)) t g =
      ir.groupNeedles
        (ir.reader (ir.histEnvOf G (ir.srcEnvL I (stmtOf y) (val y) (SL.late y c) c π)))
        (ir.chalField (ir.alphaOf t)) t g :=
    groupNeedles_congr fun m hm w hw =>
      reader_honestEnvC_histEnvOf hG stmtOf val SL y c π (fun u hu => hneedle m hm w hw u hu)
        (hneedleR m hm w hw)
  funext j
  simp only [Range.combined, staticHist, lateHist, histRead, hstatic, hlate, j.2, dite_eq_left,
    zero_add, Range.histogram]
  rw [hsize, if_pos j.2, reader_of_late E hk, honestEnvC_late_eq hG stmtOf val SL y c π _ hv hvl hns]
  simp only [genValOf, hsize, j.2, if_true, hown, histNat, dite_true, histNeedles, hstatic,
    Option.isSome_none, Bool.false_eq_true, if_false]
  rw [castElt_natCast hf, hN]

/-- **A group with a static and a late histogram counts its needles at the honest values**
(`histogramsCount_mixedC`): the static histogram `s` (a committed
value reading no late value) counts the static members' needles at the source environment
(`hcount`), the late one `v` (its generator `G.at v = .lateHist t g`, `v` no source value; `histNat`)
the late members' needles, all below its size (`hbelow`); the needles below the table's size are
distinct in the field (`hinj`). -/
theorem histogramsCount_mixedC {t g v s : ℕ}
    (hlate : (ir.groupOf t g).lateMult = some v) (hstat : (ir.groupOf t g).staticMult = some s)
    (hown : G.at v = .lateHist t g) (hns : ¬ ir.IsSourceValue v) (hv : v < ir.values.length)
    (hvl : ir.IsLate v) (hsize : (ir.value v).size ≤ ir.tableSize t)
    (hf : ir.valueField v = ir.chalField (ir.alphaOf t))
    (hss : (ir.value s).size = ir.tableSize t) (hsl : ir.NoLateRead s)
    (hstaticNo : ∀ m ∈ ir.members t g, ir.memberReadsLate m = false →
      ∀ w ∈ ir.exprNodes (ir.needleExpr m.pred m.needle), ir.NoLateRead w)
    (hneedle : ∀ m ∈ ir.members t g, ∀ w ∈ ir.exprNodes (ir.needleExpr m.pred m.needle),
      ∀ u, Read.late u ∈ ir.nodeReads ir.fuel w →
        (u < ir.values.length ∧ ir.IsLate u) ∧ ∀ t' g', G.at u ≠ .lateHist t' g')
    (hneedleR : ∀ m ∈ ir.members t g, ∀ w ∈ ir.exprNodes (ir.needleExpr m.pred m.needle),
      ∀ r, Read.range r ∉ ir.nodeReads ir.fuel w)
    (hinj : ∀ a b : ℕ, a < ir.tableSize t → b < ir.tableSize t →
      ((a : ℕ) : (I (ir.chalField (ir.alphaOf t))).K) = (b : ℕ) → a = b)
    (hcount : ∀ j : Fin (ir.tableSize t),
      (castElt (ir.reader (ir.srcEnvL I (stmtOf y) (val y) (SL.late y c) c π) s j) :
        (I (ir.chalField (ir.alphaOf t))).K) =
      (((ir.staticNeedles (ir.reader (ir.srcEnvL I (stmtOf y) (val y) (SL.late y c) c π))
        (ir.chalField (ir.alphaOf t)) t g).count (j : (I (ir.chalField (ir.alphaOf t))).K) : ℕ) :
          (I (ir.chalField (ir.alphaOf t))).K))
    (hbelow : ∀ x ∈ ir.histNeedles (ir.reader (ir.histEnvOf G (ir.srcEnvL I (stmtOf y) (val y)
      (SL.late y c) c π))) (ir.chalField (ir.alphaOf t)) t g, ∃ k < (ir.value v).size,
        x = ((k : ℕ) : (I (ir.chalField (ir.alphaOf t))).K)) :
    Range.combined (ir.staticHist (ir.reader HE) (ir.chalField (ir.alphaOf t)) t g)
        (ir.lateHist (ir.reader HE) (ir.chalField (ir.alphaOf t)) t g) =
      Range.histogram (ir.groupNeedles (ir.reader HE) (ir.chalField (ir.alphaOf t)) t g) := by
  set E := HE
  set E1 := ir.srcEnvL I (stmtOf y) (val y) (SL.late y c) c π
  set f := ir.chalField (ir.alphaOf t)
  have hS : ir.staticNeedles (ir.reader E) f t g = ir.staticNeedles (ir.reader E1) f t g := by
    unfold staticNeedles
    refine List.flatMap_congr fun m hm => ?_
    obtain ⟨hm1, hm2⟩ := List.mem_filter.1 hm
    have hnl : ir.memberReadsLate m = false := by simpa using hm2
    unfold memberVals
    rw [evalE_congr (f := f) fun w hw =>
      reader_honestEnvC_srcEnvL_of_noGen hG stmtOf val SL y c π (hstaticNo m hm1 hnl w hw).noGen]
  have hLate : ((ir.members t g).filter ir.memberReadsLate).flatMap (ir.memberVals (ir.reader E) f) =
      ir.histNeedles (ir.reader (ir.histEnvOf G E1)) f t g := by
    unfold histNeedles
    rw [hstat, Option.isSome_some, if_pos rfl]
    refine List.flatMap_congr fun m hm => ?_
    unfold memberVals
    rw [evalE_congr (f := f) fun w hw =>
      reader_honestEnvC_histEnvOf hG stmtOf val SL y c π
        (fun u hu => hneedle m (List.mem_of_mem_filter hm) w hw u hu)
        (hneedleR m (List.mem_of_mem_filter hm) w hw)]
  funext j
  unfold Range.combined staticHist lateHist histRead Range.histogram
  rw [hstat, hlate, dif_pos j.2]
  simp only []
  rw [if_pos (show (j : ℕ) < (ir.value s).size by rw [hss]; exact j.2),
    (List.Perm.count_eq (groupNeedles_perm _ f t g) _).symm, List.count_append, Nat.cast_add,
    reader_honestEnvC_srcEnvL_of_noGen hG stmtOf val SL y c π hsl.noGen, hcount j, hS, add_comm]
  congr 1
  rw [hLate]
  by_cases hj : (j : ℕ) < (ir.value v).size
  · rw [if_pos hj, reader_of_late E (kind_of_isLate hvl),
      honestEnvC_late_eq hG stmtOf val SL y c π _ hv hvl hns]
    simp only [genValOf, if_pos hj, hown, histNat, dif_pos j.2]
    exact castElt_natCast hf _
  · rw [if_neg hj]
    have hc : (ir.histNeedles (ir.reader (ir.histEnvOf G E1)) f t g).count
        (j : (I f).K) = 0 := by
      rw [List.count_eq_zero]
      intro hmem
      obtain ⟨k, hk, hkx⟩ := hbelow _ hmem
      have := hinj k j (by omega) j.2 (by rw [← hkx])
      omega
    rw [hc, Nat.cast_zero]

end HonestEnv

end

end GordieHowe.RealizedProgram
