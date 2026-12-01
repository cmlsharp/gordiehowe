-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Completeness.MacCheck
public import GordieHowe.Language.Realizations.ModularMacBridge

@[expose] public section

/-!
# GordieHowe: completeness certificates, the MAC sites with the modular tail

The check of a MAC site with the modular tail (`modularMacCB`, the facts `ModularMacFactsC`) is
sound (`modularMacFactsC_of_B`); a site whose facts hold is the program's modular site of its
predicate (`ModularMacFactsC.site`) and has the modular MAC's interval-free shape from the
soundness side's structural checks (`ModularMacFactsC.core`). A site's facts at its tail
(`siteCB`) are the facts of a tail with a blind (`fieldSiteCB_cases`) or the modular tail's
(`siteCB_cases`).

At the honest relations of a modular site (`ModularHonestAt`), where the cross-field `equal`
holds and its operands read bits, the field-level tail relation holds
(`MacModularCore.tailAt_of_honest`). At the honest environment of a certificate whose modular
facts hold at a site, the site's honest relations hold (`ModularMacFactsC.honestAt`).

The definitions are in `GordieHoweNative/Language/Completeness/MacCheck.lean`
(the compiled library `GordieHoweNative`); this module has their lemmas.
-/

namespace GordieHowe.RealizedProgram

section

variable {ir : RealizedProgram} {primeNodes : ℕ → List String} {S : Structure} {G : Gens}

/-- **`modularMacCB` is sound** (`ModularMacFactsC` at the realization's modular tail). -/
theorem modularMacFactsC_of_B {st : ir.MacSite} (h : ir.modularMacCB primeNodes S G st = true) :
    ∃ t, ir.ModularMacFactsC (primeNodes := primeNodes) S G st t := by
  unfold modularMacCB at h
  split at h
  · cases h
  · cases h
  · exact ⟨_, of_decide_eq_true h⟩

/-- **The facts of a site whose tail has a blind** (`fieldSiteCB`): its MAC, tail and interval
facts, or its MAC check over a field of characteristic `2`. -/
theorem fieldSiteCB_cases {st : ir.MacSite} (h : ir.fieldSiteCB primeNodes S G st = true) :
    (ir.macBaseCB primeNodes S G st = true ∧ ir.macTailCB G st = true ∧
      ir.macIvlB primeNodes S st = true) ∨ ir.twoMacCB primeNodes G st = true := by
  unfold fieldSiteCB at h
  split at h
  · exact .inr h
  · simp only [Bool.and_eq_true] at h
    exact .inl ⟨h.1.1, h.1.2, h.2⟩

/-- **A site's facts at its tail** (`siteCB`): the facts of a site whose tail has a blind
(`fieldSiteCB`) at a hosted or a two-tail realization, the modular tail's facts
(`modularMacCB`) at the modular one. -/
theorem siteCB_cases {st : ir.MacSite} (h : ir.siteCB primeNodes S G st = true) :
    (((∃ t, st.cross.real.tail = .hosted t) ∨ (∃ t, st.cross.real.tail = .twoTail t)) ∧
        ir.fieldSiteCB primeNodes S G st = true) ∨
      ir.modularMacCB primeNodes S G st = true := by
  unfold siteCB at h
  split at h
  · rename_i t ht
    exact .inl ⟨.inl ⟨t, ht⟩, h⟩
  · rename_i t ht
    exact .inl ⟨.inr ⟨t, ht⟩, h⟩
  · exact .inr h

namespace ModularMacFactsC

variable {st : ir.MacSite} {t : ModularTail}
  (F : ir.ModularMacFactsC (primeNodes := primeNodes) S G st t)
include F

/-- **The modular site of a site whose modular facts hold** (`modularSiteOf?`): the site's
cross-field `equal` with the tail `t`. -/
theorem site :
    ir.modularSiteOf? st.pid = some ⟨st.pid, st.cross.dx, st.cross.x, st.cross.dy, st.cross.y,
      st.cross.real, t⟩ := by
  unfold modularSiteOf?
  rw [st.body_eq]
  simp only [F.tail]

/-- **The interval-free shape of a site whose modular facts hold** (`MacModularCore`), from the
soundness side's structural checks (`EventsOk`). -/
theorem core (hreal : ir.EventsOk) : ir.MacModularCore st.pid st.cross t := by
  have hok := hreal.macs _ st.cross ⟨F.lt, st.body_eq⟩
  unfold macCoreOkB at hok
  rw [F.tail] at hok
  exact MacModularCore.of_B F.tail hok

end ModularMacFactsC

end

section Tail

variable {ir : RealizedProgram} {I : Interp} {primeNodes : ℕ → List String}

/-- **The field-level tail relation holds at the honest relations of a modular site**
(`ModularHonestAt`), where the cross-field `equal` holds, `x` reads bits and `y` reads within
`[0, 1]`: `ModularMac.honest_tail` at the key vector, the operand's bits, the tag's pad and the
quotient's pad, the H operand's chunks being the indicator of `y`'s (`MacModularCore.x_iff`). -/
theorem MacModularCore.tailAt_of_honest (F : ir.MacFacts I primeNodes) {pid : ℕ}
    {c : CrossPred} {t : ModularTail} (hc : ir.CrossAt pid c) (h : ir.MacModularCore pid c t)
    {e : ir.Env I} {ρ : Fin c.real.width → Fin (ModularMac.qbar t.accMax)}
    (hH : ir.ModularHonestAt e ⟨pid, c.dx, c.x, c.dy, c.y, c.real, t⟩ ρ)
    (hx : ir.HoldsWith (ir.reader e) (.cross c))
    (hxb : ∀ i < ir.exprLen c.x,
      ir.evalWith (ir.reader e) c.dx c.x i = 0 ∨ ir.evalWith (ir.reader e) c.dx c.x i = 1)
    (hy : Bits01 ir (ir.reader e) c.dy c.y) : ir.ModularTailAt e c t := by
  have hMF := h.macFieldOk F hc
  have := hMF.charTwo
  obtain ⟨Bs, hunp, heB⟩ := hMF.basis
  have hu : ∀ z j, Bs.toMACBasis.unpack z j = macUnpack I c.real z j := hunp
  have ha := h.tailOk.accMax_eq
  have hxy := h.x_iff F hc hx hxb hy
  have hXH : ir.modularXH (ir.reader e) c.dx c.x c.real = fun k b =>
      if ir.modularXA (ir.reader e) c.dy c.y c.real k b = 1 then 1 else 0 := by
    funext k b
    obtain ⟨hb, hiff⟩ := hxy (k * c.real.width + b)
    have hA : ir.modularXA (ir.reader e) c.dy c.y c.real k b =
        ir.evalPad (ir.reader e) c.dy c.y (k * c.real.width + b) := rfl
    have hX : ir.modularXH (ir.reader e) c.dx c.x c.real k b =
        castElt (ir.evalPad (ir.reader e) c.dx c.x (k * c.real.width + b)) := rfl
    rw [hX]
    by_cases hy1 : ir.modularXA (ir.reader e) c.dy c.y c.real k b = 1
    · rw [if_pos hy1, hiff.2 (hA.symm.trans hy1), castElt_one_of_eq h.hostField]
    · rw [if_neg hy1]
      rcases hb with h0 | h0
      · rw [h0, castElt_zero]
      · exact absurd (hA.trans (hiff.1 h0)) hy1
  have htk := late_of_macTagB h.tag
  have ht : (castElt (ir.reader e c.real.tag 0) : (I c.real.macField).K) =
      ir.macHostedSum (ir.reader e) c.dx c.x c.real (ir.macKeyVec e c.real) := hH.tag
  rw [reader_of_late e htk] at ht
  have hsum : ir.macHostedSum (ir.reader e) c.dx c.x c.real (ir.macKeyVec e c.real) =
      ∑ k, ir.macKeyVec e c.real k * MAC.pack Bs.toMACBasis
        (fun b => if ir.modularXA (ir.reader e) c.dy c.y c.real k b = 1 then 1 else 0) := by
    unfold macHostedSum
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    rw [show (fun b => if ir.modularXA (ir.reader e) c.dy c.y c.real k b = 1 then
        (1 : (I c.real.macField).K) else 0) = ir.modularXH (ir.reader e) c.dx c.x c.real k from
      (congrFun hXH k).symm]
    unfold macChunkH MAC.pack modularXH
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [heB j]
    ring
  have hmsg : macTagMsg e c.real = ∑ k, ir.macKeyVec e c.real k * MAC.pack Bs.toMACBasis
      (fun b => if ir.modularXA (ir.reader e) c.dy c.y c.real k b = 1 then 1 else 0) +
      macTagPad e c.real := by
    unfold macTagMsg macTagPad
    rw [castElt_add, ht, hsum]
  have hmt : ir.modularTagMsg e c.dx c.x c.real = macTagMsg e c.real := by
    unfold modularTagMsg
    rw [hmsg, hsum]
  have hob : ir.macOperandBits (ir.reader e) c.dy c.y c.real =
      ModularMac.natBits (ir.modularXA (ir.reader e) c.dy c.y c.real) := rfl
  have hcf : ir.valueField t.cells = ir.domainField c.dy := by
    rw [ir.valueField_of_allowsField (by rw [h.tailOk.cellsKind]; rfl), h.tailOk.cellsDomain]
  have hcells : ir.modularCellsAt (ir.reader e) c.dy t c.real.width =
      ModularMac.honestCells Bs.toMACBasis (macTagPad e c.real) ρ := by
    funext i
    have hci : ir.reader e t.cells i =
        ModularMac.honestCellsU (macUnpack I c.real) (macTagPad e c.real) ρ i := hH.cells i
    have key : ∀ (b : Bool) (n : ℕ),
        ((if b then 1 else 0) + 2 * (n : (I (ir.valueField t.cells)).K)) =
          (((if b then 1 else 0) + 2 * n : ℕ) : (I (ir.valueField t.cells)).K) := by
      intro b n
      split <;> push_cast <;> ring
    simp only [modularCellsAt]
    rw [hci]
    simp only [ModularMac.honestCellsU, ModularMac.honestCells, hu]
    rw [key, castElt_natCast hcf]
    split <;> push_cast <;> ring
  have hcarF : ir.domainField c.dy = ir.valueField t.carries := by
    obtain ⟨q, -, hB⟩ := h.tailOk.carryBool.typePred
    exact hB.field
  have hcar : ir.modularCarriesAt (ir.reader e) c.dy t c.real.width = fun i =>
      (ModularMac.honestCarry t.taps.toFinset Bs.toMACBasis (ir.macKeyVec e c.real)
        (ModularMac.natBits (ir.modularXA (ir.reader e) c.dy c.y c.real)) (macTagPad e c.real)
        (macTagMsg e c.real) ρ i : (I (ir.domainField c.dy)).K) +
        (0 : Fin c.real.width → (I (ir.domainField c.dy)).K) i := by
    funext i
    have hci : ir.reader e t.carries i = ((ModularMac.honestCarryU t.taps.toFinset
        (macUnpack I c.real) (ir.macKeyVec e c.real) (ir.macOperandBits (ir.reader e) c.dy c.y
          c.real) (macTagPad e c.real) (ir.modularTagMsg e c.dx c.x c.real) ρ i : ℕ) :
        (I (ir.valueField t.carries)).K) := hH.carries i
    simp only [modularCarriesAt, Pi.zero_apply, add_zero]
    rw [hci, castElt_natCast hcarF.symm, ModularMac.honestCarryU_eq hu, hob, hmt]
  refine ⟨ha, Bs, hunp, heB, ModularMac.honestQuotient t.taps.toFinset Bs.toMACBasis
    (ir.macKeyVec e c.real) (ModularMac.natBits (ir.modularXA (ir.reader e) c.dy c.y c.real))
    (macTagPad e c.real) (macTagMsg e c.real) ρ, fun i => ?_, ?_⟩
  · have hq : e.ranges t.quotient i = (ModularMac.honestQuotientU t.taps.toFinset
        (macUnpack I c.real) (ir.macKeyVec e c.real) (ir.macOperandBits (ir.reader e) c.dy c.y
          c.real) (macTagPad e c.real) (ir.modularTagMsg e c.dx c.x c.real) ρ i : ℕ) :=
      hH.quotient i
    rw [hq, ModularMac.honestQuotientU_eq hu, hob, hmt]
  · rw [hXH, hcells, hcar, hmsg]
    exact ModularMac.honest_tail Bs ha _ _ _ ρ 0

end Tail

section HonestEnv

variable {ir : RealizedProgram} {I : Interp} {primeNodes : ℕ → List String} {S : Structure}
  {Inp : Type} {G : Gens} (hG : ir.CGenFacts I G) (stmtOf val : Inp → ir.Valuation I)
  (SL : ir.SrcLate I Inp) (y : Inp) (c : ∀ k, (ir.layout I).Ch k) (π : (ir.layout I).Pads)

set_option hygiene false in
/-- The honest environment of the honest inputs `y`. -/
local notation "HE" => ir.honestEnv I (stmtOf y) (val y) (ir.genLateOf I hG stmtOf val SL y) c π

set_option hygiene false in
/-- The source environment of the honest inputs `y` with the source late values. -/
local notation "SE" => ir.srcEnvL I (stmtOf y) (val y) (SL.late y c) c π

/-- **The honest relations of a modular site hold at the honest environment** of a certificate
whose modular facts hold at the site (`ModularHonestAt`), at the pad of the quotient message: the
tag is the hosted sum (`macTagC_honest`), the cells are the tag's pad's bits plus twice the
quotient's pad (`padCopyVal_modular_eq_honestCellsU`), the quotient message is the honest quotient
(`honestEnvC_ranges_quotient`) and the carries are the honest carries (`reader_honestEnvC_carry`,
`modularCellPad_eq`). -/
theorem ModularMacFactsC.honestAt {st : ir.MacSite} {t : ModularTail}
    (F : ir.ModularMacFactsC (primeNodes := primeNodes) S G st t) (hwf : ir.WellFormed)
    (hL : I.Lawful ir primeNodes) (hreal : ir.EventsOk) :
    ∃ ρ, ir.ModularHonestAt HE
      ⟨st.pid, st.cross.dx, st.cross.x, st.cross.dy, st.cross.y, st.cross.real, t⟩ ρ := by
  have h := F.core hreal
  have hok := h.tailOk
  have htagB := h.tag
  unfold macTagB at htagB
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htagB
  obtain ⟨⟨⟨htl, htagf⟩, -⟩, -⟩ := htagB
  have hqm : ir.rangeMessages.get ⟨t.quotient, hok.quotientLt⟩ = ir.rangeMessage t.quotient :=
    (ir.rangeMessage_get ⟨t.quotient, hok.quotientLt⟩).symm
  have hph : 1 ≤ (ir.rangeMessages.get ⟨t.quotient, hok.quotientLt⟩).phase ∧
      (ir.rangeMessages.get ⟨t.quotient, hok.quotientLt⟩).phase ≤ ir.phases := by
    rw [hqm, hok.phase]
    exact ⟨F.tagLate.2.1, F.tagLate.2.2⟩
  let r : ir.RangeMsg := Subtype.mk ⟨t.quotient, hok.quotientLt⟩ hph
  obtain ⟨s, hs, hsp⟩ := Option.map_eq_some_iff.1 F.quotSite
  have hsite := rangeSite?_site_eq hs hsp F.site
  rcases s with ⟨site, hsz⟩
  dsimp only at hsite
  subst hsite
  have hh : (ir.rangeMsg r).half = t.accMax / 2 := by
    show (ir.rangeMessages.get ⟨t.quotient, hok.quotientLt⟩).half = _
    rw [hqm]
    exact hok.half
  let ρ : Fin st.cross.real.width → Fin (ModularMac.qbar t.accMax) := fun j =>
    Fin.cast (by rw [hh]; rfl) ((show ir.RangeMask r from π (Sum.inr r))
      (Fin.cast (rangeMsg_size_eq (r := r) ⟨_, hsz⟩).symm j))
  -- the range message after the tag is the quotient
  obtain ⟨qa, hqa, hqav⟩ := Option.map_eq_some_iff.1 F.quotAfter
  have hqa' : qa = ⟨t.quotient, hok.quotientLt⟩ := Fin.ext hqav
  subst hqa'
  have hρ : ∀ i : Fin st.cross.real.width, ir.rangePadAfter I π st.cross.real.tag i = ρ i := by
    intro i
    have hi : (i : ℕ) < (ir.rangeMessages.get ⟨t.quotient, hok.quotientLt⟩).size := by
      rw [hqm, hok.quotientSize]
      exact i.2
    simp only [rangePadAfter, hqa, dif_pos (And.intro hph hi), ρ, Fin.coe_cast]
    rfl
  -- the cells at the source environment
  have hd : (ir.value t.cells).domain < ir.domains.length := by
    rw [hok.cellsDomain]
    exact (CrossAt.operand_y hwf ⟨F.lt, st.body_eq⟩).1
  have hcellSE : ∀ i : Fin st.cross.real.width, ir.reader SE t.cells i =
      ModularMac.honestCellsU (macUnpack I st.cross.real) (macTagPad SE st.cross.real) ρ i := by
    intro i
    have hci : CellKey.val t.cells i ∈ ir.cellKeys (ir.value t.cells).domain :=
      (ir.mem_cellKeys_val).2 ⟨hok.cells, F.cellsCell, by rw [hok.cellsSize]; exact i.2⟩
    have hpk : CellKey.pad st.cross.real.tag 0 ∈ ir.cellKeys (ir.value st.cross.real.tag).domain :=
      (ir.mem_cellKeys_pad).2 ⟨htl, F.tagNotCell, F.tagLateOf, by rw [F.tag1]; omega⟩
    rw [reader_srcEnvL_padCopy _ _ _ c π hok.cellsKind hd hci,
      padCopyVal_modular_eq_honestCellsU (s := ⟨st.pid, st.cross.dx, st.cross.x, st.cross.dy,
        st.cross.y, st.cross.real, t⟩) (by rw [hqa]; rfl) htagf hρ i,
      macTagPad_srcEnvL _ _ _ c π F.tagDomain hpk]
  have hcellHE : ∀ i : Fin st.cross.real.width, ir.reader HE t.cells i =
      ModularMac.honestCellsU (macUnpack I st.cross.real) (macTagPad HE st.cross.real) ρ i := by
    intro i
    have e : ir.reader HE t.cells i = ir.reader SE t.cells i := by
      rw [reader_of_padCopy _ hok.cellsKind, reader_of_padCopy _ hok.cellsKind]
      rfl
    rw [e, hcellSE i]
    rfl
  -- the operands read alike at the two environments
  have hyr : ∀ w ∈ ir.exprNodes st.cross.y, ir.reader SE w = ir.reader HE w := fun w hw =>
    (reader_honestEnvC_srcEnvL_of_noGen hG stmtOf val SL y c π
      (noLateRead_of_B hwf (F.yNoLate w hw)).noGen).symm
  have hxr : ∀ w ∈ ir.exprNodes st.cross.x, ir.reader SE w = ir.reader HE w := fun w hw =>
    (reader_honestEnvC_srcEnvL_of_noGen hG stmtOf val SL y c π
      (noLateRead_of_B hwf (F.xNoLate w hw)).noGen).symm
  have hob : ir.macOperandBits (ir.reader SE) st.cross.dy st.cross.y st.cross.real =
      ir.macOperandBits (ir.reader HE) st.cross.dy st.cross.y st.cross.real := by
    simp only [macOperandBits, evalPad, evalWith, evalE_congr hyr]
  have htm : ir.modularTagMsg SE st.cross.dx st.cross.x st.cross.real =
      ir.modularTagMsg HE st.cross.dx st.cross.x st.cross.real := by
    simp only [modularTagMsg, macHostedSum_congr (dx := st.cross.dx) (real := st.cross.real) hxr]
    rfl
  have hcf : ir.valueField t.cells = ir.domainField st.cross.dy := by
    rw [ir.isCellValue_valueField F.cellsCell, hok.cellsDomain]
  refine ⟨ρ, ?_, hcellHE, ?_, ?_⟩
  · exact macTagC_honest hG stmtOf val SL y c π st.body_eq F.tail h.tag F.tagGen F.tagNotSource
      F.tagLate fun v hv => noLateRead_of_B hwf (F.xNoLate v hv)
  · intro i
    have hq : (HE).ranges t.quotient i = _ := honestEnvC_ranges_quotient hG stmtOf val SL y c π
      (stmtOf y) r hs hh (Fin.cast (rangeMsg_size_eq (r := r) ⟨_, hsz⟩).symm i)
    refine hq.trans ?_
    dsimp only
    rw [hob, htm]
    rfl
  · intro i
    have hf : ir.valueField t.cells < ir.fields.length := by
      rw [hcf]
      exact domainField_lt hwf (CrossAt.operand_y hwf ⟨F.lt, st.body_eq⟩).1
    have hρ2 : ∀ j, 2 * (ρ j : ℕ) + 1 < ir.charOf (ir.valueField t.cells) := fun j => by
      rw [hcf]
      exact hok.two_mul_add_one_lt_char (ρ j).2
    have hcp := modularCellPad_eq (s := ⟨st.pid, st.cross.dx, st.cross.x, st.cross.dy,
      st.cross.y, st.cross.real, t⟩) hL hf hρ2 hcellSE
    rw [reader_honestEnvC_carry hG stmtOf val SL y c π F.site F.carryGen hok.carries F.carryLate
      F.carryNotSource hok.carriesSize i]
    unfold modularCarryNat
    rw [hcp]
    dsimp only
    rw [hob, htm]
    rfl

end HonestEnv

end GordieHowe.RealizedProgram
