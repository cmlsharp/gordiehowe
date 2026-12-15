-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Realizations.Realize
public import GordieHoweNative.Language.Realizations.Derivation.Events
public import GordieHowe.Language.Realizations.Redraws
public import GordieHowe.Foundations.Probability.UniformProduct

@[expose] public section

/-!
# GordieHowe: the realization events from the structural checks alone

The challenge-use rule and the error bounds of the realization events (`RealEvent`) read only the
tables (`TableOk`), the MACs' interval-free shapes (`macCoreOkB`: key, tag, blinds, reads before
the key), the redraws' conditions (`RedrawsOk`) and the doubled lookups' reads before their phase
(`DoubledReadsEarly`), not the recognized shapes of the other predicates.
`GordieHowe.RealizedProgram.EventsOk` states exactly those; the theorems here
(`realEvent_congr_ev`, `probUniform_realEvent_le_ev` at a challenge drawn once,
`probUniform_realEvent_pair_le` over both draws of a doubled challenge) read only it, so the
derivations' validity (`DerivationsValid`) gives them.

The definitions are in `GordieHoweNative/Language/Realizations/Derivation/Events.lean`
(the compiled library `GordieHoweNative`); this module has their lemmas.
-/

namespace GordieHowe.RealizedProgram

open Export Range IOP ProofSystem.PhaseLayout
open scoped NNReal ENNReal

section

variable {ir : RealizedProgram} {I : Interp} {primeNodes : ℕ → List String}

/-- **A checked interval-free MAC shape is a MAC's shape by its tail** (`macTailCoreB`). -/
theorem macTailCoreB_of_coreOkB {p : ℕ} {c : CrossPred} (h : ir.macCoreOkB p c = true) :
    ir.macTailCoreB p c = true := by
  unfold macCoreOkB at h
  split at h
  · exact h
  · cases h

/-- **A checked interval-free MAC shape is at a MAC.** -/
theorem real_eq_mac_of_coreOkB {p : ℕ} {c : CrossPred} (h : ir.macCoreOkB p c = true) :
    c.real = .mac c.mac := by
  unfold macCoreOkB at h
  split at h
  · rename_i r hr
    rw [hr, CrossPred.mac_of_real_eq_mac hr]
  · cases h

/-- **An interval-free MAC shape gives the conditions every MAC meets** (`MacCommon`), by the
cores' soundness (`MacHostedCore.of_B`, `MacTwoCore.of_B`, `MacModularCore.of_B`). -/
theorem MacCommon.of_coreOkB {p : ℕ} {c : CrossPred} (h : ir.macCoreOkB p c = true) :
    ir.MacCommon p c := by
  replace h := macTailCoreB_of_coreOkB h
  unfold macTailCoreB at h
  split at h
  · rename_i t ht
    exact (MacHostedCore.of_B ht h).toMacCommon
  · rename_i t ht
    exact (MacTwoCore.of_B ht h).toMacCommon
  · rename_i t ht
    exact (MacModularCore.of_B ht h).toMacCommon

variable (ir) in
/-- **The structural checks the realization events read**: every table is valid, every
cross-field `equal` has an interval-free MAC shape, the redraws are well formed (`RedrawsOk`) and
the doubled lookups read only what is fixed before their phase (`DoubledReadsEarly`). -/
structure EventsOk : Prop where
  /-- Every table is valid. -/
  tables : ∀ t < ir.tables.length, ir.TableOk t
  /-- Every MAC-realized cross-field `equal` has an interval-free MAC shape. -/
  macs : ∀ p c, ir.CrossAt p c → c.real.isMac = true → ir.macCoreOkB p c = true
  /-- The redraws are well formed. -/
  redraws : ir.RedrawsOk
  /-- The doubled lookups read only what is fixed before their phase. -/
  early : ir.DoubledReadsEarly

variable (ir) in
/-- **Every cross-field `equal` realized by a MAC has an interval-free MAC shape** (`macCoreOkB`),
site by site (`EventsOk.macCores`; a link has no MAC). -/
def MacCoresOk : Prop := ∀ p c, ir.CrossAt p c → c.real.isMac = true → ir.macCoreOkB p c = true

/-- **The structural checks give every MAC its shape.** -/
theorem EventsOk.macCores (hv : ir.EventsOk) : ir.MacCoresOk := hv.macs

/-- **A MAC's key is checked** (`EventsOk`, `macKeyB`). -/
theorem EventsOk.macKey (hv : ir.EventsOk) {p : ℕ} {c : CrossPred} (hc : ir.CrossAt p c)
    (hm : c.real.isMac = true) : ir.macKeyB p c.mac = true :=
  (MacCommon.of_coreOkB (hv.macs p c hc hm)).key

/-- **A MAC's operands meet the operand conditions** (`EventsOk`, `MacOperands.of_B`). -/
theorem EventsOk.macOperands (hwf : ir.WellFormed) (hv : ir.EventsOk) {p : ℕ} {c : CrossPred}
    (hc : ir.CrossAt p c) (hm : c.real.isMac = true) : ir.MacOperands c.x c.y c.mac :=
  MacOperands.of_B hwf hc (MacCommon.of_coreOkB (hv.macs p c hc hm)).operands

/-- **The blinds of a MAC's tail read only what is fixed before its key** (`EventsOk`). -/
theorem EventsOk.blindsBefore (hwf : ir.WellFormed) (hv : ir.EventsOk) {p : ℕ} {c : CrossPred}
    (hc : ir.CrossAt p c) (hm : c.real.isMac = true) :
    ∀ b ∈ c.mac.tail.blinds, ir.ReadsBefore c.mac.key b := by
  intro b hb
  exact (readsBeforeB_iff hwf _ b).1 ((MacCommon.of_coreOkB (hv.macs p c hc hm)).blinds b hb)

/-- **A table's challenge keys no MAC** (`EventsOk`): a table's challenge is drawn avoiding
the table (`TableOk.sampler`), a MAC's key from the whole field (`macKeyB`). -/
theorem not_macEvent_alpha_ev (hv : ir.EventsOk) {t : ℕ} (ht : t < ir.tables.length)
    (e : ir.Env I) : ¬ ir.MacEvent (ir.alphaOf t) e := by
  rintro ⟨p, c, hc, hm, hk, -⟩
  have h2 := (hv.tables t ht).sampler
  rw [← hk, (macKeyOk_of_macKeyB (hv.macKey hc hm)).sampler] at h2
  cases h2

/-- **A realization event's challenge is a challenge of a phase the program has**
(`EventsOk`): a table's challenge (`TableOk.alpha`) or a MAC's key (`macKeyB`). -/
theorem isPhaseChal_of_realEvent_ev (hv : ir.EventsOk) {j : ℕ} {e : ir.Env I}
    (h : ir.RealEvent j e) : ir.IsPhaseChal j := by
  rcases h with ⟨t, ht, rfl, -⟩ | ⟨p, c, hc, hm, rfl, -⟩
  · exact (hv.tables t ht).alpha
  · exact (macKeyOk_of_macKeyB (hv.macKey hc hm)).phase

/-- **The sides of a MAC read only the committed assignment and what is fixed before its key**:
its operands and blinds read before the key (`MacOperands`, `EventsOk.blindsBefore`), and a
modular tail's cells are a pad copy, read from the assignment. -/
theorem macSides_congr_of_core (hwf : ir.WellFormed) {pid : ℕ} {c : CrossPred}
    (hok : ir.macCoreOkB pid c = true) (hc : ir.CrossAt pid c) {e e' : ir.Env I}
    (ha : e.asg = e'.asg) (hr : ∀ v, ir.ReadsBefore c.mac.key v → ir.reader e v = ir.reader e' v) :
    ir.macSides e c = ir.macSides e' c := by
  have hops := MacOperands.of_B hwf hc (MacCommon.of_coreOkB hok).operands
  refine macSides_congr ha (fun v hv => hr v (hops.readsX v hv))
    (fun v hv => hr v (hops.readsY v hv))
    (fun b hb => hr b ((readsBeforeB_iff hwf _ b).1 ((MacCommon.of_coreOkB hok).blinds b hb)))
    fun t ht => ?_
  have hk : (ir.value t.cells).kind = .padCopy c.mac.tag .modularBits := by
    replace hok := macTailCoreB_of_coreOkB hok
    unfold macTailCoreB at hok
    rw [ht] at hok
    exact (MacModularCore.of_B ht hok).tailOk.cellsKind
  funext i
  simp only [reader, fuel, read, hk, ha]

/-- **The sides of a MAC are fixed before its key.** -/
theorem macSides_eq_of_eqUpTo (hwf : ir.WellFormed) {pid : ℕ} {c : CrossPred}
    (hok : ir.macCoreOkB pid c = true) (hc : ir.CrossAt pid c) {e e' : ir.Env I}
    (h : Env.EqUpTo c.mac.key e e') : ir.macSides e c = ir.macSides e' c := by
  exact macSides_congr_of_core hwf hok hc h.asg fun v hv => reader_eq_of_eqUpTo hv h

/-- **The challenge-use rule for the realization events** (`EventsOk`): the event at `j`
reads only the needles and histograms of the groups at `j`, all read before `j`, the sides of
the MACs keyed by `j`, fixed before `j` (`macSides_eq_of_eqUpTo`), `j`'s coordinates and those of
its redraw, a challenge of `j`'s phase (`RedrawOk.phase`). -/
theorem realEvent_congr_ev (hwf : ir.WellFormed) (hv : ir.EventsOk) {j : ℕ} {e e' : ir.Env I}
    (h : Env.EqThroughPhase j e e') : ir.RealEvent j e ↔ ir.RealEvent j e' := by
  unfold RealEvent
  refine or_congr ?_ ?_
  · unfold LookupEvent
    refine exists_congr fun t => and_congr_right fun ht => and_congr_right fun hj => ?_
    subst hj
    refine exists_congr fun g => and_congr_right fun hg => ?_
    rw [groupEvent_congr (hv.tables t ht) hg _ fun v hr => reader_eq_of_eqUpTo hr h.toEqUpTo,
      h.chal _ (Or.inr ⟨rfl, le_rfl⟩)]
    refine and_congr_right fun _ => forall_congr' fun j' => imp_congr_right fun hj' => ?_
    rw [h.phase j' (hv.redraws.each _ (hv.tables t ht).alpha.1 j' hj').phase]
  · unfold MacEvent MacEventOf
    refine exists_congr fun p => exists_congr fun c => and_congr_right fun hc =>
      and_congr_right fun hm => and_congr_right fun hk => ?_
    subst hk
    unfold MacBad macKeyCoords
    rw [h.chal _ (Or.inr ⟨rfl, le_rfl⟩),
      macSides_eq_of_eqUpTo hwf (hv.macs p c hc hm) hc h.toEqUpTo]

/-- **A predicate keyed by no MAC at `j` has no MAC event at `j`.** -/
theorem not_macEventOf_of_none {j p : ℕ} (hn : ir.macNumeratorOf j p = none) {e : ir.Env I} :
    ¬ ir.MacEventOf j p e := by
  rintro ⟨c, hc, hm, hk, -⟩
  unfold macNumeratorOf at hn
  rw [hc.body] at hn
  simp [hk, hm] at hn

/-- **The MAC event of a predicate has probability at most its numerator over the field**, over
its key. -/
theorem probUniform_macEventOf_le (hwf : ir.WellFormed) (hv : ir.EventsOk) {j p n : ℕ}
    (hn : ir.macNumeratorOf j p = some n) (e : ir.Env I) :
    Pr[κ ← ir.ChalVal I j : ir.MacEventOf j p (e.setChal j κ)] ≤
      ((n / Fintype.card (I (ir.chalField j)).K : ℝ≥0) : ℝ≥0∞) := by
  have hempty : ∀ (P : ir.ChalVal I j → Prop), (∀ κ, ¬ P κ) → ∀ b : ℝ≥0,
      Pr[κ ← ir.ChalVal I j : P κ] ≤ (b : ℝ≥0∞) := fun P hP b => by
    have : {κ : ir.ChalVal I j | P κ} = ∅ := Set.eq_empty_iff_forall_notMem.2 hP
    simp [probUniform, this]
  by_cases hp : p < ir.predicates.length
  swap
  · exact hempty _ (fun κ ⟨c, hc, _⟩ => hp hc.lt) _
  unfold macNumeratorOf at hn
  split at hn
  · rename_i c hb
    split_ifs at hn with hk
    obtain rfl := Option.some.inj hn
    obtain ⟨hm, hk⟩ := hk
    subst hk
    have hc : ir.CrossAt p c := ⟨hp, hb⟩
    have hok := hv.macs p c hc hm
    have hko := macKeyOk_of_macKeyB (hv.macKey hc hm)
    have hiff : ∀ κ : ir.ChalVal I c.mac.key, ir.MacEventOf c.mac.key p
        (e.setChal c.mac.key κ) ↔ c.mac.keys.Bad (ir.macSides e c)
          (fun i : Fin (c.mac.keys.keySize c.mac.chunks) =>
            (castElt ((I (ir.chalField c.mac.key)).samplerVal _
              (κ ⟨i, by rw [hko.size]; exact i.2⟩)) : (I c.mac.macField).K)) := by
      intro κ
      have hs : ir.macSides (e.setChal c.mac.key κ) c = ir.macSides e c :=
        macSides_congr_of_core hwf hok hc rfl fun v hv => reader_setChal hv e κ
      have hco : macKeyCoords (e.setChal c.mac.key κ) c.mac =
          fun i : Fin (c.mac.keys.keySize c.mac.chunks) =>
            (castElt ((I (ir.chalField c.mac.key)).samplerVal _
              (κ ⟨i, by rw [hko.size]; exact i.2⟩)) : (I c.mac.macField).K) := by
        funext i
        unfold macKeyCoords
        rw [setChal_chal_of_lt e κ (by rw [hko.size]; exact i.2)]
      constructor
      · rintro ⟨c', hc', -, -, hbad⟩
        have hcc : c' = c := by
          have := hc'.body
          rw [hb] at this
          exact (PredBody.cross.inj this).symm
        subst hcc
        unfold MacBad at hbad
        rwa [hs, hco] at hbad
      · intro hbad
        refine ⟨c, hc, hm, rfl, ?_⟩
        unfold MacBad
        rwa [hs, hco]
    simp only [hiff]
    refine (probUniform_fullVec_cast hko.field hko.size hko.sampler
      (fun r => c.mac.keys.Bad (ir.macSides e c) r)).trans_le ?_
    refine (MacKeyForm.probUniform_bad_le c.mac.keys (ir.macSides e c)).trans ?_
    rw [hko.field]
  · cases hn
  · cases hn
  · cases hn

/-- **The MAC events at challenge `j` have probability at most the error numerators of the MACs
keyed by `j` (`macNumeratorsAt`) over `|F|`** (`probUniform_macEventOf_le` and the union
bound). -/
theorem probUniform_macEvent_le (hwf : ir.WellFormed) (hv : ir.EventsOk) (j : ℕ)
    (e : ir.Env I) :
    Pr[κ ← ir.ChalVal I j : ir.MacEvent j (e.setChal j κ)] ≤
      (((((ir.macNumeratorsAt j).sum : ℕ) : ℝ≥0) / Fintype.card (I (ir.chalField j)).K : ℝ≥0) :
        ℝ≥0∞) := by
  have hempty : ∀ (P : ir.ChalVal I j → Prop), (∀ κ, ¬ P κ) → ∀ b : ℝ≥0,
      Pr[κ ← ir.ChalVal I j : P κ] ≤ (b : ℝ≥0∞) := fun P hP b => by
    have : {κ : ir.ChalVal I j | P κ} = ∅ := Set.eq_empty_iff_forall_notMem.2 hP
    simp [probUniform, this]
  have hone : ∀ p, Pr[κ ← ir.ChalVal I j : ir.MacEventOf j p (e.setChal j κ)] ≤
      ((((ir.macNumeratorOf j p).getD 0 : ℕ) : ℝ≥0) / Fintype.card (I (ir.chalField j)).K :
        ℝ≥0) := by
    intro p
    cases hn : ir.macNumeratorOf j p with
    | none => exact hempty _ (fun κ => not_macEventOf_of_none hn) _
    | some n => simpa using probUniform_macEventOf_le hwf hv hn e
  have key : ∀ l : List ℕ,
      Pr[κ ← ir.ChalVal I j : ∃ p ∈ l, ir.MacEventOf j p (e.setChal j κ)] ≤
      ((((l.map fun p => (ir.macNumeratorOf j p).getD 0).sum : ℕ) : ℝ≥0) /
        Fintype.card (I (ir.chalField j)).K : ℝ≥0) := by
    intro l
    induction l with
    | nil => exact hempty _ (fun κ ⟨p, hp, _⟩ => by cases hp) _
    | cons p l ih =>
      simp only [List.mem_cons, exists_eq_or_imp]
      refine (probUniform_or_le_add (hone p) ih).trans (le_of_eq ?_)
      rw [List.map_cons, List.sum_cons, Nat.cast_add, add_div]
  have hev : ∀ κ : ir.ChalVal I j, ir.MacEvent j (e.setChal j κ) ↔
      ∃ p ∈ List.range ir.predicates.length, ir.MacEventOf j p (e.setChal j κ) := by
    intro κ
    constructor
    · rintro ⟨p, hp⟩
      exact ⟨p, List.mem_range.2 (hp.elim fun _ h => h.1.lt), hp⟩
    · rintro ⟨p, -, hp⟩
      exact ⟨p, hp⟩
  simp only [hev]
  refine (key _).trans (le_of_eq ?_)
  rw [macNumeratorsAt, sum_filterMap_eq_sum_map_getD]

/-- **The realization event at a challenge `j` drawn once has probability at most `realError`**
over `j` (`EventsOk`): at a table's challenge, the lookup polynomials are fixed before `j` is drawn
and `j` is uniform outside `[0, tmax)` (no MAC is keyed by a table's challenge,
`not_macEvent_alpha_ev`); at any other challenge, the MACs keyed by `j` have their sides fixed
before `j` and `j` is uniform in the MAC field (`probUniform_macEvent_le`). -/
theorem probUniform_realEvent_le_ev (hwf : ir.WellFormed) (hv : ir.EventsOk)
    (hI : I.Registered ir) {j : ℕ} (hj : ir.redrawOf j = none) (e : ir.Env I) :
    Pr[κ ← ir.ChalVal I j : ir.RealEvent j (e.setChal j κ)] ≤ ir.realError I j := by
  simp only [RealEvent]
  by_cases hex : ∃ t < ir.tables.length, ir.alphaOf t = j
  · obtain ⟨t₀, ht₀, rfl⟩ := hex
    have hev : ∀ c : ir.ChalVal I (ir.alphaOf t₀),
        (ir.LookupEvent (ir.alphaOf t₀) (e.setChal (ir.alphaOf t₀) c) ∨
          ir.MacEvent (ir.alphaOf t₀) (e.setChal (ir.alphaOf t₀) c)) ↔
          ∃ tg ∈ ir.realGroups (ir.alphaOf t₀),
            (ir.groupEvent (ir.reader e) (ir.chalField (ir.alphaOf t₀)) tg.1 tg.2).BadAt
              ((e.setChal (ir.alphaOf t₀) c).chal (ir.alphaOf t₀) 0) := by
      intro c
      rw [or_iff_left (not_macEvent_alpha_ev hv ht₀ _)]
      simp only [LookupEvent, mem_realGroups, hj, reduceCtorEq, false_imp_iff, implies_true,
        and_true]
      constructor
      · rintro ⟨t, ht, hj, g, hg, hbad⟩
        refine ⟨(t, g), ⟨ht, hj, hg⟩, ?_⟩
        rwa [groupEvent_congr (hv.tables t ht) hg _ fun v hr =>
          reader_setChal (hj ▸ hr) e c] at hbad
      · rintro ⟨⟨t, g⟩, ⟨ht, hj, hg⟩, hbad⟩
        refine ⟨t, ht, hj, g, hg, ?_⟩
        simp only at hbad
        rwa [groupEvent_congr (hv.tables t ht) hg _ fun v hr =>
          reader_setChal (hj ▸ hr) e c]
    simp only [hev]
    refine (probUniform_exists_logupBad_le (hv.tables t₀ ht₀) hI _ _ e).trans ?_
    rw [realError_eq hj]
    refine ENNReal.coe_le_coe.2 (div_le_div_of_nonneg_right ?_ zero_le)
    have heq : ((ir.realGroups (ir.alphaOf t₀)).map fun tg =>
        (ir.groupEvent (ir.reader e) (ir.chalField (ir.alphaOf t₀)) tg.1 tg.2).deg).sum =
        (((ir.realGroups (ir.alphaOf t₀)).map fun tg => (ir.groupCount tg.1 tg.2 +
          ir.tableSize tg.1 - 1, ir.tmaxOf (ir.alphaOf t₀))).map Prod.fst).sum := by
      simp only [List.map_map]
      refine congrArg List.sum (List.map_congr_left fun tg _ => ?_)
      simp only [Function.comp_apply, groupEvent_deg]
    rw [realErrorTerms, List.map_append, List.sum_append, ← heq]
    exact_mod_cast Nat.le_add_right _ _
  · push Not at hex
    have hnl : ∀ c : ir.ChalVal I j, ¬ ir.LookupEvent j (e.setChal j c) :=
      fun c ⟨t, ht, hj, _⟩ => hex t ht hj
    have hgroups : ir.realGroups j = [] := by
      simp only [realGroups, List.flatMap_eq_nil_iff, List.mem_filter, List.mem_range,
        decide_eq_true_eq, List.map_eq_nil_iff, List.range_eq_nil]
      intro t ⟨ht, hj⟩
      exact absurd hj (hex t ht)
    simp only [hnl, false_or]
    refine (probUniform_macEvent_le hwf hv j e).trans ?_
    by_cases hm : ∃ p c, ir.CrossAt p c ∧ c.real.isMac = true ∧ c.mac.key = j
    · obtain ⟨p, c, hc, hmac, rfl⟩ := hm
      have htmax : ir.tmaxOf c.mac.key = 0 := by
        simp only [tmaxOf, (macKeyOk_of_macKeyB (hv.macKey hc hmac)).sampler]
      rw [realError_eq hj, realErrorTerms, hgroups, htmax]
      have hfst : (ir.macNumeratorsAt c.mac.key).map (Prod.fst ∘ fun n => (n, 0)) =
          ir.macNumeratorsAt c.mac.key := List.map_id _
      simp only [List.map_nil, List.nil_append, List.map_map, Nat.sub_zero, hfst]
      exact le_rfl
    · push Not at hm
      have hnil : ir.macNumeratorsAt j = [] := by
        simp only [macNumeratorsAt, List.filterMap_eq_nil_iff, List.mem_range]
        intro p hp
        unfold macNumeratorOf
        split
        · rename_i c hb
          exact if_neg fun hk => hm p c ⟨hp, hb⟩ hk.1 hk.2
        all_goals rfl
      rw [hnil]
      simp

/-- **The realization event at a doubled challenge `j` has probability at most `realError`** over
the two draws `j` and its redraw `j'` (`EventsOk`): a doubled lookup challenge keys no MAC
(`RedrawsOk.lookupNoMac`), its groups' polynomials read only what is fixed before its phase
(`DoubledReadsEarly`), and both draws are uniform outside `[0, tmax)`, so each group fails at both
with probability at most its one-draw bound squared; a doubled source challenge has no
realization terms and no event (`RedrawsOk.sourceNoRealTerm`). -/
theorem probUniform_realEvent_pair_le (hwf : ir.WellFormed) (hv : ir.EventsOk)
    (hI : I.Registered ir) {j j' : ℕ} (hj : ir.redrawOf j = some j') (e : ir.Env I) :
    Pr[c ← ir.ChalVal I j × ir.ChalVal I j' :
        ir.RealEvent j ((e.setChal j c.1).setChal j' c.2)] ≤ ir.realError I j := by
  classical
  have hjl : j < ir.challenges.length := (hv.redraws.wf.2 _ (redrawOf_mem hj)).1
  have hok := hv.redraws.each j hjl j' hj
  have hempty : ∀ (P : ir.ChalVal I j × ir.ChalVal I j' → Prop), (∀ c, ¬ P c) → ∀ b : ℝ≥0,
      Pr[c ← ir.ChalVal I j × ir.ChalVal I j' : P c] ≤ (b : ℝ≥0∞) := fun P hP b => by
    have : {c : ir.ChalVal I j × ir.ChalVal I j' | P c} = ∅ := Set.eq_empty_iff_forall_notMem.2 hP
    simp [probUniform, this]
  have hnoMac : ir.macNumeratorsAt j = [] → ∀ e' : ir.Env I, ¬ ir.MacEvent j e' := by
    rintro hnil e' ⟨p, hp⟩
    have hp' : p < ir.predicates.length := hp.elim fun _ h => h.1.lt
    refine not_macEventOf_of_none ?_ hp
    cases hn : ir.macNumeratorOf j p with
    | none => rfl
    | some n =>
      have : n ∈ ir.macNumeratorsAt j := List.mem_filterMap.2 ⟨p, List.mem_range.2 hp', hn⟩
      simp [hnil] at this
  cases hs : FigCheck.isSourceChal ir j
  swap
  · -- a doubled source challenge has no event
    have hnil := hv.redraws.sourceNoRealTerm j hjl j' hj hs
    simp only [realErrorTerms, List.append_eq_nil_iff, List.map_eq_nil_iff] at hnil
    refine hempty _ (fun c hc => ?_) _
    rcases hc with ⟨t, ht, hat, -⟩ | hm
    · exact hv.redraws.sourceNoTable j hjl j' hj hs t ht hat
    · exact hnoMac hnil.2 _ hm
  -- a doubled lookup challenge: its table and its groups' polynomials
  obtain ⟨t₀, ht₀, hat₀⟩ := hv.redraws.lookupTable j hjl j' hj hs
  have hto := hv.tables t₀ ht₀
  have hsz : (ir.challenge j).size = 1 := by rw [← hat₀]; exact hto.size
  have hsA : (ir.challenge j).sampler = .fieldMinusTables (.range (ir.tmaxOf j)) := by
    rw [← hat₀]; exact hto.sampler
  have hfl : ir.chalField j < ir.fields.length := by rw [← hat₀]; exact hto.field
  have hch : ir.tmaxOf j < (ir.field (ir.chalField j)).characteristic := by
    rw [← hat₀]; exact hto.char
  have h0 : 0 < (ir.challenge j).size := by rw [hsz]; omega
  have h0' : 0 < (ir.challenge j').size := by rw [hok.size]; omega
  have hne : j' ≠ j := fun h => hok.ne h.symm
  have hsome : (ir.redrawOf j).isSome = true := by rw [hj]; rfl
  let P : ℕ × ℕ → ChallengeEvent (I (ir.chalField j)).K := fun tg =>
    ir.groupEvent (ir.reader e) (ir.chalField j) tg.1 tg.2
  let E₁ : ℕ × ℕ → ir.ChalVal I j → Prop := fun tg x =>
    (P tg).BadAt ((I (ir.chalField j)).samplerVal _ (x ⟨0, h0⟩))
  let E₂ : ℕ × ℕ → ir.ChalVal I j' → Prop := fun tg y =>
    (P tg).BadAt (castElt ((I (ir.chalField j')).samplerVal _ (y ⟨0, h0'⟩)))
  have hsub : ∀ c : ir.ChalVal I j × ir.ChalVal I j',
      ir.RealEvent j ((e.setChal j c.1).setChal j' c.2) →
        ∃ tg ∈ ir.realGroups j, E₁ tg c.1 ∧ E₂ tg c.2 := by
    rintro c (⟨t, ht, hat, g, hg, h1, h2⟩ | hm)
    · have hpoly : ir.groupEvent (ir.reader ((e.setChal j c.1).setChal j' c.2)) (ir.chalField j)
          t g = P (t, g) := by
        rw [groupEvent_setChal_of_readsEarly hv.early hsome hs ht hat hg hok.phase,
          groupEvent_setChal_of_readsEarly hv.early hsome hs ht hat hg rfl]
      have hc1 : ((e.setChal j c.1).setChal j' c.2).chal j 0 =
          (I (ir.chalField j)).samplerVal _ (c.1 ⟨0, h0⟩) := by
        simp only [Env.setChal, Function.update_of_ne hne.symm]
        exact setChal_chal_zero e c.1 h0
      have hc2 : ((e.setChal j c.1).setChal j' c.2).chal j' 0 =
          (I (ir.chalField j')).samplerVal _ (c.2 ⟨0, h0'⟩) :=
        setChal_chal_zero _ c.2 h0'
      refine ⟨(t, g), mem_realGroups.2 ⟨ht, hat, hg⟩, ?_, ?_⟩
      · rw [hpoly, hc1] at h1
        exact h1
      · have h2' := h2 j' hj
        rwa [hpoly, hc2] at h2'
    · exact absurd hm (hnoMac (hv.redraws.lookupNoMac j hjl j' hj hs) _)
  let ε : ℕ × ℕ → ℝ≥0 := fun tg =>
    (((P tg).deg : ℕ) : ℝ≥0) / (Fintype.card (I (ir.chalField j)).K - ir.tmaxOf j : ℕ)
  have h₁ : ∀ tg, Pr[x ← ir.ChalVal I j : E₁ tg x] ≤ ε tg := fun tg => by
    have h := probUniform_exists_badAt_lookupCoord_le (j := j) hI rfl hfl hsA hsz hch [tg] P
    simpa only [E₁, ε, List.mem_singleton, exists_eq_left, castElt_self, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero] using h
  have h₂ : ∀ tg, Pr[y ← ir.ChalVal I j' : E₂ tg y] ≤ ε tg := fun tg => by
    have h := probUniform_exists_badAt_lookupCoord_le (j := j') hI hok.field hfl
      (hok.sampler.trans hsA) hok.size hch [tg] P
    simpa only [E₂, ε, List.mem_singleton, exists_eq_left, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero] using h
  have key : ∀ l : List (ℕ × ℕ),
      Pr[c ← ir.ChalVal I j × ir.ChalVal I j' : ∃ tg ∈ l, E₁ tg c.1 ∧ E₂ tg c.2] ≤
        (((l.map fun tg => ε tg ^ 2).sum : ℝ≥0) : ℝ≥0∞) := by
    intro l
    induction l with
    | nil => exact hempty _ (fun c ⟨tg, htg, _⟩ => by cases htg) _
    | cons tg l ih =>
      simp only [List.mem_cons, exists_eq_or_imp, List.map_cons, List.sum_cons]
      refine probUniform_or_le_add ?_ ih
      rw [sq]
      exact probUniform_prod_and_le (h₁ tg) (h₂ tg)
  refine le_trans (MeasureTheory.measure_mono fun c hc => hsub c hc) ((key _).trans ?_)
  rw [realError_of_redraw hj, realErrorTerms, hv.redraws.lookupNoMac j hjl j' hj hs,
    List.map_nil, List.append_nil, List.map_map]
  refine ENNReal.coe_le_coe.2 (le_of_eq (congrArg List.sum (List.map_congr_left fun tg _ => ?_)))
  simp only [Function.comp_apply, ε, P, groupEvent_deg]

end

end GordieHowe.RealizedProgram
