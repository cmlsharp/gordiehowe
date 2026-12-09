-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAGenericSchedule
public import GordieHowe.ProofSystem.Folding.AggregateNativeSHARoundRefine

@[expose] public section

/-! Local physical SHA helper consequences for a variable-block replay.
All row premises are on the actual matched native trace. -/

namespace GordieHowe.Folding.AggregateNativeSHAGenericRefine

open AggregateNativeSHASchedule AggregateNativeSHAGenericSchedule
open AggregateNativeSHAWordRefine AggregateNativeSHARoundRefine

theorem helper_adds (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (h : helperCheck slot n b = true) : b.addsCheck = true := by
  simp only [helperCheck, Bool.and_eq_true] at h
  tauto

theorem helper_add_layout (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (h : helperCheck slot n b = true) (j : ℕ) (hj : j < b.adds.size) :
    (b.adds[j]).Layout b := by
  have ha := Array.all_eq_true.mp (helper_adds slot n b h) j hj
  simpa only [Builder.addsCheck, AddRecord.shapeCheck,
    decide_eq_true_eq] using ha

theorem helper_sigma_layout (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (h : helperCheck slot n b = true) (j : ℕ) (hj : j < b.sigmas.size) :
    (b.sigmas[j]).Layout b := by
  have hh : b.sigmas.all (fun r => r.shapeCheck b) = true := by
    simp only [helperCheck, Bool.and_eq_true] at h
    tauto
  have hs := Array.all_eq_true.mp hh j hj
  simpa only [SigmaRecord.shapeCheck, decide_eq_true_eq] using hs

theorem helper_choice_layout (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (h : helperCheck slot n b = true) (j : ℕ) (hj : j < b.choices.size) :
    (b.choices[j]).Layout b := by
  have hh : b.choices.all (fun r => r.shapeCheck b) = true := by
    simp only [helperCheck, Bool.and_eq_true] at h
    tauto
  have hs := Array.all_eq_true.mp hh j hj
  simpa only [ChoiceRecord.shapeCheck, decide_eq_true_eq] using hs

theorem helper_majority_layout (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (h : helperCheck slot n b = true) (j : ℕ) (hj : j < b.majorities.size) :
    (b.majorities[j]).Layout b := by
  have hh : b.majorities.all (fun r => r.shapeCheck b) = true := by
    simp only [helperCheck, Bool.and_eq_true] at h
    tauto
  have hs := Array.all_eq_true.mp hh j hj
  simpa only [MajorityRecord.shapeCheck, decide_eq_true_eq] using hs

theorem helper_round_layout (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (h : helperCheck slot n b = true) (j : ℕ) (hj : j < b.rounds.size) :
    (b.rounds[j]).LayoutWith (messageWordsFrom slot) b := by
  have hh : b.rounds.all
      (fun r => decide (r.LayoutWith (messageWordsFrom slot) b)) = true := by
    simp only [helperCheck, Bool.and_eq_true] at h
    tauto
  have hs := Array.all_eq_true.mp hh j hj
  simpa only [decide_eq_true_eq] using hs

theorem helper_expansion_layout (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (h : helperCheck slot n b = true) (j : ℕ) (hj : j < b.expansions.size) :
    (b.expansions[j]).Layout b := by
  have hh : b.expansions.all (fun r => r.shapeCheck b) = true := by
    simp only [helperCheck, Bool.and_eq_true] at h
    tauto
  have hs := Array.all_eq_true.mp hh j hj
  simpa only [ExpansionRecord.shapeCheck, decide_eq_true_eq] using hs

theorem helper_feed_layout (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (h : helperCheck slot n b = true) (j : ℕ) (hj : j < b.feeds.size) :
    (b.feeds[j]).Layout b := by
  have hh : b.feeds.all (fun r => r.shapeCheck b) = true := by
    simp only [helperCheck, Bool.and_eq_true] at h
    tauto
  have hs := Array.all_eq_true.mp hh j hj
  simpa only [FeedRecord.shapeCheck, decide_eq_true_eq] using hs

theorem call_value_bang (b : Builder) (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hnormal : b.normalCheckAll = true)
    (hcalls : b.callsCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (k : ℕ) (hk : k < b.calls.size) :
    v b.calls[k]!.out = AggregateNativeSHAGates.bit
      (AggregateNativeSHAEmitter.gateBool
        (AggregateNativeSHAEmitter.extractedBits v) b.calls[k]!.raw) := by
  have hv := call_value b t htrace hnormal hcalls v hone hzero
    hbase hrows k hk
  simpa [Array.getElem_eq_getD default, Array.getElem!_eq_getD] using hv

theorem add_rows (b : Builder) (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hnormal : b.normalCheckAll = true)
    (hcalls : b.callsCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < b.adds.size)
    (hl : (b.adds[j]).Layout b) :
    let r := b.adds[j]
    AddRows v (xWire r) (yWire r) (outWire r) (carryWire r) := by
  let r := b.adds[j]
  rcases hl with ⟨hx,hy,ho,hc,hsz,hcz,hinit,hsum,hcarry⟩
  have hb0 : AggregateNativeSHAEmitter.extractedBits v 0 = true := by
    simp [AggregateNativeSHAEmitter.extractedBits, hone]
  constructor
  · simpa [carryWire, hinit] using hzero
  · intro i
    obtain ⟨hidx,hraw,hout⟩ := hsum i
    have hv := call_value_bang b t htrace hnormal hcalls
      v hone hzero hbase hrows (r.sumCalls[i.val]!) hidx
    dsimp [r] at hv
    rw [hraw, hout] at hv
    rw [AggregateNativeSHANormalize.gateBool_sum _ hb0] at hv
    simpa [r, xWire, yWire, outWire, carryWire, bitsOf] using hv
  · intro i
    obtain ⟨hidx,hraw,hout⟩ := hcarry i
    have hv := call_value_bang b t htrace hnormal hcalls
      v hone hzero hbase hrows (r.carryCalls[i.val]!) hidx
    dsimp [r] at hv
    rw [hraw, hout] at hv
    rw [AggregateNativeSHANormalize.gateBool_carry] at hv
    simpa [r, xWire, yWire, outWire, carryWire, bitsOf] using hv

theorem add_word (b : Builder) (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hnormal : b.normalCheckAll = true)
    (hcalls : b.callsCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < b.adds.size)
    (hl : (b.adds[j]).Layout b) :
    let r := b.adds[j]
    wireBV v (outWire r) = wireBV v (xWire r) + wireBV v (yWire r) := by
  let r := b.adds[j]
  exact add_word_eq_reference v (xWire r) (yWire r) (outWire r)
    (carryWire r) (add_rows b t htrace hnormal hcalls
      v hone hzero hbase hrows j hj hl)

theorem sigma_rows (b : Builder) (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hnormal : b.normalCheckAll = true)
    (hcalls : b.callsCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < b.sigmas.size)
    (hl : (b.sigmas[j]).Layout b) :
    let r := b.sigmas[j]
    AggregateNativeSHAWordRefine.SigmaRows v (arrayWire r.x) (arrayWire r.out)
      ⟨r.a, hl.2.2.2.1⟩ ⟨r.b, hl.2.2.2.2.1⟩
      ⟨r.c, hl.2.2.2.2.2.1⟩ r.shift := by
  let r := b.sigmas[j]
  rcases hl with ⟨hx,ho,hc,ha,hb,hcc,hper⟩
  have hb0 : AggregateNativeSHAEmitter.extractedBits v 0 = true := by
    simp [AggregateNativeSHAEmitter.extractedBits, hone]
  have hb1 : AggregateNativeSHAEmitter.extractedBits v 1 = false := by
    simp [AggregateNativeSHAEmitter.extractedBits, hzero]
  constructor
  intro i
  obtain ⟨hidx,hraw,hout⟩ := hper i
  have hv := call_value_bang b t htrace hnormal hcalls
    v hone hzero hbase hrows (r.calls[i.val]!) hidx
  dsimp [r] at hv
  rw [hraw,hout] at hv
  have hsem := AggregateNativeSHAWordRefine.sigma_raw_semantics
    (AggregateNativeSHAEmitter.extractedBits v)
    hb0 hb1 r.x ⟨r.a,ha⟩ ⟨r.b,hb⟩ ⟨r.c,hcc⟩ r.shift i
  rw [hsem] at hv
  simpa [r, arrayWire, bitsOf] using hv

theorem choice_rows (b : Builder) (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hnormal : b.normalCheckAll = true)
    (hcalls : b.callsCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < b.choices.size)
    (hl : (b.choices[j]).Layout b) :
    let r := b.choices[j]
    ChoiceRows v (arrayWire r.e) (arrayWire r.f) (arrayWire r.g)
      (arrayWire r.out) := by
  let r := b.choices[j]
  rcases hl with ⟨he,hf,hg,ho,hc,hper⟩
  have hb0 : AggregateNativeSHAEmitter.extractedBits v 0 = true := by
    simp [AggregateNativeSHAEmitter.extractedBits, hone]
  constructor
  intro i
  obtain ⟨hidx,hraw,hout⟩ := hper i
  have hv := call_value_bang b t htrace hnormal hcalls
    v hone hzero hbase hrows (r.calls[i.val]!) hidx
  dsimp [r] at hv
  rw [hraw,hout] at hv
  rw [AggregateNativeSHANormalize.gateBool_choice _ hb0] at hv
  simpa [r, arrayWire, bitsOf] using hv

theorem majority_rows (b : Builder) (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hnormal : b.normalCheckAll = true)
    (hcalls : b.callsCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < b.majorities.size)
    (hl : (b.majorities[j]).Layout b) :
    let r := b.majorities[j]
    MajorityRows v (arrayWire r.a) (arrayWire r.b) (arrayWire r.c)
      (arrayWire r.out) := by
  let r := b.majorities[j]
  rcases hl with ⟨ha,hb,hc,ho,hcalls',hper⟩
  constructor
  intro i
  obtain ⟨hidx,hraw,hout⟩ := hper i
  have hv := call_value_bang b t htrace hnormal hcalls
    v hone hzero hbase hrows (r.calls[i.val]!) hidx
  dsimp [r] at hv
  rw [hraw,hout] at hv
  rw [AggregateNativeSHANormalize.gateBool_carry] at hv
  simpa [r, arrayWire, bitsOf] using hv

end GordieHowe.Folding.AggregateNativeSHAGenericRefine
