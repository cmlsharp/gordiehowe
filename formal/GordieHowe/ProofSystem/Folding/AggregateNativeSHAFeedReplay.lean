-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAExpansionReplay

@[expose] public section

namespace GordieHowe.Folding.AggregateNativeSHAFeedReplay

open AggregateNativeSHAWordRefine

private theorem array_get_bang {α : Type _} [Inhabited α] (xs : Array α) (i : ℕ)
    (hi : i < xs.size) : xs[i] = xs[i]! := by
  rw [Array.getElem_eq_getD default, Array.getElem!_eq_getD]

private theorem xEq (a : AggregateNativeSHASchedule.AddRecord) :
    xWire a = arrayWire a.x := rfl
private theorem yEq (a : AggregateNativeSHASchedule.AddRecord) :
    yWire a = arrayWire a.y := rfl
private theorem outEq (a : AggregateNativeSHASchedule.AddRecord) :
    outWire a = arrayWire a.out := rfl

theorem feed_word_eq_reference (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < AggregateNativeSHASchedule.replay.2.feeds.size)
    (i : Fin 8) :
    let r := AggregateNativeSHASchedule.replay.2.feeds[j]
    wireBV v (arrayWire (r.out[i.val]!)) =
      wireBV v (arrayWire (r.pre[i.val]!)) +
        wireBV v (arrayWire (r.input[i.val]!)) := by
  let b := AggregateNativeSHASchedule.replay.2
  let r := b.feeds[j]
  have hl := AggregateNativeSHASchedule.allCheck_feed_layout t hall j hj
  rcases hl with ⟨_,_,_,hbound,hper⟩
  have hbound' : r.addStart + 8 ≤ b.adds.size := by
    simpa [b, r] using hbound
  have hi : r.addStart+i.val < b.adds.size := by omega
  have hv := replay_add_word_eq_reference t htrace
    (AggregateNativeSHASchedule.allCheck_full t hall)
    v hone hzero hbase hrows (r.addStart+i.val) hi
  have hb := array_get_bang b.adds (r.addStart+i.val) hi
  rw [hb] at hv
  dsimp only at hv
  simp only [xEq, yEq, outEq] at hv
  obtain ⟨hx,hy,ho⟩ := hper i
  have hx' : (b.adds[r.addStart+i.val]!).x = r.pre[i.val]! := by
    simpa [b, r, Array.getElem_eq_getD default,
      Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hx
  have hy' : (b.adds[r.addStart+i.val]!).y = r.input[i.val]! := by
    simpa [b, r, Array.getElem_eq_getD default,
      Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hy
  have ho' : (b.adds[r.addStart+i.val]!).out = r.out[i.val]! := by
    simpa [b, r, Array.getElem_eq_getD default,
      Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ho
  dsimp [b, r] at hv hx' hy' ho'
  simp only [hx', hy', ho'] at hv
  simpa [b, r, Array.getElem_eq_getD default,
    Array.getElem!_eq_getD] using hv

end GordieHowe.Folding.AggregateNativeSHAFeedReplay
