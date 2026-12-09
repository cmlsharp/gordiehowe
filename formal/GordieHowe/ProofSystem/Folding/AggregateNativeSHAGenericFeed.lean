-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAGenericExpansion
public import GordieHowe.ProofSystem.Folding.AggregateNativeSHABlockRefine

@[expose] public section

namespace GordieHowe.Folding.AggregateNativeSHAGenericFeed

open AggregateNativeSHASchedule AggregateNativeSHAGenericSchedule
open AggregateNativeSHAGenericRefine AggregateNativeSHAWordRefine
open AggregateNativeSHABlockRefine

private theorem array_get_bang {α : Type _} [Inhabited α] (xs : Array α) (i : ℕ)
    (hi : i < xs.size) : xs[i] = xs[i]! := by
  rw [Array.getElem_eq_getD default, Array.getElem!_eq_getD]

theorem feed_word (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hnormal : b.normalCheckAll = true)
    (hcalls : b.callsCheck t = true)
    (hhelper : helperCheck slot n b = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < b.feeds.size) (i : Fin 8) :
    let r := b.feeds[j]
    wireBV v (arrayWire (r.out[i.val]!)) =
      wireBV v (arrayWire (r.pre[i.val]!)) +
        wireBV v (arrayWire (r.input[i.val]!)) := by
  let r := b.feeds[j]
  have hl := helper_feed_layout slot n b hhelper j hj
  rcases hl with ⟨_,_,_,hbound,hper⟩
  have hi : r.addStart+i.val < b.adds.size := by
    dsimp [r] at hbound ⊢
    omega
  have hv := add_word b t htrace hnormal hcalls v hone hzero hbase hrows
    (r.addStart+i.val) hi
    (helper_add_layout slot n b hhelper (r.addStart+i.val) hi)
  have hb := array_get_bang b.adds (r.addStart+i.val) hi
  rw [hb] at hv
  dsimp only at hv
  obtain ⟨hx,hy,ho⟩ := hper i
  have hx' : (b.adds[r.addStart+i.val]!).x = r.pre[i.val]! := by
    simpa [r, Array.getElem_eq_getD default,
      Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hx
  have hy' : (b.adds[r.addStart+i.val]!).y = r.input[i.val]! := by
    simpa [r, Array.getElem_eq_getD default,
      Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hy
  have ho' : (b.adds[r.addStart+i.val]!).out = r.out[i.val]! := by
    simpa [r, Array.getElem_eq_getD default,
      Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ho
  dsimp [r] at hv hx' hy' ho'
  change wireBV v (arrayWire (b.adds[b.feeds[j].addStart+i.val]!).out) =
    wireBV v (arrayWire (b.adds[b.feeds[j].addStart+i.val]!).x) +
      wireBV v (arrayWire (b.adds[b.feeds[j].addStart+i.val]!).y) at hv
  rw [hx', hy', ho'] at hv
  simpa [r, xWire, yWire, outWire, Array.getElem_eq_getD default,
    Array.getElem!_eq_getD] using hv

theorem feed_state (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hnormal : b.normalCheckAll = true)
    (hcalls : b.callsCheck t = true)
    (hhelper : helperCheck slot n b = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < b.feeds.size)
    (initial out : V2WalletHash.SHA256.State)
    (hin : AggregateNativeSHARoundReplay.recordedStateBV v
      (b.feeds[j]).input = AggregateNativeSHAStateRefine.stateBV initial)
    (hpre : AggregateNativeSHARoundReplay.recordedStateBV v
      (b.feeds[j]).pre = AggregateNativeSHAStateRefine.stateBV out) :
    AggregateNativeSHARoundReplay.recordedStateBV v
      (b.feeds[j]).out =
        AggregateNativeSHAStateRefine.stateBV (feedState initial out) := by
  apply Array.ext
  · simp [AggregateNativeSHARoundReplay.recordedStateBV,
      AggregateNativeSHAStateRefine.stateBV]
  · intro i hi
    have hi8 : i < 8 := by
      simpa [AggregateNativeSHARoundReplay.recordedStateBV] using hi
    let fi : Fin 8 := ⟨i, hi8⟩
    have hf := feed_word slot n b t htrace hnormal hcalls hhelper
      v hone hzero hbase hrows j hj fi
    have hin_i := congrArg (fun a : Array (BitVec 32) => a[i]!) hin
    have hpre_i := congrArg (fun a : Array (BitVec 32) => a[i]!) hpre
    interval_cases i <;>
      simp_all [fi, AggregateNativeSHARoundReplay.recordedStateBV,
        AggregateNativeSHAStateRefine.stateBV, feedState,
        UInt32.toBitVec_add]
    all_goals exact add_comm _ _

end GordieHowe.Folding.AggregateNativeSHAGenericFeed
