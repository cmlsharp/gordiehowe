-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAStateRefine

@[expose] public section

namespace GordieHowe.Folding.AggregateNativeSHAWordSchedule

open AggregateNativeSHAWordRefine AggregateNativeSHAExpansionRefine

def physicalWord (v : ℕ → GF2_256) (block : Fin 2) (t : ℕ) : BitVec 32 :=
  AggregateNativeSHAExpansionReplay.physicalWordNat v (64*block.val+t)

structure ScheduleSpec (v : ℕ → GF2_256) (block : Fin 2)
    (W : ℕ → BitVec 32) : Prop where
  initial : ∀ t : ℕ, (ht : t < 16) →
    W t = AggregateNativeSHAInputReplay.referenceWord v block ⟨t, ht⟩
  expanded : ∀ t : ℕ, 16 ≤ t → t < 64 →
    W t = (W (t-16) + smallSigma0 (W (t-15))) +
      (W (t-7) + smallSigma1 (W (t-2)))

theorem physical_schedule_spec (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (block : Fin 2) :
    ScheduleSpec v block (physicalWord v block) := by
  constructor
  · intro j hj
    exact AggregateNativeSHAInputReplay.physical_initial_schedule_word
      t hall v hone hzero block ⟨j,hj⟩
  · intro j hlo hhi
    let n := 48*block.val + (j-16)
    have hn : n < 96 := by
      have hb := block.isLt
      dsimp [n]
      omega
    have hdiv : n / 48 = block.val := by
      have hb := block.isLt
      dsimp [n]
      omega
    have hmod : n % 48 = j-16 := by
      have hb := block.isLt
      dsimp [n]
      omega
    have hs := AggregateNativeSHAExpansionReplay.physical_schedule_step
      t htrace hall v hone hzero hbase hrows ⟨n,hn⟩
    dsimp only at hs
    rw [hdiv,hmod] at hs
    have hk : block.val*64 + 16 + (j-16) = 64*block.val+j := by omega
    have h16 : (block.val*64 + 16 + (j-16))-16 =
        64*block.val+(j-16) := by omega
    have h15 : (block.val*64 + 16 + (j-16))-15 =
        64*block.val+(j-15) := by omega
    have h7 : (block.val*64 + 16 + (j-16))-7 =
        64*block.val+(j-7) := by omega
    have h2 : (block.val*64 + 16 + (j-16))-2 =
        64*block.val+(j-2) := by omega
    rw [h16,h15,h7,h2,hk] at hs
    exact hs

theorem ScheduleSpec.eq_on (v : ℕ → GF2_256) (block : Fin 2)
    (W X : ℕ → BitVec 32) (hW : ScheduleSpec v block W)
    (hX : ScheduleSpec v block X) :
    ∀ t : ℕ, t < 64 → W t = X t := by
  intro t
  induction t using Nat.strong_induction_on with
  | h t ih =>
      intro ht
      by_cases hsmall : t < 16
      · rw [hW.initial t hsmall, hX.initial t hsmall]
      · have hlarge : 16 ≤ t := by omega
        rw [hW.expanded t hlarge ht, hX.expanded t hlarge ht]
        rw [ih (t-16) (by omega) (by omega),
          ih (t-15) (by omega) (by omega),
          ih (t-7) (by omega) (by omega),
          ih (t-2) (by omega) (by omega)]

end GordieHowe.Folding.AggregateNativeSHAWordSchedule
