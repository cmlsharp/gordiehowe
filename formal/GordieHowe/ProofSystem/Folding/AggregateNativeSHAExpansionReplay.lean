-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHARoundReplay

@[expose] public section

namespace GordieHowe.Folding.AggregateNativeSHAExpansionReplay

open AggregateNativeSHAWordRefine AggregateNativeSHAExpansionRefine

private theorem array_get_bang {α : Type _} [Inhabited α] (xs : Array α) (j : ℕ)
    (hj : j < xs.size) : xs[j] = xs[j]! := by
  rw [Array.getElem_eq_getD default, Array.getElem!_eq_getD]

def wires (r : AggregateNativeSHASchedule.ExpansionRecord)
    (b : AggregateNativeSHASchedule.Builder) : ExpansionWires :=
  let ad := fun i : ℕ => b.adds[r.addStart+i]!
  let sg := fun i : ℕ => b.sigmas[r.sigmaStart+i]!
  { w16 := arrayWire r.w16, w15 := arrayWire r.w15,
    w7 := arrayWire r.w7, w2 := arrayWire r.w2,
    s0 := arrayWire (sg 0).out, left := arrayWire (ad 0).out,
    s1 := arrayWire (sg 1).out, right := arrayWire (ad 1).out,
    out := arrayWire r.out, carryLeft := arrayWire (ad 0).carries,
    carryRight := arrayWire (ad 1).carries,
    carryOut := arrayWire (ad 2).carries }

private theorem xEq (a : AggregateNativeSHASchedule.AddRecord) :
    xWire a = arrayWire a.x := rfl
private theorem yEq (a : AggregateNativeSHASchedule.AddRecord) :
    yWire a = arrayWire a.y := rfl
private theorem outEq (a : AggregateNativeSHASchedule.AddRecord) :
    outWire a = arrayWire a.out := rfl
private theorem carryEq (a : AggregateNativeSHASchedule.AddRecord) :
    carryWire a = arrayWire a.carries := rfl

theorem expansion_rows (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < AggregateNativeSHASchedule.replay.2.expansions.size) :
    let r := AggregateNativeSHASchedule.replay.2.expansions[j]
    ExpansionRows v (wires r AggregateNativeSHASchedule.replay.2) := by
  let b := AggregateNativeSHASchedule.replay.2
  let r := b.expansions[j]
  have hl := AggregateNativeSHASchedule.allCheck_expansion_layout t hall j hj
  rcases hl with ⟨hadd,hsigma,hs0x,hs0a,hs0b,hs0c,hs0shift,
    ha0x,ha0y,hs1x,hs1a,hs1b,hs1c,hs1shift,
    ha1x,ha1y,ha2x,ha2y,hout⟩
  have hsigma' : r.sigmaStart + 2 ≤ b.sigmas.size := by
    simpa [b, r] using hsigma
  have hadd' : r.addStart + 3 ≤ b.adds.size := by
    simpa [b, r] using hadd
  have hs0 := replay_sigma_rows t htrace hall v hone hzero hbase hrows
    r.sigmaStart (by dsimp [b, r] at hsigma' ⊢; omega)
  have hs1 := replay_sigma_rows t htrace hall v hone hzero hbase hrows
    (r.sigmaStart+1) (by dsimp [b, r] at hsigma' ⊢; omega)
  have hfull := AggregateNativeSHASchedule.allCheck_full t hall
  have had (k : Fin 3) :
      let ar := b.adds[r.addStart+k.val]!
      AddRows v (arrayWire ar.x) (arrayWire ar.y)
        (arrayWire ar.out) (arrayWire ar.carries) := by
    have hk : r.addStart+k.val < b.adds.size := by omega
    have hr := replay_add_rows t htrace hfull v hone hzero hbase hrows
      (r.addStart+k.val) hk
    dsimp [b, r] at hr ⊢
    simpa only [xEq, yEq, outEq, carryEq,
      Array.getElem_eq_getD default, Array.getElem!_eq_getD,
      Array.getD_eq_getD_getElem?] using hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hx : (b.sigmas[r.sigmaStart]).x = r.w15 := by
      simpa [b, r, Nat.add_zero, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs0x
    have ha : (b.sigmas[r.sigmaStart]).a = 7 := by
      simpa [b, r, Nat.add_zero, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs0a
    have hb : (b.sigmas[r.sigmaStart]).b = 18 := by
      simpa [b, r, Nat.add_zero, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs0b
    have hc : (b.sigmas[r.sigmaStart]).c = 3 := by
      simpa [b, r, Nat.add_zero, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs0c
    have hf : (b.sigmas[r.sigmaStart]).shift = true := by
      simpa [b, r, Nat.add_zero, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs0shift
    dsimp [b, r] at hx ha hb hc hf hs0
    simp only [hx, ha, hb, hc, hf] at hs0
    simpa [wires, b, r, Array.getElem_eq_getD default,
      Array.getElem!_eq_getD] using hs0
  · have h := had 0
    have hx : (b.adds[r.addStart]!).x = r.w16 := by
      simpa [b, r, Nat.add_zero, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha0x
    have hy : (b.adds[r.addStart]!).y = (b.sigmas[r.sigmaStart]!).out := by
      simpa [b, r, Nat.add_zero, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha0y
    dsimp [b, r] at h hx hy
    simp only [hx, hy] at h
    simpa [wires, b, r, Array.getElem!_eq_getD] using h
  · have hx : (b.sigmas[r.sigmaStart+1]).x = r.w2 := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs1x
    have ha : (b.sigmas[r.sigmaStart+1]).a = 17 := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs1a
    have hb : (b.sigmas[r.sigmaStart+1]).b = 19 := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs1b
    have hc : (b.sigmas[r.sigmaStart+1]).c = 10 := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs1c
    have hf : (b.sigmas[r.sigmaStart+1]).shift = true := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs1shift
    dsimp [b, r] at hx ha hb hc hf hs1
    simp only [hx, ha, hb, hc, hf] at hs1
    simpa [wires, b, r, Array.getElem_eq_getD default,
      Array.getElem!_eq_getD] using hs1
  · have h := had 1
    have hx : (b.adds[r.addStart+1]!).x = r.w7 := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha1x
    have hy : (b.adds[r.addStart+1]!).y =
        (b.sigmas[r.sigmaStart+1]!).out := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha1y
    dsimp [b, r] at h hx hy
    simp only [hx, hy] at h
    simpa [wires, b, r, Array.getElem!_eq_getD] using h
  · have h := had 2
    have hx : (b.adds[r.addStart+2]!).x =
        (b.adds[r.addStart]!).out := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha2x
    have hy : (b.adds[r.addStart+2]!).y =
        (b.adds[r.addStart+1]!).out := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha2y
    have ho : r.out = (b.adds[r.addStart+2]!).out := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hout
    dsimp [b, r] at h hx hy ho
    simp only [hx, hy, ← ho] at h
    simpa [wires, b, r, Array.getElem!_eq_getD] using h

theorem physical_expansion_eq_reference (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < AggregateNativeSHASchedule.replay.2.expansions.size) :
    let w := wires (AggregateNativeSHASchedule.replay.2.expansions[j])
      AggregateNativeSHASchedule.replay.2
    wireBV v w.out =
      (wireBV v w.w16 + smallSigma0 (wireBV v w.w15)) +
        (wireBV v w.w7 + smallSigma1 (wireBV v w.w2)) := by
  exact expansion_eq_reference v _
    (expansion_rows t htrace hall v hone hzero hbase hrows j hj)

def physicalWordNat (v : ℕ → GF2_256) (k : ℕ) : BitVec 32 :=
  wireBV v (arrayWire (AggregateNativeSHASchedule.replay.2.rounds[k]!).word)

theorem physical_schedule_step (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (i : Fin 96) :
    let k := (i.val / 48)*64 + 16 + i.val % 48
    physicalWordNat v k =
      (physicalWordNat v (k-16) + smallSigma0 (physicalWordNat v (k-15))) +
      (physicalWordNat v (k-7) + smallSigma1 (physicalWordNat v (k-2))) := by
  let b := AggregateNativeSHASchedule.replay.2
  let e := b.expansions[i.val]!
  let k := (i.val / 48)*64 + 16 + i.val % 48
  have hcount := AggregateNativeSHASchedule.allCheck_expansion_count t hall
  have hj : i.val < b.expansions.size := by
    change i.val < AggregateNativeSHASchedule.replay.2.expansions.size
    rw [hcount]
    exact i.isLt
  have h := physical_expansion_eq_reference t htrace hall v hone hzero
    hbase hrows i.val hj
  have heq : b.expansions[i.val] = e :=
    array_get_bang b.expansions i.val hj
  have hw := AggregateNativeSHASchedule.allCheck_expansion_word t hall i
  have hp := AggregateNativeSHASchedule.allCheck_expansion_prior t hall i
  dsimp only [physicalWordNat] at ⊢
  dsimp only at h hw hp ⊢
  rw [heq] at h
  simp only [wires] at h
  rcases hp with ⟨h16,h15,h7,h2⟩
  rw [← hw] at h
  rw [h16,h15,h7,h2] at h
  exact h

end GordieHowe.Folding.AggregateNativeSHAExpansionReplay
