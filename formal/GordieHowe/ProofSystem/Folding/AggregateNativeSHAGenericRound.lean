-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAGenericRefine
public import GordieHowe.ProofSystem.Folding.AggregateNativeSHARoundReplay

@[expose] public section

namespace GordieHowe.Folding.AggregateNativeSHAGenericRound

open AggregateNativeSHASchedule AggregateNativeSHAGenericSchedule
open AggregateNativeSHAGenericRefine AggregateNativeSHAWordRefine
open AggregateNativeSHARoundRefine AggregateNativeSHAExpansionRefine
open AggregateNativeSHARoundReplay

private theorem array_get_bang {α : Type _} [Inhabited α] (xs : Array α) (i : ℕ)
    (hi : i < xs.size) : xs[i] = xs[i]! := by
  rw [Array.getElem_eq_getD default, Array.getElem!_eq_getD]

private theorem xWire_eq (a : AddRecord) : xWire a = arrayWire a.x := rfl
private theorem yWire_eq (a : AddRecord) : yWire a = arrayWire a.y := rfl
private theorem outWire_eq (a : AddRecord) : outWire a = arrayWire a.out := rfl
private theorem carryWire_eq (a : AddRecord) : carryWire a = arrayWire a.carries := rfl

theorem round_rows (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hnormal : b.normalCheckAll = true)
    (hcalls : b.callsCheck t = true)
    (hhelper : helperCheck slot n b = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < b.rounds.size) :
    let r := b.rounds[j]
    RoundRows v (wires r b) := by
  let b' := b
  let r := b'.rounds[j]
  have hl := helper_round_layout slot n b' hhelper j hj
  rcases hl with ⟨_,_,hadd,hsigma,hchoice,hmajority,
    hsgx,hsa,hsb,hsc,hshift,
    hche,hchf,hchg,hma,hmb,hmc,
    ha0x,ha0y,ha1x,ha1y,ha2x,ha2y,ha3x,ha3y,
    hsg1x,hs1a,hs1b,hs1c,hs1shift,
    ha4x,ha4y,ha5x,ha5y,ha6x,ha6y,_⟩
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] at hsgx hsa hsb hsc hshift hche hchf hchg hma hmb hmc ha0x ha0y ha1x ha1y ha2x ha2y ha3x ha3y hsg1x hs1a hs1b hs1c hs1shift ha4x ha4y ha5x ha5y ha6x ha6y
  change r.addStart + 7 ≤ b'.adds.size at hadd
  change r.sigmaStart + 2 ≤ b'.sigmas.size at hsigma
  change r.choiceIndex < b'.choices.size at hchoice
  change r.majorityIndex < b'.majorities.size at hmajority
  have hs0 := sigma_rows b' t htrace hnormal hcalls v hone hzero hbase hrows
    r.sigmaStart (by dsimp [r, b'] at hsigma ⊢; omega)
    (helper_sigma_layout slot n b' hhelper r.sigmaStart
      (by dsimp [r, b'] at hsigma ⊢; omega))
  have hs1 := sigma_rows b' t htrace hnormal hcalls v hone hzero hbase hrows
    (r.sigmaStart+1) (by dsimp [r, b'] at hsigma ⊢; omega)
    (helper_sigma_layout slot n b' hhelper (r.sigmaStart+1)
      (by dsimp [r, b'] at hsigma ⊢; omega))
  have hch := choice_rows b' t htrace hnormal hcalls v hone hzero hbase hrows
    r.choiceIndex (by dsimp [r, b'] at hchoice ⊢; omega)
    (helper_choice_layout slot n b' hhelper r.choiceIndex
      (by dsimp [r, b'] at hchoice ⊢; omega))
  have hmj := majority_rows b' t htrace hnormal hcalls v hone hzero hbase hrows
    r.majorityIndex (by dsimp [r, b'] at hmajority ⊢; omega)
    (helper_majority_layout slot n b' hhelper r.majorityIndex
      (by dsimp [r, b'] at hmajority ⊢; omega))
  have hsig0 := array_get_bang b'.sigmas r.sigmaStart (by omega)
  have hsig1 := array_get_bang b'.sigmas (r.sigmaStart+1) (by omega)
  have hchbang := array_get_bang b'.choices r.choiceIndex hchoice
  have hmjbang := array_get_bang b'.majorities r.majorityIndex hmajority
  dsimp [b', r] at hsig0 hsig1 hchbang hmjbang
  simp only [hsig0] at hs0
  simp only [hsig1] at hs1
  simp only [hchbang] at hch
  simp only [hmjbang] at hmj
  have had (k : Fin 7) :
      let ar := b'.adds[r.addStart+k.val]!
      AddRows v (arrayWire ar.x) (arrayWire ar.y)
        (arrayWire ar.out) (arrayWire ar.carries) := by
    have hk : r.addStart + k.val < b'.adds.size := by omega
    have hr := add_rows b' t htrace hnormal hcalls v hone hzero hbase hrows
      (r.addStart+k.val) hk
      (helper_add_layout slot n b' hhelper (r.addStart+k.val) hk)
    dsimp [b', r] at hr ⊢
    simpa only [xWire_eq, yWire_eq, outWire_eq, carryWire_eq,
      Array.getElem_eq_getD default, Array.getElem!_eq_getD,
      Array.getD_eq_getD_getElem?] using hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hx : (b'.sigmas[r.sigmaStart]).x = r.input[4]! := by
      rw [array_get_bang b'.sigmas r.sigmaStart (by omega)]
      simpa [b', r, Nat.add_zero, Array.getElem_eq_getD default, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hsgx
    have ha : (b'.sigmas[r.sigmaStart]).a = 6 := by
      rw [array_get_bang b'.sigmas r.sigmaStart (by omega)]
      simpa [b', r, Nat.add_zero, Array.getElem_eq_getD default, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hsa
    have hb : (b'.sigmas[r.sigmaStart]).b = 11 := by
      rw [array_get_bang b'.sigmas r.sigmaStart (by omega)]
      simpa [b', r, Nat.add_zero, Array.getElem_eq_getD default, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hsb
    have hc : (b'.sigmas[r.sigmaStart]).c = 25 := by
      rw [array_get_bang b'.sigmas r.sigmaStart (by omega)]
      simpa [b', r, Nat.add_zero, Array.getElem_eq_getD default, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hsc
    have hf : (b'.sigmas[r.sigmaStart]).shift = false := by
      rw [array_get_bang b'.sigmas r.sigmaStart (by omega)]
      simpa [b', r, Nat.add_zero, Array.getElem_eq_getD default, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hshift
    dsimp [b', r] at hx ha hb hc hf hs0
    simp only [hx, ha, hb, hc, hf] at hs0
    simpa [wires, b', r, Array.getElem_eq_getD default,
      Array.getElem!_eq_getD] using hs0
  · have he : (b'.choices[r.choiceIndex]).e = r.input[4]! := by
      rw [array_get_bang b'.choices r.choiceIndex hchoice]
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hche
    have hf : (b'.choices[r.choiceIndex]).f = r.input[5]! := by
      rw [array_get_bang b'.choices r.choiceIndex hchoice]
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hchf
    have hg : (b'.choices[r.choiceIndex]).g = r.input[6]! := by
      rw [array_get_bang b'.choices r.choiceIndex hchoice]
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hchg
    dsimp [b', r] at he hf hg hch
    simp only [he, hf, hg] at hch
    simpa [wires, b', r, Array.getElem_eq_getD default,
      Array.getElem!_eq_getD] using hch
  · have ha : (b'.majorities[r.majorityIndex]).a = r.input[0]! := by
      rw [array_get_bang b'.majorities r.majorityIndex hmajority]
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hma
    have hb : (b'.majorities[r.majorityIndex]).b = r.input[1]! := by
      rw [array_get_bang b'.majorities r.majorityIndex hmajority]
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hmb
    have hc : (b'.majorities[r.majorityIndex]).c = r.input[2]! := by
      rw [array_get_bang b'.majorities r.majorityIndex hmajority]
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hmc
    dsimp [b', r] at ha hb hc hmj
    simp only [ha, hb, hc] at hmj
    simpa [wires, b', r, Array.getElem_eq_getD default,
      Array.getElem!_eq_getD] using hmj
  · have h := had 0
    have hx : (b'.adds[r.addStart]!).x = r.input[7]! := by
      simpa [b', r, Nat.add_zero, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha0x
    have hy : (b'.adds[r.addStart]!).y = (b'.sigmas[r.sigmaStart]!).out := by
      simpa [b', r, Nat.add_zero, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha0y
    dsimp [b', r] at h hx hy
    simp only [hx, hy] at h
    simpa [wires, b', r, Array.getElem!_eq_getD] using h

  · have h := had 1
    have hx : (b'.adds[r.addStart+1]!).x = r.constant := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha1x
    have hy : (b'.adds[r.addStart+1]!).y = r.word := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha1y
    dsimp [b', r] at h hx hy
    simp only [hx, hy] at h
    simpa [wires, b', r, Array.getElem!_eq_getD] using h
  · have h := had 2
    have hx : (b'.adds[r.addStart+2]!).x = (b'.choices[r.choiceIndex]!).out := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha2x
    have hy : (b'.adds[r.addStart+2]!).y = (b'.adds[r.addStart+1]!).out := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha2y
    dsimp [b', r] at h hx hy
    simp only [hx, hy] at h
    simpa [wires, b', r, Array.getElem!_eq_getD] using h
  · have h := had 3
    have hx : (b'.adds[r.addStart+3]!).x = (b'.adds[r.addStart]!).out := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha3x
    have hy : (b'.adds[r.addStart+3]!).y = (b'.adds[r.addStart+2]!).out := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha3y
    dsimp [b', r] at h hx hy
    simp only [hx, hy] at h
    simpa [wires, b', r, Array.getElem!_eq_getD] using h
  · have hx : (b'.sigmas[r.sigmaStart+1]).x = r.input[0]! := by
      rw [array_get_bang b'.sigmas (r.sigmaStart+1) (by omega)]
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hsg1x
    have ha : (b'.sigmas[r.sigmaStart+1]).a = 2 := by
      rw [array_get_bang b'.sigmas (r.sigmaStart+1) (by omega)]
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs1a
    have hb : (b'.sigmas[r.sigmaStart+1]).b = 13 := by
      rw [array_get_bang b'.sigmas (r.sigmaStart+1) (by omega)]
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs1b
    have hc : (b'.sigmas[r.sigmaStart+1]).c = 22 := by
      rw [array_get_bang b'.sigmas (r.sigmaStart+1) (by omega)]
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs1c
    have hf : (b'.sigmas[r.sigmaStart+1]).shift = false := by
      rw [array_get_bang b'.sigmas (r.sigmaStart+1) (by omega)]
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs1shift
    dsimp [b', r] at hx ha hb hc hf hs1
    simp only [hx, ha, hb, hc, hf] at hs1
    simpa [wires, b', r, Array.getElem_eq_getD default,
      Array.getElem!_eq_getD] using hs1
  · have h := had 4
    have hx : (b'.adds[r.addStart+4]!).x = (b'.sigmas[r.sigmaStart+1]!).out := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha4x
    have hy : (b'.adds[r.addStart+4]!).y = (b'.majorities[r.majorityIndex]!).out := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha4y
    dsimp [b', r] at h hx hy
    simp only [hx, hy] at h
    simpa [wires, b', r, Array.getElem!_eq_getD] using h
  · have h := had 5
    have hx : (b'.adds[r.addStart+5]!).x = r.input[3]! := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha5x
    have hy : (b'.adds[r.addStart+5]!).y = (b'.adds[r.addStart+3]!).out := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha5y
    dsimp [b', r] at h hx hy
    simp only [hx, hy] at h
    simpa [wires, b', r, Array.getElem!_eq_getD] using h
  · have h := had 6
    have hx : (b'.adds[r.addStart+6]!).x = (b'.adds[r.addStart+3]!).out := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha6x
    have hy : (b'.adds[r.addStart+6]!).y = (b'.adds[r.addStart+4]!).out := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha6y
    dsimp [b', r] at h hx hy
    simp only [hx, hy] at h
    simpa [wires, b', r, Array.getElem!_eq_getD] using h

end GordieHowe.Folding.AggregateNativeSHAGenericRound
