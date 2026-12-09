-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAGenericRound
public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAExpansionReplay

@[expose] public section

namespace GordieHowe.Folding.AggregateNativeSHAGenericExpansion

open AggregateNativeSHASchedule AggregateNativeSHAGenericSchedule
open AggregateNativeSHAGenericRefine AggregateNativeSHAWordRefine
open AggregateNativeSHAExpansionRefine AggregateNativeSHAExpansionReplay

private theorem xEq (a : AddRecord) : xWire a = arrayWire a.x := rfl
private theorem yEq (a : AddRecord) : yWire a = arrayWire a.y := rfl
private theorem outEq (a : AddRecord) : outWire a = arrayWire a.out := rfl
private theorem carryEq (a : AddRecord) : carryWire a = arrayWire a.carries := rfl

theorem expansion_rows (slot : ℕ → Wire) (n : ℕ) (b : Builder)
    (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hnormal : b.normalCheckAll = true)
    (hcalls : b.callsCheck t = true)
    (hhelper : helperCheck slot n b = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < b.expansions.size) :
    let r := b.expansions[j]
    ExpansionRows v (AggregateNativeSHAExpansionReplay.wires r b) := by
  let b' := b
  let r := b'.expansions[j]
  have hl := helper_expansion_layout slot n b' hhelper j hj
  rcases hl with ⟨hadd,hsigma,hs0x,hs0a,hs0b,hs0c,hs0shift,
    ha0x,ha0y,hs1x,hs1a,hs1b,hs1c,hs1shift,
    ha1x,ha1y,ha2x,ha2y,hout⟩
  have hsigma' : r.sigmaStart + 2 ≤ b'.sigmas.size := by
    simpa [b', r] using hsigma
  have hadd' : r.addStart + 3 ≤ b'.adds.size := by
    simpa [b', r] using hadd
  have hs0 := sigma_rows b' t htrace hnormal hcalls v hone hzero hbase hrows
    r.sigmaStart (by dsimp [b', r] at hsigma' ⊢; omega)
    (helper_sigma_layout slot n b' hhelper r.sigmaStart
      (by dsimp [b', r] at hsigma' ⊢; omega))
  have hs1 := sigma_rows b' t htrace hnormal hcalls v hone hzero hbase hrows
    (r.sigmaStart+1) (by dsimp [b', r] at hsigma' ⊢; omega)
    (helper_sigma_layout slot n b' hhelper (r.sigmaStart+1)
      (by dsimp [b', r] at hsigma' ⊢; omega))
  have had (k : Fin 3) :
      let ar := b'.adds[r.addStart+k.val]!
      AddRows v (arrayWire ar.x) (arrayWire ar.y)
        (arrayWire ar.out) (arrayWire ar.carries) := by
    have hk : r.addStart+k.val < b'.adds.size := by omega
    have hr := add_rows b' t htrace hnormal hcalls v hone hzero hbase hrows
      (r.addStart+k.val) hk
      (helper_add_layout slot n b' hhelper (r.addStart+k.val) hk)
    dsimp [b', r] at hr ⊢
    simpa only [xEq, yEq, outEq, carryEq,
      Array.getElem_eq_getD default, Array.getElem!_eq_getD,
      Array.getD_eq_getD_getElem?] using hr
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have hx : (b'.sigmas[r.sigmaStart]).x = r.w15 := by
      simpa [b', r, Nat.add_zero, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs0x
    have ha : (b'.sigmas[r.sigmaStart]).a = 7 := by
      simpa [b', r, Nat.add_zero, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs0a
    have hb : (b'.sigmas[r.sigmaStart]).b = 18 := by
      simpa [b', r, Nat.add_zero, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs0b
    have hc : (b'.sigmas[r.sigmaStart]).c = 3 := by
      simpa [b', r, Nat.add_zero, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs0c
    have hf : (b'.sigmas[r.sigmaStart]).shift = true := by
      simpa [b', r, Nat.add_zero, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs0shift
    dsimp [b', r] at hx ha hb hc hf hs0
    simp only [hx, ha, hb, hc, hf] at hs0
    simpa [wires, b', r, Array.getElem_eq_getD default,
      Array.getElem!_eq_getD] using hs0
  · have h := had 0
    have hx : (b'.adds[r.addStart]!).x = r.w16 := by
      simpa [b', r, Nat.add_zero, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha0x
    have hy : (b'.adds[r.addStart]!).y = (b'.sigmas[r.sigmaStart]!).out := by
      simpa [b', r, Nat.add_zero, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha0y
    dsimp [b', r] at h hx hy
    simp only [hx, hy] at h
    simpa [wires, b', r, Array.getElem!_eq_getD] using h
  · have hx : (b'.sigmas[r.sigmaStart+1]).x = r.w2 := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs1x
    have ha : (b'.sigmas[r.sigmaStart+1]).a = 17 := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs1a
    have hb : (b'.sigmas[r.sigmaStart+1]).b = 19 := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs1b
    have hc : (b'.sigmas[r.sigmaStart+1]).c = 10 := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs1c
    have hf : (b'.sigmas[r.sigmaStart+1]).shift = true := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs1shift
    dsimp [b', r] at hx ha hb hc hf hs1
    simp only [hx, ha, hb, hc, hf] at hs1
    simpa [wires, b', r, Array.getElem_eq_getD default,
      Array.getElem!_eq_getD] using hs1
  · have h := had 1
    have hx : (b'.adds[r.addStart+1]!).x = r.w7 := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha1x
    have hy : (b'.adds[r.addStart+1]!).y =
        (b'.sigmas[r.sigmaStart+1]!).out := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha1y
    dsimp [b', r] at h hx hy
    simp only [hx, hy] at h
    simpa [wires, b', r, Array.getElem!_eq_getD] using h
  · have h := had 2
    have hx : (b'.adds[r.addStart+2]!).x =
        (b'.adds[r.addStart]!).out := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha2x
    have hy : (b'.adds[r.addStart+2]!).y =
        (b'.adds[r.addStart+1]!).out := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha2y
    have ho : r.out = (b'.adds[r.addStart+2]!).out := by
      simpa [b', r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hout
    dsimp [b', r] at h hx hy ho
    simp only [hx, hy, ← ho] at h
    simpa [wires, b', r, Array.getElem!_eq_getD] using h

end GordieHowe.Folding.AggregateNativeSHAGenericExpansion
