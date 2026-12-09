-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAExpansionRefine

@[expose] public section

/-!
# A physical SHA round assembled from the replay's helper records

The round layout is checked against every helper record and every native gate
row by `AggregateNativeSHASchedule.allCheck`.
-/

namespace GordieHowe.Folding.AggregateNativeSHARoundReplay

open AggregateNativeSHAWordRefine AggregateNativeSHARoundRefine
  AggregateNativeSHAExpansionRefine

private theorem array_get_bang {α : Type _} [Inhabited α] (xs : Array α) (i : ℕ)
    (hi : i < xs.size) : xs[i] = xs[i]! := by
  rw [Array.getElem_eq_getD default, Array.getElem!_eq_getD]

private theorem xWire_eq (a : AggregateNativeSHASchedule.AddRecord) :
    xWire a = arrayWire a.x := rfl
private theorem yWire_eq (a : AggregateNativeSHASchedule.AddRecord) :
    yWire a = arrayWire a.y := rfl
private theorem outWire_eq (a : AggregateNativeSHASchedule.AddRecord) :
    outWire a = arrayWire a.out := rfl
private theorem carryWire_eq (a : AggregateNativeSHASchedule.AddRecord) :
    carryWire a = arrayWire a.carries := rfl

def wires (r : AggregateNativeSHASchedule.RoundRecord)
    (b : AggregateNativeSHASchedule.Builder) : RoundWires :=
  let ad := fun i : ℕ => b.adds[r.addStart+i]!
  let sg := fun i : ℕ => b.sigmas[r.sigmaStart+i]!
  let ch := b.choices[r.choiceIndex]!
  let mj := b.majorities[r.majorityIndex]!
  { a := arrayWire (r.input[0]!), b := arrayWire (r.input[1]!),
    c := arrayWire (r.input[2]!), d := arrayWire (r.input[3]!),
    e := arrayWire (r.input[4]!), f := arrayWire (r.input[5]!),
    g := arrayWire (r.input[6]!), h := arrayWire (r.input[7]!),
    word := arrayWire r.word, k := arrayWire r.constant,
    s1 := arrayWire (sg 0).out, ch := arrayWire ch.out,
    maj := arrayWire mj.out, hS1 := arrayWire (ad 0).out,
    kW := arrayWire (ad 1).out, chKW := arrayWire (ad 2).out,
    t1 := arrayWire (ad 3).out, s0 := arrayWire (sg 1).out,
    t2 := arrayWire (ad 4).out, eOut := arrayWire (ad 5).out,
    aOut := arrayWire (ad 6).out,
    carryHS1 := arrayWire (ad 0).carries,
    carryKW := arrayWire (ad 1).carries,
    carryChKW := arrayWire (ad 2).carries,
    carryT1 := arrayWire (ad 3).carries,
    carryT2 := arrayWire (ad 4).carries,
    carryE := arrayWire (ad 5).carries,
    carryA := arrayWire (ad 6).carries }

theorem round_rows (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < AggregateNativeSHASchedule.replay.2.rounds.size) :
    let r := AggregateNativeSHASchedule.replay.2.rounds[j]
    RoundRows v (wires r AggregateNativeSHASchedule.replay.2) := by
  let b := AggregateNativeSHASchedule.replay.2
  let r := b.rounds[j]
  have hl := AggregateNativeSHASchedule.allCheck_round_layout t hall j hj
  rcases hl with ⟨_,_,hadd,hsigma,hchoice,hmajority,
    hsgx,hsa,hsb,hsc,hshift,
    hche,hchf,hchg,hma,hmb,hmc,
    ha0x,ha0y,ha1x,ha1y,ha2x,ha2y,ha3x,ha3y,
    hsg1x,hs1a,hs1b,hs1c,hs1shift,
    ha4x,ha4y,ha5x,ha5y,ha6x,ha6y,_⟩
  simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] at hsgx hsa hsb hsc hshift hche hchf hchg hma hmb hmc ha0x ha0y ha1x ha1y ha2x ha2y ha3x ha3y hsg1x hs1a hs1b hs1c hs1shift ha4x ha4y ha5x ha5y ha6x ha6y
  change r.addStart + 7 ≤ b.adds.size at hadd
  change r.sigmaStart + 2 ≤ b.sigmas.size at hsigma
  change r.choiceIndex < b.choices.size at hchoice
  change r.majorityIndex < b.majorities.size at hmajority
  have hfull := AggregateNativeSHASchedule.allCheck_full t hall
  have hs0 := replay_sigma_rows t htrace hall v hone hzero hbase hrows
    r.sigmaStart (by dsimp [r, b] at hsigma ⊢; omega)
  have hs1 := replay_sigma_rows t htrace hall v hone hzero hbase hrows
    (r.sigmaStart+1) (by dsimp [r, b] at hsigma ⊢; omega)
  have hch := replay_choice_rows t htrace hall v hone hzero hbase hrows
    r.choiceIndex (by dsimp [r, b] at hchoice ⊢; omega)
  have hmj := replay_majority_rows t htrace hall v hone hzero hbase hrows
    r.majorityIndex (by dsimp [r, b] at hmajority ⊢; omega)
  have hsig0 := array_get_bang b.sigmas r.sigmaStart (by omega)
  have hsig1 := array_get_bang b.sigmas (r.sigmaStart+1) (by omega)
  have hchbang := array_get_bang b.choices r.choiceIndex hchoice
  have hmjbang := array_get_bang b.majorities r.majorityIndex hmajority
  dsimp [b, r] at hsig0 hsig1 hchbang hmjbang
  simp only [hsig0] at hs0
  simp only [hsig1] at hs1
  simp only [hchbang] at hch
  simp only [hmjbang] at hmj
  have had (k : Fin 7) :
      let ar := b.adds[r.addStart+k.val]!
      AddRows v (arrayWire ar.x) (arrayWire ar.y)
        (arrayWire ar.out) (arrayWire ar.carries) := by
    have hk : r.addStart + k.val < b.adds.size := by omega
    have hr := replay_add_rows t htrace hfull v hone hzero hbase hrows
      (r.addStart+k.val) hk
    dsimp [b, r] at hr ⊢
    simpa only [xWire_eq, yWire_eq, outWire_eq, carryWire_eq,
      Array.getElem_eq_getD default, Array.getElem!_eq_getD,
      Array.getD_eq_getD_getElem?] using hr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hx : (b.sigmas[r.sigmaStart]).x = r.input[4]! := by
      rw [array_get_bang b.sigmas r.sigmaStart (by omega)]
      simpa [b, r, Nat.add_zero, Array.getElem_eq_getD default, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hsgx
    have ha : (b.sigmas[r.sigmaStart]).a = 6 := by
      rw [array_get_bang b.sigmas r.sigmaStart (by omega)]
      simpa [b, r, Nat.add_zero, Array.getElem_eq_getD default, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hsa
    have hb : (b.sigmas[r.sigmaStart]).b = 11 := by
      rw [array_get_bang b.sigmas r.sigmaStart (by omega)]
      simpa [b, r, Nat.add_zero, Array.getElem_eq_getD default, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hsb
    have hc : (b.sigmas[r.sigmaStart]).c = 25 := by
      rw [array_get_bang b.sigmas r.sigmaStart (by omega)]
      simpa [b, r, Nat.add_zero, Array.getElem_eq_getD default, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hsc
    have hf : (b.sigmas[r.sigmaStart]).shift = false := by
      rw [array_get_bang b.sigmas r.sigmaStart (by omega)]
      simpa [b, r, Nat.add_zero, Array.getElem_eq_getD default, Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hshift
    dsimp [b, r] at hx ha hb hc hf hs0
    simp only [hx, ha, hb, hc, hf] at hs0
    simpa [wires, b, r, Array.getElem_eq_getD default,
      Array.getElem!_eq_getD] using hs0
  · have he : (b.choices[r.choiceIndex]).e = r.input[4]! := by
      rw [array_get_bang b.choices r.choiceIndex hchoice]
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hche
    have hf : (b.choices[r.choiceIndex]).f = r.input[5]! := by
      rw [array_get_bang b.choices r.choiceIndex hchoice]
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hchf
    have hg : (b.choices[r.choiceIndex]).g = r.input[6]! := by
      rw [array_get_bang b.choices r.choiceIndex hchoice]
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hchg
    dsimp [b, r] at he hf hg hch
    simp only [he, hf, hg] at hch
    simpa [wires, b, r, Array.getElem_eq_getD default,
      Array.getElem!_eq_getD] using hch
  · have ha : (b.majorities[r.majorityIndex]).a = r.input[0]! := by
      rw [array_get_bang b.majorities r.majorityIndex hmajority]
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hma
    have hb : (b.majorities[r.majorityIndex]).b = r.input[1]! := by
      rw [array_get_bang b.majorities r.majorityIndex hmajority]
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hmb
    have hc : (b.majorities[r.majorityIndex]).c = r.input[2]! := by
      rw [array_get_bang b.majorities r.majorityIndex hmajority]
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hmc
    dsimp [b, r] at ha hb hc hmj
    simp only [ha, hb, hc] at hmj
    simpa [wires, b, r, Array.getElem_eq_getD default,
      Array.getElem!_eq_getD] using hmj
  · have h := had 0
    have hx : (b.adds[r.addStart]!).x = r.input[7]! := by
      simpa [b, r, Nat.add_zero, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha0x
    have hy : (b.adds[r.addStart]!).y = (b.sigmas[r.sigmaStart]!).out := by
      simpa [b, r, Nat.add_zero, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha0y
    dsimp [b, r] at h hx hy
    simp only [hx, hy] at h
    simpa [wires, b, r, Array.getElem!_eq_getD] using h

  · have h := had 1
    have hx : (b.adds[r.addStart+1]!).x = r.constant := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha1x
    have hy : (b.adds[r.addStart+1]!).y = r.word := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha1y
    dsimp [b, r] at h hx hy
    simp only [hx, hy] at h
    simpa [wires, b, r, Array.getElem!_eq_getD] using h
  · have h := had 2
    have hx : (b.adds[r.addStart+2]!).x = (b.choices[r.choiceIndex]!).out := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha2x
    have hy : (b.adds[r.addStart+2]!).y = (b.adds[r.addStart+1]!).out := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha2y
    dsimp [b, r] at h hx hy
    simp only [hx, hy] at h
    simpa [wires, b, r, Array.getElem!_eq_getD] using h
  · have h := had 3
    have hx : (b.adds[r.addStart+3]!).x = (b.adds[r.addStart]!).out := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha3x
    have hy : (b.adds[r.addStart+3]!).y = (b.adds[r.addStart+2]!).out := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha3y
    dsimp [b, r] at h hx hy
    simp only [hx, hy] at h
    simpa [wires, b, r, Array.getElem!_eq_getD] using h
  · have hx : (b.sigmas[r.sigmaStart+1]).x = r.input[0]! := by
      rw [array_get_bang b.sigmas (r.sigmaStart+1) (by omega)]
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hsg1x
    have ha : (b.sigmas[r.sigmaStart+1]).a = 2 := by
      rw [array_get_bang b.sigmas (r.sigmaStart+1) (by omega)]
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs1a
    have hb : (b.sigmas[r.sigmaStart+1]).b = 13 := by
      rw [array_get_bang b.sigmas (r.sigmaStart+1) (by omega)]
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs1b
    have hc : (b.sigmas[r.sigmaStart+1]).c = 22 := by
      rw [array_get_bang b.sigmas (r.sigmaStart+1) (by omega)]
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs1c
    have hf : (b.sigmas[r.sigmaStart+1]).shift = false := by
      rw [array_get_bang b.sigmas (r.sigmaStart+1) (by omega)]
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using hs1shift
    dsimp [b, r] at hx ha hb hc hf hs1
    simp only [hx, ha, hb, hc, hf] at hs1
    simpa [wires, b, r, Array.getElem_eq_getD default,
      Array.getElem!_eq_getD] using hs1
  · have h := had 4
    have hx : (b.adds[r.addStart+4]!).x = (b.sigmas[r.sigmaStart+1]!).out := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha4x
    have hy : (b.adds[r.addStart+4]!).y = (b.majorities[r.majorityIndex]!).out := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha4y
    dsimp [b, r] at h hx hy
    simp only [hx, hy] at h
    simpa [wires, b, r, Array.getElem!_eq_getD] using h
  · have h := had 5
    have hx : (b.adds[r.addStart+5]!).x = r.input[3]! := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha5x
    have hy : (b.adds[r.addStart+5]!).y = (b.adds[r.addStart+3]!).out := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha5y
    dsimp [b, r] at h hx hy
    simp only [hx, hy] at h
    simpa [wires, b, r, Array.getElem!_eq_getD] using h
  · have h := had 6
    have hx : (b.adds[r.addStart+6]!).x = (b.adds[r.addStart+3]!).out := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha6x
    have hy : (b.adds[r.addStart+6]!).y = (b.adds[r.addStart+4]!).out := by
      simpa [b, r, Array.getElem_eq_getD default,
        Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?] using ha6y
    dsimp [b, r] at h hx hy
    simp only [hx, hy] at h
    simpa [wires, b, r, Array.getElem!_eq_getD] using h

theorem physical_round_eq_reference (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < AggregateNativeSHASchedule.replay.2.rounds.size) :
    let w := wires (AggregateNativeSHASchedule.replay.2.rounds[j])
      AggregateNativeSHASchedule.replay.2
    outputBV v w = roundBV
      (wireBV v w.a) (wireBV v w.b) (wireBV v w.c) (wireBV v w.d)
      (wireBV v w.e) (wireBV v w.f) (wireBV v w.g) (wireBV v w.h)
      (wireBV v w.word) (wireBV v w.k) := by
  exact round_eq_reference v _
    (round_rows t htrace hall v hone hzero hbase hrows j hj)

def recordedStateBV (v : ℕ → GF2_256) (s : Array AggregateNativeSHASchedule.Word) :
    Array (BitVec 32) :=
  #[wireBV v (arrayWire (s[0]!)), wireBV v (arrayWire (s[1]!)),
    wireBV v (arrayWire (s[2]!)), wireBV v (arrayWire (s[3]!)),
    wireBV v (arrayWire (s[4]!)), wireBV v (arrayWire (s[5]!)),
    wireBV v (arrayWire (s[6]!)), wireBV v (arrayWire (s[7]!))]

theorem inputBV_wires (v : ℕ → GF2_256)
    (r : AggregateNativeSHASchedule.RoundRecord)
    (b : AggregateNativeSHASchedule.Builder) :
    inputBV v (wires r b) = recordedStateBV v r.input := by
  rfl

theorem outputBV_wires (v : ℕ → GF2_256)
    (r : AggregateNativeSHASchedule.RoundRecord)
    (b : AggregateNativeSHASchedule.Builder)
    (h : r.Layout b) :
    outputBV v (wires r b) = recordedStateBV v r.output := by
  rcases h with ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,
    _,_,_,_,_,_,_,_,_,_,_,_,⟨hout,_⟩⟩
  rw [hout]
  simp [outputBV, recordedStateBV, wires]

theorem physical_round_next (t : AggregateNativeSHATrace.Trace)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (i : Fin 127) (hi : i.val % 64 < 63) :
    outputBV v (wires (AggregateNativeSHASchedule.replay.2.rounds[i.val]!)
      AggregateNativeSHASchedule.replay.2) =
    inputBV v (wires (AggregateNativeSHASchedule.replay.2.rounds[i.val+1]!)
      AggregateNativeSHASchedule.replay.2) := by
  let b := AggregateNativeSHASchedule.replay.2
  have hcount := AggregateNativeSHASchedule.allCheck_round_count t hall
  have hidx : i.val < b.rounds.size := by
    change i.val < AggregateNativeSHASchedule.replay.2.rounds.size
    rw [hcount]
    omega
  have hl := AggregateNativeSHASchedule.allCheck_round_layout t hall i.val hidx
  have hbang := array_get_bang b.rounds i.val hidx
  have hcur : (b.rounds[i.val]!).Layout b := by
    dsimp [b] at hbang hl ⊢
    rw [hbang] at hl
    exact hl
  rw [outputBV_wires v _ b hcur, inputBV_wires]
  exact congrArg (recordedStateBV v)
    (AggregateNativeSHASchedule.allCheck_round_next t hall i hi).symm

theorem round_rows_bang (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (j : ℕ) (hj : j < AggregateNativeSHASchedule.replay.2.rounds.size) :
    RoundRows v (wires (AggregateNativeSHASchedule.replay.2.rounds[j]!)
      AggregateNativeSHASchedule.replay.2) := by
  have h := round_rows t htrace hall v hone hzero hbase hrows j hj
  have hb := array_get_bang AggregateNativeSHASchedule.replay.2.rounds j hj
  rw [hb] at h
  exact h

def roundsFrom (start count : ℕ) : List RoundWires :=
  match count with
  | 0 => []
  | n + 1 =>
      wires (AggregateNativeSHASchedule.replay.2.rounds[start]!)
        AggregateNativeSHASchedule.replay.2 :: roundsFrom (start+1) n

theorem physical_checkedRounds_window (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (start count : ℕ) (hbound : start + count ≤ 128)
    (hnext : ∀ k, start ≤ k → k + 1 < start + count → k % 64 < 63) :
    CheckedRounds v
      (inputBV v (wires (AggregateNativeSHASchedule.replay.2.rounds[start]!)
        AggregateNativeSHASchedule.replay.2))
      (roundsFrom start count) := by
  induction count generalizing start with
  | zero => simp [roundsFrom, CheckedRounds]
  | succ n ih =>
      have hcount := AggregateNativeSHASchedule.allCheck_round_count t hall
      have hidx : start < AggregateNativeSHASchedule.replay.2.rounds.size := by
        rw [hcount]
        omega
      simp only [roundsFrom, CheckedRounds]
      refine ⟨round_rows_bang t htrace hall v hone hzero hbase hrows start hidx,
        trivial, ?_⟩
      cases n with
      | zero => simp [roundsFrom, CheckedRounds]
      | succ m =>
          have hs : start + 1 < 128 := by omega
          have hm : start % 64 < 63 := hnext start (by omega) (by omega)
          have hlink := physical_round_next t hall v ⟨start, by omega⟩ hm
          rw [hlink]
          exact ih (start+1) (by omega) (by
            intro k hk hk'
            exact hnext k (by omega) (by omega))

theorem physical_checkedRounds_block (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (block : Fin 2) :
    CheckedRounds v
      (inputBV v (wires
        (AggregateNativeSHASchedule.replay.2.rounds[64*block.val]!)
        AggregateNativeSHASchedule.replay.2))
      (roundsFrom (64*block.val) 64) := by
  apply physical_checkedRounds_window t htrace hall v hone hzero hbase hrows
  · fin_cases block <;> omega
  · intro k hk hk'
    fin_cases block <;> omega

theorem physical_block_fold_eq_reference (t : AggregateNativeSHATrace.Trace)
    (htrace : t.shapeCheck = true)
    (hall : AggregateNativeSHASchedule.allCheck t = true)
    (v : ℕ → GF2_256) (hone : v 0 = 1) (hzero : v 1 = 0)
    (hbase : ∀ j < t.base, v j = 0 ∨ v j = 1)
    (hrows : ∀ i : Fin t.gateCount,
      AggregateNativeSHAEmitter.termSum v (t.row i.val) = 0)
    (block : Fin 2) :
    let rs := roundsFrom (64*block.val) 64
    let s := inputBV v (wires
      (AggregateNativeSHASchedule.replay.2.rounds[64*block.val]!)
      AggregateNativeSHASchedule.replay.2)
    rs.foldl (fun _ r => outputBV v r) s =
      rs.foldl (fun s r => stepBV s (wireBV v r.word) (wireBV v r.k)) s := by
  exact checkedRounds_fold v _ _
    (physical_checkedRounds_block t htrace hall v hone hzero hbase hrows block)

end GordieHowe.Folding.AggregateNativeSHARoundReplay
