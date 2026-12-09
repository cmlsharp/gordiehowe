-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHAWordRefine

@[expose] public section

/-!
# A native compression round from checked word operations

The witness names follow the actual order of `AggregateMerklePath::compress`.
Every premise is a local word relation proved sound by
`AggregateNativeSHAWordRefine`; the theorem composes them into one complete
SHA-256 round for arbitrary input bits.
-/

namespace GordieHowe.Folding.AggregateNativeSHARoundRefine

open AggregateNativeSHAWordRefine

abbrev W := Fin 32 → ℕ

structure RoundWires where
  a : W
  b : W
  c : W
  d : W
  e : W
  f : W
  g : W
  h : W
  word : W
  k : W
  s1 : W
  ch : W
  maj : W
  hS1 : W
  kW : W
  chKW : W
  t1 : W
  s0 : W
  t2 : W
  eOut : W
  aOut : W
  carryHS1 : W
  carryKW : W
  carryChKW : W
  carryT1 : W
  carryT2 : W
  carryE : W
  carryA : W

structure RoundRows (v : ℕ → GF2_256) (r : RoundWires) : Prop where
  sigmaE : SigmaRows v r.e r.s1 6 11 25 false
  choice : ChoiceRows v r.e r.f r.g r.ch
  majority : MajorityRows v r.a r.b r.c r.maj
  addHS1 : AddRows v r.h r.s1 r.hS1 r.carryHS1
  addKW : AddRows v r.k r.word r.kW r.carryKW
  addChKW : AddRows v r.ch r.kW r.chKW r.carryChKW
  addT1 : AddRows v r.hS1 r.chKW r.t1 r.carryT1
  sigmaA : SigmaRows v r.a r.s0 2 13 22 false
  addT2 : AddRows v r.s0 r.maj r.t2 r.carryT2
  addE : AddRows v r.d r.t1 r.eOut r.carryE
  addA : AddRows v r.t1 r.t2 r.aOut r.carryA

def roundBV (a b c d e f g h word k : BitVec 32) : Array (BitVec 32) :=
  let s1 := e.rotateRight 6 ^^^ e.rotateRight 11 ^^^ e.rotateRight 25
  let ch := chooseBV e f g
  let t1 := (h + s1) + (ch + (k + word))
  let s0 := a.rotateRight 2 ^^^ a.rotateRight 13 ^^^ a.rotateRight 22
  let maj := majorityBV a b c
  let t2 := s0 + maj
  #[t1 + t2, a, b, c, d + t1, e, f, g]

def outputBV (v : ℕ → GF2_256) (r : RoundWires) : Array (BitVec 32) :=
  #[wireBV v r.aOut, wireBV v r.a, wireBV v r.b, wireBV v r.c,
    wireBV v r.eOut, wireBV v r.e, wireBV v r.f, wireBV v r.g]

theorem round_eq_reference (v : ℕ → GF2_256)
    (r : RoundWires) (hr : RoundRows v r) :
    outputBV v r = roundBV
      (wireBV v r.a) (wireBV v r.b) (wireBV v r.c) (wireBV v r.d)
      (wireBV v r.e) (wireBV v r.f) (wireBV v r.g) (wireBV v r.h)
      (wireBV v r.word) (wireBV v r.k) := by
  have hs1 := sigma_word_eq_reference v r.e r.s1 6 11 25 false hr.sigmaE
  have hch := choice_word_eq_reference v r.e r.f r.g r.ch hr.choice
  have hmaj := majority_word_eq_reference v r.a r.b r.c r.maj hr.majority
  have hHS1 := add_word_eq_reference v r.h r.s1 r.hS1 r.carryHS1 hr.addHS1
  have hKW := add_word_eq_reference v r.k r.word r.kW r.carryKW hr.addKW
  have hChKW := add_word_eq_reference v r.ch r.kW r.chKW r.carryChKW hr.addChKW
  have hT1 := add_word_eq_reference v r.hS1 r.chKW r.t1 r.carryT1 hr.addT1
  have hs0 := sigma_word_eq_reference v r.a r.s0 2 13 22 false hr.sigmaA
  have hT2 := add_word_eq_reference v r.s0 r.maj r.t2 r.carryT2 hr.addT2
  have hE := add_word_eq_reference v r.d r.t1 r.eOut r.carryE hr.addE
  have hA := add_word_eq_reference v r.t1 r.t2 r.aOut r.carryA hr.addA
  simp [outputBV, roundBV, hs1, hch, hmaj, hHS1, hKW, hChKW,
    hT1, hs0, hT2, hE, hA]

end GordieHowe.Folding.AggregateNativeSHARoundRefine
