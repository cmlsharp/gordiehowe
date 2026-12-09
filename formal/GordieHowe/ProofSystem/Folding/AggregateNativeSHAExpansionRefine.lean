-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregateNativeSHARoundRefine

@[expose] public section

/-!
# Native SHA message expansion and compositional round chain

The expansion theorem uses the exact left-to-right native add tree.
The chain theorem composes any list of checked round certificates, including
the 64 rounds of each SHA-256 block once their physical wire records are
projected from the replay trace.
-/

namespace GordieHowe.Folding.AggregateNativeSHAExpansionRefine

open AggregateNativeSHAWordRefine AggregateNativeSHARoundRefine

structure ExpansionWires where
  w16 : W
  w15 : W
  w7 : W
  w2 : W
  s0 : W
  left : W
  s1 : W
  right : W
  out : W
  carryLeft : W
  carryRight : W
  carryOut : W

structure ExpansionRows (v : ℕ → GF2_256) (r : ExpansionWires) : Prop where
  sigma0 : SigmaRows v r.w15 r.s0 7 18 3 true
  addLeft : AddRows v r.w16 r.s0 r.left r.carryLeft
  sigma1 : SigmaRows v r.w2 r.s1 17 19 10 true
  addRight : AddRows v r.w7 r.s1 r.right r.carryRight
  addOut : AddRows v r.left r.right r.out r.carryOut

def smallSigma0 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 7 ^^^ x.rotateRight 18 ^^^ (x >>> 3)

def smallSigma1 (x : BitVec 32) : BitVec 32 :=
  x.rotateRight 17 ^^^ x.rotateRight 19 ^^^ (x >>> 10)

theorem expansion_eq_reference (v : ℕ → GF2_256)
    (r : ExpansionWires) (hr : ExpansionRows v r) :
    wireBV v r.out =
      (wireBV v r.w16 + smallSigma0 (wireBV v r.w15)) +
        (wireBV v r.w7 + smallSigma1 (wireBV v r.w2)) := by
  have hs0 := sigma_word_eq_reference v r.w15 r.s0 7 18 3 true hr.sigma0
  have hl := add_word_eq_reference v r.w16 r.s0 r.left r.carryLeft hr.addLeft
  have hs1 := sigma_word_eq_reference v r.w2 r.s1 17 19 10 true hr.sigma1
  have hrgt := add_word_eq_reference v r.w7 r.s1 r.right r.carryRight hr.addRight
  have ho := add_word_eq_reference v r.left r.right r.out r.carryOut hr.addOut
  simpa [smallSigma0, smallSigma1, hs0, hl, hs1, hrgt] using ho

def inputBV (v : ℕ → GF2_256) (r : RoundWires) : Array (BitVec 32) :=
  #[wireBV v r.a, wireBV v r.b, wireBV v r.c, wireBV v r.d,
    wireBV v r.e, wireBV v r.f, wireBV v r.g, wireBV v r.h]

def stepBV (s : Array (BitVec 32)) (word k : BitVec 32) : Array (BitVec 32) :=
  roundBV s[0]! s[1]! s[2]! s[3]! s[4]! s[5]! s[6]! s[7]! word k

def CheckedRounds (v : ℕ → GF2_256) :
    Array (BitVec 32) → List RoundWires → Prop
  | _, [] => True
  | s, r :: rs =>
      RoundRows v r ∧ inputBV v r = s ∧ CheckedRounds v (outputBV v r) rs

theorem checkedRounds_fold (v : ℕ → GF2_256)
    (s : Array (BitVec 32)) (rs : List RoundWires)
    (h : CheckedRounds v s rs) :
    rs.foldl (fun _ r => outputBV v r) s =
      rs.foldl (fun s r => stepBV s (wireBV v r.word) (wireBV v r.k)) s := by
  induction rs generalizing s with
  | nil => rfl
  | cons r rest ih =>
      obtain ⟨hr,hin,hrest⟩ := h
      have hstep : outputBV v r =
          stepBV s (wireBV v r.word) (wireBV v r.k) := by
        rw [← hin]
        exact round_eq_reference v r hr
      simp only [List.foldl_cons, hstep]
      rw [hstep] at hrest
      exact ih _ hrest

end GordieHowe.Folding.AggregateNativeSHAExpansionRefine
