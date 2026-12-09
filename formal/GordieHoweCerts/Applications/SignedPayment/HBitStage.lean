-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.SignedPayment.RootChild

@[expose] public section

/-!
# Direct H bit-stage coordinate transform

The signed H bit node has 76,944 bit coordinates, exactly 4,809 groups of
16 and no composed views. `PackingStage::add_forms` contracts each group's coordinates
against the Frobenius twists of the packed-basis dual, then applies the
inverse Frobenius for measurement row `k`. `TreeLayout::group_at` redirects
the first 635 groups to four alias runs; the other 4,174 groups continue at
the beginning of the GF(2^16) child's region. The GKR input equality form
has a separate native stage path.
-/

namespace GordieHowe.Folding.SignedPaymentHBitStage

open GordieHowe
open GordieHowe.Folding.SignedPaymentRootChild

def bitAt (group : Fin 4809) (bit : Fin 16) : Fin 325780 :=
  ⟨617 + 16 * group.val + bit.val, by
    have := group.isLt
    have := bit.isLt
    omega⟩

/-- `TreeLayout::group_at` for the signed bit node, in group order. The
first four runs are aliases of existing GF(2^16) input words. Native
instrumentation reports `views=0`, aliases=635, own words=4174. -/
def groupAt (group : Fin 4809) : Fin 325780 :=
  if h0 : group.val < 400 then
    ⟨300638 + group.val, by omega⟩
  else if h1 : group.val < 468 then
    ⟨322538 + group.val - 400, by omega⟩
  else if h2 : group.val < 536 then
    ⟨324938 + group.val - 468, by omega⟩
  else if h3 : group.val < 635 then
    ⟨325038 + group.val - 536, by omega⟩
  else
    ⟨77561 + group.val - 635, by have := group.isLt; omega⟩

def isAlias (group : Fin 4809) : Bool := group.val < 635

def groupRuns : List (Nat × Nat) :=
  [(300638, 400), (322538, 68), (324938, 68),
   (325038, 99), (77561, 4174)]

/-- The same five `group_at` runs occur, in order, in the bit batch's
`CompiledDomain::bplan_[0].word_at` route. -/
theorem groupRuns_in_bit_batch :
    groupRuns = (hProductPositionRuns.drop 1).take 5 := by decide

/-- One stage form `a[k,g]`, prior to the root measurement weight. -/
def directForm (C : Fin 325780 → GF2_128)
    (k : Fin 16) (group : Fin 4809) : GF2_128 :=
  hInverseFrob k.val (((List.finRange 16).map fun bit =>
    (hBitDual bit) ^ (2 ^ k.val) * C (bitAt group bit)).sum)

/-- The 16 measurement rows appended to the root's order are slots
16..31. This is their combined contribution at `groupAt group`. -/
def parentWord (C : Fin 325780 → GF2_128)
    (root : Fin 368 → GF2_128) (group : Fin 4809) : GF2_128 :=
  ((List.finRange 16).map fun k =>
    root ⟨16 + k.val, by have := k.isLt; omega⟩ * directForm C k group).sum

/-- Inverse of the five source runs, when an L-position is reached by a
bit-stage group. -/
def groupOf (i : Fin 325780) : Option (Fin 4809) :=
  if h : 300638 ≤ i.val ∧ i.val < 301038 then
    some ⟨i.val - 300638, by omega⟩
  else if h : 322538 ≤ i.val ∧ i.val < 322606 then
    some ⟨400 + i.val - 322538, by omega⟩
  else if h : 324938 ≤ i.val ∧ i.val < 325006 then
    some ⟨468 + i.val - 324938, by omega⟩
  else if h : 325038 ≤ i.val ∧ i.val < 325137 then
    some ⟨536 + i.val - 325038, by omega⟩
  else if h : 77561 ≤ i.val ∧ i.val < 81735 then
    some ⟨635 + i.val - 77561, by omega⟩
  else none

def addParentWords (C : Fin 325780 → GF2_128)
    (root : Fin 368 → GF2_128) (i : Fin 325780) : GF2_128 :=
  match groupOf i with
  | some group => C i + parentWord C root group
  | none => C i

/-- The terminal GKR input's packed-bit run starts at circuit input
243584. Its `Final.weights` are the native sum of both equality tables,
already combined by the single-hand terminal challenge. -/
def gkrBitInput (group : Fin 4809) (bit : Fin 16) : Fin (2 ^ 19) :=
  ⟨243584 + 16 * group.val + bit.val, by
    have := group.isLt
    have := bit.isLt
    omega⟩

/-- The GKR input row is the first row touched by the H bit stage. Native
`add_eq_forms` computes this same linear form through factored equality
tables; with zero composed views the direct input weights give its exact
unfactored formula. -/
def gkrEqForm (weights : Fin (2 ^ 19) → GF2_128)
    (stage0 : GF2_128) (k : Fin 16) (group : Fin 4809) : GF2_128 :=
  hInverseFrob k.val (((List.finRange 16).map fun bit =>
    (hBitDual bit) ^ (2 ^ k.val) *
      (stage0 * weights (gkrBitInput group bit))).sum)

def gkrEqParentWord (weights : Fin (2 ^ 19) → GF2_128)
    (stage : Fin 336 → GF2_128) (root : Fin 368 → GF2_128)
    (group : Fin 4809) : GF2_128 :=
  ((List.finRange 16).map fun k =>
    root ⟨16 + k.val, by have := k.isLt; omega⟩ *
      gkrEqForm weights (stage ⟨0, by decide⟩) k group).sum

def addGkrEqWords (C : Fin 325780 → GF2_128)
    (weights : Fin (2 ^ 19) → GF2_128)
    (stage : Fin 336 → GF2_128) (root : Fin 368 → GF2_128)
    (i : Fin 325780) : GF2_128 :=
  match groupOf i with
  | some group => C i + gkrEqParentWord weights stage root group
  | none => C i

theorem gkrBitInput_range (group : Fin 4809) (bit : Fin 16) :
    243584 ≤ (gkrBitInput group bit).val ∧
      (gkrBitInput group bit).val < 320528 := by
  simp [gkrBitInput]
  have := group.isLt
  have := bit.isLt
  omega

theorem bitAt_range (group : Fin 4809) (bit : Fin 16) :
    617 ≤ (bitAt group bit).val ∧ (bitAt group bit).val < 77561 := by
  simp [bitAt]
  have := group.isLt
  have := bit.isLt
  omega

theorem groupAt_child (group : Fin 4809) :
    77561 ≤ (groupAt group).val ∧ (groupAt group).val < 325780 := by
  unfold groupAt
  split_ifs <;> simp_all <;> omega

theorem geometry : 4809 * 16 = 76944 ∧ 617 + 76944 = 77561 ∧
    400 + 68 + 68 + 99 + 4174 = 4809 ∧
    77561 + 4174 = 81735 := by decide

end GordieHowe.Folding.SignedPaymentHBitStage
