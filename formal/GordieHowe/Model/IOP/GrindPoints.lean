-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.CausalGrind

@[expose] public section

/-!
# Grinding points of a protocol

A grinding point (`GrindPoint`) names a challenge round of a protocol, the bits of proof of work
its challenge carries and the bytes of the nonce the prover writes on the round before it
(`lib/random/transcript.h:157-184`, `:400-423`: the prover grinds a nonce, writes it, then draws
the point). The roles at a list of points (`ProtocolSpec.pointRoles`) put `check (powBytes bits)`
on each point that is a challenge round after a prover round, `nonce nonceBytes` on that prover
round, and `off` elsewhere; a point of no bits, or at a round of the wrong shape, grinds nothing.
These roles are well formed (`ProtocolSpec.pointRoles_wf`), and a ground point's round passes with
probability `2^-bits` (`ProtocolSpec.passProb_pointRoles`).
-/

namespace GordieHowe.IOP

open scoped NNReal

/-- **A grinding point**: a challenge round, its grind bits and its nonce bytes. -/
structure GrindPoint where
  /-- The challenge round. -/
  round : ℕ
  /-- The bits of proof of work the challenge carries. -/
  bits : ℕ
  /-- The bytes of the nonce on the prover round before it. -/
  nonceBytes : ℕ

namespace ProtocolSpec

variable {n : ℕ} (P : ProtocolSpec n) (pts : List GrindPoint)

/-- **The point ground at round `i`**: the first point at `i`, when it has bits, `i` is a challenge
round and `i` follows a prover round. -/
def pointAt (i : Fin n) : Option GrindPoint :=
  (pts.find? fun g => g.round == i.1).filter fun g =>
    decide (0 < g.bits) && decide (P.dir i = .V_to_P) && decide (P.AfterProver i)

/-- **The point ground at the round after `i`** (`pointAt`; none after the last round). The
search comes first, so without points nothing is ground (`pointRoles_nil`, by `rfl`). -/
def nextPoint (i : Fin n) : Option GrindPoint :=
  (pts.find? fun g => g.round == i.1 + 1).bind fun _ =>
    if h : i.1 + 1 < n then P.pointAt pts ⟨i.1 + 1, h⟩ else none

/-- **The grinding roles at the points `pts`** (module docstring): `check (powBytes bits)` at a
ground point, `nonce nonceBytes` on the prover round before it, `off` elsewhere. -/
def pointRoles (i : Fin n) : GrindRound :=
  ((P.pointAt pts i).map fun g => GrindRound.check (GrindingCheck.powBytes g.bits)).getD
    (((P.nextPoint pts i).map fun g => GrindRound.nonce g.nonceBytes).getD .off)

variable {P pts}

theorem pointAt_spec {i : Fin n} {g : GrindPoint} (h : P.pointAt pts i = some g) :
    0 < g.bits ∧ P.dir i = .V_to_P ∧ P.AfterProver i := by
  unfold pointAt at h
  obtain ⟨-, hg⟩ := Option.filter_eq_some_iff.mp h
  simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hg

theorem pointAt_eq_none_of_dir {i : Fin n} (h : P.dir i = .P_to_V) : P.pointAt pts i = none := by
  cases hp : P.pointAt pts i with
  | none => rfl
  | some g => exact absurd ((pointAt_spec hp).2.1.symm.trans h) (by decide)

theorem pointRoles_of_pointAt {i : Fin n} {g : GrindPoint} (h : P.pointAt pts i = some g) :
    P.pointRoles pts i = .check (GrindingCheck.powBytes g.bits) := by
  simp [pointRoles, h]

theorem pointRoles_of_nextPoint {i : Fin n} {g : GrindPoint} (h0 : P.pointAt pts i = none)
    (h : P.nextPoint pts i = some g) : P.pointRoles pts i = .nonce g.nonceBytes := by
  simp [pointRoles, h0, h]

theorem pointRoles_eq_check {i : Fin n} {c : GrindingCheck} (hc : P.pointRoles pts i = .check c) :
    ∃ g, P.pointAt pts i = some g := by
  cases hp : P.pointAt pts i with
  | some g => exact ⟨g, rfl⟩
  | none =>
    cases hq : P.nextPoint pts i <;> simp [pointRoles, hp, hq] at hc

theorem pointRoles_eq_nonce {i : Fin n} {nb : ℕ} (hn : P.pointRoles pts i = .nonce nb) :
    ∃ g, P.pointAt pts i = none ∧ P.nextPoint pts i = some g := by
  cases hp : P.pointAt pts i with
  | some g => simp [pointRoles, hp] at hn
  | none =>
    cases hq : P.nextPoint pts i with
    | some g => exact ⟨g, rfl, rfl⟩
    | none => simp [pointRoles, hp, hq] at hn

/-- **A ground point is one of the points.** -/
theorem mem_of_pointAt {i : Fin n} {g : GrindPoint} (h : P.pointAt pts i = some g) : g ∈ pts := by
  unfold pointAt at h
  obtain ⟨hf, -⟩ := Option.filter_eq_some_iff.mp h
  exact List.mem_of_find?_eq_some hf

/-- **A nonce's bytes are a point's** (`pointRoles`): the nonce bytes of the point ground at the
next round. -/
theorem exists_mem_of_pointRoles_eq_nonce {i : Fin n} {nb : ℕ}
    (hn : P.pointRoles pts i = .nonce nb) : ∃ g ∈ pts, g.nonceBytes = nb := by
  obtain ⟨g, hp, hq⟩ := pointRoles_eq_nonce hn
  refine ⟨g, ?_, ?_⟩
  · unfold nextPoint at hq
    obtain ⟨-, -, hb⟩ := Option.bind_eq_some_iff.mp hq
    split_ifs at hb
    exact mem_of_pointAt hb
  · simp only [pointRoles, hp, hq, Option.map_none, Option.map_some, Option.getD_none,
      Option.getD_some] at hn
    exact GrindRound.nonce.inj hn

/-- **The grinding roles at points are well formed** (`GrindRoles.WF`): a `check` sits on a
challenge round after the prover round holding its `nonce`. -/
theorem pointRoles_wf : GrindRoles.WF P (P.pointRoles pts) where
  check_dir i _ hc := (pointAt_spec (pointRoles_eq_check hc).choose_spec).2.1
  check_after_nonce i _ hc := by
    obtain ⟨g, hp⟩ := pointRoles_eq_check hc
    obtain ⟨-, -, hpos, hprev⟩ := pointAt_spec hp
    refine ⟨⟨i.1 - 1, by omega⟩, g.nonceBytes, by simp only; omega, hprev,
      pointRoles_of_nextPoint (pointAt_eq_none_of_dir hprev) ?_⟩
    have hlt : i.1 - 1 + 1 < n := by omega
    have hi : (⟨i.1 - 1 + 1, hlt⟩ : Fin n) = i := Fin.ext (by simp only; omega)
    have hf : (pts.find? fun g => g.round == i.1 - 1 + 1).isSome := by
      unfold pointAt at hp
      rw [show i.1 - 1 + 1 = i.1 by omega]
      cases hfi : pts.find? (fun g => g.round == i.1) with
      | none => rw [hfi] at hp; cases hp
      | some _ => rfl
    obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.mp hf
    simp only [nextPoint, hg', Option.bind_some, dif_pos hlt, hi, hp]
  nonce_before_check j _ hj := by
    obtain ⟨g, -, hq⟩ := pointRoles_eq_nonce hj
    obtain ⟨g', -, hq⟩ := Option.bind_eq_some_iff.mp hq
    split at hq
    · rename_i hlt
      exact ⟨⟨j.1 + 1, hlt⟩, _, rfl, pointRoles_of_pointAt hq⟩
    · cases hq

/-- **A ground point's round passes with probability `2^-bits`** (`passProb_powBytes`). -/
theorem passProb_pointRoles {i : Fin n} {g : GrindPoint} (h : P.pointAt pts i = some g) :
    (P.pointRoles pts i).passProb = (2 ^ g.bits)⁻¹ := by
  rw [pointRoles_of_pointAt h]
  exact GrindingCheck.passProb_powBytes g.bits

/-- **The point at a round** is the one point of the list at it, when it has bits, the round is
a challenge round and it follows a prover round. -/
theorem pointAt_eq_some {i : Fin n} {g : GrindPoint} (hmem : g ∈ pts)
    (huniq : ∀ g' ∈ pts, g'.round = g.round → g' = g) (hi : i.1 = g.round) (hb : 0 < g.bits)
    (hd : P.dir i = .V_to_P) (ha : P.AfterProver i) : P.pointAt pts i = some g := by
  have hfind : ∀ l : List GrindPoint, g ∈ l → (∀ g' ∈ l, g'.round = g.round → g' = g) →
      l.find? (fun g' => g'.round == i.1) = some g := by
    intro l
    induction l with
    | nil => intro h; cases h
    | cons y t ih =>
      intro hm hu
      by_cases hy : y.round = g.round
      · rw [List.find?_cons_of_pos (by simpa [hi] using hy), hu y List.mem_cons_self hy]
      · rw [List.find?_cons_of_neg (by simpa [hi] using hy)]
        refine ih ((List.mem_cons.1 hm).resolve_left fun e => hy (e ▸ rfl)) fun g' hg' => ?_
        exact hu g' (List.mem_cons_of_mem _ hg')
  unfold pointAt
  rw [hfind pts hmem huniq]
  simp [hb, hd, ha]

/-- **The round of the one point at it passes with probability at most `2^-bits`**: exactly when
the point has bits (`passProb_pointRoles`), and trivially without. -/
theorem passProb_pointRoles_le {i : Fin n} {g : GrindPoint} (hmem : g ∈ pts)
    (huniq : ∀ g' ∈ pts, g'.round = g.round → g' = g) (hi : i.1 = g.round)
    (hd : P.dir i = .V_to_P) (ha : P.AfterProver i) :
    (P.pointRoles pts i).passProb ≤ (2 ^ g.bits)⁻¹ := by
  rcases Nat.eq_zero_or_pos g.bits with hb | hb
  · rw [hb, pow_zero, inv_one]
    exact GrindRound.passProb_le_one _
  · exact (passProb_pointRoles (pointAt_eq_some hmem huniq hi hb hd ha)).le

/-- **Without points every role is `off`.** -/
theorem pointRoles_nil (i : Fin n) : P.pointRoles [] i = .off := rfl

/-- **The prover round before a ground point carries the point's nonce** (`nonce nonceBytes`,
`lib/random/transcript.h:400-423`: the prover grinds the nonce it writes before the point). -/
theorem pointRoles_pred_of_pointAt {i : Fin n} {g : GrindPoint} (h : P.pointAt pts i = some g) :
    P.pointRoles pts ⟨i.1 - 1, by have := (pointAt_spec h).2.2.1; omega⟩ =
      .nonce g.nonceBytes := by
  obtain ⟨-, -, hpos, hprev⟩ := pointAt_spec h
  refine pointRoles_of_nextPoint (pointAt_eq_none_of_dir hprev) ?_
  have hlt : i.1 - 1 + 1 < n := by omega
  have hi : (⟨i.1 - 1 + 1, hlt⟩ : Fin n) = i := Fin.ext (by simp only; omega)
  have hf : (pts.find? fun g => g.round == i.1 - 1 + 1).isSome := by
    unfold pointAt at h
    rw [show i.1 - 1 + 1 = i.1 by omega]
    cases hfi : pts.find? (fun g => g.round == i.1) with
    | none => rw [hfi] at h; cases h
    | some _ => rfl
  obtain ⟨g', hg'⟩ := Option.isSome_iff_exists.mp hf
  simp only [nextPoint, hg', Option.bind_some, dite_eq_left hlt, hi, h]

/-- **A value of the first point at each round, summed over the rounds**, is at most the values
summed over the points: distinct rounds find distinct points. -/
theorem sum_find?_le {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    [CanonicallyOrderedAdd M] (v : GrindPoint → M) : (pts : List GrindPoint) →
    ∑ i : Fin n, ((pts.find? fun g => g.round == i.1).map v).getD 0 ≤ (pts.map v).sum
  | [] => by simp
  | g :: pts => by
    have hle : ∀ i : Fin n, (((g :: pts).find? fun g => g.round == i.1).map v).getD 0 ≤
        (if g.round = i.1 then v g else 0) + ((pts.find? fun g => g.round == i.1).map v).getD 0 :=
      fun i => by
        by_cases hg : g.round = i.1
        · simp [hg]
        · simp [hg]
    have hone : ∑ i : Fin n, (if g.round = i.1 then v g else 0) ≤ v g := by
      by_cases hr : g.round < n
      · rw [Finset.sum_eq_single_of_mem (⟨g.round, hr⟩ : Fin n) (Finset.mem_univ _)
          fun i _ hi => ite_eq_right fun he => hi (Fin.ext he.symm)]
        simp
      · rw [Finset.sum_eq_zero fun i _ => ite_eq_right fun (he : g.round = i.1) => hr (he ▸ i.2)]
        exact zero_le
    calc _ ≤ ∑ i : Fin n, ((if g.round = i.1 then v g else 0) +
          ((pts.find? fun g => g.round == i.1).map v).getD 0) := Finset.sum_le_sum fun i _ => hle i
      _ = _ := Finset.sum_add_distrib
      _ ≤ v g + (pts.map v).sum := add_le_add hone (sum_find?_le v pts)
      _ = _ := by simp

/-- **A value of the ground point at each round, summed over the rounds**, is at most the values
summed over the points (`sum_find?_le`). -/
theorem sum_pointAt_le {M : Type*} [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    [CanonicallyOrderedAdd M] (v : GrindPoint → M) :
    ∑ i : Fin n, ((P.pointAt pts i).map v).getD 0 ≤ (pts.map v).sum := by
  refine (Finset.sum_le_sum fun i _ => ?_).trans (sum_find?_le v pts)
  unfold pointAt
  cases (pts.find? fun g => g.round == i.1) with
  | none => exact le_rfl
  | some g =>
    by_cases hc : (decide (0 < g.bits) && decide (P.dir i = .V_to_P) && decide (P.AfterProver i)) = true
    · simp [Option.filter, hc]
    · simp [Option.filter, hc]

end ProtocolSpec

/-- **The points of component `j`** among the points `(j, g)` of a family of components, in
order. -/
abbrev GrindRoles.pointsOf {ι : Type} [DecidableEq ι] (pts : List (ι × GrindPoint)) (j : ι) :
    List GrindPoint :=
  pts.filterMap fun p => if p.1 = j then some p.2 else none

/-- **A value of the points of each component, summed over the components**, is the value summed
over the points. -/
theorem GrindRoles.sum_pointsOf {ι : Type} [DecidableEq ι] [Fintype ι] {M : Type*}
    [AddCommMonoid M] (v : GrindPoint → M) (pts : List (ι × GrindPoint)) :
    ∑ j, ((GrindRoles.pointsOf pts j).map v).sum = (pts.map fun p => v p.2).sum := by
  induction pts with
  | nil => simp
  | cons p pts ih =>
    have h : ∀ j, ((GrindRoles.pointsOf (p :: pts) j).map v).sum =
        (if p.1 = j then v p.2 else 0) + ((GrindRoles.pointsOf pts j).map v).sum := fun j => by
      by_cases hj : p.1 = j <;> simp [GrindRoles.pointsOf, hj]
    rw [Finset.sum_congr rfl fun j _ => h j, Finset.sum_add_distrib, ih, Finset.sum_ite_eq]
    simp

/-- **The grinding roles of a family of components at points** `(j, g)`: each component's roles
at its own points (`ProtocolSpec.pointRoles`). A GordieHowe composite has its phase points in the
prefix (`lib/gordiehowe/system.h:2508-2519`) and its column points in the joins
(`lib/gordiehowe/domain.h:758-763`). -/
def GrindRoles.ofPoints {ι : Type} [DecidableEq ι] {n : ι → ℕ} (P : (j : ι) → ProtocolSpec (n j))
    (pts : List (ι × GrindPoint)) : GrindRoles n :=
  fun j => (P j).pointRoles (GrindRoles.pointsOf pts j)

/-- **The roles at points are well formed** (`ProtocolSpec.pointRoles_wf`). -/
theorem GrindRoles.ofPoints_wf {ι : Type} [DecidableEq ι] {n : ι → ℕ}
    (P : (j : ι) → ProtocolSpec (n j)) (pts : List (ι × GrindPoint)) (j : ι) :
    GrindRoles.WF (P j) (GrindRoles.ofPoints P pts j) :=
  ProtocolSpec.pointRoles_wf

/-- **A nonce's bytes are a point's** at its component (`ProtocolSpec.exists_mem_of_pointRoles_eq_nonce`). -/
theorem GrindRoles.exists_mem_of_ofPoints_eq_nonce {ι : Type} [DecidableEq ι] {n : ι → ℕ}
    {P : (j : ι) → ProtocolSpec (n j)} {pts : List (ι × GrindPoint)} {j : ι} {i : Fin (n j)}
    {nb : ℕ} (hn : GrindRoles.ofPoints P pts j i = .nonce nb) :
    ∃ p ∈ pts, p.1 = j ∧ p.2.nonceBytes = nb := by
  obtain ⟨g, hg, rfl⟩ := ProtocolSpec.exists_mem_of_pointRoles_eq_nonce hn
  obtain ⟨p, hp, hpg⟩ := List.mem_filterMap.1 hg
  split_ifs at hpg with hj
  cases hpg
  exact ⟨p, hp, hj, rfl⟩

/-- **Without points every role is `off`**, definitionally. -/
theorem GrindRoles.ofPoints_nil {ι : Type} [DecidableEq ι] {n : ι → ℕ}
    (P : (j : ι) → ProtocolSpec (n j)) : GrindRoles.ofPoints P [] = fun _ _ => .off :=
  rfl

end GordieHowe.IOP
