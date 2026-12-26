-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.Basic
public import GordieHowe.Foundations.ToMathlib.PMFUniform
public import GordieHowe.Foundations.ToMathlib.PMFTV

/-!
# The attempts of the honest search, in order

The honest search with grinding hashes a chain input for each attempt at a challenge
(lib/random/transcript.h:400-440: one `xof` query per nonce tried). Zero knowledge reprograms the
oracle at every such input, so lazy sampling (`tvDist_lazy_le`) runs over the attempts, not the
challenges.

* `AttIdx att`: the attempts, `att c` of them at challenge `c`, as pairs of a challenge and an
  attempt number.
* `attOrder`: the attempts ordered by the global round of their challenge, then by number. An
  attempt's chain input reads only the streams of earlier challenges, all of whose attempts come
  first.
* `attList`: the attempts in this order, without repeats and with every attempt.
* `card_attIdx`: there are `∑ c, att c` attempts.
* `spliceSwap`, `map_splice_uniform`: putting fresh uniform rests into the attempts chosen by
  their heads leaves the attempts uniform. Zero knowledge draws the rest of each challenge's taken
  attempt afresh this way.

Everything here is stated for an arbitrary attempt count `att`, so it serves any presentation of
the compiled model.
-/

@[expose] public section

namespace GordieHowe.SPBCS

open GordieHowe.IOP IOP.SPTerm

variable {ι : Type} {t : SPTerm ι} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}

/-- **The attempts**: `att c` attempts at challenge `c`. -/
abbrev AttIdx (P : (j : ι) → ProtocolSpec (n j)) (t : SPTerm ι) (att : ChIdx P t → ℕ) : Type :=
  Σ c : ChIdx P t, Fin (att c)

variable {att : ChIdx P t → ℕ}

/-- The position of an attempt in the order: its challenge's global round, then its number. -/
def attKey (a : AttIdx P t att) : ℕ ×ₗ ℕ := toLex (gIdx a.1, a.2.1)

/-- Distinct attempts have distinct positions. -/
theorem attKey_injective : Function.Injective (attKey (P := P) (t := t) (att := att)) := by
  rintro ⟨c, j⟩ ⟨c', j'⟩ h
  simp only [attKey, toLex_inj, Prod.mk.injEq] at h
  obtain rfl := gIdx_injective h.1
  obtain rfl := Fin.ext h.2
  rfl

/-- **The attempts in order** (not an instance, as `chOrder`): by the global round of their
challenge, then by number. -/
abbrev attOrder (P : (j : ι) → ProtocolSpec (n j)) (t : SPTerm ι) (att : ChIdx P t → ℕ) :
    LinearOrder (AttIdx P t att) :=
  LinearOrder.lift' attKey attKey_injective

/-- **An attempt at an earlier challenge comes first.** -/
theorem attOrder_lt_of_lt {a b : AttIdx P t att} (h : (chOrder P t).lt a.1 b.1) :
    (attOrder P t att).lt a b := by
  change attKey a < attKey b
  exact Prod.Lex.toLex_lt_toLex.2 (Or.inl h)

/-- **The attempts in order**, as a list: the challenges in global round order, and the attempts
of each by number. -/
def attList (P : (j : ι) → ProtocolSpec (n j)) (t : SPTerm ι) (att : ChIdx P t → ℕ) :
    List (AttIdx P t att) :=
  (chList P t).flatMap fun c => (List.finRange (att c)).map fun j => ⟨c, j⟩

theorem nodup_attList : (attList P t att).Nodup := by
  refine List.nodup_flatMap.2 ⟨fun c _ => (List.nodup_finRange _).map fun j j' h => ?_, ?_⟩
  · exact eq_of_heq (Sigma.mk.inj h).2
  · refine nodup_chList.pairwise_of_forall_ne fun c _ c' _ hcc => ?_
    refine List.disjoint_left.2 fun a ha ha' => hcc ?_
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
    obtain ⟨j', -, he⟩ := List.mem_map.1 ha'
    exact (congrArg Sigma.fst he).symm

theorem mem_attList (a : AttIdx P t att) : a ∈ attList P t att :=
  List.mem_flatMap.2 ⟨a.1, mem_chList a.1, List.mem_map.2 ⟨a.2, List.mem_finRange _, rfl⟩⟩

/-- **There are `∑ c, att c` attempts.** -/
theorem card_attIdx [∀ j i, Fintype ((P j).Challenge i)] :
    Fintype.card (AttIdx P t att) = ∑ c : ChIdx P t, att c := by
  simp [Fintype.card_sigma]

/-! ### Fresh rests at the chosen attempts -/

section Splice

variable {A C St : Type} [DecidableEq A]
  {Hd Rt : C → Type} (owner : A → C) (sp : ∀ c, St ≃ Hd c × Rt c)

/-- **The head of `a` with the rest of `b`** in the split of `c`. -/
def mixRest (c : C) (a b : St) : St := (sp c).symm ((sp c a).1, (sp c b).2)

theorem mixRest_mixRest (c : C) (a b : St) :
    mixRest sp c (mixRest sp c a b) (mixRest sp c b a) = a := by
  simp [mixRest]

theorem head_mixRest (c : C) (a b : St) : (sp c (mixRest sp c a b)).1 = (sp c a).1 := by
  simp [mixRest]

variable (sel : (A → St) → C → A)

/-- **The selection reads the heads alone**, and selects an attempt of each challenge. -/
structure HeadSelect : Prop where
  owner_sel : ∀ s c, owner (sel s c) = c
  sel_congr : ∀ s s', (∀ a, (sp (owner a) (s a)).1 = (sp (owner a) (s' a)).1) → sel s = sel s'

/-- **Exchanging the rests of the selected attempts with the fresh rests**: the attempts keep
their heads, the selected ones take the rest of the fresh stream of their challenge, and the fresh
streams take the rest of the selected attempt. -/
def spliceSwapFun (p : (A → St) × (C → St)) : (A → St) × (C → St) :=
  (fun a => if a = sel p.1 (owner a) then mixRest sp (owner a) (p.1 a) (p.2 (owner a)) else p.1 a,
    fun c => mixRest sp c (p.2 c) (p.1 (sel p.1 c)))

variable {owner sp sel}

theorem sel_spliceSwapFun (hs : HeadSelect owner sp sel) (p : (A → St) × (C → St)) :
    sel (spliceSwapFun owner sp sel p).1 = sel p.1 :=
  hs.sel_congr _ _ fun a => by
    simp only [spliceSwapFun]
    split_ifs
    · exact head_mixRest sp _ _ _
    · rfl

theorem spliceSwapFun_spliceSwapFun (hs : HeadSelect owner sp sel) (p : (A → St) × (C → St)) :
    spliceSwapFun owner sp sel (spliceSwapFun owner sp sel p) = p := by
  have hsel := sel_spliceSwapFun hs p
  obtain ⟨s, ρ⟩ := p
  -- the selected attempt of each challenge, before and after
  have hsa : ∀ c, (spliceSwapFun owner sp sel (s, ρ)).1 (sel s c) =
      mixRest sp c (s (sel s c)) (ρ c) := fun c => by
    simp only [spliceSwapFun, hs.owner_sel, ↓reduceIte]
  refine Prod.ext (funext fun a => ?_) (funext fun c => ?_)
  · change (if a = sel (spliceSwapFun owner sp sel (s, ρ)).1 (owner a) then _ else _) = s a
    rw [hsel]
    by_cases ha : a = sel s (owner a)
    · rw [if_pos ha]
      have h1 : (spliceSwapFun owner sp sel (s, ρ)).1 a = mixRest sp (owner a) (s a) (ρ (owner a)) :=
        by simp only [spliceSwapFun, if_pos ha]
      have h2 : (spliceSwapFun owner sp sel (s, ρ)).2 (owner a) =
          mixRest sp (owner a) (ρ (owner a)) (s a) := by
        simp only [spliceSwapFun]
        rw [← ha]
      rw [h1, h2, mixRest_mixRest]
    · rw [if_neg ha]
      simp only [spliceSwapFun, if_neg ha]
  · change mixRest sp c ((spliceSwapFun owner sp sel (s, ρ)).2 c)
      ((spliceSwapFun owner sp sel (s, ρ)).1 (sel (spliceSwapFun owner sp sel (s, ρ)).1 c)) = ρ c
    rw [hsel, hsa]
    simp only [spliceSwapFun]
    exact mixRest_mixRest sp c (ρ c) (s (sel s c))

/-- **The exchange of rests is an equivalence** (its own inverse). -/
def spliceSwap (hs : HeadSelect owner sp sel) : (A → St) × (C → St) ≃ (A → St) × (C → St) where
  toFun := spliceSwapFun owner sp sel
  invFun := spliceSwapFun owner sp sel
  left_inv := spliceSwapFun_spliceSwapFun hs
  right_inv := spliceSwapFun_spliceSwapFun hs

/-- **Fresh rests at the selected attempts leave the attempts uniform**: for uniform attempts and
uniform fresh streams, the attempts with the selected ones' rests taken from the fresh streams of
their challenges are uniform. -/
theorem map_splice_uniform [Fintype A] [Fintype C] [DecidableEq C] [Fintype St] [Nonempty St]
    (hs : HeadSelect owner sp sel) :
    (PMF.uniformOfFintype ((A → St) × (C → St))).map (fun p => (spliceSwapFun owner sp sel p).1) =
      PMF.uniformOfFintype (A → St) := by
  rw [show (fun p => (spliceSwapFun owner sp sel p).1) = Prod.fst ∘ spliceSwap hs from rfl,
    ← PMF.map_comp, PMF.map_uniformOfFintype_equiv, PMF.map_fst_uniformOfFintype]

end Splice

end GordieHowe.SPBCS
