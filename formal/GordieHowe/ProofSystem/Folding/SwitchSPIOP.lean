-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.SPIOP

@[expose] public section

/-!
# A fixed parent-column oracle in the spBCS IOP format

One prover message is one Merkle tree with `N` column leaves. Each leaf is
all 16 symbols of that column. A fixed set of distinct columns is exposed
by the query phase. This is the parent half of one code switch; the full
adaptive four-round switch and its byte codecs are separate constructions.
-/

namespace GordieHowe.Folding.SwitchSPIOP

open GordieHowe.IOP GordieHowe.IOP.SPTerm GordieHowe.SPBCS
open scoped Classical

variable {K : Type} [Field K] {N : ℕ}

abbrev Column (K : Type) := Fin 16 → K
abbrev Table (K : Type) (N : ℕ) := Fin N → Column K

/-- The one message is a parent column table. -/
def protocol : ProtocolSpec 1 where
  dir := fun _ => .P_to_V
  «Type» := fun _ => Table K N

/-- The one-message protocol has no verifier challenge round. -/
theorem no_challenge (i : (protocol (K := K) (N := N)).ChallengeIdx) : False := by
  obtain ⟨j, hj⟩ := i
  have heq : j = (0 : Fin 1) := Subsingleton.elim _ _
  subst j
  simp [protocol] at hj

instance (i : (protocol (K := K) (N := N)).ChallengeIdx) :
    Fintype ((protocol (K := K) (N := N)).Challenge i) :=
  (no_challenge i).elim

instance (i : (protocol (K := K) (N := N)).ChallengeIdx) :
    DecidableEq ((protocol (K := K) (N := N)).Challenge i) :=
  (no_challenge i).elim

/-- The sole prover message is exactly one `N`-leaf Merkle tree. -/
def columnShape : MessageShape (Table K N) :=
  MessageShape.trees 1 (fun _ => N) (fun _ => Column K) (fun _ _ => 0)
    { toFun := fun U _ j => U j
      invFun := fun f j => f 0 j
      left_inv := by intro U; funext j; rfl
      right_inv := by intro f; funext t j; have ht : t = 0 := Subsingleton.elim _ _; subst t; rfl }

/-- The typed spBCS component, with one authenticated column per leaf. -/
def component : CompIOP (protocol (K := K) (N := N)) where
  NonOracle := fun _ => Unit
  nTrees := fun _ => 1
  nLeaves := fun _ _ => N
  Leaf := fun _ _ => Column K
  leafDefault := fun _ _ _ => 0
  parts := fun _ => columnShape.parts

/-- A fixed set of distinct parent columns, sampled after the commitment. -/
def queryPos (Q : Finset (Fin N)) :
    List (CausalPos (t := SPTerm.leaf PUnit.unit)
      (comp := fun _ => component (K := K) (N := N))) :=
  Q.sort (· ≤ ·) |>.map fun j => ⟨.here PUnit.unit, ⟨⟨0, rfl⟩, ⟨0, by simp [component]⟩, j⟩⟩

/-- This fixed-shape component requests exactly the chosen columns. -/
theorem mem_queryPos (Q : Finset (Fin N)) (j : Fin N) :
    (⟨.here PUnit.unit, ⟨⟨0, rfl⟩, ⟨0, by simp [component]⟩, j⟩⟩ :
      CausalPos (t := SPTerm.leaf PUnit.unit)
        (comp := fun _ => component (K := K) (N := N))) ∈ queryPos (K := K) Q ↔ j ∈ Q := by
  simp only [queryPos, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨a, ha, h⟩
    have : a = j := by cases h; rfl
    exact this ▸ ha
  · intro hj
    exact ⟨j, hj, rfl⟩

/-- The column read by the IOP verifier from the committed parent table. -/
def columnAt (f : FullTr (fun _ : PUnit => protocol (K := K) (N := N))
    (SPTerm.leaf PUnit.unit)) (j : Fin N) : Column K :=
  f (.here PUnit.unit) ⟨0, by decide⟩ j

/-- The fixed-column verifier compares precisely the requested leaves. -/
noncomputable def verifier (Q : Finset (Fin N)) (expected : Table K N)
    (f : FullTr (fun _ : PUnit => protocol (K := K) (N := N))
      (SPTerm.leaf PUnit.unit)) : Bool :=
  decide (∀ j ∈ Q, columnAt f j = expected j)

/-- The one-stage IOP uses the spBCS oracle-message shape and authenticates
exactly its selected parent columns. -/
noncomputable def oneStage (Q : Finset (Fin N)) :
    SPIOP (fun _ : PUnit => protocol (K := K) (N := N))
      (SPTerm.leaf PUnit.unit) (Table K N) where
  comp := fun _ => component
  V := fun expected f => verifier Q expected f
  pos := fun _ => queryPos Q
  pos_nodup := by
    intro _
    unfold queryPos
    apply List.Nodup.map_on
    · intro a _ b _ h
      cases h
      rfl
    · exact Finset.sort_nodup Q _
  reads := by
    intro expected f f' _ _ hl
    have hcol : ∀ j ∈ Q, columnAt f j = columnAt f' j := by
      intro j hj
      have hq := hl _ ((mem_queryPos (K := K) Q j).mpr hj)
      dsimp [component, columnShape, columnAt, MessageShape.trees] at hq ⊢
      exact hq
    have hiff : (∀ j ∈ Q, columnAt f j = expected j) ↔
        (∀ j ∈ Q, columnAt f' j = expected j) := by
      constructor <;> intro h j hj
      · rw [← hcol j hj]; exact h j hj
      · rw [hcol j hj]; exact h j hj
    simp only [verifier, hiff]

/-- Query locality in the concrete instance identifies exactly the `Q`
Merkle leaf indices, rather than an abstract oracle view. -/
theorem oneStage_queries_iff (Q : Finset (Fin N)) (j : Fin N)
    (ch : Chs (fun _ : PUnit => protocol (K := K) (N := N))
      (SPTerm.leaf PUnit.unit)) :
    (⟨.here PUnit.unit, ⟨⟨0, rfl⟩, ⟨0, by change 0 < 1; decide⟩, j⟩⟩ :
      CausalPos (t := SPTerm.leaf PUnit.unit)
        (comp := (oneStage (K := K) Q).comp)) ∈ (oneStage (K := K) Q).pos ch ↔ j ∈ Q :=
  mem_queryPos Q j

end GordieHowe.Folding.SwitchSPIOP
