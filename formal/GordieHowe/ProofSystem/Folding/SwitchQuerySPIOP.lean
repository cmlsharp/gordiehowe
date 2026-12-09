-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchSPIOP

@[expose] public section

/-!
# Adaptive parent-column query as a two-round SPIOP

A parent table is committed in round zero. The verifier then sends a subset
of parent columns in round one. The SPIOP positions are exactly those Merkle
leaves, so its query-locality theorem applies to a query chosen after the
commitment. This is one query phase, not yet the full child-commitment and
sumcheck schedule.
-/

namespace GordieHowe.Folding.SwitchQuerySPIOP

open GordieHowe.IOP GordieHowe.IOP.SPTerm GordieHowe.SPBCS
open SwitchSPIOP
open scoped Classical

variable {K : Type} [Field K] {N : ℕ}

/-- Commit the N-column parent table, then draw an independent subset. -/
abbrev Query (N : ℕ) := {Q : Finset (Fin N) // Q.card = min 178 N}

/-- The deployed query count, capped by the domain size. -/
def queryCount (N : ℕ) : ℕ := min 178 N

def protocol : ProtocolSpec 2 where
  dir i := if i.val = 0 then .P_to_V else .V_to_P
  «Type» i := if i.val = 0 then Table K N else Query N

/-- The prover's only message is a Merkle tree of N 16-symbol columns. -/
def component : CompIOP (protocol (K := K) (N := N)) where
  NonOracle := fun _ => Unit
  nTrees := fun _ => 1
  nLeaves := fun _ _ => N
  Leaf := fun _ _ => Column K
  leafDefault := fun _ _ _ => 0
  parts := fun ⟨j, hj⟩ => by
    have h : j = (0 : Fin 2) := by
      fin_cases j
      · rfl
      · simp [protocol] at hj
    subst j
    exact columnShape.parts

/-- Read the challenge after the parent commitment. -/
def queryOf (ch : Chs (fun _ : PUnit => protocol (K := K) (N := N))
    (SPTerm.leaf PUnit.unit)) : Finset (Fin N) :=
  (ch.at (.here PUnit.unit) ⟨(1 : Fin 2), by simp [protocol]⟩).val

/-- Every verifier challenge opens exactly the pinned number of columns. -/
theorem queryOf_card (ch : Chs (fun _ : PUnit => protocol (K := K) (N := N))
    (SPTerm.leaf PUnit.unit)) : (queryOf ch).card = queryCount N :=
  (ch.at (.here PUnit.unit) ⟨(1 : Fin 2), by simp [protocol]⟩).property

/-- Each selected parent column is one typed Merkle position. -/
def queryPos (Q : Finset (Fin N)) :
    List (CausalPos (t := SPTerm.leaf PUnit.unit)
      (comp := fun _ => component (K := K) (N := N))) :=
  Q.sort (· ≤ ·) |>.map fun j => ⟨.here PUnit.unit, ⟨⟨0, by simp [protocol]⟩,
    ⟨0, by change 0 < 1; decide⟩, j⟩⟩

/-- A query position appears exactly for a sampled column. -/
theorem mem_queryPos (Q : Finset (Fin N)) (j : Fin N) :
    (⟨.here PUnit.unit, ⟨⟨0, by simp [protocol]⟩,
      ⟨0, by change 0 < 1; decide⟩, j⟩⟩ :
      CausalPos (t := SPTerm.leaf PUnit.unit)
        (comp := fun _ => component (K := K) (N := N))) ∈ queryPos (K := K) Q ↔ j ∈ Q := by
  simp only [queryPos, List.mem_map, Finset.mem_sort]
  constructor
  · rintro ⟨a, ha, h⟩
    have : a = j := by cases h; rfl
    exact this ▸ ha
  · intro hj
    exact ⟨j, hj, rfl⟩

/-- The committed column at index j. -/
def columnAt (f : FullTr (fun _ : PUnit => protocol (K := K) (N := N))
    (SPTerm.leaf PUnit.unit)) (j : Fin N) : Column K :=
  f (.here PUnit.unit) ⟨0, by decide⟩ j

/-- The verifier compares only the sampled parent columns. -/
noncomputable def verifier (expected : Table K N)
    (f : FullTr (fun _ : PUnit => protocol (K := K) (N := N))
      (SPTerm.leaf PUnit.unit)) : Bool :=
  decide (∀ j ∈ queryOf f.challenges, columnAt f j = expected j)

/-- The query-local SPIOP for a post-commitment subset challenge. -/
noncomputable def model :
    SPIOP (fun _ : PUnit => protocol (K := K) (N := N))
      (SPTerm.leaf PUnit.unit) (Table K N) where
  comp := fun _ => component
  V := verifier
  pos := fun ch => queryPos (queryOf ch)
  pos_nodup := by
    intro ch
    unfold queryPos
    apply List.Nodup.map_on
    · intro a _ b _ h
      cases h
      rfl
    · exact Finset.sort_nodup _ _
  reads := by
    intro expected f f' hc _ hl
    have hch : queryOf f.challenges = queryOf f'.challenges := by
      congr 1
      funext c
      exact hc c
    have hcol : ∀ j ∈ queryOf f.challenges, columnAt f j = columnAt f' j := by
      intro j hj
      have hq := hl _ ((mem_queryPos (K := K) _ j).mpr hj)
      dsimp [component, columnShape, columnAt, MessageShape.trees] at hq ⊢
      exact hq
    have hiff : (∀ j ∈ queryOf f.challenges, columnAt f j = expected j) ↔
        (∀ j ∈ queryOf f'.challenges, columnAt f' j = expected j) := by
      rw [← hch]
      constructor <;> intro h j hj
      · rw [← hcol j hj]; exact h j hj
      · rw [hcol j hj]; exact h j hj
    simp only [verifier, hiff]

end GordieHowe.Folding.SwitchQuerySPIOP
