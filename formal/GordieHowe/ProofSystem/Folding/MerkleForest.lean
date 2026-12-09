-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.Merkle.Multiproof

@[expose] public section

/-!
# All parents of a native compressed Merkle opening

The wallet replay supplies the public indices and opened leaf hashes. One
batch of parent equations reads the canonical sibling values and shares
each interior digest between its defining equation and its parent. These
rows are equivalent to the native root reconstruction for any hash oracle.
-/

namespace GordieHowe.Folding.MerkleForest

open GordieHowe.QROM GordieHowe.IOP GordieHowe.SPBCS
open Multiproof

variable {k kN kS L e n : ℕ} {js : List ℕ}
  {lv sv : ℕ → Option (Digest k)} (h : Query k kN kS L → Out k e)

structure Rows (n : ℕ) (js : List ℕ) (lv sv : ℕ → Option (Digest k))
    (w : ℕ → Digest k) : Prop where
  leaf : ∀ i, inTree n js i → n ≤ i → lv (i-n) = some (w i)
  sibling : ∀ i, inTree n js i → i < n → ∀ c, c = 2*i ∨ c = 2*i+1 →
    ¬ inTree n js c → sv c = some (w c)
  node : ∀ i, inTree n js i → i < n → w i = (h (.node (w (2*i)) (w (2*i+1)))).digest

theorem rows_reconstruct {w : ℕ → Digest k} (p : Rows h n js lv sv w)
    (i : ℕ) (hi : inTree n js i) :
    (reconProg n js lv sv i).run h = some (w i) := by
  by_cases hl : n ≤ i
  · rw [reconProg_leaf hi hl, OracleProg.run_pure]
    exact p.leaf i hi hl
  have child (c : ℕ) (hc : c = 2*i ∨ c = 2*i+1) :
      (reconProg n js lv sv c).run h = some (w c) := by
    by_cases hvisit : inTree n js c
    · exact rows_reconstruct p c hvisit
    · rw [reconProg_of_not_inTree hvisit, OracleProg.run_pure]
      exact p.sibling i hi (by omega) c hc hvisit
  rw [reconProg_node hi hl]
  simp only [OracleProg.run_bind, child _ (Or.inl rfl), child _ (Or.inr rfl),
    hashPair, OracleProg.run_query, OracleProg.run_pure]
  rw [p.node i hi (by omega)]
termination_by 2*n-i
decreasing_by all_goals (have := hi.1; rcases hc with rfl | rfl <;> omega)

private theorem defined_visit (hjs : ∀ j ∈ js, j < n) {rt : Digest k}
    (hr : (reconProg n js lv sv 1).run h = some rt)
    (i : ℕ) (hi : inTree n js i) : ∃ d, (reconProg n js lv sv i).run h = some d := by
  by_cases he : i = 1
  · subst i
    exact ⟨rt,hr⟩
  have hpos := hi.1
  have hp := inTree_parent hjs hi (by omega)
  obtain ⟨d,hd⟩ := defined_visit hjs hr (i/2) hp.1
  obtain ⟨a,b,ha,hb,_,_⟩ := run_reconProg_node h hp.1 (by omega) hd
  rcases (show i = 2*(i/2) ∨ i = 2*(i/2)+1 by omega) with hl | hright
  · exact ⟨a, hl ▸ ha⟩
  · exact ⟨b, hright ▸ hb⟩
termination_by i

theorem reconstruct_iff_rows (hjs : ∀ j ∈ js, j < n) (hroot : inTree n js 1)
    (rt : Digest k) :
    (reconProg n js lv sv 1).run h = some rt ↔
      ∃ w, w 1 = rt ∧ Rows h n js lv sv w := by
  constructor
  · intro hr
    let w := fun i => ((reconProg n js lv sv i).run h).getD rt
    have resolved (i : ℕ) (hi : inTree n js i) :
        (reconProg n js lv sv i).run h = some (w i) := by
      obtain ⟨v,hv⟩ := defined_visit h hjs hr i hi
      simp [w,hv]
    refine ⟨w, by simp [w,hr], ?_, ?_, ?_⟩
    · intro i hi hn
      simpa [reconProg_leaf hi hn] using resolved i hi
    · intro i hi hn c hc outside
      obtain ⟨a,b,ha,hb,_,_⟩ := run_reconProg_node h hi (by omega) (resolved i hi)
      have found : ∃ v, (reconProg n js lv sv c).run h = some v := by
        rcases hc with rfl | rfl
        · exact ⟨a,ha⟩
        · exact ⟨b,hb⟩
      obtain ⟨v,hv⟩ := found
      have hv' := hv
      rw [reconProg_of_not_inTree outside, OracleProg.run_pure] at hv'
      simp [w,hv,hv']
    · intro i hi hn
      obtain ⟨a,b,ha,hb,he,_⟩ := run_reconProg_node h hi (by omega) (resolved i hi)
      simpa [w,ha,hb] using he
  · rintro ⟨w,hr,p⟩
    simpa [hr] using rows_reconstruct h p 1 hroot

/-- Replacing all native parent hashes preserves acceptance of the compressed
opening, including the opened-leaf hashes and the canonical sibling ordering. -/
theorem check_iff_rows (hroot : inTree n js 1) (rt : Digest k)
    (leaves : List (MerkleLeaf kN L)) (path : List (Digest k)) :
    format.Check h n rt js leaves path ↔
      js.Nodup ∧ (∀ j ∈ js, j < n) ∧ leaves.length = js.length ∧
      path.length = (sibNodes n js).length ∧ ∃ w, w 1 = rt ∧
        Rows h n js (leafDigests h js leaves) (lookupAns (sibNodes n js) path) w := by
  rw [MerkleFormat.check_iff]
  change (_ ∧ _ ∧ _ ∧ _ ∧ (treeProg n js leaves path).run h = some rt) ↔ _
  rw [run_treeProg]
  constructor <;> rintro ⟨hnd,hjs,hl,hp,hr⟩ <;> refine ⟨hnd,hjs,hl,hp,?_⟩
  · exact (reconstruct_iff_rows h hjs hroot rt).mp hr
  · exact (reconstruct_iff_rows h hjs hroot rt).mpr hr

private theorem root_of_visited (hjs : ∀ j ∈ js, j < n) (i : ℕ) (hi : inTree n js i) :
    inTree n js 1 := by
  by_cases he : i = 1
  · simpa [he] using hi
  have hpos := hi.1
  exact root_of_visited hjs (i/2) (inTree_parent hjs hi (by omega)).1
termination_by i

/-- The same batch can contain both commitment domains from every wallet.
Public replay has checked the index and framing conditions. One family of
private digest assignments satisfies all rows exactly when every original
compressed opening with these sibling lists accepts. -/
theorem block_check_iff_rows {ι : Type} (trees : ι → ℕ) (queries : ι → List ℕ)
    (roots : ι → Digest k) (leaves : ι → List (MerkleLeaf kN L))
    (paths : ι → List (Digest k))
    (nonempty : ∀ i, ∃ j, j ∈ queries i) (distinct : ∀ i, (queries i).Nodup)
    (bounds : ∀ i j, j ∈ queries i → j < trees i)
    (sizes : ∀ i, (leaves i).length = (queries i).length ∧
      (paths i).length = (sibNodes (trees i) (queries i)).length) :
    (∀ i, format.Check h (trees i) (roots i) (queries i) (leaves i) (paths i)) ↔
      ∃ w : ι → ℕ → Digest k, ∀ i, w i 1 = roots i ∧ Rows h (trees i) (queries i)
        (leafDigests h (queries i) (leaves i)) (lookupAns (sibNodes (trees i) (queries i)) (paths i))
        (w i) := by
  have rooted i : inTree (trees i) (queries i) 1 := by
    obtain ⟨j,hj⟩ := nonempty i
    exact root_of_visited (bounds i) _ (inTree_leaf hj (bounds i j hj))
  constructor
  · intro accepted
    choose w hw using fun i =>
      ((check_iff_rows h (rooted i) (roots i) (leaves i) (paths i)).mp (accepted i)).2.2.2.2
    exact ⟨w,hw⟩
  · rintro ⟨w,hw⟩ i
    exact (check_iff_rows h (rooted i) (roots i) (leaves i) (paths i)).mpr
      ⟨distinct i, bounds i, (sizes i).1, (sizes i).2, w i, hw i⟩

end GordieHowe.Folding.MerkleForest
