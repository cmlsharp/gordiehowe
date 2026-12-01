-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.Sealed
public import GordieHowe.SPBCS.TermIso

@[expose] public section

/-!
# A seal leaf along an isomorphism of causal orders

The verifier's chain nodes (`SealNode.comap`), the seal relation (`SealReaches.comap`) and a seal
leaf (`SealLeaf.comap`) carry over along an isomorphism of causal orders that keeps the labels
(`LeafIso.KeepsLabels`), with the merges read along it (`Merges.comap`); so do the visibility
of a leaf and of a sink (`Merges.visible_leaf_comap`, `Merges.visible_sink_comap`).
-/

namespace GordieHowe.SPBCS

open GordieHowe.IOP IOP.SPTerm

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)} {t t' : SPTerm ι}
  (e : LeafIso t t') {Mg : Merges t'}

/-- **A node of the verifier's chains of `t'`, at `t`** along `e`. -/
def SealNode.comap : SealNode Mg → SealNode (Mg.comap e)
  | .input p r => .input (e.symm p) r
  | .point p r => .point (e.symm p) r
  | .final s => .final s

variable {e}

theorem isChallengeRound_of_label {t₁ t₂ : SPTerm ι} {p : t₁.Leaf} {q : t₂.Leaf} {r : ℕ}
    (h : p.label = q.label) (hc : IsChallengeRound P q r) : IsChallengeRound P p r := by
  unfold IsChallengeRound
  rw [h]
  exact hc

theorem Merges.visible_leaf_comap {q p : t'.Leaf} (hv : (Merges.Obs.leaf q : Mg.Obs).Visible p) :
    (Merges.Obs.leaf (e.symm q) : (Mg.comap e).Obs).Visible (e.symm p) := by
  refine ⟨e.symm.map_rel_iff.2 hv.1, fun s hs hm => hv.2 s ?_ ?_⟩
  · have hs' : Mg.part s (e (e.symm q)) := hs
    rwa [RelIso.apply_symm_apply] at hs'
  · have hm' : Mg.mem s (e (e.symm p)) := hm
    rwa [RelIso.apply_symm_apply] at hm'

theorem Merges.visible_sink_comap {s : Mg.Site} {p : t'.Leaf}
    (hv : (Merges.Obs.sink s : Mg.Obs).Visible p) :
    (Merges.Obs.sink s : (Mg.comap e).Obs).Visible (e.symm p) := by
  refine ⟨?_, fun s' hs hm => hv.2 s' ?_ ?_⟩
  · rcases hv.1 with h | h
    · refine Or.inl ?_
      change Mg.mem s (e (e.symm p))
      rwa [RelIso.apply_symm_apply]
    · refine Or.inr fun q hq => ?_
      have h' := h (e q) hq
      rw [← RelIso.apply_symm_apply e p] at h'
      exact e.map_rel_iff.1 h'
  · intro q hq
    have := hs (e.symm q) (by change Mg.mem s (e (e.symm q)); rwa [RelIso.apply_symm_apply])
    change Mg.part s' (e (e.symm q)) at this
    rwa [RelIso.apply_symm_apply] at this
  · change Mg.mem s' (e (e.symm p)) at hm
    rwa [RelIso.apply_symm_apply] at hm

/-- **The seal relation along an isomorphism that keeps the labels.** -/
theorem SealReaches.comap (hlab : e.KeepsLabels) {z : t.Leaf} {N : SealNode Mg}
    (h : SealReaches Mg P (e z) N) : SealReaches (Mg.comap e) P z (N.comap e) := by
  induction h with
  | sealInput =>
    change SealReaches (Mg.comap e) P z (.input (e.symm (e z)) 0)
    rw [RelIso.symm_apply_apply]
    exact .sealInput
  | point_input hc hlt hr' _ ih =>
    exact .point_input (isChallengeRound_of_label (hlab.label_symm _) hc) hlt
      (by rw [hlab.label_symm]; exact hr') ih
  | point_leaf hc hv hr' _ ih =>
    exact .point_leaf (isChallengeRound_of_label (hlab.label_symm _) hc)
      (Merges.visible_leaf_comap hv) (by rw [hlab.label_symm]; exact hr') ih
  | point_sink hc hv _ ih =>
    exact .point_sink (isChallengeRound_of_label (hlab.label_symm _) hc)
      (Merges.visible_sink_comap hv) ih
  | input_point hc _ ih =>
    exact .input_point (isChallengeRound_of_label (hlab.label_symm _) hc) ih
  | final_leaf hs hr _ ih =>
    refine .final_leaf ?_ (by rw [hlab.label_symm]; exact hr) ih
    change Mg.part _ (e (e.symm _))
    rwa [RelIso.apply_symm_apply]
  | final_sink hs _ ih =>
    refine .final_sink (fun q hq => ?_) ih
    exact hs (e q) hq

/-- **A seal leaf along an isomorphism of causal orders that keeps the labels.** -/
theorem SealLeaf.comap (hlab : e.KeepsLabels) {z : t.Leaf} (hz : SealLeaf Mg P (e z)) :
    SealLeaf (Mg.comap e) P z where
  pos := hlab z ▸ hz.pos
  prover := by
    have := hz.prover
    rw [hlab z] at this
    exact this
  reaches c := by
    obtain ⟨hr, hd⟩ := isChallengeRound_of_label (P := P) (q := c.leaf) (p := e c.leaf)
      (hlab c.leaf) ⟨c.idx.1.2, c.idx.2⟩
    have := SealReaches.comap hlab (hz.reaches ⟨e c.leaf, ⟨⟨c.idx.1.1, hr⟩, hd⟩⟩)
    change SealReaches (Mg.comap e) P z (.point (e.symm (e c.leaf)) c.idx.1.1) at this
    rwa [RelIso.symm_apply_apply] at this

end GordieHowe.SPBCS
