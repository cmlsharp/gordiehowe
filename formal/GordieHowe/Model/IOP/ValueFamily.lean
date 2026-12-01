-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.OneMove
public import GordieHowe.Model.IOP.CompletenessAppend
public import GordieHowe.Model.IOP.UniformTranscript

@[expose] public section

/-!
# Value families of one-move and appended protocols

Causal transcript families that are value families (`ValuesBijective`): one prover message
(`msgT`) and one fresh challenge (`chT`) on the one-move protocols `one`, a family followed by
families that depend on its transcript (`valuesBijective_appendDep`), and the consequence for
laws: two value families have the same transcript law at every challenge vector under uniform
values (`identDistrib_of_valuesBijective`).
-/

namespace GordieHowe.IOP.CausalTranscript

open IOP.ProtocolSpec

section Dep

variable {n₁ n₂ : ℕ} {P₁ : ProtocolSpec n₁} {P₂ : ProtocolSpec n₂}

/-- **One prover message** on the protocol `one .P_to_V Msg`.

Running time: constant. This running time is argued here, not proved in Lean. -/
def msgT {Msg : Type} (m : Msg) : CausalTranscript (one .P_to_V Msg) := oneMessage m

/-- **One fresh challenge** on the protocol `one .V_to_P Msg`.

Running time: constant. This running time is argued here, not proved in Lean. -/
def chT (Msg : Type) : CausalTranscript (one .V_to_P Msg) := oneChallenge Msg

/-- One fresh challenge is a value family with no value. -/
theorem valuesBijective_chT (Msg : Type) : ValuesBijective fun _ : Unit => chT Msg :=
  valuesBijective_oneChallenge Msg

/-- One prover message is a value family whose value is the message. -/
theorem valuesBijective_msgT (Msg : Type) : ValuesBijective fun m : Msg => msgT m :=
  valuesBijective_oneMessage Msg

/-- **A value family followed by value families that depend on its transcript** is a value family
whose value is the pair. -/
theorem valuesBijective_appendDep {V₁ V₂ : Type} (f₁ : V₁ → CausalTranscript P₁)
    (f₂ : P₁.Transcript (Fin.last n₁) → V₂ → CausalTranscript P₂)
    (h₁ : ValuesBijective f₁) (h₂ : ∀ t, ValuesBijective (f₂ t)) :
    ValuesBijective fun v : V₁ × V₂ => (f₁ v.1).append fun t => f₂ t v.2 := by
  constructor
  · rintro ⟨ch, v₁, v₂⟩ ⟨ch', v₁', v₂'⟩ h
    have hl := congrArg Transcript.left h
    simp only [append_left] at hl
    obtain ⟨hcl, hv₁⟩ := Prod.ext_iff.mp (h₁.1 (a₁ := (ch.left, v₁)) (a₂ := (ch'.left, v₁')) hl)
    have hr := congrArg Transcript.right h
    simp only [append_right] at hr
    simp only at hcl hv₁
    rw [hcl, hv₁] at hr
    obtain ⟨hcr, hv₂⟩ := Prod.ext_iff.mp
      ((h₂ _).1 (a₁ := (ch.right, v₂)) (a₂ := (ch'.right, v₂')) hr)
    simp only at hcr hv₂
    rw [Challenges.ext_left_right hcl hcr, hv₁, hv₂]
  · intro t
    obtain ⟨⟨c₁, v₁⟩, h1⟩ := h₁.2 t.left
    obtain ⟨⟨c₂, v₂⟩, h2⟩ := (h₂ t.left).2 t.right
    refine ⟨(Challenges.join c₁ c₂, v₁, v₂), transcriptEquiv.injective (Prod.ext ?_ ?_)⟩
    · show (((f₁ v₁).append fun t => f₂ t v₂).transcript (Challenges.join c₁ c₂)).left = t.left
      rw [append_left, Challenges.left_join]
      exact h1
    · show (((f₁ v₁).append fun t => f₂ t v₂).transcript (Challenges.join c₁ c₂)).right =
        t.right
      rw [append_right, Challenges.left_join, Challenges.right_join]
      have h1' : (f₁ v₁).transcript c₁ = t.left := h1
      rw [h1']
      exact h2

/-- **A dependent family after a phase with no value** (a value family on `Unit`, such as fresh
challenges) is a value family with the same value. -/
theorem valuesBijective_unit_appendDep {V : Type} (H : CausalTranscript P₁)
    (hH : ValuesBijective fun _ : Unit => H)
    (f : P₁.Transcript (Fin.last n₁) → V → CausalTranscript P₂)
    (h : ∀ t, ValuesBijective (f t)) :
    ValuesBijective fun v : V => H.append fun t => f t v :=
  ((valuesBijective_appendDep (fun _ : Unit => H) (fun t v => f t v) hH h).comp_equiv
    (Equiv.punitProd V).symm).congr fun _ _ => rfl

/-- A dependent family after one fresh challenge is a value family with the same value. -/
theorem valuesBijective_oneChallenge_appendDep {Msg V : Type}
    (f : (one .V_to_P Msg).Transcript (Fin.last 1) → V → CausalTranscript P₂)
    (h : ∀ t, ValuesBijective (f t)) :
    ValuesBijective fun v : V => (chT Msg).append fun t => f t v :=
  valuesBijective_unit_appendDep (chT Msg) (valuesBijective_chT Msg) f h

/-- One prover message moved by a bijection of its value is a value family. -/
theorem valuesBijective_oneMessage_equiv {Msg V : Type} (e : V ≃ Msg) :
    ValuesBijective fun v : V => msgT (e v) :=
  ((valuesBijective_msgT Msg).comp_equiv e).congr fun _ _ => rfl

end Dep

/-- **Two value families have the same law at every challenge vector**: under uniform values,
the transcripts at the challenges `ch` are identically distributed. -/
theorem identDistrib_of_valuesBijective {n : ℕ} {P : ProtocolSpec n} {V : Type} [Fintype V]
    [Nonempty V] {f g : V → CausalTranscript P} (hf : ValuesBijective f)
    (hg : ValuesBijective g) (ch : P.Challenges) :
    (fun v => (f v).transcript ch) =ᵈ (fun v => (g v).transcript ch) := by
  classical
  let E := Equiv.ofBijective _ hg
  have hy : ∀ v, (g (E.symm ((f v).transcript ch)).2).transcript
      (E.symm ((f v).transcript ch)).1 = (f v).transcript ch := fun v =>
    E.apply_symm_apply ((f v).transcript ch)
  have hch : ∀ v, (E.symm ((f v).transcript ch)).1 = ch := fun v => by
    funext i
    have h1 := (g (E.symm ((f v).transcript ch)).2).challenge (E.symm ((f v).transcript ch)).1 i
    have h2 := (f v).challenge ch i
    rw [hy v] at h1
    exact h1.symm.trans h2
  have he : ∀ v, (f v).transcript ch = (g (E.symm ((f v).transcript ch)).2).transcript ch :=
    fun v => by
      conv_lhs => rw [← hy v]
      rw [hch v]
  have hinj : Function.Injective fun v => (E.symm ((f v).transcript ch)).2 := by
    intro v v' h
    have h' : (f v).transcript ch = (f v').transcript ch := by
      rw [he v, he v']
      exact congrArg (fun y => (g y).transcript ch) h
    exact (Prod.ext_iff.mp (hf.1 (a₁ := (ch, v)) (a₂ := (ch, v')) h')).2
  exact IdentDistrib.of_equiv (Equiv.ofBijective _ (Finite.injective_iff_bijective.mp hinj)) he

end GordieHowe.IOP.CausalTranscript
