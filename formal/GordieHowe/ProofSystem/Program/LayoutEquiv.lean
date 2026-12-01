-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.Phased

@[expose] public section

/-!
# Equivalent phase layouts

A **label equivalence** of two phase layouts `L` and `L'` with `K` phases: an equivalence of each
phase's challenges (`ch`), a bijection from the labels of `L'` to those of `L` (`late`) that keeps
each label's phase (`phase`) and its message order (`msgBefore`), and an additive equivalence of
the masking spaces along it (`mask`).

Along it the pads and the runs correspond (`pads`, `run`), an honest computation of `L` gives one
of `L'` (`transport`), the honest run of the transported computation is the image of the honest run
(`honestRun_transport`), the pad order is carried over (`padOrder_transport`), and a uniform honest
run of the transported computation gives a uniform honest run (`uniform_of_transport`).
-/

namespace GordieHowe
open IOP

namespace RealizedProgram.ProofSystem.PhaseLayout

variable {K : ℕ}

/-- **A label equivalence of two phase layouts**: the challenges of each phase in bijection, the
labels of `L'` in bijection with those of `L` keeping phases and the message order, and each
masking space of `L` additively equivalent to the masking space of the corresponding label of
`L'`. -/
structure LabelEquiv (L L' : PhaseLayout K) where
  /-- The challenges of phase `k`. -/
  ch : ∀ k, L.Ch k ≃ L'.Ch k
  /-- The labels. -/
  late : L'.Late ≃ L.Late
  /-- A label keeps its phase. -/
  phase : ∀ l, L.phase (late l) = L'.phase l
  /-- A label keeps its place in the message order. -/
  msgBefore : ∀ l l', L.MsgBefore (late l) (late l') ↔ L'.MsgBefore l l'
  /-- The masking spaces. -/
  mask : ∀ l, L.Mask (late l) ≃+ L'.Mask l

namespace LabelEquiv

variable {L L' : PhaseLayout K} (E : LabelEquiv L L')

/-- **The pads along a label equivalence**: reindexed along the labels (`Equiv.piCongrLeft'`),
then carried along the masking spaces. -/
def pads : L.Pads ≃ L'.Pads :=
  (Equiv.piCongrLeft' L.Mask E.late.symm).trans (Equiv.piCongrRight fun l => (E.mask l).toEquiv)

/-- The pads along a label equivalence, at a label. -/
theorem pads_apply (π : L.Pads) (l : L'.Late) : E.pads π l = E.mask l (π (E.late l)) := rfl

/-- **The challenges along a label equivalence.** -/
def chals : (∀ k, L.Ch k) ≃ ∀ k, L'.Ch k := Equiv.piCongrRight E.ch

/-- **The runs along a label equivalence.** -/
def run : L.Run ≃ L'.Run :=
  (Run.equivProd L).trans ((E.chals.prodCongr E.pads).trans (Run.equivProd L').symm)

/-- **An honest computation of `L` as one of `L'`**: the values at the corresponding challenges and
pads, carried along the masking spaces. -/
def transport (late : (∀ k, L.Ch k) → L.Pads → ∀ l, L.Mask l) :
    (∀ k, L'.Ch k) → L'.Pads → ∀ l, L'.Mask l :=
  fun c π => E.pads (late (E.chals.symm c) (E.pads.symm π))

/-- **The honest run of the transported computation is the image of the honest run.** -/
theorem honestRun_transport (late : (∀ k, L.Ch k) → L.Pads → ∀ l, L.Mask l)
    (c : ∀ k, L.Ch k) (π : L.Pads) :
    L'.honestRun (E.transport late) (E.chals c) (E.pads π) = E.run (L.honestRun late c π) := by
  refine Run.ext rfl ?_
  funext l
  simp only [honestRun, PadMasked.messages_apply, transport, Equiv.symm_apply_apply, pads_apply,
    run, Run.equivProd, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map, Equiv.coe_fn_mk,
    Equiv.coe_fn_symm_mk, map_add]

/-- **The pad order is carried along a label equivalence.** -/
theorem padOrder_transport {late : (∀ k, L.Ch k) → L.Pads → ∀ l, L.Mask l} (h : L.PadOrder late) :
    L'.PadOrder (E.transport late) := by
  intro c j p p' hp
  simp only [transport, pads_apply]
  refine congrArg (E.mask j) (h _ (E.late j) fun i hi => ?_)
  obtain ⟨m, rfl⟩ := E.late.surjective i
  have hq : ∀ q : L'.Pads, E.mask m (E.pads.symm q (E.late m)) = q m := fun q => by
    rw [← pads_apply, Equiv.apply_symm_apply]
  exact (E.mask m).injective ((hq p).trans ((hp m ((E.msgBefore m j).1 hi)).trans (hq p').symm))

/-- **A uniform honest run along a label equivalence**: when the honest run of the transported
computation is uniform under uniform challenges and pads, so is the honest run. -/
theorem uniform_of_transport {late : (∀ k, L.Ch k) → L.Pads → ∀ l, L.Mask l}
    (h : Uniform fun x : (∀ k, L'.Ch k) × L'.Pads => L'.honestRun (E.transport late) x.1 x.2) :
    Uniform fun x : (∀ k, L.Ch k) × L.Pads => L.honestRun late x.1 x.2 := by
  have h₁ := (h.comp_equiv (E.chals.prodCongr E.pads)).comp E.run.symm
  refine (IdentDistrib.of_equiv (Equiv.refl _) fun x => ?_).trans (h₁.trans (Uniform.of_equiv _))
  simp only [Function.comp_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    honestRun_transport, Equiv.symm_apply_apply]

end LabelEquiv

end RealizedProgram.ProofSystem.PhaseLayout

end GordieHowe
