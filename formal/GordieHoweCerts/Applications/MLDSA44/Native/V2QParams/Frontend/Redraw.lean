-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Native.V2QParams.Frontend.Shape
public import GordieHoweCerts.Applications.MLDSA44.Frontend.SampleRedraw

@[expose] public section

/-!
# GordieHowe frontend: `MLDSA44.Native.V2QParams`, SampleInBall drawn twice

The native ML-DSA-44 program at the quantum-sized V2 parameters draws SampleInBall's challenges
twice (`MldsaHSecondDraw`): its facts read from the generated names, name facts and shape facts.
-/

namespace GordieHowe.MLDSA44.Native.V2QParams

open Generated.MLDSA44.Native.V2QParams Program
open Generated.MLDSA44.Native.V2QParams.Names (names)

/-- The native program at the quantum-sized V2 parameters has SampleInBall's second draw. -/
instance : MldsaHSecondDraw program where
  toMldsaHSample := inferInstance
  selectDeltaCopy_kind := NameFacts.sampleSelectDeltaCopyValue_kind
  selectDeltaCopy_field := NameFacts.sampleSelectDeltaCopyValue_field
  memDeltaCopy_kind := NameFacts.sampleMemDeltaCopyValue_kind
  memDeltaCopy_field := NameFacts.sampleMemDeltaCopyValue_field
  selectRouteCopy_body := ShapeFacts.predicate_h2c_2esample_2eselect_232_2eroute_body
  memPermutationCopy_body := ShapeFacts.predicate_h2c_2esample_2emem_232_body
  selectDeltaCopy_mem := by decide
  memDeltaCopy_mem := by decide
  copyChalFacts := ⟨⟨NameFacts.sampleSelectDeltaCopy_size,
      NameFacts.sampleSelectDeltaCopy_sampler, NameFacts.sampleSelectDeltaCopy_field⟩,
    ⟨NameFacts.sampleMemDeltaCopy_size, NameFacts.sampleMemDeltaCopy_sampler,
      NameFacts.sampleMemDeltaCopy_field⟩⟩
  copyPhase := by
    -- The program has one phase, so every source challenge is of phase `1`.
    have hph : ∀ j, program.IsSourceChal j → (program.challenge j).phase = 1 := fun j h => by
      have := h.2.1
      have := h.2.2.1
      rw [Reads.phases] at this
      omega
    have hsrc : ∀ j ∈ names.sourceChallenges, program.IsSourceChal j := fun j hj =>
      NameFacts.isSourceChal_iff.2 (List.mem_map_of_mem hj)
    exact ⟨(hph _ (hsrc _ (by decide))).trans (hph _ (hsrc _ (by decide))).symm,
      (hph _ (hsrc _ (by decide))).trans (hph _ (hsrc _ (by decide))).symm⟩
  copyOrder := by decide
  copies_ne := by decide

end GordieHowe.MLDSA44.Native.V2QParams
