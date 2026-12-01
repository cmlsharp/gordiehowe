-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Emulated.V2QParams.Frontend.Basic
public import GordieHoweCerts.Applications.MLDSA44.Native.V2QParams.Frontend.Redraw
public import GordieHoweCerts.Applications.MLDSA44.Emulated.Frontend.Redraw

@[expose] public section

/-!
# GordieHowe frontend: `MLDSA44.Emulated.V2QParams`, SampleInBall drawn twice

The emulated ML-DSA-44 program at the quantum-sized V2 parameters holds the native program's
second SampleInBall draw (`MLDSA44.MldsaHSecondDraw` at `MLDSA44.Native.V2QParams`): its names
(`Emulated.MldsaERedrawNames`) and facts (`Emulated.MldsaERedraw`), decided here, give the source
program's soundness at SampleInBall's squared errors (`Emulated.sourceSound`) over `GF(2^256)`.
-/

namespace GordieHowe.MLDSA44.Emulated.V2QParams

open Generated.MLDSA44.Emulated.V2QParams.Program (program)
open Generated.MLDSA44.Emulated.V2QParams (interp)
open RealizedProgram
open scoped NNReal

/-- The native program's names of the second draw. -/
instance : Emulated.MldsaERedrawNames program where
  natSecond := Generated.MLDSA44.Native.V2QParams.Names.names

/-- **The emulated program at the quantum-sized V2 parameters holds the native program's second
draw.** -/
instance : Emulated.MldsaERedraw program where
  toMldsaHSecondDraw :=
    inferInstanceAs (MldsaHSecondDraw Generated.MLDSA44.Native.V2QParams.Program.program)
  secondDrawCorr := by
    have hm : ∀ k ∈ Generated.MLDSA44.Native.V2QParams.Names.names.secondDrawPreds.map
        RealizedProgram.Id.val, (k, heldPred k) ∈ embedData.equals := by
      decide +kernel
    exact fun k hk => holds.equals_at rfl rfl rfl (hm k hk)
  draws_source := by decide
  copies_full := ⟨⟨Generated.MLDSA44.Emulated.V2QParams.NameFacts.sampleSelectDeltaCopy_size,
      Generated.MLDSA44.Emulated.V2QParams.NameFacts.sampleSelectDeltaCopy_sampler,
      Generated.MLDSA44.Emulated.V2QParams.NameFacts.sampleSelectDeltaCopy_field⟩,
    ⟨Generated.MLDSA44.Emulated.V2QParams.NameFacts.sampleMemDeltaCopy_size,
      Generated.MLDSA44.Emulated.V2QParams.NameFacts.sampleMemDeltaCopy_sampler,
      Generated.MLDSA44.Emulated.V2QParams.NameFacts.sampleMemDeltaCopy_field⟩⟩
  phases := Generated.MLDSA44.Emulated.V2QParams.Reads.phases
  secondDrawPreds_eq := Generated.MLDSA44.Native.V2QParams.Names.secondDrawPreds_eq

/-- **The round errors of SampleInBall's challenges drawn twice** over `GF(2^256)`
(`Emulated.sampleEpsSq`). -/
noncomputable abbrev sampleEpsSq : ℕ → ℝ≥0 := Emulated.sampleEpsSq program gf256

/-- **The state function of `Π_P₀`'s soundness** (`Emulated.sourceState`). -/
abbrev sourceState := Emulated.sourceState (program := program) gold4 gf256

/-- **The source program of `MLDSA44.Emulated.V2QParams` is sound at the squared errors**
(`Emulated.sourceSound`). -/
theorem sourceSound :
    program.SourceSound interp rel proj sourceState (program.roundError interp sampleEpsSq) :=
  Emulated.sourceSound

end GordieHowe.MLDSA44.Emulated.V2QParams
