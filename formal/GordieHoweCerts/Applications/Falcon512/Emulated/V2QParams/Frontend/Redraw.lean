-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.Falcon512.Emulated.V2QParams.Frontend.Facts
public import GordieHoweCerts.Generated.Falcon512.Emulated.V2QParams.NameFacts
public import GordieHowe.Applications.Falcon512.Frontend.Redraw

public section

/-!
# GordieHowe frontend: `Falcon512.Emulated.V2QParams`, the selection drawn twice

The emulated Falcon-512 program at the quantum-sized V2 parameters draws `h2p.select.delta` again
as `h2p.select#2.delta`, read by the route's copy `h2p.select#2.route`: the second draw's program
facts (`FalconERedraw`), from the generated shape and name facts and the program's checked redraws
(`RealizedProgram.Derivable.redrawsOk`).
-/

namespace GordieHowe.Falcon512.Emulated.V2QParams

open Generated.Falcon512.Emulated.V2QParams.Program (program)
open Generated.Falcon512.Emulated.V2QParams.Names (names)
open Generated.Falcon512.Emulated.V2QParams.ShapeFacts
open RealizedProgram

/-- **The route's copy is the selection's route at `h2p.select#2.delta`**: the selection's shape
(`selectMatches`) with the copy's body (`predicate_h2p_2eselect_232_2eroute_body`). -/
theorem copyMatches :
    program.SelectMatches 717 512 16 names.selectStart names.selectStep names.selectDone
      names.selectRouteCopy (names.selShape.withDelta names.selectDeltaCopyValue) :=
  { selectMatches (program := program) with
    route := by
      have hCutoff : names.selectCutoffIdx = List.replicate 717 (0, 1, 16) := by decide +kernel
      have hBasis : names.selectBasisIdx = List.replicate 512 (0, 1, 16) := by decide +kernel
      simp only [SelectShape.withDelta, FalconHNames.selShape, shape_reads]
      obtain ⟨t, h⟩ := predicate_h2p_2eselect_232_2eroute_body
      rw [← hCutoff, ← hBasis]
      exact ⟨t, h⟩ }

/-- **The program of `Falcon512.Emulated.V2QParams` draws the selection's challenge twice.** -/
instance : FalconERedraw program where
  copyMatches := copyMatches
  copyRoute := ⟨predicate_h2p_2eselect_232_2eroute_role.1,
    program.inSource_of_source predicate_h2p_2eselect_232_2eroute_role.2⟩
  copyKind := Generated.Falcon512.Emulated.V2QParams.NameFacts.selectDeltaCopyValue_kind
  copyField := Generated.Falcon512.Emulated.V2QParams.NameFacts.selectDeltaCopyValue_field
  copyOk := Generated.Falcon512.Emulated.V2QParams.conditions.derivable.redrawsOk.each _
    (FalconHBase.isSourceChal_delta (program := program)).1 _
    Generated.Falcon512.Emulated.V2QParams.NameFacts.redrawOf_selectDelta
  isSourceChal_copy := Generated.Falcon512.Emulated.V2QParams.NameFacts.isSourceChal_iff.2 (by
    simp only [shape_reads]
    decide)
  copyOrder := by
    simp only [shape_reads]
    decide

end GordieHowe.Falcon512.Emulated.V2QParams
