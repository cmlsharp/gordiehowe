-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.Falcon512.Frontend.Hash
public import GordieHoweCerts.Applications.Falcon512.Emulated.HonestFull
public import GordieHowe.Applications.Falcon512.Emulated.Frontend.Algebra
public import GordieHowe.Applications.Falcon512.Frontend.Redraw
public import GordieHowe.Applications.Configuration.Certified

@[expose] public section

/-!
# GordieHowe: the source program's soundness of an emulated Falcon-512 program drawing `δ` twice

The source program of an emulated Falcon-512 program that draws the selection's challenge
`h2p.select.delta` again as `h2p.select#2.delta` (`FalconERedraw`) is sound
(`redrawSource`, `Configuration.SourceFront`) at the selection's squared error
(`Falcon512.selectEpsSq`): `(717/2^bits)²` at `h2p.select.delta`, `0` elsewhere
(`Falcon512.sourceSound_of_redraws` at the hash view `falconHashView` and domain A's
`algebraSound`). The errors are within the generated bounds (`SourceFront.eps_le_of_frac_sq`):
at the challenges the program does not draw again, `0`; at the first draw, which the program draws
again, within the generated fraction's numerator over the field's size, squared, when the field is
domain `H`'s and the numerator is at least `717`.
-/

namespace GordieHowe.Falcon512.Emulated

open RealizedProgram IOP
open scoped NNReal

variable {program : RealizedProgram} [N : FalconESecondDrawNames program] [FalconACore program]
  [FalconEAlg program] {FH FA : FieldInterp} [HField FH] [EField FA] [Ring.PrimeNode FA]
  [FalconHBase program] [FalconHConsts program FH] [FalconSelField program FH FA]
  [FalconHHash program] [FalconERedraw program]

set_option hygiene false in
local notation "interp" => falconInterpOf FH FA

variable (program FH FA) in
/-- **The state function of `Π_P₀`'s soundness** (`Falcon512.redrawState`) at the hash view
`falconHashView` and domain A's `algebraSound`. -/
abbrev redrawSourceState :=
  redrawState (program := program) (FH := FH) (FA := FA) falconHashView algebraSound

/-- **The source program's soundness of an emulated Falcon-512 program drawing `δ` twice**
(`Configuration.SourceFront`) at a certified program `cp` whose program draws
`h2p.select.delta` again (`hredraw`), in field `0` (`hfield`), with generated numerator at least
`717` there (`hnum`) and honest nodes `bit`, `GF(2^16)` and `GF(p^1)` (`hnodes`): the source
program sound at the selection's squared errors (`sourceSound_of_redraws`), within the generated
bounds (`selectEpsSq_le_of_redrawOf_none`, `selectEpsSq_le_sq`), and the honest nodes' `1`
(`oneNodes`). -/
noncomputable def redrawSource {P : ProofParams} (cp : CertifiedProgram P program interp)
    (hredraw : ∃ j, program.redrawOf N.selectDelta = some j)
    (hfield : program.chalField N.selectDelta = 0)
    (hnum : 717 ≤ (cp.sourceErrors N.selectDelta).1)
    (hnodes : cp.nodes = [(0, "bit"), (0, "GF(2^16)"), (1, "GF(p^1)")]) :
    Configuration.SourceFront cp VarWitness (redrawSourceState program FH FA) where
  rel := rel
  proj := proj
  eps := selectEpsSq program FH
  sound := sourceSound_of_redraws falconHashView algebraSound
  eps_le := Configuration.SourceFront.eps_le_of_frac_sq cp
    (fun _ _ hr => selectEpsSq_le_of_redrawOf_none hredraw hr _)
    (fun j _ _ _ => selectEpsSq_le_sq (FA := FA) hfield
      (num := fun j => (cp.sourceErrors j).1) hnum j)
  oneNodes := by
    rw [hnodes]
    exact oneNodes

end GordieHowe.Falcon512.Emulated
