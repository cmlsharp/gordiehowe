-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.Falcon512.Emulated.V2QParams.Data
public import GordieHowe.Applications.Program.FiguresCheck
import all GordieHoweCerts.Generated.Falcon512.Emulated.V2QParams.Program
import all GordieHoweCerts.Generated.Falcon512.Emulated.V2QParams.Params

@[expose] public section

/-!
# The program facts of `Falcon512.Emulated.V2QParams` read by its configuration

The numeric summed round errors of the program (`FigCheck.errorSumN` at the numeric domain
figures) and the number of its domains, decided by the kernel in a module of its own, with the
program and the parameters unfolded. This module is hand-written. The generated modules it reads
are the `GordieHoweCerts.Generated` modules among its imports.
-/

namespace GordieHowe.Falcon512.Emulated.V2QParams

open GordieHowe RealizedProgram GordieHowe.Generated.Falcon512.Emulated.V2QParams

/-- **The bound on the summed round errors**, in units of `2^-errorExp`: the numeric calculation
of the program's summed round errors, which `errorSumN_le` bounds. -/
def errorSumBound : ℕ := 21590

/-- **The numeric summed round errors are at most `errorSumBound`**, in units of `2^-errorExp`. -/
theorem errorSumN_le :
    FigCheck.errorSumN data.program
      (@ProgramData.figuresDomains data (CellsReader.ofProgram data.program))
      data.fieldTable.interp.cardN data.sourceErrors data.figs.errorExp ≤
        errorSumBound := by
  decide +kernel

/-- **The program has `2` domains.** -/
theorem domains_length : Program.program.domains.length = 2 := by
  decide +kernel

end GordieHowe.Falcon512.Emulated.V2QParams
