-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.MLDSA44.Emulated.V2Params.Data
public import GordieHowe.Applications.Program.FiguresCheck
import all GordieHoweCerts.Generated.MLDSA44.Emulated.V2Params.Program
import all GordieHoweCerts.Generated.MLDSA44.Emulated.V2Params.Params

@[expose] public section

/-!
# The program facts of `MLDSA44.Emulated.V2Params` read by its configuration

The numeric summed round errors of the program (`FigCheck.errorSumN` at the numeric domain
figures) and the number of its domains, decided by the kernel in a module of its own, with the
program and the parameters unfolded. This module is hand-written. The generated modules it reads
are the `GordieHoweCerts.Generated` modules among its imports.
-/

namespace GordieHowe.MLDSA44.Emulated.V2Params

open GordieHowe RealizedProgram GordieHowe.Generated.MLDSA44.Emulated.V2Params

/-- **The numeric summed round errors are at most `5819160`**, in units of `2^-errorExp`. -/
theorem errorSumN_le :
    FigCheck.errorSumN data.program
      (@ProgramData.figuresDomains data (CellsReader.ofProgram data.program))
      data.fieldTable.interp.cardN data.sourceErrors data.figs.errorExp ≤
        5819160 := by
  decide +kernel

/-- **The program has `2` domains.** -/
theorem domains_length : Program.program.domains.length = 2 := by
  decide +kernel

end GordieHowe.MLDSA44.Emulated.V2Params
