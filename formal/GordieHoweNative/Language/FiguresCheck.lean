-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProgramData
public import GordieHoweNative.Language.TableauCheck
public import GordieHoweNative.ProofSystem.Program.FiguresCheck

/-!
# The figures part at program data

The field and tableau descriptors supply the numbers used by `FigCheck`. The part checks
batch validity, coverage of every packing mask query, split masking, and the figures, which must
be present; a program certified only for its proof system checks instead that it has none. Batch
validity uses the structurally recursive product-cell counter so the kernel can evaluate it.
The compiled form shares one cells context across domains, batches and messages; soundness
transports the descriptor checks to the ready data using the checked packing descriptors.
-/

public section

namespace GordieHowe.ProgramData

open RealizedProgram Export Twin

variable (d : ProgramData)

/-- **Domain `i`'s opening test's figures**: its opening parameters' (`OpeningParams.fig`); a
default Ligero tableau's when the parameters have no domain `i`. -/
@[expose] def _root_.GordieHowe.RuntimeInputs.openingFig (r : RuntimeInputs) (i : Nat) :
    FigCheck.OpeningFig :=
  ((r.params.domains[i]?).map (·.opening.fig)).getD (.ligero default)

/-- **A domain's numeric figures** at the program reader, the small descriptors and its opening
parameters' figures (`RuntimeInputs.openingFig`). -/
@[expose] def figuresDomain [CellsReader] (i : Nat) : FigCheck.DomainFig where
  N := ForkReader.domainNums d.program i d.params
    (d.fieldTable.packing.getD (d.fieldTable.domainField i) default)
  fig := d.openingFig i
  fb := d.fieldTable.interp.fbN (d.fieldTable.domainField i)
  load := d.fieldTable.interp.loadN (d.fieldTable.domainField i)
  grant := d.fieldTable.interp.grantN (d.fieldTable.domainField i)
  grants := d.choices.grants.getD i {}
  q := d.fieldTable.interp.cardN (d.fieldTable.domainField i)
  Mx := nthOr d.choices.maxArray i
  Lmax := nthOr d.choices.maxRead i
  Lr := nthOr d.choices.restRead i

/-- **The numeric domain figures**, in field-table order. -/
@[expose] def figuresDomains [CellsReader] : List FigCheck.DomainFig :=
  (List.range d.fieldTable.domainFields.length).map fun i => d.figuresDomain i

/-- **Every packing mask query used by the figures is covered.** -/
@[expose] def figuresMasksB : Bool :=
  (List.range d.fieldTable.domainFields.length).all fun i =>
    (d.fieldTable.packing.getD (d.fieldTable.domainField i) default).masksCoverB
      (d.params.packingOf i)

/-- **The figures the Lean computes** from the program's data and its figure choices
(`FigCheck.figuresOf` at the numeric domain figures), at a cells reader. The printer
(`scripts/print_figures.sh`) writes them at the compiled reader; the check compares the stated
figures with them. -/
@[expose] def figuresComputed [CellsReader] : ProgramFigures :=
  FigCheck.figuresOf d.program d.figuresDomains d.params.hash d.fieldTable.interp.cardN d.choices

/-- **The figures check at a reader**, including batch validity, mask-query coverage and the
domain figures one per domain. -/
@[expose] def figuresReaderB [r : CellsReader] : Bool :=
  okB (@CellsReader.batchesWith d.program r Shape.cellsK) && d.figuresMasksB &&
    (@figuresDomains d r).length == d.fieldTable.domainFields.length &&
    @FigCheck.figuresB d.program (@figuresDomains d r) r.toPReader d.params.hash
      d.fieldTable.interp.loadN d.fieldTable.interp.cardN d.fieldTable.interp.fbN d.figs d.choices

/-- **The figures part in kernel mode**, with the program reader. With `withFigures` the figures
are present and pass the check; without, they are absent (`none`), which a
program certified only for its proof system states. -/
@[expose] def figuresPartB (withFigures : Bool) : Bool :=
  if withFigures then d.figures.isSome && @figuresReaderB d (CellsReader.ofProgram d.program)
  else d.figures.isNone

/-- **The figures part in compiled mode**, with the cells context built once. -/
@[expose] def figuresPartBC (withFigures : Bool) : Bool :=
  if withFigures then
    d.figures.isSome && @figuresReaderB d (CellsReader.ofCtx d.program (CellsCtx.build d.program))
  else d.figures.isNone

end GordieHowe.ProgramData
