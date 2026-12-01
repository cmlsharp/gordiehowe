-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.FiguresCheck

/-!
# The figures printer

`scripts/print_figures.sh ROOT OUT` writes a program's generated module `ROOT.Figures`: the
figures the Lean computes from the program, its parameters, its field table and its figure
choices (`ProgramData.figuresComputed`, at the compiled cells reader), as `figures` and the
numerals `figures_eq`. The script runs `printFigures` under `lake lean`, so the computation runs
in the compiled code of the imported modules. The printed numerals carry no trust: the program's
check (`ProgramData.figuresPartB`) compares them with the same computation.
-/

public section

namespace GordieHowe.FiguresPrint

open RealizedProgram

/-- The seal form `s` as Lean source. -/
def sealStr : SealForm → String
  | .unsealed => ".unsealed"
  | .sealed => ".sealed"

/-- The text of the module `ROOT.Figures` of the figures `G`, in the namespace `ns`. -/
def moduleText (root ns : String) (G : ProgramFigures) : String :=
  let n := fun (x : Nat) => toString x
  "-- Copyright 2026 Chad Sharp and Paul Grubbs\n" ++
  "-- SPDX-License-Identifier: Apache-2.0\n\n" ++
  "module\n\n" ++
  "public import GordieHoweNative.Language.ProgramData\n\n" ++
  "@[expose] public section\n\n" ++
  "/-!\n" ++
  "# The figures of `" ++ root ++ "`\n\n" ++
  "Printed by `scripts/print_figures.sh` from the program's data and its figure choices\n" ++
  "(`GordieHowe.ProgramData.figuresComputed`); do not edit.\n\n" ++
  "The figures (`figures`): at most `" ++ n G.rounds ++ "` rounds, trees of at most `" ++ n G.N ++
  "` leaves, `" ++ n G.nq ++ "` queried\nleaves, `" ++ n G.kq ++ "` verifier queries, `" ++
  n G.D ++ "` digests per chain input, `" ++ n G.pos ++ "` positions, `" ++ n G.k ++
  "`-byte\ndigests, every round error at most `" ++ n G.errorMax ++ " / 2^" ++ n G.errorExp ++
  "`, every load passing the Chernoff test\n`2^-" ++ n G.chernoff ++ "` at `z = " ++ n G.zNum ++
  " / " ++ n G.zDen ++ "`, " ++
  (if G.doubledSources then "some" else "no") ++ " doubled source challenge, " ++
  (if G.defaultLoads then "every" else "not every") ++
  " domain's loads passing on the default stream, " ++
  (if G.sealing = .sealed then "sealed" else "unsealed") ++
  ". The check of the figures is\n`GordieHowe.ProgramData.FiguresOk`.\n" ++
  "-/\n\n" ++
  "namespace " ++ ns ++ "\n\n" ++
  "open RealizedProgram\n\n" ++
  "/-- **The figures of the program.** -/\n" ++
  "def figures : ProgramFigures where\n" ++
  "  rounds := " ++ n G.rounds ++ "\n" ++
  "  N := " ++ n G.N ++ "\n" ++
  "  nq := " ++ n G.nq ++ "\n" ++
  "  kq := " ++ n G.kq ++ "\n" ++
  "  D := " ++ n G.D ++ "\n" ++
  "  pos := " ++ n G.pos ++ "\n" ++
  "  k := " ++ n G.k ++ "\n" ++
  "  errorMax := " ++ n G.errorMax ++ "\n" ++
  "  errorExp := " ++ n G.errorExp ++ "\n" ++
  "  chernoff := " ++ n G.chernoff ++ "\n" ++
  "  zNum := " ++ n G.zNum ++ "\n" ++
  "  zDen := " ++ n G.zDen ++ "\n" ++
  "  doubledSources := " ++ toString G.doubledSources ++ "\n" ++
  "  defaultLoads := " ++ toString G.defaultLoads ++ "\n" ++
  "  sealing := " ++ sealStr G.sealing ++ "\n\n" ++
  "/-- **The figures as numerals**, for the statements that evaluate them. -/\n" ++
  "theorem figures_eq : figures = ⟨" ++ n G.rounds ++ ", " ++ n G.N ++ ", " ++ n G.nq ++ ", " ++
  n G.kq ++ ", " ++ n G.D ++ ", " ++ n G.pos ++ ", " ++ n G.k ++ ", " ++ n G.errorMax ++ ", " ++
  n G.errorExp ++ ", " ++ n G.chernoff ++ ", " ++ n G.zNum ++ ", " ++ n G.zDen ++ ", " ++
  toString G.doubledSources ++ ", " ++ toString G.defaultLoads ++ ", " ++ sealStr G.sealing ++
  "⟩ :=\n" ++
  "  rfl\n\n" ++
  "end " ++ ns ++ "\n"

-- The printer reads only the runtime inputs; these instances fill the other fields of the
-- program data it builds.
deriving instance Inhabited for Structure, CDerivations, ExprAnn, Derivations, CompletionInputs,
  Hints

/-- **The figures of a program** from its program, parameters, field table and figure choices
(`ProgramData.figuresComputed` at the compiled cells reader). Only the runtime inputs are read. -/
def computed (program : RealizedProgram) (params : ProofParams) (fieldTable : FieldTable)
    (choices : FigureChoices) : ProgramFigures :=
  let d : ProgramData :=
    { inputs := { program, params, fieldTable,
                  figures := some ⟨choices, ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, false, false,
                      .unsealed⟩⟩ },
      completion := default, hints := default, circuits := [], shapes := [] }
  @ProgramData.figuresComputed d (CellsReader.ofCtx d.program (CellsCtx.build d.program))

/-- **Writes the module `ROOT.Figures`** to `out` (a temporary file, then a rename), in the
namespace `ns`. -/
def printFigures (root ns out : String) (program : RealizedProgram) (params : ProofParams)
    (fieldTable : FieldTable) (choices : FigureChoices) : IO Unit := do
  let G := computed program params fieldTable choices
  let tmp := out ++ ".tmp"
  IO.FS.writeFile tmp (moduleText root ns G)
  IO.FS.rename tmp out

end GordieHowe.FiguresPrint
