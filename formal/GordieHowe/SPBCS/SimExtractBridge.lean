-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.SimExtract
public import GordieHowe.SPBCS.Online

@[expose] public section

/-!
# The spBCS simulation-extraction notion as the generic one

The spBCS notion `ClaimCheck.SimulationSoundExtractableFresh` (extraction event `extractsAt`, the
database restricted to the encoded queries in `extracts`) is the generic notion
`NARG.QROM.SimulationSoundExtractableFresh` at the encoding `Query.toBits`, the pad point
`padQuery` and the database extractor `dbExtractBits` (`extractsAt_eq_extractsAt_dbExtractBits`).
The statement holds for every claim check, so for the unsealed `claimCheck` and the sealed
`claimCheckSealed` alike.
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm
open scoped NNReal ENNReal

variable {ι : Type} {t : SPTerm ι} {Mg : Merges t} {k kN kS L e : ℕ} {n : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (n j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)] {X : Type}
  [DecidableEq X] (M : SPBCS Mg P X k kN kS L e) {Wit : Type} (rel : Set (X × Wit))
  (E : CausalExtractor P t X Wit)

/-- **The extraction event `extractsAt` is extraction by `dbExtractBits`**
(`extractsAt_dbExtractBits_iff`). -/
theorem extractsAt_eq_extractsAt_dbExtractBits :
    M.extractsAt rel E = NARG.ExtractsAt rel (M.dbExtractBits E) :=
  funext fun _ => funext fun _ => propext (M.extractsAt_dbExtractBits_iff rel E).symm

variable {M rel E}

/-- **The spBCS simulation-extraction notion is the generic one** at the encoding `Query.toBits`,
the pad point `padQuery` and the database extractor `dbExtractBits`, for every claim check. -/
theorem ClaimCheck.simulationSoundExtractableFresh_iff {Pf R SC : Type} [Fintype R]
    [DecidableEq R] [Fintype SC] [DecidableEq SC] (cv : ClaimCheck k kN kS L e X Pf) {kq : ℕ}
    {Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X R SC}
    {ε : ℕ → ℕ → ℝ≥0∞} :
    cv.SimulationSoundExtractableFresh M rel E kq Sim ε ↔
      NARG.QROM.SimulationSoundExtractableFresh cv Query.toBits (padQuery (kS := kS)) rel
        (M.dbExtractBits E) kq Sim ε := by
  rw [ClaimCheck.SimulationSoundExtractableFresh, NARG.QROM.SimulationSoundExtractableFresh,
    extractsAt_eq_extractsAt_dbExtractBits]

end GordieHowe.SPBCS
