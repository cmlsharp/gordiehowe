-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Keccak.Frontend.Rounds
public import GordieHowe.Applications.MLDSA44.Names.NativeDefs
public import GordieHoweCerts.Applications.MLDSA44.Frontend.Basic

@[expose] public section

/-!
# GordieHowe frontend: `MLDSA44.Native.ROMParams`, the Keccak trace's data

The facts about the program's three SHAKE256 calls of domain `H` that are decided over its tables,
separated from the proofs (`GordieHoweCerts/Applications/MLDSA44/Frontend/Hash.lean`) because deciding them takes a few
minutes. The trace has ten Keccak-f permutations (`240` round predicates): permutation `0` is `μ`'s
absorb (`h2c.mu.blocks.r0 … r23`, the family `muRoundPreds`), permutations `1 … 7` are `c̃'`'s
seven absorbs (`h2c.c_tilde.r0 … r167`), permutations `8` and `9` the SampleInBall stream's absorb
and squeeze (`h2c.sib.r0 … r47`; rows `0 … 8` of the grid `coreRoundPreds`). The file holds the
rounds' states and constants at the program's names (`MldsaNNames.roundSrc`; `rcLeaf` is
`Keccak.KeccakTableNames.rcLeaf`; over the
round table `roundPred`, `outVal`, `wordsVal`, `linRef`, `colRef`, `roundInput` of
`GordieHowe/Applications/MLDSA44/Names/NativeDefs.lean`), the index maps of
the linear part (`keccakMaps`), the rounds' shapes (`roundShapes`) and the constant states. The
program facts of permutations `1 … 9` alone (`MldsaHHashDataCore`, `roundShapes_core`) are those of
domain `H`'s core, which a program without `μ`'s call holds.
-/

namespace GordieHowe.MLDSA44

open GordieHowe.Bits GordieHowe.Keccak GordieHowe.KeccakTrace

namespace MldsaNNames

variable {program : RealizedProgram} (N : MldsaNNames program)

/-- **State `t` of permutation `p`**: the permutation's input (`t = 0`), the output of round
`t − 1` (`t ≥ 1`). -/
def roundSrc (p : Fin 10) (t : Fin 25) : RealizedProgram.StateSrc :=
  if (t : ℕ) = 0 then .ref (N.roundInput p) else .leaf (N.outVal p (t - 1))

end MldsaNNames

/-- **The program facts of domain `H`'s core Keccak trace** (`MldsaHBaseCore` and): the shapes and
table facts of the `192` rounds of permutations `1 … 9` (`c̃'`'s absorbs and the SampleInBall
stream's absorb and squeeze), the index maps of the linear part and the constant states. A program
holding domain `H` without `μ`'s call (permutation `0`) instantiates it. -/
class MldsaHHashDataCore (program : RealizedProgram) [N : MldsaNNames program] : Prop extends
    MldsaHBaseCore program where
  /-- The index maps of the linear part (`KeccakMaps`). -/
  keccakMaps : RealizedProgram.KeccakMaps N.keccakThetaColSumIdx N.keccakLin1Idx N.keccakLin2Idx
    N.keccakLin3Idx N.keccakLin4Idx N.keccakLin5Idx N.keccakChi1Idx N.keccakChi2Idx
  /-- The rounds of permutations `1 … 9` are predicates of domain `H`'s core. -/
  coreRoundPreds_core : ∀ p : Fin 10, (p : ℕ) ≠ 0 → ∀ t : Fin 24,
    (N.corePreds.lo : ℕ) ≤ N.roundPred p t ∧ N.roundPred p t ≤ N.corePreds.hi
  /-- The shapes of the rounds of permutations `1 … 9`. -/
  roundShapes : ∀ p : Fin 10, (p : ℕ) ≠ 0 → ∀ t : Fin 24, (program.predicate (N.roundPred p
      t)).body.roundShape? = some ⟨N.domainH, N.outVal p t, N.linRef p t, N.rcLeaf t,
      N.keccakOnesState, N.keccakZerosState, N.keccakChi1Idx, N.keccakChi2Idx⟩ ∧ (program.expr
      (N.linRef p t)).linShape? = some ⟨N.roundSrc p t.castSucc, N.colRef p t, N.keccakLin1Idx,
      N.keccakLin2Idx, N.keccakLin3Idx, N.keccakLin4Idx, N.keccakLin5Idx⟩ ∧ (program.expr (N.colRef
      p t)).colShape? = some (N.roundSrc p t.castSucc, N.keccakThetaColSumIdx)
  /-- The rounds of permutations `1 … 9` are source predicates below the table's length, their
  shared expressions below the expressions' length, their outputs of `1600` coordinates. -/
  round_facts : ∀ p : Fin 10, (p : ℕ) ≠ 0 → ∀ t : Fin 24, N.roundPred p t <
      program.predicates.length ∧ program.inSource (program.predicate (N.roundPred p t)) = true ∧
      N.linRef p t < program.exprs.length ∧ N.colRef p t < program.exprs.length ∧ 1600 ≤
      (program.value (N.outVal p t)).size
  /-- The constant states: all ones (`keccakOnesState`), all zeros (`keccakZerosState`), in domain
  `H`'s field. -/
  const_states : program.constEntries N.keccakOnesState = List.replicate 1600 1 ∧
      program.constEntries N.keccakZerosState = List.replicate 1600 0 ∧ program.isConstant
      N.keccakOnesState = true ∧ program.isConstant N.keccakZerosState = true ∧ program.valueField
      N.keccakOnesState = 1 ∧ program.valueField N.keccakZerosState = 1 ∧ program.domainField
      N.domainH = 1
  /-- The round constants' states: the bits of `rc t` in lane `(0, 0)`. -/
  const_rc : ∀ t : Fin 24, program.constEntries (N.rcLeaf t) = List.ofFn (fun j : Fin 1600 => if (j
      : ℕ) < 64 ∧ (rc t).testBit j then 1 else 0) ∧ program.isConstant (N.rcLeaf t) = true ∧
      program.valueField (N.rcLeaf t) = 1

/-- **The program facts of domain `H`'s Keccak trace** (`MldsaHBase` and `MldsaHHashDataCore`):
the rounds of permutation `0` (`μ`'s absorb) too. Each program instantiates it from its generated
facts. -/
class MldsaHHashData (program : RealizedProgram) [N : MldsaNNames program] : Prop
    extends MldsaHBase program, MldsaHHashDataCore program where
  /-- The rounds of permutation `0` are `μ`'s predicates. -/
  muRoundPreds_mu : ∀ t : Fin 24,
    (N.muPreds.lo : ℕ) ≤ N.roundPred 0 t ∧ N.roundPred 0 t ≤ N.muPreds.hi
  /-- The shapes of the rounds of permutation `0`. -/
  roundShapes_mu : ∀ t : Fin 24, (program.predicate (N.roundPred 0 t)).body.roundShape? = some
      ⟨N.domainH, N.outVal 0 t, N.linRef 0 t, N.rcLeaf t, N.keccakOnesState, N.keccakZerosState,
      N.keccakChi1Idx, N.keccakChi2Idx⟩ ∧ (program.expr (N.linRef 0 t)).linShape? = some ⟨N.roundSrc
      0 t.castSucc, N.colRef 0 t, N.keccakLin1Idx, N.keccakLin2Idx, N.keccakLin3Idx,
      N.keccakLin4Idx, N.keccakLin5Idx⟩ ∧ (program.expr (N.colRef 0 t)).colShape? = some (N.roundSrc
      0 t.castSucc, N.keccakThetaColSumIdx)
  /-- The rounds of permutation `0` are source predicates below the table's length, their shared
  expressions below the expressions' length, their outputs of `1600` coordinates. -/
  round_facts_mu : ∀ t : Fin 24, N.roundPred 0 t < program.predicates.length ∧ program.inSource
      (program.predicate (N.roundPred 0 t)) = true ∧ N.linRef 0 t < program.exprs.length ∧ N.colRef
      0 t < program.exprs.length ∧ 1600 ≤ (program.value (N.outVal 0 t)).size

section ROM

open Generated.MLDSA44.Native.ROMParams Program
open Native.ROMParams Generated.MLDSA44.Native.ROMParams.Names

/-- **The index maps of the linear part** (`KeccakMaps`), by `decide`. -/
theorem keccakMaps_rom : RealizedProgram.KeccakMaps names.keccakThetaColSumIdx names.keccakLin1Idx
    names.keccakLin2Idx names.keccakLin3Idx names.keccakLin4Idx names.keccakLin5Idx
    names.keccakChi1Idx names.keccakChi2Idx := by
  decide +kernel

/-- A row of the checked round family has its round's shapes, with the given state source. -/
private theorem round_of_row {r : List ℕ} {src : RealizedProgram.StateSrc}
    (hb : ∃ t, (program.predicate (r.getD 0 0)).body = .equal names.domainH (.add (.leaf (r.getD 1
        0))
      (.add (.add (.ref (r.getD 2 0)) (.mul (.sub (.leaf (r.getD 3 0)) (.reindex names.keccakChi1Idx
      (.ref (r.getD 2 0)))) (.reindex names.keccakChi2Idx (.ref (r.getD 2 0))))) (.leaf (r.getD 4
          0))))
      (.leaf (r.getD 5 0)) t)
    (hl : program.expr (r.getD 2 0) = .reindex names.keccakLin5Idx (.add (.add src.expr (.reindex
        names.keccakLin2Idx
      (.reindex names.keccakLin1Idx (.ref (r.getD 7 0))))) (.reindex names.keccakLin2Idx (.reindex
          names.keccakLin4Idx (.reindex names.keccakLin3Idx
      (.ref (r.getD 7 0)))))))
    (hc : program.expr (r.getD 7 0) = .apply (.sum 5) (.reindex names.keccakThetaColSumIdx
        src.expr)) :
    (program.predicate (r.getD 0 0)).body.roundShape? =
        some ⟨names.domainH, r.getD 1 0, r.getD 2 0, r.getD 4 0, r.getD 3 0, r.getD 5 0,
            names.keccakChi1Idx, names.keccakChi2Idx⟩ ∧
      (program.expr (r.getD 2 0)).linShape? =
        some ⟨src, r.getD 7 0, names.keccakLin1Idx, names.keccakLin2Idx, names.keccakLin3Idx,
            names.keccakLin4Idx, names.keccakLin5Idx⟩ ∧
      (program.expr (r.getD 7 0)).colShape? = some (src, names.keccakThetaColSumIdx) := by
  obtain ⟨t, ht⟩ := hb
  exact ⟨RealizedProgram.PredBody.roundShape?_of_eq ht, RealizedProgram.Expr.linShape?_of_eq hl,
    RealizedProgram.Expr.colShape?_of_eq hc⟩

/-- The rounds of permutation `0` (closed data). -/
private theorem round_rows_0 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = names.roundPred (0 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (0 : Fin 10) t ∧ r.getD 2 0 = names.linRef (0 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 =
          names.roundInput (0 : Fin 10) ∧
      r.getD 7 0 = names.colRef (0 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = names.roundPred (0 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (0 : Fin 10) t ∧ r.getD 2 0 = names.linRef (0 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 = names.outVal
          (0 : Fin 10) (t - 1) ∧
      r.getD 7 0 = names.colRef (0 : Fin 10) t) := by
  decide +kernel

/-- The rounds of permutation `1` (closed data). -/
private theorem round_rows_1 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = names.roundPred (1 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (1 : Fin 10) t ∧ r.getD 2 0 = names.linRef (1 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 =
          names.roundInput (1 : Fin 10) ∧
      r.getD 7 0 = names.colRef (1 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = names.roundPred (1 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (1 : Fin 10) t ∧ r.getD 2 0 = names.linRef (1 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 = names.outVal
          (1 : Fin 10) (t - 1) ∧
      r.getD 7 0 = names.colRef (1 : Fin 10) t) := by
  decide +kernel

/-- The rounds of permutation `2` (closed data). -/
private theorem round_rows_2 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = names.roundPred (2 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (2 : Fin 10) t ∧ r.getD 2 0 = names.linRef (2 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 =
          names.roundInput (2 : Fin 10) ∧
      r.getD 7 0 = names.colRef (2 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = names.roundPred (2 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (2 : Fin 10) t ∧ r.getD 2 0 = names.linRef (2 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 = names.outVal
          (2 : Fin 10) (t - 1) ∧
      r.getD 7 0 = names.colRef (2 : Fin 10) t) := by
  decide +kernel

/-- The rounds of permutation `3` (closed data). -/
private theorem round_rows_3 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = names.roundPred (3 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (3 : Fin 10) t ∧ r.getD 2 0 = names.linRef (3 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 =
          names.roundInput (3 : Fin 10) ∧
      r.getD 7 0 = names.colRef (3 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = names.roundPred (3 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (3 : Fin 10) t ∧ r.getD 2 0 = names.linRef (3 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 = names.outVal
          (3 : Fin 10) (t - 1) ∧
      r.getD 7 0 = names.colRef (3 : Fin 10) t) := by
  decide +kernel

/-- The rounds of permutation `4` (closed data). -/
private theorem round_rows_4 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = names.roundPred (4 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (4 : Fin 10) t ∧ r.getD 2 0 = names.linRef (4 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 =
          names.roundInput (4 : Fin 10) ∧
      r.getD 7 0 = names.colRef (4 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = names.roundPred (4 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (4 : Fin 10) t ∧ r.getD 2 0 = names.linRef (4 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 = names.outVal
          (4 : Fin 10) (t - 1) ∧
      r.getD 7 0 = names.colRef (4 : Fin 10) t) := by
  decide +kernel

/-- The rounds of permutation `5` (closed data). -/
private theorem round_rows_5 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = names.roundPred (5 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (5 : Fin 10) t ∧ r.getD 2 0 = names.linRef (5 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 =
          names.roundInput (5 : Fin 10) ∧
      r.getD 7 0 = names.colRef (5 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = names.roundPred (5 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (5 : Fin 10) t ∧ r.getD 2 0 = names.linRef (5 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 = names.outVal
          (5 : Fin 10) (t - 1) ∧
      r.getD 7 0 = names.colRef (5 : Fin 10) t) := by
  decide +kernel

/-- The rounds of permutation `6` (closed data). -/
private theorem round_rows_6 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = names.roundPred (6 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (6 : Fin 10) t ∧ r.getD 2 0 = names.linRef (6 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 =
          names.roundInput (6 : Fin 10) ∧
      r.getD 7 0 = names.colRef (6 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = names.roundPred (6 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (6 : Fin 10) t ∧ r.getD 2 0 = names.linRef (6 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 = names.outVal
          (6 : Fin 10) (t - 1) ∧
      r.getD 7 0 = names.colRef (6 : Fin 10) t) := by
  decide +kernel

/-- The rounds of permutation `7` (closed data). -/
private theorem round_rows_7 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = names.roundPred (7 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (7 : Fin 10) t ∧ r.getD 2 0 = names.linRef (7 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 =
          names.roundInput (7 : Fin 10) ∧
      r.getD 7 0 = names.colRef (7 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = names.roundPred (7 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (7 : Fin 10) t ∧ r.getD 2 0 = names.linRef (7 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 = names.outVal
          (7 : Fin 10) (t - 1) ∧
      r.getD 7 0 = names.colRef (7 : Fin 10) t) := by
  decide +kernel

/-- The rounds of permutation `8` (closed data). -/
private theorem round_rows_8 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = names.roundPred (8 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (8 : Fin 10) t ∧ r.getD 2 0 = names.linRef (8 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 =
          names.roundInput (8 : Fin 10) ∧
      r.getD 7 0 = names.colRef (8 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = names.roundPred (8 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (8 : Fin 10) t ∧ r.getD 2 0 = names.linRef (8 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 = names.outVal
          (8 : Fin 10) (t - 1) ∧
      r.getD 7 0 = names.colRef (8 : Fin 10) t) := by
  decide +kernel

/-- The rounds of permutation `9` (closed data). -/
private theorem round_rows_9 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = names.roundPred (9 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (9 : Fin 10) t ∧ r.getD 2 0 = names.linRef (9 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 =
          names.roundInput (9 : Fin 10) ∧
      r.getD 7 0 = names.colRef (9 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = names.roundPred (9 : Fin 10) t ∧
      r.getD 1 0 = names.outVal (9 : Fin 10) t ∧ r.getD 2 0 = names.linRef (9 : Fin 10) t ∧
        r.getD 3 0 = names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 = names.outVal
          (9 : Fin 10) (t - 1) ∧
      r.getD 7 0 = names.colRef (9 : Fin 10) t) := by
  decide +kernel

/-- Each round has a row of the checked round family: the first permutation round reads the
permutation's input expression, every later round the previous round's output. -/
private theorem round_rows : ∀ p : Fin 10, ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows, r.getD 0 0 = names.roundPred p t ∧
      r.getD 1 0 = names.outVal p t ∧ r.getD 2 0 = names.linRef p t ∧ r.getD 3 0 =
          names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 =
          names.roundInput p ∧
      r.getD 7 0 = names.colRef p t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows, r.getD 0 0 = names.roundPred p t ∧
      r.getD 1 0 = names.outVal p t ∧ r.getD 2 0 = names.linRef p t ∧ r.getD 3 0 =
          names.keccakOnesState ∧
      r.getD 4 0 = names.rcLeaf t ∧ r.getD 5 0 = names.keccakZerosState ∧ r.getD 6 0 = names.outVal
          p (t - 1) ∧
      r.getD 7 0 = names.colRef p t)
  | ⟨0, _⟩ => round_rows_0
  | ⟨1, _⟩ => round_rows_1
  | ⟨2, _⟩ => round_rows_2
  | ⟨3, _⟩ => round_rows_3
  | ⟨4, _⟩ => round_rows_4
  | ⟨5, _⟩ => round_rows_5
  | ⟨6, _⟩ => round_rows_6
  | ⟨7, _⟩ => round_rows_7
  | ⟨8, _⟩ => round_rows_8
  | ⟨9, _⟩ => round_rows_9

/-- The rounds' checked shapes and table facts. -/
private theorem rounds_checked (p : Fin 10) (t : Fin 24) :
    ((program.predicate (names.roundPred p t)).body.roundShape? =
        some ⟨names.domainH, names.outVal p t, names.linRef p t, names.rcLeaf t,
            names.keccakOnesState, names.keccakZerosState, names.keccakChi1Idx, names.keccakChi2Idx⟩
            ∧
      (program.expr (names.linRef p t)).linShape? =
        some ⟨names.roundSrc p t.castSucc, names.colRef p t, names.keccakLin1Idx,
            names.keccakLin2Idx, names.keccakLin3Idx, names.keccakLin4Idx, names.keccakLin5Idx⟩ ∧
      (program.expr (names.colRef p t)).colShape? = some (names.roundSrc p t.castSucc,
          names.keccakThetaColSumIdx)) ∧
    (names.roundPred p t < program.predicates.length ∧
      program.inSource (program.predicate (names.roundPred p t)) = true ∧
      names.linRef p t < program.exprs.length ∧ names.colRef p t < program.exprs.length ∧
      1600 ≤ (program.value (names.outVal p t)).size) := by
  by_cases h0 : (t : ℕ) = 0
  · obtain ⟨r, hr, e0, e1, e2, e3, e4, e5, e6, e7⟩ := (round_rows p t).1 h0
    have hsrc : names.roundSrc p t.castSucc = .ref (r.getD 6 0) := by
      rw [e6]; simp only [MldsaNNames.roundSrc, Fin.coe_castSucc, h0, ↓reduceIte]
    have hrow := round_of_row (src := .ref (r.getD 6 0))
        (ShapeFacts.family_keccak_rounds_0_predicate0_body hr)
      (ShapeFacts.family_keccak_rounds_0_expr0_eq hr) (ShapeFacts.family_keccak_rounds_0_expr1_eq
          hr)
    have hrole := ShapeFacts.family_keccak_rounds_0_predicate0_role hr
    have hhead := ShapeFacts.family_keccak_rounds_0_value0_header hr
    rw [e0, e1, e2, e3, e4, e5, e7] at hrow
    rw [e0] at hrole
    rw [e1] at hhead
    rw [hsrc]
    refine ⟨hrow, hrole.1, program.inSource_of_source hrole.2, ?_, ?_, ?_⟩
    · rw [← e2]; exact RealizedProgram.expr_lt_of_ne_default (by
        rw [ShapeFacts.family_keccak_rounds_0_expr0_eq hr]; intro h; cases h)
    · rw [← e7]; exact RealizedProgram.expr_lt_of_ne_default (by
        rw [ShapeFacts.family_keccak_rounds_0_expr1_eq hr]; intro h; cases h)
    · exact (RealizedProgram.valueShape_size hhead.2).ge
  · obtain ⟨r, hr, e0, e1, e2, e3, e4, e5, e6, e7⟩ := (round_rows p t).2 h0
    have hsrc : names.roundSrc p t.castSucc = .leaf (r.getD 6 0) := by
      rw [e6]; simp only [MldsaNNames.roundSrc, Fin.coe_castSucc, h0, if_false]
    have hrow := round_of_row (src := .leaf (r.getD 6 0))
        (ShapeFacts.family_keccak_rounds_1_predicate0_body hr)
      (ShapeFacts.family_keccak_rounds_1_expr0_eq hr) (ShapeFacts.family_keccak_rounds_1_expr1_eq
          hr)
    have hrole := ShapeFacts.family_keccak_rounds_1_predicate0_role hr
    have hhead := ShapeFacts.family_keccak_rounds_1_value0_header hr
    rw [e0, e1, e2, e3, e4, e5, e7] at hrow
    rw [e0] at hrole
    rw [e1] at hhead
    rw [hsrc]
    refine ⟨hrow, hrole.1, program.inSource_of_source hrole.2, ?_, ?_, ?_⟩
    · rw [← e2]; exact RealizedProgram.expr_lt_of_ne_default (by
        rw [ShapeFacts.family_keccak_rounds_1_expr0_eq hr]; intro h; cases h)
    · rw [← e7]; exact RealizedProgram.expr_lt_of_ne_default (by
        rw [ShapeFacts.family_keccak_rounds_1_expr1_eq hr]; intro h; cases h)
    · exact (RealizedProgram.valueShape_size hhead.2).ge

/-- The native program at the ROM parameters has these facts. -/
instance : MldsaHHashData program where
  keccakMaps := keccakMaps_rom
  coreRoundPreds_core := by decide
  roundShapes p _ t := (rounds_checked p t).1
  round_facts p _ t := (rounds_checked p t).2
  muRoundPreds_mu := by decide
  roundShapes_mu t := (rounds_checked 0 t).1
  round_facts_mu t := (rounds_checked 0 t).2
  const_states := by
    shape_decide
  const_rc := by
    intro t
    fin_cases t <;>
      simp only [Keccak.KeccakTableNames.rcLeaf, keccakRoundConstants_val, List.map_cons,
          List.map_nil,
        Fin.reduceFinMk, Fin.isValue, List.getD_cons_zero, List.getD_cons_succ] <;>
      shape_decide

end ROM

section Full

variable {program : RealizedProgram} [N : MldsaNNames program] [MldsaHHashData program]

/-- **The shapes of the `240` rounds.** -/
theorem roundShapes : ∀ p : Fin 10, ∀ t : Fin 24, (program.predicate (N.roundPred p
    t)).body.roundShape? = some ⟨N.domainH, N.outVal p t, N.linRef p t, N.rcLeaf t,
    N.keccakOnesState, N.keccakZerosState, N.keccakChi1Idx, N.keccakChi2Idx⟩ ∧ (program.expr
    (N.linRef p t)).linShape? = some ⟨N.roundSrc p t.castSucc, N.colRef p t, N.keccakLin1Idx,
    N.keccakLin2Idx, N.keccakLin3Idx, N.keccakLin4Idx, N.keccakLin5Idx⟩ ∧ (program.expr (N.colRef p
    t)).colShape? = some (N.roundSrc p t.castSucc, N.keccakThetaColSumIdx) := fun p t => by
  by_cases hp : (p : ℕ) = 0
  · obtain rfl : p = 0 := Fin.ext hp
    exact MldsaHHashData.roundShapes_mu t
  · exact MldsaHHashDataCore.roundShapes p hp t

/-- The rounds are source predicates below the table's length, their shared expressions below
the expressions' length, their outputs of `1600` coordinates. -/
theorem round_facts : ∀ p : Fin 10, ∀ t : Fin 24, N.roundPred p t < program.predicates.length ∧
    program.inSource (program.predicate (N.roundPred p t)) = true ∧ N.linRef p t <
    program.exprs.length ∧ N.colRef p t < program.exprs.length ∧ 1600 ≤ (program.value (N.outVal p
    t)).size := fun p t => by
  by_cases hp : (p : ℕ) = 0
  · obtain rfl : p = 0 := Fin.ext hp
    exact MldsaHHashData.round_facts_mu t
  · exact MldsaHHashDataCore.round_facts p hp t

/-- The rounds of permutation `0` are `μ`'s predicates. -/
theorem roundPred_mu (t : Fin 24) :
    (N.muPreds.lo : ℕ) ≤ N.roundPred 0 t ∧ N.roundPred 0 t ≤ N.muPreds.hi :=
  MldsaHHashData.muRoundPreds_mu t

end Full

variable {program : RealizedProgram} [N : MldsaNNames program] [MldsaHHashDataCore program]

/-- **The index maps of the linear part** (`KeccakMaps`). -/
theorem keccakMaps : RealizedProgram.KeccakMaps N.keccakThetaColSumIdx N.keccakLin1Idx
    N.keccakLin2Idx N.keccakLin3Idx N.keccakLin4Idx N.keccakLin5Idx N.keccakChi1Idx
    N.keccakChi2Idx :=
  MldsaHHashDataCore.keccakMaps

/-- The rounds of permutations `1 … 9` are predicates of domain `H`'s core. -/
theorem roundPred_core (p : Fin 10) (hp : (p : ℕ) ≠ 0) (t : Fin 24) :
    (N.corePreds.lo : ℕ) ≤ N.roundPred p t ∧ N.roundPred p t ≤ N.corePreds.hi :=
  MldsaHHashDataCore.coreRoundPreds_core p hp t

/-- **The shapes of the rounds of permutations `1 … 9`** (`roundShapes` off permutation `0`). -/
theorem roundShapes_core : ∀ p : Fin 10, (p : ℕ) ≠ 0 → ∀ t : Fin 24, (program.predicate (N.roundPred
    p t)).body.roundShape? = some ⟨N.domainH, N.outVal p t, N.linRef p t, N.rcLeaf t,
    N.keccakOnesState, N.keccakZerosState, N.keccakChi1Idx, N.keccakChi2Idx⟩ ∧ (program.expr
    (N.linRef p t)).linShape? = some ⟨N.roundSrc p t.castSucc, N.colRef p t, N.keccakLin1Idx,
    N.keccakLin2Idx, N.keccakLin3Idx, N.keccakLin4Idx, N.keccakLin5Idx⟩ ∧ (program.expr (N.colRef p
    t)).colShape? = some (N.roundSrc p t.castSucc, N.keccakThetaColSumIdx) :=
  MldsaHHashDataCore.roundShapes

/-- The rounds of permutations `1 … 9` are source predicates below the table's length, their
shared expressions below the expressions' length, their outputs of `1600` coordinates. -/
theorem round_facts_core : ∀ p : Fin 10, (p : ℕ) ≠ 0 → ∀ t : Fin 24, N.roundPred p t <
    program.predicates.length ∧ program.inSource (program.predicate (N.roundPred p t)) = true ∧
    N.linRef p t < program.exprs.length ∧ N.colRef p t < program.exprs.length ∧ 1600 ≤
    (program.value (N.outVal p t)).size :=
  MldsaHHashDataCore.round_facts

/-- The constant states: all ones (`keccakOnesState`), all zeros (`keccakZerosState`), in domain
`H`'s field. -/
theorem const_states : program.constEntries N.keccakOnesState = List.replicate 1600 1 ∧
    program.constEntries N.keccakZerosState = List.replicate 1600 0 ∧ program.isConstant
    N.keccakOnesState = true ∧ program.isConstant N.keccakZerosState = true ∧ program.valueField
    N.keccakOnesState = 1 ∧ program.valueField N.keccakZerosState = 1 ∧ program.domainField
    N.domainH = 1 :=
  MldsaHHashDataCore.const_states

/-- The round constants' states: the bits of `rc t` in lane `(0, 0)`. -/
theorem const_rc : ∀ t : Fin 24, program.constEntries (N.rcLeaf t) = List.ofFn (fun j : Fin 1600 =>
    if (j : ℕ) < 64 ∧ (rc t).testBit j then 1 else 0) ∧ program.isConstant (N.rcLeaf t) = true ∧
    program.valueField (N.rcLeaf t) = 1 :=
  MldsaHHashDataCore.const_rc

end GordieHowe.MLDSA44
