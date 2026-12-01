-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Keccak.Frontend.Rounds
public import GordieHowe.Applications.Falcon512.Frontend.Basic
public import GordieHoweCerts.Generated.Falcon512.Native.ROMParams.Names

@[expose] public section

/-!
# GordieHowe frontend: Falcon, the Keccak trace's data

The round table of a Falcon program's `h2p.shake` at the program's names (`FalconHNames.roundPred`,
`outVal`, `wordsVal`, `linRef`, `colRef`, `roundSrc`,
`GordieHowe/Applications/Falcon512/Names/Common.lean`;
`rcLeaf`, `GordieHowe/Applications/Keccak/Names.lean`),
each round's source (`roundSrcId`, `roundSrcIsRef`) and row in the generated round families
(`roundRow`), the index maps of the linear part at `Falcon512.Native.ROMParams`'s names
(`keccakMaps_rom`, whose maps every Falcon program shares), and the program facts decided over its
tables (`FalconHHashData`: the maps, the `264` rounds' shapes and the constant states), each program
instantiating them from its generated facts.
-/

namespace GordieHowe.Falcon512

open GordieHowe.Bits GordieHowe.Keccak GordieHowe.KeccakTrace

namespace FalconHNames

variable {program : RealizedProgram} (N : FalconHNames program)

/-- **The identifier round `t` of permutation `p` reads its state from.** -/
def roundSrcId (p : Fin 11) (t : Fin 24) : ℕ :=
  match N.roundSrc p t.castSucc with
  | .leaf v => v
  | .ref k => k

/-- **Whether round `t` of permutation `p` reads its state from a shared expression.** -/
def roundSrcIsRef (p : Fin 11) (t : Fin 24) : Bool :=
  match N.roundSrc p t.castSucc with
  | .leaf _ => false
  | .ref _ => true

/-- A round reading a shared expression reads the identified one. -/
theorem roundSrc_of_isRef {p : Fin 11} {t : Fin 24} (h : N.roundSrcIsRef p t = true) :
    N.roundSrc p t.castSucc = .ref (N.roundSrcId p t) := by
  unfold roundSrcIsRef at h
  unfold roundSrcId
  split at h <;> simp_all

/-- A round reading a value reads the identified one. -/
theorem roundSrc_of_not_isRef {p : Fin 11} {t : Fin 24} (h : N.roundSrcIsRef p t = false) :
    N.roundSrc p t.castSucc = .leaf (N.roundSrcId p t) := by
  unfold roundSrcIsRef at h
  unfold roundSrcId
  split at h <;> simp_all

/-- **The row of round `t` of permutation `p`** in the rounds' shape families: the predicate, the
output, the linear part, the all-ones state, the round constant, the zero state, the source, the
column parities and the committed words. -/
def roundRow (p : Fin 11) (t : Fin 24) : List ℕ :=
  [N.roundPred p t, N.outVal p t, N.linRef p t, N.keccakOnesState, N.rcLeaf t, N.keccakZerosState,
    N.roundSrcId p t, N.colRef p t, N.wordsVal p t]

/-- **The rows of the rounds that read a shared expression**, in program order (permutation, then
round). -/
def refRows : List (List ℕ) :=
  (List.finRange 11).flatMap fun p =>
    ((List.finRange 24).filter fun t => N.roundSrcIsRef p t).map (N.roundRow p)

/-- **The rows of the rounds that read a value**, in program order (permutation, then round). -/
def leafRows : List (List ℕ) :=
  (List.finRange 11).flatMap fun p =>
    ((List.finRange 24).filter fun t => !N.roundSrcIsRef p t).map (N.roundRow p)

/-- **Every round is a row of its family** when the rows of the rounds reading a shared expression
are `rows0` and the others `rows1` (each checked as one list comparison, `==`). -/
theorem roundRow_mem_of_rows {rows0 rows1 : List (List ℕ)} (h0 : (N.refRows == rows0) = true)
    (h1 : (N.leafRows == rows1) = true) (p : Fin 11) (t : Fin 24) :
    (N.roundSrcIsRef p t = true → N.roundRow p t ∈ rows0) ∧
      (N.roundSrcIsRef p t = false → N.roundRow p t ∈ rows1) := by
  rw [← eq_of_beq h0, ← eq_of_beq h1]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact List.mem_flatMap.2 ⟨p, List.mem_finRange p,
      List.mem_map.2 ⟨t, List.mem_filter.2 ⟨List.mem_finRange t, h⟩, rfl⟩⟩
  · exact List.mem_flatMap.2 ⟨p, List.mem_finRange p,
      List.mem_map.2 ⟨t, List.mem_filter.2 ⟨List.mem_finRange t, by simp [h]⟩, rfl⟩⟩

end FalconHNames

/-- **The zero slot of view `k`**: its size, where the stream's maps send the other blocks'
samples. -/
def zslot (k : ℕ) : ℕ := if k = 0 then 1600 else if k = 10 then 592 else 1088

section ROM

open Generated.Falcon512.Native.ROMParams.Names

/-- **The index maps of the linear part** (`KeccakMaps`) at `Falcon512.Native.ROMParams`'s names, by
`decide`. Every Falcon program's maps have these bodies, so its instance supplies this proof by
unfolding. -/
theorem keccakMaps_rom : RealizedProgram.KeccakMaps names.keccakThetaColSumIdx names.keccakLin1Idx
    names.keccakLin2Idx names.keccakLin3Idx names.keccakLin4Idx names.keccakLin5Idx
    names.keccakChi1Idx names.keccakChi2Idx := by
  decide +kernel

end ROM

/-- **The program facts of `h2p.shake` decided over the tables** (each program instantiates them
from its generated facts): the index maps of the linear part, the `264` rounds' shapes, the rounds'
predicates, expressions and outputs, the constant states. -/
class FalconHHashData (program : RealizedProgram) [N : FalconHNames program] : Prop where
  /-- The index maps of the linear part (`KeccakMaps`). -/
  keccakMaps : RealizedProgram.KeccakMaps N.keccakThetaColSumIdx N.keccakLin1Idx N.keccakLin2Idx
    N.keccakLin3Idx N.keccakLin4Idx N.keccakLin5Idx N.keccakChi1Idx N.keccakChi2Idx
  /-- **The shapes of the `264` rounds.** -/
  roundShapes : ∀ p : Fin 11, ∀ t : Fin 24,
      (program.predicate (N.roundPred p t)).body.roundShape? =
          some ⟨0, N.outVal p t, N.linRef p t, N.rcLeaf t, N.keccakOnesState, N.keccakZerosState,
            N.keccakChi1Idx, N.keccakChi2Idx⟩ ∧
        (program.expr (N.linRef p t)).linShape? =
          some ⟨N.roundSrc p t.castSucc, N.colRef p t, N.keccakLin1Idx, N.keccakLin2Idx,
            N.keccakLin3Idx, N.keccakLin4Idx, N.keccakLin5Idx⟩ ∧
        (program.expr (N.colRef p t)).colShape? =
          some (N.roundSrc p t.castSucc, N.keccakThetaColSumIdx)
  /-- The rounds are source predicates below the table's length, their shared expressions below
  the expressions' length, their outputs of `1600` coordinates. -/
  round_facts : ∀ p : Fin 11, ∀ t : Fin 24,
      N.roundPred p t < program.predicates.length ∧
        program.inSource (program.predicate (N.roundPred p t)) = true ∧
        N.linRef p t < program.exprs.length ∧ N.colRef p t < program.exprs.length ∧
        1600 ≤ (program.value (N.outVal p t)).size
  /-- The constant states: all ones (`keccakOnesState`), all zeros (`keccakZerosState`). -/
  const_states : program.constEntries N.keccakOnesState = List.replicate 1600 1 ∧
      program.constEntries N.keccakZerosState = List.replicate 1600 0 ∧
      program.isConstant N.keccakOnesState = true ∧ program.isConstant N.keccakZerosState = true ∧
      program.valueField N.keccakOnesState = 0 ∧ program.valueField N.keccakZerosState = 0
  /-- The round constants' states: the bits of `rc t` in lane `(0, 0)`. -/
  const_rc : ∀ t : Fin 24, program.constEntries (N.rcLeaf t) =
        List.ofFn (fun j : Fin 1600 => if (j : ℕ) < 64 ∧ (rc t).testBit j then 1 else 0) ∧
      program.isConstant (N.rcLeaf t) = true ∧ program.valueField (N.rcLeaf t) = 0

end GordieHowe.Falcon512
