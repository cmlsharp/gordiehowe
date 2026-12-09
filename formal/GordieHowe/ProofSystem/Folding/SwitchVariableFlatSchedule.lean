-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatSchedule
public import GordieHowe.ProofSystem.Folding.SwitchVariableQuery

@[expose] public section

/-!
# Public variable-query shape of the actual flat switch rounds

The stage count, parent/child shapes, and each exact query cardinality are
fixed before round zero. This keeps the same single-tree eleven-round stage
layout as the fixed profile, including the terminal disclosure before Q.
-/

namespace GordieHowe.Folding.SwitchVariableFlatSchedule

open GordieHowe.IOP GordieHowe.SPBCS GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule
open GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.SwitchTerminalProtocol

variable {K : Type} [Field K] (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

/-- The next stage batches one endpoint claim and exactly the previously
queried parent columns. -/
def claimCount (s : Fin d) : ℕ :=
  if s.val = 0 then state.num else q ⟨s.val - 1, by omega⟩ + 1

theorem claimCount_first (h : 0 < d) :
    claimCount state d q ⟨0, h⟩ = state.num := by simp [claimCount]

theorem claimCount_next (s : Fin d) (h : s.val + 1 < d) :
    claimCount state d q ⟨s.val + 1, h⟩ = q s + 1 := by
  simp [claimCount]

/-- One root, followed by batch, four pair/scalar moves, child tree or
disclosure, and the exact-size parent subset, at every public stage. -/
def spec : ProtocolSpec (11 * d + 1) where
  dir i :=
    if i.val = 0 then .P_to_V
    else if slotOf d i = 0 ∨ slotOf d i = 2 ∨ slotOf d i = 4 ∨
        slotOf d i = 6 ∨ slotOf d i = 8 ∨ slotOf d i = 10 then .V_to_P
    else .P_to_V
  «Type» i :=
    if hroot : i.val = 0 then ParentColumns state
    else if hs : stageOf d i < d then
      let s : Fin d := ⟨stageOf d i, hs⟩
      match slotOf d i with
      | 0 => Fin (claimCount state d q s) → K
      | 1 | 3 | 5 | 7 => K × K
      | 2 | 4 | 6 | 8 => K
      | 9 =>
        if s.val + 1 = d then SwitchLink.Message K sh.finalK 16
        else Fin (sh.nodeN state.O.n ⟨s.val + 1, by omega⟩) → Fin 16 → K
      | 10 => SwitchQuerySampler.SubsetOf
          (sh.nodeN state.O.n ⟨s.val, by omega⟩) (q s)
      | _ => PUnit
    else PUnit

theorem query_dir (s : Fin d) :
    (spec state d sh q).dir ⟨11 * s.val + 11, by omega⟩ = .V_to_P := by
  simp [spec, slotOf]

theorem query_type (s : Fin d) :
    (spec state d sh q).Type ⟨11 * s.val + 11, by omega⟩ =
      SwitchQuerySampler.SubsetOf
        (sh.nodeN state.O.n ⟨s.val, by omega⟩) (q s) := by
  simp [spec, query_stage, query_round]

def queryVal (ch : Chs (fun _ : PUnit => spec state d sh q) term)
    (s : Fin d) : SwitchQuerySampler.SubsetOf
      (sh.nodeN state.O.n ⟨s.val, by omega⟩) (q s) :=
  let c : (spec state d sh q).ChallengeIdx :=
    ⟨⟨11 * s.val + 11, by omega⟩, query_dir state d sh q s⟩
  (query_type state d sh q s) ▸ ch.at (.here PUnit.unit) c

theorem queryVal_card (ch : Chs (fun _ : PUnit => spec state d sh q) term)
    (s : Fin d) : (queryVal state d sh q ch s).val.card = q s :=
  (queryVal state d sh q ch s).property

def fixedQueries : Fin d → ℕ :=
  fun s => min 178 (sh.nodeN state.O.n ⟨s.val, by omega⟩)

theorem claimCount_fixed (s : Fin d) :
    claimCount state d (fixedQueries state d sh) s =
      SwitchFlatSchedule.claimCount state d sh s := by
  rfl

theorem spec_fixed :
    spec state d sh (fixedQueries state d sh) =
      SwitchFlatSchedule.spec state d sh := by
  rfl

/-- The same single shared tree at the root and each intermediate child;
the last child is disclosed as a plain message. -/
def messageShape (i : (spec state d sh q).MessageIdx) :
    MessageShape ((spec state d sh q).Type i.1) :=
  if hroot : i.1.val = 0 then
    let htype : (spec state d sh q).Type i.1 = ParentColumns state := by
      have hzero : i.1 = 0 := Fin.ext hroot
      simp [spec, hzero]
    let e : (spec state d sh q).Type i.1 ≃ SwitchSPIOP.Table K state.O.n :=
      Equiv.cast htype
    { NonOracle := Unit
      nTrees := 1
      nLeaves := fun _ => state.O.n
      Leaf := fun _ => SwitchSPIOP.Column K
      leafDefault := fun _ _ => 0
      parts := e.trans (SwitchSPIOP.columnShape (K := K) (N := state.O.n)).parts }
  else if hs : stageOf d i.1 < d then
    let s : Fin d := ⟨stageOf d i.1, hs⟩
    if hslot : slotOf d i.1 = 9 then
      if hinner : s.val + 1 ≠ d then
        let htype : (spec state d sh q).Type i.1 =
            SwitchSPIOP.Table K (sh.nodeN state.O.n ⟨s.val + 1, by omega⟩) := by
          have hnonzero : i.1 ≠ 0 := by
            intro h
            exact hroot (congrArg Fin.val h)
          simp [spec, hnonzero, hs, hslot, hinner, s]
        let e : (spec state d sh q).Type i.1 ≃
            SwitchSPIOP.Table K (sh.nodeN state.O.n ⟨s.val + 1, by omega⟩) :=
          Equiv.cast htype
        { NonOracle := Unit
          nTrees := 1
          nLeaves := fun _ => sh.nodeN state.O.n ⟨s.val + 1, by omega⟩
          Leaf := fun _ => SwitchSPIOP.Column K
          leafDefault := fun _ _ => 0
          parts := e.trans (SwitchSPIOP.columnShape (K := K)
            (N := sh.nodeN state.O.n ⟨s.val + 1, by omega⟩)).parts }
      else MessageShape.plain _
    else MessageShape.plain _
  else MessageShape.plain _

def component : CompIOP (spec state d sh q) :=
  CompIOP.ofShape (messageShape state d sh q)

theorem messageShape_fixed (i : (spec state d sh (fixedQueries state d sh)).MessageIdx) :
    messageShape state d sh (fixedQueries state d sh) i =
      SwitchFlatSchedule.messageShape state d sh i := by
  rfl

theorem component_fixed :
    component state d sh (fixedQueries state d sh) =
      SwitchFlatSchedule.component state d sh := by
  rfl

end GordieHowe.Folding.SwitchVariableFlatSchedule
