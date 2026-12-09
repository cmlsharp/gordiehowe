-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatRead
public import GordieHowe.ProofSystem.Folding.SwitchFlatSemantics

@[expose] public section

/-! # Full committed oracle semantics with public stage query counts -/

namespace GordieHowe.Folding.SwitchVariableFlatSemantics

open GordieHowe.IOP
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchFlatSemantics (parentTemplate parentTemplate_n parentTemplate_k)

variable {K : Type} [Field K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

abbrev Full := FullTr (fun _ : PUnit => spec state d sh q) SwitchFlatSchedule.term

def parentTable (f : Full state d sh q) (s : Fin d) (row : Fin 16)
    (j : Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩)) : K :=
  SwitchVariableFlatRead.parentColumns state d sh q (f (.here PUnit.unit)) s j row

/-- Public metadata and the complete single-tree parent table. -/
def parentOracle (f : Full state d sh q) (s : Fin d) : Oracle K :=
  { parentTemplate state d sh s with
    table := fun row j => parentTable state d sh q f s row
      (Fin.cast (parentTemplate_n state d sh s) j) }

theorem parentOracle_n (f : Full state d sh q) (s : Fin d) :
    (parentOracle state d sh q f s).n =
      sh.nodeN state.O.n ⟨s.val, by omega⟩ :=
  parentTemplate_n state d sh s

noncomputable def childOracle
    (f : Full state d sh q) (s : Fin d) : Oracle K := by
  let shapeS := sh.childShape s
  let table : Fin 16 → Fin shapeS.n → K := by
    by_cases hnext : s.val + 1 < d
    · let next : Fin d := ⟨s.val + 1, hnext⟩
      have he : shapeS.n = sh.nodeN state.O.n ⟨next.val, by omega⟩ := by
        rw [ShapeChain.childShape_n state.O.n sh s]
        congr 1
      exact fun row j => parentTable state d sh q f next row (Fin.cast he j)
    · have hlast : s.val + 1 = d := by omega
      let tr := f (.here PUnit.unit)
      let M : SwitchLink.Message K shapeS.code.k 16 :=
        fun coord row => (SwitchVariableFlatRead.finalMessage state d sh q tr s hlast)
          (Fin.cast (ShapeChain.last_child_k sh s hlast) coord) row
      exact fun row j =>
        (LigeroInterpolation.interpolate shapeS.nodes (fun q => M q row)).eval
          (shapeS.code.D j)
  exact {
    n := shapeS.n
    code := shapeS.code
    nodes := shapeS.nodes
    distinct := shapeS.distinct
    table := table }

/-- The intermediate child is exactly the next parent in the shared
Merkle tree stream, with no second commitment or discretionary table. -/
theorem childOracle_eq_parentOracle_next
    (f : Full state d sh q) (s : Fin d) (hnext : s.val + 1 < d) :
    childOracle state d sh q f s =
      parentOracle state d sh q f ⟨s.val + 1, hnext⟩ := by
  have hnz : s.val + 1 ≠ 0 := by omega
  have hp : (⟨(s.val + 1) - 1, by omega⟩ : Fin d) = s :=
    Fin.ext (by simp)
  simp [childOracle, parentOracle, parentTemplate, hnext, hnz, hp]

theorem childOracle_mask_final (f : Full state d sh q) (s : Fin d)
    (hlast : s.val + 1 = d) :
    childOracle state d sh q (SwitchVariableFlatView.maskFull state d sh q f) s =
      childOracle state d sh q f s := by
  have hnext : ¬ s.val + 1 < d := by omega
  unfold childOracle
  simp only [hnext, dif_neg]
  congr 1
  funext row j
  simp only [SwitchVariableFlatRead.finalMessage_mask state d sh q f s hlast]
  simp

noncomputable def stageStep
    (f : Full state d sh q) (s : Fin d) (current : State K)
    (hnum : current.num = claimCount state d q s)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hk : current.O.code.k = sh.nodeK s.castSucc) : Step current := by
  let tr := f (.here PUnit.unit)
  let child := childOracle state d sh q f s
  let shapeS := sh.childShape s
  have hchildK : child.code.k = shapeS.code.k := rfl
  let w : Fin current.num → K := by
    rw [hnum]
    exact SwitchVariableFlatRead.weights state d sh q tr s
  let Q : Finset (Fin current.O.n) :=
    (queryVal state d sh q f.challenges s).val.map
      (Fin.castOrderIso hN.symm).toEmbedding
  let place : SwitchLink.Placement current.O.code.k child.code.k 16 := by
    rw [hk, hchildK]
    exact shapeS.place
  exact {
    weights := w
    roundMsg := SwitchVariableFlatRead.roundMsg state d sh q tr s
    point := SwitchVariableFlatRead.point state d sh q tr s
    child := child
    place := place
    queries := Q }

theorem stageStep_queries_card
    (f : Full state d sh q) (s : Fin d) (current : State K)
    (hnum : current.num = claimCount state d q s)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hk : current.O.code.k = sh.nodeK s.castSucc) :
    (stageStep state d sh q f s current hnum hN hk).queries.card =
      q s := by
  classical
  simpa [stageStep] using queryVal_card state d sh q f.challenges s

theorem stageStep_next_num
    (f : Full state d sh q) (s : Fin d) (hnext : s.val + 1 < d)
    (current : State K)
    (hnum : current.num = claimCount state d q s)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hk : current.O.code.k = sh.nodeK s.castSucc) :
    (stageStep state d sh q f s current hnum hN hk).out.num =
      claimCount state d q ⟨s.val + 1, hnext⟩ := by
  change (stageStep state d sh q f s current hnum hN hk).queries.card + 1 = _
  rw [stageStep_queries_card state d sh q f s current hnum hN hk]
  exact (claimCount_next state d q s hnext).symm

theorem stageStep_next_n
    (f : Full state d sh q) (s : Fin d) (hnext : s.val + 1 < d)
    (current : State K)
    (hnum : current.num = claimCount state d q s)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hk : current.O.code.k = sh.nodeK s.castSucc) :
    (stageStep state d sh q f s current hnum hN hk).out.O.n =
      sh.nodeN state.O.n ⟨s.val + 1, by omega⟩ := by
  change (sh.childShape s).n = _
  rw [ShapeChain.childShape_n state.O.n sh s]
  congr 1

theorem stageStep_next_k
    (f : Full state d sh q) (s : Fin d) (hnext : s.val + 1 < d)
    (current : State K)
    (hnum : current.num = claimCount state d q s)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hk : current.O.code.k = sh.nodeK s.castSucc) :
    (stageStep state d sh q f s current hnum hN hk).out.O.code.k =
      sh.nodeK (⟨s.val + 1, hnext⟩ : Fin d).castSucc := by
  change (sh.childShape s).code.k = _
  rw [ShapeChain.childShape_k sh s]
  congr 1

end GordieHowe.Folding.SwitchVariableFlatSemantics
