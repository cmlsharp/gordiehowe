-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatRead

@[expose] public section

/-!
# Full committed parent oracles in the flat transcript

Each stage's oracle uses the full table committed at its unique tree
address, with public Reed--Solomon code and interpolation nodes from the
pinned shape chain. These oracles are fixed before that stage's batch,
scalar and query challenges. The sparse view changes only unqueried leaf
values and is used solely for deterministic verifier transport.
-/

namespace GordieHowe.Folding.SwitchFlatSemantics

open GordieHowe.IOP
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.SwitchFlatSchedule
open GordieHowe.Folding.SwitchFlatView

variable {K : Type} [Field K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d)

abbrev Full := FullTr (fun _ : PUnit => spec state d sh) term

/-- Public parent metadata, independent of every prover table and challenge.
The zero table is replaced by the unique tagged commitment below. -/
def parentTemplate (s : Fin d) : Oracle K := by
  by_cases hz : s.val = 0
  · exact { state.O with table := fun _ _ => 0 }
  · let prev : Fin d := ⟨s.val - 1, by omega⟩
    let shapeS := sh.childShape prev
    exact {
      n := shapeS.n
      code := shapeS.code
      nodes := shapeS.nodes
      distinct := shapeS.distinct
      table := fun _ _ => 0 }

theorem parentTemplate_n (s : Fin d) :
    (parentTemplate state d sh s).n =
      sh.nodeN state.O.n ⟨s.val, by omega⟩ := by
  by_cases hz : s.val = 0
  · have hs0 : (⟨s.val, by omega⟩ : Fin (d+1)) = 0 := Fin.ext hz
    simp [parentTemplate, hz, hs0, ShapeChain.nodeN_zero]
  · let prev : Fin d := ⟨s.val - 1, by omega⟩
    have hi : prev.succ = ⟨s.val, by omega⟩ := Fin.ext (by dsimp [prev]; omega)
    simp only [parentTemplate, dif_neg hz]
    simpa only [hi] using ShapeChain.childShape_n state.O.n sh prev

theorem parentTemplate_k (s : Fin d) :
    (parentTemplate state d sh s).code.k = sh.nodeK s.castSucc := by
  cases d with
  | zero => exact s.elim0
  | succ n =>
    cases s using Fin.cases with
    | zero =>
      convert (ShapeChain.nodeK_zero sh).symm using 1 <;> rfl
    | succ j =>
      convert ShapeChain.childShape_k sh j.castSucc using 1 <;> rfl

/-- The complete parent oracle uses public stage metadata and exactly the
previously committed table at the stage's unique tagged tree address. -/
def parentOracle (f : Full state d sh) (s : Fin d) : Oracle K :=
  { parentTemplate state d sh s with
    table := fun row j => parentTable state d sh f s row
      (Fin.cast (parentTemplate_n state d sh s) j) }

/-- The initial committed table is the parent oracle's table with its
public code and nodes; no later prover message can alter that metadata. -/
theorem initial_code (f : Full state d sh) (h : 0 < d) :
    (parentOracle state d sh f ⟨0, h⟩).code = state.O.code := by
  simp [parentOracle, parentTemplate]

theorem initial_nodes (f : Full state d sh) (h : 0 < d) :
    (parentOracle state d sh f ⟨0, h⟩).nodes = state.O.nodes := by
  simp [parentOracle, parentTemplate]

theorem parentOracle_n (f : Full state d sh) (s : Fin d) :
    (parentOracle state d sh f s).n =
      sh.nodeN state.O.n ⟨s.val, by omega⟩ := by
  exact parentTemplate_n state d sh s

theorem parentOracle_code_fixed (f g : Full state d sh) (s : Fin d) :
    (parentOracle state d sh f s).code =
      (parentOracle state d sh g s).code := rfl

theorem parentOracle_nodes_fixed (f g : Full state d sh) (s : Fin d) :
    (parentOracle state d sh f s).nodes =
      (parentOracle state d sh g s).nodes := rfl

theorem parentOracle_table_cast (f : Full state d sh) (s : Fin d)
    (j : Fin (sh.nodeN state.O.n ⟨s.val, by omega⟩)) (row : Fin 16) :
    (parentOracle state d sh f s).table row
      (Fin.cast (parentOracle_n state d sh f s).symm j) =
    parentTable state d sh f s row j := by
  simp only [parentOracle]
  congr 1

/-- A constructor-recursive presentation of the same parent metadata. It
eliminates the stage index before projecting a dependent code field. -/
def parentOracleRec : (d : ℕ) →
    (sh : ShapeChain K state.O.code.k d) →
    Full state d sh → (s : Fin d) → Oracle K
  | 0, _, _, s => s.elim0
  | d + 1, sh, f, s =>
      let s₀ : Fin (d + 1) := 0
      let root : Oracle K :=
        { state.O with table := fun row j => parentTable state (d+1) sh f s₀ row (Fin.cast (by simp [s₀, ShapeChain.nodeN_zero]) j) }
      Fin.cases root (fun prev =>
        let prior : Fin (d + 1) := prev.castSucc
        let current : Fin (d + 1) := prev.succ
        let shapeS := sh.childShape prior
        have he : shapeS.n =
            sh.nodeN state.O.n ⟨current.val, by omega⟩ := by
          rw [ShapeChain.childShape_n state.O.n sh prior]
          congr 1
        {
          n := shapeS.n
          code := shapeS.code
          nodes := shapeS.nodes
          distinct := shapeS.distinct
          table := fun row j => parentTable state (d+1) sh f current row
            (Fin.cast he j) }) s

theorem parentOracleRec_k (f : Full state d sh) (s : Fin d) :
    (parentOracleRec state d sh f s).code.k = sh.nodeK s.castSucc := by
  cases d with
  | zero => exact s.elim0
  | succ n =>
    cases s using Fin.cases with
    | zero =>
      convert (ShapeChain.nodeK_zero sh).symm using 1 <;> rfl
    | succ j =>
      convert ShapeChain.childShape_k sh j.castSucc using 1 <;> rfl

theorem parentOracleRec_n (f : Full state d sh) (s : Fin d) :
    (parentOracleRec state d sh f s).n =
      sh.nodeN state.O.n ⟨s.val, by omega⟩ := by
  cases d with
  | zero => exact s.elim0
  | succ n =>
    cases s using Fin.cases with
    | zero =>
      convert (ShapeChain.nodeN_zero state.O.n sh).symm using 1 <;> rfl
    | succ j =>
      convert ShapeChain.childShape_n state.O.n sh j.castSucc using 1 <;> rfl

/-- The pinned child oracle of a stage. Intermediate children use the
single next-parent commitment. The last child is reconstructed directly
from the disclosed small message before the final parent query. -/
noncomputable def childOracle
    (f : Full state d sh) (s : Fin d) : Oracle K := by
  let shapeS := sh.childShape s
  let table : Fin 16 → Fin shapeS.n → K := by
    by_cases hnext : s.val + 1 < d
    · let next : Fin d := ⟨s.val + 1, hnext⟩
      have he : shapeS.n = sh.nodeN state.O.n ⟨next.val, by omega⟩ := by
        rw [ShapeChain.childShape_n state.O.n sh s]
        congr 1
      exact fun row j => parentTable state d sh f next row (Fin.cast he j)
    · have hlast : s.val + 1 = d := by omega
      let tr := f (.here PUnit.unit)
      let M : SwitchLink.Message K shapeS.code.k 16 :=
        fun q row => (SwitchFlatRead.finalMessage state d sh tr s hlast)
          (Fin.cast (ShapeChain.last_child_k sh s hlast) q) row
      exact fun row j =>
        (LigeroInterpolation.interpolate shapeS.nodes (fun q => M q row)).eval
          (shapeS.code.D j)
  exact {
    n := shapeS.n
    code := shapeS.code
    nodes := shapeS.nodes
    distinct := shapeS.distinct
    table := table }

theorem childOracle_code_fixed (f g : Full state d sh) (s : Fin d) :
    (childOracle state d sh f s).code =
      (childOracle state d sh g s).code := rfl

theorem childOracle_nodes_fixed (f g : Full state d sh) (s : Fin d) :
    (childOracle state d sh f s).nodes =
      (childOracle state d sh g s).nodes := rfl

theorem childOracle_table_update (f g : Full state d sh) (s : Fin d) :
    childOracle state d sh f s =
      { childOracle state d sh g s with
        table := (childOracle state d sh f s).table } := rfl

/-- The final disclosed child is plain transcript data. Sparse masking
cannot change its reconstructed codeword table. -/
theorem childOracle_mask_final (f : Full state d sh) (s : Fin d)
    (hlast : s.val + 1 = d) :
    childOracle state d sh (maskFull state d sh f) s =
      childOracle state d sh f s := by
  have hnext : ¬ s.val + 1 < d := by omega
  unfold childOracle
  simp only [hnext, dif_neg]
  congr 1
  funext row j
  simp only [SwitchFlatRead.finalMessage_mask state d sh f s hlast]
  simp

theorem childOracle_table_next
    (f : Full state d sh) (s : Fin d) (hnext : s.val + 1 < d)
    (row : Fin 16)
    (j : Fin (sh.nodeN state.O.n ⟨s.val + 1, by omega⟩)) :
    (childOracle state d sh f s).table row
        (Fin.cast (by
          change sh.nodeN state.O.n ⟨s.val + 1, by omega⟩ = (sh.childShape s).n
          convert (ShapeChain.childShape_n state.O.n sh s).symm using 1 <;> rfl) j) =
      parentTable state d sh f ⟨s.val + 1, hnext⟩ row j := by
  simp [childOracle, hnext]
  congr 1

/-- An intermediate child and the next stage's parent are literally the
same one-tree oracle in the flat stream, including all public metadata and
all committed columns. -/
theorem childOracle_eq_parentOracle_next
    (f : Full state d sh) (s : Fin d) (hnext : s.val + 1 < d) :
    childOracle state d sh f s =
      parentOracle state d sh f ⟨s.val + 1, hnext⟩ := by
  have hnz : s.val + 1 ≠ 0 := by omega
  have hp : (⟨(s.val + 1) - 1, by omega⟩ : Fin d) = s :=
    Fin.ext (by simp)
  simp [childOracle, parentOracle, parentTemplate, hnext, hnz, hp]

/-- An actual `Step` read from one stage of the flat transcript. The three
equalities are public shape invariants supplied by the recursive chain:
the current claim count, parent width and parent message dimension. -/
noncomputable def stageStep
    (f : Full state d sh) (s : Fin d) (current : State K)
    (hnum : current.num = claimCount state d sh s)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hk : current.O.code.k = sh.nodeK s.castSucc) : Step current := by
  let tr := f (.here PUnit.unit)
  let child := childOracle state d sh f s
  let shapeS := sh.childShape s
  have hchildK : child.code.k = shapeS.code.k := rfl
  let w : Fin current.num → K := by
    rw [hnum]
    exact SwitchFlatRead.weights state d sh tr s
  let Q : Finset (Fin current.O.n) :=
    (queryVal state d sh f.challenges s).val.map
      (Fin.castOrderIso hN.symm).toEmbedding
  let place : SwitchLink.Placement current.O.code.k child.code.k 16 := by
    rw [hk, hchildK]
    exact shapeS.place
  exact {
    weights := w
    roundMsg := SwitchFlatRead.roundMsg state d sh tr s
    point := SwitchFlatRead.point state d sh tr s
    child := child
    place := place
    queries := Q }

theorem stageStep_queries_card
    (f : Full state d sh) (s : Fin d) (current : State K)
    (hnum : current.num = claimCount state d sh s)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hk : current.O.code.k = sh.nodeK s.castSucc) :
    (stageStep state d sh f s current hnum hN hk).queries.card =
      min 178 (sh.nodeN state.O.n ⟨s.val, by omega⟩) := by
  classical
  simpa [stageStep] using queryVal_card state d sh f.challenges s

theorem stageStep_next_num
    (f : Full state d sh) (s : Fin d) (hnext : s.val + 1 < d)
    (current : State K)
    (hnum : current.num = claimCount state d sh s)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hk : current.O.code.k = sh.nodeK s.castSucc) :
    (stageStep state d sh f s current hnum hN hk).out.num =
      claimCount state d sh ⟨s.val + 1, hnext⟩ := by
  change (stageStep state d sh f s current hnum hN hk).queries.card + 1 = _
  rw [stageStep_queries_card state d sh f s current hnum hN hk]
  exact (claimCount_next state d sh s hnext).symm

theorem stageStep_next_n
    (f : Full state d sh) (s : Fin d) (hnext : s.val + 1 < d)
    (current : State K)
    (hnum : current.num = claimCount state d sh s)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hk : current.O.code.k = sh.nodeK s.castSucc) :
    (stageStep state d sh f s current hnum hN hk).out.O.n =
      sh.nodeN state.O.n ⟨s.val + 1, by omega⟩ := by
  change (sh.childShape s).n = _
  rw [ShapeChain.childShape_n state.O.n sh s]
  congr 1

theorem stageStep_next_k
    (f : Full state d sh) (s : Fin d) (hnext : s.val + 1 < d)
    (current : State K)
    (hnum : current.num = claimCount state d sh s)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hk : current.O.code.k = sh.nodeK s.castSucc) :
    (stageStep state d sh f s current hnum hN hk).out.O.code.k =
      sh.nodeK (⟨s.val + 1, hnext⟩ : Fin d).castSucc := by
  change (sh.childShape s).code.k = _
  rw [ShapeChain.childShape_k sh s]
  congr 1

end GordieHowe.Folding.SwitchFlatSemantics
