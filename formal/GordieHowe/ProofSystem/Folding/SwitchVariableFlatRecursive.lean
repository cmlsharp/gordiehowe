-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatCausal

@[expose] public section

/-! # Recursive physical verifier with public stage query cardinalities -/

namespace GordieHowe.Folding.SwitchVariableFlatRecursive

open GordieHowe.IOP
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain term)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchVariableFlatSemantics

variable {K : Type} [Field K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

abbrev Full := FullTr (fun _ : PUnit => spec state d sh q) term

noncomputable def tailChain
    (f : Full state d sh q)
    (s : Fin d) (remaining : ℕ) (hrem : s.val + remaining = d)
    (current : State K)
    (hnum : current.num = claimCount state d q s)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hk : current.O.code.k = sh.nodeK s.castSucc) :
    Chain current := by
  match remaining with
  | 0 =>
    have hf : False := by have := s.isLt; omega
    exact hf.elim
  | r + 1 =>
    let S := stageStep state d sh q f s current hnum hN hk
    by_cases hlast : r = 0
    · have hend : s.val + 1 = d := by omega
      let tr := f (.here PUnit.unit)
      have hcode : S.out.O.code.k = sh.finalK := by
        change (sh.childShape s).code.k = sh.finalK
        exact ShapeChain.last_child_k sh s hend
      let M : SwitchLink.Message K S.out.O.code.k 16 :=
        fun coord row => (SwitchVariableFlatRead.finalMessage state d sh q tr s hend)
          (Fin.cast hcode coord) row
      exact .switch S (.disclose M)
    · have hnext : s.val + 1 < d := by omega
      let next : Fin d := ⟨s.val + 1, hnext⟩
      have hrem' : next.val + r = d := by dsimp [next]; omega
      let rest := tailChain f next r hrem' S.out
        (stageStep_next_num state d sh q f s hnext current hnum hN hk)
        (stageStep_next_n state d sh q f s hnext current hnum hN hk)
        (stageStep_next_k state d sh q f s hnext current hnum hN hk)
      exact .switch S rest
termination_by remaining

/-- The rooted chain starts at the exact round-zero commitment, with the
original public claims. Zero depth is excluded because that stream has no
disclosed base message. -/
noncomputable def chain (f : Full state d sh q) (hpos : 0 < d) :
    Chain (SwitchVariableFlatCausal.rootState state d sh q f) := by
  let first : Fin d := ⟨0, hpos⟩
  let root := SwitchVariableFlatCausal.rootState state d sh q f
  have hnum : root.num = claimCount state d q first := by
    simp [root, SwitchVariableFlatCausal.rootState, first, claimCount]
  have hN : root.O.n = sh.nodeN state.O.n ⟨first.val, by omega⟩ := by
    simp [root, SwitchVariableFlatCausal.rootState, SwitchVariableFlatCausal.rootOracle,
      first, ShapeChain.nodeN_zero]
  have hk : root.O.code.k = sh.nodeK first.castSucc := by
    simp [root, SwitchVariableFlatCausal.rootState, SwitchVariableFlatCausal.rootOracle,
      first, ShapeChain.nodeK_zero]
  exact tailChain state d sh q f first d (by simp [first]) root hnum hN hk

/-- The actual arbitrary-depth algebraic verifier first reconstructs the
authenticated sparse transcript, then checks the recursively carried
claims on the final disclosed child. -/
noncomputable def verifier (hpos : 0 < d) (f : Full state d sh q) : Bool :=
  by classical exact decide ((chain state d sh q (SwitchVariableFlatView.maskFull state d sh q f) hpos).accepts)

noncomputable def physicalModel (hpos : 0 < d) :
    SPIOP (fun _ : PUnit => spec state d sh q) term PUnit := by
  classical
  exact SwitchVariableFlatView.modelOfCheck state d sh q
    (fun f => decide ((chain state d sh q f hpos).accepts))

theorem physicalModel_verifier (hpos : 0 < d) (f : Full state d sh q) :
    (physicalModel state d sh q hpos).V PUnit.unit f =
      verifier state d sh q hpos f := rfl

theorem accepted_sparse (hpos : 0 < d) (f : Full state d sh q)
    (hv : verifier state d sh q hpos f = true) :
    (chain state d sh q (SwitchVariableFlatView.maskFull state d sh q f) hpos).accepts := by
  classical
  change decide (chain state d sh q (SwitchVariableFlatView.maskFull state d sh q f) hpos).accepts = true at hv
  exact of_decide_eq_true hv

end GordieHowe.Folding.SwitchVariableFlatRecursive
