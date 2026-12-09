-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatCausal

@[expose] public section

/-!
# Recursive ideal steps read from one physical flat transcript

The positive-depth constructor reads each batch vector, four sumcheck
messages, four scalar challenges, one child tree or final disclosure, and
the exact-size parent query from their unique typed rounds. Successive
steps share the same child/parent oracle value. The initial state reads
the round-zero circuit commitment exactly.
-/

namespace GordieHowe.Folding.SwitchFlatRecursive

open GordieHowe.IOP
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.SwitchFlatSchedule
open GordieHowe.Folding.SwitchFlatSemantics

variable {K : Type} [Field K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d)

abbrev Full := FullTr (fun _ : PUnit => spec state d sh) term

/-- All recursive stage information is read from the same full transcript;
the decreasing argument is the number of stages still to process. -/
noncomputable def tailChain
    (f : Full state d sh)
    (s : Fin d) (remaining : ℕ) (hrem : s.val + remaining = d)
    (current : State K)
    (hnum : current.num = claimCount state d sh s)
    (hN : current.O.n = sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (hk : current.O.code.k = sh.nodeK s.castSucc) :
    Chain current := by
  match remaining with
  | 0 =>
    have hf : False := by have := s.isLt; omega
    exact hf.elim
  | r + 1 =>
    let S := stageStep state d sh f s current hnum hN hk
    by_cases hlast : r = 0
    · have hend : s.val + 1 = d := by omega
      let tr := f (.here PUnit.unit)
      have hcode : S.out.O.code.k = sh.finalK := by
        change (sh.childShape s).code.k = sh.finalK
        exact ShapeChain.last_child_k sh s hend
      let M : SwitchLink.Message K S.out.O.code.k 16 :=
        fun q row => (SwitchFlatRead.finalMessage state d sh tr s hend)
          (Fin.cast hcode q) row
      exact .switch S (.disclose M)
    · have hnext : s.val + 1 < d := by omega
      let next : Fin d := ⟨s.val + 1, hnext⟩
      have hrem' : next.val + r = d := by dsimp [next]; omega
      let rest := tailChain f next r hrem' S.out
        (stageStep_next_num state d sh f s hnext current hnum hN hk)
        (stageStep_next_n state d sh f s hnext current hnum hN hk)
        (stageStep_next_k state d sh f s hnext current hnum hN hk)
      exact .switch S rest
termination_by remaining

/-- The rooted chain starts at the exact round-zero commitment, with the
original public claims. Zero depth is excluded because that stream has no
disclosed base message. -/
noncomputable def chain (f : Full state d sh) (hpos : 0 < d) :
    Chain (SwitchFlatCausal.rootState state d sh f) := by
  let first : Fin d := ⟨0, hpos⟩
  let root := SwitchFlatCausal.rootState state d sh f
  have hnum : root.num = claimCount state d sh first := by
    simp [root, SwitchFlatCausal.rootState, first, claimCount]
  have hN : root.O.n = sh.nodeN state.O.n ⟨first.val, by omega⟩ := by
    simp [root, SwitchFlatCausal.rootState, SwitchFlatCausal.rootOracle,
      first, ShapeChain.nodeN_zero]
  have hk : root.O.code.k = sh.nodeK first.castSucc := by
    simp [root, SwitchFlatCausal.rootState, SwitchFlatCausal.rootOracle,
      first, ShapeChain.nodeK_zero]
  exact tailChain state d sh f first d (by simp [first]) root hnum hN hk

/-- The actual arbitrary-depth algebraic verifier first reconstructs the
authenticated sparse transcript, then checks the recursively carried
claims on the final disclosed child. -/
noncomputable def verifier (hpos : 0 < d) (f : Full state d sh) : Bool :=
  by classical exact decide ((chain state d sh (SwitchFlatView.maskFull state d sh f) hpos).accepts)

noncomputable def physicalModel (hpos : 0 < d) :
    SPIOP (fun _ : PUnit => spec state d sh) term PUnit := by
  classical
  exact SwitchFlatView.modelOfCheck state d sh
    (fun f => decide ((chain state d sh f hpos).accepts))

theorem physicalModel_verifier (hpos : 0 < d) (f : Full state d sh) :
    (physicalModel state d sh hpos).V PUnit.unit f =
      verifier state d sh hpos f := rfl

theorem accepted_sparse (hpos : 0 < d) (f : Full state d sh)
    (hv : verifier state d sh hpos f = true) :
    (chain state d sh (SwitchFlatView.maskFull state d sh f) hpos).accepts := by
  classical
  change decide (chain state d sh (SwitchFlatView.maskFull state d sh f) hpos).accepts = true at hv
  exact of_decide_eq_true hv

end GordieHowe.Folding.SwitchFlatRecursive
