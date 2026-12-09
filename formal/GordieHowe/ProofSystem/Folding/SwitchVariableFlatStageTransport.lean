-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatRecursive
public import GordieHowe.ProofSystem.Folding.SwitchFlatStageTransport

@[expose] public section

/-! # Stage states carrying q-dependent claim arrays on full commitments -/

namespace GordieHowe.Folding.SwitchVariableFlatStageTransport

open GordieHowe.IOP
open GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain)
open GordieHowe.Folding.SwitchFlatSemantics (parentTemplate parentTemplate_n parentTemplate_k)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open GordieHowe.Folding.SwitchVariableFlatSemantics

variable {K : Type} [Field K]
  (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

abbrev Full := SwitchVariableFlatSemantics.Full state d sh q

abbrev ClaimsAt (s : Fin d) :=
  Fin (claimCount state d q s) →
    SwitchLink.Claim K (parentTemplate state d sh s).code.k 16

private theorem state_ext_heq {a b : State K}
    (hO : a.O = b.O) (hn : a.num = b.num)
    (hc : HEq a.claim b.claim) : a = b := by
  cases a with
  | mk Oa na ca =>
    cases b with
    | mk Ob nb cb =>
      cases hO
      cases hn
      cases hc
      rfl

def stateAt (f : Full state d sh q) (s : Fin d) (claims : ClaimsAt state d sh q s) : State K :=
  { O := parentOracle state d sh q f s
    num := claimCount state d q s
    claim := claims }

theorem stateAt_oracle (f : Full state d sh q) (s : Fin d)
    (claims : ClaimsAt state d sh q s) :
    (stateAt state d sh q f s claims).O = parentOracle state d sh q f s := rfl

theorem stateAt_num (f : Full state d sh q) (s : Fin d)
    (claims : ClaimsAt state d sh q s) :
    (stateAt state d sh q f s claims).num = claimCount state d q s := rfl

theorem stateAt_n (f : Full state d sh q) (s : Fin d)
    (claims : ClaimsAt state d sh q s) :
    (stateAt state d sh q f s claims).O.n =
      sh.nodeN state.O.n ⟨s.val, by omega⟩ :=
  parentTemplate_n state d sh s

theorem stateAt_k (f : Full state d sh q) (s : Fin d)
    (claims : ClaimsAt state d sh q s) :
    (stateAt state d sh q f s claims).O.code.k =
      sh.nodeK s.castSucc :=
  parentTemplate_k state d sh s

noncomputable def stepAt (f : Full state d sh q) (s : Fin d)
    (claims : ClaimsAt state d sh q s) :
    Step (stateAt state d sh q f s claims) :=
  stageStep state d sh q f s (stateAt state d sh q f s claims)
    (stateAt_num state d sh q f s claims)
    (stateAt_n state d sh q f s claims)
    (stateAt_k state d sh q f s claims)

def rootClaims (hpos : 0 < d) : ClaimsAt state d sh q ⟨0, hpos⟩ :=
  state.claim

theorem stateAt_root (f : Full state d sh q) (hpos : 0 < d) :
    stateAt state d sh q f ⟨0, hpos⟩ (rootClaims state d sh q hpos) =
      SwitchVariableFlatCausal.rootState state d sh q f := by
  rfl

noncomputable def nextClaims (f : Full state d sh q) (s : Fin d)
    (hnext : s.val + 1 < d) (claims : ClaimsAt state d sh q s) :
    ClaimsAt state d sh q ⟨s.val + 1, hnext⟩ := by
  let S := stepAt state d sh q f s claims
  have hnum : S.out.num =
      claimCount state d q ⟨s.val + 1, hnext⟩ :=
    stageStep_next_num state d sh q f s hnext
      (stateAt state d sh q f s claims)
      (stateAt_num state d sh q f s claims)
      (stateAt_n state d sh q f s claims)
      (stateAt_k state d sh q f s claims)
  have hO : S.out.O = parentOracle state d sh q f ⟨s.val + 1, hnext⟩ :=
    childOracle_eq_parentOracle_next state d sh q f s hnext
  have hk : S.out.O.code.k =
      (parentTemplate state d sh ⟨s.val + 1, hnext⟩).code.k := by
    rw [hO]
    rfl
  have htype : (Fin S.out.num → SwitchLink.Claim K S.out.O.code.k 16) =
      ClaimsAt state d sh q ⟨s.val + 1, hnext⟩ := by
    rw [hnum, hk]
  exact htype ▸ S.out.claim

theorem stepAt_out_eq_stateAt_next (f : Full state d sh q) (s : Fin d)
    (hnext : s.val + 1 < d) (claims : ClaimsAt state d sh q s) :
    (stepAt state d sh q f s claims).out =
      stateAt state d sh q f ⟨s.val + 1, hnext⟩
        (nextClaims state d sh q f s hnext claims) := by
  let S := stepAt state d sh q f s claims
  have hO : S.out.O = parentOracle state d sh q f ⟨s.val + 1, hnext⟩ :=
    childOracle_eq_parentOracle_next state d sh q f s hnext
  have hnum : S.out.num =
      claimCount state d q ⟨s.val + 1, hnext⟩ :=
    stageStep_next_num state d sh q f s hnext
      (stateAt state d sh q f s claims)
      (stateAt_num state d sh q f s claims)
      (stateAt_n state d sh q f s claims)
      (stateAt_k state d sh q f s claims)
  apply state_ext_heq hO hnum
  change HEq S.out.claim (nextClaims state d sh q f s hnext claims)
  unfold nextClaims
  exact (cast_heq _ _).symm

end GordieHowe.Folding.SwitchVariableFlatStageTransport
