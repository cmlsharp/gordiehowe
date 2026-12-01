-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Native.HonestValues
public import GordieHowe.Language.Honest.SourceRoles
public import GordieHowe.Applications.MLDSA44.Honest.AlgebraSourceRoles

public section

namespace GordieHowe.MLDSA44.Native
open RealizedProgram
variable {program : RealizedProgram} [N : MldsaNNames program] [MldsaAAlgebra program] [MldsaHHonest
    program] [MldsaHShuffle program]
  [MldsaHSelHonest program] {F0 FH : FieldInterp} [QField F0] [HField FH]
  [MldsaHConsts program FH] [MldsaHNativeData FH] [MldsaHNodes FH]
  [MldsaNativeHonest program F0 FH]
set_option hygiene false in
local notation "interp" => mldsaInterpOf F0 FH

omit [MldsaAAlgebra program] [QField F0] [MldsaHNodes FH]
  [MldsaNativeHonest program F0 FH] in
/-- **A bound source reads its committed digits through the existing source reader.** -/
theorem native_execOf_bound (i : MLDSA44.HonestInput) (x : program.Valuation interp) {v : Nat} {e : Expr}
    (hk : (program.value v).kind = .bound e) (j : Nat) :
    castElt (b := 0) (program.execOf interp (honestVal program F0 FH i) v j) =
      rdA (program.srcEnv interp x (honestVal program F0 FH i) (program.chal0 interp) 0) v j := by
  rw [execOf_bound_eq_reader (honestVal program F0 FH i)
    (program.srcEnv interp x (honestVal program F0 FH i) (program.chal0 interp) 0) rfl hk]
  exact (RealizedProgram.evalE_leaf _ _ _ _).symm


/-- **The source `z` equals the honest centered coefficient.** -/
theorem native_execOf_z (i : MLDSA44.HonestInput) (x : program.Valuation interp)
    {j : Nat} (hj : j < 1024) :
    castElt (b := 0) (program.execOf interp (honestVal program F0 FH i) N.z j) =
      ((MLDSA44.NativeAlgebraCircuit.flat
        (MLDSA44.NativeAlgebraCircuit.Honest.zCentered i.y.z) (fmz j hj) : Int) :
          (interp 0).K) := by
  obtain ⟨_, _, _, hk⟩ := MldsaNativeHonest.z_kind (program := program)
  rw [native_execOf_bound i x hk]
  exact rdA_z i hj

/-- **The source offset equals the honest UseHint offset.** -/
theorem native_execOf_offset (i : MLDSA44.HonestInput) (x : program.Valuation interp)
    {j : Nat} (hj : j < 1024) :
    castElt (b := 0) (program.execOf interp (honestVal program F0 FH i) N.hintOffset j) =
      ((offN i (fm j hj) : Nat) : (interp 0).K) := by
  obtain ⟨_, _, _, hk⟩ := MldsaNativeHonest.offset_kind (program := program)
  rw [native_execOf_bound i x hk]
  exact rdA_hintOffset hj

/-- **The source slack equals the honest UseHint slack.** -/
theorem native_execOf_slack (i : MLDSA44.HonestInput) (x : program.Valuation interp)
    {j : Nat} (hj : j < 1024) :
    castElt (b := 0) (program.execOf interp (honestVal program F0 FH i) N.hintSlack j) =
      ((slN i (fm j hj) : Nat) : (interp 0).K) := by
  obtain ⟨_, _, _, hk⟩ := MldsaNativeHonest.slack_kind (program := program)
  rw [native_execOf_bound i x hk]
  exact rdA_hintSlack hj


/-- **A private algebra source retains its existing honest value.** -/
theorem native_execOf_private (i : MLDSA44.HonestInput) {v : Nat}
    (hv : v ∈ AValues program) (j : Nat) :
    castElt (b := 0) (program.execOf interp (honestVal program F0 FH i) v j) =
      aVal program F0 i v j := by
  rw [execOf_of_priv _ (kind_of_privCellB ((MldsaNativeHonest.a_cells (program := program)) v hv).1)]
  exact honestVal_a i v hv j


/-- **The honest values of domain `A`'s source roles** on an honest input: `z` centered, the hint,
the challenge's bits, `w'`, UseHint's output bits and signs, and the UseHint offset and slack. -/
noncomputable def honestAlgebraInputs (F0 : FieldInterp) [QField F0] (i : MLDSA44.HonestInput) :
    AlgebraSourceValues F0.K := {
  z := fun j => if h : j < 1024 then
    ((MLDSA44.NativeAlgebraCircuit.flat
      (MLDSA44.NativeAlgebraCircuit.Honest.zCentered i.y.z) (fmz j h) : Int) : F0.K) else 0
  hint := fun j => if h : j < 1024 then MLDSA44.NativeAlgebraCircuit.flat (nativeA F0 i).h (fm j h) else 0
  challenge := fun j => if h : j < 512 then
    (nativeA F0 i).cA ⟨j / 2, by change j / 2 < 256; omega⟩ ⟨j % 2, by omega⟩ else 0
  w := fun j => if h : j < 1024 then MLDSA44.NativeAlgebraCircuit.flat (nativeA F0 i).w (fm j h) else 0
  w1 := fun j => if h : j < 6144 then MLDSA44.NativeAlgebraCircuit.outputBits (nativeA F0 i).w1A
    ⟨j / 6, by change j / 6 < 4 * 256; omega⟩ ⟨j % 6, by change j % 6 < 6; omega⟩ else 0
  nonpositive := fun j => if h : j < 1024 then MLDSA44.NativeAlgebraCircuit.flat (nativeA F0 i).np (fm j h) else 0
  offset := fun j => if h : j < 1024 then ((offN i (fm j h) : Nat) : F0.K) else 0
  slack := fun j => if h : j < 1024 then ((slN i (fm j h) : Nat) : F0.K) else 0
}

variable (i : MLDSA44.HonestInput)

/-- **The checked `z` role gives the existing source execution value.** -/
theorem native_role_z {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.z = some (.aWitness, AlgebraSlot.z)) {j : Nat} (hj : j < 1024) :
    (honestAlgebraInputs F0 i).valuation (program := program) (I := interp) classifier N.z j =
      program.execOf interp (honestVal program F0 FH i) N.z j := by
  rw [AlgebraSourceValues.valuation_of_lookup _ h]
  simp only [honestAlgebraInputs, AlgebraSourceValues.meaning_z, dite_eq_left hj]
  have hf : program.valueField N.z = 0 := (MldsaNativeHonest.a_bound (program := program)).1
  have he := native_execOf_z (program := program) (F0 := F0) (FH := FH) i (fun _ _ => 0) hj
  have hc := congrArg (castElt (b := program.valueField N.z)) he
  rw [castElt_castElt_of_eq hf] at hc
  exact hc.symm

/-- **The checked `hint` role gives the existing source execution value.** -/
theorem native_role_hint {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.h = some (.aWitness, AlgebraSlot.hint)) {j : Nat} (hj : j < 1024) :
    (honestAlgebraInputs F0 i).valuation (program := program) (I := interp) classifier N.h j =
      program.execOf interp (honestVal program F0 FH i) N.h j := by
  rw [AlgebraSourceValues.valuation_of_lookup _ h]
  simp only [honestAlgebraInputs, AlgebraSourceValues.meaning_hint, dite_eq_left hj]
  have hv : (N.h : Nat) ∈ AValues program := mem_aValues (by simp)
  have hf : program.valueField N.h = 0 := ((MldsaNativeHonest.a_cells (program := program)) N.h
      hv).2
  have he := native_execOf_private (program := program) (F0 := F0) (FH := FH) i hv j
  rw [aVal_h i hj] at he
  have hc := congrArg (castElt (b := program.valueField N.h)) he
  rw [castElt_castElt_of_eq hf] at hc
  exact hc.symm

/-- **The checked `challenge` role gives the existing source execution value.** -/
theorem native_role_challenge {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.challengeC = some (.aWitness, AlgebraSlot.challenge)) {j : Nat} (hj : j
        < 512) :
    (honestAlgebraInputs F0 i).valuation (program := program) (I := interp) classifier N.challengeC
        j =
      program.execOf interp (honestVal program F0 FH i) N.challengeC j := by
  rw [AlgebraSourceValues.valuation_of_lookup _ h]
  simp only [honestAlgebraInputs, AlgebraSourceValues.meaning_challenge, dite_eq_left hj]
  have hv : (N.challengeC : Nat) ∈ AValues program := mem_aValues (by simp)
  have hf : program.valueField N.challengeC = 0 := ((MldsaNativeHonest.a_cells (program := program))
      N.challengeC hv).2
  have he := native_execOf_private (program := program) (F0 := F0) (FH := FH) i hv j
  rw [aVal_challengeC i hj] at he
  have hc := congrArg (castElt (b := program.valueField N.challengeC)) he
  rw [castElt_castElt_of_eq hf] at hc
  exact hc.symm

/-- **The checked `w` role gives the existing source execution value.** -/
theorem native_role_w {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.signatureW = some (.aWitness, AlgebraSlot.w)) {j : Nat} (hj : j < 1024)
        :
    (honestAlgebraInputs F0 i).valuation (program := program) (I := interp) classifier N.signatureW
        j =
      program.execOf interp (honestVal program F0 FH i) N.signatureW j := by
  rw [AlgebraSourceValues.valuation_of_lookup _ h]
  simp only [honestAlgebraInputs, AlgebraSourceValues.meaning_w, dite_eq_left hj]
  have hv : (N.signatureW : Nat) ∈ AValues program := mem_aValues (by simp)
  have hf : program.valueField N.signatureW = 0 := ((MldsaNativeHonest.a_cells (program := program))
      N.signatureW hv).2
  have he := native_execOf_private (program := program) (F0 := F0) (FH := FH) i hv j
  rw [aVal_signatureW i hj] at he
  have hc := congrArg (castElt (b := program.valueField N.signatureW)) he
  rw [castElt_castElt_of_eq hf] at hc
  exact hc.symm

/-- **The checked `w1` role gives the existing source execution value.** -/
theorem native_role_w1 {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.hintW1 = some (.aWitness, AlgebraSlot.w1)) {j : Nat} (hj : j < 6144) :
    (honestAlgebraInputs F0 i).valuation (program := program) (I := interp) classifier N.hintW1 j =
      program.execOf interp (honestVal program F0 FH i) N.hintW1 j := by
  rw [AlgebraSourceValues.valuation_of_lookup _ h]
  simp only [honestAlgebraInputs, AlgebraSourceValues.meaning_w1, dite_eq_left hj]
  have hv : (N.hintW1 : Nat) ∈ AValues program := mem_aValues (by simp)
  have hf : program.valueField N.hintW1 = 0 := ((MldsaNativeHonest.a_cells (program := program))
      N.hintW1 hv).2
  have he := native_execOf_private (program := program) (F0 := F0) (FH := FH) i hv j
  rw [aVal_hintW1 i hj] at he
  have hc := congrArg (castElt (b := program.valueField N.hintW1)) he
  rw [castElt_castElt_of_eq hf] at hc
  exact hc.symm

/-- **The checked `nonpositive` role gives the existing source execution value.** -/
theorem native_role_nonpositive {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.hintNonpositive = some (.aWitness, AlgebraSlot.nonpositive)) {j : Nat}
        (hj : j < 1024) :
    (honestAlgebraInputs F0 i).valuation (program := program) (I := interp) classifier
        N.hintNonpositive j =
      program.execOf interp (honestVal program F0 FH i) N.hintNonpositive j := by
  rw [AlgebraSourceValues.valuation_of_lookup _ h]
  simp only [honestAlgebraInputs, AlgebraSourceValues.meaning_nonpositive, dite_eq_left hj]
  have hv : (N.hintNonpositive : Nat) ∈ AValues program := mem_aValues (by simp)
  have hf : program.valueField N.hintNonpositive = 0 := ((MldsaNativeHonest.a_cells (program :=
      program)) N.hintNonpositive hv).2
  have he := native_execOf_private (program := program) (F0 := F0) (FH := FH) i hv j
  rw [aVal_hintNonpositive i hj] at he
  have hc := congrArg (castElt (b := program.valueField N.hintNonpositive)) he
  rw [castElt_castElt_of_eq hf] at hc
  exact hc.symm

/-- **The checked `offset` role gives the existing source execution value.** -/
theorem native_role_offset {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.hintOffset = some (.aWitness, AlgebraSlot.offset)) {j : Nat} (hj : j <
        1024) :
    (honestAlgebraInputs F0 i).valuation (program := program) (I := interp) classifier N.hintOffset
        j =
      program.execOf interp (honestVal program F0 FH i) N.hintOffset j := by
  rw [AlgebraSourceValues.valuation_of_lookup _ h]
  simp only [honestAlgebraInputs, AlgebraSourceValues.meaning_offset, dite_eq_left hj]
  have hf : program.valueField N.hintOffset = 0 := (MldsaNativeHonest.a_bound (program :=
      program)).2.1
  have he := native_execOf_offset (program := program) (F0 := F0) (FH := FH) i (fun _ _ => 0) hj
  have hc := congrArg (castElt (b := program.valueField N.hintOffset)) he
  rw [castElt_castElt_of_eq hf] at hc
  exact hc.symm

/-- **The checked `slack` role gives the existing source execution value.** -/
theorem native_role_slack {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.hintSlack = some (.aWitness, AlgebraSlot.slack)) {j : Nat} (hj : j <
        1024) :
    (honestAlgebraInputs F0 i).valuation (program := program) (I := interp) classifier N.hintSlack j
        =
      program.execOf interp (honestVal program F0 FH i) N.hintSlack j := by
  rw [AlgebraSourceValues.valuation_of_lookup _ h]
  simp only [honestAlgebraInputs, AlgebraSourceValues.meaning_slack, dite_eq_left hj]
  have hf : program.valueField N.hintSlack = 0 := (MldsaNativeHonest.a_bound (program :=
      program)).2.2.1
  have he := native_execOf_slack (program := program) (F0 := F0) (FH := FH) i (fun _ _ => 0) hj
  have hc := congrArg (castElt (b := program.valueField N.hintSlack)) he
  rw [castElt_castElt_of_eq hf] at hc
  exact hc.symm

end GordieHowe.MLDSA44.Native
