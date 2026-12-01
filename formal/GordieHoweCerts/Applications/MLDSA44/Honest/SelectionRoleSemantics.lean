-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.MLDSA44.Honest.SelectionSourceRoles
public import GordieHoweCerts.Applications.MLDSA44.Honest.SampleInBall

public section

namespace GordieHowe.MLDSA44

open RealizedProgram

variable {program : RealizedProgram} [N : MldsaNNames program] [MldsaHHonest program] [MldsaHShuffle
    program]
  [MldsaHSelHonest program] {F0 FH : FieldInterp} [HField FH] [MldsaHConsts program FH]
  [MldsaHNativeData FH]

set_option hygiene false in
local notation "interp" => mldsaInterpOf F0 FH

/-- **The honest values of SampleInBall's source roles** on an honest input: the selected index,
the packed threshold, and the memory's reads, encoded challenge, final origins, units and
origins. -/
noncomputable def honestSelectionInputs (program : RealizedProgram) [MldsaNNames program]
    [MldsaHHonest program] [MldsaHShuffle program] [MldsaHSelHonest program] (F0 FH : FieldInterp)
    [HField FH] [MldsaHConsts program FH] [MldsaHNativeData FH] (i : MLDSA44.HonestInput) :
        SelectionSourceValues FH.K := {
  selected := jF FH i
  threshold := packWord (FH := FH) (lowF FH i)
  readValue := fun n => if h : n < 39 then ((honestMemW program F0 FH i).read ⟨n, h⟩).value else 0
  readOrigin := fun n => if h : n < 234 then
    ((honestMemW program F0 FH i).read ⟨n / 6, by change n / 6 < 39; omega⟩).origin ⟨n % 6, by omega⟩ else 0
  encoded := fun n => if h : n < 256 then (honestMemW program F0 FH i).cEnc ⟨n, h⟩ else 0
  finalOrigin := fun n => if h : n < 256 then (honestMemW program F0 FH i).finalOrigin ⟨n, h⟩ else 0
  unit := fun n => if h : n < 39 then
    MemoryShuffle.unit (samM program F0 FH).Θ ((honestMemW program F0 FH i).signs ⟨n, h⟩) else 0
  origin := fun n => if h : n < 39 then
    (samM program F0 FH).originOf ((honestMemW program F0 FH i).read ⟨n, h⟩).origin else 0
}

variable (i : MLDSA44.HonestInput)

/-- **The checked `selected` role reads the existing honest selection value.** -/
theorem selection_role_selected {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.selectJ = some (.selection, SelectionSlot.selected)) (j : Nat) :
    (honestSelectionInputs program F0 FH i).valuation (program := program) (I := interp) classifier
        N.selectJ j =
      hVal program F0 FH i N.selectJ j := by
  rw [SelectionSourceValues.valuation_of_lookup _ h]
  obtain ⟨-, -, -, -, -, -, -, -, -, -, hf, -⟩ := MldsaHSelHonest.sel_cells (program := program)
  have he := hVal_selectJ (program := program) (F0 := F0) (FH := FH) i N.selectJ rfl j
  have hc := congrArg (castElt (b := program.valueField N.selectJ)) he
  rw [castElt_castElt_of_eq hf] at hc
  exact hc.symm

/-- **The checked `threshold` role reads the existing honest selection value.** -/
theorem selection_role_threshold {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.selectThresholdWords = some (.selection, SelectionSlot.threshold)) (j :
        Nat) :
    (honestSelectionInputs program F0 FH i).valuation (program := program) (I := interp) classifier
        N.selectThresholdWords j =
      hVal program F0 FH i N.selectThresholdWords j := by
  rw [SelectionSourceValues.valuation_of_lookup _ h]
  obtain ⟨-, -, -, hf, -⟩ := MldsaHSelHonest.sel_cells (program := program)
  have he := hVal_selectThresholdWords (program := program) (F0 := F0) (FH := FH) i
      N.selectThresholdWords rfl j
  have hc := congrArg (castElt (b := program.valueField N.selectThresholdWords)) he
  rw [castElt_castElt_of_eq hf] at hc
  exact hc.symm

/-- **The checked `read_value` role reads the existing honest selection value.** -/
theorem selection_role_read_value {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.memReadValue = some (.selection, SelectionSlot.readValue)) (j : Nat) :
    (honestSelectionInputs program F0 FH i).valuation (program := program) (I := interp) classifier
        N.memReadValue j =
      hVal program F0 FH i N.memReadValue j := by
  rw [SelectionSourceValues.valuation_of_lookup _ h]
  have hv : (N.memReadValue : Nat) ∈ [(N.memReadValue : Nat), N.memReadOrigin, N.memCEnc,
      N.memFinalOrigin, N.memUnit, N.memOrigin] := by simp
  obtain ⟨-, hf⟩ := (MldsaHSelHonest.mem_cells (program := program)).left N.memReadValue hv
  have he := hVal_mem (program := program) (F0 := F0) (FH := FH) i N.memReadValue hv j
  rw [memF_read_value i j] at he
  have hc := congrArg (castElt (b := program.valueField N.memReadValue)) he
  rw [castElt_castElt_of_eq hf] at hc
  exact hc.symm

/-- **The checked `read_origin` role reads the existing honest selection value.** -/
theorem selection_role_read_origin {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.memReadOrigin = some (.selection, SelectionSlot.readOrigin)) (j : Nat)
        :
    (honestSelectionInputs program F0 FH i).valuation (program := program) (I := interp) classifier
        N.memReadOrigin j =
      hVal program F0 FH i N.memReadOrigin j := by
  rw [SelectionSourceValues.valuation_of_lookup _ h]
  have hv : (N.memReadOrigin : Nat) ∈ [(N.memReadValue : Nat), N.memReadOrigin, N.memCEnc,
      N.memFinalOrigin, N.memUnit, N.memOrigin] := by simp
  obtain ⟨-, hf⟩ := (MldsaHSelHonest.mem_cells (program := program)).left N.memReadOrigin hv
  have he := hVal_mem (program := program) (F0 := F0) (FH := FH) i N.memReadOrigin hv j
  rw [memF_read_origin i j] at he
  have hc := congrArg (castElt (b := program.valueField N.memReadOrigin)) he
  rw [castElt_castElt_of_eq hf] at hc
  exact hc.symm

/-- **The checked `encoded` role reads the existing honest selection value.** -/
theorem selection_role_encoded {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.memCEnc = some (.selection, SelectionSlot.encoded)) (j : Nat) :
    (honestSelectionInputs program F0 FH i).valuation (program := program) (I := interp) classifier
        N.memCEnc j =
      hVal program F0 FH i N.memCEnc j := by
  rw [SelectionSourceValues.valuation_of_lookup _ h]
  have hv : (N.memCEnc : Nat) ∈ [(N.memReadValue : Nat), N.memReadOrigin, N.memCEnc,
      N.memFinalOrigin, N.memUnit, N.memOrigin] := by simp
  obtain ⟨-, hf⟩ := (MldsaHSelHonest.mem_cells (program := program)).left N.memCEnc hv
  have he := hVal_mem (program := program) (F0 := F0) (FH := FH) i N.memCEnc hv j
  rw [memF_encoded i j] at he
  have hc := congrArg (castElt (b := program.valueField N.memCEnc)) he
  rw [castElt_castElt_of_eq hf] at hc
  exact hc.symm

/-- **The checked `final_origin` role reads the existing honest selection value.** -/
theorem selection_role_final_origin {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.memFinalOrigin = some (.selection, SelectionSlot.finalOrigin)) (j :
        Nat) :
    (honestSelectionInputs program F0 FH i).valuation (program := program) (I := interp) classifier
        N.memFinalOrigin j =
      hVal program F0 FH i N.memFinalOrigin j := by
  rw [SelectionSourceValues.valuation_of_lookup _ h]
  have hv : (N.memFinalOrigin : Nat) ∈ [(N.memReadValue : Nat), N.memReadOrigin, N.memCEnc,
      N.memFinalOrigin, N.memUnit, N.memOrigin] := by simp
  obtain ⟨-, hf⟩ := (MldsaHSelHonest.mem_cells (program := program)).left N.memFinalOrigin hv
  have he := hVal_mem (program := program) (F0 := F0) (FH := FH) i N.memFinalOrigin hv j
  rw [memF_final_origin i j] at he
  have hc := congrArg (castElt (b := program.valueField N.memFinalOrigin)) he
  rw [castElt_castElt_of_eq hf] at hc
  exact hc.symm

/-- **The checked `unit` role reads the existing honest selection value.** -/
theorem selection_role_unit {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.memUnit = some (.selection, SelectionSlot.unit)) (j : Nat) :
    (honestSelectionInputs program F0 FH i).valuation (program := program) (I := interp) classifier
        N.memUnit j =
      hVal program F0 FH i N.memUnit j := by
  rw [SelectionSourceValues.valuation_of_lookup _ h]
  have hv : (N.memUnit : Nat) ∈ [(N.memReadValue : Nat), N.memReadOrigin, N.memCEnc,
      N.memFinalOrigin, N.memUnit, N.memOrigin] := by simp
  obtain ⟨-, hf⟩ := (MldsaHSelHonest.mem_cells (program := program)).left N.memUnit hv
  have he := hVal_mem (program := program) (F0 := F0) (FH := FH) i N.memUnit hv j
  rw [memF_unit i j] at he
  have hc := congrArg (castElt (b := program.valueField N.memUnit)) he
  rw [castElt_castElt_of_eq hf] at hc
  exact hc.symm

/-- **The checked `origin` role reads the existing honest selection value.** -/
theorem selection_role_origin {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.memOrigin = some (.selection, SelectionSlot.origin)) (j : Nat) :
    (honestSelectionInputs program F0 FH i).valuation (program := program) (I := interp) classifier
        N.memOrigin j =
      hVal program F0 FH i N.memOrigin j := by
  rw [SelectionSourceValues.valuation_of_lookup _ h]
  have hv : (N.memOrigin : Nat) ∈ [(N.memReadValue : Nat), N.memReadOrigin, N.memCEnc,
      N.memFinalOrigin, N.memUnit, N.memOrigin] := by simp
  obtain ⟨-, hf⟩ := (MldsaHSelHonest.mem_cells (program := program)).left N.memOrigin hv
  have he := hVal_mem (program := program) (F0 := F0) (FH := FH) i N.memOrigin hv j
  rw [memF_origin i j] at he
  have hc := congrArg (castElt (b := program.valueField N.memOrigin)) he
  rw [castElt_castElt_of_eq hf] at hc
  exact hc.symm

end GordieHowe.MLDSA44
