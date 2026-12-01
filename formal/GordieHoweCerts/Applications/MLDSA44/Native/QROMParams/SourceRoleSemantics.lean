-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Native.QROMParams.Facts
public import GordieHowe.Applications.MLDSA44.Native.SourceValues
public import GordieHoweCerts.Applications.MLDSA44.Native.AlgebraSourceRoles
public import GordieHoweCerts.Applications.MLDSA44.Honest.HashRoleSemantics
public import GordieHoweCerts.Applications.MLDSA44.Honest.SelectionRoleSemantics
public import GordieHoweCerts.Generated.MLDSA44.Native.QROMParams.SourceRoleFacts

public section

/-! Checked role placement and coverage are transported to the unchanged honest witness values.
Only source coordinates required by execution are compared; generated digits remain completion data. -/

open GordieHowe RealizedProgram GordieHowe.Keccak GordieHowe.KeccakTrace
namespace GordieHowe.MLDSA44.Native.QROMParams.SourceRoleSemantics

open Generated.MLDSA44.Native.QROMParams.Names
open _root_.GordieHowe.Generated.MLDSA44.Native.QROMParams.Program (program)
open _root_.GordieHowe.Generated.MLDSA44.Native.QROMParams.SourceRoles (classifier)
variable {F0 FH : FieldInterp} [QField F0] [HField FH]
  [MldsaHConsts program FH] [MldsaHNativeData FH] [MldsaHNodes FH]
  [MldsaNativeHonest program F0 FH]
set_option hygiene false in
local notation "interp" => mldsaInterpOf F0 FH
variable (i : MLDSA44.HonestInput)

theorem h_exec {v : Nat} (hp : program.privCellB v = true)
    (hf : program.valueField v = 1) (j : Nat) :
    hVal program F0 FH i v j = program.execOf interp (honestVal program F0 FH i) v j := by
  rw [execOf_of_priv _ (kind_of_privCellB hp), honestVal_of_field i hf]

theorem hash_exec {v : Nat} (hp : program.privCellB v = true)
    (hf : program.valueField v = 1) (hv : IsHashValue (program := program) v) (j : Nat) :
    hashVal (program := program) (F0 := F0) (FH := FH) i.y v j =
      program.execOf interp (honestVal program F0 FH i) v j := by
  rw [← hVal_hash i v hv]
  exact h_exec i hp hf j

theorem role_words (p : Fin 10) (t : Fin 24)
    (h : classifier.lookup (names.wordsVal p t) = some (.hashWord, ((MldsaNRoleSlots.hashRoundSlots
        program).get p t : Nat))) (j : Nat) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier (names.wordsVal p t) j =
      program.execOf interp (honestVal program F0 FH i) (names.wordsVal p t) j := by
  rw [sourceVal_hashWord _ _ _ h, hash_role_words i.y p t h]
  have hc := MldsaHHonest.words_checks (program := program) p t
  apply hash_exec i hc.2.1 hc.2.2.2.1
  exact Or.inr (Or.inr (Or.inr (Or.inr
      (by rw [(MldsaHHonest.wordsOwner_checks (program := program)).1 p t]; rfl))))

theorem role_hash_buffer
    (h : classifier.lookup names.msg = some (.hashBit, HashSlot.buffer)) (j : Nat) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.msg j =
      program.execOf interp (honestVal program F0 FH i) names.msg j := by
  obtain ⟨hp, hf, -, -⟩ := MldsaHHonest.msg_cells (program := program)
  rw [sourceVal_hashBit _ _ _ h, hash_role_buffer i.y h]
  exact hash_exec i hp hf (Or.inl rfl) j

theorem role_hash_flags
    (h : classifier.lookup names.msgInMessage = some (.hashBit, HashSlot.flags)) (j : Nat) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.msgInMessage j =
      program.execOf interp (honestVal program F0 FH i) names.msgInMessage j := by
  obtain ⟨-, -, hp, hf⟩ := MldsaHHonest.msg_cells (program := program)
  rw [sourceVal_hashBit _ _ _ h, hash_role_flags i.y h]
  exact hash_exec i hp hf (Or.inr (Or.inl rfl)) j

theorem role_hash_w1
    (h : classifier.lookup names.w1Words = some (.hashWord, HashSlot.w1)) (j : Nat) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.w1Words j =
      program.execOf interp (honestVal program F0 FH i) names.w1Words j := by
  obtain ⟨-, hp, -, hf, -⟩ := MldsaHHonest.w1_view (program := program)
  rw [sourceVal_hashWord _ _ _ h, hash_role_w1 i.y h]
  exact hash_exec i hp hf (Or.inr (Or.inr (Or.inl rfl))) j

theorem role_hash_mu
    (h : classifier.lookup names.muOutWords = some (.hashWord, HashSlot.mu)) (j : Nat) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.muOutWords j =
      program.execOf interp (honestVal program F0 FH i) names.muOutWords j := by
  obtain ⟨-, hp, -, hf, -⟩ := MldsaHHonest.muOut_view (program := program)
  rw [sourceVal_hashWord _ _ _ h, hash_role_mu i.y h]
  exact hash_exec i hp hf (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) j

theorem role_selection_selected
    (h : classifier.lookup names.selectJ = some (.selection, SelectionSlot.selected)) (j : Nat) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.selectJ j =
      program.execOf interp (honestVal program F0 FH i) names.selectJ j := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hp, hf, -⟩ := MldsaHSelHonest.sel_cells (program := program)
  rw [sourceVal_selection _ _ _ h, selection_role_selected i h]
  exact h_exec i hp hf j

theorem role_selection_threshold
    (h : classifier.lookup names.selectThresholdWords = some (.selection, SelectionSlot.threshold))
        (j : Nat) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.selectThresholdWords j =
      program.execOf interp (honestVal program F0 FH i) names.selectThresholdWords j := by
  obtain ⟨-, hp, -, hf, -⟩ := MldsaHSelHonest.sel_cells (program := program)
  rw [sourceVal_selection _ _ _ h, selection_role_threshold i h]
  exact h_exec i hp hf j

theorem role_selection_read_value
    (h : classifier.lookup names.memReadValue = some (.selection, SelectionSlot.readValue)) (j :
        Nat) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.memReadValue j =
      program.execOf interp (honestVal program F0 FH i) names.memReadValue j := by
  obtain ⟨hc, -⟩ := MldsaHSelHonest.mem_cells (program := program)
  obtain ⟨hp, hf⟩ := hc names.memReadValue (by simp)
  rw [sourceVal_selection _ _ _ h, selection_role_read_value i h]
  exact h_exec i hp hf j

theorem role_selection_read_origin
    (h : classifier.lookup names.memReadOrigin = some (.selection, SelectionSlot.readOrigin)) (j :
        Nat) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.memReadOrigin j =
      program.execOf interp (honestVal program F0 FH i) names.memReadOrigin j := by
  obtain ⟨hc, -⟩ := MldsaHSelHonest.mem_cells (program := program)
  obtain ⟨hp, hf⟩ := hc names.memReadOrigin (by simp)
  rw [sourceVal_selection _ _ _ h, selection_role_read_origin i h]
  exact h_exec i hp hf j

theorem role_selection_encoded
    (h : classifier.lookup names.memCEnc = some (.selection, SelectionSlot.encoded)) (j : Nat) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.memCEnc j =
      program.execOf interp (honestVal program F0 FH i) names.memCEnc j := by
  obtain ⟨hc, -⟩ := MldsaHSelHonest.mem_cells (program := program)
  obtain ⟨hp, hf⟩ := hc names.memCEnc (by simp)
  rw [sourceVal_selection _ _ _ h, selection_role_encoded i h]
  exact h_exec i hp hf j

theorem role_selection_final_origin
    (h : classifier.lookup names.memFinalOrigin = some (.selection, SelectionSlot.finalOrigin)) (j :
        Nat) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.memFinalOrigin j =
      program.execOf interp (honestVal program F0 FH i) names.memFinalOrigin j := by
  obtain ⟨hc, -⟩ := MldsaHSelHonest.mem_cells (program := program)
  obtain ⟨hp, hf⟩ := hc names.memFinalOrigin (by simp)
  rw [sourceVal_selection _ _ _ h, selection_role_final_origin i h]
  exact h_exec i hp hf j

theorem role_selection_unit
    (h : classifier.lookup names.memUnit = some (.selection, SelectionSlot.unit)) (j : Nat) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.memUnit j =
      program.execOf interp (honestVal program F0 FH i) names.memUnit j := by
  obtain ⟨hc, -⟩ := MldsaHSelHonest.mem_cells (program := program)
  obtain ⟨hp, hf⟩ := hc names.memUnit (by simp)
  rw [sourceVal_selection _ _ _ h, selection_role_unit i h]
  exact h_exec i hp hf j

theorem role_selection_origin
    (h : classifier.lookup names.memOrigin = some (.selection, SelectionSlot.origin)) (j : Nat) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.memOrigin j =
      program.execOf interp (honestVal program F0 FH i) names.memOrigin j := by
  obtain ⟨hc, -⟩ := MldsaHSelHonest.mem_cells (program := program)
  obtain ⟨hp, hf⟩ := hc names.memOrigin (by simp)
  rw [sourceVal_selection _ _ _ h, selection_role_origin i h]
  exact h_exec i hp hf j

theorem role_a_z
    (h : classifier.lookup names.z = some (.aWitness, AlgebraSlot.z)) {j : Nat} (hj : j < 1024) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.z j =
      program.execOf interp (honestVal program F0 FH i) names.z j := by
  rw [sourceVal_algebra _ _ _ h]
  exact native_role_z i h hj

theorem role_a_hint
    (h : classifier.lookup names.h = some (.aWitness, AlgebraSlot.hint)) {j : Nat} (hj : j < 1024) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.h j =
      program.execOf interp (honestVal program F0 FH i) names.h j := by
  rw [sourceVal_algebra _ _ _ h]
  exact native_role_hint i h hj

theorem role_a_challenge
    (h : classifier.lookup names.challengeC = some (.aWitness, AlgebraSlot.challenge)) {j : Nat} (hj
        : j < 512) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.challengeC j =
      program.execOf interp (honestVal program F0 FH i) names.challengeC j := by
  rw [sourceVal_algebra _ _ _ h]
  exact native_role_challenge i h hj

theorem role_a_w
    (h : classifier.lookup names.signatureW = some (.aWitness, AlgebraSlot.w)) {j : Nat} (hj : j <
        1024) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.signatureW j =
      program.execOf interp (honestVal program F0 FH i) names.signatureW j := by
  rw [sourceVal_algebra _ _ _ h]
  exact native_role_w i h hj

theorem role_a_w1
    (h : classifier.lookup names.hintW1 = some (.aWitness, AlgebraSlot.w1)) {j : Nat} (hj : j <
        6144) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.hintW1 j =
      program.execOf interp (honestVal program F0 FH i) names.hintW1 j := by
  rw [sourceVal_algebra _ _ _ h]
  exact native_role_w1 i h hj

theorem role_a_nonpositive
    (h : classifier.lookup names.hintNonpositive = some (.aWitness, AlgebraSlot.nonpositive)) {j :
        Nat} (hj : j < 1024) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.hintNonpositive j =
      program.execOf interp (honestVal program F0 FH i) names.hintNonpositive j := by
  rw [sourceVal_algebra _ _ _ h]
  exact native_role_nonpositive i h hj

theorem role_a_offset
    (h : classifier.lookup names.hintOffset = some (.aWitness, AlgebraSlot.offset)) {j : Nat} (hj :
        j < 1024) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.hintOffset j =
      program.execOf interp (honestVal program F0 FH i) names.hintOffset j := by
  rw [sourceVal_algebra _ _ _ h]
  exact native_role_offset i h hj

theorem role_a_slack
    (h : classifier.lookup names.hintSlack = some (.aWitness, AlgebraSlot.slack)) {j : Nat} (hj : j
        < 1024) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier names.hintSlack j =
      program.execOf interp (honestVal program F0 FH i) names.hintSlack j := by
  rw [sourceVal_algebra _ _ _ h]
  exact native_role_slack i h hj


/-- Finite semantic cases of the checked source-role metadata. -/
@[expose] def roleCase (r : SourceRoleEntry) : Prop :=
  r.value = names.keyAHat ∨
  r.value = names.keyT1 ∨
  r.value = names.tr ∨
  (r.value = names.z ∧ r.role = .aWitness ∧ r.slot = AlgebraSlot.z) ∨
  (r.value = names.h ∧ r.role = .aWitness ∧ r.slot = AlgebraSlot.hint) ∨
  (r.value = names.challengeC ∧ r.role = .aWitness ∧ r.slot = AlgebraSlot.challenge) ∨
  (r.value = names.signatureW ∧ r.role = .aWitness ∧ r.slot = AlgebraSlot.w) ∨
  (r.value = names.hintW1 ∧ r.role = .aWitness ∧ r.slot = AlgebraSlot.w1) ∨
  (r.value = names.hintNonpositive ∧ r.role = .aWitness ∧ r.slot = AlgebraSlot.nonpositive) ∨
  (r.value = names.hintOffset ∧ r.role = .aWitness ∧ r.slot = AlgebraSlot.offset) ∨
  (r.value = names.hintSlack ∧ r.role = .aWitness ∧ r.slot = AlgebraSlot.slack) ∨
  (r.value = names.msg ∧ r.role = .hashBit ∧ r.slot = HashSlot.buffer) ∨
  (r.value = names.msgInMessage ∧ r.role = .hashBit ∧ r.slot = HashSlot.flags) ∨
  (r.value = names.w1Words ∧ r.role = .hashWord ∧ r.slot = HashSlot.w1) ∨
  (r.value = names.muOutWords ∧ r.role = .hashWord ∧ r.slot = HashSlot.mu) ∨
  (r.value = names.selectJ ∧ r.role = .selection ∧ r.slot = SelectionSlot.selected) ∨
  (r.value = names.selectThresholdWords ∧ r.role = .selection ∧ r.slot = SelectionSlot.threshold) ∨
  (r.value = names.memReadValue ∧ r.role = .selection ∧ r.slot = SelectionSlot.readValue) ∨
  (r.value = names.memReadOrigin ∧ r.role = .selection ∧ r.slot = SelectionSlot.readOrigin) ∨
  (r.value = names.memCEnc ∧ r.role = .selection ∧ r.slot = SelectionSlot.encoded) ∨
  (r.value = names.memFinalOrigin ∧ r.role = .selection ∧ r.slot = SelectionSlot.finalOrigin) ∨
  (r.value = names.memUnit ∧ r.role = .selection ∧ r.slot = SelectionSlot.unit) ∨
  (r.value = names.memOrigin ∧ r.role = .selection ∧ r.slot = SelectionSlot.origin) ∨
  (match (MldsaNRoleSlots.hashRoundSlots program).owner? r.slot with
    | some (p, t) => if h : p < 10 ∧ t < 24 then
        r.value = names.wordsVal ⟨p, h.1⟩ ⟨t, h.2⟩ ∧ r.role = .hashWord else False
    | none => False)
instance (r : SourceRoleEntry) : Decidable (roleCase r) := by
  unfold roleCase
  split
  all_goals (try split)
  all_goals
    repeat first | apply instDecidableOr | apply instDecidableAnd | infer_instance

theorem role_cases {r : SourceRoleEntry}
    (hm : r ∈ Generated.MLDSA44.Native.QROMParams.SourceRoles.roles) : roleCase r := by
  have h : Generated.MLDSA44.Native.QROMParams.SourceRoles.roles.all
      (fun r => decide (roleCase r)) = true := by
    rw [Generated.MLDSA44.Native.QROMParams.SourceRoles.roles_eq]
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r hm)

/-- Every executable source coordinate agrees with the existing honest specification. -/
theorem role_source_coordinates {v j : Nat}
    (hs : program.IsSourceValue v) (hc : program.ExecCoord v j)
    (hpad : ∀ u < program.values.length, program.IsSourceValue u →
      (program.value u).kind.isPadCopy = false) :
    sourceVal (program := program) (honestAlgebraInputs F0 i) (honestHashInputs program FH i.y)
      (honestSelectionInputs program F0 FH i) classifier v j =
      program.execOf interp (honestVal program F0 FH i) v j := by
  have hk := hc.source_kind hs hpad
  obtain ⟨r, hr⟩ := Generated.MLDSA44.Native.QROMParams.SourceRoleFacts.rolesOk.exec_covered hc hs hpad
  obtain ⟨hm, hv⟩ := sourceRoleTable_mem hr
  have hl := Generated.MLDSA44.Native.QROMParams.SourceRoleFacts.rolesOk.lookup_of_mem hm
  rw [← Generated.MLDSA44.Native.QROMParams.SourceRoles.classifier_eq] at hl
  subst v
  have hm := role_cases hm
  rw [roleCase] at hm
  rcases hm with hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm | hm
  · rw [hm, (MldsaNativeHonest.keyKinds (program := program)).1] at hk
    simp only [Kind.isBound, Bool.false_eq_true, reduceCtorEq, or_self] at hk
    exact False.elim hk.2.2
  · rw [hm, (MldsaNativeHonest.keyKinds (program := program)).2] at hk
    simp only [Kind.isBound, Bool.false_eq_true, reduceCtorEq, or_self] at hk
    exact False.elim hk.2.2
  · rw [hm, MldsaHBaseMu.trKind (program := program)] at hk
    simp only [Kind.isBound, Bool.false_eq_true, reduceCtorEq, or_self] at hk
    exact False.elim hk.2.2
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl hk ⊢
    exact role_a_z i hl (lt_of_lt_of_eq hk.2.1 (lensA (program := program)).1)
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl hk ⊢
    exact role_a_hint i hl (lt_of_lt_of_eq hk.2.1 (lensA (program := program)).2.1)
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl hk ⊢
    exact role_a_challenge i hl (lt_of_lt_of_eq hk.2.1 (lensA (program := program)).2.2.1)
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl hk ⊢
    exact role_a_w i hl (lt_of_lt_of_eq hk.2.1 (lensA (program := program)).2.2.2.1)
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl hk ⊢
    exact role_a_w1 i hl (lt_of_lt_of_eq hk.2.1 (lensA (program := program)).2.2.2.2.1)
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl hk ⊢
    exact role_a_nonpositive i hl (lt_of_lt_of_eq hk.2.1 (lensA (program := program)).2.2.2.2.2.1)
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl hk ⊢
    exact role_a_offset i hl (lt_of_lt_of_eq hk.2.1 (lensA (program := program)).2.2.2.2.2.2.1)
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl hk ⊢
    exact role_a_slack i hl (lt_of_lt_of_eq hk.2.1 (lensA (program := program)).2.2.2.2.2.2.2.1)
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl ⊢
    exact role_hash_buffer i hl j
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl ⊢
    exact role_hash_flags i hl j
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl ⊢
    exact role_hash_w1 i hl j
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl ⊢
    exact role_hash_mu i hl j
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl ⊢
    exact role_selection_selected i hl j
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl ⊢
    exact role_selection_threshold i hl j
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl ⊢
    exact role_selection_read_value i hl j
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl ⊢
    exact role_selection_read_origin i hl j
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl ⊢
    exact role_selection_encoded i hl j
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl ⊢
    exact role_selection_final_origin i hl j
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl ⊢
    exact role_selection_unit i hl j
  · obtain ⟨hrv, hrr, hrs⟩ := hm
    rw [hrr, hrs] at hl
    rw [hrv] at hl ⊢
    exact role_selection_origin i hl j
  · split at hm
    · rename_i p t hown
      split_ifs at hm with hpt
      obtain ⟨hrv, hrr⟩ := hm
      rw [hrr, ← IdGrid.get_of_owner? hown] at hl
      rw [hrv] at hl ⊢
      exact role_words i ⟨p, hpt.1⟩ ⟨t, hpt.2⟩ hl j
    · exact hm.elim



end GordieHowe.MLDSA44.Native.QROMParams.SourceRoleSemantics
