-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.MLDSA44.Ring.SourceValues
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.RoleSemantics
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.HonestFull
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.HonestRelation

public section

/-!
# Source roles of an ML-DSA-44 ring carrier

The classes of the committed source values (`MldsaCarrierExec.cell_classes`) and the witness
meaning of each source role, checked on the finite source-role rows. A row's renamed value is found
by the renamings' inverse tables (`hOf`, `aOf`), read through `MldsaCarrierHonest.hOf_val` and
`MldsaCarrierHonest.aOf_val`.
-/

namespace GordieHowe.MLDSA44.Ring.Carrier

set_option hygiene false in
local notation "σH" => CarrierHEmbed.σ program

set_option hygiene false in
local notation "hV" => CarrierHEmbed.V program

set_option hygiene false in
local notation "σA" => CarrierAEmbed.σ program

set_option hygiene false in
local notation "aV" => CarrierAEmbed.V program

set_option hygiene false in
local notation "predMapA" => CarrierAEmbed.pred program

set_option hygiene false in
local notation "NN" => CarrierHEmbed.natNames (program := program)

set_option hygiene false in
local notation "EN" => CarrierAEmbed.emuNames (program := program)

open RealizedProgram GordieHowe.Keccak GordieHowe.KeccakTrace
open GordieHowe.MLDSA44.Ring.Native (natGF16B wordsB coreHashB_of_wordsB exists_words_of_wordsB
    ne_w1_mu_of_owner?
  memberRoleB castElt_castElt_left MldsaRingStmt muBitNat offN slN jFR lowFR memFR hValCore
  hashValCore)
open MLDSA44.Emulated (aValues MldsaEAlgebra MldsaEmulatedHonest)

/-- **The inverse of the renaming of domain `H`** on its held values, from the table (`hOf`); `v`
itself where none is. -/
@[expose] def invHOf (program : RealizedProgram) [CarrierHEmbed program] (v : ℕ) : ℕ :=
  (hOf program v).getD v

/-- **The inverse of the renaming of domain `A`** on its held values, from the table (`aOf`). -/
@[expose] def invAOf (program : RealizedProgram) [CarrierAEmbed program] (v : ℕ) : ℕ :=
  (aOf program v).getD v

/-- **Whether a native value is held**, by the table: the table gives it back at its image. -/
@[expose] def heldHB (program : RealizedProgram) [CarrierHEmbed program] (u : ℕ) : Bool :=
  hOf program ((σH).val u) == some u

/-- **Whether an emulated value is held**, by the table. -/
@[expose] def heldAB (program : RealizedProgram) [CarrierAEmbed program] (u : ℕ) : Bool :=
  aOf program ((σA).val u) == some u

theorem mem_of_heldHB {program : RealizedProgram} [RN : MldsaRingCNames program]
    [CarrierHEmbed program] {u : ℕ}
    (h : heldHB program u = true) : u ∈ hV :=
  (hOf_spec (beq_iff_eq.mp h)).1

theorem mem_of_heldAB {program : RealizedProgram} [CarrierAEmbed program] {u : ℕ}
    (h : heldAB program u = true) : u ∈ aV :=
  (aOf_spec (beq_iff_eq.mp h)).1

/-- **One source-role row's class** at the native and emulated names `N`, `E`, the renamings
`valH`, `valA` with inverses `invH`, `invA` on the values `heldH`, `heldA` accept: a value in
`skip`, a member value or the high halves of field `0`, or a renamed native or emulated value of the
honest values' classes. -/
@[expose] def rowB {prog emulated : RealizedProgram} (N : MldsaNNames prog)
    (R : MldsaNRoleSlots prog) (E : MLDSA44.Emulated.MldsaENames emulated) (valH valA invH invA : ℕ
        → ℕ)
    (heldH heldA : ℕ → Bool) (skip members : List ℕ) (r : SourceRoleEntry) : Bool :=
  skip.contains r.value ||
  (members.contains r.value && r.field == 0 &&
    r.node.map (·.name) == some "GF(p^1)") ||
  (heldH (invH r.value) && valH (invH r.value) == r.value &&
    (((invH r.value == (N.w1Words : ℕ) || invH r.value == (N.muOutWords : ℕ) ||
        wordsB N R r.slot (invH r.value) ||
        ([N.selectThresholdWords, N.memReadValue, N.memCEnc, N.memFinalOrigin, N.memUnit,
          N.memOrigin].map RealizedProgram.Id.val).contains (invH r.value)) && r.field == 1 &&
        r.node.map (·.name) == some "GF(2^16)") ||
      (([N.selectJ, N.memReadOrigin].map RealizedProgram.Id.val).contains (invH r.value) &&
        r.field == 1 && r.node.map (·.name) == some "bit"))) ||
  (heldA (invA r.value) && valA (invA r.value) == r.value &&
    (E.aFixedCells.map RealizedProgram.Id.val).contains (invA r.value) && r.field == 0 &&
    r.node.map (·.name) == some "GF(p^1)")

/-- **The role of a held value**: an algebra slot of an emulated value, or a hash or selection slot
of a native value. -/
@[expose] def heldHRoleB {prog : RealizedProgram} (N : MldsaNNames prog)
    (R : MldsaNRoleSlots prog) (role : SourceRole) (slot u : ℕ) : Bool :=
  match role with
  | .hashWord =>
    (u == (N.w1Words : ℕ) && slot == HashSlot.w1) || (u == (N.muOutWords : ℕ) && slot ==
        HashSlot.mu) ||
      wordsB N R slot u
  | .selection =>
    (u == (N.selectJ : ℕ) && slot == SelectionSlot.selected) || (u == (N.selectThresholdWords : ℕ)
        && slot == SelectionSlot.threshold) ||
    (u == (N.memReadValue : ℕ) && slot == SelectionSlot.readValue) || (u == (N.memReadOrigin : ℕ) &&
        slot == SelectionSlot.readOrigin) ||
    (u == (N.memCEnc : ℕ) && slot == SelectionSlot.encoded) || (u == (N.memFinalOrigin : ℕ) && slot
        == SelectionSlot.finalOrigin) ||
    (u == (N.memUnit : ℕ) && slot == SelectionSlot.unit) || (u == (N.memOrigin : ℕ) && slot ==
        SelectionSlot.origin)
  | _ => false

/-- The algebra slots of the emulated values. -/
@[expose] def heldARoleB {emulated : RealizedProgram} (E : MLDSA44.Emulated.MldsaENames emulated)
    (role : SourceRole) (slot u : ℕ) : Bool :=
  match role with
  | .aWitness =>
    (u == (E.z : ℕ) && slot == AlgebraSlot.z) || (u == (E.h : ℕ) && slot == AlgebraSlot.hint) ||
    (u == (E.challengeC : ℕ) && slot == AlgebraSlot.challenge) || (u == (E.signatureW : ℕ) && slot
        == AlgebraSlot.w) ||
    (u == (E.hintW1 : ℕ) && slot == AlgebraSlot.w1) || (u == (E.hintNonpositive : ℕ) && slot ==
        AlgebraSlot.nonpositive) ||
    (u == (E.hintOffset : ℕ) && slot == AlgebraSlot.offset) || (u == (E.hintSlack : ℕ) && slot ==
        AlgebraSlot.slack)
  | _ => false

/-- **One source-role row's meaning** at the renamings and inverses of `rowB`: a value that is not
executed (`skip`), a member's value, the quotient, the high halves, or a renamed native or emulated
value. -/
@[expose] def roleRowB {prog emulated : RealizedProgram} (N : MldsaNNames prog)
    (R : MldsaNRoleSlots prog) (E : MLDSA44.Emulated.MldsaENames emulated) (valH valA invH invA : ℕ
        → ℕ)
    (heldH heldA : ℕ → Bool) (skip : List ℕ) (vA vT vMu vI vRQ vQ : ℕ) (r : SourceRoleEntry) :
    Bool :=
  skip.contains r.value || memberRoleB vA vT vMu vI r ||
  (r.value == vRQ && (match r.role with | .carry => r.slot == 0 | _ => false)) ||
  (r.value == vQ && (match r.role with | .aWitness => r.slot == 8 | _ => false)) ||
  (heldH (invH r.value) && valH (invH r.value) == r.value &&
    heldHRoleB N R r.role r.slot (invH r.value)) ||
  (heldA (invA r.value) && valA (invA r.value) == r.value &&
    heldARoleB E r.role r.slot (invA r.value))

variable {msgLen : ℕ} {program : RealizedProgram} [RN : MldsaRingCNames program]
  [CarrierHEmbed program] [CarrierAEmbed program]
  [MldsaEAlgebra (CarrierAEmbed.emu program)] [MldsaCarrierHonest program]
  {F0 FH : FieldInterp} [HField FH]

set_option hygiene false in
local notation "interp" => mldsaInterpOf F0 FH
set_option hygiene false in
local notation "nat" => CarrierHEmbed.nat program
set_option hygiene false in
local notation "emu" => CarrierAEmbed.emu program
set_option hygiene false in
local notation "L" => MldsaEAlgebra.layout (CarrierAEmbed.emu program)

/-- **The committed source values' classes from the checked role rows.** `skip` lists source values
that are not committed; the rows' classes then give `MldsaCarrierExec.cell_classes`. -/
theorem cell_classes_of_rows [MldsaHHonest (CarrierHEmbed.nat program)] {rs : List SourceRoleEntry}
    (hrs : SourceRolesOk program rs)
    {valH valA invH invA : ℕ → ℕ} {heldH heldA : ℕ → Bool} {skip : List ℕ}
    (hrows : rs.all (rowB (NN) (CarrierHEmbed.natRoleSlots (program := program)) (EN) valH valA invH
        invA heldH heldA skip [(RN.memberAHat : ℕ), RN.memberT1, RN.memberMu, RN.memberSelectIndex,
          RN.signatureQ]) = true)
    (hσH : (σH).val = valH) (hσA : (σA).val = valA) (hheldH : ∀ u, heldH u = true → u ∈ hV)
    (hheldA : ∀ u, heldA u = true → u ∈ aV)
    (hskip : ∀ v ∈ skip, (program.value v).kind ≠ .priv) :
    (List.range program.values.length).all (fun v =>
      !program.privCellB v || !decide (program.IsSourceValue v) ||
        (([(RN.memberAHat : ℕ), RN.memberT1, RN.memberMu, RN.memberSelectIndex, RN.signatureQ] ++
          (quotDigits program).ids).contains v &&
          program.valueField v == 0 && (program.value v).node.map (·.name) == some "GF(p^1)") ||
        (match hOf program v with
          | some u => (natGF16B (NN) u && program.valueField v == 1 &&
              (program.value v).node.map (·.name) == some "GF(2^16)") ||
            (([(NN).selectJ, (NN).memReadOrigin].map RealizedProgram.Id.val).contains u &&
              program.valueField v == 1 &&
              (program.value v).node.map (·.name) == some "bit")
          | none => match aOf program v with
            | some u => (aValues (CarrierAEmbed.emu program) (MldsaEAlgebra.layout
                (CarrierAEmbed.emu program))).contains u &&
              program.valueField v == 0 && (program.value v).node.map (·.name) == some "GF(p^1)"
            | none => false)) = true := by
  apply List.all_eq_true.mpr
  intro v hv
  by_cases hp : program.privCellB v = true
  swap
  · simp only [Bool.eq_false_iff.mpr hp, Bool.not_false, Bool.true_or]
  by_cases hs : program.IsSourceValue v
  swap
  · simp only [hs, decide_false, Bool.not_false, Bool.or_true, Bool.true_or]
  have hk := kind_of_privCellB hp
  have hn : (program.value v).needsSourceRole = true := by
    simp only [Value.needsSourceRole, show (program.value v).role = .source from hs,
      decide_true, hk, Bool.true_and]
  obtain ⟨r, hr⟩ := hrs.covered v (List.mem_range.mp hv) hn
  obtain ⟨hm, rfl⟩ := sourceRoleTable_mem hr
  obtain ⟨-, -, hf, hnode⟩ := hrs.entries r hm
  have hrow := List.all_eq_true.mp hrows r hm
  simp only [rowB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
  simp only [hp, decide_true, hs, Bool.not_true, Bool.false_or]
  rw [hf, hnode]
  rcases hrow with ((hx | ⟨⟨hx, hf0⟩, hn0⟩) | ⟨⟨hu, huv⟩, hc⟩) | ⟨⟨⟨⟨hu, huv⟩, hc⟩, hf0⟩, hn0⟩
  · exact absurd hk (hskip _ (List.contains_iff_mem.mp hx))
  · simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]
    exact Or.inl ⟨⟨List.mem_append_left _ (List.contains_iff_mem.mp hx), hf0⟩, hn0⟩
  · have hh : hOf program r.value = some (invH r.value) := by
      have h := MldsaCarrierHonest.hOf_val _ (hheldH _ hu)
      rwa [show (σH).val (invH r.value) = r.value by rw [hσH]; exact huv] at h
    rw [hh]
    simp only [natGF16B, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
    refine Or.inr ?_
    rcases hc with ⟨⟨hg, hf1⟩, hn1⟩ | hb
    · refine Or.inl ⟨⟨?_, hf1⟩, hn1⟩
      rcases hg with ((h | h) | h) | h
      · exact Or.inl (by simp [Native.coreHashB, h])
      · exact Or.inl (by simp [Native.coreHashB, h])
      · exact Or.inl (coreHashB_of_wordsB h)
      · exact Or.inr h
    · exact Or.inr hb
  · have hnH : hOf program r.value = none := by
      have h := MldsaCarrierHonest.hOf_valA _ (hheldA _ hu)
      rwa [show (σA).val (invA r.value) = r.value by rw [hσA]; exact huv] at h
    have hA : aOf program r.value = some (invA r.value) := by
      have h := MldsaCarrierHonest.aOf_val _ (hheldA _ hu)
      rwa [show (σA).val (invA r.value) = r.value by rw [hσA]; exact huv] at h
    rw [hnH, hA]
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem]
    exact Or.inr ⟨⟨MLDSA44.Emulated.fixed_mem_aValues (List.contains_iff_mem.mp hc), hf0⟩, hn0⟩

/-! ## The role rows' witness meanings -/

section Meanings

variable (y : RingIn msgLen)

variable (F0 FH) in
/-- **The selected member's inputs**: the spectra of its key, `μ`'s bits, the index bits, the
signature relation's quotient and the rows' high halves (`qHonC`). -/
@[expose] noncomputable def memberInputs : MemberSourceValues (interp 0).K where
  aHat j := if j < 4096 then specE y (interp 0).K j else 0
  t1 j := if j < 1024 then specE y (interp 0).K (4096 + j) else 0
  mu j := ((muBitNat y.mu j : ℕ) : (interp 0).K)
  index j := ((y.w.idx / 2 ^ j % 2 : ℕ) : (interp 0).K)
  quotient j := ((quotN y j : ℕ) : (interp 0).K)
  high j := if h : j < 1020 then qHonC y (interp 0).K ⟨j / 255, by omega⟩ (j % 255) else 0

variable (program F0 FH) in
/-- **The algebra witness**: `z`, `w′`, the hint's offset and slack as numbers, the rest committed. -/
@[expose] noncomputable def algebraInputs : AlgebraSourceValues (interp 0).K where
  z j := if h : j < 1024 then
    ((MLDSA44.NativeAlgebraCircuit.flat (MLDSA44.NativeAlgebraCircuit.Honest.zCentered y.z)
      (MLDSA44.Emulated.fmz j h) : ℤ) : (interp 0).K) else 0
  hint := aValE emu y (interp 0).K L (EN).h
  challenge := aValE emu y (interp 0).K L (EN).challengeC
  w j := if h : j < 1024 then ((wNR y (MLDSA44.Emulated.fm j h) : ℕ) : (interp 0).K) else 0
  w1 := aValE emu y (interp 0).K L (EN).hintW1
  nonpositive := aValE emu y (interp 0).K L (EN).hintNonpositive
  offset j := if h : j < 1024 then ((offN y (MLDSA44.Emulated.fm j h) : ℕ) : (interp 0).K) else 0
  slack j := if h : j < 1024 then ((slN y (MLDSA44.Emulated.fm j h) : ℕ) : (interp 0).K) else 0

variable [MldsaHHonest nat] [MldsaHShuffle nat] [MldsaHSelHonest nat] [MldsaHConsts nat FH]

variable (program F0 FH) in
/-- **SampleInBall's witness.** -/
@[expose] def selectionInputs : SelectionSourceValues (interp 1).K where
  selected := jFR (K := FH.K) y
  threshold := packWord (FH := FH) (lowFR (K := FH.K) y)
  readValue := memFR nat F0 FH y (NN).memReadValue
  readOrigin := memFR nat F0 FH y (NN).memReadOrigin
  encoded := memFR nat F0 FH y (NN).memCEnc
  finalOrigin := memFR nat F0 FH y (NN).memFinalOrigin
  unit := memFR nat F0 FH y (NN).memUnit
  origin := memFR nat F0 FH y (NN).memOrigin

variable (program F0 FH) in
/-- **The source valuation** of a ring input through a captured role classifier. -/
@[expose] noncomputable def roleVal (classifier : SourceRoleClassifier) : program.Valuation interp :=
  Ring.sourceVal (program := program) (memberInputs F0 FH y) (algebraInputs program F0 FH y)
    (Native.hashInputs F0 FH y (MldsaNRoleSlots.hashRoundSlots nat)) (selectionInputs program F0 FH
        y) classifier

/-- A renamed native committed value executes as its core honest value. -/
theorem exec_heldH {u : ℕ} (hu : u ∈ hV) (hk : ((nat).value u).kind = .priv) (j : ℕ) :
    program.execOf interp (honestVal program F0 FH y) ((σH).val u) j =
      castElt (hValCore nat F0 FH y u j) := by
  have hc := ((CarrierHEmbed.embedding (program := program)).vals u hu).2.2.2.2.2.2.1
  rw [hk] at hc
  rw [execOf_of_priv _ (Renaming.kindCorr_priv _ hc), honestVal_heldH y hu j]

/-- **A hash word slot** reads the honest word of domain `H`'s core. -/
theorem role_hash {classifier : SourceRoleClassifier} {u slot : ℕ} (hu : u ∈ hV)
    (hk : ((nat).value u).kind = .priv) (hf : (nat).valueField u = 1) (hh : MLDSA44.IsHashValue
        (program := nat) u)
    (hr : classifier.lookup ((σH).val u) = some (.hashWord, slot)) (j : ℕ)
    (hm : (castElt ((Native.hashInputs F0 FH y (MldsaNRoleSlots.hashRoundSlots nat)).meaning
        .hashWord slot j) :
        (interp ((nat).valueField u)).K) =
      hashValCore (program := nat) (F0 := F0) (FH := FH) y u j) :
    roleVal program F0 FH y classifier ((σH).val u) j =
      program.execOf interp (honestVal program F0 FH y) ((σH).val u) j := by
  rw [exec_heldH y hu hk, roleVal, Ring.sourceVal_hashWord _ _ _ _ hr,
    HashSourceValues.valuation_of_lookup _ hr, hValCore, if_pos hh, ← hm]
  exact (castElt_castElt_left hf.symm _).symm

/-- **A selection slot** reads the honest cell of SampleInBall. -/
theorem role_selection {classifier : SourceRoleClassifier} {u slot : ℕ} (hu : u ∈ hV)
    (hk : ((nat).value u).kind = .priv) (hf : (nat).valueField u = 1) (hs : slot ≠ 8)
    (hr : classifier.lookup ((σH).val u) = some (.selection, slot)) (j : ℕ)
    (hm : (castElt ((selectionInputs program F0 FH y).meaning .selection slot j) :
        (interp ((nat).valueField u)).K) = hValCore nat F0 FH y u j) :
    roleVal program F0 FH y classifier ((σH).val u) j =
      program.execOf interp (honestVal program F0 FH y) ((σH).val u) j := by
  rw [exec_heldH y hu hk, roleVal, Ring.sourceVal_selection _ _ _ _ hr hs,
    SelectionSourceValues.valuation_of_lookup _ hr, ← hm]
  exact (castElt_castElt_left hf.symm _).symm

/-- **A renamed native value's slot** reads the honest value. -/
theorem role_heldH {classifier : SourceRoleClassifier} {u slot : ℕ} {role : SourceRole}
    (hu : u ∈ hV) (hl : classifier.lookup ((σH).val u) = some (role, slot))
    (h : heldHRoleB (NN) (CarrierHEmbed.natRoleSlots (program := program)) role slot u = true) (j :
        ℕ) :
    roleVal program F0 FH y classifier ((σH).val u) j =
      program.execOf interp (honestVal program F0 FH y) ((σH).val u) j := by
  cases role <;> simp only [heldHRoleB, Bool.false_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h
  case hashWord =>
    obtain ⟨hw, -, -, hn69, hn119⟩ := MldsaHHonest.wordsOwner_checks (program := nat)
    have hne := MldsaHHonest.hashInputs_ne (program := nat)
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | h
    · have hv := MldsaHHonest.w1_view (program := nat)
      refine role_hash y hu (kind_of_privCellB hv.2.1) hv.2.2.2.1
        (by unfold MLDSA44.IsHashValue; simp) hl j ?_
      unfold hashValCore
      rw [if_pos rfl]
      rfl
    · have hv := MldsaHHonest.muOut_view (program := nat)
      refine role_hash y hu (kind_of_privCellB hv.2.1) hv.2.2.2.1
        (by unfold MLDSA44.IsHashValue; simp) hl j ?_
      unfold hashValCore
      rw [if_neg hne.2.2.2.2.2, if_pos rfl]
      rfl
    · obtain ⟨p, t, -, rfl, hown⟩ := exists_words_of_wordsB h
      have hc := MldsaHHonest.words_checks (program := nat) p t
      have hne69 : ((NN).wordsVal p t : ℕ) ≠ (NN).w1Words := fun he => by
        have := hw p t
        rw [he, hn69] at this
        cases this
      have hne119 : ((NN).wordsVal p t : ℕ) ≠ (NN).muOutWords := fun he => by
        have := hw p t
        rw [he, hn119] at this
        cases this
      refine role_hash y hu (kind_of_privCellB hc.2.1) hc.2.2.2.1
        (by unfold MLDSA44.IsHashValue; simp [hw p t]) hl j ?_
      unfold hashValCore
      rw [if_neg hne69, if_neg hne119, hw p t,
        HashSourceValues.meaning_round _ _ (ne_w1_mu_of_owner? hown).1
          (ne_w1_mu_of_owner? hown).2 hown]
      simp only [Native.hashInputs, dite_eq_left p.isLt, dite_eq_left t.isLt]
  case selection =>
    obtain ⟨n556, n557, nmem⟩ := MldsaHSelHonest.cells_notHash (program := nat)
    obtain ⟨n557J, nmemSel⟩ := MldsaHSelHonest.selCells_ne (program := nat)
    have hsel := MldsaHSelHonest.sel_cells (program := nat)
    have hmem := (MldsaHSelHonest.mem_cells (program := nat)).1
    rcases h with ((((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) |
      ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · refine role_selection y hu (kind_of_privCellB hsel.2.2.2.2.2.2.2.2.2.1) hsel.2.2.2.2.2.2.2.2.2.2.1 (by decide) hl j ?_
      unfold hValCore
      rw [if_neg n556, if_pos rfl]
      rfl
    · refine role_selection y hu (kind_of_privCellB hsel.2.1) hsel.2.2.2.1 (by decide) hl j ?_
      unfold hValCore
      rw [if_neg n557, if_neg n557J, if_pos rfl]
      rfl
    all_goals
      refine role_selection y hu (kind_of_privCellB (hmem _ (by simp)).1) (hmem _ (by simp)).2 (by decide) hl j ?_
      unfold hValCore
      rw [if_neg (nmem _ (by simp)), if_neg (nmemSel _ (by simp)).1, if_neg (nmemSel _ (by simp)).2,
        if_pos (by simp)]
      rfl

variable [MldsaCarrierRelation program] [MldsaRingStmt program] [TableSelect program]
  [MldsaCarrierFront program] [MldsaCarrierSelect program] [MldsaCarrierQuot program]
  [RealizedProgram.PrimeCastField F0 pGold] [MLDSA44.MldsaHNativeData FH]
  [MLDSA44.MldsaHSample (MLDSA44.Emulated.MldsaEmbed.nat emu)]
  [MLDSA44.MldsaHConsts (MLDSA44.Emulated.MldsaEmbed.nat emu) FH]
  [MldsaHHonest (MLDSA44.Emulated.MldsaEmbed.nat emu)]
  [MldsaHSelHonest (MLDSA44.Emulated.MldsaEmbed.nat emu)] [MLDSA44.MldsaHNodes FH]
  [hE : MldsaEmulatedHonest emu F0 FH]

set_option hygiene false in
local notation "E0" => program.srcEnv interp (fun _ _ => 0) (honestVal program F0 FH y)
  (program.chal0 interp) 0

include hE in
/-- **A committed algebra slot** reads the honest value of domain `A`. -/
theorem role_a_cell {classifier : SourceRoleClassifier} {u slot : ℕ} (hu : u ∈ aValues emu L)
    (hr : classifier.lookup ((σA).val u) = some (.aWitness, slot)) (j : ℕ) (hs : slot ≠ 8)
    (hm : (algebraInputs program F0 FH y).meaning .aWitness slot j = aValE emu y (interp 0).K L u j)
        :
    roleVal program F0 FH y classifier ((σA).val u) j =
      program.execOf interp (honestVal program F0 FH y) ((σA).val u) j := by
  obtain ⟨hp, -⟩ := MldsaEmulatedHonest.a_cells (program := emu) (F0 := F0) (FH := FH) u hu
  have huV := MldsaCarrierHonest.aVals (program := program) u (List.mem_append_left _ hu)
  have hc := ((CarrierAEmbed.embedding (program := program)).vals u huV).2.2.2.2.2.2.1
  rw [kind_of_privCellB hp] at hc
  rw [execOf_of_priv _ (Renaming.kindCorr_priv _ hc), honestVal_heldA y hu j, roleVal,
    Ring.sourceVal_algebra _ _ _ _ hr hs, AlgebraSourceValues.valuation_of_lookup _ hr, hm]

/-- **A bound slot** executes as its emulated read in the source environment. -/
theorem exec_boundA {u : ℕ} {Ex : Expr} (hu : u ∈ aV) (hk : ((emu).value u).kind = .bound Ex)
    (hf : (emu).valueField u = 0) (j : ℕ) :
    program.execOf interp (honestVal program F0 FH y) ((σA).val u) j =
      castElt (MLDSA44.Emulated.rdA (pullA E0) u j) := by
  obtain ⟨-, -, hfu, -, -, -, hc, -⟩ := (CarrierAEmbed.embedding (program := program)).vals u hu
  rw [hk] at hc
  have hk' := Native.kindCorr_bound hc
  rw [execOf_bound_eq_reader (honestVal program F0 FH y) E0 rfl hk']
  change _ = castElt ((emu).evalE ((emu).reader (pullA E0)) 0 (.leaf u) j)
  rw [evalE_leaf, readerA_pull _ hu j, castElt_castElt_left hfu]
  exact (castElt_castElt_of_eq (hfu.trans hf) _).symm

/-- **A renamed emulated value's slot** reads the honest value, on the value's coordinates. -/
theorem role_heldA {classifier : SourceRoleClassifier} {u slot : ℕ} {role : SourceRole}
    (hu : u ∈ aV) (hl : classifier.lookup ((σA).val u) = some (role, slot))
    (h : heldARoleB (EN) role slot u = true) {j : ℕ} (hj : j < (program.value ((σA).val u)).size) :
    roleVal program F0 FH y classifier ((σA).val u) j =
      program.execOf interp (honestVal program F0 FH y) ((σA).val u) j := by
  have hsz := ((CarrierAEmbed.embedding (program := program)).vals u hu).2.2.2.1
  rw [hsz] at hj
  have hbv := MldsaEmulatedHonest.boundVals (program := emu) (F0 := F0) (FH := FH)
  have hlen := MLDSA44.Emulated.lensA (program := emu)
  have hr := readsAE_pullA (program := program) (F0 := F0) (FH := FH) y (fun _ _ => 0)
    (program.chal0 interp) 0
  have hfix : ∀ v ∈ [(EN).h, (EN).challengeC, (EN).hintW1, (EN).hintNonpositive].map
      RealizedProgram.Id.val,
      v ∈ aValues emu L := fun v hv =>
    MLDSA44.Emulated.fixed_mem_aValues (MldsaEAlgebra.mem_aFixedCells hv)
  cases role <;> simp only [heldARoleB, Bool.false_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h
  case aWitness =>
    rcases h with ((((((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩) |
      ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · have hm : j < 1024 := hlen.1 ▸ hj
      rw [exec_boundA y hu (MldsaEmulatedHonest.z_kind (program := emu) (F0 := F0) (FH := FH))
          (hbv (EN).z (by simp)).2, roleVal, Ring.sourceVal_algebra _ _ _ _ hl (by decide),
        AlgebraSourceValues.valuation_of_lookup _ hl, AlgebraSourceValues.meaning_z,
        rdAE_z hr hm]
      simp only [algebraInputs, dite_eq_left hm]
    · exact role_a_cell y (hfix (EN).h (by simp)) hl j (by decide) rfl
    · exact role_a_cell y (hfix (EN).challengeC (by simp)) hl j (by decide) rfl
    · have hm : j < 1024 := hlen.2.2.2.1 ▸ hj
      rw [exec_boundA y hu (MldsaEmulatedHonest.signatureW_kind (program := emu) (F0 := F0) (FH :=
          FH))
          (hbv (EN).signatureW (by simp)).2, roleVal, Ring.sourceVal_algebra _ _ _ _ hl (by decide),
        AlgebraSourceValues.valuation_of_lookup _ hl, AlgebraSourceValues.meaning_w,
        rdAE_signatureW hr hm]
      simp only [algebraInputs, dite_eq_left hm]
    · exact role_a_cell y (hfix (EN).hintW1 (by simp)) hl j (by decide) rfl
    · exact role_a_cell y (hfix (EN).hintNonpositive (by simp)) hl j (by decide) rfl
    · have hm : j < 1024 := hlen.2.2.2.2.2.2.1 ▸ hj
      rw [exec_boundA y hu (MldsaEmulatedHonest.hintOffset_kind (program := emu) (F0 := F0) (FH :=
          FH))
          (hbv (EN).hintOffset (by simp)).2, roleVal, Ring.sourceVal_algebra _ _ _ _ hl (by decide),
        AlgebraSourceValues.valuation_of_lookup _ hl, AlgebraSourceValues.meaning_offset,
        rdAE_hintOffset hr hm]
      simp only [algebraInputs, dite_eq_left hm]
    · have hm : j < 1024 := hlen.2.2.2.2.2.2.2.1 ▸ hj
      rw [exec_boundA y hu (MldsaEmulatedHonest.hintSlack_kind (program := emu) (F0 := F0) (FH :=
          FH))
          (hbv (EN).hintSlack (by simp)).2, roleVal, Ring.sourceVal_algebra _ _ _ _ hl (by decide),
        AlgebraSourceValues.valuation_of_lookup _ hl, AlgebraSourceValues.meaning_slack,
        rdAE_hintSlack hr hm]
      simp only [algebraInputs, dite_eq_left hm]

/-- **The quotient's slot** reads the honest quotient. -/
theorem role_quot {classifier : SourceRoleClassifier}
    (hl : classifier.lookup RN.signatureRelationQ = some (.carry, 0))
    {j : ℕ} (hj : j < (program.value RN.signatureRelationQ).size) :
    roleVal program F0 FH y classifier RN.signatureRelationQ j =
      program.execOf interp (honestVal program F0 FH y) RN.signatureRelationQ j := by
  have hf := MldsaCarrierQuot.qField (program := program)
  have hm : j < 1024 := MldsaCarrierQuot.qSize (program := program) ▸ hj
  have hq := rd_q (program := program) (F0 := F0) (FH := FH) y (fun _ _ => 0)
    (program.chal0 interp) 0 hm
  rw [evalE_leaf] at hq
  rw [execOf_bound_eq_reader (honestVal program F0 FH y) E0 rfl MldsaCarrierHonest.qKind, roleVal,
    Ring.sourceVal_quotient _ _ _ _ hl]
  change castElt (a := 0) ((quotN y j : ℕ) : (interp 0).K) = _
  rw [← hq]
  exact castElt_castElt_of_eq hf _

omit [MldsaCarrierFront program] [MldsaCarrierSelect program] [MldsaCarrierQuot program]
  [RealizedProgram.PrimeCastField F0 pGold] [MLDSA44.MldsaHNativeData FH]
  [MLDSA44.MldsaHSample (MLDSA44.Emulated.MldsaEmbed.nat emu)]
  [MLDSA44.MldsaHConsts (MLDSA44.Emulated.MldsaEmbed.nat emu) FH]
  [MldsaHHonest (MLDSA44.Emulated.MldsaEmbed.nat emu)]
  [MldsaHSelHonest (MLDSA44.Emulated.MldsaEmbed.nat emu)] [MLDSA44.MldsaHNodes FH]
  [MldsaEmulatedHonest emu F0 FH] in
omit [MldsaCarrierRelation program] [MldsaRingStmt program] [TableSelect program] in
/-- **The high halves' slot** (algebra slot `8`) reads the honest high halves. -/
theorem role_high {classifier : SourceRoleClassifier}
    (hl : classifier.lookup RN.signatureQ = some (.aWitness, 8)) (j : ℕ) :
    roleVal program F0 FH y classifier RN.signatureQ j =
      program.execOf interp (honestVal program F0 FH y) RN.signatureQ j := by
  have hc := MldsaCarrierHonest.member_cells (program := program) RN.signatureQ (by simp)
  have hm := (honestVal_member (program := program) (F0 := F0) (FH := FH) y j).2.2.2.2.1
  rw [execOf_of_priv _ (kind_of_privCellB hc.1), roleVal, Ring.sourceVal_high _ _ _ _ hl]
  change castElt (a := 0) (if h : j < 1020 then qHonC y (interp 0).K ⟨j / 255, by omega⟩ (j % 255)
    else 0) = _
  rw [← hm]
  exact castElt_castElt_of_eq hc.2 _

/-- **A member's slot** reads the honest member value. -/
theorem role_member {classifier : SourceRoleClassifier} {r : SourceRoleEntry}
    (hl : classifier.lookup r.value = some (r.role, r.slot))
    (h : memberRoleB RN.memberAHat RN.memberT1 RN.memberMu RN.memberSelectIndex r = true) (j : ℕ) :
    roleVal program F0 FH y classifier r.value j =
      program.execOf interp (honestVal program F0 FH y) r.value j := by
  have hkind : ∀ v ∈ [(RN.memberAHat : ℕ), RN.memberT1, RN.memberMu, RN.memberSelectIndex],
    (program.value v).kind = .priv := fun v hv =>
    kind_of_privCellB (MldsaCarrierHonest.member_cells v (List.mem_append_left _ (by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; omega))).1
  have hd := (List.nodup_append.1 (MldsaCarrierHonest.member_nodup (program := program))).1
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hd
  rcases r with ⟨v, role, slot, field, node⟩
  simp only at hl h ⊢
  cases role <;> simp only [memberRoleB, Bool.false_eq_true, Bool.or_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h
  case ringSigma =>
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
    · rw [roleVal, Ring.sourceVal_aHat _ _ _ _ hl, execOf_of_priv _ (hkind _ (by simp)), honestVal,
        if_pos rfl]
      rfl
    · rw [roleVal, Ring.sourceVal_t1 _ _ _ _ hl, execOf_of_priv _ (hkind _ (by simp)), honestVal,
        if_neg (by omega), if_pos rfl]
      rfl
    · rw [roleVal, Ring.sourceVal_mu _ _ _ _ hl, execOf_of_priv _ (hkind _ (by simp)), honestVal,
        if_neg (by omega), if_neg (by omega), if_pos rfl]
      rfl
  case selection =>
    obtain ⟨rfl, rfl⟩ := h
    rw [roleVal, Ring.sourceVal_index _ _ _ _ hl, execOf_of_priv _ (hkind _ (by simp)), honestVal,
      if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
    rfl

/-- **Every executed source coordinate agrees with the honest values**, from the checked role rows
of the program's classifier: `skip` lists the source values that are not executed. -/
theorem role_source_coordinates {rs : List SourceRoleEntry} (hrs : SourceRolesOk program rs)
    {valH valA invH invA : ℕ → ℕ} {heldH heldA : ℕ → Bool} {skip : List ℕ}
    (hrows : rs.all (roleRowB (NN) (CarrierHEmbed.natRoleSlots (program := program)) (EN) valH valA
        invH invA heldH heldA skip RN.memberAHat RN.memberT1 RN.memberMu RN.memberSelectIndex
        RN.signatureRelationQ RN.signatureQ) = true)
    (hσH : (σH).val = valH) (hσA : (σA).val = valA) (hheldH : ∀ u, heldH u = true → u ∈ hV)
    (hheldA : ∀ u, heldA u = true → u ∈ aV)
    (hskip : ∀ v ∈ skip, (program.value v).kind ≠ .priv ∧ (program.value v).kind.isBound = false)
    {v j : ℕ} (hs : program.IsSourceValue v) (hc : program.ExecCoord v j)
    (hpad : ∀ u < program.values.length, program.IsSourceValue u →
      (program.value u).kind.isPadCopy = false) :
    roleVal program F0 FH y (sourceRoleClassifier rs) v j =
      program.execOf interp (honestVal program F0 FH y) v j := by
  obtain ⟨-, hj, hk⟩ := hc.source_kind hs hpad
  obtain ⟨r, hr⟩ := hrs.exec_covered hc hs hpad
  obtain ⟨hm, rfl⟩ := sourceRoleTable_mem hr
  have hl : (sourceRoleClassifier rs).lookup r.value = some (r.role, r.slot) :=
    hrs.lookup_of_mem hm
  have hrow := List.all_eq_true.mp hrows r hm
  simp only [roleRowB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hrow
  rcases hrow with ((((hx | hx) | ⟨hx, hq⟩) | ⟨hx, hq⟩) | ⟨⟨hu, huv⟩, hh⟩) | ⟨⟨hu, huv⟩, hh⟩
  · obtain ⟨h1, h2⟩ := hskip _ (List.contains_iff_mem.mp hx)
    rcases hk with hk | hk
    · exact absurd hk h1
    · rw [h2] at hk
      cases hk
  · exact role_member y hl hx j
  · rcases r with ⟨v, role, slot, field, node⟩
    simp only at hx hq hl hj ⊢
    subst hx
    cases role <;> simp only [beq_iff_eq, Bool.false_eq_true] at hq
    case carry =>
      subst hq
      exact role_quot y hl hj
  · rcases r with ⟨v, role, slot, field, node⟩
    simp only at hx hq hl hj ⊢
    subst hx
    cases role <;> simp only [beq_iff_eq, Bool.false_eq_true] at hq
    case aWitness =>
      subst hq
      exact role_high y hl j
  · have hval : (σH).val (invH r.value) = r.value := by rw [hσH]; exact huv
    have hl' := hl
    rw [← hval] at hl' ⊢
    exact role_heldH y (hheldH _ hu) hl' hh j
  · have hval : (σA).val (invA r.value) = r.value := by rw [hσA]; exact huv
    have hl' := hl
    rw [← hval] at hl' hj ⊢
    exact role_heldA y (hheldA _ hu) hl' hh hj

end Meanings

end GordieHowe.MLDSA44.Ring.Carrier
