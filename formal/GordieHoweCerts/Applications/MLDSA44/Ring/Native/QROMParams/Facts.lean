-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.RoleSemantics
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.QROMParams.SourceRoleFacts
public import GordieHoweCerts.Generated.MLDSA44.Native.QROMParams.ShapeFacts
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.QROMParams.Frontend.Front
public import GordieHoweCerts.Applications.MLDSA44.Native.QROMParams.Facts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.QROMParams.Certified

@[expose] public section

/-!
# GordieHowe: the honest facts of `MLDSA44.Ring.Native.QROMParams`

The program facts the honest execution of the native ML-DSA-44 ring program at the QROM parameters
reads (`GordieHowe.MLDSA44.Ring.Native.MldsaRingHonest`), from the named shape facts of
`GordieHowe.Generated.MLDSA44.Ring.Native.QROMParams.Program.program` and of the native program it holds
(`GordieHowe.Generated.MLDSA44.Native.QROMParams.Program.program`), its checked source roles and its
embedding, and the native program's honest classes at the held program.
-/

namespace GordieHowe.MLDSA44.Ring.Native.QROMParams

open Generated.MLDSA44.Ring.Native.QROMParams.Program RealizedProgram
open Generated.MLDSA44.Ring.Native.QROMParams.ShapeFacts
open Generated.MLDSA44.Ring.Native.QROMParams.Names (names)


/-- The native program the ring holds has the honest hash's facts. -/
instance : MLDSA44.MldsaHHonest (MldsaRingEmbed.nat program) :=
  inferInstanceAs (MLDSA44.MldsaHHonest nat)

/-- The native program the ring holds has the memory check's facts. -/
instance : MLDSA44.MldsaHShuffle (MldsaRingEmbed.nat program) :=
  inferInstanceAs (MLDSA44.MldsaHShuffle nat)

/-- The native program the ring holds has SampleInBall's honest cells. -/
instance : MLDSA44.MldsaHSelHonest (MldsaRingEmbed.nat program) :=
  inferInstanceAs (MLDSA44.MldsaHSelHonest nat)

/-- The native program the ring holds has the honest strategy's facts. -/
noncomputable instance : MLDSA44.Native.MldsaNativeHonest (MldsaRingEmbed.nat program)
    RealizedProgram.fq11 RealizedProgram.gf256 :=
  inferInstanceAs (MLDSA44.Native.MldsaNativeHonest nat RealizedProgram.fq11
    RealizedProgram.gf256)

/-- A renamed committed value of the held program is committed. -/
theorem privCell_held {u : ℕ} (hu : u ∈ embedData.V) (h : nat.privCellB u = true) :
    program.privCellB (σ.val u) = true := by
  have hv := embedding.vals u hu
  have hk : (program.value (σ.val u)).kind = .priv := by
    have hc := hv.2.2.2.2.2.2.1
    rw [kind_of_privCellB h] at hc
    exact Renaming.kindCorr_priv _ hc
  exact Generated.MLDSA44.Ring.Native.QROMParams.conditions.wellFormed.privCellB_of_kind_priv hv.2.1 hk

/-- **The ring program's honest values' facts.** -/
instance : MldsaRingHonest program where
  inv := heldInv σ embedData.V
  inv_val := by
    change ∀ u ∈ embedData.V, heldInv σ embedData.V (σ.val u) = u
    decide +kernel
  member_ne := by
    change ∀ u ∈ embedData.V, ∀ v ∈ [(names.memberAHat : ℕ), names.memberT1, names.memberMu,
      names.memberSelectIndex, names.signatureQ], σ.val u ≠ v
    decide +kernel
  member_nodup := by
    change ([(names.memberAHat : ℕ), names.memberT1, names.memberMu, names.memberSelectIndex,
      names.signatureQ] : List ℕ).Nodup
    decide
  memberCells := by
    intro v hv
    change v ∈ [(names.memberAHat : ℕ), names.memberT1, names.memberMu, names.memberSelectIndex,
      names.signatureQ] at hv
    simp only [Generated.MLDSA44.Ring.Native.QROMParams.Names.memberAHat_val,
      Generated.MLDSA44.Ring.Native.QROMParams.Names.memberT1_val,
      Generated.MLDSA44.Ring.Native.QROMParams.Names.memberMu_val,
      Generated.MLDSA44.Ring.Native.QROMParams.Names.memberSelectIndex_val,
      Generated.MLDSA44.Ring.Native.QROMParams.Names.signatureQ_val, List.mem_cons,
      List.not_mem_nil,
      or_false] at hv
    have hc := Generated.MLDSA44.Ring.Native.QROMParams.conditions.wellFormed
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hc.privCellB_of_kind_priv value_member_2ea_5fhat_header.1 value_member_2ea_5fhat_kind,
        valueShape_field value_member_2ea_5fhat_header.2⟩
    · exact ⟨hc.privCellB_of_kind_priv value_member_2et1_header.1 value_member_2et1_kind,
        valueShape_field value_member_2et1_header.2⟩
    · exact ⟨hc.privCellB_of_kind_priv value_member_2emu_header.1 value_member_2emu_kind,
        valueShape_field value_member_2emu_header.2⟩
    · exact ⟨hc.privCellB_of_kind_priv value_member_2eselect_2eindex_header.1
          value_member_2eselect_2eindex_kind,
        valueShape_field value_member_2eselect_2eindex_header.2⟩
    · exact ⟨hc.privCellB_of_kind_priv value_signature_2eQ_header.1 value_signature_2eQ_kind,
        valueShape_field value_signature_2eQ_header.2⟩
  privCell := fun _ hu h => privCell_held hu h
  coreV := by
    change ((Generated.MLDSA44.Native.QROMParams.Names.names.w1Words : ℕ) ∈ embedData.V ∧
        (Generated.MLDSA44.Native.QROMParams.Names.names.muOutWords : ℕ) ∈ embedData.V) ∧
      ∀ p : Fin 10, (p : ℕ) ≠ 0 → ∀ t : Fin 24,
          Generated.MLDSA44.Native.QROMParams.Names.names.wordsVal p t ∈ embedData.V
    decide +kernel
  selV := by
    change ∀ u ∈ [Generated.MLDSA44.Native.QROMParams.Names.names.selectJ,
        Generated.MLDSA44.Native.QROMParams.Names.names.selectThresholdWords,
        Generated.MLDSA44.Native.QROMParams.Names.names.memReadValue,
      Generated.MLDSA44.Native.QROMParams.Names.names.memReadOrigin,
          Generated.MLDSA44.Native.QROMParams.Names.names.memCEnc,
          Generated.MLDSA44.Native.QROMParams.Names.names.memFinalOrigin,
          Generated.MLDSA44.Native.QROMParams.Names.names.memUnit,
      Generated.MLDSA44.Native.QROMParams.Names.names.memOrigin], (u : ℕ) ∈ embedData.V
    decide +kernel
  aV := by
    change ∀ u ∈ MLDSA44.Native.AValues nat ++ [(Generated.MLDSA44.Native.QROMParams.Names.names.z :
        ℕ), Generated.MLDSA44.Native.QROMParams.Names.names.hintOffset,
        Generated.MLDSA44.Native.QROMParams.Names.names.hintSlack],
      u ∈ embedData.V
    decide +kernel
  boundExprs := by
    change ([(Generated.MLDSA44.Native.QROMParams.Names.names.z : ℕ),
        Generated.MLDSA44.Native.QROMParams.Names.names.hintOffset,
        Generated.MLDSA44.Native.QROMParams.Names.names.hintSlack] : List ℕ).all (fun u =>
      match (nat.value u).kind with
      | .bound E => E.opsFree && E.directNodes.all (· ∈ embedData.V) && E.refs.isEmpty
      | _ => true) = true
    simp only [List.all_cons, List.all_nil, Bool.and_true,
        Generated.MLDSA44.Native.QROMParams.Names.z_val,
      Generated.MLDSA44.Native.QROMParams.Names.hintOffset_val,
          Generated.MLDSA44.Native.QROMParams.Names.hintSlack_val,
      Generated.MLDSA44.Native.QROMParams.ShapeFacts.value_z_kind,
      Generated.MLDSA44.Native.QROMParams.ShapeFacts.value_hint_2eoffset_kind,
      Generated.MLDSA44.Native.QROMParams.ShapeFacts.value_hint_2eslack_kind]
    decide +kernel
  lenRight := by
    have hk : program.expr names.macEqualRight ≠ default := by
      rw [Generated.MLDSA44.Ring.Native.QROMParams.Names.macEqualRight_val,
        expr_mac_2eequal_2eshape_2eright_eq]
      decide +kernel
    rw [exprLen_ref Generated.MLDSA44.Ring.Native.QROMParams.conditions.wellFormed.refsOrdered
        (expr_lt_of_ne_default hk),
      Generated.MLDSA44.Ring.Native.QROMParams.Names.macEqualRight_val,
      expr_mac_2eequal_2eshape_2eright_eq, exprLen_reindex]
    decide +kernel
  crossOperands := by
    apply crossOperandsB_of_operands
    intro p hp dx x dy y k real hb
    obtain ⟨q, hq, hqp⟩ := exists_index_of_mem hp
    have hc : (program.predicate q).body.isCross = true := by rw [hqp, hb]; rfl
    have hm := mem_crossPredicateIds_iff.mpr ⟨hq, hc⟩
    rw [cross_predicates] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst q
    obtain ⟨r, hr⟩ := PredBody.exists_real_of_eq_cross predicate_mac_2eequal_body
    rw [hqp, hb] at hr
    cases hr
    exact ⟨rfl, rfl, rfl, rfl⟩
  bound := Generated.MLDSA44.Ring.Native.QROMParams.conditions.derivable.elim fun _ hD => hD.bound

/-- The realization's predicates are no source predicates. -/
theorem nonSource : ∀ q ∈ names.realizationPreds.map RealizedProgram.Id.val,
    program.inSource (program.predicate q) = false := by
  intro q hq
  simp only [Generated.MLDSA44.Ring.Native.QROMParams.Names.realizationPreds_val, List.map_cons,
    List.map_nil, List.mem_cons,
    List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact program.inSource_of_realization predicate_mac_2eA_role.2
  · exact program.inSource_of_realization predicate_range_2enorm_2ez_2etop_role.2
  · exact program.inSource_of_type_realization predicate_mac_2eblind_2eboolean_role.2
      (valueShape_role value_mac_2eblind_header.2)
  · exact program.inSource_of_realization predicate_mac_2elow_role.2
  · exact program.inSource_of_realization predicate_mac_2ehigh_role.2
  · exact program.inSource_of_realization predicate_mac_2enowrap_role.2
  · exact program.inSource_of_realization predicate_mac_role.2

/-- The committed source values' classes, from the checked source roles at the renaming's inverse
table. -/
theorem cell_classes : (List.range program.values.length).all (fun v =>
    !program.privCellB v || !decide (program.IsSourceValue v) ||
      ([(names.memberAHat : ℕ), (names.memberT1 : ℕ), (names.memberMu : ℕ),
          (TableSelect.shape program).idx, (names.signatureQ : ℕ)].contains v &&
            program.valueField v == 0 &&
        (program.value v).node.map (·.name) == some "GF(p^1)") ||
      (decide (MldsaRingHonest.inv program v ∈ MldsaRingEmbed.V program) &&
        (MldsaRingEmbed.σ program).val (MldsaRingHonest.inv program v) == v &&
        (((MLDSA44.Native.AValues (MldsaRingEmbed.nat program)).contains (MldsaRingHonest.inv
            program v) &&
            program.valueField v == 0 &&
            (program.value v).node.map (·.name) == some "GF(p^1)") ||
          (natGF16B (MldsaRingEmbed.natNames (program := program))
              (MldsaRingHonest.inv program v) && program.valueField v == 1 &&
            (program.value v).node.map (·.name) == some "GF(2^16)") ||
          (([(MldsaRingEmbed.natNames (program := program)).selectJ, (MldsaRingEmbed.natNames
              (program := program)).memReadOrigin].map RealizedProgram.Id.val).contains
              (MldsaRingHonest.inv program v) && program.valueField v == 1 &&
            (program.value v).node.map (·.name) == some "bit")))) = true := by
  refine cell_classes_of_rows
    Generated.MLDSA44.Ring.Native.QROMParams.SourceRoleFacts.rolesOk
    (skip := [(names.ringTr : ℕ), names.ringKeys, names.ringMu, names.z, names.hintOffset,
      names.hintSlack,
      names.memberTablePowers, names.memberTableDigests]) (val := σ.val)
        (inv := heldInv σ embedData.V)
    (held := heldB σ embedData.V) ?_ rfl (fun _ h => mem_of_heldB h) ?_
  · change Generated.MLDSA44.Ring.Native.QROMParams.SourceRoles.roles.all
      (rowB Generated.MLDSA44.Native.QROMParams.Names.names.toMldsaNNames
          Generated.MLDSA44.Native.QROMParams.Names.roleSlots
            [(names.ringTr : ℕ), names.ringKeys, names.ringMu, names.z, names.hintOffset,
            names.hintSlack,
      names.memberTablePowers, names.memberTableDigests]
          [(names.memberAHat : ℕ), names.memberT1, names.memberMu, names.memberSelectIndex,
            names.signatureQ] σ.val
        (heldInv σ embedData.V) (heldB σ embedData.V)) = true
    rw [Generated.MLDSA44.Ring.Native.QROMParams.SourceRoles.roles_eq]
    decide +kernel
  · intro v hv
    simp only [Generated.MLDSA44.Ring.Native.QROMParams.Names.ringTr_val,
      Generated.MLDSA44.Ring.Native.QROMParams.Names.ringKeys_val,
      Generated.MLDSA44.Ring.Native.QROMParams.Names.ringMu_val,
      Generated.MLDSA44.Ring.Native.QROMParams.Names.z_val,
      Generated.MLDSA44.Ring.Native.QROMParams.Names.hintOffset_val,
      Generated.MLDSA44.Ring.Native.QROMParams.Names.hintSlack_val,
      Generated.MLDSA44.Ring.Native.QROMParams.Names.memberTablePowers_val,
      Generated.MLDSA44.Ring.Native.QROMParams.Names.memberTableDigests_val,
      List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [value_ring_2etr_kind]; simp
    · rw [value_ring_2ekeys_kind]; simp
    · rw [value_ring_2emu_kind]; simp
    · rw [value_z_kind]; simp
    · rw [value_hint_2eoffset_kind]; simp
    · rw [value_hint_2eslack_kind]; simp
    · obtain ⟨_, h⟩ := value_member_2etable_2epowers_kind; rw [h]; simp
    · obtain ⟨_, h⟩ := value_member_2etable_2edigests_kind; rw [h]; simp

/-- **The ring program's execution facts.** -/
instance : MldsaRingExec program where
  wf := Generated.MLDSA44.Ring.Native.QROMParams.conditions.wellFormed
  nonSource := nonSource
  coverage := by
    rw [predicates_length]
    decide +kernel
  checks := statement_checks
  noBounds := statement_ranges
  cell_classes := cell_classes

/-- **Every executed source coordinate reads its honest value**, by the program's classifier. -/
theorem role_coordinates {msgLen : ℕ} (y : RingIn msgLen) {v j : ℕ}
    (hs : program.IsSourceValue v) (hc : program.ExecCoord v j)
    (hpad : ∀ u < program.values.length, program.IsSourceValue u →
      (program.value u).kind.isPadCopy = false) :
    roleVal program RealizedProgram.fq11 RealizedProgram.gf256 y
        Generated.MLDSA44.Ring.Native.QROMParams.SourceRoles.classifier v j =
      program.execOf (mldsaInterpOf RealizedProgram.fq11 RealizedProgram.gf256)
        (honestVal program RealizedProgram.fq11 RealizedProgram.gf256 y) v j := by
  refine role_source_coordinates y Generated.MLDSA44.Ring.Native.QROMParams.SourceRoleFacts.rolesOk
    (skip := [(names.ringTr : ℕ), names.ringKeys, names.ringMu, names.memberTablePowers,
      names.memberTableDigests]) (val := σ.val) (inv := heldInv σ embedData.V)
    (held := heldB σ embedData.V) ?_ rfl (fun _ h => mem_of_heldB h) ?_ hs hc hpad
  · change Generated.MLDSA44.Ring.Native.QROMParams.SourceRoles.roles.all
      (roleRowB Generated.MLDSA44.Native.QROMParams.Names.names.toMldsaNNames
          Generated.MLDSA44.Native.QROMParams.Names.roleSlots
            [(names.ringTr : ℕ), names.ringKeys, names.ringMu, names.memberTablePowers,
      names.memberTableDigests]
          names.memberAHat names.memberT1 names.memberMu names.memberSelectIndex names.signatureQ
            σ.val (heldInv σ embedData.V)
        (heldB σ embedData.V)) = true
    rw [Generated.MLDSA44.Ring.Native.QROMParams.SourceRoles.roles_eq]
    decide +kernel
  · intro v hv
    simp only [Generated.MLDSA44.Ring.Native.QROMParams.Names.ringTr_val,
      Generated.MLDSA44.Ring.Native.QROMParams.Names.ringKeys_val,
      Generated.MLDSA44.Ring.Native.QROMParams.Names.ringMu_val,
      Generated.MLDSA44.Ring.Native.QROMParams.Names.memberTablePowers_val,
      Generated.MLDSA44.Ring.Native.QROMParams.Names.memberTableDigests_val,
      List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl
    · rw [value_ring_2etr_kind]; simp [Kind.isBound]
    · rw [value_ring_2ekeys_kind]; simp [Kind.isBound]
    · rw [value_ring_2emu_kind]; simp [Kind.isBound]
    · obtain ⟨_, h⟩ := value_member_2etable_2epowers_kind; rw [h]; simp [Kind.isBound]
    · obtain ⟨_, h⟩ := value_member_2etable_2edigests_kind; rw [h]; simp [Kind.isBound]

end GordieHowe.MLDSA44.Ring.Native.QROMParams
