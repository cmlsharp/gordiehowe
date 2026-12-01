-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.ShapeFacts

public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Certified
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.ShapeFacts
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.Frontend.Basic
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.V2QParams.Frontend.Embed
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.V2QParams.Frontend.RelationFacts
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.V2QParams.Frontend.Table
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.Names
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.V2QParams.NativeSource.Frontend.Basic
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.V2QParams.NativeSource.Frontend.Shape
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.Certified

@[expose] public section

/-!
# GordieHowe frontend: `MLDSA44.Ring.Native.V2QParams`, the frontend's facts and its soundness

The program facts of the native ML-DSA-44 ring program's frontend at the V2Q parameters
(`GordieHowe.Generated.MLDSA44.Ring.Native.V2QParams.Program.program`), decided here:
`MldsaRingStmt` (`ring.keys`, `ring.mu`; the frontend does not read `ring.tr`), `MldsaRingFront`
(`member.mu`, `h`, `hint.w1`, domain `H`'s `mu` and `w1`, the crossing `mac.equal` of the shared
expressions `mac.equal.shape.left` and `mac.equal.shape.right`), and the native program's
`MldsaAAlgebra`, `MldsaHSample`, `MldsaHHashCore`, `MldsaHConsts` and `MldsaHConstsSelect` at the
native program the ring holds. With the native frontend's hash view (`MLDSA44.hashViewCore`) and
SampleInBall's view (`MLDSA44.sampleView`, at the native program at the V2Q parameters),
`source_rbr_knowledge_soundness` is the frontend's round-by-round knowledge soundness of `Π_P₀`
(`Ring.Native.rbr_of_views`).
-/

namespace GordieHowe.MLDSA44.Ring.Native.V2QParams

open Generated.MLDSA44.Ring.Native.V2QParams.Program RealizedProgram IOP
open Generated.MLDSA44.Ring.Native.V2QParams.ShapeFacts
open Generated.MLDSA44.Ring.Native.V2QParams.Names (names)


/-- The native ML-DSA ring program at the V2Q parameters has the statement values' facts. -/
instance : MldsaRingStmt program where
  keysKind := Generated.MLDSA44.Ring.Native.V2QParams.ShapeFacts.value_ring_2ekeys_kind
  muKind := Generated.MLDSA44.Ring.Native.V2QParams.ShapeFacts.value_ring_2emu_kind
  fields := ⟨RealizedProgram.valueShape_field
      Generated.MLDSA44.Ring.Native.V2QParams.ShapeFacts.value_ring_2ekeys_header.2,
    RealizedProgram.valueShape_field
      Generated.MLDSA44.Ring.Native.V2QParams.ShapeFacts.value_ring_2emu_header.2⟩
  keys_ne := by decide

/-- The native program the ring holds has domain `A`'s facts. -/
instance : MLDSA44.Native.MldsaAAlgebra (MldsaRingEmbed.nat program) :=
  inferInstanceAs (MLDSA44.Native.MldsaAAlgebra nat)

/-- The native program the ring holds has SampleInBall's facts. -/
instance : MLDSA44.MldsaHSample (MldsaRingEmbed.nat program) :=
  inferInstanceAs (MLDSA44.MldsaHSample nat)

/-- The native program the ring holds has the hash core's facts. -/
instance : MLDSA44.MldsaHHashCore (MldsaRingEmbed.nat program) :=
  inferInstanceAs (MLDSA44.MldsaHHashCore nat)

/-- The native program the ring holds has the memory check's constants in `GF(2^256)`. -/
instance : MLDSA44.MldsaHConsts (MldsaRingEmbed.nat program)
    RealizedProgram.gf256 :=
  inferInstanceAs (MLDSA44.MldsaHConsts nat RealizedProgram.gf256)

/-- The native program the ring holds has the selection's constants in `GF(2^256)`. -/
instance : MLDSA44.MldsaHConstsSelect (MldsaRingEmbed.nat program)
    RealizedProgram.gf256 :=
  inferInstanceAs (MLDSA44.MldsaHConstsSelect nat RealizedProgram.gf256)

/-! The crossing's index maps (`mac.equal`'s): `x` reads `μ ‖ w1` below `6656`, then the support and
the sign of each coefficient alternately; `y` reads its parts in order. -/

theorem macEqualLeftIdx_lo' : ∀ a < 104, ∀ b < 64,
    names.macEqualLeftIdx.entry (64 * a + b) = 64 * a + b := by
  decide +kernel
theorem macEqualLeftIdx_lo : ∀ t < 6656, names.macEqualLeftIdx.entry t = t := fun t ht => by
  have h := macEqualLeftIdx_lo' (t / 64) (by omega) (t % 64) (by omega)
  rwa [Nat.div_add_mod] at h
theorem macEqualLeftIdx_even : ∀ k < 256,
    names.macEqualLeftIdx.entry (6656 + 2 * k) = 6656 + k := by
  decide +kernel
theorem macEqualLeftIdx_odd : ∀ k < 256,
    names.macEqualLeftIdx.entry (6656 + (2 * k + 1)) = 6912 + k := by
  decide +kernel
theorem macEqualRightIdx_eq : names.macEqualRightIdx = [(0, 1, 7168)] := by decide +kernel

/-- A checked node-typed source header. -/
private theorem typedCell {v : ℕ} {h : ValueShape}
    (hh : v < program.values.length ∧ program.valueShape v = h)
    (hr : h.role = .source := by rfl) (ht : h.typeSource = .node := by rfl) :
    v < program.values.length ∧ program.IsSourceValue v ∧
      (program.value v).typeSource = .node :=
  ⟨hh.1, (valueShape_role hh.2).trans hr, (valueShape_typeSource hh.2).trans ht⟩

-- The `decide +kernel` checks of this instance decide closed goals about literals: the named
-- generated facts (`…_kind`, `expr_…_eq`, the index maps' entries) are rewritten into them first.
/-- The native ML-DSA ring program at the V2Q parameters has the frontend's facts. -/
instance : MldsaRingFront program where
  shape := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  domains := ⟨Generated.MLDSA44.Ring.Native.V2QParams.conditions.fieldTable.domainField_eq 0 (by decide),
    Generated.MLDSA44.Ring.Native.V2QParams.conditions.fieldTable.domainField_eq 1 (by decide)⟩
  ltCross := ⟨by decide, expr_lt_of_ne_default (by
    rw [Generated.MLDSA44.Ring.Native.V2QParams.Names.macEqualLeft_val,
      expr_mac_2eequal_2eshape_2eleft_eq]
    decide)⟩
  recordLt := ⟨by rw [exprs_length]; decide, by rw [exprs_length]; decide⟩
  exprMuPadded :=
    Generated.MLDSA44.Ring.Native.V2QParams.ShapeFacts.expr_member_2eselect_2eshape_2eleft_2efirst_2esecond_2esecond_2efirst_2efirst_2efirst_2eshared_2efirst_2esecond_2efirst_2efirst_eq
  exprRecord :=
    Generated.MLDSA44.Ring.Native.V2QParams.ShapeFacts.expr_member_2eselect_2eshape_2eleft_2efirst_2esecond_2esecond_2efirst_2efirst_2efirst_eq
  muSize := RealizedProgram.valueShape_size Generated.MLDSA44.Ring.Native.V2QParams.ShapeFacts.value_member_2emu_header.2
  muBool := by
    obtain ⟨t, ht⟩ := predicate_member_2emu_2eboolean_body
    refine ⟨?_, predicate_member_2emu_2eboolean_role.1,
      program.inSource_of_type predicate_member_2emu_2eboolean_role.2
        (valueShape_role value_member_2emu_header.2)⟩
    rw [Generated.MLDSA44.Ring.Native.V2QParams.Names.memberMuBoolean_val, ht]
    rfl
  cross := ⟨Generated.MLDSA44.Ring.Native.V2QParams.ShapeFacts.predicate_mac_2eequal_role.1,
    program.inSource_of_source Generated.MLDSA44.Ring.Native.V2QParams.ShapeFacts.predicate_mac_2eequal_role.2,
    ⟨_, Generated.MLDSA44.Ring.Native.V2QParams.ShapeFacts.predicate_mac_2eequal_body⟩⟩
  exprH := ⟨names.macEqualLeftIdx,
    Generated.MLDSA44.Ring.Native.V2QParams.ShapeFacts.expr_mac_2eequal_2eshape_2eleft_eq,
    macEqualLeftIdx_lo, macEqualLeftIdx_even, macEqualLeftIdx_odd⟩
  exprA := ⟨names.macEqualRightIdx,
    Generated.MLDSA44.Ring.Native.V2QParams.ShapeFacts.expr_mac_2eequal_2eshape_2eright_eq,
    fun t ht => by rw [macEqualRightIdx_eq, IndexMap.entry_step_one ht, Nat.zero_add]⟩
  lens := by
    have hk : program.expr names.macEqualLeft ≠ default := by
      rw [Generated.MLDSA44.Ring.Native.V2QParams.Names.macEqualLeft_val,
        expr_mac_2eequal_2eshape_2eleft_eq]
      decide +kernel
    refine ⟨?_, valueShape_size value_mu_header.2, valueShape_size value_w1_header.2, ?_, ?_,
      valueShape_size value_hint_2ew1_header.2⟩
    · rw [exprLen_ref Generated.MLDSA44.Ring.Native.V2QParams.conditions.wellFormed.refsOrdered
          (expr_lt_of_ne_default hk),
        Generated.MLDSA44.Ring.Native.V2QParams.Names.macEqualLeft_val,
        expr_mac_2eequal_2eshape_2eleft_eq,
        exprLen_reindex]
      decide +kernel
    · have hk' : program.expr names.macEqualSupport ≠ default := by
        rw [Generated.MLDSA44.Ring.Native.V2QParams.Names.macEqualSupport_val,
          expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2esecond_2efirst_eq]
        decide +kernel
      change program.exprLen (.ref names.macEqualSupport) = 256
      rw [exprLen_ref Generated.MLDSA44.Ring.Native.V2QParams.conditions.wellFormed.refsOrdered
          (expr_lt_of_ne_default hk'),
        Generated.MLDSA44.Ring.Native.V2QParams.Names.macEqualSupport_val,
        expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2esecond_2efirst_eq,
        exprLen_add, exprLen_leaf]
      exact valueShape_size value_h2c_2esample_2emem_2ec_5fenc_header.2
    · have hk' : program.expr names.macEqualSignShared ≠ default := by
        rw [Generated.MLDSA44.Ring.Native.V2QParams.Names.macEqualSignShared_val,
          expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2esecond_2esecond_2eshared_eq]
        decide +kernel
      have hk'' : program.expr names.macEqualSign ≠ default := by
        rw [Generated.MLDSA44.Ring.Native.V2QParams.Names.macEqualSign_val,
          expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2esecond_2esecond_eq]
        decide +kernel
      change program.exprLen (.ref names.macEqualSign) = 256
      rw [exprLen_ref Generated.MLDSA44.Ring.Native.V2QParams.conditions.wellFormed.refsOrdered
          (expr_lt_of_ne_default hk''),
        Generated.MLDSA44.Ring.Native.V2QParams.Names.macEqualSign_val,
        expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2esecond_2esecond_eq,
        exprLen_ref Generated.MLDSA44.Ring.Native.V2QParams.conditions.wellFormed.refsOrdered
          (expr_lt_of_ne_default (by
            rwa [Generated.MLDSA44.Ring.Native.V2QParams.Names.macEqualSignShared_val] at hk')),
        expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2esecond_2esecond_2eshared_eq]
      rw [exprLen_add, exprLen_mul, exprLen_leaf]
      exact valueShape_size value_h2c_2esample_2emem_2ec_5fenc_header.2
  bitViews := ⟨by simp only [isBitView, Generated.MLDSA44.Ring.Native.V2QParams.Names.mu_val,
                    value_mu_kind],
    by simp only [isBitView, Generated.MLDSA44.Ring.Native.V2QParams.Names.w1_val, value_w1_kind]⟩
  vals := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  typedCore := by
    intro v hv
    replace hv : v ∈ Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Names.names.hTypedCoreValues := hv
    simp only [Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Names.hTypedCoreValues_val, List.mem_cons,
        List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact typedCell value_h2c_2esample_2eselect_2ej_header
    · exact typedCell value_h2c_2esample_2emem_2eread_5fvalue_header
    · exact typedCell value_h2c_2esample_2emem_2eread_5forigin_header
    · exact typedCell value_h2c_2esample_2emem_2ec_5fenc_header
    · exact typedCell value_h2c_2esample_2emem_2efinal_5forigin_header
    · exact typedCell value_h2c_2esample_2emem_2eunit_header
    · exact typedCell value_h2c_2esample_2emem_2eorigin_header
  chalSucc := chal2
  chal0 := by
    rw [program.isSourceChal_iff_mem_sourceChallengeIds Generated.MLDSA44.Ring.Native.V2QParams.conditions.wellFormed,
      source_challenges]
    decide +kernel
  gammaLt := by decide
  chalR := ⟨by
    rw [program.isSourceChal_iff_mem_sourceChallengeIds Generated.MLDSA44.Ring.Native.V2QParams.conditions.wellFormed,
      source_challenges]
    decide +kernel, by decide, by decide⟩
  relReads := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact program.nodeReads_of_priv value_signature_2ew_kind _
    · exact program.nodeReads_of_priv value_signature_2eQ_kind _
    · exact program.nodeReads_of_priv value_member_2et1_kind _
    · exact program.nodeReads_of_priv value_member_2ea_5fhat_kind _
    · exact program.nodeReads_of_bound value_z_kind _
    · exact program.nodeReads_of_priv value_challenge_2ec_kind _
  chalCases j hj := by
    rw [program.isSourceChal_iff_mem_sourceChallengeIds Generated.MLDSA44.Ring.Native.V2QParams.conditions.wellFormed,
      source_challenges] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    simp only [Generated.MLDSA44.Ring.Native.V2QParams.Names.memberTableGamma_val,
      Generated.MLDSA44.Ring.Native.V2QParams.Names.signatureRChal_val,
      Generated.MLDSA44.Ring.Native.V2QParams.Names.nativeChallenges_val]
    rcases hj with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    all_goals exact .inr (.inr ⟨_, (Nat.sub_add_cancel (by decide)).symm⟩)
  chalIff j := by
    show program.IsSourceChal (j + names.nativeChallenges.base) ↔ nat.IsSourceChal j
    rw [Generated.MLDSA44.Ring.Native.V2QParams.Names.nativeChallenges_val,
      program.isSourceChal_iff_mem_sourceChallengeIds
        Generated.MLDSA44.Ring.Native.V2QParams.conditions.wellFormed,
      nat.isSourceChal_iff_mem_sourceChallengeIds Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.core.wellFormed,
      source_challenges, Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.ShapeFacts.source_challenges]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  chalShape j hj := by
    replace hj : nat.IsSourceChal j := hj
    rw [nat.isSourceChal_iff_mem_sourceChallengeIds
        Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.core.wellFormed,
      Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.ShapeFacts.source_challenges] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact ⟨challenge_h2c_2esample_2eselect_2edelta_full.2.2.2,
        challenge_h2c_2esample_2eselect_2edelta_full.2.1,
        Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.ShapeFacts.challenge_h2c_2esample_2eselect_2edelta_full.2.2.2,
        Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.ShapeFacts.challenge_h2c_2esample_2eselect_2edelta_full.2.1,
        challenge_h2c_2esample_2eselect_2edelta_full.2.2.1.trans
          Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.ShapeFacts.challenge_h2c_2esample_2eselect_2edelta_full.2.2.1.symm⟩
    · exact ⟨challenge_h2c_2esample_2emem_2edelta_full.2.2.2,
        challenge_h2c_2esample_2emem_2edelta_full.2.1,
        Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.ShapeFacts.challenge_h2c_2esample_2emem_2edelta_full.2.2.2,
        Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.ShapeFacts.challenge_h2c_2esample_2emem_2edelta_full.2.1,
        challenge_h2c_2esample_2emem_2edelta_full.2.2.1.trans
          Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.ShapeFacts.challenge_h2c_2esample_2emem_2edelta_full.2.2.1.symm⟩
  projReads := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact program.nodeReads_of_bits_priv value_h2c_2ec_5ftilde_2eout_kind value_h2c_2ec_5ftilde_2er167_2evalue_2ewords_kind _
    · exact program.nodeReads_of_bound value_z_kind _
    · exact program.nodeReads_of_priv value_h_kind _

open Generated.MLDSA44.Ring.Native.V2QParams.NativeSource (interp)

/-- **Round-by-round knowledge soundness of `Π_P₀` for `MLDSA44.Ring.Native.V2QParams`**
(`Ring.Native.rbr_of_views` at the native frontend's `sampleView` and `hashViewCore`): the
relation `Ring.Native.rel`, the extractor `Ring.Native.extractor` and the errors
`Ring.Native.ringEps` (`5143/|F_q^11|` at `member.table.gamma`, SampleInBall's `264/2^256` and
`295/2^256` at the ring's images of the native challenges). -/
theorem source_rbr_knowledge_soundness :
    RBRKnowledgeSound (rel (program := program) (F0 := RealizedProgram.fq11)
        (FH := RealizedProgram.gf256)) (program.sourceVerifier interp) extractor
      (program.eventState interp rel proj (ringEvent MLDSA44.sampleView)
        (ringEvent_use MLDSA44.sampleView)
        (sound_of_views MLDSA44.sampleView
          MLDSA44.hashViewCore))
      (program.roundError interp (ringEps (program := program) (F0 := RealizedProgram.fq11)
        (FH := RealizedProgram.gf256) MLDSA44.sampleView)) :=
  rbr_of_views MLDSA44.sampleView MLDSA44.hashViewCore

end GordieHowe.MLDSA44.Ring.Native.V2QParams
