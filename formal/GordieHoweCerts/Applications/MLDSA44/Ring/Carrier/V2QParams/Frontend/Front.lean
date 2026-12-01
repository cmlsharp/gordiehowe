-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts

public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.Frontend.Basic
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.ShapeFacts
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.Frontend.Embed
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.Frontend.RelationFacts
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.Frontend.Table
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Frontend.Basic
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Frontend.Shape
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource.Frontend.Basic
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.Certified
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.Names

@[expose] public section

/-!
# GordieHowe frontend: `MLDSA44.Ring.Carrier.V2QParams`, the frontend's facts and its soundness

The program facts of the ML-DSA-44 ring carrier's frontend at the V2Q parameters
(`GordieHowe.Generated.MLDSA44.Ring.Carrier.V2QParams.Program.program`, fields Goldilocks⁴ and
`GF(2^256)`), decided here: `Native.MldsaRingStmt` (`ring.keys`, `ring.mu`; the frontend does not
read `ring.tr`), `MldsaCarrierFront` (the record, `member.mu`, the crossing `mac.equal` of the
shared expressions `mac.equal.shape.left` and `mac.equal.shape.right`), the native program's
`MldsaHSample`, `MldsaHHashCore`, `MldsaHConsts` and `MldsaHConstsSelect` at the native program
whose domain `H` core the carrier holds, and the emulated program's `MldsaEAlgebra` (with its native
program's `MldsaHHash`, `MldsaHSample`, `MldsaHConsts`) at the emulated program whose domain `A`
gadgets the carrier holds. With the native frontend's hash view (`MLDSA44.hashViewCore`) and
SampleInBall's view (`MLDSA44.sampleView`, at the native program at the V2Q parameters),
`source_rbr_knowledge_soundness` is the frontend's round-by-round knowledge soundness of `Π_P₀`
(`Ring.Carrier.rbr_of_views`).
-/

namespace GordieHowe.MLDSA44.Ring.Carrier.V2QParams

open Generated.MLDSA44.Ring.Carrier.V2QParams.Names (names)
open Generated.MLDSA44.Ring.Carrier.V2QParams.Program RealizedProgram IOP
open Generated.MLDSA44.Ring.Carrier.V2QParams.ShapeFacts

/-- The carrier at the V2Q parameters has the statement values' facts. -/
instance : Native.MldsaRingStmt program where
  keysKind := Generated.MLDSA44.Ring.Carrier.V2QParams.ShapeFacts.value_ring_2ekeys_kind
  muKind := Generated.MLDSA44.Ring.Carrier.V2QParams.ShapeFacts.value_ring_2emu_kind
  fields := ⟨RealizedProgram.valueShape_field
      Generated.MLDSA44.Ring.Carrier.V2QParams.ShapeFacts.value_ring_2ekeys_header.2,
    RealizedProgram.valueShape_field
      Generated.MLDSA44.Ring.Carrier.V2QParams.ShapeFacts.value_ring_2emu_header.2⟩
  keys_ne := by decide

/-- The native program the carrier holds has SampleInBall's facts. -/
instance : MLDSA44.MldsaHSample (CarrierHEmbed.nat program) :=
  inferInstanceAs (MLDSA44.MldsaHSample nat)

/-- The native program the carrier holds has the hash core's facts. -/
instance : MLDSA44.MldsaHHashCore (CarrierHEmbed.nat program) :=
  inferInstanceAs (MLDSA44.MldsaHHashCore nat)

/-- The native program the carrier holds has the memory check's constants in `GF(2^256)`. -/
instance : MLDSA44.MldsaHConsts (CarrierHEmbed.nat program)
    RealizedProgram.gf256 :=
  inferInstanceAs (MLDSA44.MldsaHConsts nat RealizedProgram.gf256)

/-- The native program the carrier holds has the selection's constants in `GF(2^256)`. -/
instance : MLDSA44.MldsaHConstsSelect (CarrierHEmbed.nat program)
    RealizedProgram.gf256 :=
  inferInstanceAs (MLDSA44.MldsaHConstsSelect nat RealizedProgram.gf256)

/-- The emulated program the carrier holds has domain `A`'s facts. -/
instance : Emulated.MldsaEAlgebra (CarrierAEmbed.emu program) :=
  inferInstanceAs (Emulated.MldsaEAlgebra emu)

/-- The emulated program's native program has the hash's facts. -/
instance : MLDSA44.MldsaHHash
    (Emulated.MldsaEmbed.nat (CarrierAEmbed.emu program)) :=
  inferInstanceAs (MLDSA44.MldsaHHash (Emulated.MldsaEmbed.nat emu))

/-- The emulated program's native program has SampleInBall's facts. -/
instance : MLDSA44.MldsaHSample
    (Emulated.MldsaEmbed.nat (CarrierAEmbed.emu program)) :=
  inferInstanceAs (MLDSA44.MldsaHSample (Emulated.MldsaEmbed.nat emu))

/-- The emulated program's native program has the memory check's constants in `GF(2^256)`. -/
instance : MLDSA44.MldsaHConsts
    (Emulated.MldsaEmbed.nat (CarrierAEmbed.emu program)) RealizedProgram.gf256 :=
  inferInstanceAs
    (MLDSA44.MldsaHConsts (Emulated.MldsaEmbed.nat emu) RealizedProgram.gf256)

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

/-- **Where the renamings put the values and shared expressions the frontend reads**, at this
carrier: the native `μ`, `w1`, decoded support and sign and `c̃'` are the carrier's `mu`, `w1`,
the crossing's support and sign parts and `h2c.c_tilde.out`. -/
theorem σH_names :
    (CarrierHEmbed.σ program).val (CarrierHEmbed.natNames (program := program)).muOut = names.mu ∧
    (CarrierHEmbed.σ program).val (CarrierHEmbed.natNames (program := program)).w1 = names.w1 ∧
    (CarrierHEmbed.σ program).ref (CarrierHEmbed.natNames (program := program)).decodedSupport =
      names.macEqualSupport ∧
    (CarrierHEmbed.σ program).ref (CarrierHEmbed.natNames (program := program)).decodedSign =
      names.macEqualSignShared ∧
    (CarrierHEmbed.σ program).val (CarrierHEmbed.natNames (program := program)).cTildeOut =
      names.cTildeOut := by
  decide +kernel

/-- **Where the renaming of domain `A` puts the emulated values the frontend reads.** -/
theorem σA_names :
    (CarrierAEmbed.σ program).val (CarrierAEmbed.emuNames (program := program)).z = names.z ∧
    (CarrierAEmbed.σ program).val (CarrierAEmbed.emuNames (program := program)).h = names.h ∧
    (CarrierAEmbed.σ program).val (CarrierAEmbed.emuNames (program := program)).challengeC =
      names.challengeC ∧
    (CarrierAEmbed.σ program).val (CarrierAEmbed.emuNames (program := program)).signatureW =
      names.signatureW ∧
    (CarrierAEmbed.σ program).val (CarrierAEmbed.emuNames (program := program)).hintW1 =
      names.hintW1 := by
  decide +kernel

-- The `decide +kernel` checks of this instance decide closed goals about literals: the names
-- (`…_val`) and the named generated facts (`…_kind`, `expr_…_eq`) are rewritten into them first.
/-- The carrier at the V2Q parameters has the frontend's facts. -/
instance : MldsaCarrierFront program where
  valsA := σA_names
  shape := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  domains := ⟨Generated.MLDSA44.Ring.Carrier.V2QParams.conditions.fieldTable.domainField_eq 0 (by decide),
    Generated.MLDSA44.Ring.Carrier.V2QParams.conditions.fieldTable.domainField_eq 1 (by decide)⟩
  exprsLt := by rw [exprs_length]; decide
  exprMuPadded :=
    Generated.MLDSA44.Ring.Carrier.V2QParams.ShapeFacts.expr_member_2eselect_2eshape_2eleft_2efirst_2esecond_2esecond_2efirst_2efirst_2efirst_2eshared_2efirst_2esecond_2efirst_2efirst_eq
  exprRecord :=
    Generated.MLDSA44.Ring.Carrier.V2QParams.ShapeFacts.expr_member_2eselect_2eshape_2eleft_2efirst_2esecond_2esecond_2efirst_2efirst_2efirst_eq
  muSize := RealizedProgram.valueShape_size Generated.MLDSA44.Ring.Carrier.V2QParams.ShapeFacts.value_member_2emu_header.2
  muBool := by
    obtain ⟨t, ht⟩ := predicate_member_2emu_2eboolean_body
    refine ⟨?_, predicate_member_2emu_2eboolean_role.1,
      program.inSource_of_type predicate_member_2emu_2eboolean_role.2
        (valueShape_role value_member_2emu_header.2)⟩
    rw [Generated.MLDSA44.Ring.Carrier.V2QParams.Names.memberMuBoolean_val, ht]
    rfl
  cross := ⟨Generated.MLDSA44.Ring.Carrier.V2QParams.ShapeFacts.predicate_mac_2eequal_role.1,
    program.inSource_of_source Generated.MLDSA44.Ring.Carrier.V2QParams.ShapeFacts.predicate_mac_2eequal_role.2,
    ⟨_, Generated.MLDSA44.Ring.Carrier.V2QParams.ShapeFacts.predicate_mac_2eequal_body⟩⟩
  exprH := by
    rw [σH_names.1, σH_names.2.1, σH_names.2.2.1]
    exact ⟨names.macEqualLeftIdx,
      Generated.MLDSA44.Ring.Carrier.V2QParams.ShapeFacts.expr_mac_2eequal_2eshape_2eleft_eq,
      macEqualLeftIdx_lo, macEqualLeftIdx_even, macEqualLeftIdx_odd⟩
  exprSign := by
    rw [σH_names.2.2.2.1]
    exact Generated.MLDSA44.Ring.Carrier.V2QParams.ShapeFacts.expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2esecond_2esecond_eq
  exprA := ⟨names.macEqualRightIdx,
    Generated.MLDSA44.Ring.Carrier.V2QParams.ShapeFacts.expr_mac_2eequal_2eshape_2eright_eq,
    fun t ht => by rw [macEqualRightIdx_eq, IndexMap.entry_step_one ht, Nat.zero_add]⟩
  lens := by
    rw [σH_names.1, σH_names.2.1, σH_names.2.2.1]
    have hk : program.expr names.macEqualLeft ≠ default := by
      rw [Generated.MLDSA44.Ring.Carrier.V2QParams.Names.macEqualLeft_val,
        expr_mac_2eequal_2eshape_2eleft_eq]
      decide +kernel
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [exprLen_ref Generated.MLDSA44.Ring.Carrier.V2QParams.conditions.wellFormed.refsOrdered
          (expr_lt_of_ne_default hk),
        Generated.MLDSA44.Ring.Carrier.V2QParams.Names.macEqualLeft_val,
        expr_mac_2eequal_2eshape_2eleft_eq,
        exprLen_reindex]
      decide +kernel
    · rw [Generated.MLDSA44.Ring.Carrier.V2QParams.Names.mu_val]; exact valueShape_size
        value_mu_header.2
    · rw [Generated.MLDSA44.Ring.Carrier.V2QParams.Names.w1_val]; exact valueShape_size
        value_w1_header.2
    · have hk' : program.expr names.macEqualSupport ≠ default := by
        rw [Generated.MLDSA44.Ring.Carrier.V2QParams.Names.macEqualSupport_val,
          expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2esecond_2efirst_eq]
        decide +kernel
      rw [exprLen_ref Generated.MLDSA44.Ring.Carrier.V2QParams.conditions.wellFormed.refsOrdered
          (expr_lt_of_ne_default hk'),
        Generated.MLDSA44.Ring.Carrier.V2QParams.Names.macEqualSupport_val,
        expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2esecond_2efirst_eq,
        exprLen_add, exprLen_leaf]
      exact valueShape_size value_h2c_2esample_2emem_2ec_5fenc_header.2
    · have hk' : program.expr names.macEqualSignShared ≠ default := by
        rw [Generated.MLDSA44.Ring.Carrier.V2QParams.Names.macEqualSignShared_val,
          expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2esecond_2esecond_2eshared_eq]
        decide +kernel
      have hk'' : program.expr names.macEqualSign ≠ default := by
        rw [Generated.MLDSA44.Ring.Carrier.V2QParams.Names.macEqualSign_val,
          expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2esecond_2esecond_eq]
        decide +kernel
      rw [exprLen_ref Generated.MLDSA44.Ring.Carrier.V2QParams.conditions.wellFormed.refsOrdered
          (expr_lt_of_ne_default hk''),
        Generated.MLDSA44.Ring.Carrier.V2QParams.Names.macEqualSign_val,
        expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2esecond_2esecond_eq,
        exprLen_ref Generated.MLDSA44.Ring.Carrier.V2QParams.conditions.wellFormed.refsOrdered
          (expr_lt_of_ne_default (by
            rwa [Generated.MLDSA44.Ring.Carrier.V2QParams.Names.macEqualSignShared_val] at hk')),
        expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2esecond_2esecond_2eshared_eq]
      rw [exprLen_add, exprLen_mul, exprLen_leaf]
      exact valueShape_size value_h2c_2esample_2emem_2ec_5fenc_header.2
    · exact valueShape_size value_hint_2ew1_header.2
  bitViews := by
    rw [σH_names.1, σH_names.2.1]
    exact ⟨by simp only [isBitView, Generated.MLDSA44.Ring.Carrier.V2QParams.Names.mu_val,
                value_mu_kind],
      by simp only [isBitView, Generated.MLDSA44.Ring.Carrier.V2QParams.Names.w1_val,
           value_w1_kind]⟩
  chalSucc := chal2H
  chal0 := by
    rw [program.isSourceChal_iff_mem_sourceChallengeIds Generated.MLDSA44.Ring.Carrier.V2QParams.conditions.wellFormed,
      source_challenges]
    decide +kernel
  chal1 := by
    rw [program.isSourceChal_iff_mem_sourceChallengeIds Generated.MLDSA44.Ring.Carrier.V2QParams.conditions.wellFormed,
      source_challenges]
    decide +kernel
  chalsLt := by decide
  chalCases j hj := by
    rw [program.isSourceChal_iff_mem_sourceChallengeIds Generated.MLDSA44.Ring.Carrier.V2QParams.conditions.wellFormed,
      source_challenges] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    simp only [Generated.MLDSA44.Ring.Carrier.V2QParams.Names.memberTableGamma_val,
      Generated.MLDSA44.Ring.Carrier.V2QParams.Names.signatureRChal_val,
      Generated.MLDSA44.Ring.Carrier.V2QParams.Names.nativeChallenges_val]
    rcases hj with rfl | rfl | rfl | rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    all_goals exact .inr (.inr ⟨_, (Nat.sub_add_cancel (by decide)).symm⟩)
  chalIff j := by
    show program.IsSourceChal (j + names.nativeChallenges.base) ↔ nat.IsSourceChal j
    rw [Generated.MLDSA44.Ring.Carrier.V2QParams.Names.nativeChallenges_val,
      program.isSourceChal_iff_mem_sourceChallengeIds
        Generated.MLDSA44.Ring.Carrier.V2QParams.conditions.wellFormed,
      nat.isSourceChal_iff_mem_sourceChallengeIds Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.core.wellFormed,
      source_challenges, Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.source_challenges]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    omega
  chalShape j hj := by
    replace hj : nat.IsSourceChal j := hj
    rw [nat.isSourceChal_iff_mem_sourceChallengeIds
        Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.core.wellFormed,
      Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.source_challenges] at hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
    rcases hj with rfl | rfl
    · exact ⟨challenge_h2c_2esample_2eselect_2edelta_full.2.2.2,
        challenge_h2c_2esample_2eselect_2edelta_full.2.1,
        Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.challenge_h2c_2esample_2eselect_2edelta_full.2.2.2,
        Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.challenge_h2c_2esample_2eselect_2edelta_full.2.1,
        challenge_h2c_2esample_2eselect_2edelta_full.2.2.1.trans
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.challenge_h2c_2esample_2eselect_2edelta_full.2.2.1.symm⟩
    · exact ⟨challenge_h2c_2esample_2emem_2edelta_full.2.2.2,
        challenge_h2c_2esample_2emem_2edelta_full.2.1,
        Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.challenge_h2c_2esample_2emem_2edelta_full.2.2.2,
        Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.challenge_h2c_2esample_2emem_2edelta_full.2.1,
        challenge_h2c_2esample_2emem_2edelta_full.2.2.1.trans
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.challenge_h2c_2esample_2emem_2edelta_full.2.2.1.symm⟩
  projReads := by
    rw [σH_names.2.2.2.2]
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl
    · exact program.nodeReads_of_bits_priv value_h2c_2ec_5ftilde_2eout_kind value_h2c_2ec_5ftilde_2er167_2evalue_2ewords_kind _
    · exact program.nodeReads_of_bound value_z_kind _
    · exact program.nodeReads_of_priv value_h_kind _
  relReads := by
    intro v hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact program.nodeReads_of_bound value_signature_2ew_kind _
    · exact program.nodeReads_of_bound value_signature_2erelation_2eq_kind _
    · exact program.nodeReads_of_priv value_signature_2eQ_kind _
    · exact program.nodeReads_of_priv value_member_2et1_kind _
    · exact program.nodeReads_of_priv value_member_2ea_5fhat_kind _
    · exact program.nodeReads_of_bound value_z_kind _
    · exact program.nodeReads_of_priv value_challenge_2ec_kind _

open Generated.MLDSA44.Ring.Carrier.V2QParams.EmulatedSource (interp)

/-- **Round-by-round knowledge soundness of `Π_P₀` for `MLDSA44.Ring.Carrier.V2QParams`**
(`Ring.Carrier.rbr_of_views` at the native frontend's `sampleView` and `hashViewCore`): the relation
`Ring.Carrier.rel`, the extractor `Ring.Carrier.extractor` and the errors `Ring.Carrier.ringEps`
(`5143/|Goldilocks⁴|` at `member.table.gamma`, `2040/|Goldilocks⁴|` at `signature.r`, SampleInBall's
`264/2^256` and `295/2^256` at the carrier's images of the native challenges). -/
theorem source_rbr_knowledge_soundness :
    RBRKnowledgeSound (rel (program := program) (F0 := RealizedProgram.gold4)
        (FH := RealizedProgram.gf256)) (program.sourceVerifier interp) extractor
      (program.eventState interp rel proj (ringEvent MLDSA44.sampleView)
        (ringEvent_use MLDSA44.sampleView)
        (sound_of_views MLDSA44.sampleView
          MLDSA44.hashViewCore))
      (program.roundError interp (ringEps (program := program) (F0 := RealizedProgram.gold4)
        (FH := RealizedProgram.gf256) MLDSA44.sampleView)) :=
  rbr_of_views MLDSA44.sampleView MLDSA44.hashViewCore

end GordieHowe.MLDSA44.Ring.Carrier.V2QParams
