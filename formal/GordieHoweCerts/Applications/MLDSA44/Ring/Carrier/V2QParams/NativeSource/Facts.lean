-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Native.HonestFull
public import GordieHoweCerts.Applications.MLDSA44.Native.ROMParams.Setting
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Certified
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Core
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.SourceRoleFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.NameFacts
public import GordieHoweCerts.Applications.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Honest
public import GordieHowe.Applications.MLDSA44.Frontend.QField

@[expose] public section

/-!
# Checked honest facts of the native source of `MLDSA44.Ring.Carrier.V2QParams`

The facts of the native ML-DSA-44 honest strategy's class (`GordieHowe.MLDSA44.Native.MldsaNativeHonest`)
at the native source program of the ML-DSA-44 ring carrier at the V2Q parameters
(`GordieHowe.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Program.program`), from its
generated names, shape facts, completion checks and source-role coverage, as at
`MLDSA44.Native.QROMParams` (`GordieHoweCerts/Applications/MLDSA44/Native/QROMParams/Facts.lean`):
the statement values of a key (`stmtOfKey`, `keyOf_stmtOfKey`), the committed source cells'
classes (`cell_classes`) and the instance `honest`. The realization's predicates are read from the
generated name facts (`NameFacts.realizationPreds_mem_iff`).
-/

namespace GordieHowe.MLDSA44.Native.V2QCarrierSource

open RealizedProgram
open Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names
open Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Program (program)
open Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource
open Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts
open scoped NNReal ENNReal

/-! ## The statement values of a key -/

/-- The row of a coordinate of `key.a_hat`: `(4 i + j) · 256 + k` with `n < 4096`. -/
def aRow (n : ℕ) (hn : n < 4096) : Fin _root_.MLDSA.mldsa44.k :=
  ⟨n / 1024, by change n / 1024 < 4; omega⟩

/-- The column of a coordinate of `key.a_hat`. -/
def aCol (n : ℕ) : Fin _root_.MLDSA.mldsa44.l := ⟨n / 256 % 4, Nat.mod_lt _ (by decide)⟩

/-- The spectrum index of a coordinate of `key.a_hat`. -/
def aIdx (n : ℕ) : Fin 256 := ⟨n % 256, Nat.mod_lt _ (by norm_num)⟩

/-- **The statement values of a key and a matrix**: `key.a_hat` (`names.keyAHat`) the entries of
`aHat` as naturals, `key.t1` (`names.keyT1`) the coefficients of `t1`, `tr` (`names.tr`) the bits of
`H(pk)` (`MLDSA44.PoP.Compose.trOf`), every other statement coordinate `0`. -/
def stmtOfKeyWith (pk : MLDSA44.PublicKey44)
    (aHat : _root_.MLDSA.TqMatrix _root_.MLDSA.mldsa44.k _root_.MLDSA.mldsa44.l) :
    program.Valuation interp := fun v i =>
  if h : v = names.keyAHat ∧ i < 4096 then
    RealizedProgram.castElt (a := 0) ((((aHat.get (aRow i h.2)).get (aCol i)).coeffs.get
      (aIdx i)).val : (interp 0).K)
  else if h : v = names.keyT1 ∧ i < 1024 then
    RealizedProgram.castElt (a := 0) (((pk.t1.get (⟨i / 256, by change i / 256 < 4; omega⟩ :
      Fin _root_.MLDSA.mldsa44.k)).get (aIdx i)).val : (interp 0).K)
  else if h : v = names.tr ∧ i < 512 then
    RealizedProgram.castElt (a := 1) (Bits.constBit (K := (interp 1).K)
      (MLDSA44.PoP.Compose.trOf pk ⟨i / 8, by omega⟩).toNat (i % 8))
  else 0

/-- Evaluate the statement constructor at one value coordinate. -/
theorem stmtOfKeyWith_apply (pk : MLDSA44.PublicKey44)
    (aHat : _root_.MLDSA.TqMatrix _root_.MLDSA.mldsa44.k _root_.MLDSA.mldsa44.l)
    (v i : ℕ) : stmtOfKeyWith pk aHat v i =
  if h : v = names.keyAHat ∧ i < 4096 then
    RealizedProgram.castElt (a := 0) ((((aHat.get (aRow i h.2)).get (aCol i)).coeffs.get
      (aIdx i)).val : (interp 0).K)
  else if h : v = names.keyT1 ∧ i < 1024 then
    RealizedProgram.castElt (a := 0) (((pk.t1.get (⟨i / 256, by change i / 256 < 4; omega⟩ :
      Fin _root_.MLDSA.mldsa44.k)).get (aIdx i)).val : (interp 0).K)
  else if h : v = names.tr ∧ i < 512 then
    RealizedProgram.castElt (a := 1) (Bits.constBit (K := (interp 1).K)
      (MLDSA44.PoP.Compose.trOf pk ⟨i / 8, by omega⟩).toNat (i % 8))
  else 0 := rfl


/-- **The statement values of a key** (`stmtOfKeyWith` at `Â = ExpandA(ρ)`,
`Rows.aHat`). -/
noncomputable def stmtOfKey (pk : MLDSA44.PublicKey44) : program.Valuation interp :=
  stmtOfKeyWith pk (Rows.aHat pk)

/-- A key statement uses the expanded public matrix. -/
theorem stmtOfKey_apply (pk : MLDSA44.PublicKey44) (v i : ℕ) :
    stmtOfKey pk v i = stmtOfKeyWith pk (Rows.aHat pk) v i := rfl

/-- A value read in the field it was cast to and back is itself. -/
theorem castElt_castElt {a b : ℕ} (h : b = a) (x : (interp a).K) :
    RealizedProgram.castElt (b := a) (RealizedProgram.castElt (a := a) (b := b) x) = x := by
  subst h
  simp

/-- **A key's statement holds the key's preprocessing** (`KeyOf`). -/
theorem keyOf_stmtOfKey (pk : MLDSA44.PublicKey44) : KeyOf pk (stmtOfKey pk) where
  aHat i j k := by
    have hn : ((i : ℕ) * 4 + j) * 256 + k < 4096 := by omega
    unfold aHatAt
    rw [RealizedProgram.evalE_leaf]
    unfold stmtOfKey stmtOfKeyWith
    rw [dif_pos ⟨rfl, hn⟩, castElt_castElt (by shape_decide)]
    have hr : aRow _ hn = i := Fin.ext (by simp only [aRow]; omega)
    have hc : aCol (((i : ℕ) * 4 + j) * 256 + k) = j := Fin.ext (by simp only [aCol]; omega)
    have hk : aIdx (((i : ℕ) * 4 + j) * 256 + k) = k := Fin.ext (by simp only [aIdx]; omega)
    rw [hr, hc, hk]
    exact MLDSA44.toNat_fq6_natCast (ZMod.val_lt _)
  t1 i k := by
    have hn : (i : ℕ) * 256 + k < 1024 := by omega
    unfold t1At
    rw [RealizedProgram.evalE_leaf]
    unfold stmtOfKey stmtOfKeyWith
    rw [dif_neg (fun h => absurd h.1 (by decide)), dif_pos ⟨rfl, hn⟩, castElt_castElt
        (by shape_decide)]
    have hi : (⟨((i : ℕ) * 256 + k) / 256, by change _ < 4; omega⟩ :
        Fin _root_.MLDSA.mldsa44.k) = i := Fin.ext (by simp; omega)
    have hk : aIdx ((i : ℕ) * 256 + k) = k := Fin.ext (by simp only [aIdx]; omega)
    rw [hi, hk]
    exact MLDSA44.toNat_fq6_natCast (ZMod.val_lt _)
  tr := by
    funext t
    have ht := t.isLt
    unfold trBits Falcon512.HashCircuit.wiresOfByteVec
    rw [RealizedProgram.evalE_leaf]
    unfold stmtOfKey stmtOfKeyWith
    rw [dif_neg (fun h => absurd h.1 (by decide)), dif_neg (fun h => absurd h.1 (by decide)),
        dif_pos ⟨rfl, by omega⟩,
      castElt_castElt (by shape_decide)]

/-! ## The committed source cells -/

/-- The semantic field and packing classes of the finite source-role rows. -/
@[expose] def rowClass (r : SourceRoleEntry) : Prop :=
  r.value ∈ names.nonCommittedSourceValues.map RealizedProgram.Id.val ∨
  (((r.field = 1 ∧ r.node.map (·.name) = some "GF(2^16)") ∧
    ((names.wordsOwner? r.value).isSome = true ∨
      r.value ∈ names.hWordCells.map RealizedProgram.Id.val)) ∨
   ((r.field = 1 ∧ r.node.map (·.name) = some "bit") ∧ r.value ∈ names.hBitCells.map
       RealizedProgram.Id.val)) ∨
  ((r.field = 0 ∧ r.node.map (·.name) = some "GF(p^1)") ∧ r.value ∈ AValues program)

instance (r : SourceRoleEntry) : Decidable (rowClass r) := by
  unfold rowClass
  repeat first | apply instDecidableOr | apply instDecidableAnd

theorem row_class {r : SourceRoleEntry} (hm : r ∈ SourceRoles.roles) : rowClass r := by
  have h : SourceRoles.roles.all (fun r => decide (rowClass r)) = true := by
    rw [SourceRoles.roles_eq]
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp h r hm)

theorem cell_classes : (List.range program.values.length).all (fun v =>
    !program.privCellB v || !decide (program.IsSourceValue v) ||
      (program.valueField v == 1 && (program.value v).node.map (·.name) == some "GF(2^16)" &&
        ((names.wordsOwner? v).isSome ||
          (names.hWordCells.map RealizedProgram.Id.val).contains v)) ||
      (program.valueField v == 1 && (program.value v).node.map (·.name) == some "bit" &&
        (names.hBitCells.map RealizedProgram.Id.val).contains v) ||
      (program.valueField v == 0 && (program.value v).node.map (·.name) == some "GF(p^1)" &&
        (AValues program).contains v)) = true := by
  apply List.all_eq_true.mpr
  intro v hv
  by_cases hp : program.privCellB v = true
  · by_cases hs : program.IsSourceValue v
    · have hk := kind_of_privCellB hp
      have hn : (program.value v).needsSourceRole = true := by
        simp only [Value.needsSourceRole, show (program.value v).role = .source from hs,
          decide_true, hk, Bool.true_and]
      obtain ⟨r, hr⟩ := SourceRoleFacts.rolesOk.covered v (List.mem_range.mp hv) hn
      obtain ⟨hm, hrval⟩ := sourceRoleTable_mem hr
      have he := SourceRoleFacts.rolesOk.lookup hr
      have hc := row_class hm
      have hf := he.2.2.1
      have hnode := he.2.2.2
      rw [← hrval] at hp hs hk hf hnode ⊢
      rcases hc with hx | hx | hx
      · simp only [nonCommittedSourceValues_val, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hx
        rcases hx with hx | hx | hx | hx | hx | hx
        · rw [hx, ShapeFacts.value_key_2ea_5fhat_kind] at hk; cases hk
        · rw [hx, ShapeFacts.value_key_2et1_kind] at hk; cases hk
        · rw [hx, ShapeFacts.value_tr_kind] at hk; cases hk
        · rw [hx, ShapeFacts.value_z_kind] at hk; cases hk
        · rw [hx, ShapeFacts.value_hint_2eoffset_kind] at hk; cases hk
        · rw [hx, ShapeFacts.value_hint_2eslack_kind] at hk; cases hk
      · simp only [hp, hs, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, hf, hnode]
        exact Or.inl hx
      · simp only [hp, hs, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true,
          Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem, hf, hnode]
        exact Or.inr hx
    · simp only [hp, hs, decide_false, Bool.not_false, Bool.or_true, Bool.true_or]
  · have hp' : program.privCellB v = false := Bool.eq_false_iff.mpr hp
    simp only [hp', Bool.not_false, Bool.true_or]
/-! ## The program's instance of the honest strategy's class -/

/-- **The realized program.** -/
abbrev Pg : RealizedProgram := program

/-- **The realized program's prime-subfield nodes.** -/
abbrev PN : ℕ → List String :=
  primeNodesOf Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Params.params program

/-- **The MAC realization** of `mac.equal`. -/
def macReal : MacRealization :=
  match (Pg.predicate names.macEqual).body with
  | .cross ⟨_, _, _, _, _, r⟩ => r
  | _ => default

/-! ## The program's instance of the honest strategy's class -/

theorem stmtTr (pk : MLDSA44.PublicKey44) (j : ℕ) (hj : j < 512) :
    (castElt (b := 1) (stmtOfKey pk names.tr j) : (interp 1).K) =
      Bits.constBit (MLDSA44.PoP.Compose.trOf pk ⟨j / 8, by omega⟩).toNat (j % 8) := by
  have hf : Pg.valueField names.tr = 1 := valueShape_field value_tr_header.2
  rw [stmtOfKey_apply, stmtOfKeyWith_apply]
  rw [dif_neg (fun h => absurd h.1 (by decide)), dif_neg (fun h => absurd h.1 (by decide)),
    dif_pos ⟨rfl, hj⟩]
  exact castElt_castElt_of_eq hf.symm _

theorem stmtKeyAHat (pk : MLDSA44.PublicKey44) (j : ℕ) (hj : j < 4096) :
    ∃ n : ℕ, (castElt (b := 0) (stmtOfKey pk names.keyAHat j) : (interp 0).K) = n := by
  have hf : Pg.valueField names.keyAHat = 0 := valueShape_field value_key_2ea_5fhat_header.2
  rw [stmtOfKey_apply, stmtOfKeyWith_apply]
  rw [dif_pos ⟨rfl, hj⟩]
  exact ⟨_, castElt_castElt_of_eq hf.symm _⟩

theorem stmtKeyT1 (pk : MLDSA44.PublicKey44) (j : ℕ) (hj : j < 1024) :
    ∃ n : ℕ, (castElt (b := 0) (stmtOfKey pk names.keyT1 j) : (interp 0).K) = n := by
  have hf : Pg.valueField names.keyT1 = 0 := valueShape_field value_key_2et1_header.2
  rw [stmtOfKey_apply, stmtOfKeyWith_apply]
  rw [dif_neg (fun h => absurd h.1 (by decide)), dif_pos ⟨rfl, hj⟩]
  exact ⟨_, castElt_castElt_of_eq hf.symm _⟩

/-- The program declares no statement bound. -/
theorem noBounds : Pg.declaredRanges = [] := statement_ranges

/-- **The facts of the honest strategy's class at the native source program** (`MldsaNativeHonest`),
supplied by checked facts. -/
noncomputable instance honest : Native.MldsaNativeHonest Pg RealizedProgram.fq11 gf256 where
  PN := PN
  noBounds := noBounds
  stmtOfKey := stmtOfKey
  bound := core.derivable.elim fun _ hD => hD.bound
  wellFormed := core.wellFormed
  registered := core.model.registered
  lawful := core.model.lawful
  macModel := core.model.macModel
  keyOf := keyOf_stmtOfKey
  stmtKeyAHat := stmtKeyAHat
  stmtKeyT1 := stmtKeyT1
  stmtTr := stmtTr
  checks := statement_checks
  realPreds q hq := by
    rcases (Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.NameFacts.realizationPreds_mem_iff.1
      hq).2 with ⟨_, ho⟩ | ⟨_, hv, hs⟩
    · exact Pg.inSource_of_realization ho
    · exact Pg.inSource_of_type_not_source hv hs
  preds_cover := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.preds_cover
  copies := .of_nil rfl
  aCells_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.aCells_eq
  aCellOf_roles := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.aCellOf_roles
  keyKinds := ⟨Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.value_key_2ea_5fhat_kind,
      Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.value_key_2et1_kind⟩
  a_cells := by
    intro v hv
    simp only [Native.AValues, aCells_val, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨core.wellFormed.privCellB_of_kind_priv value_h_header.1 value_h_kind, valueShape_field value_h_header.2⟩
    · exact ⟨core.wellFormed.privCellB_of_kind_priv value_challenge_2ec_header.1 value_challenge_2ec_kind, valueShape_field value_challenge_2ec_header.2⟩
    · exact ⟨core.wellFormed.privCellB_of_kind_priv value_signature_2ew_header.1 value_signature_2ew_kind, valueShape_field value_signature_2ew_header.2⟩
    · exact ⟨core.wellFormed.privCellB_of_kind_priv value_hint_2ew1_header.1 value_hint_2ew1_kind, valueShape_field value_hint_2ew1_header.2⟩
    · exact ⟨core.wellFormed.privCellB_of_kind_priv value_hint_2enonpositive_header.1 value_hint_2enonpositive_kind, valueShape_field value_hint_2enonpositive_header.2⟩
    · exact ⟨core.wellFormed.privCellB_of_kind_priv
        value_z_2edigit_2elow_header.1 value_z_2edigit_2elow_kind,
        valueShape_field value_z_2edigit_2elow_header.2⟩
    · exact ⟨core.wellFormed.privCellB_of_kind_priv
        value_z_2edigit_2ehigh_header.1 value_z_2edigit_2ehigh_kind,
        valueShape_field value_z_2edigit_2ehigh_header.2⟩
    · exact ⟨core.wellFormed.privCellB_of_kind_priv
        value_hint_2eoffset_2edigit_2elow_header.1 value_hint_2eoffset_2edigit_2elow_kind,
        valueShape_field value_hint_2eoffset_2edigit_2elow_header.2⟩
    · exact ⟨core.wellFormed.privCellB_of_kind_priv
        value_hint_2eoffset_2edigit_2ehigh_header.1 value_hint_2eoffset_2edigit_2ehigh_kind,
        valueShape_field value_hint_2eoffset_2edigit_2ehigh_header.2⟩
    · exact ⟨core.wellFormed.privCellB_of_kind_priv
        value_hint_2eslack_2edigit_2elow_header.1 value_hint_2eslack_2edigit_2elow_kind,
        valueShape_field value_hint_2eslack_2edigit_2elow_header.2⟩
    · exact ⟨core.wellFormed.privCellB_of_kind_priv
        value_hint_2eslack_2edigit_2ehigh_header.1 value_hint_2eslack_2edigit_2ehigh_kind,
        valueShape_field value_hint_2eslack_2edigit_2ehigh_header.2⟩
  z_kind := ⟨_, _, rfl, Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.value_z_kind⟩
  offset_kind := ⟨_, _, rfl,
      Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.value_hint_2eoffset_kind⟩
  slack_kind := ⟨_, _, rfl, Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.value_hint_2eslack_kind⟩
  a_bound := by
    refine ⟨valueShape_field value_z_header.2, valueShape_field value_hint_2eoffset_header.2, valueShape_field value_hint_2eslack_header.2, value_z_header.1, value_hint_2eoffset_header.1, value_hint_2eslack_header.1, ?_, valueShape_size value_h_header.2, valueShape_size value_challenge_2ec_header.2, valueShape_size value_signature_2ew_header.2, valueShape_size value_hint_2ew1_header.2, valueShape_size value_hint_2enonpositive_header.2, valueShape_size value_z_2ecompletion_2elow_header.2, valueShape_size value_z_2ecompletion_2ehigh_header.2, valueShape_size value_range_2estatic_3aA_2e512_header.2⟩
    intro v hv
    simp only [zDigits_val, hintOffsetDigits_val, hintSlackDigits_val, List.cons_append,
      List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl
    · exact valueShape_size value_z_2edigit_2elow_header.2
    · exact valueShape_size value_z_2edigit_2ehigh_header.2
    · exact valueShape_size value_hint_2eoffset_2edigit_2elow_header.2
    · exact valueShape_size value_hint_2eoffset_2edigit_2ehigh_header.2
    · exact valueShape_size value_hint_2eslack_2edigit_2elow_header.2
    · exact valueShape_size value_hint_2eslack_2edigit_2ehigh_header.2
  predicates_length := predicates_length
  macEqualRight_len := by
    have he : Pg.expr names.macEqualRight = _ := expr_mac_2eequal_2eshape_2eright_eq
    have hk : Pg.expr names.macEqualRight ≠ default := by
      rw [he]
      decide
    rw [exprLen_ref core.wellFormed.refsOrdered (expr_lt_of_ne_default hk),
      he, exprLen_reindex]
    decide
  macReal := macReal
  macEqual_body := by
    simp only [macEqual_val, macEqualLeft_val, macEqualRight_val, domainH_val, domainA_val]
    obtain ⟨c, h⟩ := PredBody.exists_real_of_eq_cross Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.predicate_mac_2eequal_body
    have hm : macReal = c := by simp only [macReal, Pg, macEqual_val, h]
    rw [h, hm]
  crossOperands := by
    simp only [macEqualLeft_val, macEqualRight_val, domainH_val, domainA_val]
    apply crossOperandsB_of_operands
    intro p hp dx x dy y k real hb
    obtain ⟨q, hq, hqp⟩ := exists_index_of_mem hp
    have hc : (Pg.predicate q).body.isCross = true := by rw [hqp, hb]; rfl
    have hm := mem_crossPredicateIds_iff.mpr ⟨hq, hc⟩
    rw [cross_predicates] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    subst q
    obtain ⟨r, hr⟩ := PredBody.exists_real_of_eq_cross predicate_mac_2eequal_body
    rw [hqp, hb] at hr
    cases hr
    exact ⟨rfl, rfl, rfl, rfl⟩
  cell_classes := cell_classes

end GordieHowe.MLDSA44.Native.V2QCarrierSource
