-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Completeness.Roles
public import GordieHoweCerts.Applications.Falcon512.Native.HonestAlgebra
public import GordieHowe.Language.Honest.Exec
public import GordieHowe.Language.Completeness.Execution

@[expose] public section

/-!
# GordieHowe: the honest execution of a native Falcon program

The execution of the source program of a native Falcon program (`GordieHowe.RealizedProgram.SourceExecution`): the honest
valuation of the source values (`honestVal`: the hash's inputs `hashVal`, the selection's `selVal`,
domain `A`'s `algVal`), the source predicates and node types at the source environment
(`source_sat`, `source_crossBits`) and the execution (`sourceExecution`) at the program's honest
roles (`GordieHowe.RealizedProgram.HonestRoles`), from which
`GordieHowe.RealizedProgram.HonestStrategy.ofCompletionReady` builds the honest strategy. Generic in the program
(`FalconHonestFull`: the crossing's operands, the realization's predicates and the committed cells'
classes, decided per program) and the fields.
-/

namespace GordieHowe.Falcon512.Native

open GordieHowe.Bits RealizedProgram
open Norm (FalconNorm FalconNormHonest NormIn)

/-! ## The honest valuation -/

/-- **An honest input of a native Falcon program**: a message of at most `32` bytes, its key, nonce,
samples and signature (`Falcon512.PoP.HonestInput`). -/
structure HonestIn where
  /-- The message length. -/
  L : ℕ
  /-- At most `32` bytes. -/
  hL : L ≤ 32
  /-- The input. -/
  y : Falcon512.PoP.HonestInput L
  /-- The input is valid (`HonestInput.Valid`: bytes, the implemented sampler succeeds within its
  `717` candidates, the signature verifies at the key, its payload encodes). -/
  valid : y.Valid

/-- **The Falcon-512 relation at the key, at the supported signatures**: the witness is a message
of some length `L ≤ 32` and a signature on it in `Falcon512.PoP.relSupported L` (the signature
verifies and its `HashToPoint` succeeds within the H circuit's `717` samples). It lies within
the relation at the key `keyWitRel`; the excluded fraction of hash streams is at most `2^-256`
(`Falcon512.unsupportedFraction_le`). -/
abbrev keySupportedRel :
    Set (_root_.Falcon.PublicKey _root_.Falcon.Concrete.params512 × VarWitness) :=
  {p | (p.1, p.2.2) ∈ Falcon512.PoP.relSupported p.2.1}

/-- **The honest input of a pair of `keySupportedRel`**: the witness's message length and the
honest input `Falcon512.PoP.HonestInput.ofWitness` of the key and the witness, valid by
`Falcon512.PoP.HonestInput.valid_ofWitness`.

Running time: that of `Falcon512.PoP.HonestInput.ofWitness`. -/
def HonestIn.ofRel (pk : _root_.Falcon.PublicKey _root_.Falcon.Concrete.params512)
    (w : VarWitness) (h : (pk, w) ∈ keySupportedRel) : HonestIn :=
  ⟨w.1, Nat.lt_succ_iff.mp w.1.isLt, Falcon512.PoP.HonestInput.ofWitness pk w.2,
    Falcon512.PoP.HonestInput.valid_ofWitness h⟩

set_option linter.unusedSectionVars false

variable {program : RealizedProgram} [N : FalconNNames program] [FalconNNamesFacts program]
  [FalconACore program] [Norm.FalconNorm program] [Norm.FalconNormHonest program]
  [FalconAHonest program] {FH FA : FieldInterp} [HField FH] [AField FA] [FalconHBase program]

set_option hygiene false in
local notation "interp" => falconInterpOf FH FA

variable (program FH FA) in
/-- **The honest relation**: the statement is the input's key's (`stmtOf`). -/
def relH : Set (program.Valuation interp × HonestIn) :=
  {p | p.1 = stmtOf p.2.y.pk}

variable [FalconHHonest program] [FalconHSelHonest program] [FalconHConsts program FH]
  [FalconSelField program FH FA]

variable (program FH FA) in
/-- **The honest source values** of an honest input (`hashVal`, `selVal`, `algVal`); `0` for every
other value (the realization's values are generated, `RealizedProgram.genCommitted`).

Running time: computing these values takes eleven Keccak-f permutations, one negacyclic product, and a
constant number of digit operations per coefficient. This running time is argued here, not proved in
Lean. -/
-- spec-side
def honestVal (i : HonestIn) (v j : ℕ) : (interp (program.valueField v)).K :=
  if IsHashValue (program := program) v then hashVal i.y v j
  else if v ∈ SelCells program then selVal program FH FA i.y v j
  else if v ∈ NormValues program then algVal program i.y v j
  else 0

/-- **The norm's values are none of the hash's and none of the selection's.** -/
class FalconHValues (program : RealizedProgram) [N : FalconNNames program] : Prop where
  not_hash_norm : ∀ v ∈ NormValues program, ¬ IsHashValue (program := program) v ∧
    v ∉ SelCells program

variable [FalconHValues program]

theorem honestVal_hash (i : HonestIn) : ∀ v, IsHashValue (program := program) v →
    honestVal program FH FA i v = hashVal i.y v :=
  fun v hv => funext fun j => by unfold honestVal; rw [if_pos hv]

theorem honestVal_sel (i : HonestIn) : ∀ v ∈ SelCells program,
    honestVal program FH FA i v = selVal program FH FA i.y v :=
  fun v hv => funext fun j => by
    unfold honestVal
    rw [if_neg (FalconHNamesFacts.selCells_notHash (program := program) v hv), if_pos hv]

theorem honestVal_norm (i : HonestIn) : ∀ v ∈ NormValues program,
    honestVal program FH FA i v = algVal program i.y v :=
  fun v hv => funext fun j => by
    unfold honestVal
    rw [if_neg (FalconHValues.not_hash_norm (program := program) v hv).1,
      if_neg (FalconHValues.not_hash_norm (program := program) v hv).2, if_pos hv]


/-! ## The program facts -/

variable (program) in
/-- **The program facts of the honest strategy** (each program instantiates them from its generated
facts): the statement bound `hhat < q`, the operands of every cross-field `equal` (the selection's
raw view and `c_A`), the realization's predicates (no source predicates, and no field-form row but
the signature equation's), one draw of the selection, and the committed source cells' classes. The
program-wide facts every honest strategy reads are the honest roles
(`RealizedProgram.HonestRoles`). -/
class FalconHonestFull (PN : outParam (ℕ → List String)) where
  /-- The program's one statement bound: the key's entries `statement.hhat` below `q`. -/
  bounds : program.declaredRanges = [((N.statementHhat : ℕ), 12289)]
  /-- Every cross-field `equal` crosses the raw view of domain `H` and `c_A` of domain `A`. -/
  crossOperands : program.crossOperandsB 0 (.leaf N.selectRaw) 1 (.leaf N.crossingCA) = true
  /-- The realization's predicates are no source predicates, and none but the signature equation's
  realized row is a field-form row. -/
  realPreds : ∀ q ∈ N.realizationPreds.map Id.val, q ≠ N.signatureEquationRealized →
    program.inSource (program.predicate q) = false ∧ program.fieldRowRealB q = false
  /-- The program draws the selection's challenge once (the V1 profiles). -/
  secondDrawPreds_nil : N.secondDrawPreds = []
  /-- The program's number of predicates. -/
  predicates_length : program.predicates.length = N.predicateCount
  /-- The statement's one member check: the key below `q`. -/
  checks_list : program.statement.checks = [⟨"hhat", 0, 1024, "falcon_key_canonical", [12289]⟩]
  /-- The committed source cells' classes. -/
  cell_classes : (List.range program.values.length).all (fun v =>
    !program.privCellB v || !decide (program.IsSourceValue v) ||
      (program.valueField v == 0 && (program.value v).node.map (·.name) == some "GF(2^16)" &&
        (v == N.shakeStateWords || (N.wordsOwner? v).isSome || v == N.selectRawWords ||
          v == N.selectCount)) ||
      (program.valueField v == 0 && (program.value v).node.map (·.name) == some "bit" &&
        [(N.nonce : ℕ), N.message, N.messageInMessage, N.selectFull].contains v) ||
      (program.valueField v == 1 && (program.value v).node.map (·.name) == some "GF(p^1)" &&
        (NormValues program).contains v)) = true


open FalconHonestFull

variable {PN : ℕ → List String} [hfull : FalconHonestFull program PN]
include hfull

/-! ## The source predicates at the honest values -/

section Holds

variable (i : HonestIn) {x : program.Valuation interp} {c : ∀ k, (program.layout interp).Ch k}
  {π : (program.layout interp).Pads}

/-- **Every source predicate, and the field-form signature equation's row, hold** at the source
environment of the honest values: the hash (`shake_holds_honest`), the
selection (`select_holds`), the norm, the signature, the encoding and the crossing
(`GordieHoweCerts/Applications/Falcon512/Native/HonestAlgebra.lean`). -/
theorem source_holds (hv : i.y.Valid) (hx : x = stmtOf i.y.pk) {q : ℕ}
    (hq : q < program.predicates.length)
    (hs : program.inSource (program.predicate q) = true ∨ program.fieldRowRealB q = true) :
    program.HoldsAt (program.srcEnv interp x (honestVal program FH FA i) c π)
      (program.predicate q).body := by
  have hh := honestVal_hash (program := program) (FH := FH) (FA := FA) i
  have hsel := honestVal_sel (program := program) (FH := FH) (FA := FA) i
  have hn := honestVal_norm (program := program) (FH := FH) (FA := FA) i
  have hk : keyOf x = some i.y.pk := by rw [hx]; exact keyOf_stmtOf _
  by_cases hE : q = N.signatureEquationRealized
  · subst hE
    exact sigE_honest hv hx hn
  rcases FalconHNamesFacts.preds_cover (program := program) q
      ((FalconHonestFull.predicates_length (program := program) (PN := PN)) ▸ hq) with
      hH | hS | rfl | hR | hA | hD
  · exact shake_holds_honest i.hL hh hH
  · obtain ⟨s1, s2, s3, s4⟩ := select_holds (x := x) (c := c) (π := π) i.hL hv hh hsel
    rw [FalconHNamesFacts.selectPreds_eq (program := program)] at hS
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl | rfl
    · exact s1
    · exact s2
    · exact s3
    · exact s4
  · exact cross_honest hsel hn
  · obtain ⟨h1, h2⟩ := FalconHonestFull.realPreds (program := program) (PN := PN) q hR hE
    rcases hs with hs | hs
    · rw [h1] at hs; cases hs
    · rw [h2] at hs; cases hs
  · by_cases hC : q = N.crossingCABoolean
    · subst hC
      exact cABool_honest hn
    by_cases hSig : q = N.signatureEquationSource
    · subst hSig
      exact sig_honest hv hk hn
    have hN := norm_honest (x := x) (c := c) (π := π) hv hn
    rw [FalconNNamesFacts.aSourcePreds_eq (program := program)] at hA
    simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact absurd rfl hC
      | exact absurd rfl hSig
      | exact hN _ (by simp)
  · rw [FalconHonestFull.secondDrawPreds_nil (program := program) (PN := PN)] at hD
    simp only [List.map_nil, List.not_mem_nil] at hD

end Holds


/-! ## The crossing's operands -/

section Mac

variable (i : HonestIn) {x : program.Valuation interp} {c : ∀ k, (program.layout interp).Ch k}
  {π : (program.layout interp).Pads}

/-- **The crossing's operands read bits** at the honest values: the selection's raw view in domain
`H` and `c_A` in domain `A`. -/
theorem cross_bits :
    (∀ j < program.exprLen (.leaf N.selectRaw),
      program.evalWith (program.reader (program.srcEnv interp x (honestVal program FH FA i) c π)) 0
        (.leaf N.selectRaw) j = 0 ∨
      program.evalWith (program.reader (program.srcEnv interp x (honestVal program FH FA i) c π)) 0
        (.leaf N.selectRaw) j = 1) ∧
    ∀ j < program.exprLen (.leaf N.crossingCA),
      program.evalWith (program.reader (program.srcEnv interp x (honestVal program FH FA i) c π)) 1
        (.leaf N.crossingCA) j = 0 ∨
      program.evalWith (program.reader (program.srcEnv interp x (honestVal program FH FA i) c π)) 1
        (.leaf N.crossingCA) j = 1 := by
  have hsel := honestVal_sel (program := program) (FH := FH) (FA := FA) i
  have hn := honestVal_norm (program := program) (FH := FH) (FA := FA) i
  have hsz : program.exprLen (.leaf N.selectRaw) = 8192 := by
    rw [RealizedProgram.exprLen_leaf]; exact (FalconACore.raw_facts (program := program)).2.1
  have hszy : program.exprLen (.leaf N.crossingCA) = 8192 := by
    rw [RealizedProgram.exprLen_leaf]; exact FalconAHonest.sizes_H (program := program)
  refine ⟨fun j hj => ?_, fun j hj => ?_⟩
  · rw [hsz] at hj
    unfold RealizedProgram.evalWith
    rw [FalconHBase.domainField0 (program := program)]
    rw [raw_honest hsel hj]
    rcases (show hNat program i.y N.crossingCA j = 0 ∨ hNat program i.y N.crossingCA j = 1 by
      have := hNat_cA_lt (program := program) (y := i.y) j; omega) with h0 | h0 <;> rw [h0] <;> simp
  · rw [hszy] at hj
    unfold RealizedProgram.evalWith
    rw [FalconACore.domainField1 (program := program)]
    exact rdA_cA_bool hn hj

end Mac


/-! ## The static histogram -/

section Hists

variable (i : HonestIn) {x : program.Valuation interp} {c : ∀ k, (program.layout interp).Ch k}
  {π : (program.layout interp).Pads}

end Hists


/-! ## The two-sided digits -/

section Digits

variable (i : HonestIn) {x : program.Valuation interp} {c : ∀ k, (program.layout interp).Ch k}
  {π : (program.layout interp).Pads}

end Digits


/-! ## The cells' bases and the node types -/

omit hfull in
theorem mem_castElt_of_eq {a b : ℕ} (h : a = b) {S : String} {z : (interp a).K}
    (hz : z ∈ (interp a).node S) : (castElt z : (interp b).K) ∈ (interp b).node S := by
  subst h
  rwa [castElt_self]

omit hfull in
/-- **The naturals lie in `F_q`** in domain `A`'s field. -/
theorem natCast_mem_prime (n : ℕ) : (n : (interp 1).K) ∈ (interp 1).node "GF(p^1)" :=
  (AField.node_prime (FA := FA) _).2
    (natCast_mem (RelativePacking.fixedField FA.K 12289 1).toSubring n)

omit hfull in
/-- The packed words lie in `GF(2^16)`. -/
theorem gf16_mem_pack (bits : Fin (2 ^ 4) → Bool) :
    (PackedClaim.pack (HField.packing (FH := FH)) bits : (interp 0).K) ∈
      (interp 0).node "GF(2^16)" :=
  (HField.node16 (FH := FH) _).2 (HField.pack_mem _)

omit hfull in
/-- The selection's labels lie in `GF(2^16)` of the selection's field. -/
theorem gf16_mem_gpow (k : ℕ) :
    ((selF (program := program) (FH := FH) (FA := FA)).g ^ k :
        (interp (SelectShape.field program N.selShape)).K) ∈
      (interp (SelectShape.field program N.selShape)).node "GF(2^16)" :=
  (HField.node16 (FH := SelField program FH FA) _).2
    (Subring.pow_mem _ (HField.g_mem (FH := SelField program FH FA)) k)

omit hfull in
theorem bit_mem {z : (interp 0).K} (hz : z = 0 ∨ z = 1) : z ∈ (interp 0).node "bit" :=
  (HField.nodeBit (FH := FH) z).2 hz

omit hfull in
theorem bit_mem_sel {z : (interp (SelectShape.field program N.selShape)).K} (hz : z = 0 ∨ z = 1) :
    z ∈ (interp (SelectShape.field program N.selShape)).node "bit" :=
  (HField.nodeBit (FH := SelField program FH FA) z).2 hz

/-- **An honest committed source cell lies in its value's node.** -/
theorem honest_cell_mem (i : HonestIn) {v : ℕ} (hv : v < program.values.length)
    (hp : program.privCellB v = true) (hsrc : program.IsSourceValue v)
    (j : ℕ) {S : String} (hS : (program.value v).node.map (·.name) = some S) :
    honestVal program FH FA i v j ∈ (interp (program.valueField v)).node S := by
  have hcl := List.all_eq_true.1 (FalconHonestFull.cell_classes (program := program)) v
    (List.mem_range.2 hv)
  simp only [hp, hsrc, decide_true, Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    hS, Option.some.injEq, List.contains_iff_mem] at hcl
  have hsf := selField (program := program)
  rcases hcl with (⟨⟨hf, rfl⟩, hw⟩ | ⟨⟨hf, rfl⟩, hb⟩) | ⟨⟨hf, rfl⟩, ha⟩
  · have hw' : v = N.shakeStateWords ∨ (N.wordsOwner? v).isSome ∨ v = N.selectRawWords ∨
        v = N.selectCount := by tauto
    rcases hw' with h96 | hown | hraw | hcnt
    · subst h96
      rw [honestVal_hash i _ (Or.inr (Or.inr (Or.inr (Or.inl rfl)))), hashVal_state]
      exact mem_castElt_of_eq (a := 0) hf.symm (by unfold stateWords; exact gf16_mem_pack _)
    · obtain ⟨⟨p, t⟩, hpt⟩ := Option.isSome_iff_exists.1 hown
      have hwv := FalconHNames.wordsVal_of_wordsOwner? N.toFalconHNames hpt
      subst hwv
      rw [honestVal_hash i _ (Or.inr (Or.inr (Or.inr (Or.inr hown)))), hashVal_round]
      exact mem_castElt_of_eq (a := 0) hf.symm (by unfold stateWords; exact gf16_mem_pack _)
    · subst hraw
      rw [honestVal_sel i _ (by simp [SelCells]), selVal_raw]
      exact mem_castElt_of_eq (a := 0) hf.symm (gf16_mem_pack _)
    · subst hcnt
      rw [honestVal_sel i _ (by simp [SelCells]), selVal_count]
      refine mem_castElt_of_eq (a := SelectShape.field program N.selShape) (hsf.trans hf.symm) ?_
      by_cases hj : j < 717
      · simp only [hj, ↓reduceDIte]
        unfold hRoute SelectFirstCutoff.Model.honestRoute
        exact gf16_mem_gpow _
      · simp only [hj, ↓reduceDIte]
        exact zero_mem _
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with hb | hb | hb | hb <;> subst hb
    · rw [honestVal_hash i _ (Or.inl rfl), hashVal_nonce]
      by_cases hj : j < 320
      · simp only [hj, ↓reduceDIte]
        exact mem_castElt_of_eq (a := 0) hf.symm (bit_mem (hBlock_bool _ _))
      · simp only [hj, ↓reduceDIte]
        exact zero_mem _
    · rw [honestVal_hash i _ (Or.inr (Or.inl rfl)), hashVal_message]
      by_cases hj : j < 768
      · simp only [hj, ↓reduceDIte]
        exact mem_castElt_of_eq (a := 0) hf.symm (bit_mem (hBlock_bool _ _))
      · simp only [hj, ↓reduceDIte]
        exact zero_mem _
    · rw [honestVal_hash i _ (Or.inr (Or.inr (Or.inl rfl))), hashVal_flags]
      refine mem_castElt_of_eq (a := 0) hf.symm (bit_mem ?_)
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl rfl
    · rw [honestVal_sel i _ (by simp [SelCells]), selVal_full]
      refine mem_castElt_of_eq (a := SelectShape.field program N.selShape) (hsf.trans hf.symm) ?_
      by_cases hj : j < 205
      · simp only [hj, ↓reduceDIte]
        refine bit_mem_sel ?_
        unfold hRoute SelectFirstCutoff.Model.honestRoute
        dsimp only
        split_ifs
        · exact Or.inr rfl
        · exact Or.inl rfl
      · simp only [hj, ↓reduceDIte]
        exact zero_mem _
  · rw [honestVal_norm i v ha]
    unfold algVal
    rw [if_pos ha]
    exact mem_castElt_of_eq (a := 1) hf.symm (natCast_mem_prime _)

/-- **A key's statement passes the member check** (`falcon_key_canonical`: `key_hat` below `q`). -/
theorem checks_stmtOf (pk : PublicKey) :
    program.StatementOk interp (stmtOf pk : program.Valuation interp) := by
  intro m hm
  rw [FalconHonestFull.checks_list (program := program), List.mem_singleton] at hm
  subst hm
  have hv : program.memberValue? "hhat" = some N.statementHhat := FalconACore.hhatValue
  have hq : (MemberCheck.mk "hhat" 0 1024 "falcon_key_canonical" [12289]).entryBound? = some 12289 :=
    by decide
  unfold RealizedProgram.MemberHolds
  rw [hv, hq]
  intro i hi
  rw [FalconACore.hhatSize] at hi
  rw [stmtOf_hhat pk ⟨i, hi⟩, RealizedProgram.toNat_castElt FalconACore.hhatField.symm]
  erw [AField.toNat_natCast (FA := FA) (KeyNTT.keyHat_lt pk ⟨i, hi⟩)]
  exact KeyNTT.keyHat_lt pk ⟨i, hi⟩

/-! ## The execution of the source program -/

omit hfull in
/-- **The nodes of a native Falcon program contain `1`**: `GF(2^16)` and `bit` of field `0`,
`GF(p^1)` of field `1`. -/
theorem one_mem_node {f : ℕ} {S : String}
    (h : (f = 0 ∧ (S = "GF(2^16)" ∨ S = "bit")) ∨ (f = 1 ∧ S = "GF(p^1)")) :
    (1 : (interp f).K) ∈ (interp f).node S := by
  rcases h with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩
  · exact (HField.node16 (FH := FH) 1).2 (one_mem _)
  · exact bit_mem (Or.inr rfl)
  · exact (AField.node_prime (FA := FA) _).2 (one_mem _)

omit hfull in
/-- **The nodes of a native Falcon program contain `1`** (`one_mem_node`). -/
theorem oneNodes : OneNodes interp [(0, "bit"), (0, "GF(2^16)"), (1, "GF(p^1)")] := by
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact one_mem_node (Or.inl ⟨rfl, Or.inr rfl⟩)
  · exact one_mem_node (Or.inl ⟨rfl, Or.inl rfl⟩)
  · exact one_mem_node (Or.inr ⟨rfl, rfl⟩)

section Exec

variable (i : HonestIn) {x : program.Valuation interp} {c : ∀ k, (program.layout interp).Ch k}
  {π : (program.layout interp).Pads} {L : List (ℕ × String)} {S : RealizedProgram.Structure}

/-- **The source program holds at the source environment of the honest values**: its predicates
(`source_holds`) and its node-typed values' types (`RealizedProgram.HonestRoles.sourceSatAt` at the
honest cells' nodes, `honest_cell_mem`). -/
theorem source_sat (hx : x = stmtOf i.y.pk) (hR : program.HonestRoles L S)
    (hbit : (interp).BitNodes program) :
    program.SourceSatAt (program.srcEnv interp x (honestVal program FH FA i) c π) :=
  hR.sourceSatAt hbit (fun _ hv hp hs j _ hS => honest_cell_mem i hv hp hs j hS) fun p hp hs => by
    obtain ⟨q, hq, rfl⟩ := exists_index_of_mem hp
    exact source_holds i i.valid hx hq (Or.inl hs)

/-- **The source cross-field `equal`s read bits at the source environment of the honest values**:
every one crosses the raw view and `c_A` (`FalconHonestFull.crossOperands`), which read bits
(`cross_bits`). -/
theorem source_crossBits :
    program.CrossBitsAt interp (program.srcEnv interp x (honestVal program FH FA i) c π) :=
  crossBitsAt_of_operands (FalconHonestFull.crossOperands (program := program) (PN := PN))
    (cross_bits i (x := x) (c := c) (π := π)).1 (cross_bits i (x := x) (c := c) (π := π)).2

end Exec

variable (program FH FA PN) in
/-- **The execution of a native Falcon program's source program** (`RealizedProgram.SourceExecution`): at the
key's statement, the honest values `honestVal` read off by `execOf`, no late value, no completeness
event. The source program accepts (`source_sat` at the honest roles `hR`, `source_crossBits`) and
the field-form `mod_q`'s field equation holds (its row `signature.equation`, at the pointer the
honest roles check, a predicate `source_holds` covers). -/
def sourceExecution (hwf : program.WellFormed) (hI : Interp.Registered interp program)
    (hL : Interp.Lawful interp program PN) {Gn : RealizedProgram.Gens} (R : program.CommittedFacts interp Gn)
    (hbc : program.BoundNoCopy) {L : List (ℕ × String)} {S : RealizedProgram.Structure}
    (hR : program.HonestRoles L S) (hO : OneNodes interp L) (hbit : (interp).BitNodes program) :
    program.SourceExecution interp (relH program FH FA) where
  packFree _ _ _ _ _ := RealizedProgram.packFreeAt_of_noGamma hR.noGamma _
  stmtOf i := stmtOf i.y.pk
  stmt _ _ h := h
  val i := program.execOf interp (honestVal program FH FA i)
  late _ _ := 0
  respects _ _ _ _ _ _ _ := rfl
  bad _ _ _ _ := False
  δ _ := 0
  badBound _ _ _ _ _ := by simp [IOP.probUniform]
  checks x i h := by
    rw [show x = stmtOf i.y.pk from h]
    exact checks_stmtOf _
  bounded x i h := by
    rw [show x = stmtOf i.y.pk from h]
    intro vN hvN j hj
    rw [FalconHonestFull.bounds (program := program), List.mem_singleton] at hvN
    subst hvN
    rw [FalconACore.hhatSize] at hj
    refine ⟨_, KeyNTT.keyHat_lt i.y.pk ⟨j, hj⟩, ?_⟩
    rw [RealizedProgram.stmtRead_of_isStmtLeaf _
      (by rw [FalconAAlg.hhatKind (program := program)]; rfl), stmtOf_hhat i.y.pk ⟨j, hj⟩]
    exact RealizedProgram.castElt_natCast FalconACore.hhatField.symm _
  accepting x i hx c _ :=
    sourceAcceptingAtC_of_srcEnv (l := 0) (π := 0) hwf hI hL R hbc hR.kprivTyped (hR.boundOneMem hO)
      (by rw [RealizedProgram.srcEnvL_zero]; exact source_sat i hx hR hbit)
      (by rw [RealizedProgram.srcEnvL_zero]; exact source_crossBits i)
  fieldEqs x i hx c _ :=
    fieldEqsAtC_of_srcEnv (l := 0) (π := 0) hwf hI hL R hbc hR.fieldRows fun q hq hr => by
      rw [RealizedProgram.srcEnvL_zero]
      exact source_holds i i.valid hx hq (Or.inr hr)

/-- **The execution of a native Falcon program's source program has no completeness error.** -/
theorem sourceExecution_δ (hwf : program.WellFormed) (hI : Interp.Registered interp program)
    (hL : Interp.Lawful interp program PN) {Gn : RealizedProgram.Gens} (R : program.CommittedFacts interp Gn)
    (hbc : program.BoundNoCopy) {L : List (ℕ × String)} {S : RealizedProgram.Structure}
    (hR : program.HonestRoles L S) (hO : OneNodes interp L) (hbit : (interp).BitNodes program) :
    (sourceExecution program FH FA PN hwf hI hL R hbc hR hO hbit).δ = 0 := rfl

end GordieHowe.Falcon512.Native
