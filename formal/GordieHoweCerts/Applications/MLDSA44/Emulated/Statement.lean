-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Emulated.Frontend.Basic
public import GordieHoweCerts.Applications.MLDSA44.Native.ROMParams.Setting

@[expose] public section

/-!
# GordieHowe: the statement values of an emulated ML-DSA program

The statement values an emulated ML-DSA-44 program reads of an encoded public key (`stmtOfKeyWith`,
`stmtOfKey`, `stmtOf`): `key.a` the coefficients of `A = NTT⁻¹(Â)` below `q`, `key.t1` the
coefficients of `t1`, `tr` the bits of `H(pk)`, every other statement coordinate `0`. They hold the
key's preprocessing (`keyOf_stmtOfKey`, `KeyOf`) and lie within the declared bounds
(`stmtBounded_stmtOf`), from the statement values' program facts (`MldsaEStmt`), which each
program decides.
-/

namespace GordieHowe.MLDSA44.Emulated

open GordieHowe.Bits

/-- **The program facts of the statement values**: `key.a` and `key.t1` are statement leaves of
field `0` with `4096` and `1024` coordinates, declared below `q` and `2^10`; `tr` is a statement
leaf; and `key.a`, `key.t1` and `tr` are distinct values. Each program decides it. -/
class MldsaEStmt (program : RealizedProgram) [N : MldsaENames program] : Prop where
  /-- `key.a` is a value of field `0`. -/
  keyA_field : program.valueField N.keyA = 0
  /-- `key.t1` is a value of field `0`. -/
  keyT1_field : program.valueField N.keyT1 = 0
  /-- The declared statement bounds: `key.a` below `q` and `key.t1` below `2^10`. -/
  ranges : program.declaredRanges = [((N.keyA : ℕ), 8380417), ((N.keyT1 : ℕ), 1024)]
  /-- `key.a` has `4096` coordinates. -/
  keyA_size : (program.value N.keyA).size = 4096
  /-- `key.t1` has `1024` coordinates. -/
  keyT1_size : (program.value N.keyT1).size = 1024
  /-- `key.a` is a statement leaf. -/
  keyA_leaf : RealizedProgram.isStmtLeaf (program.value N.keyA).kind = true
  /-- `key.t1` is a statement leaf. -/
  keyT1_leaf : RealizedProgram.isStmtLeaf (program.value N.keyT1).kind = true
  /-- `tr` is a statement leaf. -/
  tr_leaf : RealizedProgram.isStmtLeaf (program.value N.tr).kind = true
  /-- `key.a` is not `key.t1`. -/
  keyA_ne_keyT1 : (N.keyA : ℕ) ≠ N.keyT1
  /-- `tr` is not `key.a`. -/
  tr_ne_keyA : (N.tr : ℕ) ≠ N.keyA
  /-- `tr` is not `key.t1`. -/
  tr_ne_keyT1 : (N.tr : ℕ) ≠ N.keyT1

variable {program : RealizedProgram} [N : MldsaENames program] {F0 FH : RealizedProgram.FieldInterp}

set_option hygiene false in
local notation "interp" => RealizedProgram.mldsaInterpOf F0 FH

/-- The row of a coordinate of `key.a`: `(4 i + j) · 256 + k` with `n < 4096`. -/
def aRow (n : ℕ) (hn : n < 4096) : Fin 4 := ⟨n / 1024, by omega⟩

/-- The column of a coordinate of `key.a`. -/
def aCol (n : ℕ) : Fin 4 := ⟨n / 256 % 4, Nat.mod_lt _ (by decide)⟩

/-- The coefficient index of a coordinate of `key.a`. -/
def aIdx (n : ℕ) : Fin 256 := ⟨n % 256, Nat.mod_lt _ (by norm_num)⟩

variable (F0 FH) in
/-- **The statement values of a key and a matrix**: `key.a` (`MldsaENames.keyA`) the coefficients
of `A = NTT⁻¹(aHat)` below `q` (`KeyNTT.vals`), `key.t1` (`MldsaENames.keyT1`) the coefficients of
`t1`, `tr` (`MldsaENames.tr`) the bits of `H(pk)` (`MLDSA44.PoP.Compose.trOf`), every other
statement coordinate `0`. -/
def stmtOfKeyWith (pk : MLDSA44.PublicKey44)
    (aHat : _root_.MLDSA.TqMatrix _root_.MLDSA.mldsa44.k _root_.MLDSA.mldsa44.l) :
    program.Valuation interp := fun v i =>
  if h : v = N.keyA ∧ i < 4096 then
    RealizedProgram.castElt (a := 0) ((KeyNTT.vals (_root_.MLDSA.Concrete.invNTT
      ((aHat.get (aRow i h.2)).get (aCol i))) (aIdx i) : ℕ) : (interp 0).K)
  else if h : v = N.keyT1 ∧ i < 1024 then
    RealizedProgram.castElt (a := 0) ((((pk.t1.get (⟨i / 256, by change i / 256 < 4; omega⟩ :
      Fin _root_.MLDSA.mldsa44.k)).get (aIdx i)).val : ℕ) : (interp 0).K)
  else if h : v = N.tr ∧ i < 512 then
    RealizedProgram.castElt (a := 1) (Bits.constBit (K := (interp 1).K)
      (MLDSA44.PoP.Compose.trOf pk ⟨i / 8, by omega⟩).toNat (i % 8))
  else 0

variable (F0 FH) in
/-- **The statement values of a key** (`stmtOfKeyWith` at `Â = ExpandA(ρ)`,
`Native.Rows.aHat`): `key.a` holds `Rows.aKeyOf`. -/
noncomputable def stmtOfKey (pk : MLDSA44.PublicKey44) : program.Valuation interp :=
  stmtOfKeyWith F0 FH pk (Native.Rows.aHat pk)

variable (F0 FH) in
/-- **The statement values of a statement**: the values of its decoded key, with
`Â = ExpandA(ρ)` computed within the byte budget by `MLDSA44.expandABounded`.

Running time: `MLDSA44.expandABounded`'s (`16 · 336` SHAKE128 candidates), `16` inverse NTTs,
then a table lookup per coordinate. -/
def stmtOf (s : Native.ROMParams.KeyStmt) : program.Valuation interp :=
  stmtOfKeyWith F0 FH (MLDSA44.pkDecode44 s.1.key)
    (MLDSA44.expandABounded _root_.MLDSA.mldsa44 (MLDSA44.pkDecode44 s.1.key).rho)

/-- A statement's values are its decoded key's. -/
theorem stmtOf_eq (s : Native.ROMParams.KeyStmt) :
    stmtOf (program := program) F0 FH s = stmtOfKey F0 FH (MLDSA44.pkDecode44 s.1.key) := by
  rw [stmtOf, MLDSA44.expandABounded_eq_expandAFull s.2]
  rfl

variable [MldsaEStmt program]

/-- **A key's statement values lie within the declared bounds** (`RealizedProgram.StmtBounded`):
`A`'s coefficients are below `q`, a decoded key's `t1` coefficients below `2^10`
(`MLDSA44.pkDecode44_t1_lt`); the honest statements pass the verifier's check. -/
theorem stmtBounded_stmtOf (s : Native.ROMParams.KeyStmt) :
    program.StmtBounded interp (stmtOf F0 FH s) := by
  intro vN hvN
  simp only [MldsaEStmt.ranges (program := program), List.mem_cons, List.not_mem_nil, or_false]
    at hvN
  rcases hvN with rfl | rfl
  · intro i hi
    rw [MldsaEStmt.keyA_size] at hi
    refine ⟨_, KeyNTT.vals_lt (_root_.MLDSA.Concrete.invNTT
      (((MLDSA44.expandABounded _root_.MLDSA.mldsa44 (MLDSA44.pkDecode44 s.1.key).rho).get
        (aRow i hi)).get (aCol i))) (aIdx i), ?_⟩
    rw [RealizedProgram.stmtRead_of_isStmtLeaf _ MldsaEStmt.keyA_leaf]
    show stmtOfKeyWith F0 FH _ (MLDSA44.expandABounded _ _) N.keyA i = _
    unfold stmtOfKeyWith
    rw [dif_pos ⟨rfl, hi⟩]
    have hf := MldsaEStmt.keyA_field (program := program)
    revert hf
    generalize program.valueField N.keyA = a
    rintro rfl
    rfl
  · intro i hi
    rw [MldsaEStmt.keyT1_size] at hi
    refine ⟨_, MLDSA44.pkDecode44_t1_lt s.1.key ⟨i / 256, by change i / 256 < 4; omega⟩ (aIdx i),
      ?_⟩
    rw [RealizedProgram.stmtRead_of_isStmtLeaf _ MldsaEStmt.keyT1_leaf]
    show stmtOfKeyWith F0 FH _ (MLDSA44.expandABounded _ _) N.keyT1 i = _
    unfold stmtOfKeyWith
    rw [dif_neg (fun h => absurd h.1 (Ne.symm MldsaEStmt.keyA_ne_keyT1)), dif_pos ⟨rfl, hi⟩]
    have hf := MldsaEStmt.keyT1_field (program := program)
    revert hf
    generalize program.valueField N.keyT1 = a
    rintro rfl
    rfl

variable [MldsaEMain program]

/-- **The key's statement holds the bits of `tr` at `tr`.** -/
theorem stmtOfKey_tr (pk : MLDSA44.PublicKey44) (j : ℕ) (hj : j < 512) :
    (RealizedProgram.castElt (b := 1) (stmtOfKey (program := program) F0 FH pk N.tr j) :
        (interp 1).K) =
      Bits.constBit (MLDSA44.PoP.Compose.trOf pk ⟨j / 8, by omega⟩).toNat (j % 8) := by
  unfold stmtOfKey stmtOfKeyWith
  rw [dif_neg (fun h => absurd h.1 MldsaEStmt.tr_ne_keyA),
    dif_neg (fun h => absurd h.1 MldsaEStmt.tr_ne_keyT1), dif_pos ⟨rfl, hj⟩]
  exact RealizedProgram.castElt_castElt_of_eq (MldsaEMain.trFields (program := program)).2.symm _

/-- **A key's statement holds the key's preprocessing** (`KeyOf`). -/
theorem keyOf_stmtOfKey (pk : MLDSA44.PublicKey44) :
    KeyOf (program := program) pk (stmtOfKey F0 FH pk) where
  a i j k := by
    have hn : ((i : ℕ) * 4 + j) * 256 + k < 4096 := by omega
    rw [RealizedProgram.evalE_leaf]
    unfold stmtOfKey stmtOfKeyWith
    rw [dif_pos ⟨rfl, hn⟩, RealizedProgram.castElt_castElt_of_eq
      (MldsaEStmt.keyA_field (program := program)).symm]
    have hr : aRow _ hn = i := Fin.ext (by simp only [aRow]; omega)
    have hc : aCol (((i : ℕ) * 4 + j) * 256 + k) = j := Fin.ext (by simp only [aCol]; omega)
    have hk : aIdx (((i : ℕ) * 4 + j) * 256 + k) = k := Fin.ext (by simp only [aIdx]; omega)
    rw [hr, hc, hk]
    rfl
  t1 i k := by
    have hn : (i : ℕ) * 256 + k < 1024 := by omega
    rw [RealizedProgram.evalE_leaf]
    unfold stmtOfKey stmtOfKeyWith
    rw [dif_neg (fun h => absurd h.1 (Ne.symm MldsaEStmt.keyA_ne_keyT1)), dif_pos ⟨rfl, hn⟩,
      RealizedProgram.castElt_castElt_of_eq (MldsaEStmt.keyT1_field (program := program)).symm]
    have hi : (⟨((i : ℕ) * 256 + k) / 256, by change _ < 4; omega⟩ :
        Fin _root_.MLDSA.mldsa44.k) = i := Fin.ext (by simp; omega)
    have hk : aIdx ((i : ℕ) * 256 + k) = k := Fin.ext (by simp only [aIdx]; omega)
    rw [hi, hk]
  tr := by
    funext t
    have ht := t.isLt
    simp only [trBits]
    unfold Falcon512.HashCircuit.wiresOfByteVec
    rw [RealizedProgram.evalE_leaf]
    unfold stmtOfKey stmtOfKeyWith
    rw [dif_neg (fun h => absurd h.1 MldsaEStmt.tr_ne_keyA),
      dif_neg (fun h => absurd h.1 MldsaEStmt.tr_ne_keyT1), dif_pos ⟨rfl, by omega⟩,
      RealizedProgram.castElt_castElt_of_eq (MldsaEMain.trFields (program := program)).2.symm]

/-- **A statement's values hold its decoded key's preprocessing** (`KeyOf`). -/
theorem keyOf_stmtOf (s : Native.ROMParams.KeyStmt) :
    KeyOf (program := program) (MLDSA44.pkDecode44 s.1.key) (stmtOf F0 FH s) := by
  rw [stmtOf_eq]
  exact keyOf_stmtOfKey _


end GordieHowe.MLDSA44.Emulated
