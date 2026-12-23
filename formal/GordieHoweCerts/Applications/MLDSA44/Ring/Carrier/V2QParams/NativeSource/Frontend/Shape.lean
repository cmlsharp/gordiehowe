-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Reads
public import GordieHoweCerts.Applications.MLDSA44.Frontend.Hash
public import GordieHoweCerts.Applications.MLDSA44.Frontend.Sample
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Program
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.NameFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Core
public import GordieHowe.Foundations.Fields.SpreadPowers

@[expose] public section

/-!
# GordieHowe frontend: domain `H`'s facts of the native source of `MLDSA44.Ring.Carrier.V2QParams`

The native source program of the ML-DSA-44 ring carrier at the V2Q parameters
(`GordieHowe.Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Program.program`) has a domain `H` over `GF(2^256)`,
the field of `MLDSA44.Native.QROMParams`'s, drawing SampleInBall's two challenges once. This file
decides the
program facts of the generic ML-DSA domain-`H` frontend (`MldsaHBase` … `MldsaHSample`, decided on
the program's tables) and, over `GF(2^256)` (`gf256`), the program-and-field facts (`MldsaHConsts`:
the embedding basis constant, and the constant `θ + 1` of `h2c.sample.mem.unit` and of the shared
expression `decodedSupport`), decided in `GF(2^256)`.
-/

namespace GordieHowe.MLDSA44.Native.V2QCarrierSource

open Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Program (program)
open GordieHowe.MLDSA44.Native.ROMParams

/-- The native source program of the ML-DSA-44 ring carrier at the V2Q parameters has these facts. -/
instance : MldsaHBase program where
  toMldsaNNamesFacts := inferInstance
  hPreds :=
    Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.predicate_h2c_2emu_2eblocks_2er0_source_range
  hTyped := by shape_decide
  trKind := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.value_tr_kind

/-- The native source program of the ML-DSA-44 ring carrier at the V2Q parameters has these facts. -/
instance : MldsaHCross program where
  refsOrdered := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.core.wellFormed.refsOrdered
  macEqualLeft_lt := by shape_decide
  decodedSignAlias_lt := by shape_decide
  macEqualLeft_eq :=
      Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_mac_2eequal_2eshape_2eleft_eq
  decodedSignAlias_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2esecond_eq
  w1_len := by shape_decide
  decodedSupport_len := by shape_decide
  decodedSignAlias_len := by shape_decide
  w1_bitView := by shape_decide
  domainH_field := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.core.fieldTable.domainField_eq
    Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.domainH (by decide)
  -- the index map is the ROM program's (the same segments)
  macEqualLeftIdx_lo := MLDSA44.macEqualLeftIdx_lo
  macEqualLeftIdx_even := MLDSA44.macEqualLeftIdx_even
  macEqualLeftIdx_odd := MLDSA44.macEqualLeftIdx_odd

/-- The native source program of the ML-DSA-44 ring carrier at the V2Q parameters has these facts. -/
instance : MldsaHSelect program where
  sibOutP0_bitView := by shape_decide
  sibOutP1_bitView := by shape_decide
  selectThreshold_bitView := by shape_decide
  selectPreds_core := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  selectJ_typed := List.mem_cons.2 (Or.inl rfl)
  selectStart_body :=
      Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.predicate_h2c_2esample_2eselect_2estart_body
  selectStep_body :=
      Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.predicate_h2c_2esample_2eselect_2estep_body
  selectRoute_body :=
      Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.predicate_h2c_2esample_2eselect_2eroute_body
  selectThresholds_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_h2c_2esample_2eselect_2estart_2eshape_2eleft_2efirst_2efirst_eq
  selectThresholdRows_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_h2c_2esample_2eselect_2estep_2eshape_2eleft_2esecond_2efirst_eq
  selectStreamBits_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_h2c_2esample_2eselect_2eroute_2eshape_2eleft_2efirst_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_2eshared_2eargument0_eq
  selectAccept_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_h2c_2esample_2eselect_2eroute_2eshape_2eleft_2efirst_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_eq
  selection_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_h2c_2esample_2eselect_2eroute_2eshape_2eleft_2efirst_2efirst_2efirst_eq
  selectionRows_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_h2c_2esample_2eselect_2estep_2eshape_2eleft_2esecond_2esecond_2efirst_2esecond_2efirst_2efirst_eq
  selectThrBit0_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_h2c_2esample_2eselect_2estep_2eshape_2eleft_2esecond_2esecond_2efirst_2esecond_2efirst_2esecond_2esecond_2eshared_2esecond_2eshared_2esecond_eq
  selectAnd01_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_h2c_2esample_2eselect_2estep_2eshape_2eleft_2esecond_2esecond_2efirst_2esecond_2efirst_2esecond_2esecond_2eshared_2esecond_eq
  selectThrBit2_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_h2c_2esample_2eselect_2estep_2eshape_2eleft_2esecond_2esecond_2efirst_2esecond_2efirst_2esecond_2esecond_2eshared_2efirst_2esecond_eq
  selectAnd03_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_h2c_2esample_2eselect_2estep_2eshape_2eleft_2esecond_2esecond_2efirst_2esecond_2efirst_2esecond_2esecond_eq
  selectThrBit4_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_h2c_2esample_2eselect_2estep_2eshape_2eleft_2esecond_2esecond_2efirst_2esecond_2efirst_2esecond_2efirst_2esecond_2eshared_2esecond_eq
  selectAnd45_eq := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_h2c_2esample_2eselect_2estep_2eshape_2eleft_2esecond_2esecond_2efirst_2esecond_2efirst_2esecond_2efirst_2esecond_eq
  selectExprs_lt := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  selConstsA := by
    shape_decide
  jFacts := by
    shape_decide
  selLens := by shape_decide
  stepConsts := by
    shape_decide
  routeConsts := by
    shape_decide
  routeLens := by shape_decide
  thresholdLowPairsIdx_eq := rfl
  identity264Idx_eq := rfl
  dupPairsIdx_eq := rfl
  thresholdDecodeIdx_eq := rfl
  first8Idx_eq := rfl
  streamFrom64Idx_eq := rfl
  first39Idx_eq := rfl
  rows39To263Idx_eq := rfl
  from312Idx_eq := rfl
  topBitsIdx_eq := rfl
  zeros264Idx_eq := rfl
  identity2112Idx_eq := rfl
  perByteUIdx_eq := rfl
  broadcast39Idx_eq := rfl
  identity312Idx_eq := rfl
  perByteU39Idx_eq := rfl
  -- the index maps are the ROM program's (the same segments)
  rowsNextIdx_toList := MLDSA44.rowsNextIdx_toList
  rowsPrevIdx_toList := MLDSA44.rowsPrevIdx_toList
  rows0To262Idx_toList := MLDSA44.rows0To262Idx_toList
  selectCols_toList := MLDSA44.selectCols_toList
  selectLevels_toList := MLDSA44.selectLevels_toList
  stepSizes := MLDSA44.stepSizes

section HashData

open Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource Program

/-- **The index maps of the linear part** (`KeccakMaps`), by `decide`. -/
theorem keccakMaps_v2q : RealizedProgram.KeccakMaps
    Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakThetaColSumIdx
    Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin1Idx
    Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin2Idx
        Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin3Idx
        Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin4Idx
        Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin5Idx
    Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakChi1Idx
        Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakChi2Idx :=
  MLDSA44.keccakMaps_rom

/-- A row of the checked round family has its round's shapes, with the given state source. -/
private theorem round_of_row {r : List ℕ} {src : RealizedProgram.StateSrc}
    (hb : ∃ t, (program.predicate (r.getD 0 0)).body = .equal
        Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.domainH (.add (.leaf (r.getD 1 0))
      (.add (.add (.ref (r.getD 2 0)) (.mul (.sub (.leaf (r.getD 3 0)) (.reindex
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakChi1Idx
      (.ref (r.getD 2 0)))) (.reindex Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakChi2Idx
          (.ref (r.getD 2 0))))) (.leaf (r.getD 4 0))))
      (.leaf (r.getD 5 0)) t)
    (hl : program.expr (r.getD 2 0) = .reindex
        Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin5Idx (.add (.add src.expr (.reindex
        Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin2Idx
      (.reindex Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin1Idx (.ref (r.getD 7 0)))))
          (.reindex Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin2Idx (.reindex
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin4Idx (.reindex
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin3Idx
      (.ref (r.getD 7 0)))))))
    (hc : program.expr (r.getD 7 0) = .apply (.sum 5) (.reindex
        Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakThetaColSumIdx src.expr)) :
    (program.predicate (r.getD 0 0)).body.roundShape? =
        some ⟨Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.domainH, r.getD 1 0, r.getD 2 0,
            r.getD 4 0, r.getD 3 0, r.getD 5 0,
            Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakChi1Idx,
            Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakChi2Idx⟩ ∧
      (program.expr (r.getD 2 0)).linShape? =
        some ⟨src, r.getD 7 0, Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin1Idx,
            Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin2Idx,
            Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin3Idx,
            Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin4Idx,
            Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin5Idx⟩ ∧
      (program.expr (r.getD 7 0)).colShape? = some (src,
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakThetaColSumIdx) := by
  obtain ⟨t, ht⟩ := hb
  exact ⟨RealizedProgram.PredBody.roundShape?_of_eq ht, RealizedProgram.Expr.linShape?_of_eq hl,
    RealizedProgram.Expr.colShape?_of_eq hc⟩

/-- The rounds of permutation `0` (closed data). -/
private theorem round_rows_0 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (0 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (0 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (0 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundInput (0 : Fin 10) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (0 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (0 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (0 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (0 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (0 : Fin 10) (t - 1) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (0 : Fin 10) t) := by
  decide +kernel

/-- The rounds of permutation `1` (closed data). -/
private theorem round_rows_1 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (1 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (1 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (1 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundInput (1 : Fin 10) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (1 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (1 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (1 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (1 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (1 : Fin 10) (t - 1) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (1 : Fin 10) t) := by
  decide +kernel

/-- The rounds of permutation `2` (closed data). -/
private theorem round_rows_2 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (2 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (2 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (2 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundInput (2 : Fin 10) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (2 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (2 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (2 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (2 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (2 : Fin 10) (t - 1) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (2 : Fin 10) t) := by
  decide +kernel

/-- The rounds of permutation `3` (closed data). -/
private theorem round_rows_3 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (3 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (3 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (3 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundInput (3 : Fin 10) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (3 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (3 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (3 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (3 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (3 : Fin 10) (t - 1) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (3 : Fin 10) t) := by
  decide +kernel

/-- The rounds of permutation `4` (closed data). -/
private theorem round_rows_4 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (4 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (4 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (4 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundInput (4 : Fin 10) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (4 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (4 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (4 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (4 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (4 : Fin 10) (t - 1) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (4 : Fin 10) t) := by
  decide +kernel

/-- The rounds of permutation `5` (closed data). -/
private theorem round_rows_5 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (5 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (5 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (5 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundInput (5 : Fin 10) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (5 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (5 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (5 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (5 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (5 : Fin 10) (t - 1) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (5 : Fin 10) t) := by
  decide +kernel

/-- The rounds of permutation `6` (closed data). -/
private theorem round_rows_6 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (6 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (6 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (6 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundInput (6 : Fin 10) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (6 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (6 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (6 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (6 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (6 : Fin 10) (t - 1) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (6 : Fin 10) t) := by
  decide +kernel

/-- The rounds of permutation `7` (closed data). -/
private theorem round_rows_7 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (7 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (7 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (7 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundInput (7 : Fin 10) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (7 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (7 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (7 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (7 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (7 : Fin 10) (t - 1) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (7 : Fin 10) t) := by
  decide +kernel

/-- The rounds of permutation `8` (closed data). -/
private theorem round_rows_8 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (8 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (8 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (8 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundInput (8 : Fin 10) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (8 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (8 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (8 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (8 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (8 : Fin 10) (t - 1) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (8 : Fin 10) t) := by
  decide +kernel

/-- The rounds of permutation `9` (closed data). -/
private theorem round_rows_9 : ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (9 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (9 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (9 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundInput (9 : Fin 10) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (9 : Fin 10) t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows,
      r.getD 0 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred (9 : Fin 10) t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (9 : Fin 10) t ∧ r.getD 2
          0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef (9 : Fin 10) t ∧
        r.getD 3 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal (9 : Fin 10) (t - 1) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef (9 : Fin 10) t) := by
  decide +kernel

/-- Each round has a row of the checked round family: the first permutation round reads the
permutation's input expression, every later round the previous round's output. -/
private theorem round_rows : ∀ p : Fin 10, ∀ t : Fin 24,
    ((t : ℕ) = 0 → ∃ r ∈ Shapes.family_keccak_rounds_0_rows, r.getD 0 0 =
        Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred p t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal p t ∧ r.getD 2 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef p t ∧ r.getD 3 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundInput p ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef p t) ∧
    ((t : ℕ) ≠ 0 → ∃ r ∈ Shapes.family_keccak_rounds_1_rows, r.getD 0 0 =
        Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred p t ∧
      r.getD 1 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal p t ∧ r.getD 2 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef p t ∧ r.getD 3 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState ∧
      r.getD 4 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t ∧ r.getD 5 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState ∧ r.getD 6 0 =
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal p (t - 1) ∧
      r.getD 7 0 = Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef p t)
  | ⟨0, _⟩ => round_rows_0
  | ⟨1, _⟩ => round_rows_1
  | ⟨2, _⟩ => round_rows_2
  | ⟨3, _⟩ => round_rows_3
  | ⟨4, _⟩ => round_rows_4
  | ⟨5, _⟩ => round_rows_5
  | ⟨6, _⟩ => round_rows_6
  | ⟨7, _⟩ => round_rows_7
  | ⟨8, _⟩ => round_rows_8
  | ⟨9, _⟩ => round_rows_9

/-- The rounds' checked shapes and table facts. -/
private theorem rounds_checked (p : Fin 10) (t : Fin 24) :
    ((program.predicate (Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred p
        t)).body.roundShape? =
        some ⟨Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.domainH,
            Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal p t,
            Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef p t,
            Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.rcLeaf t,
            Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakOnesState,
            Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakZerosState,
            Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakChi1Idx,
            Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakChi2Idx⟩ ∧
      (program.expr (Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef p t)).linShape? =
        some ⟨Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundSrc p t.castSucc,
            Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef p t,
            Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin1Idx,
            Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin2Idx,
            Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin3Idx,
            Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin4Idx,
            Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakLin5Idx⟩ ∧
      (program.expr (Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef p t)).colShape? = some
          (Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundSrc p t.castSucc,
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.keccakThetaColSumIdx)) ∧
    (Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred p t < program.predicates.length ∧
      program.inSource (program.predicate (Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundPred
          p t)) = true ∧
      Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.linRef p t < program.exprs.length ∧
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.colRef p t < program.exprs.length ∧
      1600 ≤ (program.value (Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.outVal p t)).size) :=
          by
  by_cases h0 : (t : ℕ) = 0
  · obtain ⟨r, hr, e0, e1, e2, e3, e4, e5, e6, e7⟩ := (round_rows p t).1 h0
    have hsrc : Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundSrc p t.castSucc = .ref (r.getD
        6 0) := by
      rw [e6]; simp only [MldsaNNames.roundSrc, Fin.coe_castSucc, h0, ↓reduceIte]
    have hrow := round_of_row (src := .ref (r.getD 6 0))
        (ShapeFacts.family_keccak_rounds_0_predicate0_body hr)
      (ShapeFacts.family_keccak_rounds_0_expr0_eq hr) (ShapeFacts.family_keccak_rounds_0_expr1_eq
          hr)
    have hrole := ShapeFacts.family_keccak_rounds_0_predicate0_role hr
    have hhead := ShapeFacts.family_keccak_rounds_0_value0_header hr
    rw [e0, e1, e2, e3, e4, e5, e7] at hrow
    rw [e0] at hrole
    rw [e1] at hhead
    rw [hsrc]
    refine ⟨hrow, hrole.1, program.inSource_of_source hrole.2, ?_, ?_, ?_⟩
    · rw [← e2]; exact RealizedProgram.expr_lt_of_ne_default (by
        rw [ShapeFacts.family_keccak_rounds_0_expr0_eq hr]; intro h; cases h)
    · rw [← e7]; exact RealizedProgram.expr_lt_of_ne_default (by
        rw [ShapeFacts.family_keccak_rounds_0_expr1_eq hr]; intro h; cases h)
    · exact (RealizedProgram.valueShape_size hhead.2).ge
  · obtain ⟨r, hr, e0, e1, e2, e3, e4, e5, e6, e7⟩ := (round_rows p t).2 h0
    have hsrc : Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.roundSrc p t.castSucc = .leaf
        (r.getD 6 0) := by
      rw [e6]; simp only [MldsaNNames.roundSrc, Fin.coe_castSucc, h0, if_false]
    have hrow := round_of_row (src := .leaf (r.getD 6 0))
        (ShapeFacts.family_keccak_rounds_1_predicate0_body hr)
      (ShapeFacts.family_keccak_rounds_1_expr0_eq hr) (ShapeFacts.family_keccak_rounds_1_expr1_eq
          hr)
    have hrole := ShapeFacts.family_keccak_rounds_1_predicate0_role hr
    have hhead := ShapeFacts.family_keccak_rounds_1_value0_header hr
    rw [e0, e1, e2, e3, e4, e5, e7] at hrow
    rw [e0] at hrole
    rw [e1] at hhead
    rw [hsrc]
    refine ⟨hrow, hrole.1, program.inSource_of_source hrole.2, ?_, ?_, ?_⟩
    · rw [← e2]; exact RealizedProgram.expr_lt_of_ne_default (by
        rw [ShapeFacts.family_keccak_rounds_1_expr0_eq hr]; intro h; cases h)
    · rw [← e7]; exact RealizedProgram.expr_lt_of_ne_default (by
        rw [ShapeFacts.family_keccak_rounds_1_expr1_eq hr]; intro h; cases h)
    · exact (RealizedProgram.valueShape_size hhead.2).ge

/-- The native source program of the ML-DSA-44 ring carrier at the V2Q parameters has these facts. -/
instance : MldsaHHashData program where
  keccakMaps := keccakMaps_v2q
  coreRoundPreds_core := by decide
  roundShapes p _ t := (rounds_checked p t).1
  round_facts p _ t := (rounds_checked p t).2
  muRoundPreds_mu := by decide
  roundShapes_mu t := (rounds_checked 0 t).1
  round_facts_mu t := (rounds_checked 0 t).2
  const_states := by
    shape_decide
  const_rc := by
    intro t
    fin_cases t <;>
      simp only [Keccak.KeccakTableNames.rcLeaf,
          Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.keccakRoundConstants_val, List.map_cons,
          List.map_nil,
        Fin.reduceFinMk, Fin.isValue, List.getD_cons_zero, List.getD_cons_succ] <;>
      shape_decide

end HashData

section Hash

open Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource Program

/-- The native source program of the ML-DSA-44 ring carrier at the V2Q parameters has these facts. -/
instance : MldsaHHash program where
  predsMu := MldsaHBaseMu.predsMu
  typedMu := MldsaHBaseMu.typedMu
  view_kinds := ⟨ShapeFacts.value_h2c_2ec_5ftilde_2eout_kind,
      ShapeFacts.value_h2c_2ec_5ftilde_2er167_2evalue_kind,
      ShapeFacts.value_h2c_2ec_5ftilde_2er167_2evalue_2ewords_kind,
      ShapeFacts.value_h2c_2esib_2eout_2ep0_kind, ShapeFacts.value_h2c_2esib_2er23_2evalue_kind,
      ShapeFacts.value_h2c_2esib_2er23_2evalue_2ewords_kind,
      ShapeFacts.value_h2c_2esib_2eout_2ep1_kind, ShapeFacts.value_h2c_2esib_2er47_2evalue_kind,
      ShapeFacts.value_h2c_2esib_2er47_2evalue_2ewords_kind⟩
  view_facts := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  hash_exprs := ⟨ShapeFacts.expr_h2c_2ec_5ftilde_2er0_2eshape_2eleft_2esecond_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_2efirst_eq, ShapeFacts.expr_h2c_2ec_5ftilde_2er0_2eshape_2eleft_2esecond_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_eq, ShapeFacts.expr_h2c_2esib_2er0_2eshape_2eleft_2esecond_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_eq, ShapeFacts.expr_h2c_2esib_2er24_2eshape_2eleft_2esecond_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_eq⟩
  expr_blk := fun
    | ⟨0, _⟩, h, _ => absurd h (by simp)
    | ⟨1, _⟩, h, _ => absurd h (by simp)
    | ⟨2, _⟩, _, _ => ⟨ShapeFacts.expr_h2c_2ec_5ftilde_2er24_2eshape_2eabsorbed_eq,
        by simp only [Fin.val_mk]; decide +kernel⟩
    | ⟨3, _⟩, _, _ => ⟨ShapeFacts.expr_h2c_2ec_5ftilde_2er48_2eshape_2eabsorbed_eq,
        by simp only [Fin.val_mk]; decide +kernel⟩
    | ⟨4, _⟩, _, _ => ⟨ShapeFacts.expr_h2c_2ec_5ftilde_2er72_2eshape_2eabsorbed_eq,
        by simp only [Fin.val_mk]; decide +kernel⟩
    | ⟨5, _⟩, _, _ => ⟨ShapeFacts.expr_h2c_2ec_5ftilde_2er96_2eshape_2eabsorbed_eq,
        by simp only [Fin.val_mk]; decide +kernel⟩
    | ⟨6, _⟩, _, _ => ⟨ShapeFacts.expr_h2c_2ec_5ftilde_2er120_2eshape_2eabsorbed_eq,
        by simp only [Fin.val_mk]; decide +kernel⟩
    | ⟨7, _⟩, _, _ => ⟨ShapeFacts.expr_h2c_2ec_5ftilde_2er144_2eshape_2eabsorbed_eq,
        by simp only [Fin.val_mk]; decide +kernel⟩
    | ⟨8, _⟩, _, h => absurd h (by simp)
    | ⟨9, _⟩, _, h => absurd h (by simp)
  hash_sizes := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  bit_kinds := ⟨ShapeFacts.value_h2c_2emu_2eout_kind, ShapeFacts.value_w1_kind⟩
  cTildeOutViewIdx_eq := rfl
  roundWordsViewIdx_eq := rfl
  sibOutViewIdx_eq := rfl
  run512Idx_eq := rfl
  run528Idx_eq := rfl
  run560Idx_eq := rfl
  keccakRateIdx_eq := rfl
  keccakStateIdx_eq := rfl
  w1RunIdx_eq := rfl
  cTildeMessageIdx_eq := rfl
  cTildePaddedIdx_eq := rfl
  run256Idx_eq := rfl
  cTildeR167Value_outVal := rfl
  sibR23Value_outVal := rfl
  sibR47Value_outVal := rfl
  mu_exprs := ⟨ShapeFacts.expr_h2c_2emu_2epadding_2esuffix_2eshape_2eleft_2esecond_2efirst_2eshared_2efirst_2efirst_2efirst_2efirst_eq, ShapeFacts.expr_h2c_2emu_2eblocks_2er0_2eshape_2eleft_2esecond_2efirst_2efirst_2eshared_2efirst_2efirst_2efirst_eq⟩
  pad_exprs := ⟨ShapeFacts.predicate_h2c_2emu_2epadding_2emonotone_body, ShapeFacts.predicate_h2c_2emu_2epadding_2emax_body, ShapeFacts.predicate_h2c_2emu_2epadding_2emin_body, ShapeFacts.predicate_h2c_2emu_2epadding_2esuffix_body, ShapeFacts.predicate_h2c_2emu_2epadding_2ezeros_body, ShapeFacts.predicate_h2c_2emu_2epadding_2eoutput_body, ShapeFacts.expr_h2c_2emu_2epadding_2esuffix_2eshape_2eleft_2efirst_2efirst_eq, ShapeFacts.expr_h2c_2emu_2epadding_2esuffix_2eshape_2eleft_2esecond_2efirst_eq, ShapeFacts.expr_h2c_2emu_2epadding_2eoutput_2eshape_2eleft_2efirst_2efirst_2eshared_2efirst_2efirst_eq, ShapeFacts.expr_h2c_2emu_2epadding_2eoutput_2eshape_2eleft_2efirst_2efirst_eq, ShapeFacts.expr_h2c_2emu_2epadding_2eoutput_2eshape_2eleft_2esecond_2esecond_2efirst_eq⟩
  pad_facts := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  muExprs_lt := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  muPadPreds_mu := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    decide
  msgInMessage_typed := by decide
  msg_typed := by decide
  flagsShiftIdx_eq := rfl
  flagsIdx_eq := rfl
  muPadZeros135Idx_eq := rfl
  run136Idx_eq := rfl
  byteBitRepIdx_eq := rfl
  byteConstZeroIdx_eq := rfl
  zeros512Idx_eq := rfl
  muBlocksR23Value_outVal := rfl

end Hash

section Shuffle

open Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource Program

-- Depth 1024 needed (fails at 512): `shape_decide` in the field `recConsts`.
set_option maxRecDepth 1024 in
/-- The native source program of the ML-DSA-44 ring carrier at the V2Q parameters has these facts. -/
instance : MldsaHShuffle program where
  phases_pos := by shape_decide
  memPreds_core := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  memWords_typed := by decide
  memReadOrigin_typed := by decide
  memOriginPred_body := ShapeFacts.predicate_h2c_2esample_2emem_2eorigin_body
  memFresh_body := ShapeFacts.predicate_h2c_2esample_2emem_2efresh_body
  memSigns_eq :=
      ShapeFacts.expr_h2c_2esample_2emem_2eunit_2eshape_2eleft_2esecond_2efirst_2efirst_eq
  memSelectedAddresses_eq := ShapeFacts.expr_h2c_2esample_2emem_2eshape_2eleft_2efirst_2efirst_2esecond_2efirst_2efirst_2efirst_2efirst_2efirst_eq
  decodedSign_eq :=
      ShapeFacts.expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2esecond_2eshared_eq
  memExprs_lt := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  cellFacts := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  memConsts := by
    shape_decide
  freshLen := by shape_decide
  memPermutation_body := ShapeFacts.predicate_h2c_2esample_2emem_body
  recConsts := by
    shape_decide
  recLens := by
    simp only [memR]
    shape_decide
  run256Idx_eq := rfl
  identity234Idx_eq := rfl
  originBasisIdx_eq := rfl
  deltaBroadcast295Idx_eq := rfl
  identity295Idx_eq := rfl

end Shuffle

section Sample

open Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource Program

/-- The native source program of the ML-DSA-44 ring carrier at the V2Q parameters has these facts. -/
instance : MldsaHSample program where
  selectDelta_kind := ShapeFacts.value_h2c_2esample_2eselect_2edelta_kind
  selectDelta_field := by shape_decide
  memDelta_kind := ShapeFacts.value_h2c_2esample_2emem_2edelta_kind
  memDelta_field := by shape_decide
  sampleDeltas_ne := by decide
  sampleReads_nil := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    shape_decide
  isSourceChal_iff := Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.NameFacts.isSourceChal_iff
  selectDelta_mem := by decide
  memDelta_mem := by decide
  chalFacts := by
    shape_decide

end Sample

/-- **Entry `j < 8` of the basis constant is `g^j`** in `GF(2^256)`, computed. -/
theorem gf16Basis_pow : ∀ j < 8,
    gf2_256OfNat ((program.constEntries
        Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.Names.names.gf16Basis).getD j 0) = gf2_256SubfieldGen ^
        j := by
  simp only [shape_reads, GordieHowe.RealizedProgram.constEntries]
  refine gf2_256SubfieldGen_pow_of_chain ?_ ?_ <;> decide +kernel

/-- The native source program of the ML-DSA-44 ring carrier at the V2Q parameters, over `GF(2^256)`: entry `j < 8` of the
basis constant is `g^j = e_j`. -/
instance : MldsaHConstsSelect program RealizedProgram.gf256 where
  gf16Basis_decode j hj := gf16Basis_pow j hj

/-- The native source program of the ML-DSA-44 ring carrier at the V2Q parameters, over `GF(2^256)`: the constant of
`h2c.sample.mem.unit` is `θ + 1`. -/
instance : MldsaHConsts program RealizedProgram.gf256 where
  theta := ⟨_,
    Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.predicate_h2c_2esample_2emem_2eunit_body,
    Generated.MLDSA44.Ring.Carrier.V2QParams.NativeSource.ShapeFacts.expr_mac_2eequal_2eshape_2eleft_2eshared_2efirst_2esecond_2efirst_eq,
    by decide +kernel⟩

end GordieHowe.MLDSA44.Native.V2QCarrierSource
