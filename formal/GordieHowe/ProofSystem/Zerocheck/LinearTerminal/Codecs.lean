-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.Batch
public import GordieHowe.ProofSystem.FieldProof.PartCodec
public import GordieHowe.ProofSystem.Zerocheck.BatchedCodecs

public section

/-!
# The codecs and challenge readers of the batch under the linear terminal

The write codecs (`writesLin`) and challenge readers (`readersLin`) of the batch's phase under the
linear terminal (`phaseLin`), in the order of the implementation's writes and draws
(`lib/gordiehowe/compiler/field_skip.h`, `MaskedFieldSkip::prove`, `verify` with
`linear_terminal`; `batch.h`, `BatchKernel::reduce`):

| move | codec or reader |
|---|---|
| `ρ` (`n` elements), in one move | `n` field elements in one point |
| `ρ` by coordinates (`n` moves) | one field element per point, `ρ_0` first |
| skip message (`(D − 1)(w − 1)` elements) | one array |
| `r_s` | one field element |
| round `i`: `q_1, …, q_D`, then `s_i` | one array of `D` elements, then one field element |
| `d` (`D − 1` elements, one per move) | one field element per move (`write_middles`) |
| terminal challenge `r` | one nonzero field element |
| `m` (`k` elements) | one array |
| `u` (`k` elements) | `k` field elements in one point |

No point is granted stream bytes. The loads are at most `max (max n k) 1` field elements and one
nonzero element (`readersLin_allLoads`), in both forms of the zerocheck point.
-/

namespace GordieHowe.BatchedZerocheck.Linear

open IOP GordieHowe.SPBCS GKR.Schedule FieldProof
open GordieHowe.RealizedProgram (BatchPoint)

variable {K : Type} [Field K] {fb B : ℕ}

/-- **The codecs of `m` coordinates**: verifier moves only, no codec. -/
@[expose] def coordsWrites : (m : ℕ) → SpecWrites (coords K m) B
  | 0 => SpecWrites.ofNone fun i => i.elim0
  | m + 1 => SpecWrites.oneV (M := K) (B := B) ++ coordsWrites m

/-- **The codecs of the zerocheck point in the form `pt`**: verifier moves only, no codec. -/
@[expose] def pointWrites (n : ℕ) : (pt : BatchPoint) → SpecWrites (pointSpec K n pt) B
  | .oneMessage => SpecWrites.oneV (M := Fin n → K) (B := B)
  | .coordinates => coordsWrites n

/-- **The codecs of `m` prover moves of one field element each**: one field element per move,
within `B` bytes when there is a move. -/
@[expose] def msgMovesWrites (FB : SPBCS.Codec.FieldBytes K fb) :
    (m : ℕ) → (0 < m → 1 + fb ≤ B) → SpecWrites (msgMoves K m) B
  | 0, _ => SpecWrites.ofNone fun i => i.elim0
  | m + 1, h => SpecWrites.one (WriteCodec.fieldElem FB)
      ((WriteCodec.fieldElem_B FB).trans_le (h (Nat.succ_pos m))) ++
      msgMovesWrites FB m fun _ => h (Nat.succ_pos m)

/-- **The codecs of the batch's phase under the linear terminal**: the skip message, every round's
`D` coefficients and the masked operands as arrays (`BatchedZerocheck.roundWrites`), each value of
`d` as one field element in its own move; the challenges have no codec. -/
@[expose] def writesLin (Ch : Type) (FB : SPBCS.Codec.FieldBytes K fb) (D w n k : ℕ)
    (pt : BatchPoint) (he : 9 + ((D - 1) * (w - 1)) * fb ≤ B) (hD : 9 + D * fb ≤ B)
    (hk : 9 + k * fb ≤ B) : SpecWrites (phaseLin K Ch D w n k pt) B :=
  pointWrites (K := K) (B := B) n pt ++
    (SpecWrites.one (WriteCodec.fieldArray FB _) ((WriteCodec.fieldArray_B FB _).trans_le he) ++
      (SpecWrites.oneV (M := K) (B := B) ++
        (BatchedZerocheck.roundWrites FB D hD n ++
          (msgMovesWrites (B := B) FB (D - 1)
              (fun hm => by have := Nat.le_mul_of_pos_left fb (show 0 < D by omega); omega) ++
            (SpecWrites.oneV (M := Ch) (B := B) ++
              (SpecWrites.one (WriteCodec.fieldArray FB k)
                  ((WriteCodec.fieldArray_B FB k).trans_le hk) ++
                SpecWrites.oneV (M := Fin k → K) (B := B)))))))

variable [Fintype K]

/-- **The challenge readers of `m` coordinates**: the reader `r` at each. -/
@[expose] def coordsReaders (r : CReader K) : (m : ℕ) → SpecReaders (coords K m)
  | 0 => SpecReaders.empty
  | m + 1 => SpecReaders.one K r ++ coordsReaders r m

/-- **The challenge readers of the zerocheck point in the form `pt`**: the point in one move by a
tuple of the field reader, each coordinate by the field reader. -/
@[expose] def pointReaders (r : FieldReaders K) (n : ℕ) :
    (pt : BatchPoint) → SpecReaders (pointSpec K n pt)
  | .oneMessage => SpecReaders.one (Fin n → K) (CReader.pi n r.elem)
  | .coordinates => coordsReaders r.elem n

omit [Field K] [Fintype K] in
/-- **The coordinates' loads are the reader's.** -/
theorem coordsReaders_allLoads {r : CReader K} {good : SPBCS.Load → Prop} (h : good r.load) :
    (m : ℕ) → (coordsReaders r m).AllLoads good
  | 0 => SpecReaders.empty_allLoads _
  | m + 1 => SpecReaders.append_allLoads (SpecReaders.one_allLoads _ h)
      (coordsReaders_allLoads h m)

omit [Field K] [Fintype K] in
/-- **The coordinates' readers grant nothing** when the reader grants nothing. -/
theorem coordsReaders_ungranted {r : CReader K} (hr : r.grant = 0) :
    (m : ℕ) → (coordsReaders r m).Ungranted
  | 0 => SpecReaders.Ungranted.empty
  | m + 1 => SpecReaders.AllGranted.append (SpecReaders.AllGranted.one _ hr)
      (coordsReaders_ungranted hr m)

/-- **The challenge readers of `m` prover moves**: none. -/
@[expose] def msgMovesReaders : (m : ℕ) → SpecReaders (msgMoves K m)
  | 0 => SpecReaders.empty
  | m + 1 => SpecReaders.oneP K ++ msgMovesReaders m

omit [Field K] [Fintype K] in
/-- **The prover moves' readers have every load.** -/
theorem msgMovesReaders_allLoads (good : SPBCS.Load → Prop) :
    (m : ℕ) → (msgMovesReaders (K := K) m).AllLoads good
  | 0 => SpecReaders.empty_allLoads _
  | m + 1 => SpecReaders.append_allLoads (SpecReaders.oneP_allLoads _ _)
      (msgMovesReaders_allLoads good m)

omit [Field K] [Fintype K] in
/-- **The prover moves' readers grant nothing.** -/
theorem msgMovesReaders_ungranted : (m : ℕ) → (msgMovesReaders (K := K) m).Ungranted
  | 0 => SpecReaders.Ungranted.empty
  | m + 1 => SpecReaders.AllGranted.append (SpecReaders.Ungranted.oneP _)
      (msgMovesReaders_ungranted m)

/-- **The challenge readers of the batch's phase under the linear terminal**: the point's
(`pointReaders`), `u` by a tuple of the field reader, `r_s` and every `s_i` by the field reader,
the terminal challenge by the nonzero reader. -/
@[expose] def readersLin (r : FieldReaders K) (D w n k : ℕ) (pt : BatchPoint) :
    SpecReaders (phaseLin K (NonzeroCh K) D w n k pt) :=
  pointReaders r n pt ++
    (SpecReaders.oneP _ ++
      (SpecReaders.one K r.elem ++
        (BatchedZerocheck.roundReaders r.elem D n ++
          (msgMovesReaders (D - 1) ++
            (SpecReaders.one (NonzeroCh K) r.nonzero ++
              (SpecReaders.oneP (Fin k → K) ++
                SpecReaders.one (Fin k → K) (CReader.pi k r.elem)))))))

/-- **The bound on the loads of the batch's readers under the linear terminal**: `max (max n k) 1`
field elements, and the nonzero reader's. -/
@[expose] def loadLin (r : FieldReaders K) (n k : ℕ) : Load :=
  (r.elem.load.nsmul (max (max n k) 1)).max r.nonzero.load

/-- **Every load of the batch's readers under the linear terminal is at most `loadLin`.** -/
theorem readersLin_allLoads (r : FieldReaders K) (D w n k : ℕ) (pt : BatchPoint) :
    (readersLin r D w n k pt).AllLoads (· ≤ loadLin r n k) := by
  have h1 : r.elem.load ≤ loadLin r n k :=
    (r.elem.load_le_nsmul (le_max_right _ _)).trans (Load.le_max_left _ _)
  have hn : (CReader.pi n r.elem).load ≤ loadLin r n k :=
    (Load.nsmul_le_nsmul _ ((le_max_left n k).trans (le_max_left _ 1))).trans
      (Load.le_max_left _ _)
  have hk : (CReader.pi k r.elem).load ≤ loadLin r n k :=
    (Load.nsmul_le_nsmul _ ((le_max_right n k).trans (le_max_left _ 1))).trans
      (Load.le_max_left _ _)
  have hz : r.nonzero.load ≤ loadLin r n k := Load.le_max_right _ _
  have hp : (pointReaders r n pt).AllLoads (· ≤ loadLin r n k) := by
    cases pt
    · exact SpecReaders.one_allLoads _ hn
    · exact coordsReaders_allLoads h1 n
  exact SpecReaders.append_allLoads hp
    (SpecReaders.append_allLoads (SpecReaders.oneP_allLoads _ _)
      (SpecReaders.append_allLoads (SpecReaders.one_allLoads _ h1)
        (SpecReaders.append_allLoads (BatchedZerocheck.roundReaders_allLoads r.elem D _ h1 n)
          (SpecReaders.append_allLoads (msgMovesReaders_allLoads _ _)
            (SpecReaders.append_allLoads (SpecReaders.one_allLoads _ hz)
              (SpecReaders.append_allLoads (SpecReaders.oneP_allLoads _ _)
                (SpecReaders.one_allLoads _ hk)))))))

/-- **The batch's readers under the linear terminal grant nothing** when neither field reader
grants. -/
theorem readersLin_ungranted {r : FieldReaders K} (hr : r.Ungranted) (D w n k : ℕ)
    (pt : BatchPoint) : (readersLin r D w n k pt).Ungranted := by
  have hn : (CReader.pi n r.elem).grant = 0 := by rw [CReader.pi_grant, hr.elem, mul_zero]
  have hk : (CReader.pi k r.elem).grant = 0 := by rw [CReader.pi_grant, hr.elem, mul_zero]
  have hp : (pointReaders r n pt).Ungranted := by
    cases pt
    · exact SpecReaders.AllGranted.one _ hn
    · exact coordsReaders_ungranted hr.elem n
  exact SpecReaders.AllGranted.append hp
    (SpecReaders.AllGranted.append (SpecReaders.Ungranted.oneP _)
      (SpecReaders.AllGranted.append (SpecReaders.AllGranted.one _ hr.elem)
        (SpecReaders.AllGranted.append (BatchedZerocheck.roundReaders_ungranted hr.elem D n)
          (SpecReaders.AllGranted.append (msgMovesReaders_ungranted _)
            (SpecReaders.AllGranted.append (SpecReaders.AllGranted.one _ hr.nonzero)
              (SpecReaders.AllGranted.append (SpecReaders.Ungranted.oneP _)
                (SpecReaders.AllGranted.one _ hk)))))))

end GordieHowe.BatchedZerocheck.Linear
