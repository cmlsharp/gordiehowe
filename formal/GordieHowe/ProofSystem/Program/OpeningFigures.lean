-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.FieldReady
public import GordieHowe.ProofSystem.PolyTest.EvalCharges
public import GordieHoweNative.ProofSystem.Program.OpeningFigures

/-!
# GordieHowe: a domain's opening test's fractions are its charges

The figures read a domain's opening test through its numbers (`FigCheck.OpeningFig`,
`GordieHoweNative/ProofSystem/Program/OpeningFigures.lean`); a certificate's are
`OpeningCert.fig`. Here the fractions' values are the opening test's charges:

* the numbers' functions are Mathlib's (`descFac_eq`, `factN_eq`, `chooseN_eq`), and the
  fractions' values are the protocols' bounds (`val_commitFrac_ligero`, `val_commitFrac_eval`,
  `val_evalColumn`, `map_proofFracs_eval`);
* at domain `d`'s ready data, the opening test's soundness at its numbers
  (`OpeningNumbers.sound` at `FieldReady.numbers`, on any products and rows: the tree domain's and
  the Frobenius domain's) has commit charge the value of the commit fraction
  (`FieldReady.commitCharges_numbers`) and proof-phase charges the values of the proof phase's
  fractions (`FieldReady.groundCharges_numbers`; Ligero at the mask test, `OpeningFig.split`), on a
  field of `q` elements. Each is one statement for both tests, proved per test from the numbers'
  equations (`FieldReady.numbers_ligero`, `FieldReady.numbers_eval`);
* the opening test's transcript numbers are the numbers' (`OpeningFig.nProof`, `leaves`,
  `queries`, `writeBytes`, `commitWriteBytes`, `commitGrant`, `proofGrant`), one statement each
  (`FieldReady.nProof_numbers`, …), and at evaluation numbers the whole record is
  `EvalNums.openingNums` (`FieldReady.toNums_numbers_eval`). Both tests have two commit rounds
  (`OpeningNumbers.nCommit_data`).
-/

public section

namespace GordieHowe.RealizedProgram

open IOP IOP.PartCharges Ligero.MaskRow
open scoped NNReal

namespace FigCheck

theorem descFac_eq (n k : ℕ) : descFac n k = n.descFactorial k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [descFac, ih, Nat.descFactorial_succ]

theorem factN_eq (k : ℕ) : factN k = k.factorial := by
  induction k with
  | zero => rfl
  | succ k ih => rw [factN, ih, Nat.factorial_succ]

theorem chooseN_eq (n k : ℕ) : chooseN n k = n.choose k := by
  rw [chooseN, descFac_eq, factN_eq, Nat.descFactorial_eq_factorial_mul_choose,
    Nat.mul_div_cancel_left _ (Nat.factorial_pos k)]

namespace OpeningFig

/-- **Ligero's commit fraction has value `(exceptions / (q − 1))^nrep`.** -/
theorem val_commitFrac_ligero (q : ℕ) (t : TableauNums) :
    (commitFrac q (.ligero t)).val = ((t.exceptions : ℝ≥0) / ((q : ℝ≥0) - 1)) ^ t.nrep := by
  simp only [commitFrac, Frac.val, Nat.cast_pow, Nat.cast_tsub, Nat.cast_one, div_pow]

/-- **The evaluation test's commit fraction has value `C(N, k + 2s + 1) / q^(s+1)`**
(`PolyTest.Commit.commitError`). -/
theorem val_commitFrac_eval (q : ℕ) (n : EvalNums) :
    (commitFrac q (.eval n)).val = (n.N.choose n.a : ℝ≥0) / (q : ℝ≥0) ^ (n.s + 1) := by
  simp only [commitFrac, Frac.val, chooseN_eq, Nat.cast_pow]

/-- **The evaluation test's column fraction has the column error at its grind bits as value**
(`PolyTest.columnErrorOf`). -/
theorem val_evalColumn (n : EvalNums) (np : ℕ) :
    (evalColumn n np).val = PolyTest.columnErrorOf n.N n.k n.s n.a n.t n.w np := by
  unfold Frac.val evalColumn PolyTest.columnErrorOf
  simp only [descFac_eq]
  split_ifs <;> simp

/-- **The evaluation test's proof-phase fractions have its charges at its grind bits as values**
(`PolyTest.Eval.proofCharges` with the column error at `n.w` grind bits), on a field of `q`
elements with `firstCard q n.first` first-round challenges. -/
theorem map_proofFracs_eval (K Ch₁ : Type) [Fintype K] [Fintype Ch₁] {q : ℕ}
    (hq : Fintype.card K = q) (n : EvalNums) (h₁ : Fintype.card Ch₁ = firstCard q n.first)
    (np : ℕ) :
    (proofFracs q np (.eval n)).map Frac.val =
      PolyTest.Eval.proofCharges K Ch₁ n.nu (PolyTest.columnErrorOf n.N n.k n.s n.a n.t n.w np) := by
  show (PolyTest.Eval.proofFracs q (firstCard q n.first) n.nu (evalColumn n np)).map Frac.val = _
  rw [PolyTest.Eval.map_proofFracs K Ch₁ hq h₁, val_evalColumn]

/-- **The commit rounds' grant grows with the witness rows.** -/
theorem commitGrant_mono (f : OpeningFig) {nW nW' : ℕ} (hW : nW ≤ nW') (fb : ℕ) :
    f.commitGrant nW fb ≤ f.commitGrant nW' fb := by
  cases f with
  | ligero t => exact le_rfl
  | eval n =>
    show 4 * ((nW + 2) * (n.s + 1)) * fb ≤ 4 * ((nW' + 2) * (n.s + 1)) * fb
    gcongr

/-- **The proof phase's grant grows with the witness rows and the linear rows.** -/
theorem proofGrant_mono (f : OpeningFig) {nW nW' nL nL' : ℕ} (hW : nW ≤ nW') (hL : nL ≤ nL')
    (fb : ℕ) : f.proofGrant nW nL fb ≤ f.proofGrant nW' nL' fb := by
  cases f with
  | ligero t => exact le_rfl
  | eval n =>
    show 4 * (nW + nL) * fb ≤ 4 * (nW' + nL') * fb
    gcongr

/-- **The witness rows grow with the positions.** -/
theorem witnessRows_mono (f : OpeningFig) (np : ℕ) {nPos nPos' : ℕ} (h : nPos ≤ nPos') :
    f.witnessRows np nPos ≤ f.witnessRows np nPos' := by
  unfold witnessRows
  exact Nat.div_le_div_right (by omega)

/-- **The witness rows grow with the prefix cells.** -/
theorem witnessRows_mono_np (f : OpeningFig) {np np' : ℕ} (h : np ≤ np') (nPos : ℕ) :
    f.witnessRows np nPos ≤ f.witnessRows np' nPos := by
  unfold witnessRows
  have h1 : (np + f.w - 1) / f.w ≤ (np' + f.w - 1) / f.w := Nat.div_le_div_right (by omega)
  have h2 := Nat.mul_le_mul_right f.w h1
  exact Nat.div_le_div_right (by omega)

/-- **The elements read grow with the witness rows, the prepared rows and the products.** -/
theorem loadElems_mono (f : OpeningFig) {nW nW' nP nP' nQ nQ' : ℕ} (hW : nW ≤ nW')
    (hP : nP ≤ nP') (hQ : nQ ≤ nQ') : f.loadElems nW nP nQ ≤ f.loadElems nW' nP' nQ' := by
  cases f with
  | ligero t =>
    have hg : (nQ + (t.block - t.r) - 1) / (t.block - t.r) ≤
        (nQ' + (t.block - t.r) - 1) / (t.block - t.r) :=
      Nat.div_le_div_right (by omega)
    exact Nat.add_le_add (Nat.mul_le_mul_left t.nrep (Nat.add_le_add_right
      (Nat.add_le_add hW (Nat.mul_le_mul_left 3 hg)) 6)) (Nat.add_le_add hP hg)
  | eval n =>
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.add_le_add_right hW 2)) (Nat.add_le_add hW hP)

/-- **The proof phase has a round.** -/
theorem nProof_pos (f : OpeningFig) : 0 < f.nProof := by
  cases f <;> simp [nProof, PolyTest.Eval.proofRounds]

/-- **The load of the first round's reader** at the field reader's load `L`, as a load
(`firstLoad` at `L`'s draws and bytes). -/
@[expose] def firstLoadAt (L : SPBCS.Load) (f : OpeningFig) : SPBCS.Load :=
  ⟨(f.firstLoad (L.draws, L.bytes)).1, (f.firstLoad (L.draws, L.bytes)).2⟩

/-- **At the evaluation test the first round's reader loads at least the field reader.** -/
theorem le_firstLoadAt_eval (n : EvalNums) (L : SPBCS.Load) :
    L ≤ (OpeningFig.eval n).firstLoadAt L := by
  show L ≤ (⟨(match n.first with
    | .field => (L.draws, L.bytes)
    | .outside _ => (L.draws + 1, L.bytes + 1)).1, (match n.first with
    | .field => (L.draws, L.bytes)
    | .outside _ => (L.draws + 1, L.bytes + 1)).2⟩ : SPBCS.Load)
  generalize n.first = f
  cases f
  · exact le_rfl
  · exact ⟨Nat.le_succ _, Nat.le_succ _⟩

/-- **The column point's load** (`FigCheck.columnLoadN`): Ligero's queried leaves' draws of the
leaves' bytes; at the evaluation test, one draw of the column point's test bytes
(`EvalNums.testBytes`, `⌈w/8⌉`) and then the opened columns' draws. The C++ grinds the evaluation
test's column point (`lib/ligero/ligero_prover.h:587-598`): the point reads its test bytes first,
then the column indices (`lib/random/transcript.h:157-184`, `:400-408`). At `w = 0` the test reads
no bytes and the figure counts one draw more than the reader makes. -/
@[expose] def columnLoad : OpeningFig → SPBCS.Load
  | .ligero t => ⟨(OpeningFig.ligero t).queries, SPBCS.Rejection.byteLen (OpeningFig.ligero t).leaves⟩
  | .eval n => ⟨1 + n.t, max n.testBytes (SPBCS.Rejection.byteLen n.N)⟩

/-- **The column query's draws are within the column point's load.** -/
theorem le_columnLoad (f : OpeningFig) :
    (⟨f.queries, SPBCS.Rejection.byteLen f.leaves⟩ : SPBCS.Load) ≤ f.columnLoad := by
  cases f
  · exact le_rfl
  · exact ⟨Nat.le_add_left _ _, le_max_right _ _⟩

end OpeningFig

end FigCheck

open FigCheck

/-- **The first round's reader has the numbers' load** (`OpeningFig.firstLoad`) at the field
reader's load: the field's reader itself, or the reader avoiding the listed elements
(`PolyTest.Eval.FirstRound.avoid_load`). -/
theorem FieldCodec.firstRound_load {F : FieldInterp} (c : FieldCodec F) (n : EvalNums) :
    (c.firstRound n).reader.load = (OpeningFig.eval n).firstLoadAt c.rd.load := by
  unfold FieldCodec.firstRound
  generalize c.firstReady n = h
  show _ = (⟨(match n.first with
    | .field => (c.rd.load.draws, c.rd.load.bytes)
    | .outside _ => (c.rd.load.draws + 1, c.rd.load.bytes + 1)).1, (match n.first with
    | .field => (c.rd.load.draws, c.rd.load.bytes)
    | .outside _ => (c.rd.load.draws + 1, c.rd.load.bytes + 1)).2⟩ : SPBCS.Load)
  revert h
  generalize n.first = f
  cases f <;> intro h <;> rfl

/-! ### The charges of a domain's opening test -/

namespace FieldReady

variable {ir : RealizedProgram} {I : Interp} {d : ℕ} {P : ProofParams} (R : ir.FieldReady I d P)
  {np nw : ℕ} {Full : Type} [Fintype Full] [Encodable Full] {Q : Type} [Fintype Q] [Encodable Q]
  {products : Ligero.Routing.ProductLayout (TreeLayout.Coord np nw Full) Q} {Lin : Type}
  [Fintype Lin] [Encodable Lin] {Ctx : Type}
  {rows : Ctx → Lin → AffineForm (I (ir.domainField d)).K (TreeLayout.Coord np nw Full)}
  (hQ : R.numbers.NeedsProductFree → IsEmpty Q)

/-- **The first round's challenges of evaluation numbers** on a field of `q` elements number
`firstCard q n.first`. -/
theorem card_firstChallenge {q : ℕ} (hq : Fintype.card (I (ir.domainField d)).K = q)
    (n : EvalNums) :
    Fintype.card (PolyTest.Eval.FirstChallenge (I (ir.domainField d)).K n.first) =
      firstCard q n.first := by
  rw [PolyTest.Eval.LayoutNumbers.card_firstChallenge, hq]
  cases n.first <;> rfl

/-- **The commit rounds' charge of domain `d`'s opening test is its commit fraction's value**
(`OpeningFig.commitFrac` at the certificate's numbers), on a field of `q` elements. -/
theorem commitCharges_numbers {q : ℕ} (hq : Fintype.card (I (ir.domainField d)).K = q) :
    (R.numbers.sound np nw Full products Lin rows hQ).commitCharges =
      .diag [(R.cert.fig.commitFrac q).val] := by
  rcases hc : R.cert with l | n
  · rw [OpeningNumbers.commitCharges_sound_published (R.numbers_ligero hc),
      FieldInterp.Packing.numbers_bounds, hq]
    show _ = PartCharges.diag [(OpeningFig.commitFrac q (.ligero l.nums)).val]
    rw [OpeningFig.val_commitFrac_ligero]
    rfl
  · rw [OpeningNumbers.commitCharges_sound_eval (R.numbers_eval hc), hq]
    show _ = PartCharges.diag [(OpeningFig.commitFrac q (.eval n)).val]
    rw [OpeningFig.val_commitFrac_eval]
    rfl

/-- **The proof phase's charges with grinding of domain `d`'s opening test are its proof-phase
fractions' values** (`OpeningNumbers.groundCharges`; `OpeningFig.proofFracs` at the certificate's
numbers, the evaluation test's column error over `2^w`, Ligero's at the mask test), on a field of
`q` elements. -/
theorem groundCharges_numbers {q : ℕ} (hq : Fintype.card (I (ir.domainField d)).K = q)
    (hs : R.cert.fig.split = true) (np : ℕ) :
    R.numbers.groundCharges np = (R.cert.fig.proofFracs q np).map Frac.val := by
  rcases hc : R.cert with l | n
  · rw [hc] at hs
    have hm : l.masking = .split := by
      have : l.masking.isSplit = true := hs
      revert this
      generalize l.masking = m
      cases m <;> simp [LigeroCert.Masking.isSplit]
    rw [R.numbers_ligero hc]
    show PartCharges.diag [_, _] = _
    rw [FieldInterp.Packing.numbers_bounds, hq]
    show _ = (PartCharges.diag [⟨1, q⟩, OpeningFig.ligeroColumn l.nums np]).map Frac.val
    rw [map_diag]
    simp only [List.map_cons, List.map_nil, Frac.val, OpeningFig.ligeroColumn,
      LigeroCert.testNum, LigeroCert.columnNum, LigeroCert.maskCount, LigeroCert.columnDen, hm,
      LigeroCert.nums_block, LigeroCert.nums_N, descFac_eq, Nat.cast_one,
      Ligero.SubfieldTest.jointSubfieldError]
    congr 3
    have hSh : (R.Pk.numbers l (R.validB_of_cert hc)).Sh = l.Sh := rfl
    split_ifs
    · simp only [add_zero]
      rfl
    · simp only [hSh]
      rw [← add_div, ← Nat.cast_add]
      rfl
  · rw [R.numbers_eval hc]
    exact (OpeningFig.map_proofFracs_eval _ _ hq n (card_firstChallenge hq n) np).symm

/-! ### The transcript numbers of a domain's opening test -/

/-- **The opening test's transcript at evaluation numbers** has the numbers' transcript numbers
(`EvalNums.openingNums`) at the layout's witness rows, the prepared rows' count and the codec's
element width. -/
theorem toNums_numbers_eval {n : EvalNums} (hc : R.cert = .eval n) :
    (R.numbers.data np nw Full products Lin rows hQ).transcript.toNums =
      n.openingNums (R.numbers.witnessRows np nw Full)
        (Fintype.card (Ligero.Routing.PreparedRow Lin Q)) R.cod.fb := by
  have hw : R.numbers.witnessRows np nw Full =
      (R.Pk.evalNumbers n (R.fits_of_cert hc)).witnessRows np nw Full := by
    rw [R.numbers_eval hc]
    rfl
  rw [hw]
  exact OpeningNumbers.toNums_data_eval (R.numbers_eval hc) hQ

/-- **The opening test's proof phase has the numbers' rounds** (`OpeningFig.nProof`). -/
theorem nProof_numbers :
    (R.numbers.data np nw Full products Lin rows hQ).transcript.nProof = R.cert.fig.nProof := by
  rcases hc : R.cert with l | n
  · exact OpeningNumbers.nProof_data_published (R.numbers_ligero hc) hQ
  · exact congrArg FieldProof.OpeningTest.Nums.nProof (R.toNums_numbers_eval hQ hc)

/-- **The opening test's leaves are the numbers'** (`OpeningFig.leaves`). -/
theorem leaves_numbers :
    (R.numbers.data np nw Full products Lin rows hQ).transcript.leaves = R.cert.fig.leaves := by
  rcases hc : R.cert with l | n
  · rw [OpeningNumbers.leaves_data_published (R.numbers_ligero hc) hQ]
    exact (LigeroCert.nums_N l).symm
  · exact congrArg FieldProof.OpeningTest.Nums.leaves (R.toNums_numbers_eval hQ hc)

/-- **The opening test's queried leaves are the numbers'** (`OpeningFig.queries`). -/
theorem queries_numbers :
    (R.numbers.data np nw Full products Lin rows hQ).transcript.queries = R.cert.fig.queries := by
  rcases hc : R.cert with l | n
  · rw [OpeningNumbers.queries_data_published (R.numbers_ligero hc) hQ]
    rfl
  · exact congrArg FieldProof.OpeningTest.Nums.queries (R.toNums_numbers_eval hQ hc)

/-- **The opening test's proof-phase codecs need the numbers' bytes** (`OpeningFig.writeBytes`). -/
theorem writeBytes_numbers (fb : ℕ) :
    (R.numbers.data np nw Full products Lin rows hQ).transcript.writeBytes fb =
      R.cert.fig.writeBytes fb := by
  rcases hc : R.cert with l | n
  · rw [OpeningNumbers.writeBytes_data_published (R.numbers_ligero hc) hQ]
    show _ = max ((9 + l.nums.N * fb) + (9 + l.nums.N * fb))
      ((9 + (2 * l.nums.block - 1) * fb) + (9 + (2 * l.nums.block - 1) * fb))
    rw [LigeroCert.nums_N, LigeroCert.nums_block]
    rfl
  · exact congrFun (congrArg FieldProof.OpeningTest.Nums.writeBytes
      (R.toNums_numbers_eval hQ hc)) fb

/-- **The opening test's commit-round codecs need the numbers' bytes**
(`OpeningFig.commitWriteBytes`). -/
theorem commitWriteBytes_numbers (fb : ℕ) :
    (R.numbers.data np nw Full products Lin rows hQ).transcript.commitWriteBytes fb =
      R.cert.fig.commitWriteBytes fb := by
  rcases hc : R.cert with l | n
  · rw [OpeningNumbers.commitWriteBytes_data_published (R.numbers_ligero hc) hQ]
    show _ = 9 + l.nums.nrep * l.nums.block * fb
    rw [LigeroCert.nums_block]
    rfl
  · exact congrFun (congrArg FieldProof.OpeningTest.Nums.commitWriteBytes
      (R.toNums_numbers_eval hQ hc)) fb

/-- **The opening test's commit rounds have the numbers' grant** (`OpeningFig.commitGrant`) at
the layout's witness rows and the codec's element width. -/
theorem commitGrant_numbers :
    (R.numbers.data np nw Full products Lin rows hQ).transcript.commitGrant =
      R.cert.fig.commitGrant (R.numbers.witnessRows np nw Full) R.cod.fb := by
  rcases hc : R.cert with l | n
  · exact OpeningNumbers.commitGrant_data_published (R.numbers_ligero hc) hQ
  · exact congrArg FieldProof.OpeningTest.Nums.commitGrant (R.toNums_numbers_eval hQ hc)

/-- **The opening test's proof phase has the numbers' grant** (`OpeningFig.proofGrant`) at the
layout's witness rows, the prepared rows' count and the codec's element width. -/
theorem proofGrant_numbers :
    (R.numbers.data np nw Full products Lin rows hQ).transcript.proofGrant =
      R.cert.fig.proofGrant (R.numbers.witnessRows np nw Full)
        (Fintype.card (Ligero.Routing.PreparedRow Lin Q)) R.cod.fb := by
  rcases hc : R.cert with l | n
  · exact OpeningNumbers.proofGrant_data_published (R.numbers_ligero hc) hQ
  · exact congrArg FieldProof.OpeningTest.Nums.proofGrant (R.toNums_numbers_eval hQ hc)

omit [Encodable Full] in
/-- **The opening test's witness rows are the numbers'** (`OpeningFig.witnessRows`) at the prefix
cells and the further positions. -/
theorem witnessRows_numbers :
    R.numbers.witnessRows np nw Full = R.cert.fig.witnessRows np (nw + Fintype.card Full) := by
  rcases hc : R.cert with l | n
  · rw [R.numbers_ligero hc]
    have hw : l.Sh.w = l.nums.block - l.nums.r := by
      rw [LigeroCert.nums_block]
      rfl
    show (TreeLayout.prefixRows l.Sh np * l.Sh.w + nw + Fintype.card Full + l.Sh.w - 1) / l.Sh.w =
      _
    rw [TreeLayout.prefixRows, hw, Nat.add_assoc (_ * _) nw]
    rfl
  · rw [R.numbers_eval hc]
    show (TreeLayout.prefixRows n.shape np * n.shape.w + nw + Fintype.card Full + n.shape.w - 1) /
      n.shape.w = _
    rw [TreeLayout.prefixRows, EvalNums.shape_w, Nat.add_assoc (_ * _) nw]
    rfl

/-- **The opening test reads at most the numbers' elements** (`OpeningFig.loadElems`) at its
witness rows, its prepared rows and its products: Ligero's at most six extra rows of the mask
test (`Masking.extra_le_six`), the evaluation test's exactly. -/
theorem elems_numbers_le :
    (R.numbers.data np nw Full products Lin rows hQ).transcript.commitElems +
        (R.numbers.data np nw Full products Lin rows hQ).transcript.testElems ≤
      R.cert.fig.loadElems (R.numbers.witnessRows np nw Full)
        (Fintype.card (Ligero.Routing.PreparedRow Lin Q)) (Fintype.card Q) := by
  rcases hc : R.cert with l | n
  · rw [OpeningNumbers.elems_data_published (R.numbers_ligero hc) hQ, R.numbers_ligero hc]
    have hw : (R.Pk.numbers l (R.validB_of_cert hc)).Sh.w = l.nums.block - l.nums.r := by
      rw [LigeroCert.nums_block]
      rfl
    have hx := TreeLayout.Masking.extra_le_six (R.Pk.numbers l (R.validB_of_cert hc)).masking
    rw [hw]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_left hx _)) _
  · exact le_of_eq ((congrArg (fun x : FieldProof.OpeningTest.Nums => x.commitElems + x.testElems)
      (R.toNums_numbers_eval hQ hc)).trans rfl)

/-- **The opening test's leaves have at most the numbers' bytes** (`OpeningFig.leafBytesWithin`)
when it reads at most `m` elements, under `OpeningFig.leafOk`: Ligero's data rows and the
evaluation test's batched rows are at most `m`. -/
theorem leafBytes_numbers_le {m fb : ℕ} (hn : R.cert.fig.leafOk = true)
    (hm : (R.numbers.data np nw Full products Lin rows hQ).transcript.commitElems +
      (R.numbers.data np nw Full products Lin rows hQ).transcript.testElems ≤ m) :
    (R.numbers.data np nw Full products Lin rows hQ).transcript.leafBytes fb ≤
      R.cert.fig.leafBytesWithin fb m := by
  rcases hc : R.cert with l | n
  · rw [hc] at hn
    exact OpeningNumbers.leafBytes_le_data_published (R.numbers_ligero hc) hQ
      (of_decide_eq_true hn) hm
  · have h := R.toNums_numbers_eval (np := np) (nw := nw) (Full := Full) (products := products)
      (Lin := Lin) (rows := rows) hQ hc
    have hl : (R.numbers.data np nw Full products Lin rows hQ).transcript.leafBytes fb =
        (1 + fb) + (9 + (R.numbers.witnessRows np nw Full + 2) * fb) :=
      congrFun (congrArg FieldProof.OpeningTest.Nums.leafBytes h) fb
    have he : (R.numbers.data np nw Full products Lin rows hQ).transcript.commitElems =
        (R.numbers.witnessRows np nw Full + 2) * (n.s + 1) :=
      congrArg FieldProof.OpeningTest.Nums.commitElems h
    rw [hl]
    rw [he] at hm
    have := Nat.le_mul_of_pos_right (R.numbers.witnessRows np nw Full + 2)
      (show 0 < n.s + 1 by omega)
    have := Nat.mul_le_mul_right fb (show R.numbers.witnessRows np nw Full + 2 ≤ m by omega)
    show _ ≤ (1 + fb) + (9 + m * fb)
    omega

/-! ### The loads of a domain's opening test -/

/-- **Some reader of the domain reads the nonzero reader**: the single-hand GKR, or a covered
batch (unmerged, on columns or on bits) at the linear terminal (not the product terminal). The
merged batches, the two-hand GKR and the product terminal read only the field reader. -/
@[expose] def readsNonzeroB : Bool :=
  R.forms.gkr == .singleHand ||
    ((ir.cbatches d R.Pk).any fun cb => R.forms.batch cb.idx != .products) ||
    (ir.sumBatches d R.Pk).any fun sb => R.forms.batch sb.cb.idx != .products

/-- **Where no reader reads the nonzero reader, the GKR is two-hand.** -/
theorem gkr_of_readsNonzeroB (h : R.readsNonzeroB = false) : R.forms.gkr = .twoHand := by
  simp only [readsNonzeroB, Bool.or_eq_false_iff] at h
  cases hg : R.forms.gkr
  · rfl
  · simp [hg] at h

/-- **Where no reader reads the nonzero reader, every covered batch on columns is at the product
terminal.** -/
theorem cbatch_of_readsNonzeroB (h : R.readsNonzeroB = false) {cb : ir.CBatch I d .columns}
    (hcb : cb ∈ ir.cbatches d R.Pk) : R.forms.batch cb.idx = .products := by
  simp only [readsNonzeroB, Bool.or_eq_false_iff, List.any_eq_false] at h
  have := h.1.2 cb hcb
  cases ht : R.forms.batch cb.idx
  · rfl
  · simp [ht] at this

/-- **Where no reader reads the nonzero reader, every covered batch on bits is at the product
terminal.** -/
theorem sumBatch_of_readsNonzeroB (h : R.readsNonzeroB = false) {sb : ir.SCBatch I d}
    (hsb : sb ∈ ir.sumBatches d R.Pk) : R.forms.batch sb.cb.idx = .products := by
  simp only [readsNonzeroB, Bool.or_eq_false_iff, List.any_eq_false] at h
  have := h.2 sb hsb
  cases ht : R.forms.batch sb.cb.idx
  · rfl
  · simp [ht] at this

/-- **The nonzero reader's load where some reader reads it** (`readsNonzeroB`), none elsewhere. -/
@[expose] def nonzeroFacet : SPBCS.Load :=
  bif R.readsNonzeroB then R.cod.readers.nonzero.load else ⟨0, 0⟩

/-- **At a ground column point, the column query's draws after one draw of the test bytes are the
column point's load.** -/
theorem add_le_columnLoad {n : EvalNums} (h : R.cert.columnGrind = some n) :
    SPBCS.Load.add ⟨1, IOP.grindTestBytes n.w⟩
        ⟨R.cert.fig.queries, SPBCS.Rejection.byteLen R.cert.fig.leaves⟩ ≤ R.cert.fig.columnLoad := by
  rcases hc : R.cert with l | n'
  · simp [hc, OpeningCert.columnGrind] at h
  · have hn : n' = n := by
      simp only [hc, OpeningCert.columnGrind] at h
      split_ifs at h
      exact Option.some_inj.1 h
    subst hn
    exact le_rfl

/-- **The domain's load figure at `L` reads**: `L` elements at the field reader, the column point's
load (`OpeningFig.columnLoad`), the first round's reader (`OpeningFig.firstLoadAt`, none at Ligero), and the
nonzero reader's where some reader reads it (`nonzeroFacet`: the linear terminal and the
single-hand GKR). -/
@[expose] def loadFig (L : ℕ) : SPBCS.Load :=
  (((R.cod.rd.load.nsmul L).max R.cert.fig.columnLoad).max
    (R.cert.fig.firstLoadAt R.cod.rd.load)).max R.nonzeroFacet

/-- **The column point's load is within the load figure.** -/
theorem columnLoad_le_loadFig (L : ℕ) : R.cert.fig.columnLoad ≤ R.loadFig L :=
  ((SPBCS.Load.le_max_right _ _).trans (SPBCS.Load.le_max_left _ _)).trans
    (SPBCS.Load.le_max_left _ _)

/-- **The load figure grows with the reads.** -/
theorem loadFig_mono {L L' : ℕ} (h : L ≤ L') : R.loadFig L ≤ R.loadFig L' :=
  ⟨max_le_max (max_le_max (max_le_max (Nat.mul_le_mul_right R.cod.rd.load.draws h) le_rfl) le_rfl)
    le_rfl, le_rfl⟩

/-- **The opening test's load bound at the field's reader is within the load figure** at its
test elements: at a Ligero certificate it is the figure without the first round's term
(`OpeningNumbers.loadBound_data_published`, `queries_numbers`, `leaves_numbers`); at evaluation
numbers the field reader's single draw is within the first round's reader's load
(`OpeningNumbers.loadBound_data_eval`, `OpeningFig.le_firstLoadAt_eval`). -/
theorem loadBound_numbers_le :
    (R.numbers.data np nw Full products Lin rows hQ).transcript.loadBound R.cod.rd ≤
      R.loadFig (R.numbers.data np nw Full products Lin rows hQ).transcript.testElems := by
  rcases hc : R.cert with l | n
  · rw [OpeningNumbers.loadBound_data_published (R.numbers_ligero hc) hQ,
      R.queries_numbers hQ, R.leaves_numbers hQ]
    refine le_trans (b := (R.cod.rd.load.nsmul _).max R.cert.fig.columnLoad)
      ⟨max_le_max le_rfl R.cert.fig.le_columnLoad.draws,
        max_le_max le_rfl R.cert.fig.le_columnLoad.bytes⟩ ?_
    unfold loadFig
    exact (SPBCS.Load.le_max_left _ _).trans (SPBCS.Load.le_max_left _ _)
  · have h1 := FigCheck.OpeningFig.le_firstLoadAt_eval n R.cod.rd.load
    unfold loadFig
    rw [OpeningNumbers.loadBound_data_eval (R.numbers_eval hc) hQ, hc, FieldCodec.firstRound_load]
    have hn : (R.Pk.evalNumbers n (R.fits_of_cert hc)).n = n := rfl
    simp only [hn, SPBCS.Load.max, SPBCS.Load.le_iff] at h1 ⊢
    exact ⟨by simp only [OpeningCert.fig, OpeningFig.columnLoad]; omega,
      by simp only [OpeningCert.fig, OpeningFig.columnLoad]; omega⟩

/-- **At most `L` draws of the field reader are within the load figure at `L`.** -/
theorem nsmul_le_loadFig {m L : ℕ} (h : m ≤ L) : R.cod.rd.load.nsmul m ≤ R.loadFig L :=
  (SPBCS.Load.nsmul_le_nsmul _ h).trans
    (((SPBCS.Load.le_max_left _ _).trans (SPBCS.Load.le_max_left _ _)).trans
      (SPBCS.Load.le_max_left _ _))

/-- **The nonzero reader's load is within the load figure** where some reader reads it. -/
theorem nonzero_le_loadFig (h : R.readsNonzeroB = true) (L : ℕ) :
    R.cod.readers.nonzero.load ≤ R.loadFig L := by
  have hf : R.nonzeroFacet = R.cod.readers.nonzero.load := by
    rw [nonzeroFacet, h]
    rfl
  exact hf ▸ SPBCS.Load.le_max_right _ _

/-- **At most `L` draws of the field reader or the nonzero reader's load are within the load
figure at `L`** where some reader reads the nonzero reader (the branches' bound,
`branchReaders_allLoads`). -/
theorem branchLoad_le_loadFig (h : R.readsNonzeroB = true) (L : ℕ) :
    (R.cod.readers.elem.load.nsmul L).max R.cod.readers.nonzero.load ≤ R.loadFig L :=
  ⟨max_le (R.nsmul_le_loadFig (m := L) le_rfl).draws (R.nonzero_le_loadFig h L).draws,
    max_le (R.nsmul_le_loadFig (m := L) le_rfl).bytes (R.nonzero_le_loadFig h L).bytes⟩

end FieldReady

end GordieHowe.RealizedProgram
