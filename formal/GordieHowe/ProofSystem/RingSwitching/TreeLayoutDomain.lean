-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.RingSwitching.TreeSpec
public import GordieHowe.ProofSystem.Ligero.MaskRow.Layout
public import GordieHowe.ProofSystem.Ligero.MaskRow.Opening
public import GordieHowe.ProofSystem.PolyTest.EvalLayout
public import GordieHoweNative.ProofSystem.PolyTest.EvalCharges

@[expose] public section

/-!
# A packing tree on the C++ tree layout

A member of the class of packing trees (`TreeSpec`) whose cells are the committed cells of the C++
tree layout (`GordieHowe.Ligero.MaskRow.TreeLayout.Coord`: `[prefix | root children's words | root own]`,
`tree_zk.h:350-351`) and whose subfield masks are prefix cells (`TreeLayout.IsPrefix`) is a tree
domain (`GordieHowe.RingSwitching.TreeFieldProof`) once a masked reduction on its logical
coordinates is given. The
opening test is one of two, held by its numbers (`OpeningNumbers`): Ligero with the prefix-row test
on the layout, with untested masks or the mask test (`OpeningNumbers.published`,
`TreeLayout.Numbers.setup`), or the evaluation test on the layout (`OpeningNumbers.eval`,
`PolyTest.Eval.LayoutNumbers.setup`), which needs a product-free closed reduction
(`OpeningNumbers.NeedsProductFree`). Every side condition of `TreeSpec.domainAt` is proved from the
layout (`TreeSpec.layoutDomain`): the prefix test's subfield is `S0` and the prefix cells cover the
subfield masks' cells (`OpeningNumbers.pre_test`). The honest prover's data of the commitment comes
from the layout too (`OpeningNumbers.honest`), and cells whose prefix lies in `S0` are admissible
(`OpeningNumbers.admissible`).

The errors at Ligero's numbers (`TreeSpec.knowledgeError_layoutDomain`, at numbers equal to
`OpeningNumbers.published L`): the masked reduction's,
`1/|K|` per combination of the tree, and the test and column bounds of the masking at the layout's
Ligero numbers with the joint subfield term when the prefix is nonempty
(`TreeLayout.Numbers.proofError`).
-/

namespace GordieHowe

open IOP PackingStage RelativePacking Ligero.MaskRow
open scoped NNReal

/-! ### The numbers of either opening test -/

/-- **The numbers of the opening test on the tree layout**: Ligero with the prefix-row test at its
numbers (`published`), or the evaluation test at its numbers with the reader of its first round's
challenges (`PolyTest.Eval.firstRoundOf`) and the field's element width `fb`, which its transcript's
grants read (`eval`). -/
inductive OpeningNumbers (K : Type) [Field K] [DecidableEq K] (S0 : Subfield K) where
  /-- Ligero with the prefix-row test at the numbers `L`. -/
  | published (L : TreeLayout.Numbers K S0)
  /-- The evaluation test at the numbers `L`, the first round's reader `first` and the element
  width `fb`. -/
  | eval (L : PolyTest.Eval.LayoutNumbers K S0)
      (first : PolyTest.Eval.FirstRound K (PolyTest.Eval.FirstChallenge K L.n.first)) (fb : ℕ)

namespace OpeningNumbers

variable {K : Type} [Field K] [DecidableEq K] {S0 : Subfield K}

/-- **The test admits no product triple**: false at Ligero, true at the evaluation test, whose
setup is stated for an empty product type. -/
def NeedsProductFree : OpeningNumbers K S0 → Prop
  | .published _ => False
  | .eval .. => True

/-- **Ligero needs no product-free reduction**: its premise `NeedsProductFree` is false. -/
theorem isEmpty_published (L : TreeLayout.Numbers K S0) (Q : Type) :
    (published L).NeedsProductFree → IsEmpty Q :=
  False.elim

variable [Fintype K] [DecidablePred (· ∈ S0)] (N : OpeningNumbers K S0) (np nw : ℕ) (Full : Type)
  [Fintype Full] [Encodable Full] {Q : Type} [Fintype Q] [Encodable Q]
  (products : Ligero.Routing.ProductLayout (TreeLayout.Coord np nw Full) Q) (Lin : Type)
  [Fintype Lin]
  [Encodable Lin] {Ctx : Type} (rows : Ctx → Lin → AffineForm K (TreeLayout.Coord np nw Full))

/-- **The opening test at the numbers** (`Setup.toOpening`): Ligero's setup on the layout
(`TreeLayout.Numbers.setup`) or the evaluation test's (`PolyTest.Eval.LayoutNumbers.setup`), the
latter at an empty product type (`hQ`). -/
def test (hQ : N.NeedsProductFree → IsEmpty Q) :
    FieldProof.OpeningTest K (TreeLayout.Coord np nw Full) products Lin np Ctx rows :=
  match N, hQ with
  | .published L, _ => (L.setup np nw Full products Lin).toOpening rows
  | .eval L _ _, hQ =>
    haveI : IsEmpty Q := hQ trivial
    (L.setup np nw Full products Lin).toOpening rows

/-- **The opening test's transcript data** (`Setup.toData`): the evaluation test's at its first
round's reader and element width. -/
def data (hQ : N.NeedsProductFree → IsEmpty Q) : (N.test np nw Full products Lin rows hQ).Data :=
  match N, hQ with
  | .published L, _ => (L.setup np nw Full products Lin).toData rows
  | .eval L first fb, hQ =>
    haveI : IsEmpty Q := hQ trivial
    (L.setup np nw Full products Lin).toData rows first fb

/-- **The opening test's soundness** (`Setup.toSound`). -/
noncomputable def sound (hQ : N.NeedsProductFree → IsEmpty Q) :
    (N.test np nw Full products Lin rows hQ).Sound :=
  match N, hQ with
  | .published L, _ => (L.setup np nw Full products Lin).toSound rows
  | .eval L _ _, hQ =>
    haveI : IsEmpty Q := hQ trivial
    (L.setup np nw Full products Lin).toSound rows

/-- **The opening test's simulator** at the layout's honest data (`Setup.toSim` at
`TreeLayout.Numbers.hidingData` or `PolyTest.Eval.LayoutNumbers.hidingData`).

Running time: one run of the test's simulator (`Setup.sim`'s and `Setup.honestSim`'s docstrings).
This running time is argued here, not proved in Lean. -/
def sim (hQ : N.NeedsProductFree → IsEmpty Q) :
    (N.test np nw Full products Lin rows hQ).commitProve.Sim :=
  match N, hQ with
  | .published L, _ =>
    (L.setup np nw Full products Lin).toSim rows (L.hidingData np nw Full products Lin)
  | .eval L _ _, hQ =>
    haveI : IsEmpty Q := hQ trivial
    (L.setup np nw Full products Lin).toSim rows (L.hidingData np nw Full products Lin)

/-- **The opening test's honest prover** at the layout's honest data (`Setup.toHonest`), simulated
by `sim`. -/
noncomputable def honest (hQ : N.NeedsProductFree → IsEmpty Q) :
    (N.test np nw Full products Lin rows hQ).commitProve.Honest
      (N.sim np nw Full products Lin rows hQ) :=
  match N, hQ with
  | .published L, _ =>
    (L.setup np nw Full products Lin).toHonest rows (L.hidingData np nw Full products Lin)
  | .eval L _ _, hQ =>
    haveI : IsEmpty Q := hQ trivial
    (L.setup np nw Full products Lin).toHonest rows (L.hidingData np nw Full products Lin)

variable {np nw Full products Lin rows} in
/-- **Cells whose prefix lies in `S0` are admissible** for the opening test's honest prover
(`TreeLayout.Numbers.admissible_hiding`, `PolyTest.Eval.LayoutNumbers.admissible_hiding`). -/
theorem admissible (hQ : N.NeedsProductFree → IsEmpty Q) {x : TreeLayout.Coord np nw Full → K}
    (hx : ∀ j, x (TreeLayout.prefixCell np nw Full j) ∈ S0) :
    (N.honest np nw Full products Lin rows hQ).Admissible x := by
  match N, hQ with
  | .published L, _ => exact Setup.admissible_toHonest (L.admissible_hiding hx)
  | .eval L _ _, hQ =>
    have : IsEmpty Q := hQ trivial
    exact L.admissible_hiding hx

/-- **The opening test's prefix cells are the layout's**, with the subfield `S0`. -/
theorem pre_test (hQ : N.NeedsProductFree → IsEmpty Q) :
    (N.test np nw Full products Lin rows hQ).pre =
      TreeLayout.Numbers.prefixCells (E := S0) np nw Full :=
  match N, hQ with
  | .published L, _ => L.pre_setup np nw Full products Lin
  | .eval _ _ _, _ => rfl

/-! ### The charges of the opening test, per test -/

variable {N np nw Full products Lin rows}

/-- **The commit rounds' charges at Ligero's numbers**: the commit bound of the numbers. -/
theorem commitCharges_sound_published {L : TreeLayout.Numbers K S0} (h : N = .published L)
    (hQ : N.NeedsProductFree → IsEmpty Q) :
    (N.sound np nw Full products Lin rows hQ).commitCharges = .diag [L.bounds.commit] := by
  subst h
  show PartCharges.diag [(L.setup np nw Full products Lin).bounds.commit] = _
  rw [TreeLayout.Numbers.bounds_setup]

/-- **The proof phase's charges at Ligero's numbers**: the test bound of the numbers, and the
column bound with the joint subfield term when the prefix is nonempty. -/
theorem charges_sound_published {L : TreeLayout.Numbers K S0} (h : N = .published L)
    (hQ : N.NeedsProductFree → IsEmpty Q) :
    (N.sound np nw Full products Lin rows hQ).charges = .diag [L.bounds.test,
      L.bounds.column + (if np = 0 then 0 else
        Ligero.SubfieldTest.jointSubfieldError L.Sh.block L.Sh.N L.Sh.nreq)] := by
  subst h
  show ((L.setup np nw Full products Lin).toSound rows).charges = _
  simp only [Setup.toSound]
  rw [TreeLayout.Numbers.bounds_setup, TreeLayout.Numbers.t_setup]
  try rfl

/-- **The commit rounds' charges at the evaluation test's numbers**: the commit error
`C(N, k + 2s + 1) / |K|^(s+1)` (`PolyTest.Commit.commitError`). -/
theorem commitCharges_sound_eval {L : PolyTest.Eval.LayoutNumbers K S0}
    {first : PolyTest.Eval.FirstRound K (PolyTest.Eval.FirstChallenge K L.n.first)} {fb : ℕ}
    (h : N = .eval L first fb) (hQ : N.NeedsProductFree → IsEmpty Q) :
    (N.sound np nw Full products Lin rows hQ).commitCharges =
      .diag [(L.n.N.choose L.n.a : ℝ≥0) / (Fintype.card K : ℝ≥0) ^ (L.n.s + 1)] := by
  subst h
  show PartCharges.diag [((L.Sh.N.choose (L.n.k + 2 * L.n.s + 1) : ℕ) : ℝ≥0) /
    (Fintype.card K : ℝ≥0) ^ (L.n.s + 1)] = _
  rw [EvalNums.shape_N]
  rfl

/-- **The proof phase's charges at the evaluation test's numbers**: `proofCharges` at the numbers'
rounds and column error `((a − 1)_t + [np ≠ 0] (k − 1 + s)_t) / (N)_t`. -/
theorem charges_sound_eval {L : PolyTest.Eval.LayoutNumbers K S0}
    {first : PolyTest.Eval.FirstRound K (PolyTest.Eval.FirstChallenge K L.n.first)} {fb : ℕ}
    (h : N = .eval L first fb) (hQ : N.NeedsProductFree → IsEmpty Q) :
    (N.sound np nw Full products Lin rows hQ).charges =
      PolyTest.Eval.proofCharges K (PolyTest.Eval.FirstChallenge K L.n.first) L.n.nu
        (PolyTest.columnErrorOf L.n.N L.n.k L.n.s L.n.a L.n.t 0 np) := by
  subst h
  show PolyTest.Eval.proofCharges K (PolyTest.Eval.FirstChallenge K L.n.first) L.n.nu
    (PolyTest.columnErrorOf L.Sh.N L.n.k L.n.s L.n.a L.n.t 0 np) = _
  rw [EvalNums.shape_N]

/-- **The commit rounds end with a prover round**: the response after the batching challenge, at
either test. -/
theorem endsProver_commitRounds (hQ : N.NeedsProductFree → IsEmpty Q) :
    (N.test np nw Full products Lin rows hQ).commitProve.commitRounds.EndsProver := by
  match N, hQ with
  | .published L, _ => exact (L.setup np nw Full products Lin).endsProver_commitRounds rows
  | .eval _ _ _, _ => exact ⟨Nat.two_pos, rfl⟩

variable (np) in
/-- **The bits of proof of work on the column query**: the evaluation test's `w`
(`lib/gordiehowe/domain.h:758-763`); none at Ligero. -/
def columnBits : OpeningNumbers K S0 → ℕ
  | .published _ => 0
  | .eval L _ _ => L.n.w

variable (np) in
/-- **The proof phase's charges with grinding**: at the evaluation test the column error over
`2^w` (`PolyTest.columnErrorOf` at `w`, `columnBits`), as the C++ charges it
(`lib/gordiehowe/domain.h:758-763`); at Ligero the proof phase's charges
(`charges_sound_published`). -/
noncomputable def groundCharges : OpeningNumbers K S0 → PartCharges ℝ≥0
  | .published L => .diag [L.bounds.test, L.bounds.column + (if np = 0 then 0 else
      Ligero.SubfieldTest.jointSubfieldError L.Sh.block L.Sh.N L.Sh.nreq)]
  | .eval L _ _ => PolyTest.Eval.proofCharges K (PolyTest.Eval.FirstChallenge K L.n.first) L.n.nu
      (PolyTest.columnErrorOf L.n.N L.n.k L.n.s L.n.a L.n.t L.n.w np)

/-- **The proof phase's errors weighted by the grind are within the charges with grinding**: the
weights at most `1`, and at most `2^-columnBits` at the last round when it follows a prover round
(the column query; `PartCharges.BoundsAt.ground` at `Setup.boundsAt_error`,
`PolyTest.columnErrorOf_eq_div`). -/
theorem bounds_groundCharges (hQ : N.NeedsProductFree → IsEmpty Q)
    {w : (N.test np nw Full products Lin rows hQ).commitProve.spec.ChallengeIdx → ℝ≥0}
    (hw : ∀ j, w j ≤ 1)
    (hlast : ∀ j, (j.1 : ℕ) + 1 = (N.test np nw Full products Lin rows hQ).commitProve.n →
      (N.test np nw Full products Lin rows hQ).commitProve.spec.AfterProver j.1 →
        w j ≤ (2 ^ N.columnBits)⁻¹) :
    (N.groundCharges np).Bounds fun j => (N.sound np nw Full products Lin rows hQ).error j * w j := by
  match N, hQ, w, hw, hlast with
  | .published L, hQ, w, hw, _ =>
    have hb := (OpeningNumbers.published L).sound np nw Full products Lin rows hQ |>.bounds
    rw [charges_sound_published rfl] at hb
    exact hb.of_le fun j => mul_le_of_le_one_right zero_le (hw j)
  | .eval L first fb, hQ, w, hw, hlast =>
    have : IsEmpty Q := hQ trivial
    let S := L.setup np nw Full products Lin
    have h := S.boundsAt_error.ground (e' := fun j => S.error j * w j) (p := (2 ^ L.n.w)⁻¹)
      (fun j _ => mul_le_of_le_one_right zero_le (hw j))
      (mul_le_mul' S.boundsAt_error.le_at (hlast _ S.columnIdx_last S.columnIdx_afterProver))
    refine PartCharges.Bounds.of_eq (L := (2 / (Fintype.card K : ℝ≥0) ::
      1 / (Fintype.card K : ℝ≥0) ::
        PolyTest.Eval.roundsCharges K (PolyTest.Eval.FirstChallenge K L.n.first) L.n.nu) ++
      [PolyTest.columnErrorOf L.Sh.N L.n.k L.n.s L.n.a L.n.t 0 np * (2 ^ L.n.w)⁻¹]) ?_ h
    rw [PolyTest.columnErrorOf_eq_div L.n.N, div_eq_mul_inv, EvalNums.shape_N]
    rfl

/-- **The commit rounds' charges at the numbers do not depend on the products, the rows or the
reduction** (`commitCharges_sound_published`, `commitCharges_sound_eval`). -/
theorem commitCharges_sound_congr {Q' : Type} [Fintype Q'] [Encodable Q']
    {products' : Ligero.Routing.ProductLayout (TreeLayout.Coord np nw Full) Q'} {Lin' : Type}
    [Fintype Lin'] [Encodable Lin'] {Ctx' : Type}
    {rows' : Ctx' → Lin' → AffineForm K (TreeLayout.Coord np nw Full)}
    (hQ : N.NeedsProductFree → IsEmpty Q) (hQ' : N.NeedsProductFree → IsEmpty Q') :
    (N.sound np nw Full products Lin rows hQ).commitCharges =
      (N.sound np nw Full products' Lin' rows' hQ').commitCharges := by
  cases N with
  | published L => rw [commitCharges_sound_published rfl, commitCharges_sound_published rfl]
  | eval L first fb => rw [commitCharges_sound_eval rfl, commitCharges_sound_eval rfl]

/-- **The proof phase's charges at the numbers do not depend on the products, the rows or the
reduction** (`charges_sound_published`, `charges_sound_eval`). -/
theorem charges_sound_congr {Q' : Type} [Fintype Q'] [Encodable Q']
    {products' : Ligero.Routing.ProductLayout (TreeLayout.Coord np nw Full) Q'} {Lin' : Type}
    [Fintype Lin'] [Encodable Lin'] {Ctx' : Type}
    {rows' : Ctx' → Lin' → AffineForm K (TreeLayout.Coord np nw Full)}
    (hQ : N.NeedsProductFree → IsEmpty Q) (hQ' : N.NeedsProductFree → IsEmpty Q') :
    (N.sound np nw Full products Lin rows hQ).charges =
      (N.sound np nw Full products' Lin' rows' hQ').charges := by
  cases N with
  | published L => rw [charges_sound_published rfl, charges_sound_published rfl]
  | eval L first fb => rw [charges_sound_eval rfl, charges_sound_eval rfl]

/-! ### The transcript numbers of the opening test, per test -/

variable (np nw Full) in
/-- **The witness rows of the layout at the numbers**: the rows of width `w` that hold the
layout's positions (`TreeLayout.shapeAt`), at Ligero's shape or the evaluation test's. -/
def witnessRows : OpeningNumbers K S0 → ℕ
  | .published L => (TreeLayout.shapeAt L.valid np nw Full 0 0).witnessRows
  | .eval L _ _ => L.witnessRows np nw Full

/-- **The opening test has two commit rounds**, at either test. -/
theorem nCommit_data (hQ : N.NeedsProductFree → IsEmpty Q) :
    (N.data np nw Full products Lin rows hQ).transcript.nCommit = 2 := by
  cases N <;> rfl

/-- **Ligero's proof phase has three rounds.** -/
theorem nProof_data_published {L : TreeLayout.Numbers K S0} (h : N = .published L)
    (hQ : N.NeedsProductFree → IsEmpty Q) :
    (N.data np nw Full products Lin rows hQ).transcript.nProof = 3 := by
  subst h
  rfl

/-- **Ligero's leaves are the code length** of its shape. -/
theorem leaves_data_published {L : TreeLayout.Numbers K S0} (h : N = .published L)
    (hQ : N.NeedsProductFree → IsEmpty Q) :
    (N.data np nw Full products Lin rows hQ).transcript.leaves = L.Sh.N := by
  subst h
  rfl

/-- **Ligero queries its shape's `nreq` leaves.** -/
theorem queries_data_published {L : TreeLayout.Numbers K S0} (h : N = .published L)
    (hQ : N.NeedsProductFree → IsEmpty Q) :
    (N.data np nw Full products Lin rows hQ).transcript.queries = L.Sh.nreq := by
  subst h
  exact TreeLayout.Numbers.t_setup ..

/-- **Ligero's proof-phase codecs need** `9 + N · fb` bytes twice or `9 + (2 · block − 1) · fb`
bytes twice, at its shape. -/
theorem writeBytes_data_published {L : TreeLayout.Numbers K S0} (h : N = .published L)
    (hQ : N.NeedsProductFree → IsEmpty Q) (fb : ℕ) :
    (N.data np nw Full products Lin rows hQ).transcript.writeBytes fb =
      max ((9 + L.Sh.N * fb) + (9 + L.Sh.N * fb))
        ((9 + (2 * L.Sh.block - 1) * fb) + (9 + (2 * L.Sh.block - 1) * fb)) := by
  subst h
  rfl

/-- **Ligero's commit-round codecs need** `9 + nrep · block · fb` bytes, at its shape. -/
theorem commitWriteBytes_data_published {L : TreeLayout.Numbers K S0} (h : N = .published L)
    (hQ : N.NeedsProductFree → IsEmpty Q) (fb : ℕ) :
    (N.data np nw Full products Lin rows hQ).transcript.commitWriteBytes fb =
      9 + L.Sh.nrep * L.Sh.block * fb := by
  subst h
  change 9 + (L.setup np nw Full products Lin).nrep * L.Sh.block * fb = _
  rw [TreeLayout.Numbers.nrep_setup]

/-- **Ligero's commit rounds grant nothing.** -/
theorem commitGrant_data_published {L : TreeLayout.Numbers K S0} (h : N = .published L)
    (hQ : N.NeedsProductFree → IsEmpty Q) :
    (N.data np nw Full products Lin rows hQ).transcript.commitGrant = 0 := by
  subst h
  rfl

/-- **Ligero's proof phase grants nothing.** -/
theorem proofGrant_data_published {L : TreeLayout.Numbers K S0} (h : N = .published L)
    (hQ : N.NeedsProductFree → IsEmpty Q) :
    (N.data np nw Full products Lin rows hQ).transcript.proofGrant = 0 := by
  subst h
  rfl

/-- **Ligero reads its data rows `nrep` times, its prepared rows and its product groups**: the
commit elements are `nrep` copies of the witness rows, three product groups of `w` products and the
masking's extra rows; the test elements the prepared rows and the product groups. -/
theorem elems_data_published {L : TreeLayout.Numbers K S0} (h : N = .published L)
    (hQ : N.NeedsProductFree → IsEmpty Q) :
    (N.data np nw Full products Lin rows hQ).transcript.commitElems +
        (N.data np nw Full products Lin rows hQ).transcript.testElems =
      L.Sh.nrep * ((TreeLayout.shapeAt L.valid np nw Full 0 0).witnessRows +
          3 * ((Fintype.card Q + L.Sh.w - 1) / L.Sh.w) + L.masking.extra) +
        (Fintype.card (Ligero.Routing.PreparedRow Lin Q) +
          (Fintype.card Q + L.Sh.w - 1) / L.Sh.w) := by
  subst h
  change (L.setup np nw Full products Lin).nrep * _ + _ = _
  rw [TreeLayout.Numbers.nrep_setup]
  rfl

/-- **Ligero's leaves have at most `(9 + (nrep + m) · fb) + 2 (1 + fb)` bytes** when it reads at
most `m` elements and repeats its low-degree test: its data rows are at most `m`. -/
theorem leafBytes_le_data_published {L : TreeLayout.Numbers K S0} (h : N = .published L)
    (hQ : N.NeedsProductFree → IsEmpty Q) {m fb : ℕ} (hn : 0 < L.Sh.nrep)
    (hm : (N.data np nw Full products Lin rows hQ).transcript.commitElems +
      (N.data np nw Full products Lin rows hQ).transcript.testElems ≤ m) :
    (N.data np nw Full products Lin rows hQ).transcript.leafBytes fb ≤
      (9 + (L.Sh.nrep + m) * fb) + ((1 + fb) + (1 + fb)) := by
  subst h
  change (L.setup np nw Full products Lin).nrep * (L.setup np nw Full products Lin).R + _ ≤ m at hm
  change (9 + ((L.setup np nw Full products Lin).nrep + (L.setup np nw Full products Lin).R) * fb) +
    _ ≤ _
  rw [TreeLayout.Numbers.nrep_setup] at hm ⊢
  have := Nat.le_mul_of_pos_left (L.setup np nw Full products Lin).R hn
  have hR : (L.setup np nw Full products Lin).R ≤ m := by omega
  have := Nat.mul_le_mul_right fb (Nat.add_le_add_left hR L.Sh.nrep)
  omega

/-- **Ligero's load bound**: its test elements' draws or the column query's draws of its leaves'
bytes. -/
theorem loadBound_data_published {L : TreeLayout.Numbers K S0} (h : N = .published L)
    (hQ : N.NeedsProductFree → IsEmpty Q) (rd : SPBCS.CReader K) :
    (N.data np nw Full products Lin rows hQ).transcript.loadBound rd =
      (rd.load.nsmul (N.data np nw Full products Lin rows hQ).transcript.testElems).max
        ⟨(N.data np nw Full products Lin rows hQ).transcript.queries,
          SPBCS.Rejection.byteLen (N.data np nw Full products Lin rows hQ).transcript.leaves⟩ := by
  subst h
  rfl

/-- **The evaluation test's load bound**: its test elements' draws, the field's reader, the first
round's reader or the column query's draws. -/
theorem loadBound_data_eval {L : PolyTest.Eval.LayoutNumbers K S0}
    {first : PolyTest.Eval.FirstRound K (PolyTest.Eval.FirstChallenge K L.n.first)} {fb : ℕ}
    (h : N = .eval L first fb) (hQ : N.NeedsProductFree → IsEmpty Q) (rd : SPBCS.CReader K) :
    (N.data np nw Full products Lin rows hQ).transcript.loadBound rd =
      (((rd.load.nsmul (N.data np nw Full products Lin rows hQ).transcript.testElems).max
        rd.load).max first.reader.load).max ⟨L.n.t, SPBCS.Rejection.byteLen L.n.N⟩ := by
  subst h
  have hN : L.Sh.N = L.n.N := EvalNums.shape_N _
  show _ = (((rd.load.nsmul _).max rd.load).max first.reader.load).max
    ⟨L.n.t, SPBCS.Rejection.byteLen L.n.N⟩
  rw [← hN]
  rfl

/-- **The evaluation test's transcript numbers are its numbers'** (`EvalNums.openingNums`) at the
layout's witness rows, the prepared rows' count of linear rows and the element width. -/
theorem toNums_data_eval {L : PolyTest.Eval.LayoutNumbers K S0}
    {first : PolyTest.Eval.FirstRound K (PolyTest.Eval.FirstChallenge K L.n.first)} {fb : ℕ}
    (h : N = .eval L first fb) (hQ : N.NeedsProductFree → IsEmpty Q) :
    (N.data np nw Full products Lin rows hQ).transcript.toNums =
      L.n.openingNums (L.witnessRows np nw Full)
        (Fintype.card (Ligero.Routing.PreparedRow Lin Q)) fb := by
  subst h
  have hN : L.Sh.N = L.n.N := EvalNums.shape_N _
  have hp : (1 + (1 + 1)) + (roundLength L.n.nu + (1 + 1)) = PolyTest.Eval.proofRounds L.n.nu := by
    rw [roundLength_eq, PolyTest.Eval.proofRounds]
    omega
  show ({ writeBytes := fun fb => max (1 + fb) (max (2 * (1 + fb)) (9 + L.n.k * fb))
          commitWriteBytes := fun fb => 9 + (L.n.k + L.n.s) * fb
          leafBytes := fun fb => (1 + fb) + (9 + (L.witnessRows np nw Full + 2) * fb)
          queries := L.n.t
          leaves := L.Sh.N
          testElems := L.witnessRows np nw Full + Fintype.card (Ligero.Routing.PreparedRow Lin Q)
          commitElems := (L.witnessRows np nw Full + 2) * (L.n.s + 1)
          nCommit := 2
          nProof := (1 + (1 + 1)) + (roundLength L.n.nu + (1 + 1))
          commitGrant := FieldProof.OpeningTest.elemsGrant
            ((L.witnessRows np nw Full + 2) * (L.n.s + 1)) fb
          proofGrant := FieldProof.OpeningTest.elemsGrant
            (L.witnessRows np nw Full + Fintype.card (Ligero.Routing.PreparedRow Lin Q)) fb } :
        FieldProof.OpeningTest.Nums) = _
  rw [hN, hp]
  rfl

end OpeningNumbers

namespace TreeSpec

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : ℕ} [ExpChar K p] {np nw : ℕ}
  {Full : Type} [Fintype Full] [DecidableEq Full] [Encodable Full] {S0 : Subfield K} [DecidablePred
      (· ∈ S0)]
  {V Pub : Type} {nc : ℕ} {R : (TreeLayout.Coord np nw Full → K) → Prop}
  (T : TreeSpec K p (TreeLayout.Coord np nw Full) S0 (TreeLayout.IsPrefix np nw Full) R V nc)
  (L : TreeLayout.Numbers K S0) (N : OpeningNumbers K S0)
  (maskedReduction : FieldProof.MaskedReduction K (TreeLayout.Coord np nw Full) Pub (TreeLayout.Coord np nw Full → K) id V nc)
  (routes : T.path.Routes maskedReduction) (hR : ∀ x, R x)

/-- **The commitment of a member on the tree layout**: Ligero with the prefix-row test at the
Ligero numbers `L` (`TreeLayout.Numbers.setup`), on the products and rows of the closed tree. -/
abbrev layoutSetup :=
  L.setup np nw Full (T.path.close maskedReduction).products (T.path.close maskedReduction).Lin

/-- **The commitment's opening test** of a member on the tree layout (`Setup.toOpening`). -/
abbrev layoutOpening :=
  (T.layoutSetup L maskedReduction).toOpening (T.path.close maskedReduction).rowsAt

variable (hQ : N.NeedsProductFree → IsEmpty (T.path.close maskedReduction).Q)

/-- **A member of the class on the C++ tree layout is a tree domain** (`TreeSpec.domainAt`): the
masked reduction on its logical coordinates with the routing obligations, and the opening test at
the numbers `N` on the layout (`OpeningNumbers.test`: Ligero with the prefix-row test, with
untested masks or the mask test, or the evaluation test at a product-free closed reduction, `hQ`),
whose subfield is `S0` and whose prefix cells are the cells `IsPrefix` names
(`OpeningNumbers.pre_test`), with its transcript data (`OpeningNumbers.data`). -/
def layoutDomain : RingSwitching.TreeFieldProof K p (TreeLayout.Coord np nw Full) V Pub nc :=
  T.domainAt maskedReduction routes
    (N.test np nw Full (T.path.close maskedReduction).products (T.path.close maskedReduction).Lin
      (T.path.close maskedReduction).rowsAt hQ)
    (N.data np nw Full _ _ _ hQ)
    (by rw [OpeningNumbers.pre_test]; rfl)
    (fun _ h => by rw [OpeningNumbers.pre_test]; exact h) hR

omit [DecidableEq Full] in
/-- **At numbers equal to Ligero's the domain is Ligero's domain** (`OpeningNumbers.published`),
whose product-free premise is vacuous (`OpeningNumbers.isEmpty_published`). -/
theorem layoutDomain_published {L : TreeLayout.Numbers K S0} (h : N = .published L) :
    T.layoutDomain N maskedReduction routes hR hQ =
      T.layoutDomain (.published L) maskedReduction routes hR
        (OpeningNumbers.isEmpty_published L _) := by
  subst h
  rfl

/-- **The soundness of the opening test** of a member on the tree layout at the numbers `N`
(`OpeningNumbers.sound`). -/
noncomputable abbrev numbersSound : (T.layoutDomain N maskedReduction routes hR hQ).cp.Sound :=
  N.sound np nw Full _ _ _ hQ

/-- **The opening test's weighted errors are within its charges with grinding**
(`OpeningNumbers.bounds_groundCharges`) at weights at most `1`, and at most `2^-columnBits` at the
test's last round when it follows a prover round. -/
theorem numbersSound_groundBounds
    {w : (T.layoutDomain N maskedReduction routes hR hQ).cp.commitProve.spec.ChallengeIdx → ℝ≥0}
    (hw : ∀ j, w j ≤ 1)
    (hlast : ∀ j, (j.1 : ℕ) + 1 = (T.layoutDomain N maskedReduction routes hR hQ).cp.commitProve.n →
      (T.layoutDomain N maskedReduction routes hR hQ).cp.commitProve.spec.AfterProver j.1 →
        w j ≤ (2 ^ N.columnBits)⁻¹) :
    (N.groundCharges np).Bounds fun j =>
      (T.numbersSound N maskedReduction routes hR hQ).error j * w j :=
  OpeningNumbers.bounds_groundCharges hQ hw hlast

/-- **The simulator of the opening test** of a member on the tree layout at the numbers `N`
(`OpeningNumbers.sim`).

Running time: one run of the test's simulator (`OpeningNumbers.sim`'s docstring). This running
time is argued here, not proved in Lean. -/
abbrev numbersSim : (T.layoutDomain N maskedReduction routes hR hQ).cp.commitProve.Sim :=
  N.sim np nw Full _ _ _ hQ

/-- **The honest prover of the opening test** of a member on the tree layout at the numbers `N`
(`OpeningNumbers.honest`), simulated by `numbersSim`. -/
noncomputable abbrev numbersHonest :
    (T.layoutDomain N maskedReduction routes hR hQ).cp.commitProve.Honest
      (T.numbersSim N maskedReduction routes hR hQ) :=
  N.honest np nw Full _ _ _ hQ

omit [DecidableEq Full] in
/-- **Cells whose prefix lies in `S0` are admissible** for the opening test of a member on the tree
layout at the numbers `N` (`OpeningNumbers.admissible`). -/
theorem admissible_numbers {x : TreeLayout.Coord np nw Full → K}
    (hx : ∀ j, x (TreeLayout.prefixCell np nw Full j) ∈ S0) :
    (T.numbersHonest N maskedReduction routes hR hQ).Admissible x :=
  N.admissible hQ hx

/-- **The soundness of the commitment** of a member on the tree layout at Ligero's numbers
(`Setup.toSound`). -/
noncomputable def layoutSound : (T.layoutOpening L maskedReduction).Sound :=
  (T.layoutSetup L maskedReduction).toSound _

/-- **The commit rounds' charges of `layoutSound`**: the commit bound of the Ligero numbers. -/
theorem commitCharges_layoutSound :
    (T.layoutSound L maskedReduction).commitCharges = .diag [L.bounds.commit] := by
  show PartCharges.diag [(T.layoutSetup L maskedReduction).bounds.commit] = _
  rw [TreeLayout.Numbers.bounds_setup]

/-- **The proof phase's charges of `layoutSound`**: the test bound of the Ligero numbers, and the
column bound with the joint subfield term when the prefix is nonempty. -/
theorem charges_layoutSound :
    (T.layoutSound L maskedReduction).charges = .diag [L.bounds.test, L.bounds.column +
      (if np = 0 then 0 else
        Ligero.SubfieldTest.jointSubfieldError L.Sh.block L.Sh.N L.Sh.nreq)] := by
  simp only [layoutSound, Setup.toSound]
  rw [TreeLayout.Numbers.bounds_setup, TreeLayout.Numbers.t_setup]
  try rfl

/-- The commit error of `layoutSound` is the setup's. -/
theorem commitError_layoutSound :
    (T.layoutSound L maskedReduction).commitError =
      (T.layoutSetup L maskedReduction).commitError :=
  rfl

variable {N L}

omit [DecidableEq Full] in
/-- **The commit rounds' charges at Ligero's numbers**: the commit bound of the Ligero numbers
(`OpeningNumbers.commitCharges_sound_published`; the evaluation test's arm is
`OpeningNumbers.commitCharges_sound_eval`). -/
theorem commitCharges_numbersSound (h : N = .published L) :
    (T.numbersSound N maskedReduction routes hR hQ).commitCharges = .diag [L.bounds.commit] :=
  OpeningNumbers.commitCharges_sound_published h hQ

omit [DecidableEq Full] in
/-- **The proof phase's charges at Ligero's numbers**: the test bound of the Ligero numbers, and the
column bound with the joint subfield term when the prefix is nonempty
(`OpeningNumbers.charges_sound_published`; the evaluation test's arm is
`OpeningNumbers.charges_sound_eval`). -/
theorem charges_numbersSound (h : N = .published L) :
    (T.numbersSound N maskedReduction routes hR hQ).charges = .diag [L.bounds.test,
      L.bounds.column + (if np = 0 then 0 else
        Ligero.SubfieldTest.jointSubfieldError L.Sh.block L.Sh.N L.Sh.nreq)] :=
  OpeningNumbers.charges_sound_published h hQ

omit [DecidableEq Full] in
/-- **The commit-and-prove error of a member on the tree layout at Ligero's numbers** is the
commitment's proof-phase error `L.proofError np`. -/
theorem cpError_layoutDomain (h : N = .published L) :
    (T.layoutDomain N maskedReduction routes hR hQ).cpError
        (T.numbersSound N maskedReduction routes hR hQ) =
      L.proofError np := by
  subst h
  unfold RingSwitching.TreeFieldProof.cpError TreeLayout.Numbers.proofError
  erw [Setup.errorSum_toSound, TreeLayout.Numbers.bounds_setup, TreeLayout.Numbers.t_setup]
  rfl

variable {Wit : Type} {holds : Pub → Wit → Prop}
  {Rel : (T.layoutDomain N maskedReduction routes hR hQ).Relation holds}
  {ε : maskedReduction.spec.ChallengeIdx → ℝ≥0}
  (H : maskedReduction.Sound T.path.level.view Rel.sat ε)

/-- **The commit error of a member on the tree layout at Ligero's numbers** is the commit bound of
the Ligero numbers: one commit challenge (`Setup.card_commitIdx_toOpening`) at the setup's commit
error. -/
theorem sum_commitError_layoutDomain (h : N = .published L) :
    ∑ j, ((T.layoutDomain N maskedReduction routes hR hQ).sound Rel
      (T.numbersSound N maskedReduction routes hR hQ) H).cpεc j = L.bounds.commit := by
  subst h
  have hc : Fintype.card (T.layoutDomain (.published L) maskedReduction routes hR
      hQ).cp.commitProve.commitRounds.ChallengeIdx = 1 :=
    (T.layoutSetup L maskedReduction).card_commitIdx_toOpening _
  refine ((T.layoutDomain (.published L) maskedReduction routes hR hQ).sum_commitError
    (T.layoutSound L maskedReduction) H).trans ?_
  rw [hc, Nat.cast_one, one_mul, commitError_layoutSound, Setup.commitError_eq,
    TreeLayout.Numbers.bounds_setup]

/-- **Every round error of a member on the tree layout is at most `δ`** when the
masked-row-reduction errors are and every charge of the opening test's proof phase is
(`RingSwitching.TreeFieldProof.error_le_of` at `numbersSound`). -/
theorem error_le_of_layoutDomain {δ : ℝ≥0}
    (hip : ∑ i, ε i +
      (T.layoutDomain N maskedReduction routes hR hQ).path.combinations / Fintype.card K ≤ δ)
    (hcp : ∀ c ∈ (T.numbersSound N maskedReduction routes hR hQ).charges.maxList, c ≤ δ)
    (j : ((T.layoutDomain N maskedReduction routes hR hQ).proof Rel).spec.ChallengeIdx) :
    ((T.layoutDomain N maskedReduction routes hR hQ).sound Rel
      (T.numbersSound N maskedReduction routes hR hQ) H).error j ≤ δ :=
  (T.layoutDomain N maskedReduction routes hR hQ).error_le_of
    (T.numbersSound N maskedReduction routes hR hQ) H hip hcp j

omit [DecidableEq Full] in
/-- **The knowledge error of a member on the tree layout at Ligero's numbers**: the masked
reduction's errors `Σ ε`, `1/|K|` per combination of the tree, and the commitment's proof-phase
error `L.proofError np`. -/
theorem knowledgeError_layoutDomain (h : N = .published L)
    (ε : maskedReduction.spec.ChallengeIdx → ℝ≥0) :
    (T.layoutDomain N maskedReduction routes hR hQ).knowledgeError
      (T.numbersSound N maskedReduction routes hR hQ) ε =
      ∑ i, ε i + T.path.combinations / Fintype.card K + L.proofError np := by
  subst h
  unfold RingSwitching.TreeFieldProof.knowledgeError RingSwitching.TreeFieldProof.cpError
    TreeLayout.Numbers.proofError
  erw [Setup.errorSum_toSound, TreeLayout.Numbers.bounds_setup, TreeLayout.Numbers.t_setup]
  rfl

end TreeSpec

end GordieHowe
