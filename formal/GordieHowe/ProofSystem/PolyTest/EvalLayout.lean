-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.PolyTest.EvalTranscript
public import GordieHowe.ProofSystem.Ligero.MaskRow.Layout
public import GordieHoweNative.Language.ExportRecords
public import GordieHoweNative.Language.EvalNums
public import GordieHowe.Language.Realizations.Circuit.Width

@[expose] public section

/-!
# The evaluation test on the tree layout

The evaluation test (`PolyTest.Eval.Setup`) on the committed cells of the C++ tree layout
(`Ligero.MaskRow.TreeLayout.Coord`), beside Ligero's (`TreeLayout.Numbers.setup`):

* **the first round's challenges** at the plan's first round (`GordieHowe.FirstRound`): the field
  (`.field`) or the field outside the listed elements (`.outside e`, `outsideSet`), the type
  `FirstChallenge` with its embedding `firstVal` and its reader (`firstRoundOf`: `FirstRound.field`
  or `FirstRound.avoid`, from a field reader serving the round, `FirstReady`);
* **the evaluation numbers' shape** (`EvalNums.shape`): the relative shape at the evaluation rule
  `eval k`, with the tree layout's facts from validity (`EvalNums.Valid.layout`);
* **the numbers** (`LayoutNumbers`): the evaluation numbers `n` with their validity, the point
  domain with its points in the prefix subfield; the cutoff, the cube's variables and the first
  round are `n`'s (`EvalNums.a`, `EvalNums.nu`, `EvalNums.first`); the queried columns are `t`;
* **the tableau** (`LayoutNumbers.tableau`): the witness rows of the layout's positions
  (`witnessRows`) and the mask rows `R` and `R′` after them (`rows`, `rMask`, `rMask'`), the
  message nodes and witness positions of the layout's Shape, and no product group;
* **the setup** (`LayoutNumbers.setup`) for a product layout of an empty type `Q`, its honest
  prover's data (`LayoutNumbers.hidingData`).
-/

namespace GordieHowe.PolyTest.Eval

open Ligero Ligero.MaskRow Ligero.MaskRow.TreeLayout Ligero.Relative SPBCS
open FieldProof (outsideSet OutsideLoadOk outsideDefault? card_outsideSet_le)
open scoped NNReal

/-! ### The first round's challenges -/

section FirstRound

variable (K : Type) [Field K] [DecidableEq K]

/-- **The first round's challenges at the plan's first round**: the field, or the field outside
the listed elements (`outsideSet`). -/
def FirstChallenge : _root_.GordieHowe.FirstRound → Type
  | .field => K
  | .outside e => FieldProof.Outside (outsideSet K e)

/-- The first round's challenges are finite over a finite field. -/
instance instFintypeFirstChallenge [Fintype K] :
    (f : _root_.GordieHowe.FirstRound) → Fintype (FirstChallenge K f)
  | .field => inferInstanceAs (Fintype K)
  | .outside e => inferInstanceAs (Fintype (FieldProof.Outside (outsideSet K e)))

/-- The first round's challenges have decidable equality. -/
instance instDecidableEqFirstChallenge :
    (f : _root_.GordieHowe.FirstRound) → DecidableEq (FirstChallenge K f)
  | .field => inferInstanceAs (DecidableEq K)
  | .outside e => inferInstanceAs (DecidableEq (FieldProof.Outside (outsideSet K e)))

/-- **The first round's challenges as field elements**: the identity, or the subtype's
coercion. -/
def firstVal : (f : _root_.GordieHowe.FirstRound) → FirstChallenge K f ↪ K
  | .field => Function.Embedding.refl K
  | .outside _ => FieldProof.outsideEmb _

/-- **A field reader serves the field outside the listed elements `e`**: it meets the load
condition there (`OutsideLoadOk`) and one of `0, 1, …, |e|` is not listed (`outsideDefault?`). -/
structure OutsideReady [Fintype K] (rd : CReader K) (e : List ℕ) : Prop where
  /-- The reader meets the load condition at the listed elements. -/
  load : OutsideLoadOk rd e
  /-- One of `0, 1, …, |e|` is not listed. -/
  hasDefault : (outsideDefault? K e).isSome = true

/-- Whether a reader serves the field outside listed elements is decidable. -/
instance instDecidableOutsideReady [Fintype K] (rd : CReader K) (e : List ℕ) :
    Decidable (OutsideReady K rd e) :=
  decidable_of_iff (OutsideLoadOk rd e ∧ (outsideDefault? K e).isSome = true)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.load, h.hasDefault⟩⟩

/-- **A field reader serves a first round**: any reader serves the field; a reader serves the
field outside the listed elements `e` when `OutsideReady` holds there. -/
def FirstReady [Fintype K] (rd : CReader K) : _root_.GordieHowe.FirstRound → Prop
  | .field => True
  | .outside e => OutsideReady K rd e

/-- Whether a reader serves a first round is decidable. -/
instance instDecidableFirstReady [Fintype K] (rd : CReader K) :
    (f : _root_.GordieHowe.FirstRound) → Decidable (FirstReady K rd f)
  | .field => inferInstanceAs (Decidable True)
  | .outside e => inferInstanceAs (Decidable (OutsideReady K rd e))

/-- **A reader serving the nonzero elements serves the numbers' first round**: the field, or the
field outside `1` (one listed element, as `0` is one, and `0` is not `1`). -/
theorem firstReady_of_nonzero [Fintype K] {rd : CReader K} (h : OutsideLoadOk rd [0])
    (n : EvalNums) : FirstReady K rd n.first := by
  unfold EvalNums.first
  split_ifs
  · trivial
  · refine ⟨OutsideLoadOk.of_length_le (n := 1) (by simp) ?_, ?_⟩
    · have h0 := h.zero
      simpa using h0
    · simp [outsideDefault?, outsideSet]
      exact ⟨0, by simp, by simp; rfl⟩

/-- **The reader of the first round's challenges at the plan's first round**, from a field reader
`rd` serving it (`FirstReady`) and granting nothing: the field's own reader (`FirstRound.field`),
or the field reader avoiding the listed elements (`FirstRound.avoid` at `rd`, reading the first
of `0, 1, …, |e|` outside them where it rejects). -/
def firstRoundOf [Fintype K] (rd : CReader K) (hgrant : rd.grant = 0) :
    (f : _root_.GordieHowe.FirstRound) → FirstReady K rd f → FirstRound K (FirstChallenge K f)
  | .field, _ => FirstRound.field rd hgrant
  | .outside e, h => FirstRound.avoid e rd h.load hgrant ((outsideDefault? K e).get h.hasDefault)

variable {K}

/-- **The first round's challenges are nonempty** when the field has more elements than the round
lists. -/
theorem nonempty_firstChallenge [Fintype K] :
    (f : _root_.GordieHowe.FirstRound) → excludedCount f < Fintype.card K →
      Nonempty (FirstChallenge K f)
  | .field, _ => ⟨(0 : K)⟩
  | .outside e, h => by
    have hc : (outsideSet K e).card < (Finset.univ : Finset K).card := by
      refine lt_of_le_of_lt ?_ (h.trans_eq Finset.card_univ.symm)
      exact card_outsideSet_le K e
    obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
    exact ⟨(⟨x, hx⟩ : FieldProof.Outside (outsideSet K e))⟩

/-- **The first round of evaluation numbers excludes at most one element.** -/
theorem excludedCount_first_le (n : EvalNums) : excludedCount n.first ≤ 1 := by
  unfold EvalNums.first
  split <;> decide

/-- **The first round's challenges of evaluation numbers are nonempty** over a finite field. -/
instance instNonemptyFirstChallenge [Fintype K] (n : EvalNums) :
    Nonempty (FirstChallenge K n.first) :=
  nonempty_firstChallenge _ ((excludedCount_first_le n).trans_lt Fintype.one_lt_card)

/-- **The default first-round challenge of evaluation numbers**: `0`, a field element, or an
element other than `1`. -/
instance instInhabitedFirstChallenge (n : EvalNums) : Inhabited (FirstChallenge K n.first) :=
  if h : n.kappa = 2 ^ n.nu then
    ⟨cast (congrArg (FirstChallenge K) (show n.first = .field from if_pos h)).symm (0 : K)⟩
  else
    ⟨cast (congrArg (FirstChallenge K) (show n.first = .outside [1] from if_neg h)).symm
      (⟨0, by simp [outsideSet]⟩ : FieldProof.Outside (outsideSet K [1]))⟩

/-- **No first-round challenge is `1`** when the round excludes `1`. -/
theorem firstVal_ne_one :
    (f : _root_.GordieHowe.FirstRound) → excludesOne f = true → (c : FirstChallenge K f) →
      firstVal K f c ≠ 1
  | .field, h, _ => absurd h (by simp [excludesOne])
  | .outside e, h, c => by
    rcases c with ⟨x, hx⟩
    intro hc
    change x = 1 at hc
    subst hc
    apply hx
    exact List.mem_toFinset.2 (List.mem_map.2 ⟨(1 : ℕ), of_decide_eq_true h, Nat.cast_one⟩)

end FirstRound

/-! ### The evaluation numbers' shape -/

/-- **The relative shape of the evaluation test at the numbers `n`**: the encoded block
`N + k`, `t` opened columns and `t` privacy positions, one repetition, and the evaluation rule at
`k`. Its `rate` is `N / k` rounded down, the rate the compiler exports, which no definition reads
at this rule. -/
def _root_.GordieHowe.EvalNums.shape (n : EvalNums) : Relative.Shape :=
  { rate := n.N / n.k, nreq := n.t, blockEnc := n.blockEnc, nrep := 1, r := n.t,
    rule := .eval n.k }

end GordieHowe.PolyTest.Eval

namespace GordieHowe.EvalNums

open Ligero Ligero.MaskRow

variable (n : EvalNums)

theorem shape_block : n.shape.block = n.k := rfl

theorem shape_dblock : n.shape.dblock = n.k := rfl

theorem shape_N : n.shape.N = n.N := by
  change n.N + n.k - n.k = n.N
  omega

theorem shape_w : n.shape.w = n.kappa := rfl

/-- **The cube's positions fit in the cube** (`nu` is the ceiling logarithm). -/
theorem kappa_le : n.kappa ≤ 2 ^ n.nu := by
  rw [EvalNums.nu, RealizedProgram.clog2_eq]
  exact Nat.le_pow_clog (by norm_num) _

/-- Twice a number is at most its power of two. -/
private theorem two_mul_le_two_pow : ∀ m : ℕ, 2 * m ≤ 2 ^ m
  | 0 => by decide
  | 1 => by decide
  | m + 2 => by
    have ih := two_mul_le_two_pow (m + 1)
    have h1 : 1 ≤ 2 ^ m := Nat.one_le_two_pow
    rw [Nat.pow_succ] at ih ⊢
    rw [Nat.pow_succ]
    omega

variable {n}

/-- **The cube has at least twice as many positions as variables**: `2·nu ≤ kappa`. -/
theorem Valid.two_mul_nu_le_kappa (h : n.Valid) : 2 * n.nu ≤ n.kappa := by
  rcases h.cube_fill with hk | hk
  · rw [hk]
    exact two_mul_le_two_pow _
  · refine le_trans ?_ hk
    rcases hν : n.nu with _ | m
    · omega
    · have := two_mul_le_two_pow m
      rw [Nat.add_sub_cancel]
      omega

/-- **The cube has at least one variable** (at least two cube positions). -/
theorem Valid.nu_pos (h : n.Valid) : 0 < n.nu := by
  have h1 := n.kappa_le
  have h2 := h.two_le_kappa
  rcases Nat.eq_zero_or_pos n.nu with h0 | h0
  · rw [h0, pow_zero] at h1
    omega
  · exact h0

/-- **The tree layout's facts of the shape** from validity at a point domain holding the encoded
block. -/
theorem Valid.layout (h : n.Valid) {q : ℕ} (hq : n.blockEnc ≤ q) :
    TreeLayout.Valid n.shape q where
  enc_le_domain := hq
  nreq_pos := h.t_pos
  nreq_le_r := le_rfl
  r_lt_block := h.t_lt_k
  rate := by
    change n.k ≤ n.shape.N
    rw [shape_N]
    exact h.k_le_N
  nreq_le_N := by
    change n.t ≤ n.shape.N
    rw [shape_N]
    exact h.t_le_N
  nrep_pos := Nat.one_pos

end GordieHowe.EvalNums

namespace GordieHowe.PolyTest.Eval

open Ligero Ligero.MaskRow Ligero.MaskRow.TreeLayout Ligero.Relative SPBCS
open FieldProof (outsideSet OutsideLoadOk outsideDefault? card_outsideSet_le)
open scoped NNReal

/-! ### The numbers -/

/-- **The evaluation test's numbers on a tree layout**: the numbers `n` with what the proved
statements need of them (`valid`), the point domain's size `q` within which the encoded block
lies, and the evaluation points, in the prefix subfield `E`. -/
structure LayoutNumbers (K : Type) [Field K] (E : Subfield K) where
  /-- The numbers. -/
  n : EvalNums
  /-- The numbers admit the proved statements. -/
  valid : n.Valid
  /-- The size of the point domain. -/
  q : ℕ
  /-- The encoded positions lie in the point domain. -/
  enc_le : n.blockEnc ≤ q
  /-- The evaluation points. -/
  points : Shape.Points K q
  /-- The evaluation points lie in `E`. -/
  points_mem : ∀ a, points.pt a ∈ E

namespace LayoutNumbers

section Shape

variable {K : Type} [Field K] {E : Subfield K} (L : LayoutNumbers K E)

/-- The relative shape (`EvalNums.shape`). -/
abbrev Sh : Relative.Shape := L.n.shape

/-- The tree layout's facts of the shape (`EvalNums.Valid.layout`). -/
theorem layoutValid : TreeLayout.Valid L.Sh L.q := L.valid.layout L.enc_le

end Shape

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {E : Subfield K} [DecidablePred (· ∈ E)]
  (L : LayoutNumbers K E) (np nw : ℕ) (Full : Type) [Fintype Full] [Encodable Full]

/-- The code of the tableau (`TreeLayout.code`). -/
abbrev code : GordieHowe.RSCode K L.Sh.N := TreeLayout.code L.layoutValid L.points

/-- **The Shape of the layout's positions**: its widths and positions, with no product and no
extra row; the tableau reads its message nodes, witness positions and columns. -/
abbrev shape : Layout.Shape := shapeAt L.layoutValid np nw Full 0 0

omit [Fintype K] [DecidableEq K] [DecidablePred (· ∈ E)] [Encodable Full] in
/-- The code's message length is the Shape's privacy and witness positions. -/
theorem code_k : L.code.k = (L.shape np nw Full).r + (L.shape np nw Full).w :=
  Shape.code_k L.layoutValid.toRelative L.points _ _ _

/-- **The witness rows**: the rows of width `w` holding the layout's positions. -/
abbrev witnessRows : ℕ := (L.shape np nw Full).witnessRows

/-- **The data rows of the tableau**: the witness rows and the mask rows `R` and `R′`. -/
abbrev rows : ℕ := L.witnessRows np nw Full + 2

/-- **The tableau of the evaluation test on the layout**: the Shape's message nodes and witness
positions, and no product group. -/
def tableau : Tableau.Parameters (R := L.rows np nw Full) (nQ := 0) L.code where
  nodes := TreeLayout.nodes L.layoutValid L.points
  nodes_injective := Shape.nodes_injective L.layoutValid.toRelative L.points
  witness := (L.shape np nw Full).witness L.code
  products := Fin.elim0

omit [Fintype K] [DecidableEq K] [DecidablePred (· ∈ E)] [Encodable Full] in
/-- **The witness positions of a row** are `w`. -/
theorem card_witness : (L.tableau np nw Full).witness.card = L.Sh.w :=
  (L.shape np nw Full).witness_card L.code (L.code_k np nw Full)

omit [Fintype K] [DecidableEq K] [DecidablePred (· ∈ E)] in
/-- A position of the layout is in a witness row. -/
theorem pos_div_lt (c : Coord np nw Full) :
    (pos L.layoutValid np nw Full c).val / L.Sh.w < L.witnessRows np nw Full :=
  (L.shape np nw Full).block_lt (pos L.layoutValid np nw Full c).isLt

/-- **The position of a committed cell in the tableau**: position `i` of the layout (`pos`) at
row `1 + i / w` (after `f*`) and column `r + i mod w`. -/
def source (c : Coord np nw Full) : Fin (L.rows np nw Full + 1) × Fin L.code.k :=
  (⟨1 + (pos L.layoutValid np nw Full c).val / L.Sh.w, by
      have := L.pos_div_lt np nw Full c
      change _ < L.witnessRows np nw Full + 2 + 1
      omega⟩,
    (L.shape np nw Full).column L.code (L.code_k np nw Full) (pos L.layoutValid np nw Full c).val)

omit [Fintype K] [DecidableEq K] [DecidablePred (· ∈ E)] in
/-- **The position of a cell is determined by its tableau position.** -/
theorem source_injective : Function.Injective (L.source np nw Full) := by
  intro c c' h
  have h1 : (pos L.layoutValid np nw Full c).val / L.Sh.w =
      (pos L.layoutValid np nw Full c').val / L.Sh.w := by
    have := congrArg (fun x => x.1.val) h
    simp only [source] at this
    omega
  have h2 : (pos L.layoutValid np nw Full c).val % L.Sh.w =
      (pos L.layoutValid np nw Full c').val % L.Sh.w := by
    have := congrArg (fun x => x.2.val) h
    simp only [source, Layout.Shape.column] at this
    exact Nat.add_left_cancel this
  have e := Nat.div_add_mod (pos L.layoutValid np nw Full c).val L.Sh.w
  have e' := Nat.div_add_mod (pos L.layoutValid np nw Full c').val L.Sh.w
  have hv : (pos L.layoutValid np nw Full c).val = (pos L.layoutValid np nw Full c').val := by
    rw [← e, ← e', h1, h2]
  exact (pos L.layoutValid np nw Full).injective (Fin.ext hv)

omit [Fintype K] [DecidableEq K] [DecidablePred (· ∈ E)] in
/-- No committed cell is in row `0`, the row of `f*`. -/
theorem source_fst_ne_zero (c : Coord np nw Full) : (L.source np nw Full c).1 ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  simp [source] at this

variable {Q : Type} [Fintype Q] [IsEmpty Q]

/-- **The placement of the committed cells** at their tableau positions (`source`); no
product. -/
def placement :
    Preparation.Placement L.code (L.tableau np nw Full) (Coord np nw Full) Q where
  source := L.source np nw Full
  source_nonzero := L.source_fst_ne_zero np nw Full
  source_witness _ := (L.shape np nw Full).column_mem L.code (L.code_k np nw Full) _
  copyGroup q := isEmptyElim q
  copyCol q := isEmptyElim q
  copy_witness q := isEmptyElim q
  product_nonzero q := isEmptyElim q

/-- **The mask row `R`**: the data row after the witness rows. -/
def rMask : Fin (L.rows np nw Full) :=
  ⟨L.witnessRows np nw Full, by change _ < L.witnessRows np nw Full + 2; omega⟩

/-- **The mask row `R′`**: the last data row. -/
def rMask' : Fin (L.rows np nw Full) :=
  ⟨L.witnessRows np nw Full + 1, by change _ < L.witnessRows np nw Full + 2; omega⟩

omit [Fintype K] [DecidableEq K] [DecidablePred (· ∈ E)] [Fintype Q] in
/-- No cell is placed in the mask row `R`. -/
theorem rMask_free (z : Routing.Prepared (Coord np nw Full) Q) :
    ((L.placement np nw Full).location z).1 ≠ (L.rMask np nw Full).succ := by
  rcases z with c | ⟨q, _⟩
  · intro h
    have hv := congrArg Fin.val h
    have := L.pos_div_lt np nw Full c
    change 1 + (pos L.layoutValid np nw Full c).val / L.Sh.w = L.witnessRows np nw Full + 1 at hv
    omega
  · exact isEmptyElim q

omit [Fintype K] [DecidableEq K] [DecidablePred (· ∈ E)] [Fintype Q] in
/-- No cell is placed in the mask row `R′`. -/
theorem rMask'_free (z : Routing.Prepared (Coord np nw Full) Q) :
    ((L.placement np nw Full).location z).1 ≠ (L.rMask' np nw Full).succ := by
  rcases z with c | ⟨q, _⟩
  · intro h
    have hv := congrArg Fin.val h
    have := L.pos_div_lt np nw Full c
    change 1 + (pos L.layoutValid np nw Full c).val / L.Sh.w =
      L.witnessRows np nw Full + 1 + 1 at hv
    omega
  · exact isEmptyElim q

/-- **The witness rows**: the data rows before `R` and `R′`, in order. -/
def witRows : Fin (L.witnessRows np nw Full) ≃
    {i : Fin (L.rows np nw Full) // i ≠ L.rMask np nw Full ∧ i ≠ L.rMask' np nw Full} where
  toFun w := ⟨⟨w.val, by have := w.isLt; change _ < L.witnessRows np nw Full + 2; omega⟩,
    by
      have hw := w.isLt
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := congrArg Fin.val h
        simp only [rMask] at this
        omega
      · have := congrArg Fin.val h
        simp only [rMask'] at this
        omega⟩
  invFun i := ⟨i.1.val, by
    have hi : i.1.val < L.witnessRows np nw Full + 2 := i.1.isLt
    have a : i.1.val ≠ L.witnessRows np nw Full := fun e => i.2.1 (Fin.ext e)
    have b : i.1.val ≠ L.witnessRows np nw Full + 1 := fun e => i.2.2 (Fin.ext e)
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable (products : Routing.ProductLayout (Coord np nw Full) Q) (Lin : Type) [Fintype Lin]
  [Encodable Lin]

/-- **The evaluation test on the tree layout** (`PolyTest.Eval.Setup`): the placement
`placement`, the prepared rows in the order of their encoding (`Encodable.fintypeEquivFin`), the
batching degree, the cutoff, `nreq` queried columns, the mask rows `rMask` and `rMask'` (free:
`rMask_free`, `rMask'_free`), the witness rows before them (`witRows`), the cube's variables, the
first round's challenges (`FirstChallenge`, `firstVal`), and the prefix cells in `E`, whose code
points and message nodes lie in `E` (`points_mem`). -/
def setup :
    Setup L.code (L.tableau np nw Full) products Lin
      (Fintype.card (Routing.PreparedRow Lin Q)) np (FirstChallenge K L.n.first) where
  placement := L.placement np nw Full
  index := (Encodable.fintypeEquivFin (α := Routing.PreparedRow Lin Q)).symm
  s := L.n.s
  a := L.n.a
  t := L.n.t
  t_le := L.layoutValid.nreq_le_N
  a_le := by
    change L.n.a ≤ L.n.shape.N
    rw [EvalNums.shape_N]
    exact L.valid.a_le_N
  decode_le_a := le_rfl
  rMask := L.rMask np nw Full
  rMask' := L.rMask' np nw Full
  rMask_free := L.rMask_free np nw Full
  rMask'_free := L.rMask'_free np nw Full
  nW := L.witnessRows np nw Full
  witRows := L.witRows np nw Full
  ν := L.n.nu
  ν_pos := L.valid.nu_pos
  card_witness_le := (L.card_witness np nw Full).trans_le L.n.kappa_le
  val := firstVal K L.n.first
  pre := Numbers.prefixCells np nw Full
  domain_mem _ := L.points_mem _
  node_mem _ := L.points_mem _

/-! ### The honest prover's data -/

omit [Fintype K] [DecidableEq K] [DecidablePred (· ∈ E)] [Encodable Full] in
/-- **The hiding thresholds of the tableau**: no code point is a witness node, and the witness part
of a row is nonempty. -/
theorem hidingParams : HVZK.HidingParams L.code (L.tableau np nw Full) where
  off_witness i j _ := Shape.code_ne_nodes L.layoutValid.toRelative L.points i j
  witness_nonempty :=
    ⟨⟨L.Sh.r, L.layoutValid.r_lt_block⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl⟩⟩

omit [Fintype K] [DecidableEq K] [DecidablePred (· ∈ E)] [Fintype Q] in
/-- **A prefix row holds only prefix cells**: a cell in the row of a prefix cell is at a position
below `⌈np / w⌉ · w`, so it is a prefix cell (`pos_lt_prefix`). -/
theorem prefixRowsPure :
    PrefixRowsPure (L.placement np nw Full (Q := Q)) (prefixCell np nw Full) products := by
  intro z row hz ⟨j, hj⟩
  rcases z with c | ⟨q, _⟩
  · have hw := L.layoutValid.w_pos
    have hjp : (pos L.layoutValid np nw Full (.inl j)).val < prefixRows L.Sh np * L.Sh.w :=
      lt_of_lt_of_le j.isLt (le_prefixRows_mul L.layoutValid)
    have hj' : (pos L.layoutValid np nw Full (.inl j)).val / L.Sh.w < prefixRows L.Sh np :=
      (Nat.div_lt_iff_lt_mul hw).2 hjp
    have hrow := congrArg Fin.val (hz.trans hj.symm)
    change 1 + (pos L.layoutValid np nw Full c).val / L.Sh.w =
      1 + (pos L.layoutValid np nw Full (.inl j)).val / L.Sh.w at hrow
    have hlt : (pos L.layoutValid np nw Full c).val / L.Sh.w < prefixRows L.Sh np := by omega
    exact pos_lt_prefix L.layoutValid ((Nat.div_lt_iff_lt_mul hw).1 hlt)
  · exact isEmptyElim q

omit [Fintype K] [DecidableEq K] [DecidablePred (· ∈ E)] [Fintype Q] in
/-- **The committed allocation of the layout** with no product. -/
theorem commitAllocation :
    CommitAllocation (L.placement np nw Full (Q := Q)) (prefixCell np nw Full) products where
  aliases := by
    refine Preparation.Placement.aliasesAgree_of_injective _ products ?_
    rintro (c | ⟨q, _⟩) (c' | ⟨q', _⟩) h
    · exact congrArg Sum.inl (L.source_injective np nw Full h)
    · exact isEmptyElim q'
    · exact isEmptyElim q
    · exact isEmptyElim q
  covered g := Fin.elim0 g
  prefixRows := L.prefixRowsPure np nw Full products
  products_ne_zero g := Fin.elim0 g

omit [Fintype K] [DecidableEq K] [DecidablePred (· ∈ E)] [Encodable Full] in
/-- The queried columns are at most the privacy positions of a row. -/
theorem query_le : L.Sh.nreq ≤ L.code.k - (L.tableau np nw Full).witness.card := by
  rw [L.card_witness np nw Full]
  have := L.layoutValid.nreq_le_r
  have := L.layoutValid.r_lt_block
  change L.Sh.nreq ≤ L.Sh.block - (L.Sh.block - L.Sh.r)
  omega

omit [Fintype K] [DecidableEq K] [DecidablePred (· ∈ E)] [Encodable Full] in
/-- The two mask rows differ. -/
theorem rMask_ne : L.rMask np nw Full ≠ L.rMask' np nw Full := by
  intro h
  have := congrArg Fin.val h
  simp only [rMask, rMask'] at this
  omega

/-- **The honest prover's data of the evaluation test on the tree layout**: the hiding layout
`hidingLayout` (`E` on the prefix rows) from the committed allocation (`commitAllocation`), so
every prefix cell's row has blinding field `E`; the mask rows distinct (`rMask_ne`); and the
parameter conditions of the numbers. -/
def hidingData : (L.setup np nw Full products Lin).Hiding where
  layout := hidingLayout E (L.placement np nw Full) (prefixCell np nw Full)
    (fun _ => L.points_mem _) (fun _ => L.points_mem _) (L.hidingParams np nw Full)
    (L.commitAllocation np nw Full products)
  aliasesAgree := (L.commitAllocation np nw Full products).aliases
  productsCovered := (L.commitAllocation np nw Full products).covered
  t_le_privacy := L.query_le np nw Full
  rMask_ne := L.rMask_ne np nw Full
  prefix_field j _ h := le_of_eq (prefixFields_of_prefix ⟨j, h⟩)
  two_le_card := by
    rw [L.card_witness np nw Full]
    exact L.valid.two_le_kappa
  cube_fill := by
    rw [L.card_witness np nw Full]
    exact L.valid.cube_fill
  first_ne_one := by
    rw [L.card_witness np nw Full]
    exact L.n.first_ne_one.imp id fun h c => firstVal_ne_one L.n.first h c

omit [Fintype K] in
variable {np nw Full products Lin} in
/-- **Cells whose prefix lies in `E` are admissible** for the honest prover of the evaluation test
on the tree layout (`Setup.Hiding.Admissible` at `hidingData`; the cells it admits are those of
`Setup.Hiding.cells_of_admissible`): a prefix row holds only prefix cells (`admissible_of_in` at
`commitAllocation`). -/
theorem admissible_hiding {x : Coord np nw Full → K} (hx : ∀ j, x (prefixCell np nw Full j) ∈ E) :
    (L.hidingData np nw Full products Lin).Admissible x :=
  admissible_of_in (L.commitAllocation np nw Full products) hx

end LayoutNumbers

end GordieHowe.PolyTest.Eval
