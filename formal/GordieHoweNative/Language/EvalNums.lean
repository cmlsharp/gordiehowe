-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Foundations.Algebra.Clog2
public import GordieHoweNative.Language.FirstRound
public import GordieHoweNative.ProofSystem.FieldProof.OpeningNums

/-!
# GordieHowe: the numbers of the evaluation test

`EvalNums`: the numbers the compiler fixes at an evaluation domain (`N`, `k`, `s`, `t`, and the
column point's grind bits `w` and nonce width `nb`), the
test's other numbers as definitions of them, the conditions the proved statements need of them
(`EvalNums.Valid`), and their fit at a field (`EvalNums.Fits`), each with its test.
-/

@[expose] public section

namespace GordieHowe

/-- **The number of listed elements of a first round**: none for the field. -/
def PolyTest.Eval.excludedCount : FirstRound → Nat
  | .field => 0
  | .outside e => e.length

/-- **A first round excludes `1`**: it lists `1`. -/
def PolyTest.Eval.excludesOne : FirstRound → Bool
  | .field => false
  | .outside e => decide (1 ∈ e)

/-- **The numbers of the evaluation test**: the code's positions `N`, the row dimension `k`, the
batching degree `s`, the opened columns `t`, and the grind bits `w` and nonce width `nb` of the
column point (`LigeroMode::grind_bits` and `grind_nonce_bytes`, `lib/ligero/ligero_verifier.h:521-524`
and `lib/random/transcript.h:204` at v2-grind f34e391a7; `0` for a column point that is not
ground). The test's other numbers are functions of the first
four: the encoded block (`blockEnc`), the cutoff (`a`), the cube's positions (`kappa`) and
variables (`nu`), and the first round's challenge (`first`). -/
structure EvalNums where
  /-- The code's positions: the leaves of a row. -/
  N : Nat
  /-- The row dimension: the logical positions of a row, the first leaf's position. -/
  k : Nat
  /-- The batching degree. -/
  s : Nat
  /-- The opened columns, which are the blinding cells of a row. -/
  t : Nat
  /-- The grind bits of the column point. -/
  w : Nat := 0
  /-- The nonce width of the column point, in bytes. -/
  nb : Nat := 0
  deriving Repr, DecidableEq

/-- **The column point's test bytes**: `⌈w / 8⌉` (`IOP.grindTestBytes`; the C++
`grind_test_bytes`, `lib/random/transcript.h:180`). -/
def EvalNums.testBytes (n : EvalNums) : Nat := (n.w + 7) / 8

/-- **The encoded block**: the logical positions and the leaves of a row. -/
def EvalNums.blockEnc (n : EvalNums) : Nat := n.N + n.k

/-- **The cutoff** of the batching and column rounds. -/
def EvalNums.a (n : EvalNums) : Nat := n.k + 2 * n.s + 1

/-- **The cube's positions**: the positions of a row that are no blinding cell. -/
def EvalNums.kappa (n : EvalNums) : Nat := n.k - n.t

/-- **The cube's variables**: the least `nu` with `kappa ≤ 2 ^ nu`. -/
def EvalNums.nu (n : EvalNums) : Nat := RealizedProgram.clog2 n.kappa

/-- **The first round's challenge**: a field element when the cube is filled, an element other
than `1` otherwise. -/
def EvalNums.first (n : EvalNums) : FirstRound :=
  if n.kappa = 2 ^ n.nu then .field else .outside [1]

/-- **The witness rows** of `nw` witness cells: `⌈nw / kappa⌉`, each row holding `kappa` cells. -/
def EvalNums.witnessRows (n : EvalNums) (nw : Nat) : Nat := (nw + n.kappa - 1) / n.kappa

/-- **The batched rows** at `nw` witness cells: the mask rows `R` and `R'` and the witness
rows. -/
def EvalNums.nldt (n : EvalNums) (nw : Nat) : Nat := n.witnessRows nw + 2

/-- **The evaluation test's numbers admit the proved statements**: at least one opened column, at
least two cube positions, the cube filled or at least `2 ^ (nu − 1) + 2` of its positions used,
and the cutoff within the code. Soundness (`PolyTest.Eval.Setup.sound`) uses `a_le_N`; perfect
hiding (`PolyTest.Eval.Setup.Hiding.hides`) uses `cube_two` and `cube_fill`; the tree layout's
facts (`EvalNums.Valid.layout`) use `t_pos` and `cube_two`. -/
structure EvalNums.Valid (n : EvalNums) : Prop where
  /-- At least one opened column. -/
  t_pos : 0 < n.t
  /-- At least two cube positions. -/
  cube_two : n.t + 2 ≤ n.k
  /-- The cube is filled, or at least `2 ^ (nu - 1) + 2` of its positions are used. -/
  cube_fill : n.kappa = 2 ^ n.nu ∨ 2 ^ (n.nu - 1) + 2 ≤ n.kappa
  /-- The cutoff is within the code. -/
  a_le_N : n.a ≤ n.N
  /-- The column point's nonce has at most `2^8` bytes: the C++ nonce width
  `grind_nonce_bytes(w, k)` is at most `4` at `w ≤ kMaxGrindBits = 16` and `k ≤ 48`
  (`lib/random/transcript.h:176`, `:198-209`). -/
  nb_le : n.nb ≤ 2 ^ 8

/-- **The validity check of the evaluation test's numbers**, as a Boolean. -/
def EvalNums.validB (n : EvalNums) : Bool :=
  decide (0 < n.t) && decide (n.t + 2 ≤ n.k) &&
    (n.kappa == 2 ^ n.nu || decide (2 ^ (n.nu - 1) + 2 ≤ n.kappa)) && decide (n.a ≤ n.N) &&
    decide (n.nb ≤ 2 ^ 8)

/-- **The Boolean validity check decides validity.** -/
theorem EvalNums.validB_iff {n : EvalNums} : n.validB = true ↔ n.Valid := by
  simp only [validB, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨fun ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ => ⟨h1, h2, h3, h4, h5⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ => ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩⟩

/-- **Validity is decidable**, by the Boolean validity check. -/
instance EvalNums.instDecidableValid (n : EvalNums) : Decidable n.Valid :=
  decidable_of_iff _ EvalNums.validB_iff

/-- **At least two row positions.** -/
theorem EvalNums.Valid.two_le_k {n : EvalNums} (h : n.Valid) : 2 ≤ n.k := by
  have := h.cube_two; omega

/-- **Fewer opened columns than row positions.** -/
theorem EvalNums.Valid.t_lt_k {n : EvalNums} (h : n.Valid) : n.t < n.k := by
  have := h.cube_two; omega

/-- **At least two cube positions**, as a bound on `kappa`. -/
theorem EvalNums.Valid.two_le_kappa {n : EvalNums} (h : n.Valid) : 2 ≤ n.kappa := by
  have := h.cube_two; unfold EvalNums.kappa; omega

/-- **The row dimension is within the code.** -/
theorem EvalNums.Valid.k_le_N {n : EvalNums} (h : n.Valid) : n.k ≤ n.N := by
  have := h.a_le_N; unfold EvalNums.a at this; omega

/-- **The batching degree is within the code.** -/
theorem EvalNums.Valid.s_le_N {n : EvalNums} (h : n.Valid) : n.s ≤ n.N := by
  have := h.a_le_N; unfold EvalNums.a at this; omega

/-- **The opened columns are within the code.** -/
theorem EvalNums.Valid.t_le_N {n : EvalNums} (h : n.Valid) : n.t ≤ n.N := by
  have := h.a_le_N; have := h.cube_two; unfold EvalNums.a at *; omega

/-- **The cube is filled, or the first round excludes `1`** (by the definition of `first`). -/
theorem EvalNums.first_ne_one (n : EvalNums) :
    n.kappa = 2 ^ n.nu ∨ PolyTest.Eval.excludesOne n.first = true := by
  unfold EvalNums.first
  by_cases h : n.kappa = 2 ^ n.nu
  · exact .inl h
  · right
    rw [if_neg h]
    decide

/-- **The evaluation numbers fit a field** whose evaluation points are distinct below `q`.
Soundness (`PolyTest.Eval.Setup.sound`) uses `valid.a_le_N` and `enc_le`. Completeness
(`PolyTest.Eval.Setup.Hiding.complete`) uses `enc_le`. Perfect hiding
(`PolyTest.Eval.Setup.Hiding.hides`) uses `valid.cube_two`, `valid.cube_fill` and `enc_le`. A field
reader serving the nonzero elements (`FieldCodec.nonzero`) serves the first round
(`PolyTest.Eval.firstReady_of_nonzero`). -/
structure EvalNums.Fits (n : EvalNums) (q : Nat) : Prop where
  /-- The numbers admit the proved statements. -/
  valid : n.Valid
  /-- The encoded positions lie in the point domain. -/
  enc_le : n.blockEnc ≤ q

/-- **The fit of the evaluation numbers at a field**, as a Boolean. -/
def EvalNums.fitB (n : EvalNums) (q : Nat) : Bool :=
  n.validB && decide (n.blockEnc ≤ q)

/-- **The Boolean fit decides the fit.** -/
theorem EvalNums.fitB_iff {n : EvalNums} {q : Nat} : n.fitB q = true ↔ n.Fits q := by
  simp only [fitB, Bool.and_eq_true, decide_eq_true_eq, EvalNums.validB_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨h1, h2⟩⟩

end GordieHowe
