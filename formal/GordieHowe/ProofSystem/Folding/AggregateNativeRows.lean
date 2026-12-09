-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationFieldEvents

@[expose] public section

/-!
# The sparse public corner layout of `aggregation_gkr.h`

The first input slot is the public one. The committed cells occupy slots
`1 + 16 * q + row`; all remaining input slots are zero. Source corners retain
their insertion indices. The zero-pad equation and the two corners for each
packet bit follow the source corners in exactly the order used by C++.
-/

namespace GordieHowe.Folding.AggregateNativeRows

open GKR GKRClaims AggregationFieldEvents
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {k e t bits b : ℕ}

abbrev Width (k : ℕ) := QuadraticLayer.width (Option (Coordinate k))

private theorem cell_bound (q : Fin k) (r : Fin 16) :
    1 + 16 * q.val + r.val < 1 + 16 * k := by omega

private theorem slots_fit (k : ℕ) :
    1 + 16 * k ≤ 2 ^ Width k := by
  have h := Nat.le_pow_clog (by decide : 1 < 2)
    (Fintype.card (Option (Coordinate k)))
  simpa [Width, QuadraticLayer.width, Coordinate, Nat.mul_comm, Nat.add_comm,
    Nat.add_left_comm, Nat.add_assoc] using h

/-- The literal numeric slot used by the native `AggregateFieldProgram`. -/
def slot : Option (Coordinate k) → Fin (2 ^ Width k)
  | none => ⟨0, by have h := slots_fit k; omega⟩
  | some (q,r) => ⟨1 + 16 * q.val + r.val,
      by have h := slots_fit k; have h' := cell_bound q r; omega⟩

theorem slot_none : (slot (k := k) none).val = 0 := rfl

theorem slot_some (q : Fin k) (r : Fin 16) :
    (slot (some (q,r))).val = 1 + 16 * q.val + r.val := rfl

theorem slot_injective : Function.Injective (slot (k := k)) := by
  intro x y h
  cases x with
  | none =>
    cases y with
    | none => rfl
    | some y =>
      obtain ⟨q,r⟩ := y
      have h' := congrArg Fin.val h
      simp [slot] at h'
      omega
  | some x =>
    obtain ⟨q,r⟩ := x
    cases y with
    | none =>
      have h' := congrArg Fin.val h
      simp [slot] at h'
    | some y =>
      obtain ⟨q',r'⟩ := y
      have h' := congrArg Fin.val h
      simp only [slot_some] at h'
      have hq : q = q' := Fin.ext (by omega)
      have hr : r = r' := Fin.ext (by omega)
      simp [hq,hr]

/-- The actual source-input table: public one, native coordinates, zero pad. -/
noncomputable def input (w : Coordinate k → K) : Fin (2 ^ Width k) → K :=
  Function.extend slot (fun o => o.elim 1 w) 0

theorem input_at (w : Coordinate k → K) (o : Option (Coordinate k)) :
    input w (slot o) = o.elim 1 w :=
  slot_injective.extend_apply _ _ _

noncomputable def inputForms : SourceInput.InputForms K (Coordinate k) Unit (Width k) where
  form _ := Function.extend slot
    (fun o => o.elim (AffineForm.ofConst 1) AffineForm.var) 0

theorem inputForms_eq (w : Coordinate k → K) :
    (inputForms (K := K) (k := k)).input () w = input w := by
  funext x
  classical
  by_cases hx : x ∈ Set.range (slot (k := k))
  · obtain ⟨o,rfl⟩ := hx
    simp only [SourceInput.InputForms.input, inputForms, input_at]
    rw [slot_injective.extend_apply]
    cases o <;> simp
  · simp only [SourceInput.InputForms.input, inputForms, input]
    rw [Function.extend_apply' _ _ _ hx, Function.extend_apply' _ _ _ hx]
    exact AffineForm.eval_zero _

/-- A source corner has a nonzero coefficient, as required by the native
verifier's `valid` check and by GH's assertion-corner convention. -/
structure SourceCorner (K : Type) [Field K] (k e : ℕ) where
  equation : Fin e
  left : Option (Coordinate k)
  right : Option (Coordinate k)
  coefficient : K
  coefficient_ne : coefficient ≠ 0

/-- The public program fields relevant to its GKR circuit. `bitCell` is an
ordered list, so duplicates are represented and checked independently. -/
structure Program (K : Type) [Field K] (k e t bits : ℕ) where
  base : Fin t → SourceCorner K k e
  zeroPad : Coordinate k
  bitCell : Fin bits → Coordinate k

def Program.equations (_ : Program K k e t bits) : ℕ := e + 1 + bits
def Program.terms (_ : Program K k e t bits) : ℕ := t + 1 + 2 * bits

def equationSlot (P : Program K k e t bits) (n : Fin P.equations) :
    Fin (2 ^ QuadraticLayer.width (Fin P.equations)) :=
  Fin.castLE (by simpa [QuadraticLayer.width] using
    (Nat.le_pow_clog (by decide : 1 < 2) P.equations)) n

def Program.entry (P : Program K k e t bits) (i : Fin P.terms) :
    SourceCorner K k P.equations :=
  if hbase : i.val < t then
    let c := P.base ⟨i.val,hbase⟩
    { equation := ⟨c.equation.val, by
        have he := c.equation.isLt; simp only [Program.equations]; omega⟩
      left := c.left
      right := c.right
      coefficient := c.coefficient
      coefficient_ne := c.coefficient_ne }
  else if hzero : i.val = t then
    { equation := ⟨e, by simp only [Program.equations]; omega⟩
      left := some P.zeroPad
      right := none
      coefficient := 1
      coefficient_ne := one_ne_zero }
  else
    let j : Fin bits := ⟨(i.val - t - 1) / 2, by
      have hi := i.isLt; simp only [Program.terms] at hi; omega⟩
    { equation := ⟨e + 1 + j.val, by
        have hj := j.isLt; simp only [Program.equations]; omega⟩
      left := some (P.bitCell j)
      right := if (i.val - t - 1) % 2 = 0 then some (P.bitCell j) else none
      coefficient := if (i.val - t - 1) % 2 = 0 then 1 else -1
      coefficient_ne := by split_ifs <;> simp }

def Program.corner (P : Program K k e t bits) (i : Fin P.terms) :
    Layer.Corner K (2 ^ QuadraticLayer.width (Fin P.equations)) (2 ^ Width k) :=
  let c := P.entry i
  { gate := equationSlot P c.equation
    left := slot c.left
    right := slot c.right
    coefficient := c.coefficient }

theorem Program.corner_coefficient_ne (P : Program K k e t bits) (i : Fin P.terms) :
    (P.corner i).coefficient ≠ 0 := by
  exact (P.entry i).coefficient_ne

/-- The four index constructors are the exact vector positions in the C++
`corners` vector, including the two consecutive corners for each bit. -/
def Program.sourceIndex (P : Program K k e t bits) (i : Fin t) : Fin P.terms :=
  ⟨i.val, by have hi := i.isLt; simp only [Program.terms]; omega⟩

def Program.zeroIndex (P : Program K k e t bits) : Fin P.terms :=
  ⟨t, by simp only [Program.terms]; omega⟩

def Program.squareIndex (P : Program K k e t bits) (j : Fin bits) : Fin P.terms :=
  ⟨t + 1 + 2 * j.val, by have hj := j.isLt; simp only [Program.terms]; omega⟩

def Program.linearIndex (P : Program K k e t bits) (j : Fin bits) : Fin P.terms :=
  ⟨t + 1 + 2 * j.val + 1, by have hj := j.isLt; simp only [Program.terms]; omega⟩

theorem Program.source_entry (P : Program K k e t bits) (i : Fin t) :
    (P.entry (P.sourceIndex i)).coefficient = (P.base i).coefficient ∧
    (P.entry (P.sourceIndex i)).left = (P.base i).left ∧
    (P.entry (P.sourceIndex i)).right = (P.base i).right ∧
    (P.entry (P.sourceIndex i)).equation.val = (P.base i).equation.val := by
  simp [Program.entry, Program.sourceIndex, i.isLt]

theorem Program.zero_entry (P : Program K k e t bits) :
    (P.entry P.zeroIndex).coefficient = 1 ∧
    (P.entry P.zeroIndex).left = some P.zeroPad ∧
    (P.entry P.zeroIndex).right = none ∧
    (P.entry P.zeroIndex).equation.val = e := by
  simp [Program.entry, Program.zeroIndex]

theorem Program.square_entry (P : Program K k e t bits) (j : Fin bits) :
    (P.entry (P.squareIndex j)).coefficient = 1 ∧
    (P.entry (P.squareIndex j)).left = some (P.bitCell j) ∧
    (P.entry (P.squareIndex j)).right = some (P.bitCell j) ∧
    (P.entry (P.squareIndex j)).equation.val = e + 1 + j.val := by
  have hb : ¬ t + 1 + 2 * j.val < t := by omega
  have hz : ¬ t + 1 + 2 * j.val = t := by omega
  have hdiv : (t + 1 + 2 * j.val - t - 1) / 2 = j.val := by omega
  have hmod : (t + 1 + 2 * j.val - t - 1) % 2 = 0 := by omega
  simp [Program.entry, Program.squareIndex, hb, hz, hdiv, hmod]

theorem Program.linear_entry (P : Program K k e t bits) (j : Fin bits) :
    (P.entry (P.linearIndex j)).coefficient = -1 ∧
    (P.entry (P.linearIndex j)).left = some (P.bitCell j) ∧
    (P.entry (P.linearIndex j)).right = none ∧
    (P.entry (P.linearIndex j)).equation.val = e + 1 + j.val := by
  have hb : ¬ t + 1 + 2 * j.val + 1 < t := by omega
  have hz : ¬ t + 1 + 2 * j.val + 1 = t := by omega
  have hdiv : (t + 1 + 2 * j.val + 1 - t - 1) / 2 = j.val := by omega
  have hmod : (t + 1 + 2 * j.val + 1 - t - 1) % 2 = 1 := by omega
  simp [Program.entry, Program.linearIndex, hb, hz, hdiv, hmod]

theorem Program.index_cases (P : Program K k e t bits) (i : Fin P.terms) :
    (∃ j : Fin t, P.sourceIndex j = i) ∨ P.zeroIndex = i ∨
      (∃ j : Fin bits, P.squareIndex j = i ∨ P.linearIndex j = i) := by
  by_cases hs : i.val < t
  · left
    exact ⟨⟨i.val,hs⟩,Fin.ext rfl⟩
  right
  by_cases hz : i.val = t
  · left
    exact Fin.ext hz.symm
  right
  let j : Fin bits := ⟨(i.val - t - 1) / 2, by
    have hi := i.isLt
    simp only [Program.terms] at hi
    omega⟩
  refine ⟨j, ?_⟩
  by_cases hp : (i.val - t - 1) % 2 = 0
  · left
    apply Fin.ext
    dsimp [Program.squareIndex,j]
    omega
  · right
    apply Fin.ext
    dsimp [Program.linearIndex,j]
    omega

def Program.zeroEquation (P : Program K k e t bits) : Fin P.equations :=
  ⟨e, by simp only [Program.equations]; omega⟩

def Program.bitEquation (P : Program K k e t bits) (j : Fin bits) :
    Fin P.equations :=
  ⟨e + 1 + j.val, by have hj := j.isLt; simp only [Program.equations]; omega⟩

def Program.sourceEquation (P : Program K k e t bits) (n : Fin e) :
    Fin P.equations :=
  ⟨n.val, by have hn := n.isLt; simp only [Program.equations]; omega⟩

theorem Program.zero_gate_iff (P : Program K k e t bits) (i : Fin P.terms) :
    (P.entry i).equation = P.zeroEquation ↔ i = P.zeroIndex := by
  constructor
  · intro h
    rcases P.index_cases i with ⟨j,hj⟩ | hz | ⟨j,hs | hl⟩
    · have hj' := (P.source_entry j).2.2.2
      rw [← hj] at h
      have he := congrArg Fin.val h
      simp only [hj', Program.zeroEquation] at he
      exact False.elim (by have hb := (P.base j).equation.isLt; omega)
    · exact hz.symm
    · have hj' := (P.square_entry j).2.2.2
      rw [← hs] at h
      have he := congrArg Fin.val h
      simp only [hj', Program.zeroEquation] at he
      omega
    · have hj' := (P.linear_entry j).2.2.2
      rw [← hl] at h
      have he := congrArg Fin.val h
      simp only [hj', Program.zeroEquation] at he
      omega
  · intro h
    subst i
    apply Fin.ext
    exact (P.zero_entry).2.2.2

theorem Program.bit_gate_iff (P : Program K k e t bits)
    (j : Fin bits) (i : Fin P.terms) :
    (P.entry i).equation = P.bitEquation j ↔
      i = P.squareIndex j ∨ i = P.linearIndex j := by
  constructor
  · intro h
    rcases P.index_cases i with ⟨s,hs⟩ | hz | ⟨s,hq | hl⟩
    · have he := congrArg Fin.val h
      rw [← hs] at he
      rw [(P.source_entry s).2.2.2] at he
      simp only [Program.bitEquation] at he
      have hb := (P.base s).equation.isLt
      omega
    · have he := congrArg Fin.val h
      rw [← hz] at he
      rw [(P.zero_entry).2.2.2] at he
      simp only [Program.bitEquation] at he
      omega
    · have he := congrArg Fin.val h
      rw [← hq] at he
      rw [(P.square_entry s).2.2.2] at he
      simp only [Program.bitEquation] at he
      have sj : s = j := Fin.ext (by omega)
      exact Or.inl (hq.symm.trans (by rw [sj]))
    · have he := congrArg Fin.val h
      rw [← hl] at he
      rw [(P.linear_entry s).2.2.2] at he
      simp only [Program.bitEquation] at he
      have sj : s = j := Fin.ext (by omega)
      exact Or.inr (hl.symm.trans (by rw [sj]))
  · rintro (h | h)
    · subst i
      apply Fin.ext
      exact (P.square_entry j).2.2.2
    · subst i
      apply Fin.ext
      exact (P.linear_entry j).2.2.2

noncomputable def Program.rows (P : Program K k e t bits) : Rows K k where
  outDim := QuadraticLayer.width (Fin P.equations)
  terms := P.terms
  layer := P.corner
  inputs := inputForms

/-- The equation indexed by a literal native output number. Repeated source
corners remain separate summands, as in the C++ vector. -/
def Program.literal (P : Program K k e t bits) (w : Coordinate k → K)
    (n : Fin P.equations) : K :=
  ∑ i : Fin P.terms,
    if (P.entry i).equation = n then
      (P.entry i).coefficient *
        ((P.entry i).left.elim 1 w * (P.entry i).right.elim 1 w)
    else 0

theorem Program.literal_zero (P : Program K k e t bits) (w : Coordinate k → K) :
    P.literal w P.zeroEquation = w P.zeroPad := by
  classical
  unfold Program.literal
  simp only [P.zero_gate_iff]
  simp [P.zero_entry]

theorem Program.literal_bit (P : Program K k e t bits)
    (w : Coordinate k → K) (j : Fin bits) :
    P.literal w (P.bitEquation j) = w (P.bitCell j) * (w (P.bitCell j) - 1) := by
  classical
  have hne : P.squareIndex j ≠ P.linearIndex j := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Program.squareIndex, Program.linearIndex] at hv
    omega
  unfold Program.literal
  simp only [P.bit_gate_iff]
  let f : Fin P.terms → K := fun x => (P.entry x).coefficient *
    ((P.entry x).left.elim 1 w * (P.entry x).right.elim 1 w)
  have split (x : Fin P.terms) :
      (if x = P.squareIndex j ∨ x = P.linearIndex j then f x else 0) =
      (if x = P.squareIndex j then f x else 0) +
      (if x = P.linearIndex j then f x else 0) := by
    by_cases hs : x = P.squareIndex j <;>
      by_cases hl : x = P.linearIndex j <;> simp_all
  calc
    _ = (∑ x : Fin P.terms, if x = P.squareIndex j then f x else 0) +
        (∑ x : Fin P.terms, if x = P.linearIndex j then f x else 0) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro x _
          exact split x
    _ = f (P.squareIndex j) + f (P.linearIndex j) := by simp
    _ = _ := by
      simp only [f]
      rw [(P.square_entry j).1, (P.square_entry j).2.1,
        (P.square_entry j).2.2.1, (P.linear_entry j).1,
        (P.linear_entry j).2.1, (P.linear_entry j).2.2.1]
      simp
      ring

theorem equationSlot_injective (P : Program K k e t bits) :
    Function.Injective (equationSlot P) := by
  intro x y h
  apply Fin.ext
  simpa [equationSlot] using congrArg Fin.val h

theorem output_at (P : Program K k e t bits) (w : Coordinate k → K)
    (n : Fin P.equations) :
    Circuit.output P.corner (input w) (equationSlot P n) = P.literal w n := by
  classical
  unfold Circuit.output Program.literal
  apply Finset.sum_congr rfl
  intro i _
  simp only [Program.corner, Layer.product, input_at]
  simp only [(equationSlot_injective P).eq_iff]

theorem assertions_zero (P : Program K k e t bits) (w : Coordinate k → K)
    (g : Fin (2 ^ QuadraticLayer.width (Fin P.equations))) :
    Layer.assertions P.corner (input w) g = 0 := by
  apply Finset.sum_eq_zero
  intro i _
  simp [Layer.assertions, Program.corner_coefficient_ne]

/-- The concrete single GH layer accepts exactly when every native indexed
corner sum vanishes. This includes the pad and all bit equations. -/
theorem satisfied_iff_literal (P : Program K k e t bits) (w : Coordinate k → K) :
    P.rows.source.Satisfied (P.rows.inputs.input () w) ↔
      ∀ n : Fin P.equations, P.literal w n = 0 := by
  change P.rows.source.Satisfied ((inputForms (K := K) (k := k)).input () w) ↔ _
  rw [inputForms_eq]
  change ((∀ g, Circuit.output P.corner (input w) g = 0) ∧
    (∀ g, Layer.assertions P.corner (input w) g = 0) ∧ True) ↔ _
  constructor
  · intro h n
    exact (output_at P w n).symm.trans (h.1 (equationSlot P n))
  · intro h
    refine ⟨fun g => ?_, assertions_zero P w, trivial⟩
    by_cases hg : ∃ n, equationSlot P n = g
    · obtain ⟨n,rfl⟩ := hg
      rw [output_at]
      exact h n
    · unfold Circuit.output
      apply Finset.sum_eq_zero
      intro i _
      have hn : (P.corner i).gate ≠ g := by
        intro he
        exact hg ⟨(P.entry i).equation, by simpa only [Program.corner] using he⟩
      simp [hn]

/-- The appended native rows enforce the dedicated zero cell and every
packet bit's Boolean equation, even if several bit entries use one cell. -/
theorem satisfied_iff_source_pad_bits (P : Program K k e t bits)
    (w : Coordinate k → K) :
    P.rows.source.Satisfied (P.rows.inputs.input () w) ↔
      (∀ n : Fin e, P.literal w (P.sourceEquation n) = 0) ∧
      w P.zeroPad = 0 ∧
      (∀ j : Fin bits, w (P.bitCell j) * (w (P.bitCell j) - 1) = 0) := by
  rw [satisfied_iff_literal]
  constructor
  · intro h
    exact ⟨fun n => h (P.sourceEquation n),
      (P.literal_zero w).symm ▸ h P.zeroEquation,
      fun j => (P.literal_bit w j).symm ▸ h (P.bitEquation j)⟩
  · rintro ⟨hsource,hpad,hbits⟩ n
    by_cases hs : n.val < e
    · let s : Fin e := ⟨n.val,hs⟩
      have heq : P.sourceEquation s = n := Fin.ext rfl
      exact heq ▸ hsource s
    by_cases hz : n.val = e
    · have heq : P.zeroEquation = n := Fin.ext hz.symm
      rw [← heq, P.literal_zero]
      exact hpad
    · let j : Fin bits := ⟨n.val - e - 1, by
        have hn := n.isLt; simp only [Program.equations] at hn; omega⟩
      have heq : P.bitEquation j = n := Fin.ext (by dsimp [j, Program.bitEquation]; omega)
      rw [← heq, P.literal_bit]
      exact hbits j

/-- C++ enumerates packet bit cells in `(word, bit)` order. -/
def packetCell {m : ℕ} (i : Fin (256 * m)) : WalletBitEquality.Cell m :=
  (⟨i.val / 256, by have hi := i.isLt; omega⟩,
   ⟨i.val % 256, Nat.mod_lt _ (by decide)⟩)

def packetIndex {m : ℕ} (z : WalletBitEquality.Cell m) : Fin (256 * m) :=
  ⟨256 * z.1.val + z.2.val, by
    have h1 := z.1.isLt
    have h2 := z.2.isLt
    omega⟩

theorem packetCell_packetIndex {m : ℕ} (z : WalletBitEquality.Cell m) :
    packetCell (packetIndex z) = z := by
  apply Prod.ext <;> apply Fin.ext <;> simp [packetCell, packetIndex] <;> omega

theorem packetIndex_packetCell {m : ℕ} (i : Fin (256 * m)) :
    packetIndex (packetCell i) = i := by
  apply Fin.ext
  simp [packetCell, packetIndex]
  omega

def packetEquiv (m : ℕ) : Fin (256 * m) ≃ WalletBitEquality.Cell m where
  toFun := packetCell
  invFun := packetIndex
  left_inv := packetIndex_packetCell
  right_inv := packetCell_packetIndex

theorem boolean_iff_cells {m : ℕ} (loc : WalletBitEquality.Cell m → Coordinate k)
    (w : Coordinate k → K) :
    (WalletBitClaims.boolean K loc).Holds w ↔
      ∀ z, w (loc z) * (w (loc z) - 1) = 0 := by
  simp [QuadraticSystem.Holds, WalletBitClaims.boolean]

/-- A concrete source export gives a presentation of the tagged wallet
branch when its source corner sums represent the declared local equations,
its designated pad is forced zero by those equations, and its bit-cell list
is the native `(word, bit)` enumeration. These are explicit compatibility
obligations on the C++ exporter. -/
noncomputable def taggedPresentation {m : ℕ}
    (C : ProjectedQuadratics.Batch K (Coordinate k) b)
    (loc : WalletBitEquality.Cell m → Coordinate k)
    (P : Program K k e t (256 * m))
    (hsource : ∀ w : Coordinate k → K,
      (∀ n : Fin e, P.literal w (P.sourceEquation n) = 0) ↔
        C.localEquations.Holds w)
    (hpad : ∀ w : Coordinate k → K,
      C.localEquations.Holds w → w P.zeroPad = 0)
    (hbits : ∀ i, P.bitCell i = loc (packetCell i)) :
    Presentation (WalletPairGame.tagged C loc) where
  toRows := P.rows
  correct w := by
    rw [satisfied_iff_source_pad_bits]
    change _ ↔ (C.localEquations.and (WalletBitClaims.boolean K loc)).Holds w
    rw [QuadraticSystem.holds_and, boolean_iff_cells]
    constructor
    · rintro ⟨hs,hz,hb⟩
      refine ⟨(hsource w).mp hs, fun z => ?_⟩
      let i := packetIndex z
      have hi : packetCell i = z := packetCell_packetIndex z
      simpa only [hbits i, hi] using hb i
    · rintro ⟨hs,hb⟩
      refine ⟨(hsource w).mpr hs, hpad w hs, fun i => ?_⟩
      simpa [hbits i] using hb (packetCell i)

/-- A native input wire used by a source corner. -/
noncomputable def atom (o : Option (Coordinate k)) : MvPolynomial (Coordinate k) K :=
  o.elim 1 MvPolynomial.X

theorem eval_atom (o : Option (Coordinate k)) (w : Coordinate k → K) :
    MvPolynomial.eval w (atom o) = o.elim 1 w := by
  cases o <;> simp [atom]

private theorem atom_degree (o : Option (Coordinate k)) :
    (atom (K := K) o).totalDegree ≤ 1 := by
  cases o <;> simp [atom]

noncomputable def cornerPolynomial (c : SourceCorner K k e) : MvPolynomial (Coordinate k) K :=
  MvPolynomial.C c.coefficient * atom c.left * atom c.right

theorem cornerPolynomial_degree (c : SourceCorner K k e) :
    (cornerPolynomial c).totalDegree ≤ 2 := by
  have h₁ := MvPolynomial.totalDegree_mul
    (MvPolynomial.C c.coefficient) (atom c.left)
  have h₂ := MvPolynomial.totalDegree_mul
    (MvPolynomial.C c.coefficient * atom c.left) (atom c.right)
  have hl := atom_degree (K := K) c.left
  have hr := atom_degree (K := K) c.right
  simp only [MvPolynomial.totalDegree_C] at h₁
  unfold cornerPolynomial
  omega

theorem eval_cornerPolynomial (c : SourceCorner K k e) (w : Coordinate k → K) :
    MvPolynomial.eval w (cornerPolynomial c) =
      c.coefficient * (c.left.elim 1 w * c.right.elim 1 w) := by
  simp [cornerPolynomial, eval_atom, mul_assoc]

/-- An indexed source equation is the sum of all corners with that public
equation number. `Program.entry` proves that the appended rows have later
numbers, so this selects precisely the original source-corner vector. -/
noncomputable def Program.sourcePolynomial (P : Program K k e t bits) (n : Fin e) :
    MvPolynomial (Coordinate k) K :=
  ∑ i : Fin P.terms,
    if (P.entry i).equation = P.sourceEquation n then
      cornerPolynomial (P.entry i)
    else 0

theorem Program.sourcePolynomial_degree (P : Program K k e t bits) (n : Fin e) :
    (P.sourcePolynomial n).totalDegree ≤ 2 := by
  unfold Program.sourcePolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  split_ifs
  · exact cornerPolynomial_degree (P.entry i)
  · simp

theorem Program.eval_sourcePolynomial (P : Program K k e t bits)
    (w : Coordinate k → K) (n : Fin e) :
    MvPolynomial.eval w (P.sourcePolynomial n) =
      P.literal w (P.sourceEquation n) := by
  simp only [Program.sourcePolynomial, Program.literal, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp [eval_cornerPolynomial]

/-- The native quadratic source relation contains the literal source
corner sums and the one appended zero-pad equation. The packet Booleanity
equations are supplied by `WalletPairGame.tagged`. -/
noncomputable def Program.system (P : Program K k e t bits) :
    QuadraticSystem K (Coordinate k) where
  Eq := Fin e ⊕ Unit
  polynomial := Sum.elim P.sourcePolynomial (fun _ => MvPolynomial.X P.zeroPad)
  degree := by
    rintro (n | _)
    · exact P.sourcePolynomial_degree n
    · simp

theorem Program.system_holds_iff (P : Program K k e t bits)
    (w : Coordinate k → K) :
    P.system.Holds w ↔
      (∀ n : Fin e, P.literal w (P.sourceEquation n) = 0) ∧ w P.zeroPad = 0 := by
  simp only [QuadraticSystem.Holds, Program.system, Sum.forall,
    MvPolynomial.eval_X, forall_const]
  change ((∀ a : Fin e, MvPolynomial.eval w (P.sourcePolynomial a) = 0) ∧
    ∀ _ : Unit, MvPolynomial.eval w (MvPolynomial.X P.zeroPad) = 0) ↔ _
  simp only [P.eval_sourcePolynomial, MvPolynomial.eval_X, forall_const]

/-- Arbitrary projected linear sites accompany the fully specified native
local quadratic system. Their map residuals remain in the switch openings. -/
noncomputable def Program.batch (P : Program K k e t bits) (s b : ℕ)
    (site : Fin s → ProjectedQuadratics.Site K (Coordinate k) b) :
    ProjectedQuadratics.Batch K (Coordinate k) b where
  localEquations := P.system
  sites := s
  site := site

theorem Program.batch_literal_iff (P : Program K k e t bits) (s b : ℕ)
    (site : Fin s → ProjectedQuadratics.Site K (Coordinate k) b)
    (w : Coordinate k → K) :
    (P.batch s b site).Literal w ↔
      (∀ n : Fin e, P.literal w (P.sourceEquation n) = 0) ∧
      w P.zeroPad = 0 ∧
      ∀ a lane,
        ProjectedQuadratics.values (site a).output w lane =
          (site a).op (ProjectedQuadratics.values (site a).input w lane) := by
  change (P.system.Holds w ∧ ∀ a lane,
    ProjectedQuadratics.values (site a).output w lane =
      (site a).op (ProjectedQuadratics.values (site a).input w lane)) ↔ _
  rw [P.system_holds_iff]
  tauto

/-- A public native program whose packet bit list is already ordered by
`(word, bit)` gives an unconditional tagged source presentation. The local
quadratic system is built from the program's literal corners and pad row. -/
noncomputable def Program.taggedNative {m : ℕ}
    (P : Program K k e t (256 * m)) (s b : ℕ)
    (site : Fin s → ProjectedQuadratics.Site K (Coordinate k) b) :
    Presentation (WalletPairGame.tagged (P.batch s b site)
      (fun z => P.bitCell (packetIndex z))) where
  toRows := P.rows
  correct w := by
    rw [satisfied_iff_source_pad_bits P w]
    change _ ↔ (P.system.and
      (WalletBitClaims.boolean K (fun z => P.bitCell (packetIndex z)))).Holds w
    rw [QuadraticSystem.holds_and, P.system_holds_iff, boolean_iff_cells]
    constructor
    · rintro ⟨hs,hpad,hbit⟩
      refine ⟨⟨hs,hpad⟩,fun z => ?_⟩
      simpa only [packetCell_packetIndex] using hbit (packetIndex z)
    · rintro ⟨⟨hs,hpad⟩,hbit⟩
      refine ⟨hs,hpad,fun i => ?_⟩
      simpa only [packetIndex_packetCell] using hbit (packetCell i)

/-- Existing wallet batches may use another local equation representation.
Their only required compatibility fact is equivalence with *both* the native
source corner sums and the appended pad row. -/
noncomputable def Program.taggedExisting {m : ℕ}
    (P : Program K k e t (256 * m))
    (C : ProjectedQuadratics.Batch K (Coordinate k) b)
    (loc : WalletBitEquality.Cell m → Coordinate k)
    (hrows : ∀ w : Coordinate k → K,
      ((∀ n : Fin e, P.literal w (P.sourceEquation n) = 0) ∧
        w P.zeroPad = 0) ↔ C.localEquations.Holds w)
    (hbits : ∀ i, P.bitCell i = loc (packetCell i)) :
    Presentation (WalletPairGame.tagged C loc) where
  toRows := P.rows
  correct w := by
    rw [satisfied_iff_source_pad_bits P w]
    change _ ↔ (C.localEquations.and (WalletBitClaims.boolean K loc)).Holds w
    rw [QuadraticSystem.holds_and, boolean_iff_cells]
    constructor
    · rintro ⟨hs,hpad,hb⟩
      refine ⟨(hrows w).mp ⟨hs,hpad⟩,fun z => ?_⟩
      let i := packetIndex z
      have hi : packetCell i = z := packetCell_packetIndex z
      simpa only [hbits i, hi] using hb i
    · rintro ⟨hs,hb⟩
      obtain ⟨hsource,hpad⟩ := (hrows w).mpr hs
      refine ⟨hsource,hpad,fun i => ?_⟩
      simpa only [hbits i] using hb (packetCell i)

/-- A native program presents an existing local quadratic system once its
literal equations have been identified with that system's polynomials. The
equivalence is the exact source-export obligation for a concrete program. -/
noncomputable def presentation (C : ProjectedQuadratics.Batch K (Coordinate k) b)
    (P : Program K k e t bits)
    (h : ∀ w : Coordinate k → K,
      (∀ n : Fin P.equations, P.literal w n = 0) ↔ C.localEquations.Holds w) :
    Presentation C where
  toRows := P.rows
  correct w := (satisfied_iff_literal P w).trans (h w)

end GordieHowe.Folding.AggregateNativeRows
