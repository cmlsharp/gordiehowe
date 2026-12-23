-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Falcon512.Emulated.Frontend.Algebra
public import GordieHoweCerts.Applications.Falcon512.Native.HonestFull
public import GordieHowe.Applications.Falcon512.Ring.Carrier.Honest
public import GordieHowe.Applications.Falcon512.Names.EmulatedFacts

@[expose] public section

/-!
# GordieHowe: the honest algebra of an emulated Falcon program

The honest values of domain `A` of an emulated Falcon program (`Falcon512.Emulated.ROMParams`,
`Falcon512.Emulated.QROMParams`) and its source predicates at them, generic in the program
(`FalconEAlg` and `FalconEHonest`, decided per program) and in domain `A`'s Goldilocks field
(`GordieHowe.Falcon512.EField`).

* **The honest naturals** (`aNat`, at the signature `GordieHowe.Falcon512.Native.hIn` of the
  honest input): the samples' bits `c_A`, the canonical `s2` and `s1`, the magnitudes of `s2` and
  their low parts `mag2 mod 128`, and the digits of the values bound to their digits (the
  magnitudes of `s1` in base `128`, the squared norm in base `2048`). The magnitudes, the budget
  and the squared norm are the Falcon ring carriers' (`GordieHowe.Falcon512.Ring.Carrier`). The
  realization's values (the complements of the two-sided digits, the signature equation's quotient
  digits, the histograms) are generated (`GordieHowe.RealizedProgram.genCommitted`). Each committed
  value of domain `A` is read through its role (`aSlotOf?`, by name): its witness slot, and for a
  digit its index.
* **The readings** at the source environment of these values (`rdA_aVal`): a committed value its
  honest natural, a value bound to its digits the natural they hold (`rd_mag1`, `rd_sq`).
* **The source predicates of domain `A`**: the magnitudes (`magS1_honest`, `magS2_honest`), the
  norm (`normSum_honest`), the five ranges (`ranges_honest`), `encoding.high2` (`high2_honest`),
  the signature congruence `s1 + h · s2 ≡ c (mod q)` on the integer readings at the key's
  coefficients (`sig_honest`), `c_A`'s type check (`cABool_honest`) and the crossing `mac.equal`
  (`cross_honest`).
-/

namespace GordieHowe.Falcon512.Emulated

open GordieHowe.Bits RealizedProgram
open _root_.GordieHowe.Falcon512.Norm (NormIn)
open _root_.GordieHowe.Falcon512.Emulated.Params

set_option linter.unusedSectionVars false

/-! ## The prime subfield of the Goldilocks fields -/

/-- **Goldilocks²'s node `GF(p^1)` is its prime subfield.** -/
instance instPrimeNodeGold2 : Ring.PrimeNode RealizedProgram.gold2 :=
  ⟨⟨RelativePacking.fixedField _ pGold 1, fun _ =>
    RealizedProgram.mem_subfieldNode_iff (K := GoldilocksExt2) RealizedProgram.gold2_nodeDeg_prime⟩⟩

/-- **Goldilocks⁴'s node `GF(p^1)` is its prime subfield.** -/
instance instPrimeNodeGold4 : Ring.PrimeNode RealizedProgram.gold4 :=
  ⟨⟨RelativePacking.fixedField _ pGold 1, fun _ =>
    RealizedProgram.mem_subfieldNode_iff (K := GoldilocksExt4) RealizedProgram.gold4_nodeDeg_prime⟩⟩

/-! ## Domain `A`'s committed values by role -/

section Slots

variable (program : RealizedProgram) [N : FalconENames program]

/-- **Domain `A`'s committed values with their roles**, by name: each value's witness slot
(`Emulated.AlgebraSlot`), and for a digit of a value bound to its digits (`magnitudes.mag1`,
`norm.squares`) the digit's index. -/
def aSlotRoles : List (ℕ × ℕ × Option ℕ) :=
  [((N.crossingCA : ℕ), AlgebraSlot.cA, none), ((N.s2 : ℕ), AlgebraSlot.s2, none),
    ((N.signatureS1 : ℕ), AlgebraSlot.s1, none), ((N.magnitudesMag2 : ℕ), AlgebraSlot.mag2, none),
    ((N.encodingLow2 : ℕ), AlgebraSlot.low2, none)] ++
  N.mag1Digits.mapIdx (fun k d => ((d : ℕ), AlgebraSlot.mag1, some k)) ++
  N.normBoundDigits.mapIdx (fun k d => ((d : ℕ), AlgebraSlot.squares, some k))

/-- **The role of a committed value of domain `A`**, if it is one. -/
def aSlotOf? (v : ℕ) : Option (ℕ × Option ℕ) := List.lookup v (aSlotRoles program)

/-- **The committed values of domain `A`** (`aValues`): the crossing, the signature, `mag2`,
`low2` and the digits. -/
def AValues : List ℕ := N.aValues.map RealizedProgram.Id.val

end Slots

/-- **The program facts of an emulated Falcon program's honest domain `A`** beyond the frontend's
(`FalconEAlg`; each program instantiates them from its generated facts): each value of `A` has its
role; the values bound to their digits (`magnitudes.mag1` to its two base-`128` digits,
`norm.squares` to its three base-`2048` digits) and their `BoundOk`; the committed values of
`AValues`, checked committed cells of field `1`, and the digits' sizes; `c_A`'s type check;
`mac.equal`, crossing the selection's raw view of field `0` and `c_A`. -/
class FalconEHonest (program : RealizedProgram) [N : FalconENames program] [FalconACore program]
    [FalconEAlg program] : Prop where
  /-- Each value of `A` has its role. -/
  aSlotOf_roles : ∀ p ∈ aSlotRoles program, aSlotOf? program p.1 = some p.2
  /-- `magnitudes.mag1` is bound to its two base-`128` digits. -/
  mag1Kind : ∃ lo hi, N.mag1Digits = [lo, hi] ∧ (program.value N.magnitudesMag1).kind =
    .bound (.add (.leaf (lo : ℕ)) (.scale (.const 128) (.leaf (hi : ℕ))))
  /-- `norm.squares` is bound to its three base-`2048` digits. -/
  sqKind : ∃ d0 d1 d2, N.normBoundDigits = [d0, d1, d2] ∧ (program.value N.normSquares).kind =
    .bound (.add (.add (.leaf (d0 : ℕ)) (.scale (.const 2048) (.leaf (d1 : ℕ))))
      (.scale (.const 4194304) (.leaf (d2 : ℕ))))
  /-- Every value bound to its digits reads committed values and constants. -/
  bound : ∀ v < program.values.length, program.BoundOk v
  /-- The values of `AValues` are checked committed cells of field `1`. -/
  a_cells : ∀ v ∈ AValues program, program.privCellB v = true ∧ program.valueField v = 1
  /-- The digits' sizes. -/
  digitSizes : (∀ d ∈ N.mag1Digits, (program.value d).size = 512) ∧
    ∀ d ∈ N.normBoundDigits, (program.value d).size = 1
  /-- The program has the bound values. -/
  lens : (N.magnitudesMag1 : ℕ) < program.values.length ∧
    (N.normSquares : ℕ) < program.values.length
  /-- `c_A`'s type check. -/
  caBody : ∃ t, (program.predicate N.crossingCABoolean).body =
    .equal 1 (.mul (.leaf N.crossingCA) (.leaf N.crossingCA)) (.leaf N.crossingCA) t
  /-- `mac.equal` crosses the selection's raw view and `c_A`. -/
  macBody : ∃ o r, (program.predicate N.macEqual).body =
    .cross ⟨0, (.leaf N.selectRaw), 1, (.leaf N.crossingCA), o, r⟩ ∧ 1 ≤ o.width
  /-- The raw view is of field `0`. -/
  rawField : program.valueField N.selectRaw = 0

/-! ## The honest naturals -/

section Naturals

variable {L : ℕ} (y : Falcon512.PoP.HonestInput L)

/-- **The honest natural at witness slot `slot` and coordinate `j`** of domain `A`, at the
signature `Native.hIn y` of the honest input: the samples' bits (`AlgebraSlot.cA`), `s2`,
`signature.s1`, the magnitudes of `s1` and of `s2`, the low parts of the magnitudes of `s2`, the
squared norm; `0` elsewhere. -/
-- spec-side
def slotNat (slot j : ℕ) : ℕ :=
  match slot with
  | AlgebraSlot.cA =>
    if h : j < 8192 then y.samples ⟨j / 16, by have : falcon512.n = 512 := rfl; omega⟩ /
      2 ^ (j % 16) % 2 else 0
  | AlgebraSlot.s2 => (Native.hIn y).nS2 j
  | AlgebraSlot.s1 => (Native.hIn y).nS1 j
  | AlgebraSlot.mag1 => Ring.Carrier.mag1 (Native.hIn y) j
  | AlgebraSlot.mag2 => Ring.Carrier.mag2 (Native.hIn y) j
  | AlgebraSlot.low2 => Ring.Carrier.mag2 (Native.hIn y) j % 128
  | AlgebraSlot.squares => Ring.Carrier.squares (Native.hIn y)
  | _ => 0

/-- **The digit base of a witness slot's bound value**: `128` for the magnitudes of `s1`, `2048`
for the squared norm. -/
def digitBase (slot : ℕ) : ℕ := if slot = AlgebraSlot.mag1 then 128 else 2048

/-- **The honest natural of a role** of domain `A` at coordinate `j`: its witness slot's natural
(`slotNat`), or that natural's digit `k` in the slot's base (`digitBase`). -/
-- spec-side
def roleNat : ℕ × Option ℕ → ℕ → ℕ
  | (slot, none), j => slotNat y slot j
  | (slot, some k), j => slotNat y slot j / digitBase slot ^ k % digitBase slot

/-- **The honest natural of value `v` at coordinate `j`** of domain `A`: its role's (`roleNat` at
`aSlotOf?`); `0` elsewhere. -/
-- spec-side
def aNat (program : RealizedProgram) [FalconENames program] {L : ℕ}
    (y : Falcon512.PoP.HonestInput L) (v j : ℕ) : ℕ :=
  match aSlotOf? program v with
  | some r => roleNat y r j
  | none => 0

theorem slotNat_mag1 (j : ℕ) : slotNat y AlgebraSlot.mag1 j = Ring.Carrier.mag1 (Native.hIn y) j :=
  rfl

theorem slotNat_squares (j : ℕ) : slotNat y AlgebraSlot.squares j =
    Ring.Carrier.squares (Native.hIn y) :=
  rfl

variable {program : RealizedProgram} [N : FalconENames program] [FalconACore program]
  [FalconEAlg program] [FalconEHonest program]

variable {y}

/-- **A value of `A` reads its role's natural.** -/
theorem aNat_of_mem {v : ℕ} {r : ℕ × Option ℕ} (h : (v, r) ∈ aSlotRoles program) (j : ℕ) :
    aNat program y v j = roleNat y r j := by
  unfold aNat
  rw [FalconEHonest.aSlotOf_roles (program := program) _ h]

/-- **A value of `A` at a witness slot reads the slot's natural.** -/
theorem aNat_of_slot {v slot : ℕ} (h : (v, slot, none) ∈ aSlotRoles program) (j : ℕ) :
    aNat program y v j = slotNat y slot j :=
  aNat_of_mem h j

theorem aNat_cA (j : ℕ) : aNat program y N.crossingCA j =
    (if h : j < 8192 then y.samples ⟨j / 16, by have : falcon512.n = 512 := rfl; omega⟩ /
      2 ^ (j % 16) % 2 else 0) :=
  aNat_of_slot (slot := AlgebraSlot.cA) (by simp [aSlotRoles]) j

theorem aNat_cA_of_lt {j : ℕ} (hj : j < 8192) : aNat program y N.crossingCA j =
    y.samples ⟨j / 16, by have : falcon512.n = 512 := rfl; omega⟩ / 2 ^ (j % 16) % 2 := by
  rw [aNat_cA, dif_pos hj]

theorem aNat_s2 (j : ℕ) : aNat program y N.s2 j = (Native.hIn y).nS2 j :=
  aNat_of_slot (slot := AlgebraSlot.s2) (by simp [aSlotRoles]) j

theorem aNat_s1 (j : ℕ) : aNat program y N.signatureS1 j = (Native.hIn y).nS1 j :=
  aNat_of_slot (slot := AlgebraSlot.s1) (by simp [aSlotRoles]) j

theorem aNat_mag2 (j : ℕ) : aNat program y N.magnitudesMag2 j = Ring.Carrier.mag2
    (Native.hIn y) j :=
  aNat_of_slot (slot := AlgebraSlot.mag2) (by simp [aSlotRoles]) j

theorem aNat_low2 (j : ℕ) :
    aNat program y N.encodingLow2 j = Ring.Carrier.mag2 (Native.hIn y) j % 128 :=
  aNat_of_slot (slot := AlgebraSlot.low2) (by simp [aSlotRoles]) j

/-- **Digit `k` of the magnitudes of `s1`** reads their base-`128` digit `k`. -/
theorem aNat_mag1Digit {v k : ℕ} (h : (v, AlgebraSlot.mag1, some k) ∈ aSlotRoles program)
    (j : ℕ) : aNat program y v j = Ring.Carrier.mag1 (Native.hIn y) j / 128 ^ k % 128 :=
  aNat_of_mem h j

/-- **Digit `k` of the squared norm** reads its base-`2048` digit `k`. -/
theorem aNat_sqDigit {v k : ℕ} (h : (v, AlgebraSlot.squares, some k) ∈ aSlotRoles program)
    (j : ℕ) : aNat program y v j = Ring.Carrier.squares (Native.hIn y) / 2048 ^ k % 2048 :=
  aNat_of_mem h j

/-- The samples' bits are bits. -/
theorem aNat_cA_lt (j : ℕ) : aNat program y N.crossingCA j < 2 := by
  rw [aNat_cA]
  split_ifs
  · exact Nat.mod_lt _ (by norm_num)
  · norm_num

end Naturals

/-! ## The honest values and their readings -/

variable {program : RealizedProgram} [N : FalconENames program] [FalconENamesFacts program]
  [FalconACore program] [FalconEAlg program] [FalconEHonest program] {FH FA : FieldInterp}
  [EField FA]

set_option hygiene false in
local notation "interp" => falconInterpOf FH FA

/-- **The values of `A` by name.** -/
theorem aValues_eq : AValues program = [(N.crossingCA : ℕ), N.s2, N.signatureS1,
    N.magnitudesMag2, N.encodingLow2] ++ N.mag1Digits.map RealizedProgram.Id.val ++
    N.normBoundDigits.map RealizedProgram.Id.val := by
  unfold AValues
  rw [FalconENamesFacts.aValues_eq (program := program)]
  simp only [List.map_append, List.map_cons, List.map_nil]

theorem cA_mem : (N.crossingCA : ℕ) ∈ AValues program := by simp [aValues_eq]
theorem s2_mem : (N.s2 : ℕ) ∈ AValues program := by simp [aValues_eq]
theorem s1_mem : (N.signatureS1 : ℕ) ∈ AValues program := by simp [aValues_eq]
theorem mag2_mem : (N.magnitudesMag2 : ℕ) ∈ AValues program := by simp [aValues_eq]
theorem low2_mem : (N.encodingLow2 : ℕ) ∈ AValues program := by simp [aValues_eq]

theorem mag1Digit_mem {d : RealizedProgram.ValueId} (hd : d ∈ N.mag1Digits) :
    (d : ℕ) ∈ AValues program := by
  rw [aValues_eq]
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hd))

theorem sqDigit_mem {d : RealizedProgram.ValueId} (hd : d ∈ N.normBoundDigits) :
    (d : ℕ) ∈ AValues program := by
  rw [aValues_eq]
  exact List.mem_append_right _ (List.mem_map_of_mem hd)

/-- **A value at a witness slot is a value of `A`.** -/
theorem mem_of_slot {v slot : ℕ} (h : (v, slot, none) ∈ aSlotRoles program) :
    v ∈ AValues program := by
  have h' : (v, slot, none) ∈ [((N.crossingCA : ℕ), AlgebraSlot.cA, none),
      ((N.s2 : ℕ), AlgebraSlot.s2, none), ((N.signatureS1 : ℕ), AlgebraSlot.s1, none),
      ((N.magnitudesMag2 : ℕ), AlgebraSlot.mag2, none),
      ((N.encodingLow2 : ℕ), AlgebraSlot.low2, (none : Option ℕ))] := by
    simp only [aSlotRoles, List.mem_append] at h
    rcases h with (h | h) | h
    · exact h
    · obtain ⟨k, hkl, hk⟩ := List.mem_mapIdx.1 h
      simp at hk
    · obtain ⟨k, hkl, hk⟩ := List.mem_mapIdx.1 h
      simp at hk
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h'
  rcases h' with h | h | h | h | h
  · rw [h.1]; exact cA_mem
  · rw [h.1]; exact s2_mem
  · rw [h.1]; exact s1_mem
  · rw [h.1]; exact mag2_mem
  · rw [h.1]; exact low2_mem

variable (program FH FA) in
/-- **The honest values of domain `A`**: the honest naturals (`aNat`) in domain `A`'s field.

Running time: computing these values takes the honest residues (one negacyclic product), then a
constant number of digit operations per coefficient. This running time is argued here, not proved
in Lean. -/
-- spec-side
def aVal {L : ℕ} (y : Falcon512.PoP.HonestInput L) (v j : ℕ) :
    (interp (program.valueField v)).K :=
  castElt (a := 1) ((aNat program y v j : ℕ) : (interp 1).K)

omit [FalconENamesFacts program] [FalconEAlg program] [FalconEHonest program] [EField FA] in
/-- **A field `equal` of domain `A` holds** where its sides agree coordinatewise in field `1`. -/
theorem holdsWith_equalA_of {rd : program.Valuation interp} {lhs rhs : Expr} {t : Target}
    (h : ∀ i < program.exprLen lhs, program.evalE rd 1 lhs i = program.evalE rd 1 rhs i) :
    program.HoldsWith rd (.equal 1 lhs rhs t) := fun i hi => by
  unfold evalWith
  rw [FalconACore.domainField1 (program := program)]
  exact h i hi

omit [FalconENamesFacts program] [FalconEAlg program] [FalconEHonest program] [EField FA] in
/-- `c_A` has `8192` coordinates. -/
theorem cA_size : (program.value N.crossingCA).size = 8192 :=
  (FalconACore.raw_facts (program := program)).2.2

section Readings

variable {L : ℕ} {y : Falcon512.PoP.HonestInput L} {val x : program.Valuation interp}
  {c : ∀ k, (program.layout interp).Ch k} {π : (program.layout interp).Pads}

set_option hygiene false in
local notation "env" => program.srcEnv interp x val c π

/-- **A committed value of `AValues` reads its honest natural** at the source environment of
values agreeing with `aVal` there. -/
theorem rdA_aVal (h : ∀ v ∈ AValues program, val v = aVal program FH FA y v) {v j : ℕ}
    (hv : v ∈ AValues program) (hj : j < (program.value v).size) :
    rdA env v j = (aNat program y v j : (interp 1).K) := by
  obtain ⟨hp, hf⟩ := FalconEHonest.a_cells (program := program) v hv
  unfold rdA
  rw [evalE_leaf, reader_srcEnv_of_privCellB x val c π hp hj, h v hv]
  exact castElt_castElt_of_eq hf.symm _

/-- **A value bound to its digits reads its expression** at the source environment. -/
theorem rdA_bound {v : ℕ} {ex : Expr} (hk : (program.value v).kind = .bound ex)
    (hf : program.valueField v = 1) (hv : v < program.values.length) (j : ℕ) :
    rdA env v j = program.evalE (program.reader env) 1 ex j := by
  unfold rdA
  rw [evalE_leaf, reader_bindAsg_of_boundOk (FalconEHonest.bound (program := program)) rfl hv hk]
  revert hf
  generalize program.valueField v = f
  intro hf
  subst hf
  rfl

variable (h : ∀ v ∈ AValues program, val v = aVal program FH FA y v)
include h

theorem rd_cA {j : ℕ} (hj : j < 8192) :
    rdA env N.crossingCA j = ((y.samples ⟨j / 16, by have : falcon512.n = 512 := rfl; omega⟩ /
      2 ^ (j % 16) % 2 : ℕ) : (interp 1).K) := by
  rw [rdA_aVal h cA_mem (by rw [cA_size (program := program)]; exact hj), aNat_cA_of_lt hj]

theorem rd_cA_bool {j : ℕ} (hj : j < 8192) :
    rdA env N.crossingCA j = 0 ∨ rdA env N.crossingCA j = 1 := by
  rw [rd_cA h hj]
  rcases Nat.mod_two_eq_zero_or_one (y.samples ⟨j / 16, by have : falcon512.n = 512 := rfl; omega⟩ /
    2 ^ (j % 16)) with h0 | h1
  · left; rw [h0, Nat.cast_zero]
  · right; rw [h1, Nat.cast_one]

theorem rd_s2 {j : ℕ} (hj : j < 512) :
    rdA env N.s2 j = ((Native.hIn y).nS2 j : (interp 1).K) := by
  rw [rdA_aVal h s2_mem (by rw [(FalconEAlg.sizes (program := program)).2.1]; exact hj), aNat_s2]

theorem rd_s1 {j : ℕ} (hj : j < 512) :
    rdA env N.signatureS1 j = ((Native.hIn y).nS1 j : (interp 1).K) := by
  rw [rdA_aVal h s1_mem (by rw [(FalconEAlg.sizes (program := program)).2.2.1]; exact hj), aNat_s1]

theorem rd_mag2 {j : ℕ} (hj : j < 512) :
    rdA env N.magnitudesMag2 j = (Ring.Carrier.mag2 (Native.hIn y) j : (interp 1).K) := by
  rw [rdA_aVal h mag2_mem
    (by rw [(FalconEAlg.sizes (program := program)).2.2.2.2.1]; exact hj), aNat_mag2]

theorem rd_low2 {j : ℕ} (hj : j < 512) :
    rdA env N.encodingLow2 j = ((Ring.Carrier.mag2 (Native.hIn y) j % 128 : ℕ) : (interp 1).K) := by
  rw [rdA_aVal h low2_mem
    (by rw [(FalconEAlg.sizes (program := program)).2.2.2.2.2.1]; exact hj), aNat_low2]

/-- **The magnitudes of `s1`** read their honest naturals through their digits. -/
theorem rd_mag1 {j : ℕ} (hj : j < 512) :
    rdA env N.magnitudesMag1 j = (Ring.Carrier.mag1 (Native.hIn y) j : (interp 1).K) := by
  obtain ⟨lo, hi, hd, hk⟩ := FalconEHonest.mag1Kind (program := program)
  have hsz := (FalconEHonest.digitSizes (program := program)).1
  have hlo : lo ∈ N.mag1Digits := by rw [hd]; simp
  have hhi : hi ∈ N.mag1Digits := by rw [hd]; simp
  rw [rdA_bound hk (FalconEAlg.fields (program := program) N.magnitudesMag1 (by simp))
    (FalconEHonest.lens (program := program)).1,
    evalE_add, evalE_scale_const, decode1 (by norm_num [pGold])]
  change rdA env lo j + _ * rdA env hi j = _
  rw [rdA_aVal h (mag1Digit_mem hlo) (by rw [hsz lo hlo]; exact hj),
    rdA_aVal h (mag1Digit_mem hhi) (by rw [hsz hi hhi]; exact hj),
    aNat_mag1Digit (v := lo) (k := 0) (by unfold aSlotRoles; rw [hd]; simp),
    aNat_mag1Digit (v := hi) (k := 1) (by unfold aSlotRoles; rw [hd]; simp)]
  have hdig := Ring.Carrier.digits128 (n := Ring.Carrier.mag1 (Native.hIn y) j)
    (lt_of_le_of_lt (Ring.Carrier.mag1_le j) (by norm_num))
  conv_rhs => rw [← hdig]
  push_cast
  ring

/-- **The squared norm** reads its honest natural through its digits. -/
theorem rd_sq (hy : y.Valid) :
    rdA env N.normSquares 0 = (Ring.Carrier.squares (Native.hIn y) : (interp 1).K) := by
  obtain ⟨d0, d1, d2, hd, hk⟩ := FalconEHonest.sqKind (program := program)
  have hsz := (FalconEHonest.digitSizes (program := program)).2
  have h0 : d0 ∈ N.normBoundDigits := by rw [hd]; simp
  have h1 : d1 ∈ N.normBoundDigits := by rw [hd]; simp
  have h2 : d2 ∈ N.normBoundDigits := by rw [hd]; simp
  rw [rdA_bound hk (FalconEAlg.fields (program := program) N.normSquares (by simp))
    (FalconEHonest.lens (program := program)).2,
    evalE_add, evalE_add, evalE_scale_const, evalE_scale_const, decode1 (by norm_num [pGold]),
    decode1 (by norm_num [pGold])]
  change rdA env d0 0 + _ * rdA env d1 0 + _ * rdA env d2 0 = _
  rw [rdA_aVal h (sqDigit_mem h0) (by rw [hsz d0 h0]; norm_num),
    rdA_aVal h (sqDigit_mem h1) (by rw [hsz d1 h1]; norm_num),
    rdA_aVal h (sqDigit_mem h2) (by rw [hsz d2 h2]; norm_num),
    aNat_sqDigit (v := d0) (k := 0) (by unfold aSlotRoles; rw [hd]; simp),
    aNat_sqDigit (v := d1) (k := 1) (by unfold aSlotRoles; rw [hd]; simp),
    aNat_sqDigit (v := d2) (k := 2) (by unfold aSlotRoles; rw [hd]; simp)]
  have hdig := Ring.Carrier.digits3 (n := Ring.Carrier.squares (Native.hIn y))
    (lt_of_le_of_lt (Ring.Carrier.squares_le (Native.hIn_valid hy)) (by norm_num))
  conv_rhs => rw [← hdig]
  push_cast
  ring

end Readings

/-! ## The magnitudes, the norm, the ranges and the encoding -/

section Preds

variable {L : ℕ} {y : Falcon512.PoP.HonestInput L} {val x : program.Valuation interp}
  {c : ∀ k, (program.layout interp).Ch k} {π : (program.layout interp).Pads}

set_option hygiene false in
local notation "env" => program.srcEnv interp x val c π

variable (h : ∀ v ∈ AValues program, val v = aVal program FH FA y v)
include h

/-- **`magnitudes.s1` holds**: the centered magnitude (`Ring.Carrier.centering1`). -/
theorem magS1_honest : program.HoldsAt env (program.predicate N.magnitudesS1).body := by
  obtain ⟨t, hb⟩ := FalconEAlg.magS1 (program := program)
  rw [HoldsAt, hb]
  refine holdsWith_equalA_of fun i hi => ?_
  rw [FalconENames.magLhs, exprLen_mul, exprLen_add, exprLen_leaf,
    (FalconEAlg.sizes (program := program)).2.2.2.1] at hi
  change _ = rdA env N.magnitudesZero i
  rw [rdA_zeros _ hi, evalE_magLhs _ _ _ hi, rd_mag1 h hi, rd_s1 h hi]
  exact Ring.Carrier.centering1 hi

/-- **`magnitudes.s2` holds**: the centered magnitude (`Ring.Carrier.centering2`). -/
theorem magS2_honest : program.HoldsAt env (program.predicate N.magnitudesS2).body := by
  obtain ⟨t, hb⟩ := FalconEAlg.magS2 (program := program)
  rw [HoldsAt, hb]
  refine holdsWith_equalA_of fun i hi => ?_
  rw [FalconENames.magLhs, exprLen_mul, exprLen_add, exprLen_leaf,
    (FalconEAlg.sizes (program := program)).2.2.2.2.1] at hi
  change _ = rdA env N.magnitudesZero i
  rw [rdA_zeros _ hi, evalE_magLhs _ _ _ hi, rd_mag2 h hi, rd_s2 h hi]
  exact Ring.Carrier.centering2 hi

/-- **`norm.sum` holds**: `squares = Σ mag1² + Σ mag2²`. -/
theorem normSum_honest (hy : y.Valid) : program.HoldsAt env (program.predicate N.normSum).body := by
  obtain ⟨t, hb⟩ := FalconEAlg.normSum (program := program)
  rw [HoldsAt, hb]
  refine holdsWith_equalA_of fun i hi => ?_
  rw [FalconENames.normLhs, exprLen_add, exprLen_add, exprLen_leaf,
    (FalconEAlg.sizes (program := program)).2.2.2.2.2.2] at hi
  obtain rfl : i = 0 := by omega
  change _ = rdA env N.normSumZero 0
  rw [rdA_zero, evalE_normLhs, rd_sq h hy]
  simp only [fun t : Fin 512 => rd_mag1 (x := x) (c := c) (π := π) h t.isLt,
    fun t : Fin 512 => rd_mag2 (x := x) (c := c) (π := π) h t.isLt]
  unfold Ring.Carrier.squares
  push_cast
  simp only [sq]
  ring

omit h in
/-- **A range of one record of domain `A` holds** where each coordinate reads a natural below the
bound. -/
theorem mem_honest {p n : ℕ} {E : Expr} {r : InRealization}
    (hb : (program.predicate p).body = .mem 1 [E] (.range n) r)
    (hk : ∀ i < program.exprLen E, ∃ k < n,
      program.evalE (program.reader env) 1 E i = (k : (interp 1).K)) :
    program.HoldsAt env (program.predicate p).body := by
  rw [HoldsAt, hb]
  intro i hi e he
  rw [List.mem_singleton] at he
  subst he
  obtain ⟨k, hkn, hkv⟩ := hk i hi
  refine ⟨k, hkn, ?_⟩
  unfold evalWith
  rw [FalconACore.domainField1 (program := program)]
  exact hkv

/-- **The budget's expression** reads the honest budget (`Ring.Carrier.budget`). -/
theorem evalE_budget (hy : y.Valid) :
    program.evalE (program.reader env) 1 N.budgetExpr 0 =
      (Ring.Carrier.budget (Native.hIn y) : (interp 1).K) := by
  rw [FalconENames.budgetExpr, evalE_add, evalE_add, evalE_scale_const, evalE_apply_sum,
    evalE_apply_sum, decode_mOne]
  change _ + rdA env N.encodingBudgetOffset 0 = _
  rw [rdA_off]
  simp only [Nat.zero_mul, Nat.zero_add]
  change -1 * ∑ t : Fin 512, rdA env N.magnitudesMag2 t +
    ∑ t : Fin 512, rdA env N.encodingLow2 t + _ = _
  simp only [fun t : Fin 512 => rd_mag2 (x := x) (c := c) (π := π) h t.isLt,
    fun t : Fin 512 => rd_low2 (x := x) (c := c) (π := π) h t.isLt]
  have hb := congrArg (Nat.cast : ℕ → (interp 1).K) (Ring.Carrier.budget_add (Native.hIn_valid hy))
  push_cast [Nat.cast_sum] at hb
  have hsub : ∀ t : Fin 512,
      ((Ring.Carrier.mag2 (Native.hIn y) t - Ring.Carrier.mag2 (Native.hIn y) t % 128 : ℕ) :
        (interp 1).K) = (Ring.Carrier.mag2 (Native.hIn y) t : (interp 1).K) -
          ((Ring.Carrier.mag2 (Native.hIn y) t % 128 : ℕ) : (interp 1).K) :=
    fun t => Nat.cast_sub (Nat.mod_le _ _)
  simp only [hsub, Finset.sum_sub_distrib] at hb
  linear_combination -hb

/-- **The ranges hold on the honest values**: the magnitudes of `s1` below `6145`, of `s2` below
`2048`, the low parts below `128`, the budget below `50177`, the squared norm below
`34034727`. -/
theorem ranges_honest (hy : y.Valid) :
    ∀ q ∈ [(N.magnitudesMag1Range : ℕ), N.magnitudesMag2Range, N.encodingLow2Range,
      N.encodingBudget, N.normBound], program.HoldsAt env (program.predicate q).body := by
  obtain ⟨-, -, -, hzMag1, hzMag2, hzLow2, hzSq⟩ := FalconEAlg.sizes (program := program)
  intro q hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · obtain ⟨r, hb⟩ := FalconEAlg.rMag1 (program := program)
    exact mem_honest hb fun i hi => ⟨_, Nat.lt_succ_of_le (Ring.Carrier.mag1_le i),
      rd_mag1 h (by rwa [exprLen_leaf, hzMag1] at hi)⟩
  · obtain ⟨r, hb⟩ := FalconEAlg.rMag2 (program := program)
    exact mem_honest hb fun i hi => ⟨_, Ring.Carrier.mag2_lt (Native.hIn_valid hy) i,
      rd_mag2 h (by rwa [exprLen_leaf, hzMag2] at hi)⟩
  · obtain ⟨r, hb⟩ := FalconEAlg.rLow2 (program := program)
    exact mem_honest hb fun i hi => ⟨_, Nat.mod_lt _ (by norm_num),
      rd_low2 h (by rwa [exprLen_leaf, hzLow2] at hi)⟩
  · obtain ⟨r, hb⟩ := FalconEAlg.rBudget (program := program)
    refine mem_honest hb fun i hi => ?_
    rw [FalconENames.budgetExpr, exprLen_add, exprLen_add, exprLen_scale, exprLen_apply] at hi
    have hi0 : i = 0 := by
      simp [NamedOp.rows, NamedOp.cols, exprLen_leaf, hzMag2] at hi
      omega
    subst hi0
    exact ⟨_, Nat.lt_succ_of_le Ring.Carrier.budget_le, evalE_budget h hy⟩
  · obtain ⟨r, hb⟩ := FalconEAlg.rNorm (program := program)
    refine mem_honest hb fun i hi => ?_
    rw [exprLen_leaf, hzSq] at hi
    obtain rfl : i = 0 := by omega
    exact ⟨_, Nat.lt_succ_of_le (Ring.Carrier.squares_le (Native.hIn_valid hy)), rd_sq h hy⟩

/-- **`encoding.high2` holds**: `128 ∣ mag2 − mag2 mod 128` on the integer readings. -/
theorem high2_honest (hy : y.Valid) :
    program.HoldsAt env (program.predicate N.encodingHigh2).body := by
  obtain ⟨r, hb⟩ := FalconEAlg.high2 (program := program)
  obtain ⟨-, -, -, hkMag2, hkLow2⟩ := FalconEAlg.privKinds (program := program)
  obtain ⟨-, -, -, -, hzMag2, -⟩ := FalconEAlg.sizes (program := program)
  rw [HoldsAt, hb, holdsWith_mod_iff]
  intro i hi
  rw [exprLen_leaf, hzMag2] at hi
  have hm := Ring.Carrier.mag2_lt (Native.hIn_valid hy) (w := Native.hIn y) i
  rw [evalIntWith_leaf, evalIntWith_leaf,
    intOf_priv hkMag2 (FalconEAlg.fields N.magnitudesMag2 (by simp)) (rd_mag2 h hi)
      (by norm_num [pGold]; omega),
    intOf_priv hkLow2 (FalconEAlg.fields N.encodingLow2 (by simp)) (rd_low2 h hi)
      (by have := Nat.mod_lt (Ring.Carrier.mag2 (Native.hIn y) i) (show 0 < 128 by norm_num)
          norm_num [pGold]; omega)]
  exact ⟨(Ring.Carrier.mag2 (Native.hIn y) i / 128 : ℕ), by
    push_cast; have := Nat.mod_add_div (Ring.Carrier.mag2 (Native.hIn y) i) 128; omega⟩

/-- **`c_A`'s type check holds**: the honest sample bits are bits. -/
theorem cABool_honest : program.HoldsAt env (program.predicate N.crossingCABoolean).body := by
  obtain ⟨_, hcb⟩ := FalconEHonest.caBody (program := program)
  rw [HoldsAt, hcb]
  refine holdsWith_equalA_of fun j hj => ?_
  rw [exprLen_mul, exprLen_leaf, cA_size (program := program)] at hj
  change rdA env N.crossingCA j * rdA env N.crossingCA j = rdA env N.crossingCA j
  rcases rd_cA_bool h hj with h0 | h1
  · rw [h0, mul_zero]
  · rw [h1, mul_one]

end Preds

/-! ## The signature congruence -/

section Signature

variable {L : ℕ} {y : Falcon512.PoP.HonestInput L} {val x : program.Valuation interp}
  {c : ∀ k, (program.layout interp).Ch k} {π : (program.layout interp).Pads}

set_option hygiene false in
local notation "env" => program.srcEnv interp x val c π

variable (h : ∀ v ∈ AValues program, val v = aVal program FH FA y v)
include h

/-- **The integer reading of a sample bit** is the bit. -/
theorem intOf_cA_honest {t : ℕ} (ht : t < 8192) :
    program.intOf (program.reader env) N.crossingCA t =
      ((y.samples ⟨t / 16, by have : falcon512.n = 512 := rfl; omega⟩ / 2 ^ (t % 16) % 2 : ℕ) : ℤ) :=
  intOf_priv (FalconEAlg.privKinds (program := program)).1
    (FalconEAlg.fields (program := program) N.crossingCA (by simp)) (rd_cA h ht)
    ((Nat.mod_lt _ (by norm_num)).trans (by norm_num [pGold]))

/-- **The signature equation's right side on the integers** is the honest sample. -/
theorem evalIntWith_sigRhs_honest (hy : y.Valid) (i : Fin falcon512.n) :
    program.evalIntWith (program.reader env) 1 N.sigRhs i = (y.samples i : ℤ) := by
  have hd1 := FalconACore.domainField1 (program := program)
  rw [FalconENames.sigRhs, evalIntWith_apply, hd1,
    NamedOp.applyInt_batched_fromDigits program (p := pGold) (EField.spec_char (FA := FA))
      (EField.charP (FA := FA)) (fun k hk => toNat1 hk) (by norm_num [pGold]) _ (by norm_num)
      (decode1 (by norm_num [pGold]))
      (fun l hl => by
        have : 2 ^ l ≤ 2 ^ 15 := Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num [pGold]
        omega),
    Nat.div_eq_of_lt (show (i : ℕ) < 512 from i.isLt),
    Nat.mod_eq_of_lt (show (i : ℕ) < 512 from i.isLt)]
  simp only [Nat.zero_mul, Nat.zero_add, evalIntWith_leaf]
  have hi := i.isLt
  have hbit : ∀ l : Fin 16, program.intOf (program.reader env) N.crossingCA (i * 16 + l) =
      ((y.samples i / 2 ^ (l : ℕ) % 2 : ℕ) : ℤ) := fun l => by
    rw [intOf_cA_honest h (by have : falcon512.n = 512 := rfl; omega)]
    have e2 : ((i : ℕ) * 16 + (l : ℕ)) % 16 = l := by omega
    have e3 : ((i : ℕ) * 16 + (l : ℕ)) / 16 = i := by omega
    simp only [e2, e3]
  simp only [hbit]
  have hs := Native.sum_bits_field (K := ℚ) (y.samples i)
  rw [Nat.mod_eq_of_lt (Emulated.samples_lt hy i)] at hs
  exact_mod_cast hs

/-- **The signature equation's left side on the integers**: `s1 + Σ_k negCoef(h)_{i,k} s2_k`,
`h` the key's coefficients (`keyNat`). -/
theorem evalIntWith_sigLhs_honest {i : ℕ} (hi : i < 512) :
    program.evalIntWith (program.reader env) 1 N.sigLhs i =
      ((Native.hIn y).nS1 i : ℤ) + ∑ k : Fin 512,
        Ops.negCoef 512 (fun s => (keyNat x s : ℤ)) i k * ((Native.hIn y).nS2 k : ℤ) := by
  have hd1 := FalconACore.domainField1 (program := program)
  have hfKey := FalconEAlg.fields (program := program) N.keyCoefficients (by simp)
  obtain ⟨hzKey, -⟩ := FalconEAlg.sizes (program := program)
  obtain ⟨-, hkS2, hkS1, -⟩ := FalconEAlg.privKinds (program := program)
  have hz : ∀ s < 512, (interp 1).toNat
      (castElt (program.reader env N.keyCoefficients s) : (interp 1).K) = keyNat x s ∧
        2 * keyNat x s < pGold := by
    intro s _
    have hlt : keyNat x s < 12289 := keyCoeffs_lt _ s
    refine ⟨?_, by norm_num [pGold]; omega⟩
    have hd := toNat_decode_of (FH := FH) (FA := FA) (n := keyNat x s) hfKey
      (hlt.trans (by norm_num [pGold]))
    rw [toNat_castElt hfKey, reader_key]
    exact hd
  have hcoef : ∀ (j k : ℕ), (interp 1).coefInt (Ops.negCoef 512
      (fun s => (castElt (program.reader env N.keyCoefficients s) : (interp 1).K)) j k) =
      Ops.negCoef 512 (fun s => (keyNat x s : ℤ)) j k :=
    fun j k => coefInt_negCoef (FA := FA) 512 hz j k
  rw [FalconENames.sigLhs, evalIntWith_add, evalIntWith_leaf, evalIntWith_apply, hd1,
    NamedOp.applyInt_negacyclicConv _ _ _ _ _ (by rw [hzKey]; norm_num), hzKey,
    Nat.mod_eq_of_lt hi, Nat.div_eq_of_lt hi]
  simp only [Nat.zero_mul, Nat.zero_add, NamedOp.formPoly, hcoef, evalIntWith_leaf]
  rw [intOf_priv hkS1 (FalconEAlg.fields N.signatureS1 (by simp)) (rd_s1 h hi)
    ((Ring.Carrier.nS1_lt i).trans (by norm_num [pGold]))]
  refine congrArg (((Native.hIn y).nS1 i : ℤ) + ·) (Finset.sum_congr rfl fun k _ => ?_)
  rw [intOf_priv hkS2 (FalconEAlg.fields N.s2 (by simp)) (rd_s2 h k.isLt)
    ((Ring.Carrier.nS2_lt k).trans (by norm_num [pGold]))]

/-- **`signature.equation` holds** on the honest values at the key's statement: on the integer
readings `s1 + h · s2 ≡ c (mod q)`, `h` the key's coefficients (`keyNat_of_keyOf`) and `c` the
samples (`EmulatedAlgebraCircuit.Honest.congruent_honest`). -/
theorem sig_honest (hy : y.Valid) (hx : keyOf x = some y.pk) :
    program.HoldsAt env (program.predicate N.signatureEquationSource).body := by
  obtain ⟨real, hb⟩ := FalconEAlg.sig (program := program)
  obtain ⟨-, -, hzS1, -⟩ := FalconEAlg.sizes (program := program)
  rw [HoldsAt, hb, holdsWith_mod_iff]
  intro i hi
  rw [FalconENames.sigLhs, exprLen_add, exprLen_leaf, hzS1] at hi
  rw [evalIntWith_sigLhs_honest h hi]
  rw [show (i : ℕ) = ((⟨i, hi⟩ : Fin falcon512.n) : ℕ) from rfl,
    evalIntWith_sigRhs_honest h hy ⟨i, hi⟩]
  refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12289).1 ?_
  have hsum : ∑ k : Fin 512, Ops.negCoef 512 (fun s => (keyNat x s : ℤ)) i k *
      ((Native.hIn y).nS2 k : ℤ) =
      LatticeCrypto.negacyclicConvCoeff (fun k : Fin 512 => ((keyNat x k : ℕ) : ℤ))
        (fun k : Fin 512 => ((Native.hIn y).nS2 k : ℤ)) ⟨i, hi⟩ :=
    (Finset.sum_congr rfl fun k _ => by
      rw [negCoef_eq_convWeight (keyNat x) ⟨i, hi⟩ k]).trans
      (Emulated.Rows.sum_convWeight_eq_negacyclicConvCoeff (fun t : Fin 512 => keyNat x t) _ ⟨i, hi⟩)
  rw [hsum]
  push_cast
  rw [Emulated.Rows.intCast_negacyclicConvCoeff (fun t : Fin 512 => keyNat x t)
    (fun k : Fin 512 => (Native.hIn y).nS2 k) ⟨i, hi⟩]
  have hc := EmulatedAlgebraCircuit.Honest.congruent_honest (P := falcon512) rfl y.pk.h y.samples
    y.signature ⟨i, hi⟩
  simp only [show ∀ j : Fin 512, keyNat x j = EmulatedAlgebraCircuit.keyCoeffs y.pk.h j from
    keyNat_of_keyOf hx]
  have hs1 : (Native.hIn y).nS1 i = EmulatedAlgebraCircuit.Honest.s₁Coeffs (P := falcon512) y.pk.h
      y.samples y.signature ⟨i, hi⟩ := Native.nS1_hIn hi
  have hs2 : (fun k : Fin 512 => (((Native.hIn y).nS2 k : ℕ) : ZMod 12289)) =
      fun k => ((EmulatedAlgebraCircuit.Honest.s₂Coeffs (P := falcon512) y.signature k : ℕ) :
        ZMod 12289) := funext fun k => by rw [Native.nS2_hIn k.isLt]; rfl
  rw [hs1, hs2]
  change ((y.samples ⟨i, hi⟩ : ℕ) : ZMod 12289) = _ at hc
  rw [hc]
  exact sub_eq_zero.mpr rfl

end Signature

/-! ## The crossing -/

section Crossing

variable [HField FH] [FalconHBase program] [FalconHHonest program] [FalconHSelHonest program]
  [FalconHConsts program FH] [FalconSelField program FH FA]

variable {L : ℕ} {y : Falcon512.PoP.HonestInput L} {val x : program.Valuation interp}
  {c : ∀ k, (program.layout interp).Ch k} {π : (program.layout interp).Pads}

set_option hygiene false in
local notation "env" => program.srcEnv interp x val c π

/-- **The raw view's bit `j mod 16` of sample `j / 16`** (the honest natural of `c_A`). -/
theorem raw_honest (hsel : ∀ v ∈ SelCells program,
      val v = selVal program FH FA y v) {j : ℕ} (hj : j < 8192) :
    program.evalE (program.reader env) 0 (.leaf N.selectRaw) j =
      ((aNat program y N.crossingCA j : ℕ) : (interp 0).K) := by
  have := congrFun (selWord_honest (x := x) (c := c) (π := π) hsel ⟨j / 16, by omega⟩)
    ⟨j % 16, by omega⟩
  simp only [selWord, SelectShape.word, wordAt] at this
  rw [show (j / 16) * 16 + j % 16 = j by omega] at this
  have hsf := selField (program := program)
  revert this
  generalize SelectShape.field program N.selShape = f at hsf ⊢
  subst hsf
  intro this
  refine this.trans ?_
  rw [Native.constBit_eq_cast, aNat_cA_of_lt hj]
  rfl

/-- **`mac.equal` holds at the source environment** on the honest values: the raw view and `c_A`
are the same sample bits. -/
theorem cross_honest (hsel : ∀ v ∈ SelCells program,
      val v = selVal program FH FA y v)
    (h : ∀ v ∈ AValues program, val v = aVal program FH FA y v) :
    program.HoldsAt env (program.predicate N.macEqual).body := by
  obtain ⟨_, _, hmb, hwid⟩ := FalconEHonest.macBody (program := program)
  rw [HoldsAt, hmb]
  have hsz : program.exprLen (.leaf N.selectRaw) = 8192 := by
    rw [exprLen_leaf]; exact (FalconACore.raw_facts (program := program)).2.1
  have hfRaw' : program.valueField N.selectRaw = 0 := FalconEHonest.rawField (program := program)
  have hfRaw : program.valueField N.selectRaw = program.domainField 0 :=
    hfRaw'.trans (FalconHBase.domainField0 (program := program)).symm
  have hfCA' : program.valueField N.crossingCA = 1 :=
    FalconEAlg.fields (program := program) N.crossingCA (by simp)
  have hfCA : program.valueField N.crossingCA = program.domainField 1 :=
    hfCA'.trans (FalconACore.domainField1 (program := program)).symm
  have hbit : ∀ j < 8192, (interp (program.domainField 0)).toNat
      (program.evalWith (program.reader env) 0 (.leaf N.selectRaw) j) =
        aNat program y N.crossingCA j := by
    intro j hj
    have h1 : (interp (program.domainField 0)).toNat
        (program.evalWith (program.reader env) 0 (.leaf N.selectRaw) j) =
        (interp (program.valueField N.selectRaw)).toNat (program.reader env N.selectRaw j) := by
      unfold evalWith
      rw [evalE_leaf]
      exact toNat_castElt_of_eq hfRaw _
    have h2 : (interp 0).toNat (program.evalE (program.reader env) 0 (.leaf N.selectRaw) j) =
        (interp (program.valueField N.selectRaw)).toNat (program.reader env N.selectRaw j) := by
      rw [evalE_leaf]
      exact toNat_castElt_of_eq hfRaw' _
    rw [h1, ← h2, raw_honest hsel hj]
    rcases (show aNat program y N.crossingCA j = 0 ∨ aNat program y N.crossingCA j = 1 by
        have := aNat_cA_lt (program := program) (y := y) j; omega)
      with h0 | h0 <;> rw [h0]
    · rw [Nat.cast_zero]
      exact HField.toNat_zero (FH := FH)
    · rw [Nat.cast_one]
      exact HField.toNat_one (FH := FH)
  have hbitA : ∀ j < 8192, (interp (program.domainField 1)).toNat
      (program.evalWith (program.reader env) 1 (.leaf N.crossingCA) j) =
        aNat program y N.crossingCA j := by
    intro j hj
    have h1 : (interp (program.domainField 1)).toNat
        (program.evalWith (program.reader env) 1 (.leaf N.crossingCA) j) =
        (interp 1).toNat (rdA env N.crossingCA j) := by
      unfold rdA evalWith
      rw [evalE_leaf, evalE_leaf, toNat_castElt_of_eq hfCA, toNat_castElt_of_eq hfCA']
    rw [h1, rdA_aVal h cA_mem (by rw [cA_size (program := program)]; exact hj)]
    exact toNat1 ((aNat_cA_lt (program := program) j).trans (by norm_num [pGold]))
  simp only [HoldsWith]
  rw [hsz]
  refine ⟨fun j hj => ?_, fun _ j hj => ?_⟩
  · rw [hbitA j hj]
    exact lt_of_lt_of_le (aNat_cA_lt (program := program) j)
      ((Nat.pow_le_pow_right (by norm_num) hwid).trans_eq' (by norm_num))
  · rw [hbit j hj, hbitA j hj]

end Crossing

end GordieHowe.Falcon512.Emulated
