-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Honest.Basic
public import GordieHowe.Language.Realizations.ModularMac
public import GordieHoweNative.Language.Honest.Source

@[expose] public section

/-!
# GordieHowe: the honest strategy from the source

The honest late values the realization generates (compiler/mac.h, compiler/mod.h, the LogUp
tables), as functions of the honest committed values, the challenges and the pads:

* **the tag of a MAC** (`GordieHowe.RealizedProgram.tagGen`): `U = Σ_c r_c · chunk_c(X_H)`, the MAC
  of the H operand at the key vector (`MacHHoldsAt`);
* **the accumulators of a grouped `mod_q`** (`GordieHowe.RealizedProgram.accNat`): per group and output coordinate,
  the sum of the integer convolutions of the group's chunks (`chunkTerm`);
* **the quotient digits of a grouped `mod_q`** (`GordieHowe.RealizedProgram.digitNat`): the base-`T` digits of the
  accumulator divided by `q`;
* **the late histogram of a table group** (`GordieHowe.RealizedProgram.histNat`): the histogram of the group's needles,
  for a group without a static histogram.

The completeness certificate names each generated value's generator (`GordieHowe.RealizedProgram.Gens`).
The generators read the source environment (`srcEnv`: the honest committed values with their pad
copies, the challenges, no late value); a late histogram reads the other generated values as late
values (`GordieHowe.RealizedProgram.histEnvOf`).

* The generated values read only their exported reads, when each generator's inputs
  read only listed challenges and pads and no bound value reads a pad copy (`BoundNoCopy`).
* At the honest environment a MAC with a grouped tail satisfies its predicates, where its operands
  are bits.
* The MAC check over a field every tail form performs is `GordieHowe.RealizedProgram.MacFieldCheck`
  (the check over `y`'s field for a hosted MAC, or the check over either field for a MAC no domain
  hosts); the completeness certificate's MAC facts at the generators are in
  `GordieHowe/Language/Completeness/Mac.lean`.

The definitions are in `GordieHoweNative/Language/Honest/Source.lean`
(the compiled library `GordieHoweNative`); this module has their lemmas.
-/

namespace GordieHowe.RealizedProgram

open Export ProofSystem.PhaseLayout IOP
open scoped NNReal

section

variable {ir : RealizedProgram} {I : Interp}

/-! ## The honest values of a modular tail

The honest tag, quotient and carries of a modular tail (`ModularMac.honestQuotientU`,
`ModularMac.honestCarryU`) over the program: the bits of the MAC field's elements are those of
their integer reading (`macUnpack`), the key vector is `macKeyVec`, the operand's bits are the
`0`/`1` reading of `y` padded by zeros (`macOperandBits`), the tag's pad is the committed pad of the
tag (`macTagPad`) and the tag's message is the hosted sum plus that pad (`modularTagMsg`). -/

/-- **The tag's message of a modular tail** in the environment `e`: the hosted sum at the key
vector (`macHostedSum` at `macKeyVec`) plus the tag's pad (`macTagPad`). -/
def modularTagMsg (e : ir.Env I) (dx : ℕ) (x : Expr) (real : MacRealization) :
    (I real.macField).K :=
  ir.macHostedSum (ir.reader e) dx x real (ir.macKeyVec e real) + ir.macTagPad e real

/-- **The quotient's pad read back from the cells** of the modular site `s` in the environment
`e`: coordinate `i` is `(c_i - B_i) / 2` modulo `qbar accMax`, `c_i` the integer reading of cell
`i` and `B_i` bit `i` of the tag's pad. -/
def modularCellPad (e : ir.Env I) (s : ModularSite) :
    Fin s.real.width → Fin (ModularMac.qbar s.tail.accMax) := fun i =>
  ⟨(((I (ir.valueField s.tail.cells)).toNat (ir.reader e s.tail.cells i) -
      ModularMac.bitsU (macUnpack I s.real) (ir.macTagPad e s.real) i) / 2) %
      ModularMac.qbar s.tail.accMax, Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- **The cells give back the quotient's pad** where they are honest (`ModularMac.honestCellsU` at
the pad `ρ`) and every `2 ρ_i + 1` is below the cells' characteristic (from the record check,
`ModularTailOk.two_mul_add_one_lt_char`): the integer reading of a cell is then `B_i + 2 ρ_i`. -/
theorem modularCellPad_eq {primeNodes : ℕ → List String} (hI : I.Lawful ir primeNodes)
    {e : ir.Env I} {s : ModularSite} (hf : ir.valueField s.tail.cells < ir.fields.length)
    {ρ : Fin s.real.width → Fin (ModularMac.qbar s.tail.accMax)}
    (hρ : ∀ i, 2 * (ρ i : ℕ) + 1 < ir.charOf (ir.valueField s.tail.cells))
    (hc : ∀ i : Fin s.real.width, ir.reader e s.tail.cells i =
      ModularMac.honestCellsU (macUnpack I s.real) (ir.macTagPad e s.real) ρ i) :
    ir.modularCellPad e s = ρ := by
  funext i
  apply Fin.ext
  have hcast : ir.reader e s.tail.cells i =
      ((ModularMac.bitsU (macUnpack I s.real) (ir.macTagPad e s.real) i + 2 * (ρ i : ℕ) : ℕ) :
        (I (ir.valueField s.tail.cells)).K) := by
    rw [hc i]
    simp only [ModularMac.honestCellsU, ModularMac.bitsU]
    split <;> push_cast <;> ring
  have hb : ModularMac.bitsU (macUnpack I s.real) (ir.macTagPad e s.real) i ≤ 1 := by
    unfold ModularMac.bitsU; split <;> omega
  have hlt := (ρ i).2
  have hk : ModularMac.bitsU (macUnpack I s.real) (ir.macTagPad e s.real) i + 2 * (ρ i : ℕ) <
      ir.charOf (ir.valueField s.tail.cells) := by
    have := hρ i
    omega
  have hn := hI.toNat_natCast _ hf _ hk
  simp only [modularCellPad, hcast, hn]
  rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ (by norm_num : 0 < 2)]
  exact Nat.mod_eq_of_lt hlt

/-- **The quotient's honest value before its pad** at the modular site `s` in the environment
`e`, coordinate `i`: the half-sum `(u_i + B_i - T_i) / 2` (`ModularMac.halfSumU` at the pad `0`),
`u` the accumulator of the operand's bits at the key vector with the rows' taps, `B` the tag's pad
and `T` the tag's message. -/
def modularQuotientNat (e : ir.Env I) (s : ModularSite) (i : Fin s.real.width) : ℕ :=
  ModularMac.halfSumU s.tail.taps.toFinset (macUnpack I s.real) (a := s.tail.accMax)
    (ir.macKeyVec e s.real) (ir.macOperandBits (ir.reader e) s.dy s.y s.real)
    (ir.macTagPad e s.real) (ir.modularTagMsg e s.dx s.x s.real) 0 i

/-- **The honest carry** of the modular site `s` in the environment `e`, coordinate `i`
(`ModularMac.honestCarryU`, the quotient's pad read from the cells, `modularCellPad`). -/
def modularCarryNat (e : ir.Env I) (s : ModularSite) (i : Fin s.real.width) : ℕ :=
  ModularMac.honestCarryU s.tail.taps.toFinset (macUnpack I s.real) (ir.macKeyVec e s.real)
    (ir.macOperandBits (ir.reader e) s.dy s.y s.real) (ir.macTagPad e s.real)
    (ir.modularTagMsg e s.dx s.x s.real) (ir.modularCellPad e s) i

/-- **A chunk of the H operand is the packing of its coordinates** (`MAC.pack`) in a basis of the
MAC field whose element `i` is the `i`-th power of the field's polynomial generator. -/
theorem macChunkH_eq_pack {rd : ir.Valuation I} {f dx : ℕ} {x : Expr} {w : ℕ}
    (B : _root_.GordieHowe.MACBasis w (I f).K)
    (he : ∀ i : Fin w, B.e i = (I f).decode 2 ^ (i : ℕ))
    (c : ℕ) :
    ir.macChunkH rd f dx x w c = _root_.GordieHowe.MAC.pack B
      (fun i => (castElt (ir.evalPad rd dx x (c * w + i)) : (I f).K)) := by
  simp only [macChunkH, _root_.GordieHowe.MAC.pack, he]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- **The hosted sum reads only its `x` operand.** -/
theorem macHostedSum_congr {rd rd' : ir.Valuation I} {dx : ℕ} {x : Expr} {real : MacRealization}
    (hx : ∀ v ∈ ir.exprNodes x, rd v = rd' v) :
    ir.macHostedSum rd dx x real = ir.macHostedSum rd' dx x real := by
  funext ρ
  simp only [macHostedSum, macChunkH, evalPad, evalWith, evalE_congr hx]

/-- **The honest carries read only the operands, the cells, the key and the tag's pad.** -/
theorem modularCarryNat_congr {e e' : ir.Env I} {s : ModularSite}
    (hx : ∀ w ∈ ir.exprNodes s.x, ir.reader e w = ir.reader e' w)
    (hy : ∀ w ∈ ir.exprNodes s.y, ir.reader e w = ir.reader e' w)
    (hc : ir.reader e s.tail.cells = ir.reader e' s.tail.cells)
    (hk : e.chal s.real.key = e'.chal s.real.key)
    (hp : e.asg.pad s.real.tag = e'.asg.pad s.real.tag) :
    ir.modularCarryNat e s = ir.modularCarryNat e' s := by
  have hkv : ir.macKeyVec e s.real = ir.macKeyVec e' s.real := by
    unfold macKeyVec macKeyCoords
    rw [hk]
  have htp : ir.macTagPad e s.real = ir.macTagPad e' s.real := by simp only [macTagPad, hp]
  have hob : ir.macOperandBits (ir.reader e) s.dy s.y s.real =
      ir.macOperandBits (ir.reader e') s.dy s.y s.real := by
    simp only [macOperandBits, evalPad, evalWith, evalE_congr hy]
  have hsum := macHostedSum_congr (dx := s.dx) (real := s.real) hx
  have hcp : ir.modularCellPad e s = ir.modularCellPad e' s := by
    funext i
    simp only [modularCellPad, hc, htp]
  have htm : ir.modularTagMsg e s.dx s.x s.real = ir.modularTagMsg e' s.dx s.x s.real := by
    simp only [modularTagMsg, hsum, hkv, htp]
  funext i
  unfold modularCarryNat
  rw [hkv, htp, hob, hcp, htm]

/-- **The quotient's honest value reads only the operands, the key and the tag's pad.** -/
theorem modularQuotientNat_congr {e e' : ir.Env I} {s : ModularSite}
    (hx : ∀ w ∈ ir.exprNodes s.x, ir.reader e w = ir.reader e' w)
    (hy : ∀ w ∈ ir.exprNodes s.y, ir.reader e w = ir.reader e' w)
    (hk : e.chal s.real.key = e'.chal s.real.key)
    (hp : e.asg.pad s.real.tag = e'.asg.pad s.real.tag) :
    ir.modularQuotientNat e s = ir.modularQuotientNat e' s := by
  have hkv : ir.macKeyVec e s.real = ir.macKeyVec e' s.real := by
    unfold macKeyVec macKeyCoords
    rw [hk]
  have htp : ir.macTagPad e s.real = ir.macTagPad e' s.real := by simp only [macTagPad, hp]
  have hob : ir.macOperandBits (ir.reader e) s.dy s.y s.real =
      ir.macOperandBits (ir.reader e') s.dy s.y s.real := by
    simp only [macOperandBits, evalPad, evalWith, evalE_congr hy]
  have hsum := macHostedSum_congr (dx := s.dx) (real := s.real) hx
  have htm : ir.modularTagMsg e s.dx s.x s.real = ir.modularTagMsg e' s.dx s.x s.real := by
    simp only [modularTagMsg, hsum, hkv, htp]
  funext i
  unfold modularQuotientNat
  rw [hkv, htp, hob, htm]

variable (ir) in
/-- **The tag's message is the masked MAC** at the modular site `s` in the environment `e` and
the basis `B` of the MAC field: the tag's message (`modularTagMsg`) is the sum over the key
vector's entries of the entry times the packing in `B` of the operand's chunk's bits, plus the
tag's pad. -/
def ModularTagMasked (e : ir.Env I) (s : ModularSite)
    (B : _root_.GordieHowe.MACBasis s.real.width (I s.real.macField).K) : Prop :=
  ir.modularTagMsg e s.dx s.x s.real = ∑ k, ir.macKeyVec e s.real k *
    _root_.GordieHowe.MAC.pack B (fun b =>
      if ir.evalPad (ir.reader e) s.dy s.y (k * s.real.width + b) = 1 then 1 else 0) +
    ir.macTagPad e s.real

/-- **The honest carries are at most `1`** (`ModularMac.honest_ranges`) at a basis `Bs` of the
MAC field with the rows' taps that unpacks as the integer reading (`hU`), the record's `accMax`
the tail's bound (`ha`), and the tag's message the masked MAC of the operand's chunks at the key
vector (`htg`, `ModularTagMasked`). -/
theorem modularCarryNat_le_one {e : ir.Env I} {s : ModularSite} [CharP (I s.real.macField).K 2]
    (Bs : Conv.ConvBasis s.real.width s.tail.taps.toFinset (I s.real.macField).K)
    (hU : ∀ x j, Bs.unpack x j = macUnpack I s.real x j)
    (ha : s.tail.accMax = ModularMac.accMax s.real.width s.real.chunks s.tail.taps.toFinset)
    (htg : ir.ModularTagMasked e s Bs.toMACBasis)
    (i : Fin s.real.width) : ir.modularCarryNat e s i ≤ 1 := by
  unfold modularCarryNat macOperandBits
  rw [ModularMac.honestCarryU_eq hU, (htg : ir.modularTagMsg e s.dx s.x s.real = _)]
  exact (ModularMac.honest_ranges Bs ha _ _ _ _ i).2.2

/-- **The honest cells are the tag's pad's bits plus twice the quotient's pad**
(`ModularMac.honestCellsU`): the pad copy `padCopy tag modularBits` at the pads `π`, where a
range message follows the tag, the tag lies in the MAC field, and `ρ` is that message's pad. -/
theorem padCopyVal_modular_eq_honestCellsU {π : (ir.layout I).Pads} {s : ModularSite}
    (hr : (ir.rangeAfter s.real.tag).isSome) (hf : ir.valueField s.real.tag = s.real.macField)
    {ρ : Fin s.real.width → Fin (ModularMac.qbar s.tail.accMax)}
    (hρ : ∀ i : Fin s.real.width, ir.rangePadAfter I π s.real.tag i = ρ i) (i : Fin s.real.width) :
    ir.padCopyVal I π s.tail.cells s.real.tag .modularBits i =
      ModularMac.honestCellsU (macUnpack I s.real)
        (castElt (ir.padsOf I π s.real.tag 0) : (I s.real.macField).K) ρ i := by
  have key : ∀ {a b : ℕ} (h : a = b) (z : (I a).K), (I b).toNat (castElt z) = (I a).toNat z := by
    intro a b h z; subst h; simp
  have hb : macUnpack I s.real (castElt (ir.padsOf I π s.real.tag 0)) i =
      ((I (ir.valueField s.real.tag)).toNat (ir.padsOf I π s.real.tag 0)).testBit i := by
    simp only [macUnpack, key hf]
  simp only [padCopyVal, hr, beq_self_eq_true, Bool.true_and, ite_true, ModularMac.honestCellsU,
    hρ, Interp.padCopyBit, hb, FieldInterp.ofBool]

/-- **A natural at most `1` is a Boolean** in any ring: `x · x = x`. -/
theorem natCast_mul_self_of_le_one {R : Type*} [Semiring R] {n : ℕ} (h : n ≤ 1) :
    (n : R) * n = n := by
  interval_cases n <;> simp

/-- **The carries' Boolean gate holds at the honest carries** under the hypotheses of
`modularCarryNat_le_one`, in any field `K`. -/
theorem modularCarry_bool {e : ir.Env I} {s : ModularSite} [CharP (I s.real.macField).K 2]
    (Bs : Conv.ConvBasis s.real.width s.tail.taps.toFinset (I s.real.macField).K)
    (hU : ∀ x j, Bs.unpack x j = macUnpack I s.real x j)
    (ha : s.tail.accMax = ModularMac.accMax s.real.width s.real.chunks s.tail.taps.toFinset)
    (htg : ir.ModularTagMasked e s Bs.toMACBasis)
    {K : Type*} [Field K] (i : Fin s.real.width) :
    (ir.modularCarryNat e s i : K) * ir.modularCarryNat e s i = ir.modularCarryNat e s i :=
  natCast_mul_self_of_le_one (modularCarryNat_le_one Bs hU ha htg i)

/-- **The honest relations of a modular tail** in the environment `e` at the modular site `s` and
the quotient's pad `ρ`: the tag is the hosted sum at the key vector (`MacHHoldsAt`; its message is
that plus the tag's pad, `modularTagMsg`); the cells are the tag's pad's bits plus twice `ρ`
(`ModularMac.honestCellsU`); the quotient message is the honest quotient (`honestQuotientU`); the
carries are the honest carries (`honestCarryU`). -/
structure ModularHonestAt (e : ir.Env I) (s : ModularSite)
    (ρ : Fin s.real.width → Fin (ModularMac.qbar s.tail.accMax)) : Prop where
  /-- The tag is the hosted sum at the key vector. -/
  tag : (castElt (ir.reader e s.real.tag 0) : (I s.real.macField).K) =
    ir.macHostedSum (ir.reader e) s.dx s.x s.real (ir.macKeyVec e s.real)
  /-- The cells are the tag's pad's bits plus twice the quotient's pad. -/
  cells : ∀ i : Fin s.real.width, ir.reader e s.tail.cells i =
    ModularMac.honestCellsU (macUnpack I s.real) (ir.macTagPad e s.real) ρ i
  /-- The quotient message is the honest quotient. -/
  quotient : ∀ i : Fin s.real.width, e.ranges s.tail.quotient i =
    (ModularMac.honestQuotientU s.tail.taps.toFinset (macUnpack I s.real)
      (ir.macKeyVec e s.real) (ir.macOperandBits (ir.reader e) s.dy s.y s.real)
      (ir.macTagPad e s.real) (ir.modularTagMsg e s.dx s.x s.real) ρ i : ℕ)
  /-- The carries are the honest carries. -/
  carries : ∀ i : Fin s.real.width, ir.reader e s.tail.carries i =
    ((ModularMac.honestCarryU s.tail.taps.toFinset (macUnpack I s.real)
      (ir.macKeyVec e s.real) (ir.macOperandBits (ir.reader e) s.dy s.y s.real)
      (ir.macTagPad e s.real) (ir.modularTagMsg e s.dx s.x s.real) ρ i : ℕ) :
        (I (ir.valueField s.tail.carries)).K)

/-- **The integer convolution of chunk `c`** at output coordinate `i` of the MAC unit form `u` in
domain `d` (`chunkTerm`, `0` for an empty chunk width). -/
def unitTerm (rd : ir.Valuation I) (d : ℕ) (u : MacUnits) (i c : ℕ) : ℤ :=
  if hw : 0 < u.width then ir.chunkTerm rd d u.weights u.width u.taps u.operand i c hw else 0

/-- **The accumulator of group `fc = (first, count)`** at output coordinate `i`: the sum of the
integer convolutions of its chunks `[first − 1, first − 1 + count)`, as a natural. -/
def groupAcc (rd : ir.Valuation I) (d : ℕ) (u : MacUnits) (fc : ℕ × ℕ) (i : ℕ) : ℕ :=
  (∑ c ∈ Finset.range fc.2, ir.unitTerm rd d u i (fc.1 - 1 + c)).toNat

/-- **Coordinate `n` of the accumulators** of a grouped `mod_q` with units `u` and grouping `G`:
group `n / w`'s accumulator at output coordinate `n % w`. -/
def accNat (rd : ir.Valuation I) (d : ℕ) (u : MacUnits) (G : GroupedMod) (n : ℕ) : ℕ :=
  ir.groupAcc rd d u (G.groups.getD (n / u.width) default) (n % u.width)

/-- **Coordinate `n` of the quotient digits** of a grouped `mod_q` with modulus `q`: digit
`n % k` (base `T`) of accumulator `n / k` divided by `q`. -/
def digitNat (rd : ir.Valuation I) (d q : ℕ) (u : MacUnits) (G : GroupedMod) (n : ℕ) : ℕ :=
  ir.accNat rd d u G (n / G.digitCount) / q / G.base ^ (n % G.digitCount) % G.base

/-- **The accumulator of an ungrouped digit-form `mod_q`** with left side `e` in domain `d`, at
coordinate `i`: the natural of the left side's integer reading. -/
def digitsAccNat (rd : ir.Valuation I) (d : ℕ) (e : Expr) (i : ℕ) : ℕ :=
  (ir.evalIntWith rd d e i).toNat

/-- **Lower digit `j` of an ungrouped digit-form `mod_q`** with modulus `q`, left side `e` and
radix `B`, at coordinate `i`: digit `j` (base `B`) of the accumulator divided by `q`. -/
def lowDigitNat (rd : ir.Valuation I) (d q : ℕ) (e : Expr) (B j i : ℕ) : ℕ :=
  ir.digitsAccNat rd d e i / q / B ^ j % B

/-- **The needles a late histogram counts** in group `g` of table `t`: with a static histogram
beside it, the needles of the members reading late values (the static histogram counts the
others); otherwise all the group's needles. -/
def histNeedles (rd : ir.Valuation I) (f t g : ℕ) : List (I f).K :=
  if (ir.groupOf t g).staticMult.isSome then
    ((ir.members t g).filter ir.memberReadsLate).flatMap (ir.memberVals rd f)
  else ir.groupNeedles rd f t g

/-- **The late histogram of group `g` of table `t`**, entry `j`: the number of the needles it counts
(`histNeedles`) equal to `j`, read by `rd` in the field of the table's challenge. -/
def histNat (rd : ir.Valuation I) (t g j : ℕ) : ℕ :=
  if h : j < ir.tableSize t then
    ((ir.histNeedles rd (ir.chalField (ir.alphaOf t)) t g).count
      ((⟨j, h⟩ : Fin (ir.tableSize t)) : (I (ir.chalField (ir.alphaOf t))).K))
  else 0

/-! ## The generated late values -/

variable (I) in
/-- **The source environment** at the statement `x`, the committed values `val`, the challenges `c`
and the pads `π`: the honest committed assignment (`honestAsg`, its pad copies computed from the
pads), the challenges, no late value. The tags and the accumulators read it. -/
def srcEnv (x val : ir.Valuation I) (c : ∀ k, (ir.layout I).Ch k) (π : (ir.layout I).Pads) :
    ir.Env I where
  stmt := x
  asg := ir.bindAsg (ir.honestAsg I val π)
  chal := ir.chalRead I c
  late := 0

/-- **A late value is a value of the program.** -/
theorem lt_of_isLate {v : ℕ} (h : ir.IsLate v) : v < ir.values.length := by
  by_contra hv
  have h1 := h.1
  revert h1
  rw [value_eq_default (Nat.le_of_not_lt hv)]
  decide

variable (I) in
/-- **The source late values of a valuation** `L`: `L` at the source program's late values below
their sizes, `0` elsewhere. -/
def srcLateOf (L : ir.Valuation I) : ir.Valuation I := fun v i =>
  if ir.IsSourceValue v ∧ ir.IsLate v ∧ i < (ir.value v).size then L v i else 0

variable (I) in
/-- **The source environment with the source program's late values** `L` (`srcLateOf`): the
source environment (`srcEnv`) whose late values are `L` at the source late values. The generators
read it. -/
def srcEnvL (x val L : ir.Valuation I) (c : ∀ k, (ir.layout I).Ch k) (π : (ir.layout I).Pads) :
    ir.Env I :=
  { ir.srcEnv I x val c π with late := ir.srcLateOf I L }

/-- **The source environment with the late values `0` is the source environment.** -/
theorem srcEnvL_zero (x val : ir.Valuation I) (c : ∀ k, (ir.layout I).Ch k) (π : (ir.layout I).Pads) :
    ir.srcEnvL I x val 0 c π = ir.srcEnv I x val c π := by
  have h0 : ir.srcLateOf I 0 = 0 := by
    funext v i
    unfold srcLateOf
    split <;> rfl
  unfold srcEnvL
  rw [h0]
  rfl

/-- **The source environment's tag pad is the tag's pad** (`padsOf`), where the tag's domain is a
domain of the program with a pad cell at coordinate `0`. -/
theorem macTagPad_srcEnvL (x val L : ir.Valuation I) (c : ∀ k, (ir.layout I).Ch k)
    (π : (ir.layout I).Pads) {real : MacRealization}
    (hd : (ir.value real.tag).domain < ir.domains.length)
    (hk : CellKey.pad real.tag 0 ∈ ir.cellKeys (ir.value real.tag).domain) :
    ir.macTagPad (ir.srcEnvL I x val L c π) real = castElt (ir.padsOf I π real.tag 0) := by
  simp only [macTagPad, srcEnvL, srcEnv, bindAsg, honestAsg_pad hd hk]

/-! ## The honest late values -/

variable (ir I) in
/-- **The source program's late values** of honest inputs `Inp`, as functions of the challenges:
in their pad spaces (`mem`), each reading only its exported challenges (`respects`). -/
structure SrcLate (Inp : Type) where
  /-- The late values at an input and the challenges. -/
  late : Inp → (∀ k, (ir.layout I).Ch k) → ir.Valuation I
  /-- The source late values lie in their pad spaces. -/
  mem : ∀ y c (l : ir.Late), ir.IsSourceValue l.1 → ∀ i,
    late y c l.1 i ∈ (I (ir.valueField l.1)).space (ir.value l.1).padSpace
  /-- Each source late value reads only its exported challenges. -/
  respects : ∀ y v, ir.IsSourceValue v → ir.IsLate v → ∀ c c' : (∀ k, (ir.layout I).Ch k),
    (∀ j, Read.chal j ∈ (ir.value v).reads → ir.chalRead I c j = ir.chalRead I c' j) →
      late y c v = late y c' v

/-! ## The MAC's tail at the honest values -/

variable {primeNodes : ℕ → List String} {L : ℕ → ℕ → Option Ivl}

/-- **The target's bits read a bit** `bt` (`reader_targetBits`), on the integers and in the field. -/
theorem reader_targetBits_int (hwf : ir.WellFormed) (hL : I.Lawful ir primeNodes) (e : ir.Env I)
    {tb dy tag : ℕ} (h : ir.targetBitsB tb dy tag = true) (hd : dy < ir.domains.length)
    (h2 : 1 < ir.charOf (ir.domainField dy))
    (htf : ∀ nm args, (ir.value tb).kind = .pub (.opaque nm args) → ∀ xs i,
      I.opaqueFn nm xs i = if ((xs.headD 0) 0).testBit i then 1 else 0) (m : ℕ) :
    ∃ bt : ℕ, bt < 2 ∧ ir.evalIntWith (ir.reader e) dy (.leaf tb) m = bt ∧
      ir.evalWith (ir.reader e) dy (.leaf tb) m = (bt : (I (ir.domainField dy)).K) ∧
      (bt = 1 ↔ ((I (ir.valueField tag)).toNat (e.late tag 0 + e.asg.pad tag 0)).testBit m) := by
  obtain ⟨bt, hbt2, hrd, hiff⟩ := reader_targetBits hwf hL e h hd h2 htf m
  have htb := h
  unfold targetBitsB at htb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htb
  obtain ⟨⟨⟨-, htbf⟩, -⟩, htb⟩ := htb
  refine ⟨bt, hbt2, ?_, by simp only [evalWith, evalE_leaf, hrd, castElt_natCast htbf], hiff⟩
  simp only [evalIntWith, Expr.evalInt]
  rw [intOf_of_ne_constant _ (fun es hes => by rw [hes] at htb; cases htb) _
      (fun x hx => by rw [hx] at htb; cases htb), hrd,
    hL.toNat_natCast _ (htbf ▸ domainField_lt hwf hd) bt (by rw [htbf]; simp only [charOf] at h2; omega)]

/-- **A MAC check over a field's tail holds at the honest values** (compiler/mac.h; the converse of
`crossHolds_or_macBad`): where the tag is the MAC of the chunks of the check's operand at the key
vector (`hT`: `Σ_c r_c · chunk_c(z)`, `macKeyVec`; the chunks of the coordinates of the check's
operand equal to `1`), the
check's blind is the polynomial-basis bits of the tag's pad (`hbl`) and the check's operand's
integer reading is its indicator (`hyint`), each bit of the target (the tag's message) is the parity
of the tail's integer left side: the blind plus the integer convolutions
(`MACRows.unpack_maskedMAC`), so the tail `mod_2` holds. `hM` is a property of the model
(`Interp.MacModel`). -/
theorem tail_holds_of_honest (hwf : ir.WellFormed) (hI : I.Registered ir)
    (hL : I.Lawful ir primeNodes) (hM : I.MacModel ir) (e : ir.Env I) {pid dy : ℕ} {y : Expr}
    {bl : ℕ} {real : MacRealization} (h2 : 2 < ir.charOf (ir.domainField dy))
    (hw0 : 0 < real.width) (hmf : real.macField < ir.fields.length)
    (htag : ir.macTagB real = true) (hbl0 : ir.macBlindCoreB dy bl real = true)
    (hlenY : ir.exprLen y = real.chunks * real.width) {t : ℕ} (ht : t < ir.predicates.length)
    (htB : ir.macTailAtB pid dy y bl real t = true)
    (hT : (castElt (ir.reader e real.tag 0) : (I real.macField).K) =
      ∑ c : Fin real.chunks, ir.macKeyVec e real c *
        ir.macChunkA (ir.reader e) real.macField dy y real.width c)
    (hbk : (ir.value bl).kind = .padCopy real.tag .polynomialBits)
    (hbl : ∀ i < real.width, ir.reader e bl i =
      if ((I (ir.valueField real.tag)).toNat (e.asg.pad real.tag 0)).testBit i then 1 else 0)
    (hdy : dy < ir.domains.length)
    (hyint : ∀ j < ir.exprLen y, ir.evalIntWith (ir.reader e) dy y j =
      if ir.evalWith (ir.reader e) dy y j = 1 then 1 else 0) :
    ir.HoldsWith (ir.reader e) (ir.predicate t).body := by
  have hdF := domainField_lt hwf hdy
  obtain ⟨hpch, hcharF, ⟨h00, h11⟩, -⟩ := modData hwf hI hL hdy h2
  unfold macTagB at htag
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htag
  obtain ⟨⟨⟨htl, htagf⟩, htsz⟩, htk⟩ := htag
  have htagk : (ir.value real.tag).kind = .late := by
    revert htk
    cases (ir.value real.tag).kind <;> simp
  unfold macBlindCoreB at hbl0
  have htB' := htB
  unfold macTailAtB at htB'
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at htB'
  obtain ⟨-, htB'⟩ := htB'
  split at htB'
  · rename_i d b r w nch taps y' tb real' hbt
    simp only [Bool.and_eq_true, beq_iff_eq] at htB'
    obtain ⟨⟨⟨⟨⟨⟨⟨hd, hblq⟩, hw⟩, hnch⟩, hy'⟩, hpow⟩, htb⟩, hcm⟩ := htB'
    have hy'' := Expr.eq_of_beq hy'
    subst d w nch y' hblq
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hbl0
    obtain ⟨⟨hbv, hbf⟩, hbsz⟩ := hbl0
    split at hcm
    · simp only [decide_eq_true_eq] at hcm
      obtain ⟨hMF, htf⟩ := hM.mod t ht _ _ _ _ _ _ _ _ _ hbt
      have hrf : ir.valueField r = real.macField := valueField_of_macWeightsB hpow
      rw [hrf] at hMF
      have := hMF.charTwo
      obtain ⟨B, hunp, heB⟩ := hMF.basis
      have hch2 : ir.charOf real.macField = 2 := by
        have h1 := hI.ringChar _ hmf
        rw [ringChar.eq (I real.macField).K 2, hI.characteristic _ hmf] at h1
        exact h1.symm
      rw [hbt]
      set L : Expr := .add (.leaf b) (.apply (.macConv r real.width real.chunks taps) y) with hLdef
      set rd := ir.reader e with hrd
      set Tval : (I real.macField).K := castElt (e.late real.tag 0 + e.asg.pad real.tag 0)
        with hTv
      set PH : (I real.macField).K := castElt (e.asg.pad real.tag 0) with hPH
      set W : MACRows.Wit (I (ir.domainField dy)).K real.width real.chunks :=
        (0, fun j => ir.evalWith rd dy (.leaf b) j, fun c j => ir.evalWith rd dy y (c * real.width + j))
        with hW
      have hrb : ∀ c : Fin real.chunks, NamedOp.macRb ir rd r real.width c =
          Conv.bitsNat B.toMACBasis (ir.macKeyVec e real c) := by
        intro c
        funext j
        have hpw := reader_macWeights hL e hmf (by rw [hch2]; omega) hpow c
        rw [← hrd] at hpw
        simp only [NamedOp.macRb, Conv.bitsNat, hunp, ← hpw, toNat_castElt_of_eq hrf]
      -- the blind reads the pad's bits
      have hbval : ∀ j : Fin real.width, ir.evalWith rd dy (.leaf b) j =
          if ((I (ir.valueField real.tag)).toNat (e.asg.pad real.tag 0)).testBit j then 1 else 0 := by
        intro j
        simp only [evalWith, evalE_leaf]
        rw [hbl j j.2]
        split_ifs
        · exact castElt_one_of_eq hbf
        · exact castElt_zero
      have hacc : ∀ m : Fin real.width, ir.evalIntWith rd dy L m =
          (MACRows.accumulatorNat taps.toFinset B.toMACBasis (ir.macKeyVec e real) W m : ℤ) := by
        intro m
        have hbm : ir.intOf rd b m = if ir.evalWith rd dy (.leaf b) m = 1 then 1 else 0 := by
          have hbk' := hbk
          have hone : (I (ir.valueField b)).toNat 1 = 1 := by
            simpa using hL.toNat_natCast _ (hbf ▸ hdF) 1 (by rw [hbf]; simp only [charOf] at h2; omega)
          have hzero : (I (ir.valueField b)).toNat 0 = 0 := by
            simpa using hL.toNat_natCast _ (hbf ▸ hdF) 0 (by rw [hbf]; simp only [charOf] at h2; omega)
          rw [intOf_of_ne_constant rd (fun es h => by rw [hbk'] at h; cases h), hbval m,
            hbl m m.2]
          split_ifs <;> simp_all
        have hyc : ∀ c : Fin real.chunks, ∀ j : Fin real.width,
            ir.evalIntWith rd dy y (c * real.width + j) =
              if ir.evalWith rd dy y (c * real.width + j) = 1 then 1 else 0 := fun c j =>
          hyint _ (by
            rw [hlenY]
            have := c.2
            have := j.2
            nlinarith)
        have happ := NamedOp.applyInt_macConv ir hpch
          (fun k hk => hL.toNat_natCast _ hdF k hk) rd (r := r) (nch := real.chunks) (taps := taps)
          hw0 hcm (fun j => ir.evalIntWith rd dy y j) m
        have hev : ir.evalIntWith rd dy L m = ir.intOf rd b m +
            NamedOp.applyInt ir (ir.domainField dy) rd (.macConv r real.width real.chunks taps)
              (fun j => ir.evalIntWith rd dy y j) m := rfl
        rw [hev, happ, hbm]
        simp only [MACRows.accumulatorNat, Nat.cast_add, Nat.cast_sum, Nat.mod_eq_of_lt m.2,
          Nat.div_eq_of_lt m.2, zero_mul, zero_add, Conv.applyConv_eq_mulVec, Matrix.mulVec,
          dotProduct, Nat.cast_mul, hW, MACRows.pmac, MACRows.x, LinearMap.coe_comp,
          Function.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]
        refine congrArg₂ (· + ·) ?_ ?_
        · split_ifs <;> rfl
        · refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hrb c, hyc c j]
          split_ifs <;> simp
      -- the masked MAC of the check's operand in domain `A` is the target
      have hmac : MACRows.maskedMAC B.toMACBasis (ir.macKeyVec e real) W = Tval := by
        have hpad : MAC.pack B.toMACBasis (fun j => if MACRows.pmac W j = 1 then 1 else 0) = PH := by
          conv_rhs => rw [← B.toMACBasis.pack_unpack PH]
          unfold MAC.pack
          refine Finset.sum_congr rfl fun j _ => ?_
          have hu : B.toMACBasis.unpack PH j =
              ((I (ir.valueField real.tag)).toNat (e.asg.pad real.tag 0)).testBit j := by
            rw [hunp, hPH, toNat_castElt_of_eq htagf]
          dsimp only
          rw [show MACRows.pmac W j = ir.evalWith rd dy (.leaf b) j from rfl, hbval j, hu]
          by_cases h : ((I (ir.valueField real.tag)).toNat (e.asg.pad real.tag 0)).testBit j = true
          · rw [if_pos h, if_pos rfl, if_pos h, one_mul]
          · rw [if_neg h, if_neg zero_ne_one, if_neg h, zero_mul]
        have hlate : rd real.tag 0 = e.late real.tag 0 := by rw [hrd, reader_of_late e htagk]
        unfold MACRows.maskedMAC MAC.sharedWitnessMAC
        rw [hpad, hTv, castElt_add, ← hlate, hT, hPH]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        dsimp only
        rw [mul_comm]
        congr 1
        simp only [macChunkA, MAC.pack]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [heB, mul_comm, evalPad_of_lt (by rw [hlenY]; have := c.2; have := i.2; nlinarith)]
        rfl
      have hpar := MACRows.unpack_maskedMAC B (ir.macKeyVec e real) W
      rw [hmac] at hpar
      refine holdsWith_mod_iff.2 ?_
      intro m hm
      have hm' : m < real.width := by
        change m < (ir.value b).size at hm
        rwa [hbsz] at hm
      obtain ⟨bt, hbt2, hint, -, hbtiff⟩ := reader_targetBits_int hwf hL e htb hdy (by omega) htf m
      rw [hint, hacc ⟨m, hm'⟩]
      have hp := congrFun hpar ⟨m, hm'⟩
      rw [hunp, hTv, toNat_castElt_of_eq htagf] at hp
      set A := MACRows.accumulatorNat taps.toFinset B.toMACBasis (ir.macKeyVec e real) W ⟨m, hm'⟩
      have hb' : bt = 1 ↔ A % 2 = 1 := by
        rw [hbtiff, hp, decide_eq_true_iff]
      rcases Nat.mod_two_eq_zero_or_one A with h0 | h1
      · have : bt = 0 := by
          have : bt ≠ 1 := fun h => by rw [hb'.1 h] at h0; exact absurd h0 (by norm_num)
          omega
        subst this
        exact ⟨(A / 2 : ℕ), by push_cast; omega⟩
      · have : bt = 1 := hb'.2 h1
        subst this
        exact ⟨(A / 2 : ℕ), by push_cast; omega⟩
    · simp at hcm
  · cases htB'

/-! ## The grouped tail at the honest values -/

/-- **A constant holding `c` reads `c`** at an environment's reader (`constAll`; the leaf facts'
constants, which every reader of an environment has). -/
theorem evalE_leaf_constAll_reader (hL : I.Lawful ir primeNodes) (e : ir.Env I) {u c n f : ℕ}
    (h : ir.constAll u c n f = true) (hf : f < ir.fields.length) (hc : c < ir.charOf f) {i : ℕ}
    (hi : i < n) : ir.evalE (ir.reader e) f (.leaf u) i = (c : (I f).K) := by
  unfold constAll at h
  split at h
  · rename_i es hk
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at h
    obtain ⟨⟨hn, hall⟩, hvf⟩ := h
    have hes : es.getD i 0 = c := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
      exact hall _ (List.getElem_mem _)
    rw [evalE_leaf, reader_of_constant e hk i, hes, hL.decode_natCast _ (hvf ▸ hf) c (hvf ▸ hc),
      castElt_natCast hvf]
  · cases h

/-- **A group's accumulator row holds at the honest accumulators** (`groupRowB`; the converse of
`groupSum`): where the accumulator `acc[g w + i]` is the cast of the integer sum of the group's
chunks' convolutions (`chunkTerm`) and the operand's readings are the casts of its integer readings
(`hy`), the row `acc[g w + i] + (p − 1) · macConv(r_g)(Y)_i = 0` holds. -/
theorem groupRow_holds (hwf : ir.WellFormed) (hI : I.Registered ir) (hL : I.Lawful ir primeNodes)
    (e : ir.Env I) {d acc g : ℕ} {u : MacUnits} {G : GroupedMod} {fc : ℕ × ℕ} {b : PredBody}
    (hd : d < ir.domains.length) (h2 : 2 < ir.charOf (ir.domainField d)) (hw : 0 < u.width)
    {k : MacKeyForm} {key : ℕ} (hwt : ir.macUnitWeightsB k key u.weights u.chunks = true)
    (hfit : fc.1 - 1 + fc.2 ≤ u.chunks)
    (hrow : ir.groupRowB L d u G acc g fc b = true)
    (hacc : ∀ i < u.width, (castElt (ir.reader e acc (g * u.width + i)) :
      (I (ir.domainField d)).K) = ((∑ c ∈ Finset.range fc.2,
        ir.chunkTerm (ir.reader e) d u.weights u.width u.taps u.operand i (fc.1 - 1 + c) hw : ℤ) :
          (I (ir.domainField d)).K))
    (hy : ∀ j < u.chunks * u.width, ir.evalWith (ir.reader e) d u.operand j =
      ((ir.evalIntWith (ir.reader e) d u.operand j : ℤ) : (I (ir.domainField d)).K)) :
    ir.HoldsWith (ir.reader e) b := by
  obtain ⟨-, hcharF, -, hdec⟩ := modData hwf hI hL hd h2
  have hdF := domainField_lt hwf hd
  unfold groupRowB at hrow
  split at hrow
  · rename_i d' ia acc' c rg w' cnt taps' ys z tgt
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hrow
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd', hacc'⟩, hc⟩, hw'⟩, hcnt⟩, htaps⟩, hia⟩, hsub⟩, hY⟩, hz⟩, -⟩,
      -⟩, -⟩, -⟩ := hrow
    subst d' acc' w' cnt taps'
    split at hY
    · rename_i iy y' hderef
      simp only [Bool.and_eq_true, beq_iff_eq] at hY
      obtain ⟨hy', hiy⟩ := hY
      have hy'' := Expr.eq_of_beq hy'
      subst hy''
      set rd := ir.reader e with hrd
      intro i hi
      change i < ia.size at hi
      rw [IndexMap.size_of_runList hia] at hi
      simp only [evalWith, evalE_add, evalE_scale_const]
      rw [evalE_leaf_constAll_reader hL e hz hdF (by omega) hi]
      have hre : ir.evalE rd (ir.domainField d) (.reindex ia (.leaf acc)) i =
          castElt (rd acc (g * u.width + i)) := by
        change castElt (rd acc (ia.entry i)) = _
        rw [IndexMap.entry_of_runList hia hi]
      rw [hre, hacc i hi, hdec c (by omega), evalE_apply,
        NamedOp.apply_macConv ir rd hw]
      have hc1 : ((c : ℕ) : (I (ir.domainField d)).K) = -1 := by
        have : ((c + 1 : ℕ) : (I (ir.domainField d)).K) = 0 := by
          rw [hc]
          exact CharP.cast_eq_zero _ _
        push_cast at this
        linear_combination this
      have hconv : ∑ c' : Fin fc.2, ∑ j : Fin u.width,
          (Conv.matrix u.taps.toFinset (NamedOp.macRb ir rd rg u.width c')
            ⟨i % u.width, Nat.mod_lt _ hw⟩ j : (I (ir.domainField d)).K) *
            ir.evalE rd (ir.domainField d) ys (i / u.width * (fc.2 * u.width) + (c' * u.width + j)) =
          ((∑ c ∈ Finset.range fc.2, ir.chunkTerm rd d u.weights u.width u.taps u.operand i
            (fc.1 - 1 + c) hw : ℤ) : (I (ir.domainField d)).K) := by
        rw [← Fin.sum_univ_eq_sum_range]
        push_cast
        refine Finset.sum_congr rfl fun c' _ => ?_
        simp only [chunkTerm]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        have hlt : (c' : ℕ) * u.width + j < fc.2 * u.width := by
          have := c'.2
          have := j.2
          nlinarith
        rw [Nat.div_eq_of_lt hi, zero_mul, zero_add,
          macRb_subWeights hL e hwt hsub c'.2 (by omega),
          ← evalE_deref hwf.refsOrdered rd _ ys, hderef]
        change _ * ir.evalE rd _ _ (iy.entry _) = _
        rw [IndexMap.entry_of_runList hiy hlt]
        have hidx : (fc.1 - 1) * u.width + ((c' : ℕ) * u.width + j) =
            (fc.1 - 1 + c') * u.width + j := by ring
        have hlt' : (fc.1 - 1 + c') * u.width + j < u.chunks * u.width := by
          have := c'.2
          have := j.2
          have h3 : fc.1 - 1 + (c' : ℕ) + 1 ≤ u.chunks := by omega
          nlinarith
        rw [hidx, show ir.evalE rd (ir.domainField d) u.operand ((fc.1 - 1 + c') * u.width + j) =
          ir.evalWith rd d u.operand _ from rfl, hy _ hlt']
      rw [hconv, hc1]
      ring
    · cases hY
  · cases hrow

/-- **A number below `T^k` is its `k` base-`T` digits**: `Σ_{l<k} T^l · (n / T^l mod T) = n mod T^k`. -/
theorem sum_digits_eq_mod (T : ℕ) : ∀ (k n : ℕ),
    ∑ l ∈ Finset.range k, T ^ l * (n / T ^ l % T) = n % T ^ k
  | 0, n => by simp [Nat.mod_one]
  | k + 1, n => by
    rw [Finset.sum_range_succ, sum_digits_eq_mod T k n, Nat.mod_pow_succ]

/-- **The residues at the honest accumulators and digits** (`residuesB`): where the accumulator
`acc[j]` is the natural `A j` and the digits are the base-`T` digits of `A j / q` (`hgq`), which
fit in `k` digits (`hfit`), the residue `acc[j] − q · Σ_l T^l gq[j k + l]` is `A j mod q`. -/
theorem residue_honest (hwf : ir.WellFormed) (hI : I.Registered ir) (hL : I.Lawful ir primeNodes)
    (rd : ir.Valuation I) {d q acc : ℕ} {u : MacUnits} {G : GroupedMod}
    (hd : d < ir.domains.length) (h2 : 2 < ir.charOf (ir.domainField d)) (hq : 0 < q)
    (hres : ir.residuesB d q u G acc = true) (A : ℕ → ℕ) {j : ℕ}
    (hj : j < G.groups.length * u.width)
    (hacc : (castElt (rd acc j) : (I (ir.domainField d)).K) = (A j : (I (ir.domainField d)).K))
    (hgq : ∀ gq, G.groupDigits = .leaf gq → ∀ l < G.digitCount,
      (castElt (rd gq (j * G.digitCount + l)) : (I (ir.domainField d)).K) =
        ((A j / q / G.base ^ l % G.base : ℕ) : (I (ir.domainField d)).K))
    (hfit : A j / q < G.base ^ G.digitCount) :
    ir.evalWith rd d G.residues j = ((A j % q : ℕ) : (I (ir.domainField d)).K) := by
  obtain ⟨-, hcharF, -, hdec⟩ := modData hwf hI hL hd h2
  unfold residuesB at hres
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hres
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, hres⟩ := hres
  split at hres
  · rename_i acc' c bb k T gq' gq hR hgd
    simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hres
    obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hacc', hgq'⟩, hc⟩, hbb⟩, hk⟩, hT⟩, hTp⟩, -⟩, -⟩, -⟩ := hres
    subst acc' gq' bb k T
    simp only [evalWith]
    rw [← evalE_deref hwf.refsOrdered, hR]
    change castElt (rd acc j) + (I (ir.domainField d)).decode c *
      NamedOp.apply ir (ir.domainField d) rd (.batched (G.groups.length * u.width)
        (.fromDigits G.digitCount G.base)) (ir.evalE rd (ir.domainField d) (.leaf gq)) j = _
    rw [NamedOp.apply_batched_fromDigits ir rd _ hj, hdec c (by omega), hdec G.base hTp, hacc]
    have hcq : ((c : ℕ) : (I (ir.domainField d)).K) = -(q : (I (ir.domainField d)).K) := by
      have : ((c + q : ℕ) : (I (ir.domainField d)).K) = 0 := by
        rw [hc]
        exact CharP.cast_eq_zero _ _
      push_cast at this
      linear_combination this
    have hsum : ∑ l : Fin G.digitCount, (G.base : (I (ir.domainField d)).K) ^ (l : ℕ) *
        ir.evalE rd (ir.domainField d) (.leaf gq) (j * G.digitCount + l) =
        ((A j / q : ℕ) : (I (ir.domainField d)).K) := by
      have hd' : ∀ l : Fin G.digitCount, (G.base : (I (ir.domainField d)).K) ^ (l : ℕ) *
          ir.evalE rd (ir.domainField d) (.leaf gq) (j * G.digitCount + l) =
          ((G.base ^ (l : ℕ) * (A j / q / G.base ^ (l : ℕ) % G.base) : ℕ) :
            (I (ir.domainField d)).K) := by
        intro l
        rw [evalE_leaf, hgq gq hgd l l.2]
        push_cast
        ring
      rw [Finset.sum_congr rfl fun l _ => hd' l, ← Nat.cast_sum, Fin.sum_univ_eq_sum_range
        (fun l => G.base ^ l * (A j / q / G.base ^ l % G.base)), sum_digits_eq_mod,
        Nat.mod_eq_of_lt hfit]
    rw [hsum, hcq]
    have hdm : ((A j : ℕ) : (I (ir.domainField d)).K) =
        ((A j % q : ℕ) : (I (ir.domainField d)).K) + q * ((A j / q : ℕ) : (I (ir.domainField d)).K) := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.mod_add_div]
    rw [hdm]
    ring
  · cases hres

/-- **The final quotient at the honest values** (`finalQuotB`): where the residues are naturals
`ρ g` (`hρ`), the blind and the right side read as the casts of their integer readings, and the
final sum `b + Σ_g ρ_g` is congruent to the right side modulo `q` and at least it (`hcong`,
`hle`), the final quotient `a · (b + Σ_g r_g) + c · e'` is the cast of `(b + Σ_g ρ_g − e') / q`. -/
theorem finalQuot_honest (hwf : ir.WellFormed) (hI : I.Registered ir)
    (hL : I.Lawful ir primeNodes) (rd : ir.Valuation I) {d q : ℕ} {E' : Expr} {u : MacUnits}
    {G : GroupedMod} {real : ModRealization} (hd : d < ir.domains.length)
    (h2 : 2 < ir.charOf (ir.domainField d)) (hfin : ir.finalQuotB d q E' u G real = true)
    {i : ℕ} (hiw : i < u.width) (ρ : ℕ → ℕ)
    (hρ : ∀ g < G.groups.length, ir.evalWith rd d G.residues (g * u.width + i) =
      ((ρ g : ℕ) : (I (ir.domainField d)).K))
    (bI eI : ℤ) (hb : (castElt (rd u.blind i) : (I (ir.domainField d)).K) = (bI : _))
    (he : ir.evalWith rd d E' i = (eI : (I (ir.domainField d)).K))
    (hcong : (q : ℤ) ∣ bI + ∑ g ∈ Finset.range G.groups.length, (ρ g : ℤ) - eI) :
    ir.evalWith rd d real.quotExpr i =
      (((bI + ∑ g ∈ Finset.range G.groups.length, (ρ g : ℤ) - eI) / q : ℤ) :
        (I (ir.domainField d)).K) := by
  obtain ⟨-, hcharF, -, hdec⟩ := modData hwf hI hL hd h2
  unfold finalQuotB at hfin
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hfin
  obtain ⟨-, hfin⟩ := hfin
  split at hfin
  · rename_i F cq e₂ hQe
    split at hfin
    · rename_i a hca
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfin
      obtain ⟨⟨⟨⟨⟨hFs, he₂⟩, ha⟩, hcq⟩, hqa⟩, hqc⟩ := hfin
      have hQf : ir.evalWith rd d real.quotExpr i =
          (a : (I (ir.domainField d)).K) * (castElt (rd u.blind i) +
            ∑ g ∈ Finset.range G.groups.length, (ρ g : (I (ir.domainField d)).K)) +
            (cq : (I (ir.domainField d)).K) * ir.evalWith rd d E' i := by
        simp only [evalWith]
        rw [← evalE_deref hwf.refsOrdered, hQe, evalE_add, evalE_scale_const,
          evalE_finSum rd _ hiw _ F hFs, Expr.eq_of_beq he₂, hdec a ha, hdec cq hcq]
        congr 3
        refine Finset.sum_congr rfl fun g hg => ?_
        exact hρ g (Finset.mem_range.1 hg)
      have hqa' : (q : (I (ir.domainField d)).K) * a = 1 := by
        rw [← Nat.cast_mul, CharP.cast_eq_mod (I (ir.domainField d)).K
          (ir.charOf (ir.domainField d)), hqa, Nat.cast_one]
      have hqc' : (q : (I (ir.domainField d)).K) * cq + 1 = 0 := by
        rw [← Nat.cast_mul, ← Nat.cast_one, ← Nat.cast_add,
          CharP.cast_eq_mod (I (ir.domainField d)).K (ir.charOf (ir.domainField d)), hqc,
          Nat.cast_zero]
      obtain ⟨Qz, hQz⟩ := hcong
      rw [hQz, Int.mul_ediv_cancel_left _ (by
        intro h0
        have : q = 0 := by exact_mod_cast h0
        subst this
        simp at hqa)]
      rw [hQf, hb, he]
      have hcast : (bI : (I (ir.domainField d)).K) + ∑ g ∈ Finset.range G.groups.length,
          (ρ g : (I (ir.domainField d)).K) - eI = q * Qz := by
        have := congrArg (fun z : ℤ => (z : (I (ir.domainField d)).K)) hQz
        push_cast at this
        exact this
      linear_combination (a : (I (ir.domainField d)).K) * hcast +
        ((Qz : (I (ir.domainField d)).K) - (eI : (I (ir.domainField d)).K) * cq) * hqa' +
        (eI : (I (ir.domainField d)).K) * a * hqc'
    · cases hfin
  · cases hfin

/-! ## The honest environment and the source environment -/

/-- **Readings agree where the late values read agree**: two environments with the same statement,
committed assignment and challenges read a value alike when they agree on the late values and the
range messages it reads (`read_congr`). -/
theorem reader_eq_of_late {e e' : ir.Env I} (hs : e.stmt = e'.stmt) (ha : e.asg = e'.asg)
    (hc : e.chal = e'.chal) {v : ℕ}
    (hm : ∀ m, Read.range m ∈ ir.nodeReads ir.fuel v → e.ranges m = e'.ranges m)
    (hl : ∀ u, Read.late u ∈ ir.nodeReads ir.fuel v → e.late u = e'.late u) :
    ir.reader e v = ir.reader e' v :=
  read_congr _ v (.of_fields hs ha (fun c _ => congrFun hc c) hl hm)

/-- **The honest environment reads `0` off the late values' coordinates.** -/
theorem honestEnv_late_zero {x val : ir.Valuation I}
    {late : (∀ k, (ir.layout I).Ch k) → (ir.layout I).Pads → ∀ l, (ir.layout I).Mask l}
    {c : ∀ k, (ir.layout I).Ch k} {π : (ir.layout I).Pads} {u i : ℕ}
    (h : ¬ (u < ir.values.length ∧ ir.IsLate u ∧ i < (ir.value u).size)) :
    (ir.honestEnv I x val late c π).late u i = 0 := by
  simp only [honestEnv, layoutEnv]
  rw [if_neg h]

/-- **No late value of the program and no range message is read**, in the sense the honest and
source environments agree: every late read of `v` names no late value of the program, and `v`
reads no range message (the honest environment carries the honest run's range messages, the source
environment none). -/
structure NoLateRead (v : ℕ) : Prop where
  /-- No late read names a late value of the program. -/
  late : ∀ u, Read.late u ∈ ir.nodeReads ir.fuel v → ¬ (u < ir.values.length ∧ ir.IsLate u)
  /-- No range message is read. -/
  range : ∀ m, Read.range m ∉ ir.nodeReads ir.fuel v

variable (ir) in
/-- **Value `w` reads no generated late value**: every late value of the program it reads is a
source value, and it reads no range message (a range message is generated). -/
structure NoGenRead (w : ℕ) : Prop where
  /-- Every late value of the program read is a source value. -/
  late : ∀ u, Read.late u ∈ ir.nodeReads ir.fuel w → u < ir.values.length → ir.IsLate u →
    ir.IsSourceValue u
  /-- No range message is read. -/
  range : ∀ m, Read.range m ∉ ir.nodeReads ir.fuel w

/-- **A value reading no late value of the program reads no generated late value.** -/
theorem NoLateRead.noGen {v : ℕ} (h : ir.NoLateRead v) : ir.NoGenRead v :=
  ⟨fun u hu hlt hl => absurd ⟨hlt, hl⟩ (h.late u hu), h.range⟩

/-- **The integer convolutions read only the weights and the operand.** -/
theorem unitTerm_congr {rd rd' : ir.Valuation I} {d : ℕ} {u : MacUnits}
    (hr : rd u.weights = rd' u.weights) (hy : ∀ v ∈ ir.exprNodes u.operand, rd v = rd' v)
    (i c : ℕ) : ir.unitTerm rd d u i c = ir.unitTerm rd' d u i c := by
  unfold unitTerm
  split
  · have hrb : NamedOp.macRb ir rd u.weights u.width = NamedOp.macRb ir rd' u.weights u.width := by
      funext c j
      unfold NamedOp.macRb
      rw [hr]
    simp only [chunkTerm, hrb, evalIntWith_congr hy]
  · rfl

/-- **The accumulators read only the weights and the operand.** -/
theorem accNat_congr {rd rd' : ir.Valuation I} {d : ℕ} {u : MacUnits} {G : GroupedMod}
    (hr : rd u.weights = rd' u.weights) (hy : ∀ v ∈ ir.exprNodes u.operand, rd v = rd' v)
    (n : ℕ) : ir.accNat rd d u G n = ir.accNat rd' d u G n := by
  simp only [accNat, groupAcc, unitTerm_congr hr hy]

/-- **The quotient digits read only the weights and the operand.** -/
theorem digitNat_congr {rd rd' : ir.Valuation I} {d q : ℕ} {u : MacUnits} {G : GroupedMod}
    (hr : rd u.weights = rd' u.weights) (hy : ∀ v ∈ ir.exprNodes u.operand, rd v = rd' v)
    (n : ℕ) : ir.digitNat rd d q u G n = ir.digitNat rd' d q u G n := by
  simp only [digitNat, accNat_congr hr hy]

/-- **The tag reads only its `x` operand.** -/
theorem tagGen_congr {rd rd' : ir.Valuation I} {dx : ℕ} {x : Expr} {real : MacRealization}
    (hx : ∀ v ∈ ir.exprNodes x, rd v = rd' v) (p : TailRealization)
    (ρ : Fin real.chunks → (I real.macField).K) :
    ir.tagGen rd dx x real p ρ = ir.tagGen rd' dx x real p ρ := by
  cases p
  · simp only [tagGen, macHostedSum, macChunkH, evalPad, evalWith, evalE_congr hx]
  · simp only [tagGen, macChunkA, evalPad, evalWith, evalE_congr hx]
    rfl
  · simp only [tagGen, macHostedSum, macChunkH, evalPad, evalWith, evalE_congr hx]

/-- **A late value node has kind `late`.** -/
theorem kind_of_isLate {v : ℕ} (h : ir.IsLate v) : (ir.value v).kind = .late := by
  have h1 := h.1
  revert h1
  cases (ir.value v).kind <;> simp [Kind.isLate]

/-! ## A MAC with a grouped tail -/

variable (ir primeNodes) in
/-- **A MAC check over a field, checked by one tail** (compiler/mac.h), at domain `sd`, operand `sz`
and blind `sb`: where `x`'s domain hosts the MAC (`MacHostedCore`), the
check over `y`'s field with the
blind `blind` (`macBlindCoreB`); where no domain hosts it (`MacTwoCore`, the other operand's
domain of characteristic above `1`; `mac_odd`: one tail per field, each a
`mod_2` in a domain of odd characteristic, `MacOddFieldOk`), the check over `x`'s field with the
blind `blindX` or the check over `y`'s field with the blind `blind`, at the values' intervals of
the structure records `S` (`srcLeafIvl`). A
hosted MAC's check reads `y` padded by zeros to `chunks · width` coordinates (`zeroPadB`). -/
def MacFieldCheck (S : Structure) (pid dx : ℕ) (x : Expr) (dy : ℕ) (y : Expr) (k : CrossKind)
    (real : MacRealization) (sd : ℕ) (sz : Expr) (sb : ℕ) : Prop :=
  (∃ p : HostedTail, ir.MacHostedCore pid ⟨dx, x, dy, y, k, .mac real⟩ p ∧ sd = dy ∧
      ir.zeroPadB (ir.domainField dy) (real.chunks * real.width) sz y = true ∧
      p.blind = sb ∧ ir.macBlindCoreB dy sb real = true) ∨
    (∃ p : TwoTail, p.blindX = sb ∧
      ir.MacTwoCore pid ⟨dx, x, dy, y, k, .mac real⟩ p ∧ 1 < ir.charOf (ir.domainField dy) ∧
        ir.MacOddFieldOk (ir.srcLeafIvl primeNodes S) pid dx x sb real ∧ sd = dx ∧ sz = x) ∨
    ∃ p : TwoTail, p.blind = sb ∧
      ir.MacTwoCore pid ⟨dx, x, dy, y, k, .mac real⟩ p ∧ 1 < ir.charOf (ir.domainField dx) ∧
        ir.MacOddFieldOk (ir.srcLeafIvl primeNodes S) pid dy y sb real ∧ sd = dy ∧ sz = y

/-- `hPred_holds_of_macHHolds` at a MAC-realized cross predicate. -/
private theorem hPred_holds_of_macHHolds_mac (ho : ir.RefsOrdered) (hI : I.Registered ir)
    (hL : I.Lawful ir primeNodes) (e : ir.Env I) {pid : ℕ} {c : CrossPred} {p : ℕ}
    (hp : ir.macHPredB pid c p = true) (hfx : ir.domainField c.dx = c.mac.macField)
    (hmf : c.mac.macField < ir.fields.length) (htag : ir.macTagB c.mac = true)
    (hpow2 : ∀ j < c.mac.width,
      (I c.mac.macField).decode (2 ^ j) = (I c.mac.macField).decode 2 ^ j)
    (htag1 : (ir.value c.mac.tag).size = 1)
    (hH : ir.MacHHoldsAt (ir.reader e) c (ir.macKeyVec e c.mac))
    (hc : c.real = .mac c.mac) :
    ir.HoldsWith (ir.reader e) (ir.predicate p).body := by
  rcases c with ⟨dx, x, dy, y, k, real | lr⟩
  swap
  · cases hc
  dsimp only [CrossPred.mac_mk_mac] at hfx hmf htag hpow2 htag1 hp hH ⊢
  unfold macHPredB at hp
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp
  obtain ⟨⟨⟨hpl, -⟩, hch2⟩, hp⟩ := hp
  replace hch2 : ir.charOf real.macField = 2 := hch2
  split at hp
  · rename_i d u n r w x' G z tgt hb
    simp only [Bool.and_eq_true, beq_iff_eq] at hp
    obtain ⟨⟨⟨⟨⟨⟨⟨hd, rfl⟩, rfl⟩, rfl⟩, hx⟩, hpow⟩, hgv⟩, hz⟩ := hp
    rw [hd] at hb
    rw [hb]
    have hpx := padsTo_of_zeroPadB ho hI hL (fun _ _ hk i => reader_of_constant e hk i) (hfx ▸ hmf)
      (by rw [hfx, hch2]; omega) hx
    have hH' : (castElt (ir.reader e real.tag 0) : (I real.macField).K) =
        ∑ c : Fin real.chunks, ir.macKeyVec e real c *
          ir.macChunkH (ir.reader e) real.macField dx x' real.width c := by
      have h0 := hH
      unfold MacHHoldsAt macHostedSum at h0
      simp only [← macChunkH_of_padsTo hpx] at h0
      exact h0
    unfold macTagB at htag
    simp only [Bool.and_eq_true, decide_eq_true_eq] at htag
    obtain ⟨⟨⟨-, htagf⟩, htsz⟩, -⟩ := htag
    have : CharP (I real.macField).K 2 := by
      have := charP_field hI hmf
      simp only [charOf] at hch2
      rwa [hch2] at this
    intro i hi
    have hi0 : i = 0 := by
      have hi' : i < (ir.value real.tag).size := by simpa [exprLen, Expr.len] using hi
      omega
    subst hi0
    apply (castElt_inj_of_eq hfx).1
    simp only [evalWith, castElt_evalE hfx]
    have hz0 : ir.evalE (ir.reader e) real.macField (.leaf z) 0 = 0 := by
      have := evalE_leaf_constAll_reader hL e hz hmf (by rw [hch2]; omega) Nat.zero_lt_one
      simpa using this
    have hap : ∀ (op : NamedOp) (E : Expr) (i : ℕ), ir.evalE (ir.reader e) real.macField (.apply op E) i =
        NamedOp.apply ir real.macField (ir.reader e) op (ir.evalE (ir.reader e) real.macField E) i :=
      fun _ _ _ => rfl
    have hmul : ∀ (E E' : Expr) (i : ℕ), ir.evalE (ir.reader e) real.macField (.mul E E') i =
        ir.evalE (ir.reader e) real.macField E i * ir.evalE (ir.reader e) real.macField E' i :=
      fun _ _ _ => rfl
    have hre : ∀ (m : IndexMap) (E : Expr) (i : ℕ),
        ir.evalE (ir.reader e) real.macField (.reindex m E) i =
          ir.evalE (ir.reader e) real.macField E (m.entry i) := fun _ _ _ => rfl
    rw [hz0]
    simp only [evalE_add, hap, hmul, hre, evalE_leaf, NamedOp.apply_sum, zero_mul, zero_add]
    have hsum : (∑ c : Fin real.chunks, (castElt (ir.reader e r c) : (I real.macField).K) *
        ∑ t : Fin real.width, ir.evalE (ir.reader e) real.macField x' (c * real.width + t) *
          ir.evalE (ir.reader e) real.macField G (c * real.width + t)) =
        ∑ c : Fin real.chunks, ir.macKeyVec e real c *
          ir.macChunkH (ir.reader e) real.macField dx x' real.width c := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [reader_macWeights hL e hmf (by omega) hpow c]
      congr 1
      simp only [macChunkH]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [evalPad_of_lt (by rw [hpx.1]; have := c.2; have := t.2; nlinarith)]
      rw [evalE_genView e hgv c.2 t.2, hpow2 t t.2, evalWith, castElt_evalE hfx, mul_comm]
    rw [hsum, ← hH']
    exact CharTwo.add_self_eq_zero _
  · cases hp

/-- **The H predicate holds at an honest tag** (`macHPredB`; the converse of `macHHolds_of_pred`):
in characteristic `2`, where the tag is `Σ_c r_c · chunk_c(X_H)` at the key vector (`MacHHoldsAt`,
`macKeyVec`), the predicate `U + Σ_c r_c · Σ_i X_H[c w + i] · g_i = 0` holds, with `r_c` the
weights the predicate reads (`reader_macWeights`) and the
constants `g_i` decoding to the generator's powers (`hpow2`). -/
theorem hPred_holds_of_macHHolds (ho : ir.RefsOrdered) (hI : I.Registered ir)
    (hL : I.Lawful ir primeNodes) (e : ir.Env I) {pid : ℕ} {c : CrossPred} {p : ℕ}
    (hp : ir.macHPredB pid c p = true) (hfx : ir.domainField c.dx = c.mac.macField)
    (hmf : c.mac.macField < ir.fields.length) (htag : ir.macTagB c.mac = true)
    (hpow2 : ∀ j < c.mac.width,
      (I c.mac.macField).decode (2 ^ j) = (I c.mac.macField).decode 2 ^ j)
    (htag1 : (ir.value c.mac.tag).size = 1)
    (hH : ir.MacHHoldsAt (ir.reader e) c (ir.macKeyVec e c.mac)) :
    ir.HoldsWith (ir.reader e) (ir.predicate p).body := by
  rcases c with ⟨dx, x, dy, y, k, real | lr⟩
  · exact hPred_holds_of_macHHolds_mac ho hI hL e hp hfx hmf htag hpow2 htag1 hH rfl
  -- a link reads the default MAC realization, as the cross predicate realized by it
  · exact hPred_holds_of_macHHolds_mac (c := ⟨dx, x, dy, y, k, .mac default⟩) ho hI hL e hp hfx hmf
      htag hpow2 htag1 hH rfl

/-- **A chunk's integer convolution on bits lies in `[0, convMax]`**: its entries are naturals with
row sums at most `convMax` (`Conv.matrix_rowSum_le_convMax`) and the operand's integer readings are
bits (`hy`). -/
theorem chunkTerm_mem (rd : ir.Valuation I) {d r w : ℕ} {taps : List ℕ} {y : Expr} (hw : 0 < w)
    (i c : ℕ) (hy : ∀ j : Fin w, ir.evalIntWith rd d y (c * w + j) = 0 ∨
      ir.evalIntWith rd d y (c * w + j) = 1) :
    0 ≤ ir.chunkTerm rd d r w taps y i c hw ∧
      ir.chunkTerm rd d r w taps y i c hw ≤ Conv.convMax w taps.toFinset := by
  have hrow := Conv.matrix_rowSum_le_convMax taps.toFinset
    (NamedOp.macRb_le_one ir rd r w c) ⟨i % w, Nat.mod_lt _ hw⟩
  unfold chunkTerm
  constructor
  · refine Finset.sum_nonneg fun j _ => ?_
    rcases hy j with h | h <;> rw [h] <;> positivity
  · calc ∑ j : Fin w, (Conv.matrix taps.toFinset (NamedOp.macRb ir rd r w c)
          ⟨i % w, Nat.mod_lt _ hw⟩ j : ℤ) * ir.evalIntWith rd d y (c * w + j)
        ≤ ∑ j : Fin w, (Conv.matrix taps.toFinset (NamedOp.macRb ir rd r w c)
          ⟨i % w, Nat.mod_lt _ hw⟩ j : ℤ) :=
          Finset.sum_le_sum fun j _ => by
            rcases hy j with h | h <;> rw [h] <;> simp
      _ ≤ _ := by exact_mod_cast hrow

/-- **A group's accumulator on bits** is the natural of its integer sum, at most
`count · convMax`. -/
theorem groupAcc_eq (rd : ir.Valuation I) {d : ℕ} {u : MacUnits} (hw : 0 < u.width) (fc : ℕ × ℕ)
    (i : ℕ) (hy : ∀ c < fc.2, ∀ j : Fin u.width,
      ir.evalIntWith rd d u.operand ((fc.1 - 1 + c) * u.width + j) = 0 ∨
        ir.evalIntWith rd d u.operand ((fc.1 - 1 + c) * u.width + j) = 1) :
    ((ir.groupAcc rd d u fc i : ℕ) : ℤ) = ∑ c ∈ Finset.range fc.2,
        ir.chunkTerm rd d u.weights u.width u.taps u.operand i (fc.1 - 1 + c) hw ∧
      ir.groupAcc rd d u fc i ≤ fc.2 * Conv.convMax u.width u.taps.toFinset := by
  have hmem := fun c (hc : c ∈ Finset.range fc.2) =>
    chunkTerm_mem rd (r := u.weights) (taps := u.taps) hw i (fc.1 - 1 + c)
      (hy c (Finset.mem_range.1 hc))
  have hsum : ∑ c ∈ Finset.range fc.2, ir.unitTerm rd d u i (fc.1 - 1 + c) =
      ∑ c ∈ Finset.range fc.2, ir.chunkTerm rd d u.weights u.width u.taps u.operand i
        (fc.1 - 1 + c) hw := by
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [unitTerm, dif_pos hw]
  have h0 : 0 ≤ ∑ c ∈ Finset.range fc.2, ir.chunkTerm rd d u.weights u.width u.taps u.operand i
      (fc.1 - 1 + c) hw := Finset.sum_nonneg fun c hc => (hmem c hc).1
  have hle : ∑ c ∈ Finset.range fc.2, ir.chunkTerm rd d u.weights u.width u.taps u.operand i
      (fc.1 - 1 + c) hw ≤ ∑ _c ∈ Finset.range fc.2, (Conv.convMax u.width u.taps.toFinset : ℤ) :=
    Finset.sum_le_sum fun c hc => (hmem c hc).2
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
  unfold groupAcc
  rw [hsum]
  refine ⟨Int.toNat_of_nonneg h0, ?_⟩
  rw [Int.toNat_le]
  push_cast
  exact hle

/-- **Chunk `c` of an operand of bits in the MAC field is its indicator chunk** (`macChunkH`,
`macChunkA`): `castElt` maps `0` and `1` of the MAC field to themselves. -/
theorem macChunkH_eq_macChunkA {rd : ir.Valuation I} {f dx : ℕ} {x : Expr} {w c : ℕ}
    (hfx : ir.domainField dx = f)
    (hb : ∀ i : Fin w, ir.evalPad rd dx x (c * w + i) = 0 ∨ ir.evalPad rd dx x (c * w + i) = 1) :
    ir.macChunkH rd f dx x w c = ir.macChunkA rd f dx x w c := by
  unfold macChunkH macChunkA
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases hb i with h | h <;> rw [h]
  · rw [castElt_zero, if_neg zero_ne_one]
  · rw [castElt_one_of_eq hfx, if_pos rfl]

/-- **Indicator chunks agree where the coordinates equal to `1` agree.** -/
theorem macChunkA_congr {rd : ir.Valuation I} {f d d' : ℕ} {z z' : Expr} {w c : ℕ}
    (h : ∀ i : Fin w, (ir.evalPad rd d z (c * w + i) = 1 ↔ ir.evalPad rd d' z' (c * w + i) = 1)) :
    ir.macChunkA rd f d z w c = ir.macChunkA rd f d' z' w c := by
  unfold macChunkA
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [h i]

/-! ## What the generated values read -/

/-- **Readings agree where the environments agree on what is read**: two environments with the
same statement and the same range messages read a value alike when they agree on the challenges
and the late values it reads (`nodeReads`; a message also reads its late value's pad) and on the
committed values it reads (`valReads`). -/
theorem read_congr_vals {e e' : ir.Env I} (hs : e.stmt = e'.stmt) (hr : e.ranges = e'.ranges) :
    ∀ n v, (∀ c, Read.chal c ∈ ir.nodeReads n v → e.chal c = e'.chal c) →
      (∀ u, Read.late u ∈ ir.nodeReads n v → e.late u = e'.late u ∧
        ((∃ w, (ir.value w).kind = .message u) → e.asg.pad u = e'.asg.pad u)) →
      (∀ u ∈ ir.valReads n v, e.asg.val u = e'.asg.val u) →
      ir.read e n v = ir.read e' n v
  | 0, _, _, _, _ => rfl
  | n + 1, v, hc, hl, ha => by
    funext i
    rcases hk : (ir.value v).kind with
      _ | ⟨_ | ⟨name, args⟩ | x⟩ | es | c | _ | ⟨w, sel⟩ | ⟨u, m⟩ | u | xb <;>
      simp only [nodeReads, hk] at hc hl <;> simp only [valReads, hk] at ha
    case priv => simp only [read, hk, ha v (List.mem_singleton_self _)]
    case keyPad => simp only [read, hk, ha v (List.mem_singleton_self _)]
    case padCopy => simp only [read, hk, ha v (List.mem_singleton_self _)]
    case bound => simp only [read, hk, ha v (List.mem_singleton_self _)]
    case late => simp only [read, hk, (hl v (List.mem_singleton_self _)).1]
    case challenge => simp only [read, hk, hc c (List.mem_singleton_self _)]
    case message =>
      simp only [read, hk, (hl u (List.mem_singleton_self _)).1,
        (hl u (List.mem_singleton_self _)).2 ⟨v, hk⟩]
    case pub.input => simp only [read, hk, hs]
    case pub.opaque =>
      simp only [read, hk, hs]
      split_ifs
      · rfl
      · have hargs : args.map (fun u j => (I (ir.valueField u)).toNat (ir.read e n u j)) =
            args.map (fun u j => (I (ir.valueField u)).toNat (ir.read e' n u j)) :=
          List.map_congr_left fun u hu => by
            rw [read_congr_vals hs hr n u (fun c h => hc c (List.mem_flatMap.2 ⟨u, hu, h⟩))
              (fun w h => hl w (List.mem_flatMap.2 ⟨u, hu, h⟩))
              (fun w h => ha w (List.mem_flatMap.2 ⟨u, hu, h⟩))]
        rw [hargs]
    case pub.expr =>
      simp only [read, hk]
      exact congrFun (evalE_congr fun u hu =>
        read_congr_vals hs hr n u (fun c h => hc c (List.mem_flatMap.2 ⟨u, hu, h⟩))
          (fun w h => hl w (List.mem_flatMap.2 ⟨u, hu, h⟩))
          (fun w h => ha w (List.mem_flatMap.2 ⟨u, hu, h⟩))) i
    case bits => simp only [read, hk, bitView, read_congr_vals hs hr n w hc hl ha]
    case rangeMessage => simp only [read, hk, hr]
    all_goals simp only [read, hk]

/-- **A value read whole is bound to its digits or read from the committed assignment**
(`valReads`, `asgReads`). -/
theorem isBound_or_mem_asgReads : ∀ {n v u : ℕ}, u ∈ ir.valReads n v →
    (ir.value u).kind.isBound = true ∨ u ∈ ir.asgReads n v
  | 0, _, _, h => by simp [valReads] at h
  | n + 1, v, u, h => by
    rcases hk : (ir.value v).kind with
      _ | ⟨_ | ⟨name, args⟩ | x⟩ | es | c | _ | ⟨w, sel⟩ | ⟨u', m⟩ | u' | xb <;>
      simp only [valReads, hk] at h <;> simp only [asgReads, hk]
    case priv => exact .inr h
    case keyPad => exact .inr (by simp [h])
    case padCopy => exact .inr h
    case bound => exact .inl (by rw [List.mem_singleton.1 h, hk]; rfl)
    case pub.opaque =>
      obtain ⟨w, hw, hu⟩ := List.mem_flatMap.1 h
      exact (isBound_or_mem_asgReads hu).imp_right fun h' => List.mem_flatMap.2 ⟨w, hw, h'⟩
    case pub.expr =>
      obtain ⟨w, hw, hu⟩ := List.mem_flatMap.1 h
      exact (isBound_or_mem_asgReads hu).imp_right fun h' => List.mem_flatMap.2 ⟨w, hw, h'⟩
    case bits => exact isBound_or_mem_asgReads h
    all_goals simp at h

/-- **Readings agree where the environments agree on what is read**: two environments with the same
statement and the same range messages read a value alike when they agree on the challenges and
the late values it reads (`nodeReads`), on the committed assignment's values it reads
(`asgReads`), and on the pads of the late values it reads (a message reads its value plus its
pad). -/
theorem read_congr_asg {e e' : ir.Env I} (hs : e.stmt = e'.stmt) (hr : e.ranges = e'.ranges)
    (hbnd : ∀ u, (ir.value u).kind.isBound = true → e.asg.val u = e'.asg.val u) :
    ∀ n v, (∀ c, Read.chal c ∈ ir.nodeReads n v → e.chal c = e'.chal c) →
      (∀ u, Read.late u ∈ ir.nodeReads n v → e.late u = e'.late u ∧
        ((∃ w, (ir.value w).kind = .message u) → e.asg.pad u = e'.asg.pad u)) →
      (∀ u ∈ ir.asgReads n v, e.asg.val u = e'.asg.val u) →
      ir.read e n v = ir.read e' n v := fun n v hc hl ha =>
  read_congr_vals hs hr n v hc hl fun u hu => (isBound_or_mem_asgReads hu).elim (hbnd u) (ha u)

variable (ir) in
/-- **A copy's range read is listed in `rs`**: a pad copy `padCopy w' m` under `modularBits`
reads the pad of the range message after `w'` (`rangeAfter`), which `rs` lists
(`Read.rangePad`). -/
def CopyRangeRead (rs : List Read) (w' : ℕ) (m : PadCopyMap) : Prop :=
  m = .modularBits → ∀ r, ir.rangeAfter w' = some r → Read.rangePad r ∈ rs

/-- **A program without range messages passes every copy's range read check.** -/
theorem copyRangeReadB_of_nil (h0 : ir.rangeMessages = []) (rs : List Read) (w' : ℕ)
    (m : PadCopyMap) : copyRangeReadB ir rs w' m = true := by
  simp [copyRangeReadB, rangeAfter_eq_none_of_nil ir h0]

/-- **`CopyRangeRead` holds where its check does.** -/
theorem copyRangeRead_of_B {rs : List Read} {w' : ℕ} {m : PadCopyMap}
    (h : copyRangeReadB ir rs w' m = true) : ir.CopyRangeRead rs w' m := by
  rintro rfl r hr
  simpa [copyRangeReadB, hr] using h

/-- **A pad copy depends on the pads only through the copied pad and, under `modularBits`, the
range pad after it.** -/
theorem padCopyVal_congr {π π' : (ir.layout I).Pads} {v u : ℕ} {m : PadCopyMap}
    (hp : ir.padsOf I π u = ir.padsOf I π' u)
    (hr : m = .modularBits → ir.rangePadAfter I π u = ir.rangePadAfter I π' u) :
    ir.padCopyVal I π v u m = ir.padCopyVal I π' v u m := by
  funext i
  by_cases hm : m = .modularBits
  · simp only [padCopyVal, hp, hr hm]
  · simp only [padCopyVal_of_ne ir I hm, hp]

/-- **The range pad after `u` depends only on the range pads `rs` lists**, where a `modularBits`
copy of `u` lists its range read (`CopyRangeRead`). -/
theorem rangePadAfter_congr_of_mem {rs : List Read} {π π' : (ir.layout I).Pads} {u : ℕ}
    (hq : ∀ r : ir.RangeMsg, Read.rangePad r.1.1 ∈ rs → π (Sum.inr r) = π' (Sum.inr r))
    (hc : ir.CopyRangeRead rs u PadCopyMap.modularBits) :
    ir.rangePadAfter I π u = ir.rangePadAfter I π' u := by
  funext i
  unfold rangePadAfter
  split
  · rename_i r hr
    split
    · rename_i h
      rw [hq ⟨r, h.1⟩ (hc rfl r hr)]
    · rfl
  · rfl

/-- **The honest assignment's committed values depend on the pads only through the pad copies.** -/
theorem honestAsg_val_congr (val : ir.Valuation I) {π π' : (ir.layout I).Pads} {u : ℕ}
    (h : ∀ w m, (ir.value u).kind = .padCopy w m → ir.padsOf I π w = ir.padsOf I π' w ∧
      (m = .modularBits → ir.rangePadAfter I π w = ir.rangePadAfter I π' w)) :
    (ir.honestAsg I val π).val u = (ir.honestAsg I val π').val u := by
  have hc : ir.copyVal I val π u = ir.copyVal I val π' u := by
    funext i
    unfold copyVal
    split
    · rename_i w m hk
      rw [padCopyVal_congr (h w m hk).1 (h w m hk).2]
    · rfl
  funext i
  simp only [honestAsg, ofAllCells, honestCells, ofCells, toCells]
  split
  · split
    · rw [hc]
    · rfl
  · rfl

/-- **The honest assignment's pads are the pads.** -/
theorem honestAsg_pad_congr (val : ir.Valuation I) {π π' : (ir.layout I).Pads} {u : ℕ}
    (h : ir.padsOf I π u = ir.padsOf I π' u) :
    (ir.honestAsg I val π).pad u = (ir.honestAsg I val π').pad u := by
  funext i
  simp only [honestAsg, ofAllCells, honestCells, ofCells, toCells]
  split
  · split
    · rw [h]
    · rfl
  · rfl

/-- **The honest assignment's committed values not copying a pad do not depend on the pads.** -/
theorem honestAsg_val_congr_of_not (val : ir.Valuation I) (π π' : (ir.layout I).Pads) {u : ℕ}
    (h : ∀ w m, (ir.value u).kind ≠ .padCopy w m) :
    (ir.honestAsg I val π).val u = (ir.honestAsg I val π').val u :=
  honestAsg_val_congr val fun w m hk => absurd hk (h w m)

/-- **The source environment with late values `L` reads a value alike at two challenge and pad
vectors** agreeing on the challenges it reads, on the late values it reads (`L`, `L'`) and the pads
of those its messages read, and on the pads its pad copies copy (with the range pads after them
under `modularBits`); the values bound to their digits
read no pad copy (`hbound`). -/
theorem reader_srcLate_congr (x val : ir.Valuation I) {c c' : ∀ k, (ir.layout I).Ch k}
    {π π' : (ir.layout I).Pads} (L L' : ir.Valuation I)
    (hbound : ∀ u e, (ir.value u).kind = .bound e → ∀ w ∈ ir.exprNodes e,
      ∀ w' m, (ir.value w).kind ≠ .padCopy w' m) {v : ℕ}
    (hc : ∀ j, Read.chal j ∈ ir.nodeReads ir.fuel v → ir.chalRead I c j = ir.chalRead I c' j)
    (hl : ∀ u, Read.late u ∈ ir.nodeReads ir.fuel v → L u = L' u ∧
      ((∃ w, (ir.value w).kind = .message u) → ir.padsOf I π u = ir.padsOf I π' u))
    (ha : ∀ u ∈ ir.asgReads ir.fuel v, ∀ w m, (ir.value u).kind = .padCopy w m →
      ir.padsOf I π w = ir.padsOf I π' w ∧
        (m = .modularBits → ir.rangePadAfter I π w = ir.rangePadAfter I π' w)) :
    ir.reader { ir.srcEnv I x val c π with late := L } v =
      ir.reader { ir.srcEnv I x val c' π' with late := L' } v := by
  have hbnd : ∀ u, (ir.value u).kind.isBound = true →
      (ir.bindAsg (ir.honestAsg I val π)).val u = (ir.bindAsg (ir.honestAsg I val π')).val u := by
    intro u hu
    funext i
    simp only [bindAsg]
    split
    · rename_i e he
      refine congrFun (evalE_congr fun w hw => funext fun j => ?_) i
      simp only [committedRead]
      split
      · rfl
      · rw [honestAsg_val_congr_of_not val π π' (hbound u e he w hw)]
    · rename_i hne
      exfalso
      revert hu hne
      cases (ir.value u).kind <;> simp_all [Kind.isBound]
  refine read_congr_asg (e := { ir.srcEnv I x val c π with late := L })
    (e' := { ir.srcEnv I x val c' π' with late := L' }) rfl rfl hbnd ir.fuel v
    (fun j hj => hc j hj) (fun u hu => ⟨(hl u hu).1, fun hm => ?_⟩) fun u hu => ?_
  · simp only [srcEnv, bindAsg]
    exact honestAsg_pad_congr val ((hl u hu).2 hm)
  · by_cases hb : (ir.value u).kind.isBound = true
    · exact hbnd u hb
    · simp only [srcEnv]
      rw [bindAsg_val_of_isBound (h := by simpa using hb),
        bindAsg_val_of_isBound (h := by simpa using hb)]
      exact honestAsg_val_congr val (ha u hu)

/-! ## The generated values read only their exported reads -/

variable (ir) in
/-- **What value `w` reads at the source environment is listed in `rs`**: its challenges, the pads
of the late values its messages read, the pads its pad copies copy (with the range pads of
`modularBits` copies, `CopyRangeRead`), and the challenges of the source late values it reads. -/
def SrcCovered (rs : List Read) (w : ℕ) : Prop :=
  (∀ j, Read.chal j ∈ ir.nodeReads ir.fuel w → Read.chal j ∈ rs) ∧
  (∀ u, Read.late u ∈ ir.nodeReads ir.fuel w → (∃ m, (ir.value m).kind = .message u) →
    Read.pad u ∈ rs) ∧
  (∀ u ∈ ir.asgReads ir.fuel w, ∀ w' m, (ir.value u).kind = .padCopy w' m →
    Read.pad w' ∈ rs ∧ ir.CopyRangeRead rs w' m) ∧
  (∀ u, Read.late u ∈ ir.nodeReads ir.fuel w → ir.IsSourceValue u →
    ∀ j, Read.chal j ∈ (ir.value u).reads → Read.chal j ∈ rs)

variable (ir) in
/-- **The values bound to their digits read no pad copy.** -/
def BoundNoCopy : Prop :=
  ∀ u e, (ir.value u).kind = .bound e → ∀ w ∈ ir.exprNodes e, ∀ w' m, (ir.value w).kind ≠ .padCopy w' m

/-- **Pads agreeing on the late values whose pads `rs` lists agree as valuations there.** -/
theorem padsOf_congr_of_mem {rs : List Read} {π π' : (ir.layout I).Pads}
    (h : ∀ u : ir.Late, Read.pad u.1 ∈ rs → π u = π' u) {w : ℕ} (hw : Read.pad w ∈ rs) :
    ir.padsOf I π w = ir.padsOf I π' w := by
  funext i
  unfold padsOf
  split
  · rename_i hc
    rw [h ⟨⟨w, hc.1⟩, hc.2.1⟩ hw]
  · rfl

/-- **The source environment reads a covered value alike** at two challenge and pad vectors
agreeing on what `rs` lists (challenges, pads and range pads), when the late values agree where it
reads them. -/
theorem reader_srcLate_covered (hb : ir.BoundNoCopy) (x val : ir.Valuation I) {rs : List Read}
    {c c' : ∀ k, (ir.layout I).Ch k} {π π' : (ir.layout I).Pads}
    (hc : ∀ j, Read.chal j ∈ rs → ir.chalRead I c j = ir.chalRead I c' j)
    (hp : ∀ u : ir.Late, Read.pad u.1 ∈ rs → π u = π' u)
    (hq : ∀ r : ir.RangeMsg, Read.rangePad r.1.1 ∈ rs → π (Sum.inr r) = π' (Sum.inr r))
    (L L' : ir.Valuation I) {w : ℕ} (hw : ir.SrcCovered rs w)
    (hL : ∀ u, Read.late u ∈ ir.nodeReads ir.fuel w → L u = L' u) :
    ir.reader { ir.srcEnv I x val c π with late := L } w =
      ir.reader { ir.srcEnv I x val c' π' with late := L' } w :=
  reader_srcLate_congr x val L L' hb (fun j hj => hc j (hw.1 j hj))
    (fun u hu => ⟨hL u hu, fun hm => padsOf_congr_of_mem hp (hw.2.1 u hu hm)⟩)
    fun u hu w' m hk => ⟨padsOf_congr_of_mem hp (hw.2.2.1 u hu w' m hk).1, fun hm =>
      rangePadAfter_congr_of_mem hq (hm ▸ (hw.2.2.1 u hu w' m hk).2)⟩

variable (ir) in
/-- **Two choices of the source program's late values agree** at each source late value whose
challenges `rs` lists. -/
def SrcLateAgree (rs : List Read) (L L' : ir.Valuation I) : Prop :=
  ∀ u, ir.IsSourceValue u → ir.IsLate u →
    (∀ j, Read.chal j ∈ (ir.value u).reads → Read.chal j ∈ rs) → L u = L' u

/-- **The source late values agree at a late value a covered value reads**, for two choices of
the source program's late values agreeing where `rs` lists their challenges. -/
theorem srcLateOf_congr_covered {rs : List Read} {L L' : ir.Valuation I}
    (hL : ir.SrcLateAgree rs L L') {w : ℕ} (hw : ir.SrcCovered rs w) {u : ℕ}
    (hu : Read.late u ∈ ir.nodeReads ir.fuel w) : ir.srcLateOf I L u = ir.srcLateOf I L' u := by
  funext i
  unfold srcLateOf
  by_cases hs : ir.IsSourceValue u
  · by_cases hl : ir.IsLate u
    · rw [hL u hs hl (hw.2.2.2 u hu hs)]
    · simp [hl]
  · simp [hs]

/-- **A late histogram reads only its needles.** -/
theorem histNat_congr {rd rd' : ir.Valuation I} {t g : ℕ}
    (h : ∀ m ∈ ir.members t g, ∀ v ∈ ir.exprNodes (ir.needleExpr m.pred m.needle), rd v = rd' v)
    (j : ℕ) : ir.histNat rd t g j = ir.histNat rd' t g j := by
  have hN : ir.histNeedles rd (ir.chalField (ir.alphaOf t)) t g =
      ir.histNeedles rd' (ir.chalField (ir.alphaOf t)) t g := by
    unfold histNeedles
    split
    · exact List.flatMap_congr fun m hm => by
        simp only [memberVals, evalE_congr (f := ir.chalField (ir.alphaOf t))
          (h m (List.mem_of_mem_filter hm))]
    · exact groupNeedles_congr h
  unfold histNat
  rw [hN]

/-! ## The honest environment from the source environment -/

variable (ir) in
/-- **Predicate body `b` reads no generated late value** (`NoGenRead` at each value it reads). -/
def NoGenPred (b : PredBody) : Prop := ∀ w ∈ ir.predNodes b, ir.NoGenRead w

/-! ## Checkers for the program facts, through the memo tables -/

variable (ir) in
/-- **The table `MT` has an entry for every late value that has a message.** -/
def MessagesCovered (MT : NatTrie ℕ) : Prop :=
  ∀ u m, (ir.value m).kind = .message u → (MT.get? u).isSome

/-- **A late value that has a message has an entry** where the records check. -/
theorem messagesCovered_of_B {S : Structure} (h : ir.messageRecsB S = true) :
    ir.MessagesCovered S.messageTab := by
  intro u m hk
  unfold messageRecsB messageRecsE at h
  rw [Twin.okB_seqE, Bool.and_eq_true] at h
  have hm : m < ir.values.length := by
    by_contra hm
    have hd : ir.value m = default := by
      simp only [value_eq_getD]
      exact List.getD_eq_default _ _ (by omega)
    rw [hd] at hk
    cases hk
  have hc := okB_of_okB_allE h.2 m hm
  have hv : ir.values[m] = ir.value m := by
    rw [value_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm, Option.getD_some]
  rw [Nat.zero_add, hv] at hc
  unfold messageCoverE at hc
  rw [hk, Twin.okB_guardE, beq_iff_eq] at hc
  rw [hc]
  rfl

/-- **The table's entry for `u` is `u`'s message** where the records check. -/
theorem kind_of_messageTab {S : Structure} (h : ir.messageRecsB S = true) {u m : ℕ}
    (hm : S.messageTab.get? u = some m) : (ir.value m).kind = .message u := by
  obtain ⟨j, hj, hjm⟩ := List.getElem_of_mem (NatTrie.mem_of_get?_ofList hm)
  unfold messageRecsB messageRecsE at h
  rw [Twin.okB_seqE, Bool.and_eq_true] at h
  have he := okB_of_okB_allE h.1 j hj
  rw [hjm] at he
  unfold messageEntryE at he
  rw [Twin.okB_guardE, Bool.and_eq_true] at he
  obtain ⟨-, he⟩ := he
  dsimp only at he
  split at he
  · rename_i u' hk
    rw [beq_iff_eq] at he
    rw [hk, he]
  · cases he

variable (ir) in
/-- **`noLateReadB` at the program**, through the program's reads table. -/
theorem noLateReadB_eq (v : ℕ) :
    ir.noLateReadB v = (ir.readsT.getD v []).all fun r =>
      match r with
      | .late u => !decide (u < ir.values.length ∧ ir.IsLate u)
      | .range _ => false
      | _ => true :=
  rfl

theorem noLateRead_of_B (hwf : ir.WellFormed) {v : ℕ} (h : ir.noLateReadB v = true) :
    ir.NoLateRead v := by
  refine ⟨fun u hu => ?_, fun m hm => ?_⟩
  · have := List.all_eq_true.1 h _ ((mem_readsT hwf v _).1 hu)
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at this
    exact this
  · have := List.all_eq_true.1 h _ ((mem_readsT hwf v _).1 hm)
    simp at this

/-- **`srcCoveredB` at the program**, through the program's reads tables. -/
theorem srcCoveredB_eq (MT : NatTrie ℕ) (rs : List Read) (w : ℕ) :
    ir.srcCoveredB MT rs w = (decide (w < ir.values.length) &&
      (ir.readsT.getD w []).all (fun r =>
        match r with
        | .chal j => rs.contains (.chal j)
        | .late u => (!(MT.get? u).isSome || rs.contains (.pad u)) &&
            (!decide (ir.IsSourceValue u) || (ir.value u).reads.all fun r =>
              match r with
              | .chal j => rs.contains (.chal j)
              | _ => true)
        | .pad _ => true
        | .range _ => true
        | .rangePad _ => true) &&
      (ir.asgReadsT.getD w []).all fun u =>
        match (ir.value u).kind with
        | .padCopy w' m => rs.contains (.pad w') && copyRangeReadB ir rs w' m
        | _ => true) :=
  rfl

theorem srcCovered_of_B (hwf : ir.WellFormed) {MT : NatTrie ℕ} (hMT : ir.MessagesCovered MT)
    {rs : List Read} {w : ℕ} (h : ir.srcCoveredB MT rs w = true) : ir.SrcCovered rs w := by
  rw [srcCoveredB_eq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨hw, hr⟩, ha⟩ := h
  refine ⟨fun j hj => ?_, fun u hu ⟨m, hm⟩ => ?_, fun u hu w' m hk => ?_, fun u hu hs j hj => ?_⟩
  · simpa using hr _ ((mem_readsT hwf w _).1 hj)
  · have := hr _ ((mem_readsT hwf w _).1 hu)
    simp only [Bool.and_eq_true, hMT u m hm, Bool.not_true, Bool.false_or,
      List.contains_iff_mem] at this
    exact this.1
  · have := ha u ((mem_asgReadsT hwf hw u).1 hu)
    simp only [hk, Bool.and_eq_true, List.contains_iff_mem] at this
    exact ⟨this.1, copyRangeRead_of_B this.2⟩
  · have := hr _ ((mem_readsT hwf w _).1 hu)
    simp only [Bool.and_eq_true, hs, decide_true, Bool.not_true, Bool.false_or,
      List.all_eq_true] at this
    simpa using this.2 _ hj

variable (ir) in
/-- **`BoundNoCopy`, as a check.** -/
def boundNoCopyB : Bool :=
  (List.range ir.values.length).all fun u =>
    match (ir.value u).kind with
    | .bound e => (ir.exprNodes e).all fun w =>
        match (ir.value w).kind with
        | .padCopy _ _ => false
        | _ => true
    | _ => true

theorem boundNoCopy_of_B (h : ir.boundNoCopyB = true) : ir.BoundNoCopy := by
  intro u e he w hw w' m hk
  have hu : u < ir.values.length := by
    by_contra hu
    have hd : ir.value u = default := by
      simp only [value_eq_getD]
      exact List.getD_eq_default _ _ (by omega)
    rw [hd] at he
    cases he
  have := List.all_eq_true.1 h u (List.mem_range.2 hu)
  simp only [he, List.all_eq_true] at this
  have := this w hw
  simp [hk] at this

theorem digitsRoom_of_B {gq dy base : ℕ} (h : ir.digitsRoomB gq dy base = true) :
    ∀ p ∈ ir.predicates, ∀ d N r, p.body = .mem d [.leaf gq] (.range N) (.lookup r) →
      d = dy ∧ 0 < base ∧ base ≤ N := by
  intro p hp d N r hb
  have := List.all_eq_true.1 h p hp
  simp only [hb, beq_self_eq_true, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at this
  exact ⟨this.1.1, this.1.2, this.2⟩

theorem finalRoom_of_B {Q : Expr} {dy groups : ℕ} (h : ir.finalRoomB Q dy groups = true) :
    ∀ p ∈ ir.predicates, ∀ d D N r, p.body = .mem d [D] (.range N) (.lookup r) →
      D.beq Q = true → d = dy ∧ groups + 1 < 2 * N := by
  intro p hp d D N r hb hD
  have := List.all_eq_true.1 h p hp
  simp only [hb, hD, Bool.not_true, Bool.false_or, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq] at this
  exact this

theorem kind_of_isPadCopyB {v w : ℕ} {m : PadCopyMap} (h : ir.isPadCopyB v w m = true) :
    (ir.value v).kind = .padCopy w m := by
  unfold isPadCopyB at h
  split at h
  · rename_i w' m' hk
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [hk, h.1, h.2]
  · cases h

/-- A private value of a well-formed program has a committed cell at each coordinate. -/
theorem WellFormed.privCellB_of_kind_priv (hwf : ir.WellFormed) {v : ℕ}
    (hv : v < ir.values.length) (hk : (ir.value v).kind = .priv) :
    ir.privCellB v = true :=
  RealizedProgram.privCellB_of_kind_priv (ir := ir) hv (hwf.values v hv).1 hk

/-- **A committed value of a domain with a cell at each coordinate is a cell value of its
domain.** -/
theorem isCellValue_of_privCellB {v : ℕ} (h : ir.privCellB v = true) :
    ir.isCellValue (ir.value v).domain v = true := by
  unfold privCellB at h
  simp only [Bool.and_eq_true] at h
  exact h.2

/-- **The source environment reads a committed value as the honest values** at a coordinate
with a cell in its domain. -/
theorem reader_srcEnv_priv (x val : ir.Valuation I) (c : ∀ k, (ir.layout I).Ch k)
    (π : (ir.layout I).Pads) {v i : ℕ} (hk : (ir.value v).kind = .priv)
    (hd : (ir.value v).domain < ir.domains.length)
    (hc : CellKey.val v i ∈ ir.cellKeys (ir.value v).domain) :
    ir.reader (ir.srcEnv I x val c π) v i = val v i := by
  rw [reader_of_priv _ hk]
  simp only [srcEnv]
  rw [bindAsg_val_of_isBound (h := by rw [hk]; rfl), honestAsg_val hd hc]
  simp only [copyVal, hk]

theorem kind_of_privCellB {v : ℕ} (h : ir.privCellB v = true) : (ir.value v).kind = .priv := by
  unfold privCellB at h
  simp only [Bool.and_eq_true] at h
  have h1 := h.1.1.1
  revert h1
  cases (ir.value v).kind <;> simp

/-- **The source environment reads a checked committed value as the honest values**
(`reader_srcEnv_priv` at `privCellB`). -/
theorem reader_srcEnv_of_privCellB (x val : ir.Valuation I) (c : ∀ k, (ir.layout I).Ch k)
    (π : (ir.layout I).Pads) {v i : ℕ} (h : ir.privCellB v = true) (hi : i < (ir.value v).size) :
    ir.reader (ir.srcEnv I x val c π) v i = val v i := by
  have hk := kind_of_privCellB h
  unfold privCellB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact reader_srcEnv_priv x val c π hk h.1.2 ((ir.mem_cellKeys_val).2 ⟨h.1.1.2, h.2, hi⟩)

/-- **The source environment with late values reads a checked committed value as the honest
values** (`reader_srcEnv_of_privCellB`). -/
theorem reader_srcEnvL_of_privCellB (x val L : ir.Valuation I) (c : ∀ k, (ir.layout I).Ch k)
    (π : (ir.layout I).Pads) {v i : ℕ} (h : ir.privCellB v = true) (hi : i < (ir.value v).size) :
    ir.reader (ir.srcEnvL I x val L c π) v i = val v i := by
  have hk := kind_of_privCellB h
  have h' := reader_srcEnv_of_privCellB x val c π h hi
  rw [reader_of_priv _ hk] at h' ⊢
  exact h'

variable (ir) in
/-- **Value `v` is the bit view `sel` of value `w`**, as a check. -/
def isBitsB (v w : ℕ) (sel : IndexMap) : Bool :=
  match (ir.value v).kind with
  | .bits w' sel' => w' == w && sel' == sel
  | _ => false

/-- A named bit-view kind discharges the corresponding view check. -/
theorem isBitsB_of_kind {v w : ℕ} {sel : IndexMap}
    (h : (ir.value v).kind = .bits w sel) : ir.isBitsB v w sel = true := by
  simp only [isBitsB, h, beq_self_eq_true, Bool.and_self]

theorem kind_of_isBitsB {v w : ℕ} {sel : IndexMap} (h : ir.isBitsB v w sel = true) :
    (ir.value v).kind = .bits w sel := by
  unfold isBitsB at h
  split at h
  · rename_i w' sel' hk
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rw [hk, h.1, h.2]
  · cases h

/-- **The source environment reads a bit view of a checked committed value** as the bits of the
honest words. -/
theorem reader_srcEnv_bits (x val : ir.Valuation I) (c : ∀ k, (ir.layout I).Ch k)
    (π : (ir.layout I).Pads) {v w i : ℕ} {sel : IndexMap} (hv : ir.isBitsB v w sel = true)
    (hw : ir.privCellB w = true)
    (hs : sel.entry (i / ((ir.value v).size / sel.size)) < (ir.value w).size) :
    ir.reader (ir.srcEnv I x val c π) v i = (I (ir.valueField v)).ofBool ((I (ir.valueField w)).coord
      ((ir.value w).type.nodeName.getD "") (val w (sel.entry (i / ((ir.value v).size /
        sel.size)))) (i % ((ir.value v).size / sel.size))) := by
  rw [reader_of_bits_of_priv _ (kind_of_isBitsB hv) (kind_of_privCellB hw),
    ← reader_of_priv _ (kind_of_privCellB hw), reader_srcEnv_of_privCellB x val c π hw hs]

variable (ir) in
/-- **The environment `e` reads the checked committed values of field `f` as `val`**
(`privCellB`), at their coordinates. The source environment does
(`reader_srcEnv_of_privCellB`); so does an environment read through a renaming of one
(`RealizedProgram.pullEnv`), which is how the facts of a program's part transfer to a program holding it. -/
def ReadsCells (f : ℕ) (e : ir.Env I) (val : ir.Valuation I) : Prop :=
  ∀ ⦃v i : ℕ⦄, ir.privCellB v = true → ir.valueField v = f → i < (ir.value v).size →
    ir.reader e v i = val v i

/-- **A bit view of a checked committed value** reads the bits of the values `val` the
environment reads. -/
theorem ReadsCells.reader_bits {f : ℕ} {e : ir.Env I} {val : ir.Valuation I}
    (hr : ir.ReadsCells f e val) {v w i : ℕ} {sel : IndexMap} (hv : ir.isBitsB v w sel = true)
    (hw : ir.privCellB w = true) (hf : ir.valueField w = f)
    (hs : sel.entry (i / ((ir.value v).size / sel.size)) < (ir.value w).size) :
    ir.reader e v i = (I (ir.valueField v)).ofBool ((I (ir.valueField w)).coord
      ((ir.value w).type.nodeName.getD "") (val w (sel.entry (i / ((ir.value v).size /
        sel.size)))) (i % ((ir.value v).size / sel.size))) := by
  rw [reader_of_bits_of_priv _ (kind_of_isBitsB hv) (kind_of_privCellB hw),
    ← reader_of_priv _ (kind_of_privCellB hw), hr hw hf hs]

/-- **The source environment reads a pad copy as its map of the pad**, at a coordinate with a
cell. -/
theorem reader_srcEnv_padCopy (x val : ir.Valuation I) (c : ∀ k, (ir.layout I).Ch k)
    (π : (ir.layout I).Pads) {v u i : ℕ} {m : PadCopyMap} (hk : (ir.value v).kind = .padCopy u m)
    (hm : m ≠ .canonicalBits) (hd : (ir.value v).domain < ir.domains.length)
    (hc : CellKey.val v i ∈ ir.cellKeys (ir.value v).domain) :
    ir.reader (ir.srcEnv I x val c π) v i = ir.padCopyVal I π v u m i := by
  rw [reader_of_padCopy _ hk]
  simp only [srcEnv]
  rw [bindAsg_val_of_isBound (h := by rw [hk]; rfl), honestAsg_val hd hc]
  simp [copyVal, hk, hm]

/-- **The source environment with late values reads a committed pad copy or key pad as its honest
value** (`copyVal`), at a coordinate with a cell. -/
theorem reader_srcEnvL_copy (x val L : ir.Valuation I) (c : ∀ k, (ir.layout I).Ch k)
    (π : (ir.layout I).Pads) {v i : ℕ}
    (hk : (∃ u m, (ir.value v).kind = .padCopy u m) ∨ (ir.value v).kind = .keyPad)
    (hd : (ir.value v).domain < ir.domains.length)
    (hc : CellKey.val v i ∈ ir.cellKeys (ir.value v).domain) :
    ir.reader (ir.srcEnvL I x val L c π) v i = ir.copyVal I val π v i := by
  have hb : (ir.value v).kind.isBound = false := by
    rcases hk with ⟨u, m, hk⟩ | hk <;> rw [hk] <;> rfl
  rcases hk with ⟨u, m, hk⟩ | hk
  · rw [reader_of_padCopy _ hk]
    simp only [srcEnvL, srcEnv]
    rw [bindAsg_val_of_isBound (h := hb), honestAsg_val hd hc]
  · rw [reader_of_keyPad _ hk]
    simp only [srcEnvL, srcEnv]
    rw [bindAsg_val_of_isBound (h := hb), honestAsg_val hd hc]

/-- **The source environment with late values reads a pad copy as its value** (`padCopyVal`)
(`reader_srcEnv_padCopy`). -/
theorem reader_srcEnvL_padCopy (x val L : ir.Valuation I) (c : ∀ k, (ir.layout I).Ch k)
    (π : (ir.layout I).Pads) {v u i : ℕ} {m : PadCopyMap} (hk : (ir.value v).kind = .padCopy u m)
    (hm : m ≠ .canonicalBits) (hd : (ir.value v).domain < ir.domains.length)
    (hc : CellKey.val v i ∈ ir.cellKeys (ir.value v).domain) :
    ir.reader (ir.srcEnvL I x val L c π) v i =
      ir.padCopyVal I π v u m i := by
  have h' := reader_srcEnv_padCopy x val c π hk hm hd hc
  rw [reader_of_padCopy _ hk] at h' ⊢
  exact h'

/-- **The source environment with late values reads a checked two-pad copy as a natural**: the
pad's bit plus twice the range message's pad (`padCopyVal`). -/
theorem reader_srcEnvL_of_modularCellsB (x val L : ir.Valuation I) (c : ∀ k, (ir.layout I).Ch k)
    (π : (ir.layout I).Pads) {v i : ℕ} (h : ir.modularCellsB v = true)
    (hi : i < (ir.value v).size) :
    ∃ n : ℕ, ir.reader (ir.srcEnvL I x val L c π) v i = (n : (I (ir.valueField v)).K) := by
  unfold modularCellsB at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk, hv⟩, hd⟩, hc⟩ := h
  split at hk
  · rename_i u m hkind
    simp only [Bool.and_eq_true, beq_iff_eq] at hk
    obtain ⟨rfl, hr⟩ := hk
    rw [reader_srcEnvL_padCopy x val L c π hkind (by decide) hd
      ((ir.mem_cellKeys_val).2 ⟨hv, hc, hi⟩)]
    refine ⟨(I.padCopyBit PadCopyMap.polynomialBits (ir.padsOf I π u 0) i).toNat +
      2 * ir.rangePadAfter I π u i, ?_⟩
    simp only [padCopyVal, hr, beq_self_eq_true, Bool.true_and, ite_true, Nat.cast_add,
      Nat.cast_mul, Nat.cast_ofNat]
    congr 1
    cases I.padCopyBit PadCopyMap.polynomialBits (ir.padsOf I π u 0) i <;>
      simp [FieldInterp.ofBool]
  · cases hk

end

end GordieHowe.RealizedProgram
