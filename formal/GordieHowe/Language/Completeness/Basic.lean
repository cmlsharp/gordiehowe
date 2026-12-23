-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Honest.Exec
public import GordieHoweNative.Language.Completeness.Basic

@[expose] public section

/-!
# GordieHowe: completeness certificates, the generators

The honest prover of a realized program extends an execution of the source program by the values
the realizations add (`lem:core-red` (2)). A **completeness certificate** names, for every value,
the generator that computes it (`GordieHowe.RealizedProgram.Gen`), so the honest values dispatch on
the certificate and nothing is searched:

* **the generators** (`GordieHowe.RealizedProgram.Gen`): the execution's own value (`source`), a
  lookup digit, a committed digit of a quotient, a transformed value, a static histogram (the
  committed generators); a MAC tag, a grouped tail's accumulators and quotient digits, an ungrouped
  digit tail's accumulator and lower digits, a late histogram (the late generators); `none` for a
  value the semantics fixes (statement, constant, challenge, message, bound value, pad copy);
* **the honest committed values** (`GordieHowe.RealizedProgram.genCommitted`): the execution's
  phase-`0` values at the source values; the committed generators read the environment of the
  execution (`withGens`), a static histogram reads it with the lookup digits (`genCommitted`);
* **the honest late values** (`GordieHowe.RealizedProgram.genLateOf`): the execution's late values at
  the source late values; the late generators read the source environment (`genSrcOf`), a late
  histogram reads it with the other generated values as late values (`histEnvOf`).

The generator formulas are `lookupDigitNat`, `commDigitNat`, `specNat`, `specCNat`,
`staticHistNat`, `tagGen`, `accNat`, `digitNat`, `digitsAccNat`, `lowDigitNat` and `histNat`. The
certificate is untrusted: what the honest values satisfy follows from its checks
(`GordieHowe/Language/Completeness/Check.lean`).

The definitions are in `GordieHoweNative/Language/Completeness/Basic.lean`
(the compiled library `GordieHoweNative`); this module has their lemmas.
-/

namespace GordieHowe.RealizedProgram

open Export ProofSystem.PhaseLayout IOP

theorem Gens.at_eq_getD (G : Gens) (v : ℕ) : G.at v = G.getD v .none := NatTrie.getD_ofSeq _ _ _

section

variable {ir : RealizedProgram} {I : Interp}

variable (ir I) in
/-- **The phase-`0` values with the committed generators' values** at the statement `x` and the
source program's phase-`0` values `s`: `s` at the source values; a lookup digit, a committed digit
and a transformed value read in the environment of the execution at the default challenges;
`0` elsewhere. -/
def withGens (G : Gens) (x s : ir.Valuation I) : ir.Valuation I := fun v i =>
  if ir.IsSourceValue v then s v i
  else
    match G.at v with
    | .lookupDigit p sd j => (ir.lookupDigitNat (ir.reader (ir.execEnv I x s 0 (ir.chal0 I)))
        ⟨p, sd, j⟩ i : (I (ir.valueField v)).K)
    | .commDigit m j lk k => (ir.commDigitNat (ir.reader (ir.execEnv I x s 0 (ir.chal0 I)))
        ⟨m, j, lk, k⟩ i : (I (ir.valueField v)).K)
    | .spec c =>
      match ir.convs[c]? with
      | some cv => (ir.specNat (ir.reader (ir.execEnv I x s 0 (ir.chal0 I))) cv i :
          (I (ir.valueField v)).K)
      | none => 0
    | .specC c =>
      match ir.convs[c]? with
      | some cv => (ir.specCNat (ir.reader (ir.execEnv I x s 0 (ir.chal0 I))) cv i :
          (I (ir.valueField v)).K)
      | none => 0
    | _ => 0

variable (ir I) in
/-- **A key pad's coordinate `z` lies in its typed space**: in the value type of `v`
(`FieldInterp.InType`) and in its node where it has one. The honest prover draws each key pad
uniformly from this space (design note F1 §5.3). -/
def keyPadOkB (v : ℕ) (z : (I (ir.valueField v)).K) : Bool :=
  decide ((I (ir.valueField v)).InType (ir.value v).type z) &&
    match (ir.value v).node with
    | some nr => @decide (z ∈ (I (ir.valueField v)).node nr.name) ((I _).memDec nr.name z)
    | none => true

variable (ir I) in
/-- **The honest committed values** at the statement `x` and the source program's phase-`0` values
`s`: the committed generators' values (`withGens`); each static histogram the counts of its
group's needles read there (`staticHistNat`), `0` past its size; and each key pad its coordinates
in `s` where they lie in its typed space (`keyPadOkB`), `0` elsewhere. The key pads are no source
values, so `s` carries the honest prover's key-pad coins at their coordinates: completeness holds
for every key-pad valuation in the typed space. -/
def genCommitted (G : Gens) (x s : ir.Valuation I) : ir.Valuation I := fun v i =>
  if ir.IsSourceValue v then s v i
  else
    match G.at v with
    | .staticHist t g =>
      if i < (ir.value v).size then
        (ir.staticHistNat (ir.reader (ir.execEnv I x (ir.withGens I G x s) 0 (ir.chal0 I))) t g i :
          (I (ir.valueField v)).K)
      else 0
    | .keyPad _ => if ir.keyPadOkB I v (s v i) then s v i else 0
    | _ => ir.withGens I G x s v i

/-- **The honest committed values at a source value** are the source program's. -/
theorem genCommitted_of_source (G : Gens) (x s : ir.Valuation I) {v : ℕ}
    (hv : ir.IsSourceValue v) : ir.genCommitted I G x s v = s v := by
  funext i
  simp only [genCommitted, hv, ite_true]

variable (ir) in
/-- **The late generators' values read from the source environment** `e`: a MAC tag (at
coordinate `0`, the tag being one coordinate: `tagGen` at the key vector `macKeyVec` at the
realization's tail), the
accumulators (`accNat`) and the quotient digits (`digitNat`) of a grouped `mod_q`, the accumulator
(`digitsAccNat`) and the lower digits (`lowDigitNat`) of an ungrouped digit-form `mod_q`, the
carries of a modular tail (`modularCarryNat`, at the coordinates below the MAC's width, the
carries' size by the record check); `0` for any other generator. The function takes a raw
coordinate for every generator: the tag's arms and the carries' arm are `0` past the value's
coordinates (`i = 0` for the one-coordinate tag, `i < width` for the carries). -/
def genSrcOf (G : Gens) (e : ir.Env I) (v i : ℕ) : (I (ir.valueField v)).K :=
  match G.at v with
  | .tag p =>
    match (ir.predicate p).body with
    | .cross ⟨dx, x, _, _, _, .mac real⟩ =>
      if i = 0 then castElt (ir.tagGen (ir.reader e) dx x real real.tail (ir.macKeyVec e real))
      else 0
    | _ => 0
  | .acc p =>
    match (ir.predicate p).body with
    | .mod d _ L _ real =>
      match real.grouped, macUnits? L with
      | some Gm, some u => (ir.accNat (ir.reader e) d u Gm i : (I (ir.valueField v)).K)
      | _, _ => 0
    | _ => 0
  | .quotDigit p =>
    match (ir.predicate p).body with
    | .mod d q L _ real =>
      match real.grouped, macUnits? L with
      | some Gm, some u => (ir.digitNat (ir.reader e) d q u Gm i : (I (ir.valueField v)).K)
      | _, _ => 0
    | _ => 0
  | .digitsAcc p =>
    match (ir.predicate p).body with
    | .mod d _ L _ _ => (ir.digitsAccNat (ir.reader e) d L i : (I (ir.valueField v)).K)
    | _ => 0
  | .lowDigit p j =>
    match (ir.predicate p).body with
    | .mod d q L _ real =>
      (ir.lowDigitNat (ir.reader e) d q L real.radix j i : (I (ir.valueField v)).K)
    | _ => 0
  | .carry p =>
    match ir.modularSiteOf? p with
    | some s =>
      if h : i < s.real.width then (ir.modularCarryNat e s ⟨i, h⟩ : (I (ir.valueField v)).K)
      else 0
    | none => 0
  | _ => 0

variable (ir) in
/-- **The environment the late histograms read**: the source environment `e` with its source late
values and the late generators' values other than the histograms (`genSrcOf`) as its late values,
`0` past a value's coordinates. -/
def histEnvOf (G : Gens) (e : ir.Env I) : ir.Env I :=
  { e with late := fun v i =>
      if i < (ir.value v).size then (if ir.IsSourceValue v then e.late v i else ir.genSrcOf G e v i)
      else 0 }

variable (ir) in
/-- **The late generators' values** at the source environment `e`: the late histograms (`histNat`)
read from `e` with the values `genSrcOf G e` as late values, every other value by `genSrcOf`; `0`
past a value's coordinates. -/
def genValOf (G : Gens) (e : ir.Env I) (v i : ℕ) : (I (ir.valueField v)).K :=
  if i < (ir.value v).size then
    match G.at v with
    | .lateHist t g => (ir.histNat (ir.reader (ir.histEnvOf G e)) t g i : (I (ir.valueField v)).K)
    | _ => ir.genSrcOf G e v i
  else 0

/-- **A late generator's value other than a tag is a natural.** -/
theorem genValOf_natCast (G : Gens) (e : ir.Env I) {v : ℕ} (ht : ∀ p, G.at v ≠ .tag p) (i : ℕ) :
    ∃ n : ℕ, ir.genValOf G e v i = n := by
  unfold genValOf
  split
  · split
    · exact ⟨_, rfl⟩
    · unfold genSrcOf
      split
      · rename_i p hp
        exact absurd hp (ht p)
      all_goals (repeat' split) <;> first | exact ⟨_, rfl⟩ | exact ⟨0, Nat.cast_zero.symm⟩
  · exact ⟨0, Nat.cast_zero.symm⟩

end

end GordieHowe.RealizedProgram
