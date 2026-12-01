-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.MLDSA44.Ring.HonestInput
public import GordieHoweCerts.Applications.MLDSA44.Native.HonestValues

@[expose] public section

/-!
# GordieHowe: domain `A`'s honest values of the native ML-DSA ring programs

The honest values of the native ML-DSA ring programs' domain `A` gadgets, read at the native
ML-DSA program's value identifiers (`GordieHowe.MLDSA44.Native.AValues`, the identifiers the
ring programs hold through their renaming, `GordieHowe.MLDSA44.Ring.Native.MldsaRingEmbed`): the native
proof of possession's honest values (`GordieHowe.MLDSA44.Native.aVal`) at the signer's key and the
ring input's signature (`GordieHowe.MLDSA44.Ring.RingIn`) instead of a proof of possession's input.

* **The honest naturals** (`advice`, `offN`, `slN`, `zN`, `wtN`, `w1A`) and **values** (`aValR`):
  the hint bits, the challenge's support and sign bits, `w′`, the UseHint output bits and signs,
  the base-`512` digits of `z + 130993`, of the UseHint offset and of the slack
  (`lib/gordiehowe/examples/mldsa/mldsa_gadgets.h`, the C++ `UseHint` advice).
* **UseHint at the honest values** (`useHint_ring`, `UseHint.native_complete`), the norm bound
  (`zN_le`) and the hint weight (`wtN_le`) from the input's verification (`RingIn.checks`).
* **The gadget predicates** (`ReadsA`, `w1bound_ring` … `weight_ring`): at any environment of a
  native ML-DSA program whose domain `A` reads these values (and whose bound values read their
  digits), domain `A`'s gadget source predicates (`MldsaNNames.aGadgetSourcePreds`) hold, through
  the frontend's converses
  (`GordieHoweCerts/Applications/MLDSA44/Honest/A.lean`).
-/

namespace GordieHowe.MLDSA44.Ring.Native

open GordieHowe.Bits RealizedProgram
open MLDSA44.NativeAlgebraCircuit (flat outputBits)
open MLDSA44.NativeAlgebraCircuit.Honest (hintBool wCoeff zCentered)
open MLDSA44.Native.Params (T γ₂ r1Bits)

set_option linter.unusedSectionVars false

variable {msgLen : ℕ}

/-! ## The honest naturals of domain `A` -/

section Naturals

variable (y : RingIn msgLen)

/-- **The honest UseHint advice** of coefficient `(i, k)` (`mldsa_gadgets.h`, the C++ `UseHint`
advice; `UseHint.honest` at one digit of base `T^2`): the sign, the offset and the slack, at the
signer's key and the ring input's challenge, `z` and hint. -/
-- spec-side
noncomputable def advice (F : Type) [Field F] (i : Fin MLDSA44.Native.Params.nRows)
    (k : Fin MLDSA44.Native.Params.N) : UseHint.Advice F 1 r1Bits :=
  UseHint.honest γ₂ (T * T) 1 r1Bits (hintBool y.h i k) (wCoeff y.key y.c y.z i k)

/-- **The honest UseHint offset** of coefficient `m`, as committed: its base-`T^2` digit. -/
-- spec-side
noncomputable def offN (m : Fin (MLDSA44.Native.Rows.nRows * MLDSA44.Native.Rows.deg)) : ℕ :=
  flat (fun a b => GordieHowe.MLDSA44.useHintOffset mldsa44.γ₂ (hintBool y.h a b)
    (wCoeff y.key y.c y.z a b) / (T * T) ^ ((0 : Fin 1) : ℕ) % (T * T)) m

/-- **The honest UseHint slack** of coefficient `m`, as committed: its base-`T^2` digit. -/
-- spec-side
noncomputable def slN (m : Fin (MLDSA44.Native.Rows.nRows * MLDSA44.Native.Rows.deg)) : ℕ :=
  flat (fun a b =>
    (mldsa44.γ₂ - 1 + GordieHowe.MLDSA44.useHintEndpoint (UseHint.hiCount mldsa44.γ₂)
      (hintBool y.h a b) (GordieHowe.MLDSA44.useHintSign mldsa44.γ₂ (wCoeff y.key y.c y.z a b))
      (_root_.MLDSA.Concrete.useHintCoeff (hintBool y.h a b) (wCoeff y.key y.c y.z a b)
        mldsa44.γ₂) -
      GordieHowe.MLDSA44.useHintOffset mldsa44.γ₂ (hintBool y.h a b) (wCoeff y.key y.c y.z a b)) /
      (T * T) ^ ((0 : Fin 1) : ℕ) % (T * T)) m

/-- **The honest shifted `z`** of coefficient `m`: `z + 130993`, a natural below `261987`
(`zN_le`). -/
-- spec-side
def zN (m : Fin (MLDSA44.Native.Rows.nCols * MLDSA44.Native.Rows.deg)) : ℕ :=
  flat (fun a b => (zCentered y.z a b + 130993).toNat) m

/-- **The honest hint weight**: the number of set hint bits. -/
-- spec-side
def wtN : ℕ :=
  ∑ m : Fin (MLDSA44.Native.Rows.nRows * MLDSA44.Native.Rows.deg), (flat (hintBool y.h) m).toNat

/-- **The honest UseHint output bits**: the bits of `w1Encode(w1)` at `w1 = UseHint(h, w′)`. -/
-- spec-side
noncomputable def w1A (F : Type) [Field F] : BitWires F (8 * 768) :=
  Falcon512.HashCircuit.wiresOfByteVec fun p =>
    (MLDSA44.PoP.Compose.honestW1Bytes y.key y.c y.z y.h p).toNat

/-- **The honest challenge bits**: the support and the sign of coefficient `k`. -/
-- spec-side
def cA (F : Type) [Field F] (k : Fin MLDSA44.Native.Params.N) (t : Fin 2) : F :=
  ![(HashCircuit.ternaryBits (K := F) (y.c k)).1, (HashCircuit.ternaryBits (K := F) (y.c k)).2] t

variable (program : RealizedProgram) [N : MldsaNNames program] (F : Type) [Field F] in
/-- **Domain `A`'s honest values at the native names**, by the cell's role (`Native.aCellOf?`): the
hint, the challenge bits, `w′`, the UseHint output bits and signs; the digits of `z + 130993`, of
the
offset and of the slack; `0` elsewhere. The native proof of possession's `aVal` at the ring input.

Running time: one `computeWApprox` and `O(k N)` UseHint advice computations. This running time
is argued here, not proved in Lean. -/
-- spec-side
noncomputable def aValR (v j : ℕ) : F :=
  match Native.aCellOf? program v with
  | some .challenge =>
    if h : j < 512 then cA y F ⟨j / 2, by change j / 2 < 256; omega⟩ ⟨j % 2, by omega⟩ else 0
  | some .w1 =>
    if h : j < 6144 then outputBits (w1A y F) ⟨j / 6, by change j / 6 < 4 * 256; omega⟩
      ⟨j % 6, by change j % 6 < 6; omega⟩ else 0
  | some .hint => if h : j < 1024 then (((flat (hintBool y.h) (Native.fm j h)).toNat : ℕ) : F) else
      0
  | some .w => if h : j < 1024 then (((flat (wCoeff y.key y.c y.z) (Native.fm j h)).val : ℕ) : F)
      else 0
  | some .nonpositive =>
    if h : j < 1024 then flat (fun a b => (advice y F a b).s) (Native.fm j h) else 0
  | some .zLo => if h : j < 1024 then ((zN y (Native.fmz j h) % 512 : ℕ) : F) else 0
  | some .zHi => if h : j < 1024 then ((zN y (Native.fmz j h) / 512 : ℕ) : F) else 0
  | some .offsetLo => if h : j < 1024 then ((offN y (Native.fm j h) % 512 : ℕ) : F) else 0
  | some .offsetHi => if h : j < 1024 then ((offN y (Native.fm j h) / 512 : ℕ) : F) else 0
  | some .slackLo => if h : j < 1024 then ((slN y (Native.fm j h) % 512 : ℕ) : F) else 0
  | some .slackHi => if h : j < 1024 then ((slN y (Native.fm j h) / 512 : ℕ) : F) else 0
  | none => 0

end Naturals

/-! ## The honest values at each value -/

section Access

variable {program : RealizedProgram} [N : MldsaNNames program] {F0 FH : FieldInterp}
  [hN : Native.MldsaNativeHonest program F0 FH] (y : RingIn msgLen) (F : Type) [Field F] {j : ℕ}

include hN

/-- **A named cell of domain `A` is one of its committed values**
    (`Native.MldsaNativeHonest.aCells_eq`). -/
theorem mem_aValuesR {v : ValueId} (h : v ∈ [N.h, N.challengeC, N.signatureW, N.hintW1,
    N.hintNonpositive] ++
      N.zDigits ++ N.hintOffsetDigits ++ N.hintSlackDigits) :
    (v : ℕ) ∈ Native.AValues program := by
  rw [Native.AValues, Native.MldsaNativeHonest.aCells_eq (program := program)]
  exact List.mem_map_of_mem h

theorem aValR_h (h : j < 1024) :
    aValR y program F N.h j = (((flat (hintBool y.h) (Native.fm j h)).toNat : ℕ) : F) := by
  unfold aValR
  rw [Native.MldsaNativeHonest.aCellOf_roles (program := program) ((N.h : ℕ), .hint)
    (by simp [Native.aCellRoles])]
  exact dif_pos h

theorem aValR_signatureW (h : j < 1024) :
    aValR y program F N.signatureW j = (((flat (wCoeff y.key y.c y.z) (Native.fm j h)).val : ℕ) : F)
        := by
  unfold aValR
  rw [Native.MldsaNativeHonest.aCellOf_roles (program := program) ((N.signatureW : ℕ), .w)
    (by simp [Native.aCellRoles])]
  exact dif_pos h

theorem aValR_hintNonpositive (h : j < 1024) :
    aValR y program F N.hintNonpositive j = flat (fun a b => (advice y F a b).s) (Native.fm j h) :=
        by
  unfold aValR
  rw [Native.MldsaNativeHonest.aCellOf_roles (program := program) ((N.hintNonpositive : ℕ),
      .nonpositive)
    (by simp [Native.aCellRoles])]
  exact dif_pos h

theorem aValR_challengeC (h : j < 512) :
    aValR y program F N.challengeC j = cA y F ⟨j / 2, by change j / 2 < 256; omega⟩ ⟨j % 2,
        by omega⟩ := by
  unfold aValR
  rw [Native.MldsaNativeHonest.aCellOf_roles (program := program) ((N.challengeC : ℕ), .challenge)
    (by simp [Native.aCellRoles])]
  exact dif_pos h

theorem aValR_hintW1 (h : j < 6144) :
    aValR y program F N.hintW1 j = outputBits (w1A y F) ⟨j / 6, by change j / 6 < 4 * 256; omega⟩
      ⟨j % 6, by change j % 6 < 6; omega⟩ := by
  unfold aValR
  rw [Native.MldsaNativeHonest.aCellOf_roles (program := program) ((N.hintW1 : ℕ), .w1)
    (by simp [Native.aCellRoles])]
  exact dif_pos h

/-- **The digits of `z + 130993`** at a coefficient. -/
theorem aValR_zDigits {lo hi : ValueId} (hd : N.zDigits = [lo, hi]) (h : j < 1024) :
    aValR y program F lo j = ((zN y (Native.fmz j h) % 512 : ℕ) : F) ∧
    aValR y program F hi j = ((zN y (Native.fmz j h) / 512 : ℕ) : F) := by
  have hl := Native.MldsaNativeHonest.aCellOf_roles (program := program) ((lo : ℕ), .zLo)
    (by simp [Native.aCellRoles, hd])
  have hh := Native.MldsaNativeHonest.aCellOf_roles (program := program) ((hi : ℕ), .zHi)
    (by simp [Native.aCellRoles, hd])
  refine ⟨?_, ?_⟩ <;> unfold aValR
  · rw [hl]; exact dif_pos h
  · rw [hh]; exact dif_pos h

/-- **The digits of the UseHint offset** at a coefficient. -/
theorem aValR_hintOffsetDigits {lo hi : ValueId} (hd : N.hintOffsetDigits = [lo, hi]) (h : j < 1024)
    :
    aValR y program F lo j = ((offN y (Native.fm j h) % 512 : ℕ) : F) ∧
    aValR y program F hi j = ((offN y (Native.fm j h) / 512 : ℕ) : F) := by
  have hl := Native.MldsaNativeHonest.aCellOf_roles (program := program) ((lo : ℕ), .offsetLo)
    (by simp [Native.aCellRoles, hd])
  have hh := Native.MldsaNativeHonest.aCellOf_roles (program := program) ((hi : ℕ), .offsetHi)
    (by simp [Native.aCellRoles, hd])
  refine ⟨?_, ?_⟩ <;> unfold aValR
  · rw [hl]; exact dif_pos h
  · rw [hh]; exact dif_pos h

/-- **The digits of the UseHint slack** at a coefficient. -/
theorem aValR_hintSlackDigits {lo hi : ValueId} (hd : N.hintSlackDigits = [lo, hi]) (h : j < 1024) :
    aValR y program F lo j = ((slN y (Native.fm j h) % 512 : ℕ) : F) ∧
    aValR y program F hi j = ((slN y (Native.fm j h) / 512 : ℕ) : F) := by
  have hl := Native.MldsaNativeHonest.aCellOf_roles (program := program) ((lo : ℕ), .slackLo)
    (by simp [Native.aCellRoles, hd])
  have hh := Native.MldsaNativeHonest.aCellOf_roles (program := program) ((hi : ℕ), .slackHi)
    (by simp [Native.aCellRoles, hd])
  refine ⟨?_, ?_⟩ <;> unfold aValR
  · rw [hl]; exact dif_pos h
  · rw [hh]; exact dif_pos h

end Access

/-! ## UseHint, the norm and the weight at the honest naturals -/

section Facts

variable (y : RingIn msgLen)

/-- **The honest UseHint advice passes** at coefficient `m` (`UseHint.native_complete` at one
digit of base `T^2`), with the honest output bits read from `w1Encode(w1)`
(`NativeAlgebraCircuit.Honest.outputBits_honest`). -/
theorem useHint_ring (F : Type) [Field F] [DecidableEq F] [CharP F _root_.MLDSA.modulus]
    (m : Fin MLDSA44.Native.Params.wDim) :
    MLDSA44.Native.UseHintHolds (((flat (hintBool y.h) m).toNat : ℕ) : F)
      (((flat (wCoeff y.key y.c y.z) m).val : ℕ) : F)
      (flat (fun a b => (advice y F a b).s) m) (((offN y m : ℕ) : F)) (((slN y m : ℕ) : F))
      (outputBits (w1A y F) m) := by
  obtain ⟨hok, -⟩ := UseHint.native_complete (K := F) (γ₂ := γ₂) (B := T * T) (k := 1)
    (r := r1Bits) (by decide) (by decide) (by decide) (by decide)
    (flat (hintBool y.h) m) (flat (wCoeff y.key y.c y.z) m)
  obtain ⟨hle, -, hint, hdec⟩ := UseHint.native_ok_iff.mp hok
  have hbits : outputBits (w1A y F) m =
      (UseHint.honest (K := F) γ₂ (T * T) 1 r1Bits (flat (hintBool y.h) m)
        (flat (wCoeff y.key y.c y.z) m)).bits :=
    MLDSA44.NativeAlgebraCircuit.Honest.outputBits_honest y.key y.c y.z y.h m
  rw [MLDSA44.Native.reconstruct_fin_one, MLDSA44.Native.reconstruct_fin_one] at hint
  rw [MLDSA44.Native.reconstruct_fin_one] at hdec
  rw [hbits]
  exact ⟨hle, hint, hdec⟩

/-- An honest centered `z` coefficient is below `γ₁ − β` in magnitude (Algorithm 8's norm
check, `RingIn.checks`). -/
theorem zCentered_natAbs_lt (j : Fin MLDSA44.Native.Params.nCols) (k : Fin MLDSA44.Native.Params.N) :
    (zCentered y.z j k).natAbs < MLDSA44.Native.Params.normBound :=
  (MLDSA44.natAbs_centeredRepr_le_polyVecNorm y.z j k).trans_lt y.checks.1

theorem zN_le (m : Fin (MLDSA44.Native.Rows.nCols * MLDSA44.Native.Rows.deg)) : zN y m ≤ 261986 := by
  unfold zN flat
  dsimp only
  have := zCentered_natAbs_lt y (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2
  change _ < 130994 at this
  omega

theorem zN_cast (F : Type) [Field F] (m : Fin (MLDSA44.Native.Rows.nCols * MLDSA44.Native.Rows.deg)) :
    ((zN y m : ℕ) : F) = ((flat (zCentered y.z) m : ℤ) : F) + ((130993 : ℕ) : F) := by
  unfold zN flat
  have := zCentered_natAbs_lt y (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2
  change _ < 130994 at this
  have h0 : 0 ≤ zCentered y.z (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 + 130993 := by
    omega
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h0]
  push_cast
  ring

theorem wtN_le : wtN y ≤ 80 := by
  have h := MLDSA44.NativeAlgebraCircuit.Honest.card_hintBool_le y.h y.checks.2.2
  unfold wtN
  rw [Finset.card_filter] at h
  refine le_of_eq_of_le (Finset.sum_congr rfl fun m _ => ?_) h
  cases flat (hintBool y.h) m <;> rfl

theorem offN_lt (m : Fin (MLDSA44.Native.Rows.nRows * MLDSA44.Native.Rows.deg)) : offN y m < 262144 :=
  Nat.mod_lt _ (by norm_num [T])

theorem slN_lt (m : Fin (MLDSA44.Native.Rows.nRows * MLDSA44.Native.Rows.deg)) : slN y m < 262144 :=
  Nat.mod_lt _ (by norm_num [T])

/-- The honest challenge is ternary. -/
theorem c_ternary (k : Fin MLDSA44.Native.Params.N) : y.c k = 0 ∨ y.c k = 1 ∨ y.c k = -1 :=
  MLDSA44.PoP.challenge_ternary _ _ k

end Facts

/-! ## The gadget predicates at an environment reading the honest values -/

section Holds

variable {program : RealizedProgram} [N : MldsaNNames program] [Native.MldsaAAlgebra program]
  {F0 FH : FieldInterp} [QField F0] [HField FH] [hN : Native.MldsaNativeHonest program F0 FH]

set_option hygiene false in
local notation "interp" => mldsaInterpOf F0 FH

open Native.MldsaNativeHonest

/-- **An environment of a native ML-DSA program reads domain `A`'s honest values** of a ring
input: its committed values of domain `A` (`Native.AValues`) read `aValR`, and its bound values
`z`, the offset and the slack read their expressions. -/
structure ReadsA (e : program.Env interp) (y : RingIn msgLen) : Prop where
  /-- The committed values read the honest values. -/
  cells : ∀ v ∈ Native.AValues program, ∀ j < (program.value v).size,
    Native.rdA e v j = aValR y program F0.K v j
  /-- The bound values read their expressions. -/
  bound : ∀ v E, (program.value v).kind = .bound E → v ∈ [(N.z : ℕ), N.hintOffset, N.hintSlack] →
    ∀ j, Native.rdA e v j = program.evalE (program.reader e) 0 E j

variable {y : RingIn msgLen} {e : program.Env interp} (hr : ReadsA e y)
include hr

/-- **A named cell of domain `A` reads its honest value.** -/
theorem ReadsA.cell {v : ValueId} (hv : v ∈ [N.h, N.challengeC, N.signatureW, N.hintW1,
    N.hintNonpositive] ++ N.zDigits ++ N.hintOffsetDigits ++ N.hintSlackDigits) {j : ℕ}
    (hj : j < (program.value v).size) : Native.rdA e v j = aValR y program F0.K v j :=
  hr.cells v (mem_aValuesR hv) j hj

/-- **A digit of a value bound to two digits reads its honest value.** -/
theorem ReadsA.digit {v : ValueId} (hv : v ∈ N.zDigits ++ N.hintOffsetDigits ++ N.hintSlackDigits)
    {m : ℕ} (hm : m < 1024) : Native.rdA e v m = aValR y program F0.K v m := by
  obtain ⟨-, -, -, -, -, -, hs, -⟩ := (Native.MldsaNativeHonest.a_bound (program := program))
  refine hr.cell (by simp only [List.mem_append] at hv ⊢; tauto) (by rw [hs v hv]; exact hm)

/-- **The offset reads its digits' sum**: the honest offset. -/
theorem rdA_hintOffset {m : ℕ} (hm : m < 1024) :
    Native.rdA e N.hintOffset m = ((offN y (Native.fm m hm) : ℕ) : (interp 0).K) := by
  obtain ⟨lo, hi, hd, hk⟩ := (Native.MldsaNativeHonest.offset_kind (program := program))
  rw [hr.bound _ _ hk (by simp), evalE_add, evalE_scale_const, Native.decode_fq6 (by norm_num)]
  change Native.rdA _ lo m + _ * Native.rdA _ hi m = _
  rw [hr.digit (by simp [hd]) hm, hr.digit (by simp [hd]) hm,
    (aValR_hintOffsetDigits y F0.K hd hm).1, (aValR_hintOffsetDigits y F0.K hd hm).2]
  rw [← Nat.cast_mul, ← Nat.cast_add]
  congr 1
  omega

/-- **The slack reads its digits' sum**: the honest slack. -/
theorem rdA_hintSlack {m : ℕ} (hm : m < 1024) :
    Native.rdA e N.hintSlack m = ((slN y (Native.fm m hm) : ℕ) : (interp 0).K) := by
  obtain ⟨lo, hi, hd, hk⟩ := (Native.MldsaNativeHonest.slack_kind (program := program))
  rw [hr.bound _ _ hk (by simp), evalE_add, evalE_scale_const, Native.decode_fq6 (by norm_num)]
  change Native.rdA _ lo m + _ * Native.rdA _ hi m = _
  rw [hr.digit (by simp [hd]) hm, hr.digit (by simp [hd]) hm,
    (aValR_hintSlackDigits y F0.K hd hm).1, (aValR_hintSlackDigits y F0.K hd hm).2]
  rw [← Nat.cast_mul, ← Nat.cast_add]
  congr 1
  omega

/-- **The UseHint output bits read the honest output bits.** -/
theorem bitsA_ring {m : ℕ} (hm : m < 1024) :
    Native.bitsA e m = outputBits (w1A y F0.K) (Native.fm m hm) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h63, -⟩ := (Native.MldsaNativeHonest.a_bound (program := program))
  funext b
  have hb := b.isLt
  change (b : ℕ) < 6 at hb
  unfold Native.bitsA
  rw [hr.cell (by simp) (by rw [h63]; omega), aValR_hintW1 y F0.K (by omega)]
  have e1 : (⟨(6 * m + b) / 6, by change (6 * m + b) / 6 < 4 * 256; omega⟩ :
      Fin (MLDSA44.Native.Rows.nRows * MLDSA44.Native.Rows.deg)) = Native.fm m hm :=
    Fin.ext (by simp only [Native.fm]; omega)
  have e2 : (⟨(6 * m + b) % 6, by change (6 * m + b) % 6 < 6; omega⟩ : Fin mldsa44.r1_bits) = b :=
    Fin.ext (by simp only; omega)
  rw [e1, e2]

theorem w1Bits_bool : ∀ m < 1024, ∀ t < 6,
    Native.rdA e N.hintW1 (6 * m + t) = 0 ∨ Native.rdA e N.hintW1 (6 * m + t) = 1 :=
  fun m hm t ht => by
    have h := congrFun (bitsA_ring hr hm) ⟨t, ht⟩
    unfold Native.bitsA at h
    rw [h]
    unfold outputBits w1A
    exact Falcon512.HashCircuit.wiresOfByteVec_allBool _ _

theorem useHint_at {m : ℕ} (hm : m < 1024) :
    MLDSA44.Native.UseHintHolds (Native.rdA e N.h m) (Native.rdA e N.signatureW m)
      (Native.rdA e N.hintNonpositive m) (Native.rdA e N.hintOffset m) (Native.rdA e N.hintSlack m)
      (Native.bitsA e m) := by
  obtain ⟨-, -, -, -, -, -, -, h59, -, h61, -, h64, -⟩ := (Native.MldsaNativeHonest.a_bound (program := program))
  rw [hr.cell (by simp) (by rw [h59]; exact hm), hr.cell (by simp) (by rw [h61]; exact hm),
    hr.cell (by simp) (by rw [h64]; exact hm), rdA_hintOffset hr hm, rdA_hintSlack hr hm,
    bitsA_ring hr hm, aValR_h y F0.K hm, aValR_signatureW y F0.K hm, aValR_hintNonpositive y F0.K
        hm]
  exact useHint_ring y (interp 0).K (Native.fm m hm)

/-- **`hint.w1_bound` holds** at the honest values. -/
theorem w1bound_ring : program.HoldsWith (program.reader e) (program.predicate N.hintW1Bound).body
    :=
  MLDSA44.hintW1Bound_of _ (w1Bits_bool hr) fun _ hm => (useHint_at hr hm).le

/-- **`hint.decompose` holds** at the honest values. -/
theorem decompose_ring :
    program.HoldsWith (program.reader e) (program.predicate N.hintDecompose).body :=
  MLDSA44.hintDecompose_of (w1Bits_bool hr) fun _ hm => (useHint_at hr hm).decompose

theorem h_bool : ∀ m < 1024, Native.rdA e N.h m = 0 ∨ Native.rdA e N.h m = 1 := fun m hm => by
  obtain ⟨-, -, -, -, -, -, -, h59, -⟩ := (Native.MldsaNativeHonest.a_bound (program := program))
  rw [hr.cell (by simp) (by rw [h59]; exact hm), aValR_h y F0.K hm]
  cases flat (hintBool y.h) (Native.fm m hm) <;> simp

theorem hintNonpositive_bool :
    ∀ m < 1024, Native.rdA e N.hintNonpositive m = 0 ∨ Native.rdA e N.hintNonpositive m = 1 :=
  fun m hm => by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h64, -⟩ := (Native.MldsaNativeHonest.a_bound (program := program))
  rw [hr.cell (by simp) (by rw [h64]; exact hm), aValR_hintNonpositive y F0.K hm]
  change ((MLDSA44.useHintSign γ₂ _).toNat : F0.K) = 0 ∨ ((MLDSA44.useHintSign γ₂ _).toNat : F0.K) = 1
  cases MLDSA44.useHintSign γ₂ _ <;> simp

theorem challengeC_bool :
    ∀ s < 512, Native.rdA e N.challengeC s = 0 ∨ Native.rdA e N.challengeC s = 1 := fun s hs => by
  obtain ⟨-, -, -, -, -, -, -, -, h60, -⟩ := (Native.MldsaNativeHonest.a_bound (program := program))
  rw [hr.cell (by simp) (by rw [h60]; exact hs), aValR_challengeC y F0.K hs]
  unfold cA
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · simp only [h]
    exact (MLDSA44.Native.ternaryBits_bool _).1
  · simp only [h]
    exact (MLDSA44.Native.ternaryBits_bool _).2

theorem offset_nat : ∀ m < 1024, ∃ k : ℕ, k < 262144 ∧ Native.rdA e N.hintOffset m = k :=
  fun m hm => ⟨_, offN_lt y (Native.fm m hm), rdA_hintOffset hr hm⟩

theorem slack_nat : ∀ m < 1024, ∃ k : ℕ, k < 262144 ∧ Native.rdA e N.hintSlack m = k :=
  fun m hm => ⟨_, slN_lt y (Native.fm m hm), rdA_hintSlack hr hm⟩

/-- **`hint.interval` holds** at the honest values. -/
theorem interval_ring :
    program.HoldsWith (program.reader e) (program.predicate N.hintInterval).body :=
  MLDSA44.hintInterval_of _ (w1Bits_bool hr) (h_bool hr) (hintNonpositive_bool hr)
    (offset_nat hr) (slack_nat hr) fun _ hm => (useHint_at hr hm).interval

/-- **`hint.offset` holds** at the honest values. -/
theorem offset_ring :
    program.HoldsWith (program.reader e) (program.predicate N.hintOffsetRange).body :=
  MLDSA44.hintOffsetRange_of _ (offset_nat hr)

/-- **`hint.slack` holds** at the honest values. -/
theorem slack_ring :
    program.HoldsWith (program.reader e) (program.predicate N.hintSlackRange).body :=
  MLDSA44.hintSlackRange_of _ (slack_nat hr)

/-- **The type checks of `A` hold** at the honest values (`h`, `c`, `w1`, the signs). -/
theorem bools_ring {q : ℕ} (hq : q ∈ [(N.hBoolean : ℕ), N.challengeCBoolean, N.hintW1Boolean,
    N.hintNonpositiveBoolean]) :
    program.HoldsWith (program.reader e) (program.predicate q).body := by
  obtain ⟨-, -, -, -, -, -, -, h59, h60, -, h63, h64, -⟩ := (Native.MldsaNativeHonest.a_bound (program := program))
  obtain ⟨b6, b7, b8, b9⟩ := MLDSA44.Native.boolChecks (program := program)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact MLDSA44.boolA_of _ b6 fun j hj => h_bool hr j (h59 ▸ hj)
  · exact MLDSA44.boolA_of _ b7 fun j hj => challengeC_bool hr j (h60 ▸ hj)
  · refine MLDSA44.boolA_of _ b8 fun j hj => ?_
    rw [h63] at hj
    have := w1Bits_bool hr (j / 6) (by omega) (j % 6) (by omega)
    rwa [Nat.div_add_mod] at this
  · exact MLDSA44.boolA_of _ b9 fun j hj => hintNonpositive_bool hr j (h64 ▸ hj)

/-- **`z` reads its centered coefficient** at the honest values. -/
theorem rdA_z {m : ℕ} (hm : m < 1024) :
    Native.rdA e N.z m = ((flat (zCentered y.z) (Native.fmz m hm) : ℤ) : (interp 0).K) := by
  obtain ⟨lo, hi, hd, hk⟩ := (Native.MldsaNativeHonest.z_kind (program := program))
  rw [hr.bound _ _ hk (by simp), evalE_add, evalE_add, evalE_scale_const, evalE_scale_const,
    Native.decode_fq6 (by norm_num), Native.decode_fq6 (by norm_num)]
  change Native.rdA _ lo m + _ * Native.rdA _ hi m + _ * Native.rdA _ N.normZOffset m = _
  rw [hr.digit (by simp [hd]) hm, hr.digit (by simp [hd]) hm, MLDSA44.Native.rdA_normZOffset _ hm,
    (aValR_zDigits y F0.K hd hm).1, (aValR_zDigits y F0.K hd hm).2]
  have hz := zN_cast y F0.K (Native.fmz m hm)
  have hd : ((zN y (Native.fmz m hm) % 512 : ℕ) : (interp 0).K) + ((512 : ℕ) : (interp 0).K) *
      ((zN y (Native.fmz m hm) / 512 : ℕ) : (interp 0).K) = ((zN y (Native.fmz m hm) : ℕ) : (interp 0).K) := by
    rw [← Nat.cast_mul, ← Nat.cast_add]
    congr 1
    omega
  have hq : ((8380417 : ℕ) : (interp 0).K) = 0 := CharP.cast_eq_zero _ _
  push_cast at hz hd hq ⊢
  linear_combination hd + hz + 130993 * hq

/-- **`norm.z` holds** at the honest values. -/
theorem norm_ring : program.HoldsWith (program.reader e) (program.predicate N.normZ).body :=
  MLDSA44.normZ_of _ fun m hm => ⟨zN y (Native.fmz m hm), by
    have := zN_le y (Native.fmz m hm); omega, by rw [rdA_z hr hm, zN_cast]⟩

/-- **`hint_weight.weight` holds** at the honest values. -/
theorem weight_ring : program.HoldsWith (program.reader e) (program.predicate N.hintWeight).body :=
    by
  obtain ⟨-, -, -, -, -, -, -, h59, -⟩ := (Native.MldsaNativeHonest.a_bound (program := program))
  refine MLDSA44.hintWeight_of _ ⟨wtN y, by have := wtN_le y; omega, ?_⟩
  unfold wtN
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [hr.cell (by simp) (by rw [h59]; exact t.isLt), aValR_h y F0.K t.isLt]
  rfl

/-- **Domain `A`'s gadget predicates hold** at an environment reading the honest values: the
predicates of `MldsaNNames.aGadgetSourcePreds`. -/
theorem aPreds_ring {q : PredId} (hq : q ∈ N.aGadgetSourcePreds) :
    program.HoldsWith (program.reader e) (program.predicate q).body := by
  rw [MldsaNNamesFacts.aGadgetSourcePreds_eq] at hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact w1bound_ring hr
  · exact decompose_ring hr
  · exact interval_ring hr
  · exact bools_ring hr (by simp)
  · exact bools_ring hr (by simp)
  · exact bools_ring hr (by simp)
  · exact bools_ring hr (by simp)
  · exact norm_ring hr
  · exact offset_ring hr
  · exact slack_ring hr
  · exact weight_ring hr

end Holds

end GordieHowe.MLDSA44.Ring.Native
