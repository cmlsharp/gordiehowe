-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.HonestA
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.HonestCore
public import GordieHoweCerts.Applications.MLDSA44.Ring.Native.Frontend.Readings
public import GordieHowe.Language.Completeness.Roles

@[expose] public section

/-!
# GordieHowe: the honest values of the native ML-DSA-44 ring programs

The honest committed values of a native ML-DSA-44 ring program (`MLDSA44.Ring.Native.ROMParams`,
`MLDSA44.Ring.Native.QROMParams`; C++ `lib/gordiehowe/examples/rings/mldsa_ring_testing.h`,
`ring_witness`) on an honest input (`GordieHowe.MLDSA44.Ring.RingIn`), and the parts of its source program
the native ML-DSA program's predicates give through the renaming
(`GordieHowe.MLDSA44.Ring.Native.MldsaRingEmbed`).

* **The program facts** (`MldsaRingHonest`, decided per program): the inverse of the renaming on
  the values it holds (`inv`), the member's values outside its image, and the classes of the
  values the honest values are read through.
* **The honest values** (`honestVal`): `member.a_hat` and `member.t1` the signer's key's row
  (`keyEntry`), `member.mu` the bits of the signer's `μ` (`muBitNat` of `RingIn.mu`), the index
  bits the signer's position's, `signature.Q` the rows' quotients (`qHon`); at every value the renaming holds, the native program's honest
  value at the ring input (`natVal`: domain `A`'s `aValR`, domain `H`'s core `hValCore`).
* **The native program's view** (`readsCells_pull`, `readsA_pull`): at the source environment of
  the honest values, the environment read as the native program's (`pull`) reads the native
  honest values on the held values and `0` on the other committed values, so domain `A`'s gadgets
  and domain `H`'s core hold there (`aPreds_ring`, `hPreds_core`), and by the renaming's
  correspondences (`holdsAt_pullEnv`, `holdsAt_pullEnv_body`) so do the ring's predicates
  (`aSource_holds`, `core_holds`).
-/

namespace GordieHowe.MLDSA44.Ring.Native

open GordieHowe.Bits RealizedProgram

set_option linter.unusedSectionVars false

variable {msgLen : ℕ}

set_option hygiene false in
local notation "nat" => MldsaRingEmbed.nat program

set_option hygiene false in
local notation "σ" => MldsaRingEmbed.σ program

set_option hygiene false in
local notation "ringV" => MldsaRingEmbed.V program

set_option hygiene false in
local notation "ringR" => MldsaRingEmbed.R program

set_option hygiene false in
local notation "predMap" => MldsaRingEmbed.pred program

set_option hygiene false in
local notation "vA" => (RN.memberAHat : ℕ)

set_option hygiene false in
local notation "vT" => (RN.memberT1 : ℕ)

set_option hygiene false in
local notation "vI" => (TableSelect.shape program).idx

set_option hygiene false in
local notation "vMu" => (RN.memberMu : ℕ)

set_option hygiene false in
local notation "vQ" => (RN.signatureQ : ℕ)

set_option hygiene false in
local notation "NN" => MldsaRingEmbed.natNames (program := program)

/-! ## The program facts -/

/-- **The program facts of a native ML-DSA-44 ring program's honest values** (decided per
program): the inverse of the renaming on the values it holds, the member's values outside the
renaming's image and distinct, the held committed values committed in the ring program, domain
`H`'s core and domain `A`'s values held, the native bound values' expressions of held values, and
the ring's bound values read committed values and constants. -/
class MldsaRingHonest (program : RealizedProgram) [RN : MldsaRingNNames program]
    [MldsaRingEmbed program] [MldsaRingRelation program]
    [MldsaRingStmt program] [TableSelect program] [MldsaRingFront program] where
  /-- The inverse of the renaming on the held values. -/
  inv : ℕ → ℕ
  /-- `inv` inverts the renaming on `ringV`. -/
  inv_val : ∀ u ∈ ringV, inv ((σ).val u) = u
  /-- The member's values are no renamed values. -/
  member_ne : ∀ u ∈ ringV, ∀ v ∈ [vA, vT, vMu, vI, vQ], (σ).val u ≠ v
  /-- The member's values are distinct. -/
  member_nodup : [vA, vT, vMu, vI, vQ].Nodup
  /-- The member's values are committed values of field `0`. -/
  memberCells : ∀ v ∈ [vA, vT, vMu, vI, vQ], program.privCellB v = true ∧ program.valueField v = 0
  /-- The held committed values are committed values of the ring program. -/
  privCell : ∀ u ∈ ringV, (nat).privCellB u = true → program.privCellB ((σ).val u) = true
  /-- Domain `H`'s core hash values are held. -/
  coreV : (((NN).w1Words : ℕ) ∈ ringV ∧ ((NN).muOutWords : ℕ) ∈ ringV) ∧ ∀ p : Fin 10, (p : ℕ) ≠ 0 →
    ∀ t : Fin 24, (NN).wordsVal p t ∈ ringV
  /-- SampleInBall's cells are held. -/
  selV : ∀ u ∈ [(NN).selectJ, (NN).selectThresholdWords, (NN).memReadValue, (NN).memReadOrigin,
    (NN).memCEnc, (NN).memFinalOrigin, (NN).memUnit, (NN).memOrigin], (u : ℕ) ∈ ringV
  /-- Domain `A`'s values are held. -/
  aV : ∀ u ∈ Native.AValues nat ++ [((NN).z : ℕ), (NN).hintOffset, (NN).hintSlack], u ∈ ringV
  /-- The native bound values of domain `A` read held values through no shared expression. -/
  boundExprs : ([((NN).z : ℕ), (NN).hintOffset, (NN).hintSlack] : List ℕ).all (fun u =>
    match ((nat).value u).kind with
    | .bound E => E.opsFree && E.directNodes.all (· ∈ ringV) && E.refs.isEmpty
    | _ => true) = true
  /-- Every value bound to its digits reads committed values and constants. -/
  bound : ∀ v < program.values.length, program.BoundOk v
  /-- The crossing's `y` has `7168` coordinates. -/
  lenRight : program.exprLen (.ref RN.macEqualRight) = 7168
  /-- Every cross-field `equal` crosses `mac.equal`'s left operand of domain `H` and its right of
  domain `A`. -/
  crossOperands : program.crossOperandsB RN.domainH (.ref RN.macEqualLeft) RN.domainA
    (.ref RN.macEqualRight) = true

/-! ## The honest quotients -/

/-- **Coefficient `t` of a polynomial**, `0` past `256`. -/
def cf (f : _root_.MLDSA.Rq) (t : ℕ) : _root_.MLDSA.Coeff :=
  if h : t < 256 then MLDSA44.coeff f ⟨t, h⟩ else 0

theorem cf_get (f : _root_.MLDSA.Rq) : ∀ t (ht : t < 256), cf f t = f.get ⟨t, ht⟩ := fun t ht => by
  unfold cf
  rw [dif_pos ht, MLDSA44.coeff_apply]

section Quot

variable {K : Type*} [Field K] (y : RingIn msgLen)

/-- Block `(i, j)` of the signer's `Â` at `k`, in a field (`keyEntry`). -/
def aKey (i j k : ℕ) : K := ((keyEntry y.key (i * 1024 + (j * 256 + k)) : ℕ) : K)

/-- Row `i` of the signer's `NTT(2^d · t1)` at `k`, in a field (`keyEntry` from `4096`). -/
def tKey (i k : ℕ) : K := ((keyEntry y.key (4096 + (i * 256 + k)) : ℕ) : K)

/-- Coefficient `t` of the signature's `z_j`, in a field. -/
def zKey (j : Fin 4) (t : ℕ) : K := (((cf (y.z.get j) t).val : ℕ) : K)

/-- Coefficient `t` of the challenge polynomial, in a field. -/
def cKey (t : ℕ) : K :=
  (((cf (MLDSA44.ofCoeff fun k => (y.c k : _root_.MLDSA.Coeff)) t).val : ℕ) : K)

/-- **The honest quotient of row `i`** at `t` (`signature.Q`, ψ the root): the high half of
`Σ_j A_ij z_j − T_i c`, `A_ij`, `T_i` the inverse transforms of the signer's `â_ij`, `t̂_i`
(`Ops.high`), so that row `i`'s polynomial is `(X^256 + 1)`-free. -/
def qHon (ψ : K) (i t : ℕ) : K :=
  ∑ j : Fin 4, Ops.high 256 (Ops.inverseNtt 256 ψ (aKey y i j)) (zKey y j) t -
    Ops.high 256 (Ops.inverseNtt 256 ψ (tKey y i)) (cKey y) t

/-- **The inverse transform stays in a subfield** holding the root and the input. -/
theorem inverseNtt_mem (S : Subfield K) {n : ℕ} {ψ : K} (hψ : ψ ∈ S) {a : ℕ → K}
    (ha : ∀ m, a m ∈ S) (t : ℕ) : Ops.inverseNtt n ψ a t ∈ S := by
  unfold Ops.inverseNtt
  split_ifs
  · exact mul_mem (inv_mem (natCast_mem S n))
      (sum_mem fun m _ => mul_mem (ha m) (pow_mem (inv_mem hψ) _))
  · exact zero_mem S

/-- **The high half stays in a subfield** holding its operands. -/
theorem high_mem (S : Subfield K) {n : ℕ} {a b : ℕ → K} (ha : ∀ m, a m ∈ S) (hb : ∀ m, b m ∈ S)
    (t : ℕ) : Ops.high n a b t ∈ S := by
  unfold Ops.high
  refine sum_mem fun i _ => sum_mem fun k _ => ?_
  split_ifs
  · exact mul_mem (ha _) (hb _)
  · exact zero_mem S

/-- **The honest quotients lie in a subfield** holding the root. -/
theorem qHon_mem (S : Subfield K) {ψ : K} (hψ : ψ ∈ S) (i t : ℕ) : qHon y ψ i t ∈ S :=
  sub_mem (sum_mem fun j _ => high_mem S (inverseNtt_mem S hψ fun _ => natCast_mem S _)
      (fun _ => natCast_mem S _) t)
    (high_mem S (inverseNtt_mem S hψ fun _ => natCast_mem S _) (fun _ => natCast_mem S _) t)

end Quot

/-! ## The honest values -/

section Values

variable {program : RealizedProgram} [RN : MldsaRingNNames program] [MldsaRingEmbed program]
  [MldsaRingRelation program]
  [MldsaRingStmt program] [TableSelect program] [MldsaRingFront program] [MldsaRingHonest program]
  {F0 FH : FieldInterp} [HField FH]
  [MldsaHHonest nat] [MldsaHShuffle nat] [MldsaHSelHonest nat] [MldsaHConsts nat FH]

set_option hygiene false in
local notation "interp" => mldsaInterpOf F0 FH

variable (program F0 FH) in
/-- **The native program's honest values at a ring input**: domain `A`'s (`aValR`) on
`Native.AValues`, domain `H`'s core (`hValCore`) elsewhere. -/
-- spec-side
noncomputable def natVal (y : RingIn msgLen) (u j : ℕ) : (interp ((nat).valueField u)).K :=
  if u ∈ Native.AValues nat then castElt (a := 0) (aValR y nat F0.K u j) else hValCore nat F0 FH y u
      j

variable (program F0 FH) in
/-- **The honest committed values of a native ML-DSA-44 ring program** on an honest input:
`member.a_hat` the signer's `Â` (`keyEntry`, coordinates below `4096`), `member.t1` its
`NTT(2^d · t1)` (`keyEntry` from `4096`), `member.mu` the bits of the signer's `μ`, the index bits
the bits of the signer's position, `signature.Q` the rows' quotients by `X^256 + 1` (`qHon`, row
`j / 255`, coefficient `j % 255`); at the renamed value of every held native value its native
honest value (`natVal`); `0` elsewhere (the realization's values are generated,
`RealizedProgram.genCommitted`).

Running time: one `ExpandA` and four NTTs of the signer's key, twenty inverse NTTs and twenty
schoolbook products for the quotients, `μ = H(tr ‖ M′)`, and the time of
`natVal` (`aValR` and `hValCore`). This running time is argued here, not proved in Lean. -/
-- spec-side
noncomputable def honestVal (y : RingIn msgLen) (v j : ℕ) : (interp (program.valueField v)).K :=
  if v = vA then castElt (a := 0) (if j < 4096 then ((keyEntry y.key j : ℕ) : (interp 0).K) else 0)
  else if v = vT then castElt (a := 0) ((keyEntry y.key (4096 + j) : ℕ) : (interp 0).K)
  else if v = vMu then castElt (a := 0) ((muBitNat y.mu j : ℕ) : (interp 0).K)
  else if v = vI then castElt (a := 0) ((y.w.idx / 2 ^ j % 2 : ℕ) : (interp 0).K)
  else if v = vQ then castElt (a := 0) (qHon y ((interp 0).decode 1753) (j / 255) (j % 255))
  else if MldsaRingHonest.inv program v ∈ ringV ∧ (σ).val (MldsaRingHonest.inv program v) = v then
    castElt (natVal program F0 FH y (MldsaRingHonest.inv program v) j)
  else 0

/-- A cast of a value at two equal identifiers. -/
theorem castElt_dep {I : Interp} {g : ℕ → ℕ} (f : ∀ n, (I (g n)).K) {a b c : ℕ} (h : a = b) :
    (castElt (f a) : (I c).K) = castElt (f b) := by
  subst h
  rfl

/-- **A held value's renamed value reads its native honest value.** -/
theorem honestVal_held (y : RingIn msgLen) {u : ℕ} (hu : u ∈ ringV) (j : ℕ) :
    honestVal program F0 FH y ((σ).val u) j = castElt (natVal program F0 FH y u j) := by
  have hne := MldsaRingHonest.member_ne (program := program) u hu
  have hinv := MldsaRingHonest.inv_val (program := program) u hu
  unfold honestVal
  rw [if_neg (hne _ (by simp)), if_neg (hne _ (by simp)), if_neg (hne _ (by simp)),
    if_neg (hne _ (by simp)), if_neg (hne _ (by simp)), if_pos ⟨by rw [hinv]; exact hu, by rw [hinv]⟩]
  exact castElt_dep (I := interp) (fun n => natVal program F0 FH y n j) hinv

end Values

/-! ## The native program's view of the source environment -/

/-- **A renamed bound value is bound to the renamed expression.** -/
theorem kindCorr_bound {σ' : Renaming} {E : Expr} {k' : Kind}
    (h : σ'.kindCorr (.bound E) k' = true) : k' = .bound (σ'.expr E) := by
  cases k' <;> simp [Renaming.kindCorr, Renaming.kind?] at h ⊢
  exact (Expr.eq_of_beq h).symm

/-- **A core hash value is a round's words of permutations `1 … 9`, or `w1`'s or `μ`'s words.** -/
theorem coreHashB_cases {prog : RealizedProgram} {N : MldsaNNames prog} {v : ℕ}
    (h : coreHashB N v = true) :
    v = N.w1Words ∨ v = N.muOutWords ∨ ∃ p : Fin 10, (p : ℕ) ≠ 0 ∧ ∃ t : Fin 24, N.wordsVal p t = v
        := by
  unfold coreHashB at h
  simp only [Bool.or_eq_true, beq_iff_eq] at h
  rcases h with (h | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · right; right
    revert h
    rcases hw : N.wordsOwner? v with _ | ⟨p, t⟩
    · simp
    · intro hp
      refine ⟨p, by simpa using hp, t, ?_⟩
      have := List.find?_some hw
      simpa using this

/-- A cast of an expression's value between two equal fields is its value there. -/
theorem castElt_evalE_of_eq {I : Interp} {ir : RealizedProgram} {rd : ir.Valuation I} {Ex : Expr}
    {j f g : ℕ} (h : f = g) : (castElt (ir.evalE rd f Ex j) : (I g).K) = ir.evalE rd g Ex j := by
  subst h
  exact castElt_self _

section Source

variable {program : RealizedProgram} [RN : MldsaRingNNames program] [MldsaRingEmbed program]
  [MldsaRingRelation program]
  [MldsaRingStmt program] [TableSelect program] [MldsaRingFront program] [MldsaRingHonest program]
  {F0 FH : FieldInterp} [QField F0] [HField FH] [Native.MldsaAAlgebra nat] [hN : Native.MldsaNativeHonest nat F0 FH]
  [MldsaHHonest nat] [MldsaHShuffle nat] [MldsaHSelHonest nat] [MldsaHConsts nat FH]
  [MldsaHNativeData FH]

set_option hygiene false in
local notation "interp" => mldsaInterpOf F0 FH

variable (y : RingIn msgLen) (x : program.Valuation interp) (c : ∀ k, (program.layout interp).Ch k)
  (π : (program.layout interp).Pads)

set_option hygiene false in
local notation "E" => program.srcEnv interp x (honestVal program F0 FH y) c π

include hN in
/-- **A native value of field `1` is no value of domain `A`.** -/
theorem not_aValues_of_field {u : ℕ} (hf : (nat).valueField u = 1) : u ∉ Native.AValues nat :=
  fun h => by
    have := (Native.MldsaNativeHonest.a_cells (program := nat) (F0 := F0) (FH := FH) u h).2
    omega

/-- **A held committed value reads its native honest value** in the environment read as the
native program's. -/
theorem reader_held {u : ℕ} (hu : u ∈ ringV) (hp : (nat).privCellB u = true) {j : ℕ}
    (hj : j < ((nat).value u).size) :
    (nat).reader (pull E) u j = natVal program F0 FH y u j := by
  obtain ⟨-, -, hf, hsz, -⟩ := (MldsaRingEmbed.embedding (program := program)).vals u hu
  rw [reader_pull E hu j, reader_srcEnv_of_privCellB x _ c π
    (MldsaRingHonest.privCell u hu hp) (by rw [hsz]; exact hj), honestVal_held y hu j]
  exact castElt_castElt_of_eq hf.symm _

/-- **A committed value not held reads `0`** in the environment read as the native program's. -/
theorem reader_unheld {u : ℕ} (hu : u ∉ ringV) (hk : ((nat).value u).kind = .priv) (j : ℕ) :
    (nat).reader (pull E) u j = 0 := by
  rw [reader_of_priv _ hk]
  simp [pull, pullEnv, hu]

variable (program F0 FH) in
/-- **The native program's honest valuation** at a ring input: `natVal` on the held values, `0`
elsewhere. -/
-- spec-side
noncomputable def valN (u j : ℕ) : (interp ((nat).valueField u)).K :=
  if u ∈ ringV then natVal program F0 FH y u j else 0

/-- **The environment read as the native program's reads the native honest valuation** on its
committed values of domain `H`. -/
theorem readsCells_pull : (nat).ReadsCells 1 (pull E) (valN program F0 FH y) := by
  intro u j hp _ hj
  unfold valN
  by_cases hu : u ∈ ringV
  · rw [if_pos hu]
    exact reader_held y x c π hu hp hj
  · rw [if_neg hu]
    exact reader_unheld y x c π hu (kind_of_privCellB hp) j

/-- **The environment read as the native program's reads domain `A`'s honest values.** -/
theorem readsA_pull : ReadsA (pull E) y where
  cells u hA j hj := by
    obtain ⟨hp, hf⟩ := Native.MldsaNativeHonest.a_cells (program := nat) u hA
    have hu := MldsaRingHonest.aV (program := program) u (List.mem_append_left _ hA)
    unfold Native.rdA
    rw [evalE_leaf, reader_held y x c π hu hp hj]
    unfold natVal
    rw [if_pos hA]
    exact castElt_castElt_of_eq hf.symm _
  bound u Ex hk hu j := by
    have huV := MldsaRingHonest.aV (program := program) u (List.mem_append_right _ hu)
    have hb := List.all_eq_true.1 (MldsaRingHonest.boundExprs (program := program)) u hu
    rw [hk] at hb
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, List.isEmpty_iff] at hb
    obtain ⟨⟨hop, hnodes⟩, hrefs⟩ := hb
    obtain ⟨-, hl', hf, -, -, -, hkc, -⟩ := (MldsaRingEmbed.embedding (program := program)).vals u huV
    rw [hk] at hkc
    have hk' := kindCorr_bound hkc
    have key : (nat).reader (pull E) u j =
        (nat).evalE ((nat).reader (pull E)) ((nat).valueField u) Ex j := by
      rw [reader_pull E huV j, reader_bindAsg_of_boundOk MldsaRingHonest.bound rfl hl' hk',
        evalE_rename (MldsaRingEmbed.embedding (program := program)) E hop hnodes
          (by simp [hrefs])]
      exact castElt_evalE_of_eq hf
    have hf0 : (nat).valueField u = 0 := by
      obtain ⟨h57, h64, h65, -⟩ := Native.MldsaNativeHonest.a_bound (program := nat)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl <;> assumption
    unfold Native.rdA
    rw [evalE_leaf, key]
    exact castElt_evalE_of_eq hf0

/-- **The native honest valuation at the core's hash values is `hashValCore`.** -/
theorem valN_hash : ∀ v, coreHashB (NN) v = true →
    valN program F0 FH y v = hashValCore (program := nat) (F0 := F0) (FH := FH) y v := by
  intro v hv
  obtain ⟨hw, -⟩ := MldsaHHonest.wordsOwner_checks (program := nat)
  have hmem : v ∈ ringV ∧ v ∉ Native.AValues nat ∧ MLDSA44.IsHashValue (program := nat) v := by
    rcases coreHashB_cases hv with rfl | rfl | ⟨p, hp, t, rfl⟩
    · exact ⟨(MldsaRingHonest.coreV (program := program)).1.1,
        not_aValues_of_field (MldsaHHonest.w1_view (program := nat)).2.2.2.1, by
        unfold MLDSA44.IsHashValue; simp⟩
    · exact ⟨(MldsaRingHonest.coreV (program := program)).1.2,
        not_aValues_of_field (MldsaHHonest.muOut_view (program := nat)).2.2.2.1, by
        unfold MLDSA44.IsHashValue; simp⟩
    · refine ⟨(MldsaRingHonest.coreV (program := program)).2 p hp t,
        not_aValues_of_field (MldsaHHonest.words_checks (program := nat) p t).2.2.2.1, ?_⟩
      unfold MLDSA44.IsHashValue
      simp [hw p t]
  funext j
  unfold valN natVal hValCore
  rw [if_pos hmem.1, if_neg hmem.2.1, if_pos hmem.2.2]

/-- **The native honest valuation at a held value of domain `H`'s core outside the hash** is
`hValCore`. -/
theorem valN_core {v : ℕ} (hv : v ∈ [((NN).selectJ : ℕ), (NN).selectThresholdWords,
    (NN).memReadValue, (NN).memReadOrigin, (NN).memCEnc, (NN).memFinalOrigin, (NN).memUnit,
    (NN).memOrigin]) (hf : (nat).valueField v = 1) :
    valN program F0 FH y v = hValCore nat F0 FH y v := by
  have hs : ∃ u ∈ [(NN).selectJ, (NN).selectThresholdWords, (NN).memReadValue, (NN).memReadOrigin,
      (NN).memCEnc, (NN).memFinalOrigin, (NN).memUnit, (NN).memOrigin], (u : ℕ) = v := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left,
        exists_false]
    rcases hv with h | h | h | h | h | h | h | h <;> simp [h]
  obtain ⟨u, hu, rfl⟩ := hs
  funext j
  unfold valN natVal
  rw [if_pos (MldsaRingHonest.selV (program := program) u hu), if_neg (not_aValues_of_field hf)]

theorem valN_selectJ : ∀ n < 312, castElt (b := 1) (valN program F0 FH y (NN).selectJ n) =
    jFR (K := FH.K) y n := by
  intro n _
  obtain ⟨n7, -, -⟩ := MldsaHSelHonest.cells_notHash (program := nat)
  have h7 := (MldsaHSelHonest.sel_cells (program := nat)).2.2.2.2.2.2.2.2.2.2.1
  rw [valN_core y (by simp) h7]
  unfold hValCore
  rw [if_neg n7, if_pos rfl]
  exact castElt_castElt_of_eq h7.symm _

theorem valN_selectThresholdWords : ∀ w < 99,
    castElt (b := 1) (valN program F0 FH y (NN).selectThresholdWords w) =
      packWord (FH := FH) (lowFR (K := FH.K) y) w := by
  intro w _
  obtain ⟨-, n8, -⟩ := MldsaHSelHonest.cells_notHash (program := nat)
  have h8 := (MldsaHSelHonest.sel_cells (program := nat)).2.2.2.1
  rw [valN_core y (by simp) h8]
  unfold hValCore
  rw [if_neg n8, if_neg (MldsaHSelHonest.selCells_ne (program := nat)).1, if_pos rfl]
  exact castElt_castElt_of_eq h8.symm _

theorem valN_mem : ∀ v, v ∈ [((NN).memReadValue : ℕ), (NN).memReadOrigin, (NN).memCEnc,
    (NN).memFinalOrigin, (NN).memUnit, (NN).memOrigin] → ∀ n < ((nat).value v).size,
    castElt (b := 1) (valN program F0 FH y v n) = memFR nat F0 FH y v n := by
  intro v hv n _
  obtain ⟨-, -, nm⟩ := MldsaHSelHonest.cells_notHash (program := nat)
  obtain ⟨-, ns⟩ := MldsaHSelHonest.selCells_ne (program := nat)
  have hf := (MldsaHSelHonest.mem_cells (program := nat)).1 v hv
  rw [valN_core y (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv ⊢; tauto) hf.2]
  unfold hValCore
  rw [if_neg (nm v hv), if_neg (ns v hv).1, if_neg (ns v hv).2, if_pos hv]
  exact castElt_castElt_of_eq hf.2.symm _

/-- **Domain `H`'s core holds at the honest values**: ring predicate `predMap k` for every native
predicate `k` of the core's run (`MldsaNNames.corePreds`), by the renaming
(`MldsaRingEmbed.hPredCorr`, `holdsAt_pullEnv`) at the native core's honest values
(`hPreds_core`). -/
theorem core_holds {k : ℕ} (h1 : ((NN).corePreds.lo : ℕ) ≤ k) (h2 : k ≤ (NN).corePreds.hi) :
    program.HoldsAt E (program.predicate (predMap k)).body :=
  (holdsAt_pullEnv (MldsaRingEmbed.embedding (program := program)) E
    (MldsaRingEmbed.hPredCorr k h1 h2).1).2
    (hPreds_core y (readsCells_pull y x c π) (valN_hash y) (valN_selectJ y)
      (valN_selectThresholdWords y) (valN_mem y) h1 h2)

/-- **Domain `A`'s gadgets hold at the honest values**: ring predicate `predMap k` for every
native predicate `k` of domain `A`'s gadget source predicates
(`MldsaNNames.aGadgetSourcePreds`), by the renaming (`MldsaRingEmbed.aPredCorr`,
`holdsAt_pullEnv_body`) at domain `A`'s honest values (`aPreds_ring`). -/
theorem aSource_holds {k : PredId} (hk : k ∈ (NN).aGadgetSourcePreds) :
    program.HoldsAt E (program.predicate (predMap k)).body :=
  (holdsAt_pullEnv_body (MldsaRingEmbed.embedding (program := program)) E
    (MldsaRingEmbed.aPredCorr k hk).1).2
    (aPreds_ring (readsA_pull y x c π) hk)

/-- **SampleInBall's second draw holds at the honest values**: ring predicate `predMap k` for
every native predicate `k` of the second draw (`MldsaNNames.secondDrawPreds`; none at the V1
profiles), by the renaming (`MldsaRingEmbed.copyCorr`, `holdsAt_pullEnv`) at the native copies'
honest values (`copies_core`, at the native program's copies `MldsaNativeHonest.copies`). -/
theorem copy_holds {k : PredId} (hk : k ∈ (NN).secondDrawPreds) :
    program.HoldsAt E (program.predicate (predMap k)).body := by
  haveI := hN.copies
  exact (holdsAt_pullEnv (MldsaRingEmbed.embedding (program := program)) E
    (MldsaRingEmbed.copyCorr k (List.mem_map_of_mem hk)).1).2
    (copies_core y (readsCells_pull y x c π) (valN_hash y) (valN_selectJ y)
      (valN_selectThresholdWords y) (valN_mem y) hk)

end Source

end GordieHowe.MLDSA44.Ring.Native
