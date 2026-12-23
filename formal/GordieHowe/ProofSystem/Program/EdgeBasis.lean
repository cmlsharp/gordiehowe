-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.EdgeBasis
public import GordieHowe.ProofSystem.GKR.Codes
public import GordieHowe.ProofSystem.Program.FieldPackingGeneric
public import GordieHowe.Foundations.Fields.BinarySpreadBasis

@[expose] public section

/-!
# GordieHowe: the packing edge of an exported stage basis

A program's plan carries, for each packing edge `F_{p^m} <d F_{p^(m d)}` of a field, the basis `β`
of the stage and its trace-dual basis `δ` as the compiler computed them
(`lib/gordiehowe/compiler/stage.h`, `PackingStage`), as codes of the field. Read through a
homomorphism of the field's code arithmetic (`GKR.Fold.CodeArith.Hom`), a passing check
`EdgeBasis.edgeBasisOkB` makes them a stage basis of the edge (`EdgeBasis.stageBasis`), and with
the masks of the edge's mode (`EdgeBasis.edgeMasks?`) an edge kit (`EdgeBasis.kit`).

The code-level facts:

* `pow_hom`, `frob_hom`: the powers and the Frobenius `x ↦ x^(p^m)` on codes decode to the field's;
* `orbit_hom`: an orbit decodes to `φ^k(x)` for `k < d`, its end to `φ^d(x)`;
* `dot_orbit_hom`: the sum of the products of two orbits decodes to `Tr(x y)`.
-/

namespace GordieHowe.EdgeBasis

open GKR.Fold RelativePacking PackingStage RealizedProgram Export

section Hom

variable {K : Type*} [Field K] {ar : CodeArith} {κ : ℕ → K} (h : ar.Hom κ) {p : ℕ}
include h

theorem powAux_hom : ∀ (fuel acc b e : ℕ),
    κ (powAux ar fuel acc b e) = κ acc * κ b ^ (e % 2 ^ fuel)
  | 0, acc, b, e => by simp [powAux, Nat.mod_one]
  | fuel + 1, acc, b, e => by
    rw [powAux, powAux_hom fuel, h.mul b b, pow_succ', Nat.mod_mul, pow_add, pow_mul, ← sq]
    cases hb : Nat.beq (e % 2) 1
    · have : e % 2 = 0 := by
        have := Nat.mod_two_eq_zero_or_one e
        have := Nat.ne_of_beq_eq_false hb
        omega
      simp [this]
    · have : e % 2 = 1 := Nat.eq_of_beq_eq_true hb
      simp [this, h.mul, mul_assoc]

theorem pow_hom (x e : ℕ) : κ (pow ar x e) = κ x ^ e := by
  rw [pow, powAux_hom h, h.one, one_mul, Nat.mod_eq_of_lt Nat.lt_log2_self]

theorem frob_hom : ∀ (m x : ℕ), κ (frob ar p m x) = κ x ^ p ^ m
  | 0, x => by simp [frob]
  | m + 1, x => by rw [frob, frob_hom m, pow_hom h, ← pow_mul, pow_succ']

variable [ExpChar K p]

theorem orbit_hom (m : ℕ) : ∀ (k x : ℕ),
    (orbit ar p m k x).1.map κ = List.ofFn (fun i : Fin k => phi p m i (κ x)) ∧
      κ (orbit ar p m k x).2 = phi p m k (κ x)
  | 0, x => by simp [orbit, phi_def]
  | k + 1, x => by
    obtain ⟨h1, h2⟩ := orbit_hom m k (frob ar p m x)
    simp only [orbit, List.map_cons, h1, List.ofFn_succ, Fin.val_zero, Fin.val_succ, h2,
      frob_hom h, phi_def, mul_zero, pow_zero, pow_one, List.cons.injEq, true_and]
    refine ⟨List.ofFn_inj.2 (funext fun i => ?_), ?_⟩ <;>
      rw [← pow_mul, ← pow_add] <;> ring_nf

/-- **The sum of the products of two orbits is the trace of the product.** -/
theorem dot_orbit_hom (m : ℕ) : ∀ (d x y : ℕ),
    κ (dot ar (orbit ar p m d x).1 (orbit ar p m d y).1) = relTrace p m d (κ x * κ y)
  | 0, x, y => by simp [orbit, dot, relTrace, h.zero]
  | d + 1, x, y => by
    simp only [orbit, dot, h.add, h.mul, dot_orbit_hom m d, relTrace, Fin.sum_univ_succ,
      Fin.val_zero, phi_zero, Fin.val_succ, frob_hom h]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [phi_def, ← mul_pow, ← pow_mul, ← pow_add]
    ring_nf

/-- **A closing orbit's element lies in `F_{p^(m d)}`.** -/
theorem mem_of_closes {m d x : ℕ} (hd : 0 < d) (hc : closesB (orbit ar p m d x) = true) :
    κ x ∈ fixedField K p (m * d) := by
  obtain ⟨d, rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  have h2 := (orbit_hom (p := p) h m (d + 1) x).2
  have hx : (orbit ar p m (d + 1) x).1.headD 0 = x := by simp [orbit]
  rw [closesB, hx] at hc
  rw [Nat.eq_of_beq_eq_true hc, phi_def] at h2
  rw [mem_fixedField_iff_pow]
  exact h2.symm

end Hom

/-! ## The stage basis of a passing check -/

section Basis

variable {K : Type*} [Field K] {ar : CodeArith} {κ : ℕ → K} (h : ar.Hom κ) {p : ℕ} [ExpChar K p]
  {m d : ℕ} {β δ : List ℕ}

/-- The facts a passing check gives. -/
theorem of_ok (hok : edgeBasisOkB ar p m d β δ = true) :
    β.length = d ∧ δ.length = d ∧ (∀ x ∈ β, closesB (orbit ar p m d x) = true) ∧
      (∀ x ∈ δ, closesB (orbit ar p m d x) = true) ∧
      ∀ i < d, ∀ j < d,
        dot ar (orbit ar p m d (δ.getD i 0)).1 (orbit ar p m d (β.getD j 0)).1 =
          cond (Nat.beq i j) 1 0 := by
  simp only [edgeBasisOkB, Bool.and_eq_true, List.all_eq_true, List.mem_map, List.mem_range,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂] at hok
  obtain ⟨⟨⟨⟨hb, hd⟩, hcb⟩, hcd⟩, hrows⟩ := hok
  refine ⟨Nat.eq_of_beq_eq_true hb, Nat.eq_of_beq_eq_true hd, hcb, hcd, fun i hi j hj => ?_⟩
  have := hrows i hi j hj
  rw [List.getD_map, List.getD_map] at this
  exact Nat.eq_of_beq_eq_true this

include h

/-- **The relative basis of a passing check**: `β_j` and `δ_j` decoded. -/
def relBasis (hok : edgeBasisOkB ar p m d β δ = true) : RelativeBasis K p m d where
  β j := κ (β.getD j 0)
  dual j := κ (δ.getD j 0)
  trace_dual i j := by
    rw [← dot_orbit_hom h, (of_ok hok).2.2.2.2 i i.2 j j.2]
    cases hij : Nat.beq i j
    · have : i ≠ j := fun e => by rw [e, Nat.beq_refl] at hij; cases hij
      simp [this, h.zero]
    · have : i = j := Fin.ext (Nat.eq_of_beq_eq_true hij)
      simp [this, h.one]

theorem mem_getD {l : List ℕ} (hl : l.length = d) (hc : ∀ x ∈ l, closesB (orbit ar p m d x) = true)
    (j : Fin d) : κ (l.getD j 0) ∈ fixedField K p (m * d) := by
  have hj : (j : ℕ) < l.length := hl ▸ j.2
  rw [List.getD_eq_getElem _ _ hj]
  exact mem_of_closes h (Nat.pos_of_ne_zero (fun e => by subst e; exact j.elim0))
    (hc _ (List.getElem_mem hj))

/-- **The stage basis of a passing check**, top `F_{p^(m d)}`. -/
def stageBasis (hok : edgeBasisOkB ar p m d β δ = true) : StageBasis K p m d :=
  StageBasis.ofFixedField (relBasis h hok)
    (mem_getD h (of_ok hok).1 (of_ok hok).2.2.1) (mem_getD h (of_ok hok).2.1 (of_ok hok).2.2.2.1)

theorem stageBasis_dual (hok : edgeBasisOkB ar p m d β δ = true) (j : Fin d) :
    (stageBasis h hok).dual j = κ (δ.getD j 0) :=
  rfl

end Basis

/-! ## The masks of an edge's mode and the edge kit -/

section Kit

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : ℕ} [ExpChar K p] {s0 r : ℕ}
  [RelFrobeniusOrder K p s0 r] [Fintype (fixedField K p s0)]

/-- **The masks of an edge** `F_{p^m} <d F_{p^(m d)}` by its mode: subfield masks over
`S0 = F_{p^s0}` in the field's basis `γ` of `K` over `S0` when `s0 ∣ m`; squaring-chain masks
over `F_{2^m}` in characteristic two (`MaskKit.chain`). -/
def edgeMasks? (γ : RelativeBasis K p s0 r) (m d : ℕ) :
    PackingMode → Option (MaskKit K p m d (fixedField K p s0))
  | .subfieldMasks =>
    if hs : s0 ∣ m then
      some (MaskKit.subfield γ.β (fixedField_le_of_dvd hs) (packSub_bijective γ))
    else none
  | .squaringChain =>
    if hp : p = 2 then
      haveI : ExpChar K 2 := hp ▸ ‹ExpChar K p›
      some ((MaskKit.chain m).castChar hp.symm)
    else none

/-- **The masks of the subfield mode commit no product triple.** -/
theorem edgeMasks?_productFree (γ : RelativeBasis K p s0 r) {m d : ℕ} {M}
    (hM : edgeMasks? γ m d .subfieldMasks = some M) : M.ProductFree := by
  simp only [edgeMasks?] at hM
  split at hM
  · cases hM
    intro _ _ _
    exact inferInstanceAs (IsEmpty Empty)
  · cases hM

variable {ar : CodeArith} {κ : ℕ → K} (h : ar.Hom κ) {n : ℕ} (hK : Fintype.card K = p ^ n)

/-- **The edge kit of a passing check** with the masks `M`, for `m ∣ n`. -/
def kit {m d : ℕ} {β δ : List ℕ} (hm : m ∣ n) (hok : edgeBasisOkB ar p m d β δ = true)
    (M : MaskKit K p m d (fixedField K p s0)) : EdgeKit K p (fixedField K p s0) m d where
  e := n / m
  order := relFrobeniusOrder_div hK hm
  basis := stageBasis h hok
  top_eq := rfl
  masks := M

end Kit

/-! ## The edges of a field from its exported bases -/

section Edges

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : ℕ} [ExpChar K p] {s0 r : ℕ}
  [RelFrobeniusOrder K p s0 r] [Fintype (fixedField K p s0)]
  {ar : CodeArith} {κ : ℕ → K} (h : ar.Hom κ) {n : ℕ} (hK : Fintype.card K = p ^ n)
  (γ : RelativeBasis K p s0 r) (bitBasis : ℕ → Option (List ℕ)) (B : EdgeBases)

/-- **The edges of a field from its exported bases** `B`: the edge `F_{p^m} <d F_{p^(m d)}` of
mode `mode` is realized when `B` has bases for it, `m d ∣ n`, they pass their check
(`edgeOkB`) and the mode's masks are available (`edgeMasks?`), with the kit of the check's stage
basis (`kit`). -/
def edges (m d : ℕ) (mode : PackingMode) : Option (EdgeKit K p (fixedField K p s0) m d) :=
  match basesOf B m d mode with
  | none => none
  | some e =>
    if hc : m * d ∣ n ∧ edgeOkB ar p bitBasis m d mode e.1 e.2 = true then
      (edgeMasks? γ m d mode).map
        (kit h hK (Dvd.dvd.trans (Dvd.intro d rfl) hc.1) (Bool.and_eq_true _ _ ▸ hc.2).1)
    else none

theorem edges_eq_some {m d : ℕ} {mode : PackingMode} {E}
    (hE : edges h hK γ bitBasis B m d mode = some E) :
    ∃ β δ, basesOf B m d mode = some (β, δ) ∧ ∃ (hmd : m * d ∣ n)
      (hok : edgeOkB ar p bitBasis m d mode β δ = true) (M : MaskKit K p m d (fixedField K p s0)),
      edgeMasks? γ m d mode = some M ∧
        E = kit h hK (Dvd.dvd.trans (Dvd.intro d rfl) hmd)
          (Bool.and_eq_true _ _ ▸ hok).1 M := by
  unfold edges at hE
  split at hE
  · cases hE
  · rename_i e he
    split_ifs at hE with hc
    obtain ⟨M, hM, rfl⟩ := Option.map_eq_some_iff.mp hE
    exact ⟨e.1, e.2, he, hc.1, hc.2, M, hM, rfl⟩

/-- **The exported edges have the trivial residual condition.** -/
theorem edges_residualFree {m d : ℕ} {mode : PackingMode} {E}
    (hE : edges h hK γ bitBasis B m d mode = some E) : E.ResidualFree := by
  obtain ⟨-, -, -, -, -, M, hM, rfl⟩ := edges_eq_some h hK γ bitBasis B hE
  intro _ cp co x
  cases mode with
  | subfieldMasks =>
    simp only [edgeMasks?] at hM
    split at hM
    · cases hM
      trivial
    · cases hM
  | squaringChain =>
    simp only [edgeMasks?] at hM
    split at hM
    · rename_i hc
      cases hM
      subst hc
      trivial
    · cases hM

/-- **The exported subfield-mask edges commit no product triple.** -/
theorem edges_productFree {m d : ℕ} {E}
    (hE : edges h hK γ bitBasis B m d .subfieldMasks = some E) : E.masks.ProductFree := by
  obtain ⟨-, -, -, -, -, M, hM, rfl⟩ := edges_eq_some h hK γ bitBasis B hE
  exact edgeMasks?_productFree γ hM

include h hK in
omit [DecidableEq K] [RelFrobeniusOrder K p s0 r] [Fintype (fixedField K p s0)] in
/-- **The stage of a passing check spans its top**: every element of `F_{p^(m d)}` is a combination
of the basis with coefficients in `F_{p^m}`, for `m d ∣ n`. -/
theorem exists_eq_sum {m d : ℕ} {β δ : List ℕ} (hok : edgeBasisOkB ar p m d β δ = true)
    (hmd : m * d ∣ n) {x : K} (hx : x ∈ fixedField K p (m * d)) :
    ∃ c : Fin d → fixedField K p m, x = ∑ i : Fin d, κ (β.getD i 0) * (c i : K) := by
  classical
  have hn := ne_zero_of_card_eq_pow hK
  have hp := one_lt_of_card_eq_pow hK
  have hm : m ∣ n := Dvd.dvd.trans (Dvd.intro d rfl) hmd
  let S := stageBasis h hok
  let f : (Fin d → fixedField K p m) → fixedField K p (m * d) := fun c =>
    ⟨∑ i, S.β i * (c i : K), (fixedField K p (m * d)).sum_mem fun i _ =>
      (fixedField K p (m * d)).mul_mem (S.β_mem i) (fixedField_le_mul m d (c i).2)⟩
  have hf : Function.Injective f := fun c c' e =>
    S.pack_injective (congrArg Subtype.val e)
  have hb := hf.bijective_of_nat_card_le (by
    rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Fin d), Fintype.card_fin,
      card_fixedField_of_dvd hK hn hm hp, card_fixedField_of_dvd hK hn hmd hp, ← pow_mul])
  obtain ⟨c, hc⟩ := hb.2 ⟨x, hx⟩
  exact ⟨c, (congrArg Subtype.val hc).symm.trans rfl⟩

include h in
omit [Fintype K] [DecidableEq K] [RelFrobeniusOrder K p s0 r] [Fintype (fixedField K p s0)] in
theorem powers_getD (g : ℕ) : ∀ (k x i : ℕ), i < k →
    κ ((powers ar g k x).getD i 0) = κ x * κ g ^ i
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, x, 0, _ => by simp [powers]
  | k + 1, x, i + 1, hi => by
    simp only [powers, List.getD_cons_succ]
    rw [powers_getD g k _ i (by omega), h.mul, pow_succ']
    ring

/-- **The match of the class's two counts**: the masks a passing exported edge carries
(`kit`'s), by mode. -/
def maskNums (m d : ℕ) : PackingMode → ℕ × ℕ
  | .subfieldMasks => (d * r, 0)
  | .squaringChain => (0, d + ∑ k : Fin d, m * (k : ℕ))

theorem edgeMasks?_isSome (m d : ℕ) (mode : PackingMode) :
    (edgeMasks? γ m d mode).isSome = masksB p s0 m mode := by
  cases mode with
  | subfieldMasks =>
    by_cases hs : s0 ∣ m <;> simp [edgeMasks?, masksB, hs]
  | squaringChain =>
    by_cases hc : p = 2
    · subst hc
      simp [edgeMasks?, masksB]
    · rw [edgeMasks?, dif_neg hc, Option.isSome_none, masksB, eq_comm, Bool.eq_false_iff]
      exact fun hb => hc (Nat.eq_of_beq_eq_true hb)

/-- **Exported edges whose bases all pass are realized exactly at their shape.** -/
theorem edges_isSome (hB : edgeBasesB ar p bitBasis B = true) (m d : ℕ) (mode : PackingMode) :
    (edges h hK γ bitBasis B m d mode).isSome = shapeB p n s0 B m d mode := by
  unfold edges shapeB
  split
  · rename_i hb
    simp [hb]
  · rename_i e hb
    have hok : edgeOkB ar p bitBasis m d mode e.1 e.2 = true := by
      unfold basesOf at hb
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp hb
      have hmem := List.mem_of_find?_eq_some hx
      have hfind := List.find?_some hx
      simp only [Bool.and_eq_true] at hfind
      obtain ⟨⟨h1, h2⟩, h3⟩ := hfind
      have := List.all_eq_true.1 hB x hmem
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, eq_of_beq h3] at this
      exact this
    simp only [hb, Option.isSome_some, Bool.true_and]
    by_cases hmd : m * d ∣ n
    · rw [dite_cond_eq_true (eq_true ⟨hmd, hok⟩), Option.isSome_map, edgeMasks?_isSome]
      simp [hmd]
    · rw [dite_cond_eq_false (eq_false fun hc => hmd hc.1)]
      simp [hmd]

/-- **The masks of the exported edges**, read by the class's descriptor. -/
theorem edges_masks (hB : edgeBasesB ar p bitBasis B = true) (m d : ℕ) (mode : PackingMode) :
    ((edges h hK γ bitBasis B m d mode).map fun E => (E.masks.nPre, E.masks.nOwn)).getD (0, 0) =
      if shapeB p n s0 B m d mode then maskNums (r := r) m d mode else (0, 0) := by
  rw [← edges_isSome h hK γ bitBasis B hB]
  cases hE : edges h hK γ bitBasis B m d mode with
  | none => rfl
  | some E =>
    obtain ⟨-, -, -, -, -, M, hM, rfl⟩ := edges_eq_some h hK γ bitBasis B hE
    cases mode with
    | subfieldMasks =>
      simp only [edgeMasks?] at hM
      split at hM
      · cases hM
        rfl
      · cases hM
    | squaringChain =>
      simp only [edgeMasks?] at hM
      split at hM
      · rename_i hc
        cases hM
        subst hc
        rfl
      · cases hM

end Edges

/-! ## The bit coordinates of an exported bit edge -/

section Coord

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {p : ℕ} [ExpChar K p] {s0 r : ℕ}
  [RelFrobeniusOrder K p s0 r] [Fintype (fixedField K p s0)]
  {ar : CodeArith} {κ : ℕ → K} (h : ar.Hom κ) {n : ℕ} (hK : Fintype.card K = p ^ n)
  (γ : RelativeBasis K p s0 r) (bitBasis : ℕ → Option (List ℕ)) (B : EdgeBases)

/-- **The bit coordinates of an exported bit edge are the interpretation's**: when the
interpretation's bit coordinates `coord` read the bits of every node `s` of degree `dd` in the
field's bit basis `b` of that degree (`bitBasis dd = some b`, `hbits`), a bit edge's decoding agrees
with them on `F_{p^dd}`. -/
theorem edges_coord_eq (coord : String → K → ℕ → Bool) (nodeDeg : String → Option ℕ)
    (hbits : ∀ dd b, bitBasis dd = some b → ∀ s, nodeDeg s = some dd →
      ∀ (c : Fin dd → fixedField K p 1) (j : Fin dd),
        (if coord s (∑ i : Fin dd, κ (b.getD i 0) * (c i : K)) j then 1 else 0 : K) = c j)
    (s : String) {m dd : ℕ} (mode : PackingMode) (EB : EdgeKit K p (fixedField K p s0) m dd)
    (hE : edges h hK γ bitBasis B m dd mode = some EB) (hm : m = 1)
    (hmode : mode = .squaringChain) (hs : nodeDeg s = some dd) (x : K)
    (hx : x ∈ fixedField K p dd) (j : Fin dd) :
    (if coord s x j then 1 else 0 : K) = EB.basis.coord x j := by
  subst hm hmode
  obtain ⟨β, δ, -, hmd, hok0, M, -, rfl⟩ := edges_eq_some h hK γ bitBasis B hE
  have hok := hok0
  simp only [edgeOkB, Bool.and_eq_true, bitOkB, if_true] at hok
  obtain ⟨hok, hbit⟩ := hok
  split at hbit
  · rename_i b hb
    have hβ : β = b := by simpa using hbit
    subst hβ
    obtain ⟨c, rfl⟩ := exists_eq_sum h hK hok hmd (by rwa [one_mul])
    have key : ∀ S : StageBasis K p 1 dd, (∀ i, S.β i = κ (β.getD i 0)) →
        S.coord (∑ i : Fin dd, κ (β.getD i 0) * (c i : K)) j = c j := fun S hS => by
      have := S.coord_pack (c := fun i => (c i : K)) (fun i => (c i).2) j
      simpa [StageBasis.pack, RelativePacking.pack, hS] using this
    rw [key _ fun _ => rfl]
    exact hbits dd β hb s hs c j
  · cases hbit

end Coord

end GordieHowe.EdgeBasis
