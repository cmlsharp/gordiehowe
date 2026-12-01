-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Language.Realizations.MACRows
public import GordieHowe.Language.Realizations.MACKeys
public import GordieHoweNative.Language.RealizedProgram
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Algebra.CharP.Two

@[expose] public section

/-!
# The modular MAC tail

The tail checks a MAC over a hash field `H` of characteristic `2` against bits committed in a field
`K` of characteristic `p`. Per coordinate `i < w` the prover has a cell `c_i` committed before the
key, and after the key sends the tag `T` (in `H`), a quotient `m_i` below the modulus `qbar a` (a
range message, so the type `Fin (qbar a)` is the reader's range check) and a late Bit carry
`msg_i` with pad `P_i`. The checks (`Tail`) are

* (H) `T + B = Σ_c r_c · pack(X_H c)`;
* (A_i) `2 qbar (msg_i - P_i) - u_i + T_i - c_i + 2 m_i = 0` in `K`, `u_i` the integer
  accumulator of the key vector `r` on the bits `X_A` (`acc`);
* (C_i) `(msg_i - P_i) (msg_i - P_i - 1) = 0`.

When the characteristic is at least `threshold a`, the cell fixes the parity
`par a c_i` (`parity_eq_par`), so the tag is the masked MAC of `X_A` with pad side
`pack (par a c)` (`tag_eq_maskedMAC`), and the key form's binding (`MacKeyForm.binding`) leaves
equal chunks or the key form's bad event (`tail_binding`).

The honest tail (`honestCells`, `honestQuotient`, `honestCarry`) splits
`(u_i - T_i + B_i) / 2 + ρ_i` by `qbar`; it satisfies the checks (`honest_tail`).
-/

namespace GordieHowe.ModularMac

open Conv

/-! ## Parameters -/

/-- **The accumulator bound** of `nch` chunks of width `w` with taps `T`: one more than the largest
accumulator coordinate, `nch · convMax w T + 1`. -/
def accMax (w nch : ℕ) (T : Finset ℕ) : ℕ := nch * convMax w T + 1

-- `qbar` and `threshold` are in `GordieHoweNative/Language/RealizedProgram.lean`, beside the
-- modular tail's record (`ModularTail`).

/-- **The quotient's modulus is positive**: `qbar a` is a successor, so `Fin (qbar a)` has `0`. -/
instance qbar_neZero (a : ℕ) : NeZero (qbar a) := ⟨Nat.succ_ne_zero _⟩

/-! ## The accumulator and the parity of a cell -/

variable {w nch : ℕ}

/-- **The integer accumulator** at the key vector `r` of the bits `X` (as naturals `0` or `1`):
coordinate `i` is `Σ_c applyConv T (bits r_c) (X c) i`. The tail reads it at `natBits XA`, which
reads every entry of `XA` as `0` or `1`, so the statements of this file hold for every `XA`. The
Booleanity of `XA` is the hypothesis (`Bits01`, discharged by the program's type predicates) of
the program-level bridge that identifies the field row `MACConv(r)(X_A)` with the cast of this
accumulator. -/
def acc {H : Type*} [Field H] (T : Finset ℕ) (B : MACBasis w H) (r : Fin nch → H)
    (X : Fin nch → Fin w → ℕ) (i : Fin w) : ℕ :=
  ∑ c, applyConv T (bitsNat B (r c)) (X c) i

/-- The bits of a vector of `K` as naturals: `1` where the entry is `1`, `0` elsewhere. -/
def natBits {K : Type*} [Field K] [DecidableEq K] (X : Fin nch → Fin w → K) :
    Fin nch → Fin w → ℕ :=
  fun c b => if X c b = 1 then 1 else 0

/-- **The parity of a cell** `x` at accumulator bound `a`: `t mod 2` for the first integer `t` of
the interval `[1 - a, 4 qbar a - 1]` whose cast is `x`, and `0` when there is none. Computable: a
search over the `4 qbar a + a - 1` integers of the interval. -/
def par {K : Type*} [Field K] [DecidableEq K] (a : ℕ) (x : K) : Fin 2 :=
  match (List.range (4 * qbar a + a - 1)).find? (fun n : ℕ => (((n : ℤ) + 1 - a : ℤ) : K) = x) with
  | some n => ⟨(n + 1 + a) % 2, Nat.mod_lt _ (by decide)⟩
  | none => 0

/-! ## The checks -/

/-- **The tail's checks** at the key vector `r`, the bits `XH` (over `H`) and `XA` (over `K`), the
tag's pad `B`, the cells `c` and the carries' pads `P`, of the tag `Tg`, the quotient `m` (below
`qbar a` by type) and the carries' messages `msg`. Row (A_i) reads the accumulator of `natBits XA`
(`acc`), which reads every entry of `XA` as `0` or `1`; the Booleanity of `XA` is the hypothesis
of the program-level bridge from the field row `MACConv(r)(X_A)` to this accumulator. -/
structure Tail {H K : Type*} [Field H] [Field K] [DecidableEq K] (T : Finset ℕ)
    (Bs : MACBasis w H) (a : ℕ) (r : Fin nch → H) (XH : Fin nch → Fin w → H)
    (XA : Fin nch → Fin w → K) (B : H) (c P : Fin w → K) (Tg : H) (m : Fin w → Fin (qbar a))
    (msg : Fin w → K) : Prop where
  /-- (H): the tag plus its pad is the key vector's sum of the packed chunks of `XH`. -/
  tag : Tg + B = ∑ k, r k * MAC.pack Bs (XH k)
  /-- (A_i): `2 qbar (msg_i - P_i) - u_i + T_i - c_i + 2 m_i = 0` in `K`, `u` the accumulator. -/
  rows : ∀ i, 2 * (qbar a : K) * (msg i - P i) - (acc T Bs r (natBits XA) i : K) +
      (if Bs.unpack Tg i then 1 else 0) - c i + 2 * ((m i : ℕ) : K) = 0
  /-- (C_i): the carry `msg_i - P_i` is `0` or `1`. -/
  carries : ∀ i, (msg i - P i) * (msg i - P i - 1) = 0

/-! ## Soundness -/

/-- **The interval**: for `u < a`, `t ≤ 1`, `m < qbar a` and `k ≤ 1`, the integer
`2 qbar k + 2 m - u + t` lies in `[1 - a, 4 qbar a - 1]`. It is a statement about integers only. -/
theorem mem_interval {a u t m k : ℕ} (hu : u < a) (ht : t ≤ 1) (hm : m < qbar a) (hk : k ≤ 1) :
    1 - (a : ℤ) ≤ 2 * qbar a * k + 2 * m - u + t ∧
      (2 * qbar a * k + 2 * m - u + t : ℤ) ≤ 4 * qbar a - 1 := by
  rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;> constructor <;> push_cast <;> omega

/-- **Injectivity on the interval**: at characteristic `p ≥ threshold a`, two integers of
`[1 - a, 4 qbar a - 1]` with equal casts are equal. It is a statement about integers and their casts
only. -/
theorem eq_of_cast_eq {K : Type*} [Field K] {p : ℕ} [CharP K p] {a : ℕ} (hp : threshold a ≤ p)
    {t t' : ℤ} (ht : t ∈ Set.Icc (1 - (a : ℤ)) (4 * qbar a - 1))
    (ht' : t' ∈ Set.Icc (1 - (a : ℤ)) (4 * qbar a - 1)) (h : (t : K) = t') : t = t' := by
  have hd : (p : ℤ) ∣ t - t' := ((CharP.intCast_eq_intCast K p).1 h).symm.dvd
  have hl : |t - t'| < p := by
    unfold threshold at hp
    obtain ⟨h1, h2⟩ := ht
    obtain ⟨h1', h2'⟩ := ht'
    rw [abs_lt]
    constructor <;> omega
  exact sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd hd hl)

/-- **A cell fixes the parity**: at characteristic `p ≥ threshold a`, if
`2 qbar k - u + t - x + 2 m = 0` in `K` with `u < a`, `t ≤ 1`, `m < qbar a` and `k ≤ 1`, then
`(u + t) mod 2` is the parity of `x`. It is a statement about integers and one cell only. -/
theorem parity_eq_par {K : Type*} [Field K] [DecidableEq K] {p : ℕ} [CharP K p] {a : ℕ}
    (hp : threshold a ≤ p) {u t m k : ℕ} (hu : u < a) (ht : t ≤ 1) (hm : m < qbar a) (hk : k ≤ 1)
    {x : K} (h : 2 * (qbar a : K) * k - u + t - x + 2 * m = 0) :
    (u + t) % 2 = (par a x : ℕ) := by
  obtain ⟨h1, h2⟩ := mem_interval hu ht hm hk
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℕ, Q = 2 * qbar a * k := ⟨_, rfl⟩
  have hQe : Q % 2 = 0 := by rw [hQdef, mul_assoc]; exact Nat.mul_mod_right 2 _
  have hQz : 2 * ((qbar a : ℕ) : ℤ) * (k : ℤ) = Q := by rw [hQdef]; push_cast; ring
  have hQK : 2 * ((qbar a : ℕ) : K) * (k : K) = Q := by rw [hQdef]; push_cast; ring
  clear hQdef
  rw [hQz] at h1 h2
  rw [hQK] at h
  have hx : x = (((Q : ℤ) + 2 * m - u + t : ℤ) : K) := by
    push_cast
    linear_combination -h
  have hn0 : (((Q : ℤ) + 2 * m - u + t + a - 1).toNat : ℤ) = (Q : ℤ) + 2 * m - u + t + a - 1 :=
    Int.toNat_of_nonneg (by omega)
  have hlt : ((Q : ℤ) + 2 * m - u + t + a - 1).toNat < 4 * qbar a + a - 1 := by omega
  unfold par
  split
  next n hn =>
    have hp' := List.find?_some hn
    have hmem := List.mem_range.1 (List.mem_of_find?_eq_some hn)
    simp only [decide_eq_true_eq] at hp'
    rw [hx] at hp'
    have heq := eq_of_cast_eq (K := K) hp ⟨by omega, by omega⟩ ⟨h1, h2⟩ hp'
    show (u + t) % 2 = (n + 1 + a) % 2
    omega
  next hn =>
    have hno := List.find?_eq_none.1 hn _ (List.mem_range.2 hlt)
    simp only [decide_eq_true_eq] at hno
    exact (hno (by rw [hx, hn0]; congr 1; ring)).elim

/-- **The accumulator bound**: every accumulator coordinate is below
`accMax w nch T`, at every key vector. It is about the accumulator of `natBits XA`, the `0`/`1`
reading of `XA`'s entries. -/
theorem acc_lt {H K : Type*} [Field H] [Field K] [DecidableEq K] (T : Finset ℕ)
    (Bs : MACBasis w H) (r : Fin nch → H) (XA : Fin nch → Fin w → K)
    (i : Fin w) :
    acc T Bs r (natBits XA) i < accMax w nch T := by
  unfold acc accMax
  have hs : ∑ c, applyConv T (bitsNat Bs (r c)) (natBits XA c) i ≤ ∑ _c : Fin nch, convMax w T :=
    Finset.sum_le_sum fun c _ => applyConv_le_convMax T
      (fun j => by unfold bitsNat; split <;> omega) (fun j => by unfold natBits; split <;> omega) i
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hs
  omega

/-- **In characteristic `2` a natural casts to its parity.** -/
theorem natCast_eq_ite {H : Type*} [Field H] [CharP H 2] (n : ℕ) :
    (n : H) = if n % 2 = 1 then 1 else 0 := by
  rw [CharP.cast_eq_mod H 2]
  rcases Nat.mod_two_eq_zero_or_one n with hn | hn <;> simp [hn]

/-- **The bits of a pack of naturals are their parities.** -/
theorem unpack_pack_natCast {H : Type*} [Field H] [CharP H 2] (B : MACBasis w H)
    (n : Fin w → ℕ) : B.unpack (MAC.pack B fun m => (n m : H)) = fun m => decide (n m % 2 = 1) := by
  apply B.pack_injective
  rw [B.pack_unpack]
  unfold MAC.pack
  exact Finset.sum_congr rfl fun m _ => by dsimp only; rw [natCast_eq_ite]; split <;> simp_all

/-- **The bits of a pack of naturals**, as naturals: their parities. -/
theorem bitsNat_pack_natCast {H : Type*} [Field H] [CharP H 2] (B : MACBasis w H)
    (n : Fin w → ℕ) (i : Fin w) : bitsNat B (MAC.pack B fun m => (n m : H)) i = n i % 2 := by
  unfold bitsNat
  rw [unpack_pack_natCast]
  simp only [decide_eq_true_eq]
  split <;> omega

/-- **The key-vector sum of the packed chunks is the pack of the accumulator.** -/
theorem sum_mul_pack {H K : Type*} [Field H] [CharP H 2] [Field K] [DecidableEq K]
    {T : Finset ℕ} (Bs : ConvBasis w T H) (r : Fin nch → H) (XA : Fin nch → Fin w → K) :
    ∑ k, r k * MAC.pack Bs.toMACBasis (fun b => if XA k b = 1 then 1 else 0) =
      MAC.pack Bs.toMACBasis (fun m => (acc T Bs.toMACBasis r (natBits XA) m : H)) := by
  have hchunk : ∀ k, r k * MAC.pack Bs.toMACBasis (fun b => if XA k b = 1 then 1 else 0) =
      MAC.pack Bs.toMACBasis (fun m =>
        (applyConv T (bitsNat Bs.toMACBasis (r k)) (natBits XA k) m : H)) := by
    intro k
    have hpacked : bitsNat Bs.toMACBasis
        (MAC.pack Bs.toMACBasis (fun b => if XA k b = 1 then 1 else 0)) = natBits XA k := by
      have := bitsNat_pack Bs.toMACBasis (fun b => decide (XA k b = 1))
      simp only [decide_eq_true_eq] at this
      exact this
    have hc := pack_applyConv Bs (r k)
      (MAC.pack Bs.toMACBasis (fun b => if XA k b = 1 then 1 else 0))
    rw [hpacked] at hc
    exact hc.symm
  rw [Finset.sum_congr rfl fun k _ => hchunk k]
  unfold MAC.pack acc
  simp only [Nat.cast_sum, Finset.sum_mul]
  exact Finset.sum_comm

/-- **The bits of the honest tag** `Σ_c r_c · pack(X c) + B`: the parities of the accumulator plus
the pad's bits. -/
theorem bitsNat_tag {H K : Type*} [Field H] [CharP H 2] [Field K] [DecidableEq K]
    {T : Finset ℕ} (Bs : ConvBasis w T H) (r : Fin nch → H) (X : Fin nch → Fin w → K) (B : H)
    (i : Fin w) :
    bitsNat Bs.toMACBasis
        (∑ k, r k * MAC.pack Bs.toMACBasis (fun b => if X k b = 1 then 1 else 0) + B) i =
      (acc T Bs.toMACBasis r (natBits X) i + bitsNat Bs.toMACBasis B i) % 2 := by
  have hB : MAC.pack Bs.toMACBasis (fun m => (bitsNat Bs.toMACBasis B m : H)) = B := by
    conv_rhs => rw [← Bs.toMACBasis.pack_unpack B]
    unfold MAC.pack bitsNat
    exact Finset.sum_congr rfl fun m _ => by
      by_cases h : Bs.toMACBasis.unpack B m = true <;> simp [h]
  have hsum : ∑ k, r k * MAC.pack Bs.toMACBasis (fun b => if X k b = 1 then 1 else 0) + B =
      MAC.pack Bs.toMACBasis (fun m =>
        ((acc T Bs.toMACBasis r (natBits X) m + bitsNat Bs.toMACBasis B m : ℕ) : H)) := by
    rw [sum_mul_pack Bs r X]
    conv_lhs => rw [← hB]
    unfold MAC.pack
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun m _ => by push_cast; ring
  rw [hsum, bitsNat_pack_natCast]

/-- **The accumulator's parity is the MAC bit**: at every key vector `r`, bit `i` of
`Σ_c r_c · pack (X c)` is the parity of the accumulator of the bits `X`. It is about the accumulator
of `natBits XA`, the `0`/`1` reading of `XA`'s entries, and the pack of the same reading. -/
theorem unpack_sum_iff {H K : Type*} [Field H] [CharP H 2] [Field K] [DecidableEq K]
    {T : Finset ℕ} (Bs : ConvBasis w T H) (r : Fin nch → H) (XA : Fin nch → Fin w → K)
    (i : Fin w) :
    Bs.unpack (∑ k, r k * MAC.pack Bs.toMACBasis (fun b => if XA k b = 1 then 1 else 0)) i ↔
      acc T Bs.toMACBasis r (natBits XA) i % 2 = 1 := by
  rw [sum_mul_pack Bs r XA, unpack_pack_natCast]
  simp

/-- **The packed chunks of the `0`/`1` reading of `XA`**: chunk `k` is `pack` of the bits that
are `1` where `XA k` is `1`. -/
def packBits {H K : Type*} [Field H] [Field K] [DecidableEq K] (B : MACBasis w H)
    (XA : Fin nch → Fin w → K) : Fin nch → H :=
  fun k => MAC.pack B fun b => if XA k b = 1 then 1 else 0

/-- **The packed parities of the cells** `c` at accumulator bound `a`: `pack (par a c)`. -/
def parPad {H K : Type*} [Field H] [Field K] [DecidableEq K] (B : MACBasis w H) (a : ℕ)
    (c : Fin w → K) : H :=
  MAC.pack B fun i => ((par a (c i) : ℕ) : H)

/-- **The tail gives the masked MAC**: at characteristic `p ≥ threshold a`,
the checks at a key vector `r` give the tag as the masked MAC of `XA`'s chunks at `r` with pad side
`parPad` (`pack (par a c)`), the chunks `packBits`. It is about the rows on the accumulator of
`natBits XA`, the `0`/`1` reading of `XA`'s entries, not about the field row. -/
theorem tag_eq_maskedMAC {H K : Type*} [Field H] [CharP H 2] [Field K] [DecidableEq K] {p : ℕ}
    [CharP K p] {T : Finset ℕ} (Bs : ConvBasis w T H) {a : ℕ} (ha : a = accMax w nch T)
    (hp : threshold a ≤ p) {r : Fin nch → H} {XH : Fin nch → Fin w → H}
    {XA : Fin nch → Fin w → K} {B : H} {c P : Fin w → K}
    {Tg : H} {m : Fin w → Fin (qbar a)} {msg : Fin w → K}
    (h : Tail T Bs.toMACBasis a r XH XA B c P Tg m msg) :
    MAC.sharedWitnessMAC (packBits Bs.toMACBasis XA) r + parPad Bs.toMACBasis a c = Tg := by
  unfold packBits parPad
  have hA' := h.rows
  have hC := h.carries
  have hcoord : ∀ i, (acc T Bs.toMACBasis r (natBits XA) i + (par a (c i) : ℕ)) % 2 = 1 ↔
      Bs.unpack Tg i = true := by
    intro i
    obtain ⟨kk, hkk, hd⟩ : ∃ kk : ℕ, kk ≤ 1 ∧ msg i - P i = (kk : K) := by
      rcases mul_eq_zero.1 (hC i) with h0 | h1
      · exact ⟨0, by omega, by simp [h0]⟩
      · exact ⟨1, le_rfl, by simpa [sub_eq_zero] using h1⟩
    obtain ⟨tN, htN, htK⟩ : ∃ tN : ℕ, tN ≤ 1 ∧ (tN = 1 ↔ Bs.unpack Tg i = true) ∧
        (if Bs.unpack Tg i then (1 : K) else 0) = (tN : K) := by
      cases Bs.unpack Tg i
      · exact ⟨0, by omega, by simp, by simp⟩
      · exact ⟨1, le_rfl, by simp, by simp⟩
    have hrow := hA' i
    rw [hd, htK.2] at hrow
    have hu : acc T Bs.toMACBasis r (natBits XA) i < a := by
      rw [ha]; exact acc_lt T Bs.toMACBasis r XA i
    have hpar := parity_eq_par (K := K) hp hu htN (show (m i : ℕ) < qbar a from (m i).2) hkk
      (x := c i) (by linear_combination hrow)
    rw [← hpar, ← htK.1]
    omega
  rw [← Bs.toMACBasis.pack_unpack Tg]
  have hsum : MAC.sharedWitnessMAC
      (fun k => MAC.pack Bs.toMACBasis (fun b => if XA k b = 1 then 1 else 0)) r =
      ∑ k, r k * MAC.pack Bs.toMACBasis (fun b => if XA k b = 1 then 1 else 0) := by
    unfold MAC.sharedWitnessMAC
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hsum, sum_mul_pack Bs r XA]
  unfold MAC.pack
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← add_mul, ← Nat.cast_add, natCast_eq_ite]
  have := hcoord i
  by_cases hb : Bs.unpack Tg i = true
  · simp [hb, this.2 hb]
  · have hn : ¬ (acc T Bs.toMACBasis r (natBits XA) i + (par a (c i) : ℕ)) % 2 = 1 :=
      fun h => hb (this.1 h)
    simp [hb, hn]

/-- **Binding of the tail at any key form**: at characteristic `p ≥ threshold a`, where the
checks hold at the weights `F.keyVec nch κ` of the key form `F`, the sides of the H operand's
chunks with the tag's pad `B` and of the `0`/`1` reading of `XA` with the packed parities of the
cells (`parPad`) agree, or the key form's bad event (`MacKeyForm.Bad`) holds at `κ` for these
sides. An application of `MacKeyForm.binding` to (H) and the masked-MAC equation of
`tag_eq_maskedMAC`. `H : Type` (not `Type*`): `MacSides` is stated over fields in `Type`. -/
theorem tail_binding {H : Type} {K : Type*} [Field H] [CharP H 2] [Field K] [DecidableEq K] {p : ℕ}
    [CharP K p] {T : Finset ℕ} (Bs : ConvBasis w T H) {a : ℕ} (ha : a = accMax w nch T)
    (hp : threshold a ≤ p) (F : MacKeyForm) {κ : Fin (F.keySize nch) → H}
    {XH : Fin nch → Fin w → H} {XA : Fin nch → Fin w → K} {B : H} {c P : Fin w → K} {Tg : H}
    {m : Fin w → Fin (qbar a)} {msg : Fin w → K}
    (h : Tail T Bs.toMACBasis a (F.keyVec nch κ) XH XA B c P Tg m msg) :
    (MacSides.mk (fun k => MAC.pack Bs.toMACBasis (XH k)) (packBits Bs.toMACBasis XA) B
        (parPad Bs.toMACBasis a c)).Agree ∨
      F.Bad (MacSides.mk (fun k => MAC.pack Bs.toMACBasis (XH k)) (packBits Bs.toMACBasis XA) B
        (parPad Bs.toMACBasis a c)) κ := by
  have h6 := tag_eq_maskedMAC Bs ha hp h
  have hSW : MAC.sharedWitnessMAC (fun k => MAC.pack Bs.toMACBasis (XH k)) (F.keyVec nch κ) =
      Tg + B := by
    rw [h.tag]
    unfold MAC.sharedWitnessMAC
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  refine MacKeyForm.binding F (T := Tg) ⟨?_, h6⟩
  show MAC.sharedWitnessMAC _ _ + B = Tg
  rw [hSW, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-! ## The honest tail -/

/-- **The honest cells** of the tag's pad `B` and the quotient's pad `ρ`: `c_i = B_i + 2 ρ_i`. -/
def honestCells {H K : Type*} [Field H] [Field K] (Bs : MACBasis w H) {a : ℕ} (B : H)
    (ρ : Fin w → Fin (qbar a)) (i : Fin w) : K :=
  (if Bs.unpack B i then 1 else 0) + 2 * ((ρ i : ℕ) : K)

/-- **The honest half-sum** at coordinate `i`: `(u_i - T_i + B_i) / 2 + ρ_i`, `u` the accumulator,
`T` the tag's bits and `B` the tag's pad's bits, as naturals. -/
def halfSum {H : Type*} [Field H] (T : Finset ℕ) (Bs : MACBasis w H) {a : ℕ} (r : Fin nch → H)
    (X : Fin nch → Fin w → ℕ) (B Tg : H) (ρ : Fin w → Fin (qbar a)) (i : Fin w) : ℕ :=
  (acc T Bs r X i + bitsNat Bs B i - bitsNat Bs Tg i) / 2 + ρ i

/-- **The honest quotient**: the half-sum modulo `qbar a`, below `qbar a` by type. -/
def honestQuotient {H : Type*} [Field H] (T : Finset ℕ) (Bs : MACBasis w H) {a : ℕ}
    (r : Fin nch → H) (X : Fin nch → Fin w → ℕ) (B Tg : H) (ρ : Fin w → Fin (qbar a))
    (i : Fin w) : Fin (qbar a) :=
  ⟨halfSum T Bs r X B Tg ρ i % qbar a, Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- **The honest carry**: the half-sum divided by `qbar a`. -/
def honestCarry {H : Type*} [Field H] (T : Finset ℕ) (Bs : MACBasis w H) {a : ℕ}
    (r : Fin nch → H) (X : Fin nch → Fin w → ℕ) (B Tg : H) (ρ : Fin w → Fin (qbar a))
    (i : Fin w) : ℕ :=
  halfSum T Bs r X B Tg ρ i / qbar a

/-! ## The honest tail over an unpack function

The honest values above read the bits of `H`'s elements through a basis (`MACBasis.unpack`). The
forms below read them through any unpack function `U : H → Fin w → Bool`, such as the bits of an
element's integer reading that an interpretation gives (`fun x j => (toNat x).testBit j`), so a
definition over a program can call them without a basis. Under the basis property
`∀ x j, B.unpack x j = U x j` each equals its basis form (`accU_eq` … `honestCarryU_eq`). -/

/-- **The bits of `x` through the unpack function `U`**, as naturals `0` or `1`. -/
def bitsU {H : Type*} (U : H → Fin w → Bool) (x : H) (i : Fin w) : ℕ := if U x i then 1 else 0

/-- **The integer accumulator through the unpack function `U`**: coordinate `i` is
`Σ_c applyConv T (bits r_c) (X c) i`, the bits of `r_c` read by `U` (`bitsU`). -/
def accU {H : Type*} (T : Finset ℕ) (U : H → Fin w → Bool) (r : Fin nch → H)
    (X : Fin nch → Fin w → ℕ) (i : Fin w) : ℕ :=
  ∑ c, applyConv T (bitsU U (r c)) (X c) i

/-- **The honest cells through the unpack function `U`**: `c_i = B_i + 2 ρ_i`, `B_i` bit `i` of the
tag's pad `B` read by `U`. -/
def honestCellsU {H K : Type*} [Field K] (U : H → Fin w → Bool) {a : ℕ} (B : H)
    (ρ : Fin w → Fin (qbar a)) (i : Fin w) : K :=
  (if U B i then 1 else 0) + 2 * ((ρ i : ℕ) : K)

/-- **The honest half-sum through the unpack function `U`**: `(u_i - T_i + B_i) / 2 + ρ_i`, `u`
the accumulator `accU`, `T` the tag's bits and `B` the tag's pad's bits read by `U`. -/
def halfSumU {H : Type*} (T : Finset ℕ) (U : H → Fin w → Bool) {a : ℕ} (r : Fin nch → H)
    (X : Fin nch → Fin w → ℕ) (B Tg : H) (ρ : Fin w → Fin (qbar a)) (i : Fin w) : ℕ :=
  (accU T U r X i + bitsU U B i - bitsU U Tg i) / 2 + ρ i

/-- **The honest quotient through the unpack function `U`**: the half-sum (`halfSumU`) modulo
`qbar a`, below `qbar a` by type. -/
def honestQuotientU {H : Type*} (T : Finset ℕ) (U : H → Fin w → Bool) {a : ℕ}
    (r : Fin nch → H) (X : Fin nch → Fin w → ℕ) (B Tg : H) (ρ : Fin w → Fin (qbar a))
    (i : Fin w) : Fin (qbar a) :=
  ⟨halfSumU T U r X B Tg ρ i % qbar a, Nat.mod_lt _ (Nat.succ_pos _)⟩

/-- **The honest carry through the unpack function `U`**: the half-sum (`halfSumU`) divided by
`qbar a`. -/
def honestCarryU {H : Type*} (T : Finset ℕ) (U : H → Fin w → Bool) {a : ℕ}
    (r : Fin nch → H) (X : Fin nch → Fin w → ℕ) (B Tg : H) (ρ : Fin w → Fin (qbar a))
    (i : Fin w) : ℕ :=
  halfSumU T U r X B Tg ρ i / qbar a

/-- **The accumulator through `U` is a basis's accumulator** where the bits `U` reads of the
weights `r` are the bits the basis `B` reads of the weights `r'` (of a possibly different field). -/
theorem accU_eq_acc {H H' : Type*} [Field H'] {T : Finset ℕ} {U : H → Fin w → Bool}
    {B : MACBasis w H'} {r : Fin nch → H} {r' : Fin nch → H'}
    (h : ∀ c j, U (r c) j = B.unpack (r' c) j) (X : Fin nch → Fin w → ℕ) :
    accU T U r X = acc T B r' X := by
  have hb : ∀ c, bitsU U (r c) = bitsNat B (r' c) := fun c => by
    funext j
    simp only [bitsU, bitsNat, h]
  funext i
  simp only [accU, acc, hb]

section UnpackForms

variable {H : Type*} [Field H] {B : MACBasis w H} {U : H → Fin w → Bool}

/-- **The bits through `U` are the basis's bits** where the basis unpacks as `U`. -/
theorem bitsU_eq (hU : ∀ x j, B.unpack x j = U x j) : bitsU U = bitsNat B := by
  funext x i
  simp only [bitsU, bitsNat, hU]

/-- **The accumulator through `U` is the basis's accumulator** where the basis unpacks as `U`. -/
theorem accU_eq (hU : ∀ x j, B.unpack x j = U x j) (T : Finset ℕ) (r : Fin nch → H)
    (X : Fin nch → Fin w → ℕ) : accU T U r X = acc T B r X := by
  funext i
  simp only [accU, acc, bitsU_eq hU]

/-- **The honest cells through `U` are the basis's** where the basis unpacks as `U`. -/
theorem honestCellsU_eq {K : Type*} [Field K] (hU : ∀ x j, B.unpack x j = U x j) {a : ℕ} (b : H)
    (ρ : Fin w → Fin (qbar a)) :
    (honestCellsU U b ρ : Fin w → K) = honestCells B b ρ := by
  funext i
  simp only [honestCellsU, honestCells, hU]

/-- **The honest half-sum through `U` is the basis's** where the basis unpacks as `U`. -/
theorem halfSumU_eq (hU : ∀ x j, B.unpack x j = U x j) (T : Finset ℕ) {a : ℕ} (r : Fin nch → H)
    (X : Fin nch → Fin w → ℕ) (b Tg : H) (ρ : Fin w → Fin (qbar a)) :
    halfSumU T U r X b Tg ρ = halfSum T B r X b Tg ρ := by
  funext i
  simp only [halfSumU, halfSum, accU_eq hU, bitsU_eq hU]

/-- **The honest quotient through `U` is the basis's** where the basis unpacks as `U`. -/
theorem honestQuotientU_eq (hU : ∀ x j, B.unpack x j = U x j) (T : Finset ℕ) {a : ℕ}
    (r : Fin nch → H) (X : Fin nch → Fin w → ℕ) (b Tg : H) (ρ : Fin w → Fin (qbar a)) :
    honestQuotientU T U r X b Tg ρ = honestQuotient T B r X b Tg ρ := by
  funext i
  simp only [honestQuotientU, honestQuotient, halfSumU_eq hU]

/-- **The honest carry through `U` is the basis's** where the basis unpacks as `U`. -/
theorem honestCarryU_eq (hU : ∀ x j, B.unpack x j = U x j) (T : Finset ℕ) {a : ℕ}
    (r : Fin nch → H) (X : Fin nch → Fin w → ℕ) (b Tg : H) (ρ : Fin w → Fin (qbar a)) :
    honestCarryU T U r X b Tg ρ = honestCarry T B r X b Tg ρ := by
  funext i
  simp only [honestCarryU, honestCarry, halfSumU_eq hU]

end UnpackForms

/-- **The honest ranges**: with the honest tag `T = Σ_c r_c · pack(X c) + B`,
`u_i + B_i - T_i` is even and the carry is at most `1`. It is about the accumulator of `natBits X`,
the `0`/`1` reading of `X`'s entries. -/
theorem honest_ranges {H K : Type*} [Field H] [CharP H 2] [Field K] [DecidableEq K]
    {T : Finset ℕ} (Bs : ConvBasis w T H) {a : ℕ} (ha : a = accMax w nch T) (r : Fin nch → H)
    (X : Fin nch → Fin w → K) (B : H)
    (ρ : Fin w → Fin (qbar a)) (i : Fin w) :
    let Tg := ∑ k, r k * MAC.pack Bs.toMACBasis (fun b => if X k b = 1 then 1 else 0) + B
    (acc T Bs.toMACBasis r (natBits X) i + bitsNat Bs.toMACBasis B i -
        bitsNat Bs.toMACBasis Tg i) % 2 = 0 ∧
      bitsNat Bs.toMACBasis Tg i ≤ acc T Bs.toMACBasis r (natBits X) i + bitsNat Bs.toMACBasis B i ∧
      honestCarry T Bs.toMACBasis r (natBits X) B Tg ρ i ≤ 1 := by
  intro Tg
  have hbit : bitsNat Bs.toMACBasis Tg i =
      (acc T Bs.toMACBasis r (natBits X) i + bitsNat Bs.toMACBasis B i) % 2 :=
    bitsNat_tag Bs r X B i
  have hu : acc T Bs.toMACBasis r (natBits X) i < a := by
    rw [ha]; exact acc_lt T Bs.toMACBasis r X i
  have hB : bitsNat Bs.toMACBasis B i ≤ 1 := by unfold bitsNat; split <;> omega
  have hρ := (ρ i).2
  refine ⟨by omega, by omega, ?_⟩
  unfold honestCarry halfSum
  have hq : 0 < qbar a := Nat.succ_pos _
  have : (acc T Bs.toMACBasis r (natBits X) i + bitsNat Bs.toMACBasis B i -
      bitsNat Bs.toMACBasis Tg i) / 2 + (ρ i : ℕ) < 2 * qbar a := by
    simp only [qbar] at hρ ⊢
    omega
  have h2 := (Nat.div_lt_iff_lt_mul hq).2 this
  omega

/-- **Completeness of the tail**: in every characteristic, when the chunks of `XH` over `H`
are those of `XA`, the honest tag, quotient and carries pass the checks at
every key vector `r`, every tag pad `B`, every quotient pad `ρ` and every carry pad `P`. It is about
the rows on the accumulator of `natBits XA`, the `0`/`1` reading of `XA`'s entries, not about the
field row. -/
theorem honest_tail {H K : Type*} [Field H] [CharP H 2] [Field K] [DecidableEq K]
    {T : Finset ℕ} (Bs : ConvBasis w T H) {a : ℕ} (ha : a = accMax w nch T)
    (r : Fin nch → H) (XA : Fin nch → Fin w → K)
    (B : H) (ρ : Fin w → Fin (qbar a)) (P : Fin w → K) :
    let XH : Fin nch → Fin w → H := fun k b => if XA k b = 1 then 1 else 0
    let Tg := ∑ k, r k * MAC.pack Bs.toMACBasis (XH k) + B
    Tail T Bs.toMACBasis a r XH XA B (honestCells Bs.toMACBasis B ρ) P Tg
      (honestQuotient T Bs.toMACBasis r (natBits XA) B Tg ρ)
      (fun i => (honestCarry T Bs.toMACBasis r (natBits XA) B Tg ρ i : K) + P i) := by
  dsimp only
  have hr : ∀ i, _ := fun i => honest_ranges Bs ha r XA B ρ i
  dsimp only at hr
  generalize hTg : ∑ k, r k * MAC.pack Bs.toMACBasis (fun b => if XA k b = 1 then 1 else 0) + B =
    Tg at hr ⊢
  refine ⟨?_, fun i => ?_, fun i => ?_⟩
  · rw [← hTg, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  · obtain ⟨hev, hle, -⟩ := hr i
    unfold honestCarry honestQuotient honestCells
    dsimp only
    have hdm := Nat.div_add_mod (halfSum T Bs.toMACBasis r (natBits XA) B Tg ρ i) (qbar a)
    have hhs : halfSum T Bs.toMACBasis r (natBits XA) B Tg ρ i =
        (acc T Bs.toMACBasis r (natBits XA) i + bitsNat Bs.toMACBasis B i -
          bitsNat Bs.toMACBasis Tg i) / 2 + ρ i := rfl
    generalize halfSum T Bs.toMACBasis r (natBits XA) B Tg ρ i = hs at hdm hhs ⊢
    have hnat : 2 * (qbar a * (hs / qbar a)) + 2 * (hs % qbar a) + bitsNat Bs.toMACBasis Tg i =
        acc T Bs.toMACBasis r (natBits XA) i + bitsNat Bs.toMACBasis B i + 2 * ρ i := by
      generalize qbar a * (hs / qbar a) = X at hdm ⊢
      generalize hs % qbar a = R at hdm ⊢
      omega
    have hK := congrArg (Nat.cast : ℕ → K) hnat
    push_cast at hK
    have hT : (if Bs.unpack Tg i then (1 : K) else 0) = (bitsNat Bs.toMACBasis Tg i : K) := by
      unfold bitsNat; split <;> simp
    have hBc : (if Bs.unpack B i then (1 : K) else 0) = (bitsNat Bs.toMACBasis B i : K) := by
      unfold bitsNat; split <;> simp
    rw [hT, hBc]
    linear_combination hK
  · obtain ⟨-, -, hk⟩ := hr i
    have h01 : (honestCarry T Bs.toMACBasis r (natBits XA) B Tg ρ i : K) = 0 ∨
        (honestCarry T Bs.toMACBasis r (natBits XA) B Tg ρ i : K) = 1 := by
      rcases (by omega : honestCarry T Bs.toMACBasis r (natBits XA) B Tg ρ i = 0 ∨
        honestCarry T Bs.toMACBasis r (natBits XA) B Tg ρ i = 1) with h | h <;> simp [h]
    rcases h01 with h | h <;> simp [h]

/-! ## The accumulator needs Boolean operands -/

/-- **The field row and the accumulator differ at a non-Boolean operand**, which is why the
program-level bridge (`RealizedProgram.ModularTailOk.row_eq_acc`) reads that the operand is
Boolean (`Bits01`): at the operand
`X_A = (2, 0, …)` (entry `2` at chunk `0`, bit `0`, `0` elsewhere) the field reading
`Σ_c Σ_b Conv(r_c)[i][b] · X_A[c][b]` is twice the matrix entry at chunk `0`, bit `0`, while the
accumulator of `natBits X_A` is `0`, since `natBits` reads `2` as `0`. They differ where that entry
is positive and twice it is below the characteristic. -/
theorem fieldRow_ne_acc_of_two {w nch : ℕ} {H K : Type*} [Field H] [Field K] [DecidableEq K]
    {p : ℕ} [CharP K p] (T : Finset ℕ) (B : MACBasis w H) (r : Fin nch → H)
    (hn : 0 < nch) (hw : 0 < w) (i : Fin w)
    (hm : 0 < Conv.matrix T (bitsNat B (r ⟨0, hn⟩)) i ⟨0, hw⟩)
    (h2 : 2 * Conv.matrix T (bitsNat B (r ⟨0, hn⟩)) i ⟨0, hw⟩ < p) :
    let XA : Fin nch → Fin w → K := fun c b => if c.1 = 0 ∧ b.1 = 0 then 2 else 0
    (∑ c, ∑ b, (Conv.matrix T (bitsNat B (r c)) i b : K) * XA c b) ≠
      (acc T B r (natBits XA) i : K) := by
  intro XA
  have hne : ∀ c b, XA c b ≠ 1 := by
    intro c b
    simp only [XA]
    split_ifs
    · intro h
      have h1 : (1 : K) = 0 := by linear_combination h
      exact one_ne_zero h1
    · exact zero_ne_one
  have hnb : natBits XA = fun _ _ => 0 := by
    funext c b
    simp [natBits, hne c b]
  have hacc : acc T B r (fun _ _ => 0) i = 0 := by
    simp [acc, applyConv, prodCoeffs]
  rw [hnb, hacc, Nat.cast_zero, Finset.sum_eq_single ⟨0, hn⟩ (fun c _ hc => ?_) (by simp),
    Finset.sum_eq_single ⟨0, hw⟩ (fun b _ hb => ?_) (by simp)]
  · simp only [XA, and_self, if_true]
    rw [mul_comm, ← Nat.cast_ofNat, ← Nat.cast_mul]
    exact (CharP.cast_eq_zero_iff K p _).not.2 (Nat.not_dvd_of_pos_of_lt (by omega) h2)
  · have : ¬ ((b : ℕ) = 0) := fun h0 => hb (Fin.ext h0)
    simp [XA, this]
  · refine Finset.sum_eq_zero fun b _ => ?_
    have : ¬ ((c : ℕ) = 0) := fun h0 => hc (Fin.ext h0)
    simp [XA, this]

end GordieHowe.ModularMac
