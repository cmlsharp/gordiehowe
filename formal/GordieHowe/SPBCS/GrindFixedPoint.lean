-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.ZeroKnowledge

@[expose] public section

/-!
# The Fiat–Shamir fixed point of the prover with grinding

The answers of the spBCS prover with grinding (`answersW`) to its queries against an oracle `g`
read the prover and its write function only through the writes of its messages at the challenges
it derives, in global round order. For two provers `A` and `B` with write functions `wrA` and
`wrB` whose writes agree before global round `m` at the challenges `A` derives, at every counter
vector, the attempts of every challenge up to global round `m` agree
(`attW_answersW_congr_of_le`). A chain input reads the chains of the leaves before its leaf, the
final digests of the sites hidden from it, and its own chain before its round
(`attW_answersW`, `key_congr`, `finalsWith_congr_of_hides`); a message reads the challenges
before it and the counter of the challenge right after it (`honestMsg_congr`).

The search reads the answers only through the attempt streams (`attsW`): the taken streams and
counters are those of `attStreams` and `attCounters` (`attStreams_attsW`, `attCounters_attsW`),
as the honest search of `lib/random/transcript.h:400-440` takes them.
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm
open scoped BigOperators

variable {ι : Type} {k kN kS L e : ℕ} {t : SPTerm ι}

/-! ### Averages under a law close to uniform -/

open Finset in
/-- **The average of a `[0, 1]`-valued function along a map** is at most its uniform average plus
the distance of the image law from uniform. -/
theorem _root_.PMF.expect_comp_le_expect_add_tvDist {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (ξ : α → β) {φ : β → ℝ} (h0 : ∀ b, 0 ≤ φ b) (h1 : ∀ b, φ b ≤ 1) :
    𝔼 a, φ (ξ a) ≤ 𝔼 b, φ b +
      PMF.tvDist ((PMF.uniformOfFintype α).map ξ) (PMF.uniformOfFintype β) := by
  classical
  set p := (PMF.uniformOfFintype α).map ξ
  set q := PMF.uniformOfFintype β
  -- both averages as sums against the laws
  have hp : 𝔼 a, φ (ξ a) = ∑ b, (p b).toReal * φ b := by
    have hfin : ∀ b, p b * ENNReal.ofReal (φ b) ≠ ⊤ := fun b =>
      ENNReal.mul_ne_top (p.apply_ne_top b) ENNReal.ofReal_ne_top
    have hfin' : ∀ a, PMF.uniformOfFintype α a * ENNReal.ofReal (φ (ξ a)) ≠ ⊤ := fun a =>
      ENNReal.mul_ne_top (PMF.apply_ne_top _ a) ENNReal.ofReal_ne_top
    have hmap' : ∑' a, PMF.uniformOfFintype α a * ENNReal.ofReal (φ (ξ a)) =
        ∑' b, p b * ENNReal.ofReal (φ b) := by
      simp_rw [p, PMF.map_apply, ← ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_comm]
      refine tsum_congr fun a => ?_
      rw [tsum_eq_single (ξ a) fun b hb => by simp [hb]]
      simp
    have hmap : ∑ a, PMF.uniformOfFintype α a * ENNReal.ofReal (φ (ξ a)) =
        ∑ b, p b * ENNReal.ofReal (φ b) := by
      rw [tsum_fintype, tsum_fintype] at hmap'
      exact hmap'
    have h2 := congrArg ENNReal.toReal hmap
    rw [ENNReal.toReal_sum fun a _ => hfin' a, ENNReal.toReal_sum fun b _ => hfin b] at h2
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (h0 _),
      PMF.toReal_uniformOfFintype_apply] at h2
    rw [← h2, Fintype.expect_eq_sum_div_card, sum_div]
    exact sum_congr rfl fun a _ => by rw [inv_mul_eq_div]
  have hq : 𝔼 b, φ b = ∑ b, (q b).toReal * φ b := by
    rw [Fintype.expect_eq_sum_div_card, sum_div]
    exact sum_congr rfl fun b _ => by
      rw [PMF.toReal_uniformOfFintype_apply, inv_mul_eq_div]
  -- the difference is at most the positive part of `p - q`
  have hsum : ∑ b, ((p b).toReal - (q b).toReal) = 0 := by
    rw [sum_sub_distrib, PMF.sum_toReal, PMF.sum_toReal, sub_self]
  have hpos : ∑ b, ((p b).toReal - (q b).toReal) * φ b ≤
      ∑ b, (|(p b).toReal - (q b).toReal| + ((p b).toReal - (q b).toReal)) / 2 :=
    sum_le_sum fun b _ => by
      rcases le_total 0 ((p b).toReal - (q b).toReal) with hb | hb
      · rw [abs_of_nonneg hb]
        nlinarith [h1 b]
      · rw [abs_of_nonpos hb]
        nlinarith [h0 b]
  rw [hp, hq, PMF.tvDist_eq_sum]
  rw [← sum_div, sum_add_distrib, hsum, add_zero] at hpos
  have : ∑ b, (p b).toReal * φ b - ∑ b, (q b).toReal * φ b =
      ∑ b, ((p b).toReal - (q b).toReal) * φ b := by
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun b _ => by ring
  linarith

/-! ### Challenges with grinding read backwards -/

/-- **What grinding adds to composite challenges with grinding** (`GrindRound.extraOf` at each
challenge). -/
def _root_.GordieHowe.IOP.Chs.extrasOf {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
    {γ : GrindRoles n} (ch : Chs (withGrindingP P γ) t) : GrindExtras P γ t :=
  fun c => (c.role γ).extraOf (ch (c.withGrinding γ))

/-- **Composite challenges with grinding are their challenges without grinding with what grinding
adds.** -/
@[simp] theorem _root_.GordieHowe.IOP.Chs.attach_dropGrinding_extrasOf {n : ι → ℕ}
    {P : (j : ι) → ProtocolSpec (n j)} {γ : GrindRoles n} (ch : Chs (withGrindingP P γ) t) :
    Chs.attach ch.dropGrinding (Chs.extrasOf ch) = ch :=
  funext fun c => GrindRound.attach_drop_extraOf _ (ch c)

/-! ### A preimage sampler of every sampler -/

/-- **A preimage sampler of a sampler**, for proofs: the coins index the fibre of the challenge
in a fixed order (`Finset.equivFin`). All fibres have the size of the default challenge's fibre
(`Sampler.card_eq`), so the coins are that many, and at least one. -/
noncomputable def Sampler.fibrePreimage {C : Type} [Fintype C] [DecidableEq C]
    (S : Sampler k e C) : S.Preimage where
  Coins := Fin (max 1 (Finset.univ.filter fun s => S.sample s = some S.default).card)
  fintype := inferInstance
  nonempty := ⟨⟨0, by omega⟩⟩
  pre c r :=
    if hr : r.1 < (Finset.univ.filter fun s => S.sample s = some c).card then
      ((Finset.univ.filter fun s => S.sample s = some c).equivFin.symm ⟨r.1, hr⟩).1
    else fun _ => 0
  sample_pre c r s hs := by
    have hcard := S.card_eq c S.default
    have hpos : 0 < (Finset.univ.filter fun s => S.sample s = some c).card :=
      Finset.card_pos.2 ⟨s, by simp [hs]⟩
    have hr : r.1 < (Finset.univ.filter fun s => S.sample s = some c).card := by
      have := r.2
      omega
    rw [dite_eq_left hr]
    exact (Finset.mem_filter.1
      ((Finset.univ.filter fun s => S.sample s = some c).equivFin.symm ⟨r.1, hr⟩).2).2
  card_eq c s s' hs hs' := by
    have hcard := S.card_eq c S.default
    -- each stream of the fibre is drawn by exactly one coin
    have hone : ∀ s, S.sample s = some c →
        (Finset.univ.filter fun r : Fin (max 1
          (Finset.univ.filter fun s => S.sample s = some S.default).card) =>
          (if hr : r.1 < (Finset.univ.filter fun s => S.sample s = some c).card then
            ((Finset.univ.filter fun s => S.sample s = some c).equivFin.symm ⟨r.1, hr⟩).1
          else fun _ => 0) = s).card = 1 := by
      intro s hs
      set F := Finset.univ.filter fun s => S.sample s = some c with hF
      have hmem : s ∈ F := by simp [hF, hs]
      have hpos : 0 < F.card := Finset.card_pos.2 ⟨s, hmem⟩
      set a := F.equivFin ⟨s, hmem⟩
      rw [Finset.card_eq_one]
      refine ⟨⟨a.1, by have := a.2; omega⟩, ?_⟩
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      have hr : r.1 < F.card := by
        have := r.2
        omega
      rw [dite_eq_left hr]
      constructor
      · intro he
        have : F.equivFin.symm ⟨r.1, hr⟩ = ⟨s, hmem⟩ := Subtype.ext he
        have h2 := congrArg F.equivFin this
        rw [Equiv.apply_symm_apply] at h2
        exact Fin.ext (congrArg Fin.val h2 :)
      · intro he
        have hra : (⟨r.1, hr⟩ : Fin F.card) = a := Fin.ext (by simp only [he])
        rw [hra, Equiv.symm_apply_apply]
    rw [hone s hs, hone s' hs']

section

variable {Mg : Merges t} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {γ : GrindRoles n} {X : Type}
  {M : SPBCS Mg (withGrindingP P γ) X k kN kS L e} (G : Internal.GrindSearch M)

/-! ### The attempt streams of an answer list -/

variable (M) in
/-- **The attempt streams read from the answers `ws`**: attempt `⟨c, j⟩` is the answer at its
stream point (`attW`). -/
noncomputable def attsW (ws : List (Out k e)) : M.Att → Out k e := fun a => M.attW ws a.1 a.2

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- The attempts of a challenge among the attempt streams of `ws` are those of `ws`. -/
theorem attStream_attsW (ws : List (Out k e)) (c : ChIdx (withGrindingP P γ) t) :
    attStream (M.attsW ws) c = attemptSeq (M.attW ws c) := funext fun j => by
  unfold attStream attemptSeq
  split <;> rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The search on the attempt streams of `ws` takes the counters of `ws`.** -/
theorem attCounters_attsW (ws : List (Out k e)) : attCounters G (M.attsW ws) = cntW G ws :=
  funext fun c => by
    change searchIndex _ _ = _
    rw [attStream_attsW]
    rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The search on the attempt streams of `ws` takes the streams of `ws`.** -/
theorem attStreams_attsW (ws : List (Out k e)) : attStreams G (M.attsW ws) = streamW G ws :=
  funext fun c => by
    change attStream (M.attsW ws) c _ = _
    rw [attStream_attsW]
    rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The challenges of `ws` are those of the taken attempt streams.** -/
theorem chOfW_eq_chOfStreams (ws : List (Out k e)) :
    chOfW G ws = M.chOfStreams (attStreams G (M.attsW ws)) := by
  rw [attStreams_attsW]
  rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- The attempt streams of answer lists with the same attempts are equal. -/
theorem attsW_congr {ws ws' : List (Out k e)}
    (h : ∀ c : ChIdx (withGrindingP P γ) t, M.attW ws c = M.attW ws' c) :
    M.attsW ws = M.attsW ws' :=
  funext fun a => congrFun (h a.1) a.2

/-! ### Two provers whose writes agree in global round order -/

variable (A B : CausalProver (withGrindingP P γ) t X) (x : X) (σ : FiatShamirSalt kS)
  (wrA wrB : M.WriteFn) (g : Query k kN kS L → Out k e)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The attempts of two provers agree up to global round `m`** when their writes agree before
`m` at the challenges the first derives (`hwr`), at every counter vector. By strong induction on
the global round of the challenge: an attempt is the stream at the key of its chain input
(`attW_answersW`), which reads the chains of the leaves before its leaf, the final digests of the
sites hidden from it and its own chain before its round (`key_congr`,
`finalsWith_congr_of_hides`); every item of those chains is the write of a message before it,
which reads the challenges before it and the counter right after it (`honestMsg_congr`), or the
digest of a stream of an earlier challenge. -/
theorem attW_answersW_congr_of_le {m : ℕ}
    (hwr : ∀ (p : t.Leaf) (i : (withGrindingP P γ p.label).MessageIdx), p.off n + i.1.1 < m →
      ∀ J : ChIdx (withGrindingP P γ) t → ℕ,
        wrA p i (M.honestMsg A x (chOfW G (answersW G A x σ (fun _ => wrA) g)) J p i) =
          wrB p i (M.honestMsg B x (chOfW G (answersW G A x σ (fun _ => wrA) g)) J p i))
    (c : ChIdx (withGrindingP P γ) t) (hc : SPBCS.gIdx c ≤ m) :
    M.attW (answersW G A x σ (fun _ => wrA) g) c =
      M.attW (answersW G B x σ (fun _ => wrB) g) c := by
  set wsA := answersW G A x σ (fun _ => wrA) g with hwsA
  set wsB := answersW G B x σ (fun _ => wrB) g with hwsB
  induction hgc : SPBCS.gIdx c using Nat.strong_induction_on generalizing c with
  | _ N ih =>
    -- the attempts of every earlier challenge agree
    have hIH : ∀ d : ChIdx (withGrindingP P γ) t, SPBCS.gIdx d < N →
        M.attW wsA d = M.attW wsB d := fun d hd => ih _ hd d (by omega) rfl
    -- the chains up to a round below `N`, at counters agreeing up to that round
    have hchain : ∀ (q : t.Leaf) (R : ℕ) (JA JB : ChIdx (withGrindingP P γ) t → ℕ),
        q.off n + R ≤ N →
        (∀ d : (withGrindingP P γ q.label).ChallengeIdx, d.1.1 ≤ R → JA ⟨q, d⟩ = JB ⟨q, d⟩) →
        ∀ r ≤ R, chainW G A x wrA wsA JA q r = chainW G B x wrB wsB JB q r := by
      intro q R JA JB hR hJ r
      induction r with
      | zero => exact fun _ => rfl
      | succ r ihr =>
        intro hr
        rw [chainW, chainW, ihr (by omega)]
        congr 2
        unfold itemW
        by_cases hrn : r < n q.label
        · rw [dite_eq_left hrn, dite_eq_left hrn]
          by_cases hd : (withGrindingP P γ q.label).dir ⟨r, hrn⟩ = .P_to_V
          · rw [dite_eq_left hd, dite_eq_left hd]
            refine congrArg
              (fun w => (Item.write ⟨⟨⟨r, hrn⟩, hd⟩, w⟩ : Item k (M.comp q.label).W)) ?_
            have hmsg : M.honestMsg B x (chOfW G wsB) JB q ⟨⟨r, hrn⟩, hd⟩ =
                M.honestMsg B x (chOfW G wsA) JA q ⟨⟨r, hrn⟩, hd⟩ := by
              refine M.honestMsg_congr B x q _ (fun d hdq => ?_) (fun j hj => ?_) fun j hj => ?_
              · refine chOfW_congr G (hIH d ?_).symm
                have h1 := Leaf.Before.off_add_le n hdq
                have h2 := d.idx.1.2
                unfold SPBCS.gIdx
                omega
              · refine chOfW_congr G (hIH _ ?_).symm
                have : j.1.1 < r := hj
                unfold SPBCS.gIdx
                simp only
                omega
              · have hj' : j.1.1 = r + 1 := hj
                exact (hJ j (by omega)).symm
            rw [hmsg]
            exact hwr q _ (by simp only; omega) JA
          · rw [dite_eq_right hd, dite_eq_right hd, streamW_congr G (hIH _ (by
              unfold SPBCS.gIdx
              simp only [ProtocolSpec.chIdx]
              omega))]
        · rw [dite_eq_right hrn, dite_eq_right hrn]
    -- the full chains of the leaves before `c`'s leaf
    have hchs : ∀ q : t.Leaf, q.Before c.leaf →
        chsW G A x wrA wsA q = chsW G B x wrB wsB q := fun q hq => by
      have h1 := Leaf.Before.off_add_le n hq
      have h2 : c.leaf.off n ≤ N := by
        rw [← hgc]
        unfold SPBCS.gIdx
        omega
      refine hchain q (n q.label) _ _ (by omega) (fun d _ => cntW_congr G (hIH _ ?_)) _ le_rfl
      have h3 := d.1.2
      unfold SPBCS.gIdx
      simp only
      omega
    funext j
    rw [attW_answersW G A x σ (fun _ => wrA) g c j, attW_answersW G B x σ (fun _ => wrB) g c j]
    congr 2
    have hfs : ∀ s, Mg.Hides s (.leaf c.leaf) →
        M.fsW wsA s = M.fsW wsB s := fun s hs => by
      rw [← finalsWith_chsW G A x σ (fun _ => wrA) g, ← finalsWith_chsW G B x σ (fun _ => wrB) g]
      exact finalsWith_congr_of_hides hchs hs
    rw [key_congr (fun q hq => hchs q hq.1) hfs]
    congr 1
    refine hchain c.leaf c.idx.1.1 _ _ (by rw [← hgc]; rfl) (fun d hd => ?_) _ le_rfl
    unfold slotCounters
    by_cases hdr : d.1.1 = c.idx.1.1
    · rw [ite_eq_left ⟨rfl, hdr⟩, ite_eq_left ⟨rfl, hdr⟩]
    · rw [ite_eq_right fun h => hdr h.2, ite_eq_right fun h => hdr h.2]
      refine cntW_congr G (hIH _ ?_)
      have hN : c.leaf.off n + c.idx.1.1 = N := hgc
      have hd' : d.1.1 < c.idx.1.1 := lt_of_le_of_ne hd hdr
      unfold SPBCS.gIdx
      simp only
      omega

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The answers of two provers have the same attempts** when their writes agree at the
challenges the first derives, at every counter vector (`attW_answersW_congr_of_le` at the size of
the composite). -/
theorem attsW_answersW_congr
    (hwr : ∀ (p : t.Leaf) (i : (withGrindingP P γ p.label).MessageIdx)
      (J : ChIdx (withGrindingP P γ) t → ℕ),
        wrA p i (M.honestMsg A x (chOfW G (answersW G A x σ (fun _ => wrA) g)) J p i) =
          wrB p i (M.honestMsg B x (chOfW G (answersW G A x σ (fun _ => wrA) g)) J p i)) :
    M.attsW (answersW G A x σ (fun _ => wrA) g) = M.attsW (answersW G B x σ (fun _ => wrB) g) :=
  attsW_congr fun c => attW_answersW_congr_of_le G A B x σ wrA wrB g
    (m := t.size n) (fun p i _ J => hwr p i J) c (SPBCS.gIdx_lt_size c).le

/-! ### The attempts of a prover are uniform up to the key-collision bound -/

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The attempt streams of a prover are dominated by uniform ones**: for write functions with
the laws of the bound (`WriteLaws`), over a uniform oracle the attempt streams of the answers fall
in `B` with probability at most that of uniform attempt streams plus `keyCollisionBound`. The
queries repeat with probability at most `keyCollisionBound` (`prob_not_nodup_le`), and distinct
queries have uniform answers, whose stream points are distinct (`prob_nodup_ansList_le`,
`prob_attOf_eq`). -/
theorem prob_attsW_answersW_mem_le (prv : CausalProver (withGrindingP P γ) t X) (x : X)
    (σ : FiatShamirSalt kS) {wrOf : (Query k kN kS L → Out k e) → M.WriteFn} (hwr : WriteLaws wrOf)
    (B : Set (M.Att → Out k e)) :
    Pr[h ← (Query k kN kS L → Out k e) : M.attsW (answersW G prv x σ wrOf h) ∈ B] ≤
      Pr[s ← (M.Att → Out k e) : s ∈ B] + M.keyCollisionBound := by
  classical
  set N := totalQ Mg n M.roundAttempts
  set q := strategy G prv x σ wrOf
  have hdom : ∀ j ws h, SPBCS.IsChainQuery (q j ws h) := fun j ws h =>
    isChainQuery_strategy G prv x σ wrOf j ws h
  have hloc : ∀ j ws (h₁ h₂ : Query k kN kS L → Out k e),
      (∀ a, ¬ SPBCS.IsChainQuery a → h₁ a = h₂ a) → q j ws h₁ = q j ws h₂ :=
    strategy_congr_oracle G prv x σ wrOf hwr
  let vec : (Query k kN kS L → Out k e) → Fin N → Out k e := fun h j =>
    (ansList q h N)[j.1]'(by simp)
  let ev : ((c : ChIdx (withGrindingP P γ) t) → Fin (M.attempts c) → Out k e) → Prop :=
    fun v => (fun a : M.Att => v a.1 a.2) ∈ B
  have hso : ∀ h, M.attsW (answersW G prv x σ wrOf h) = fun a : M.Att => M.attOf (vec h) a.1 a.2 :=
    fun h => funext fun a => by
      simp only [attsW, attW, attOf, vec, ansAt, answersW]
      rw [List.getElem?_eq_getElem (by simp; exact M.posXA_lt a.1 a.2)]
      rfl
  have hcover : ∀ h, M.attsW (answersW G prv x σ wrOf h) ∈ B →
      ¬ (qryList q h N).Nodup ∨ ((qryList q h N).Nodup ∧ ev (M.attOf (vec h))) := fun h hh => by
    by_cases hnd : (qryList q h N).Nodup
    · exact Or.inr ⟨hnd, by rw [hso] at hh; exact hh⟩
    · exact Or.inl hnd
  have hnodup : Pr[h ← (Query k kN kS L → Out k e) : (qryList q h N).Nodup ∧ ev (M.attOf (vec h))] ≤
      Pr[s ← (M.Att → Out k e) : s ∈ B] := by
    refine (prob_nodup_ansList_le hdom hloc N fun a => ev (M.attOf a)).trans_eq ?_
    rw [M.prob_attOf_eq ev]
    exact (QROM.probUniform_equiv (Equiv.piCurry fun _ _ => Out k e) ev).symm
  calc _ ≤ Pr[h ← (Query k kN kS L → Out k e) : ¬ (qryList q h N).Nodup ∨
        ((qryList q h N).Nodup ∧ ev (M.attOf (vec h)))] := QROM.probUniform_mono hcover
    _ ≤ M.keyCollisionBound + Pr[s ← (M.Att → Out k e) : s ∈ B] :=
        (probUniform_or_le _ _).trans (add_le_add (prob_not_nodup_le G prv x σ wrOf hwr) hnodup)
    _ = _ := add_comm _ _

/-! ### The base challenges of uniform attempt streams -/

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **Where a sampler accepts no stream the overrun is at least one.** -/
theorem one_le_overrun_of_not
    (hne : ¬ ∀ c : ChIdx (withGrindingP P γ) t,
      ∃ s, (((M.comp c.leaf.label).sampler c.idx).sample s).isSome) :
    1 ≤ M.overrun := by
  obtain ⟨c, hc⟩ := not_forall.1 hne
  have hnone : ∀ s, ((M.comp c.leaf.label).sampler c.idx).sample s = none := fun s =>
    Option.not_isSome_iff_eq_none.1 fun h => hc ⟨s, h⟩
  have hrej : ((M.comp c.leaf.label).sampler c.idx).rejectionProb = 1 := by
    unfold Sampler.rejectionProb
    simp only [hnone]
    exact (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun s _ => trivial
  rw [← hrej]
  exact Finset.single_le_sum (f := fun c : ChIdx (withGrindingP P γ) t =>
    ((M.comp c.leaf.label).sampler c.idx).rejectionProb) (fun _ _ => bot_le)
    (Finset.mem_univ c)

/-- **The base challenges of uniform attempt streams are uniform up to the overrun**: the
search reads only the heads of the attempts (`headSelect_attTaken`), so uniform attempts are
uniform attempts with the rests of the taken ones fresh (`map_spliceAtts_uniform`); fresh
streams are the preimages of uniform rests up to the overrun (`tvDist_freshStreams_le`, at the
preimage samplers `Sampler.fibrePreimage`), and the challenges of those are uniform base
challenges with what grinding adds (`chOfStreams_spliceAtts`). -/
theorem tvDist_dropGrinding_chOfStreams_le :
    PMF.tvDist ((PMF.uniformOfFintype (M.Att → Out k e)).map fun s =>
        (M.chOfStreams (attStreams G s)).dropGrinding)
      (PMF.uniformOfFintype (Chs P t)) ≤ M.overrun.toReal := by
  classical
  by_cases hne : ∀ c : ChIdx (withGrindingP P γ) t,
      ∃ s, (((M.comp c.leaf.label).sampler c.idx).sample s).isSome
  · let T : M.Preimages := fun c => Sampler.fibrePreimage _
    let ξ : (M.Att → Out k e) → Chs P t := fun s => (M.chOfStreams (attStreams G s)).dropGrinding
    let D : Type := (Chs P t × ((c : ChIdx (withGrindingP P γ) t) →
      (c.dropGrinding.role γ).RestExtra)) × ∀ c, (restPreAt G T c).Coins
    have h1 : (PMF.uniformOfFintype (M.Att → Out k e)).map ξ =
        (PMF.uniformOfFintype (M.Att → Out k e)).bind fun s' =>
          (PMF.uniformOfFintype (ChIdx (withGrindingP P γ) t → Out k e)).map fun f =>
            ξ (spliceAtts G s' f) := by
      conv_lhs => rw [← map_spliceAtts_uniform G]
      rw [PMF.map_comp, PMF.uniformOfFintype_prod_eq_bind, PMF.map_bind]
      congr 1
      funext s'
      rw [PMF.map_comp]
      rfl
    have hξ : ∀ s' (d : D), ξ (spliceAtts G s' (freshStreams G T d.1.1 d.1.2 d.2)) = d.1.1 :=
      fun s' d => by
        simp only [ξ]
        rw [chOfStreams_spliceAtts G T hne, Chs.dropGrinding_attach]
    have h2 : PMF.uniformOfFintype (Chs P t) =
        (PMF.uniformOfFintype (M.Att → Out k e)).bind fun s' =>
          ((PMF.uniformOfFintype D).map fun d => freshStreams G T d.1.1 d.1.2 d.2).map fun f =>
            ξ (spliceAtts G s' f) := by
      have hc : ∀ s', ((PMF.uniformOfFintype D).map fun d => freshStreams G T d.1.1 d.1.2 d.2).map
          (fun f => ξ (spliceAtts G s' f)) = PMF.uniformOfFintype (Chs P t) := fun s' => by
        rw [PMF.map_comp]
        simp only [Function.comp_def, hξ]
        rw [show (fun d : D => d.1.1) = Prod.fst ∘ Prod.fst from rfl, ← PMF.map_comp,
          PMF.uniformOfFintype_prod_map_fst, PMF.uniformOfFintype_prod_map_fst]
      simp only [hc, PMF.bind_const]
    rw [h1, h2]
    refine (PMF.tvDist_uniformOfFintype_bind_le _ _).trans ?_
    refine (Finset.expect_le_expect fun s' _ =>
      (PMF.tvDist_map_le _ _ _).trans (tvDist_freshStreams_le G T)).trans ?_
    rw [Finset.expect_const Finset.univ_nonempty]
  · refine (PMF.tvDist_le_one _ _).trans ?_
    have := ENNReal.toReal_mono M.overrun_ne_top (one_le_overrun_of_not hne)
    simpa using this

/-- **Averages at the base challenges of uniform attempt streams**: a `[0, 1]`-valued function
of the base challenges averages over uniform attempt streams to at most its uniform average plus
the overrun (`tvDist_dropGrinding_chOfStreams_le`). -/
theorem expect_dropGrinding_chOfStreams_le {φ : Chs P t → ℝ} (h0 : ∀ b, 0 ≤ φ b)
    (h1 : ∀ b, φ b ≤ 1) :
    𝔼 s : M.Att → Out k e, φ (M.chOfStreams (attStreams G s)).dropGrinding ≤
      𝔼 b, φ b + M.overrun.toReal :=
  (PMF.expect_comp_le_expect_add_tvDist _ h0 h1).trans
    (add_le_add le_rfl (tvDist_dropGrinding_chOfStreams_le G))

end

end GordieHowe.SPBCS
