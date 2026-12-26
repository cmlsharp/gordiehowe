-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.Sampler.GrindReader
public import GordieHowe.SPBCS.Sampler.Preimage

/-!
# The rest of a stream after its word

A sampler that reads its word first (`Sampler.WordSplit`) reads the rest of the challenge off the
rest of the stream. Zero knowledge with grinding keeps the word bytes of the attempt the honest
search takes and draws the rest of its stream by preimage.

* `WordSplit.restSampler`: the sampler of the rest of the challenge, on the whole stream, reading
  only the bytes after the word. It rejects exactly where the sampler rejects
  (`restSampler_sample_eq_none_iff`), so the two have one rejection probability.
* `WordSplit.restPreimage`: a preimage sampler of it, from a preimage sampler of the sampler,
  drawing the word bytes uniformly.
* `WordSplit.withWord b s`: the stream `s` with its word bytes replaced by `b`; the sampler reads
  the word of `b` and the rest of the challenge of `s` (`sample_withWord`).
-/

@[expose] public section

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP
open scoped ENNReal

namespace Sampler.WordSplit

variable {k e : ℕ} {W X : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]
  {S : Sampler k e (W × X)} (w : S.WordSplit)

/-- **The stream `s` with its word bytes replaced by `b`.** -/
def withWord (b : Fin w.len → Byte) (s : Fin (k + e) → Byte) : Fin (k + e) → Byte :=
  (streamSplit w.len_le).symm (b, (streamSplit w.len_le s).2)

/-- The rest of the challenge on the whole stream: the bytes after the word. -/
def restSample (s : Fin (k + e) → Byte) : Option X :=
  w.rest (streamSplit w.len_le s).2

/-- **The sampler reads the word of the bytes and the rest of the challenge of the rest.** -/
theorem sample_eq_restSample (s : Fin (k + e) → Byte) :
    S.sample s = (w.restSample s).map fun y => (w.word (streamSplit w.len_le s).1, y) :=
  w.sample_eq s

/-- The sampler on a stream with its word bytes replaced. -/
theorem sample_withWord (b : Fin w.len → Byte) (s : Fin (k + e) → Byte) :
    S.sample (w.withWord b s) = (w.restSample s).map fun y => (w.word b, y) := by
  rw [w.sample_eq_restSample]
  simp [withWord, restSample]

/-- The rest of the challenge does not read the word bytes. -/
theorem restSample_withWord (b : Fin w.len → Byte) (s : Fin (k + e) → Byte) :
    w.restSample (w.withWord b s) = w.restSample s := by
  simp [withWord, restSample]

/-- **The rest of the challenge rejects exactly where the sampler rejects.** -/
theorem restSample_eq_none_iff (s : Fin (k + e) → Byte) :
    w.restSample s = none ↔ S.sample s = none := by
  rw [w.sample_eq_restSample, Option.map_eq_none_iff]

/-- The streams sampling `(u, y)` are those with the word bytes of `u` whose rest reads `y`. -/
theorem sample_eq_some_iff (s : Fin (k + e) → Byte) (u : W) (y : X) :
    S.sample s = some (u, y) ↔
      w.word (streamSplit w.len_le s).1 = u ∧ w.restSample s = some y := by
  rw [w.sample_eq_restSample]
  constructor
  · intro h
    obtain ⟨y', hy', he⟩ := Option.map_eq_some_iff.1 h
    simp only [Prod.mk.injEq] at he
    obtain ⟨hu, rfl⟩ := he
    exact ⟨hu, hy'⟩
  · rintro ⟨hu, hy⟩
    rw [hy, ← hu]
    rfl

/-- A fibre of the sampler is counted by the rests alone: the word bytes of `u` are one. -/
theorem card_sample_eq (u : W) (y : X) :
    (Finset.univ.filter fun s => S.sample s = some (u, y)).card =
      (Finset.univ.filter fun r => w.rest r = some y).card := by
  have h := card_filter_streamSplit w.len_le (fun b => w.word b = u) (fun r => w.rest r = some y)
  have h₁ : (Finset.univ.filter fun b => w.word b = u).card = 1 := by
    rw [Finset.card_eq_one]
    exact ⟨w.word.symm u, by ext b; simp [Equiv.eq_symm_apply]⟩
  rw [h₁, one_mul] at h
  rw [← h]
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact w.sample_eq_some_iff s u y

/-- A fibre of the rest is counted by the word bytes and the rests. -/
theorem card_restSample_eq_mul (y : X) :
    (Finset.univ.filter fun s => w.restSample s = some y).card =
      Fintype.card (Fin w.len → Byte) * (Finset.univ.filter fun r => w.rest r = some y).card := by
  have h := card_filter_streamSplit w.len_le (fun _ => True) (fun r => w.rest r = some y)
  rw [Finset.filter_true_of_mem fun _ _ => trivial, Finset.card_univ] at h
  simp only [true_and] at h
  exact h

/-- **Every rest of a challenge is read by as many streams**, since the fibres of the sampler
have one size. -/
theorem card_restSample_eq (y y' : X) :
    (Finset.univ.filter fun s => w.restSample s = some y).card =
      (Finset.univ.filter fun s => w.restSample s = some y').card := by
  rw [w.card_restSample_eq_mul, w.card_restSample_eq_mul, ← w.card_sample_eq (w.word 0),
    ← w.card_sample_eq (w.word 0), S.card_eq]

/-- **The sampler of the rest of the challenge**, on the whole stream. -/
def restSampler : Sampler k e X where
  sample := w.restSample
  default := S.default.2
  card_eq := w.card_restSample_eq

/-- **The sampler of the rest rejects with the sampler's rejection probability.** -/
theorem rejectionProb_restSampler : w.restSampler.rejectionProb = S.rejectionProb := by
  unfold Sampler.rejectionProb
  congr 1
  funext s
  exact propext (w.restSample_eq_none_iff s)

/-- **The coins of a preimage sampler drawing a stream of a fibre** number the coins over the size
of the fibre: every stream of the fibre is drawn by as many coins. -/
theorem _root_.GordieHowe.SPBCS.Sampler.Preimage.card_mul_card_fibre {C : Type} [Fintype C]
    [DecidableEq C] {S : Sampler k e C} (T : S.Preimage) {c : C} {s : Fin (k + e) → Byte}
    (hs : S.sample s = some c) :
    (Finset.univ.filter fun r => T.pre c r = s).card *
      (Finset.univ.filter fun s' => S.sample s' = some c).card = Fintype.card T.Coins := by
  classical
  set F := Finset.univ.filter fun s' => S.sample s' = some c
  have h := Finset.card_eq_sum_card_fiberwise (s := Finset.univ) (f := T.pre c) (t := F)
    fun r _ => by simp [F, T.sample_pre c r s hs]
  rw [Finset.sum_congr rfl fun s' hs' => T.card_eq c s' s (by simpa [F] using hs') hs,
    Finset.sum_const, smul_eq_mul, Finset.card_univ] at h
  rw [h, mul_comm]

/-- **A preimage sampler of the rest** from a preimage sampler `T` of the sampler: uniform word
bytes `b`, and the preimage of the word of `b` with the rest. -/
def restPreimage (T : S.Preimage) : w.restSampler.Preimage where
  Coins := T.Coins × (Fin w.len → Byte)
  pre y r := T.pre (w.word r.2, y) r.1
  sample_pre y r s hs := by
    have h := T.sample_pre (w.word r.2, y) r.1 (w.withWord r.2 s) (by
      rw [w.sample_withWord, show w.restSample s = some y from hs]
      rfl)
    exact ((w.sample_eq_some_iff _ _ _).1 h).2
  card_eq y s s' hs hs' := by
    classical
    -- the coins drawing `s₀` carry its word bytes, and draw it by `T`
    have hc : ∀ s₀, w.restSample s₀ = some y →
        (Finset.univ.filter fun r : T.Coins × (Fin w.len → Byte) =>
          T.pre (w.word r.2, y) r.1 = s₀).card =
          (Finset.univ.filter fun r₁ : T.Coins =>
            T.pre (w.word (streamSplit w.len_le s₀).1, y) r₁ = s₀).card := by
      intro s₀ hs₀
      have hb : ∀ r : T.Coins × (Fin w.len → Byte), T.pre (w.word r.2, y) r.1 = s₀ →
          r.2 = (streamSplit w.len_le s₀).1 := fun r hr => by
        have h₁ := T.sample_pre (w.word r.2, y) r.1 (w.withWord r.2 s₀) (by
          rw [w.sample_withWord, hs₀]
          rfl)
        rw [hr, w.sample_eq_some_iff] at h₁
        exact w.word.injective h₁.1.symm
      refine Finset.card_bij (fun r _ => r.1) ?_ ?_ ?_
      · intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
        rw [← hb r hr]
        exact hr
      · intro r hr r' hr' he
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hr'
        exact Prod.ext he ((hb r hr).trans (hb r' hr').symm)
      · intro r₁ hr₁
        exact ⟨(r₁, (streamSplit w.len_le s₀).1), by simpa using hr₁, rfl⟩
    have hS : ∀ s₀, w.restSample s₀ = some y →
        S.sample s₀ = some (w.word (streamSplit w.len_le s₀).1, y) := fun s₀ hs₀ =>
      (w.sample_eq_some_iff _ _ _).2 ⟨rfl, hs₀⟩
    rw [hc s hs, hc s' hs']
    have h₁ := T.card_mul_card_fibre (hS s hs)
    have h₂ := T.card_mul_card_fibre (hS s' hs')
    rw [S.card_eq _ (w.word (streamSplit w.len_le s').1, y)] at h₁
    have hpos : 0 < (Finset.univ.filter fun s₁ =>
        S.sample s₁ = some (w.word (streamSplit w.len_le s').1, y)).card :=
      Finset.card_pos.2 ⟨s', by simpa using hS s' hs'⟩
    exact Nat.eq_of_mul_eq_mul_right hpos (h₁.trans h₂.symm)


/-- **The test of a gate reads the word bytes alone**: on a stream with its word bytes replaced by
`b` it is the gate on the word of `b`. -/
theorem test_withWord (pass : W → Prop) [DecidablePred pass] (b : Fin w.len → Byte)
    (s : Fin (k + e) → Byte) : w.test pass (w.withWord b s) = decide (pass (w.word b)) := by
  simp [test, withWord]

/-- **A stream drawn by preimage of the rest, with given word bytes, samples the word of those
bytes and the drawn rest**, when the sampler accepts some stream. -/
theorem sample_withWord_restPreimage (T : S.Preimage) (hne : ∃ s, (S.sample s).isSome)
    (b : Fin w.len → Byte) (y : X) (r : (w.restPreimage T).Coins) :
    S.sample (w.withWord b ((w.restPreimage T).pre y r)) = some (w.word b, y) := by
  obtain ⟨s, hs⟩ := hne
  obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 hs
  -- the fibre of `y` under the rest is nonempty, since the rest's fibres have one size
  have hpos : 0 < (Finset.univ.filter fun s' => w.restSample s' = some y).card := by
    rw [w.card_restSample_eq y c.2]
    exact Finset.card_pos.2 ⟨s, by simpa using ((w.sample_eq_some_iff s c.1 c.2).1 hc).2⟩
  obtain ⟨s', hs'⟩ := Finset.card_pos.1 hpos
  have h := (w.restPreimage T).sample_pre y r s'
    (by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs'; exact hs')
  rw [w.sample_withWord]
  change (w.restSample _).map _ = _
  rw [show w.restSample ((w.restPreimage T).pre y r) = some y from h]
  rfl

end Sampler.WordSplit

end GordieHowe.SPBCS

namespace GordieHowe.SPBCS

/-- **A preimage samples its challenge** when the sampler accepts some stream: the fibres have one
size, so every fibre is nonempty. -/
theorem Sampler.Preimage.sample_pre_of_isSome {k e : ℕ} {C : Type} [Fintype C] [DecidableEq C]
    {S : Sampler k e C} (T : S.Preimage) (hne : ∃ s, (S.sample s).isSome) (c : C) (r : T.Coins) :
    S.sample (T.pre c r) = some c := by
  classical
  obtain ⟨s, hs⟩ := hne
  obtain ⟨c', hc⟩ := Option.isSome_iff_exists.1 hs
  have hpos : 0 < (Finset.univ.filter fun s' => S.sample s' = some c).card := by
    rw [S.card_eq c c']
    exact Finset.card_pos.2 ⟨s, by simpa using hc⟩
  obtain ⟨s', hs'⟩ := Finset.card_pos.1 hpos
  exact T.sample_pre c r s' (by simpa using hs')

end GordieHowe.SPBCS

/-! ### The head and the rest at every role -/

namespace GordieHowe.IOP.GrindRound

open GordieHowe.QROM GordieHowe.SPBCS

variable {k e : ℕ} {X : Type} [Fintype X] [DecidableEq X]

/-- **The rest of a challenge after its head**: the challenge without its word at a `check`, the
whole challenge at the other roles (whose head is empty). -/
def RestC : GrindRound → Type → Type
  | .off, X => X
  | .nonce nb, X => X × Nonce nb
  | .check _, X => X

instance restCFintype : (g : GrindRound) → (X : Type) → [Fintype X] → Fintype (g.RestC X)
  | .off, X, _ => inferInstanceAs (Fintype X)
  | .nonce nb, X, _ => inferInstanceAs (Fintype (X × Nonce nb))
  | .check _, X, _ => inferInstanceAs (Fintype X)

instance restCDecEq : (g : GrindRound) → (X : Type) → [DecidableEq X] → DecidableEq (g.RestC X)
  | .off, X, _ => inferInstanceAs (DecidableEq X)
  | .nonce nb, X, _ => inferInstanceAs (DecidableEq (X × Nonce nb))
  | .check _, X, _ => inferInstanceAs (DecidableEq X)

instance restCNonempty : (g : GrindRound) → (X : Type) → [Nonempty X] → Nonempty (g.RestC X)
  | .off, X, _ => inferInstanceAs (Nonempty X)
  | .nonce nb, X, _ => inferInstanceAs (Nonempty (X × Nonce nb))
  | .check _, X, _ => inferInstanceAs (Nonempty X)

/-- **What the rest of a challenge adds to its base challenge**: the nonce at a `nonce` role,
nothing at the others. -/
def RestExtra : GrindRound → Type
  | .nonce nb => Nonce nb
  | _ => Unit

instance restExtraFintype : (g : GrindRound) → Fintype g.RestExtra
  | .off => inferInstanceAs (Fintype Unit)
  | .nonce _ => inferInstanceAs (Fintype (Nonce _))
  | .check _ => inferInstanceAs (Fintype Unit)

instance restExtraNonempty : (g : GrindRound) → Nonempty g.RestExtra
  | .off => inferInstanceAs (Nonempty Unit)
  | .nonce _ => inferInstanceAs (Nonempty (Nonce _))
  | .check _ => inferInstanceAs (Nonempty Unit)

/-- **The rest of a challenge from its base challenge and what the rest adds.** -/
def RestC.equiv : (g : GrindRound) → (X : Type) → X × g.RestExtra ≃ g.RestC X
  | .off, _ => Equiv.prodPUnit _
  | .nonce _, _ => Equiv.refl _
  | .check _, _ => Equiv.prodPUnit _

/-- The base challenge of a rest. -/
def RestC.base (g : GrindRound) (y : g.RestC X) : X := ((RestC.equiv g X).symm y).1

namespace WordSplit

variable {g : GrindRound} {S : Sampler k e (g.widen X)}

/-- **The length of the head**: the word's bytes at a `check`, none at the other roles. -/
def headLen : {g : GrindRound} → {S : Sampler k e (g.widen X)} → g.WordSplit S → ℕ
  | .off, _, _ => 0
  | .nonce _, _, _ => 0
  | .check _, _, w => Sampler.WordSplit.len (w : Sampler.WordSplit _)

theorem headLen_le : {g : GrindRound} → {S : Sampler k e (g.widen X)} → (w : g.WordSplit S) →
    w.headLen ≤ k + e
  | .off, _, _ => Nat.zero_le _
  | .nonce _, _, _ => Nat.zero_le _
  | .check _, _, w => Sampler.WordSplit.len_le (w : Sampler.WordSplit _)

/-- **The head bytes of a stream.** -/
def head (w : g.WordSplit S) (s : Fin (k + e) → Byte) : Fin w.headLen → Byte :=
  (streamSplit w.headLen_le s).1

/-- **The stream `s` with its head bytes replaced by `b`.** -/
def withHead (w : g.WordSplit S) (b : Fin w.headLen → Byte) (s : Fin (k + e) → Byte) :
    Fin (k + e) → Byte :=
  (streamSplit w.headLen_le).symm (b, (streamSplit w.headLen_le s).2)

theorem head_withHead (w : g.WordSplit S) (b : Fin w.headLen → Byte) (s : Fin (k + e) → Byte) :
    w.head (w.withHead b s) = b := by
  simp [head, withHead]

/-- **A stream is its own head on itself.** -/
theorem withHead_head (w : g.WordSplit S) (s : Fin (k + e) → Byte) :
    w.withHead (w.head s) s = s := by
  simp [head, withHead]

/-- **The rest of a stream with its head replaced is the rest of the stream.** -/
theorem rest_withHead (w : g.WordSplit S) (b : Fin w.headLen → Byte) (s : Fin (k + e) → Byte) :
    (streamSplit w.headLen_le (w.withHead b s)).2 = (streamSplit w.headLen_le s).2 := by
  simp [withHead]

/-- **The sampler of the rest of a challenge**, on the whole stream: `Sampler.WordSplit.restSampler`
at a `check`, the sampler itself at the other roles. -/
def restSampler : {g : GrindRound} → {S : Sampler k e (g.widen X)} → g.WordSplit S →
    Sampler k e (g.RestC X)
  | .off, S, _ => S
  | .nonce _, S, _ => S
  | .check c, S, w => @Sampler.WordSplit.restSampler k e c.Word X _ _ _ _ S w

/-- **The challenge from the head bytes and the rest.** -/
def combine : {g : GrindRound} → {S : Sampler k e (g.widen X)} → (w : g.WordSplit S) →
    (Fin w.headLen → Byte) → g.RestC X → g.widen X
  | .off, _, _, _, y => y
  | .nonce _, _, _, _, y => y
  | .check _, _, w, b, y => ((w : Sampler.WordSplit _).word b, y)

/-- **What the head bytes and the rest add to the base challenge**: the word at a `check`, the
nonce of the rest at a `nonce` role. -/
def extraOf : {g : GrindRound} → {S : Sampler k e (g.widen X)} → (w : g.WordSplit S) →
    (Fin w.headLen → Byte) → g.RestC X → g.Extra
  | .off, _, _, _, _ => ()
  | .nonce _, _, _, _, y => y.2
  | .check _, _, w, b, _ => (w : Sampler.WordSplit _).word b

/-- **The challenge is the base challenge with what the head and rest add.** -/
theorem combine_eq_attach : {g : GrindRound} → {S : Sampler k e (g.widen X)} →
    (w : g.WordSplit S) → (b : Fin w.headLen → Byte) → (y : g.RestC X) →
    w.combine b y = g.attach (RestC.base g y) (w.extraOf b y)
  | .off, _, _, _, _ => rfl
  | .nonce _, _, _, _, _ => rfl
  | .check _, _, _, _, _ => rfl

/-- **The sampler reads the challenge off the head bytes and the rest.** -/
theorem sample_eq : {g : GrindRound} → {S : Sampler k e (g.widen X)} → (w : g.WordSplit S) →
    (s : Fin (k + e) → Byte) → S.sample s = (w.restSampler.sample s).map (w.combine (w.head s))
  | .off, _, _, _ => Option.map_id'.symm
  | .nonce _, _, _, _ => Option.map_id'.symm
  | .check _, _, w, s => Sampler.WordSplit.sample_eq_restSample (w : Sampler.WordSplit _) s

/-- **The rest does not read the head bytes.** -/
theorem restSampler_withHead : {g : GrindRound} → {S : Sampler k e (g.widen X)} →
    (w : g.WordSplit S) → (b : Fin w.headLen → Byte) → (s : Fin (k + e) → Byte) →
    w.restSampler.sample (w.withHead b s) = w.restSampler.sample s
  | .off, _, w, b, s => by
    have : w.withHead b s = s := by
      have h0 : b = (streamSplit w.headLen_le s).1 := funext fun i => i.elim0
      rw [withHead, h0, Prod.mk.eta, Equiv.symm_apply_apply]
    rw [this]
  | .nonce _, _, w, b, s => by
    have : w.withHead b s = s := by
      have h0 : b = (streamSplit w.headLen_le s).1 := funext fun i => i.elim0
      rw [withHead, h0, Prod.mk.eta, Equiv.symm_apply_apply]
    rw [this]
  | .check _, _, w, b, s => Sampler.WordSplit.restSample_withWord (w : Sampler.WordSplit _) b s

/-- **The test reads the head bytes alone.** -/
theorem test_withHead : {g : GrindRound} → {S : Sampler k e (g.widen X)} →
    (w : g.WordSplit S) → (b : Fin w.headLen → Byte) → (s s' : Fin (k + e) → Byte) →
    w.test (w.withHead b s) = w.test (w.withHead b s')
  | .off, _, _, _, _, _ => rfl
  | .nonce _, _, _, _, _, _ => rfl
  | .check c, S, w, b, s, s' =>
    (@Sampler.WordSplit.test_withWord k e c.Word X _ _ _ _ S w c.pass _ b s).trans
      (@Sampler.WordSplit.test_withWord k e c.Word X _ _ _ _ S w c.pass _ b s').symm

/-- **Streams with one head pass the test alike.** -/
theorem test_congr_head (w : g.WordSplit S) {s s' : Fin (k + e) → Byte}
    (h : w.head s = w.head s') :
    w.test s = w.test s' := by
  rw [← w.withHead_head s, ← w.withHead_head s', h]
  exact w.test_withHead _ _ _

/-- **The sampler of the rest rejects exactly where the sampler rejects.** -/
theorem restSampler_sample_eq_none_iff (w : g.WordSplit S) (s : Fin (k + e) → Byte) :
    w.restSampler.sample s = none ↔ S.sample s = none := by
  rw [w.sample_eq, Option.map_eq_none_iff]

/-- **The sampler of the rest rejects with the sampler's rejection probability.** -/
theorem rejectionProb_restSampler : {g : GrindRound} → {S : Sampler k e (g.widen X)} →
    (w : g.WordSplit S) → w.restSampler.rejectionProb = S.rejectionProb
  | .off, _, _ => rfl
  | .nonce _, _, _ => rfl
  | .check _, _, w => Sampler.WordSplit.rejectionProb_restSampler (w : Sampler.WordSplit _)

/-- **A preimage sampler of the rest** from one of the sampler: `Sampler.WordSplit.restPreimage`
at a `check`, the preimage sampler itself at the other roles. -/
def restPreimage : {g : GrindRound} → {S : Sampler k e (g.widen X)} →
    (w : g.WordSplit S) → S.Preimage → w.restSampler.Preimage
  | .off, _, _, T => T
  | .nonce _, _, _, T => T
  | .check c, S, w, T => @Sampler.WordSplit.restPreimage k e c.Word X _ _ _ _ S w T

/-- **A preimage of the rest with given head bytes samples the challenge of those bytes and the
rest**, when the sampler accepts some stream. -/
theorem sample_withHead_restPreimage : {g : GrindRound} → {S : Sampler k e (g.widen X)} →
    (w : g.WordSplit S) → (T : S.Preimage) → (∃ s, (S.sample s).isSome) →
    (b : Fin w.headLen → Byte) → (y : g.RestC X) → (r : (w.restPreimage T).Coins) →
    S.sample (w.withHead b ((w.restPreimage T).pre y r)) = some (w.combine b y)
  | .check _, _, w, T, hne, b, y, r =>
    Sampler.WordSplit.sample_withWord_restPreimage (w : Sampler.WordSplit _) T hne b y r
  | .off, S, w, T, hne, b, y, r => by
    rw [sample_eq, restSampler_withHead, head_withHead,
      Sampler.Preimage.sample_pre_of_isSome (S := w.restSampler) (w.restPreimage T) hne y r]
    rfl
  | .nonce _, S, w, T, hne, b, y, r => by
    rw [sample_eq, restSampler_withHead, head_withHead,
      Sampler.Preimage.sample_pre_of_isSome (S := w.restSampler) (w.restPreimage T) hne y r]
    rfl

end WordSplit

end GordieHowe.IOP.GrindRound
