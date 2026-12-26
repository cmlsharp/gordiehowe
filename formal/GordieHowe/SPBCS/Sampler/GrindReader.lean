-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.Sampler.ChallengeReader
public import GordieHowe.Model.IOP.WithGrinding
public import GordieHowe.Model.IOP.GrindPoints

/-!
# The readers of a protocol with grinding

At a challenge point with a proof-of-work check, the C++ first reads the check's word from the
stream, then the point's challenges (`lib/random/transcript.h:157-184`, `:400-408`: the test
`grind_ok` reads the first `grind_test_bytes(w)` bytes, and the draws of the point follow them).

* `GrindingCheck.ByteWord c`: the word of the check `c` as a byte string; `ByteWord.powBytes w`
  for the C++ check of `w` bits.
* `GrindRound.WordReader g`: what the reader of a round with role `g` needs beyond the reader of
  its challenge: the byte word at a `check`, nothing elsewhere.
* `CReader.widen g w r`: the reader of a challenge with grinding. At a `check` round, the word
  first and then `r`, with the point granted the word's bytes. At a `nonce` role on a challenge
  round, `r` and then the nonce bytes. `r` itself at `off`.
* `SpecReaders.withGrinding`: the readers of `P.withGrinding r`, each round's reader widened by its
  role; `withGrinding_off`: at no grinding the readers of `P`, by `rfl`.
* `Sampler.WordSplit S`: the sampler `S` of word–challenge pairs reads the word off the stream's
  first bytes and the rest of the challenge off the rest. Its test of a gate on the word
  (`WordSplit.test`) agrees with the gate on every sampled challenge, passes with the gate's
  density, and is independent of rejection. `GrindRound.WordSplit g S`: the product form at a
  `check` role, nothing at the other roles; the honest search applies its test to each attempt.
  `SpecReaders.wordSplit_withGrinding`: the samplers of the widened readers have it at every
  round.
-/

public section

namespace GordieHowe.IOP

/-- **The word of a check as a byte string**: `len` bytes, read as a word by `equiv`. The C++
reads the word of a ground point as the first `grind_test_bytes(w)` stream bytes
(`lib/random/transcript.h:180`). -/
structure GrindingCheck.ByteWord (c : GrindingCheck) where
  /-- The number of bytes of the word. -/
  len : ℕ
  /-- The word read from its bytes. -/
  equiv : (Fin len → Fin 256) ≃ c.Word

/-- **The byte word of the C++ check of `w` bits**: the `⌈w/8⌉` test bytes themselves
(`lib/random/transcript.h:180`, `grind_test_bytes`). -/
@[expose] def GrindingCheck.ByteWord.powBytes (w : ℕ) : (GrindingCheck.powBytes w).ByteWord :=
  ⟨grindTestBytes w, Equiv.refl _⟩

/-- **What the reader of a round needs beyond its challenge's reader**: the byte word of the check
at a `check` role, nothing elsewhere. -/
@[expose] def GrindRound.WordReader : GrindRound → Type
  | .off => Unit
  | .nonce _ => Unit
  | .check c => c.ByteWord

/-- **The bytes the word of a round reads**: the word's length at a `check` role, `0` elsewhere. -/
@[expose] def GrindRound.wordLen : (g : GrindRound) → g.WordReader → ℕ
  | .off, _ => 0
  | .nonce _, _ => 0
  | .check _, w => w.len

/-- **The word reader of a role at grinding points**, from the point at the round (`a`) and the
point at the round after it (`b`): the test bytes of the point's bits at a check
(`ByteWord.powBytes`), nothing at a nonce or `off`. -/
@[expose] def GrindRound.pointWordReader : (a b : Option GrindPoint) →
    (((a.map fun g => GrindRound.check (.powBytes g.bits)).getD
      ((b.map fun g => GrindRound.nonce g.nonceBytes).getD .off))).WordReader
  | some g, _ => GrindingCheck.ByteWord.powBytes g.bits
  | none, some _ => ()
  | none, none => ()

/-- **The word reader of every round at the points `pts`** (`GrindRound.pointWordReader` at the
round's point and the next round's). -/
@[expose] def ProtocolSpec.pointWordReader {n : ℕ} (P : ProtocolSpec n) (pts : List GrindPoint)
    (i : Fin n) : (P.pointRoles pts i).WordReader :=
  GrindRound.pointWordReader (P.pointAt pts i) (P.nextPoint pts i)

/-- **The word reader of every round of every component at the points `pts`**
(`GrindRoles.ofPoints`, `ProtocolSpec.pointWordReader`). -/
@[expose] def GrindRoles.ofPointsWordReader {ι : Type} [DecidableEq ι] {n : ι → ℕ}
    (P : (j : ι) → ProtocolSpec (n j)) (pts : List (ι × GrindPoint)) (j : ι) (i : Fin (n j)) :
    (GrindRoles.ofPoints P pts j i).WordReader :=
  (P j).pointWordReader _ i

end GordieHowe.IOP

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP

/-! ### The reader of a challenge with grinding -/

namespace CReader

variable {X : Type} [Fintype X]

/-- **The reader of a challenge with grinding** at the role `g`: at a `check`, the word first
(the C++ test bytes, `lib/random/transcript.h:157-184`) and then `r`, with the point granted the
word's bytes so that `r` keeps its budget; at a `nonce` role on a challenge round, `r` and then
the nonce bytes; `r` at `off`. -/
@[expose] def widen : (g : GrindRound) → g.WordReader → CReader X → CReader (g.widen X)
  | .off, _, r => r
  | .nonce nb, _, r => r.prod (binary (Equiv.refl (Nonce nb)))
  | .check _, w, r => ((binary w.equiv).prod r).extend w.len

@[simp] theorem widen_off (w : GrindRound.off.WordReader) (r : CReader X) :
    widen .off w r = r := rfl

theorem widen_check {c : GrindingCheck} (w : (GrindRound.check c).WordReader) (r : CReader X) :
    widen (.check c) w r = ((binary w.equiv).prod r).extend w.len := rfl

/-- The grant of the reader with grinding: `r`'s, plus the word's bytes at a `check`. -/
theorem widen_grant (g : GrindRound) (w : g.WordReader) (r : CReader X) :
    (widen g w r).grant = r.grant + g.wordLen w := by
  cases g <;> simp [widen, prod, extend, binary, GrindRound.wordLen, Nat.add_comm]

/-- The load of the reader with grinding at a `check`: one more draw of the word's bytes. -/
theorem widen_load_check {c : GrindingCheck} (w : (GrindRound.check c).WordReader)
    (r : CReader X) : (widen (.check c) w r).load = Load.add ⟨1, w.len⟩ r.load := rfl

/-- The load of the reader with grinding at a `nonce` role: one more draw of the nonce bytes. -/
theorem widen_load_nonce {nb : ℕ} (w : (GrindRound.nonce nb).WordReader) (r : CReader X) :
    (widen (.nonce nb) w r).load = r.load.add ⟨1, nb⟩ := rfl

end CReader

namespace SpecReaders

variable {n : ℕ} {P : ProtocolSpec n}

/-- **The readers of a protocol with grinding** (`ProtocolSpec.withGrinding`): each round's reader
widened by its role (`CReader.widen`), the word readers `wr` at the `check` roles. -/
@[expose] def withGrinding [hF : ∀ i, Fintype (P.Challenge i)] (R : SpecReaders P) (r : Fin n → GrindRound)
    (wr : ∀ i : P.ChallengeIdx, (r i.1).WordReader) : SpecReaders (P.withGrinding r) :=
  fun i => @CReader.widen _ (hF ⟨i.1, i.2⟩) (r i.1) (wr ⟨i.1, i.2⟩) (R ⟨i.1, i.2⟩)

/-- **At no grinding the readers are `R`.** -/
theorem withGrinding_off [∀ i, Fintype (P.Challenge i)] (R : SpecReaders P) (wr : ∀ _ : P.ChallengeIdx, GrindRound.off.WordReader) :
    R.withGrinding (fun _ => .off) wr = R := rfl

end SpecReaders

/-! ### Splitting a stream after its first bytes -/

section Split

variable {b M : ℕ}

/-- **A stream split after its first `b` bytes**: the first `b` bytes and the rest. -/
def streamSplit (h : b ≤ M) : (Fin M → Byte) ≃ (Fin b → Byte) × (Fin (M - b) → Byte) where
  toFun s := (fun i => s (Fin.castLE h i), fun j => s ⟨b + j, by omega⟩)
  invFun p i := if hi : (i : ℕ) < b then p.1 ⟨i, hi⟩ else p.2 ⟨i - b, by omega⟩
  left_inv s := by
    funext i
    by_cases hi : (i : ℕ) < b
    · simp [hi, Fin.castLE]
    · simp only [hi, dite_false]
      congr 1
      ext
      simp only
      omega
  right_inv p := by
    ext i
    · simp [Fin.castLE]
    · simp only [Nat.not_lt.2 (Nat.le_add_right b _), dite_false, Nat.add_sub_cancel_left]

/-- **Counting a property of the two parts of a stream** is counting each part. -/
theorem card_filter_streamSplit (h : b ≤ M) (A : (Fin b → Byte) → Prop) [DecidablePred A]
    (B : (Fin (M - b) → Byte) → Prop) [DecidablePred B] :
    (Finset.univ.filter fun s => A (streamSplit h s).1 ∧ B (streamSplit h s).2).card =
      (Finset.univ.filter A).card * (Finset.univ.filter B).card := by
  rw [← Finset.card_product, ← Finset.filter_product]
  refine Finset.card_bij (fun s _ => streamSplit h s) (by simp) ?_ ?_
  · intro s _ s' _ he
    exact (streamSplit h).injective he
  · intro p hp
    refine ⟨(streamSplit h).symm p, ?_, by simp⟩
    simpa using hp

/-- The stream after its first `b` bytes, as a list, is the list of the rest. -/
theorem drop_ofFn_streamSplit (h : b ≤ M) (s : Fin M → Byte) :
    (List.ofFn s).drop b = List.ofFn (streamSplit h s).2 := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp [streamSplit]

end Split

/-! ### The word read first -/

namespace Sampler

variable {k e : ℕ} {W X : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X]

/-- **The sampler reads its word first** (`lib/random/transcript.h:157-184`, `:400-408`: the C++
tests the first `grind_test_bytes(w)` bytes of the point's stream, then draws the challenges
after them): the stream splits after its first `len` bytes (`streamSplit`), the word is read off
those bytes (`word`), and the rest of the challenge off the rest of the stream (`rest`). -/
structure WordSplit (S : Sampler k e (W × X)) where
  /-- The number of bytes of the word. -/
  len : ℕ
  len_le : len ≤ k + e
  /-- The word read from its bytes. -/
  word : (Fin len → Byte) ≃ W
  /-- The rest of the challenge read from the rest of the stream. -/
  rest : (Fin (k + e - len) → Byte) → Option X
  sample_eq : ∀ s, S.sample s =
    (rest (streamSplit len_le s).2).map fun y => (word (streamSplit len_le s).1, y)

namespace WordSplit

variable {S : Sampler k e (W × X)} (w : S.WordSplit) (pass : W → Prop) [DecidablePred pass]

/-- **The test of a gate on the word**, on the stream: the gate on the word of the first bytes.
The honest search applies it to each attempt. -/
@[expose] def test (s : Fin (k + e) → Byte) : Bool :=
  decide (pass (w.word (streamSplit w.len_le s).1))

/-- The test agrees with the gate on every sampled challenge. -/
theorem test_iff (s : Fin (k + e) → Byte) (y : W × X) (hs : S.sample s = some y) :
    w.test pass s = true ↔ pass y.1 := by
  rw [w.sample_eq] at hs
  obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hs
  simp [test]

/-- The sampler rejects exactly when the rest of the challenge is not read off the rest of the
stream. -/
theorem sample_eq_none_iff (s : Fin (k + e) → Byte) :
    S.sample s = none ↔ w.rest (streamSplit w.len_le s).2 = none := by
  rw [w.sample_eq, Option.map_eq_none_iff]

private theorem card_test_eq :
    (Finset.univ.filter fun s : Fin (k + e) → Byte => w.test pass s = true).card =
      (Finset.univ.filter pass).card * Fintype.card (Fin (k + e - w.len) → Byte) := by
  classical
  have h₁ := card_filter_streamSplit w.len_le (fun v => pass (w.word v))
    (fun _ : Fin (k + e - w.len) → Byte => True)
  simp only [and_true, Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ] at h₁
  have h₂ : (Finset.univ.filter fun v : Fin w.len → Byte => pass (w.word v)).card =
      (Finset.univ.filter pass).card :=
    Finset.card_bij (fun v _ => w.word v) (by simp) (fun _ _ _ _ h => w.word.injective h)
      fun u hu => ⟨w.word.symm u, by simpa using hu, by simp⟩
  rw [← h₂, ← h₁]
  simp only [test, decide_eq_true_eq]

/-- **The test passes with the density of the gate.** -/
theorem card_test :
    (Finset.univ.filter fun s : Fin (k + e) → Byte => w.test pass s = true).card *
        Fintype.card (W × X) =
      (Finset.univ.filter fun y : W × X => pass y.1).card * Fintype.card (Fin (k + e) → Byte) := by
  classical
  have h₃ : (Finset.univ.filter fun y : W × X => pass y.1).card =
      (Finset.univ.filter pass).card * Fintype.card X := by
    rw [← Finset.card_univ (α := X), ← Finset.card_product, ← Finset.filter_product_left]
    rfl
  have hS : Fintype.card (Fin (k + e) → Byte) =
      Fintype.card (Fin w.len → Byte) * Fintype.card (Fin (k + e - w.len) → Byte) := by
    rw [Fintype.card_congr (streamSplit w.len_le), Fintype.card_prod]
  have hW : Fintype.card W = Fintype.card (Fin w.len → Byte) := Fintype.card_congr w.word.symm
  rw [card_test_eq, h₃, Fintype.card_prod, hS, hW]
  ring

/-- **The test is independent of rejection.** -/
theorem card_test_reject :
    (Finset.univ.filter fun s => w.test pass s = true ∧ S.sample s = none).card *
        Fintype.card (Fin (k + e) → Byte) =
      (Finset.univ.filter fun s => S.sample s = none).card *
        (Finset.univ.filter fun s => w.test pass s = true).card := by
  classical
  set B : (Fin (k + e - w.len) → Byte) → Prop := fun u => w.rest u = none
  have h₁ : (Finset.univ.filter fun s => w.test pass s = true ∧ S.sample s = none).card =
      (Finset.univ.filter fun v => pass (w.word v)).card * (Finset.univ.filter B).card := by
    rw [← card_filter_streamSplit w.len_le]
    simp only [test, decide_eq_true_eq, w.sample_eq_none_iff, B]
  have h₂ : (Finset.univ.filter fun s => S.sample s = none).card =
      (Finset.univ.filter fun _ : Fin w.len → Byte => True).card * (Finset.univ.filter B).card := by
    rw [← card_filter_streamSplit w.len_le]
    simp only [true_and, w.sample_eq_none_iff, B]
  have h₃ : (Finset.univ.filter fun s => w.test pass s = true).card =
      (Finset.univ.filter fun v => pass (w.word v)).card *
        (Finset.univ.filter fun _ : Fin (k + e - w.len) → Byte => True).card := by
    rw [← card_filter_streamSplit w.len_le]
    simp [test]
  have hS : Fintype.card (Fin (k + e) → Byte) =
      Fintype.card (Fin w.len → Byte) * Fintype.card (Fin (k + e - w.len) → Byte) := by
    rw [Fintype.card_congr (streamSplit w.len_le), Fintype.card_prod]
  rw [h₁, h₂, h₃, Finset.filter_true_of_mem (fun _ _ => trivial),
    Finset.filter_true_of_mem (fun _ _ => trivial), Finset.card_univ, Finset.card_univ, hS]
  ring

end WordSplit

end Sampler

end GordieHowe.SPBCS

namespace GordieHowe.IOP.GrindRound

open GordieHowe.QROM GordieHowe.SPBCS

variable {k e : ℕ} {X : Type} [Fintype X] [DecidableEq X]

/-- **The sampler of a round with grinding reads its gate's word first**: at a `check` role, the
product form `Sampler.WordSplit`; nothing at the other roles, whose gates always pass. -/
@[expose] def WordSplit : (g : GrindRound) → Sampler k e (g.widen X) → Type
  | .off, _ => Unit
  | .nonce _, _ => Unit
  | .check _, S => Sampler.WordSplit S

/-- **The test of the round's gate on the stream** (`Sampler.WordSplit.test` at a `check`), the
test the honest search applies to each attempt; it always passes at the other roles. -/
@[expose] def WordSplit.test : {g : GrindRound} → {S : Sampler k e (g.widen X)} → g.WordSplit S →
    (Fin (k + e) → Byte) → Bool
  | .off, _, _, _ => true
  | .nonce _, _, _, _ => true
  | .check c, _, w, s => Sampler.WordSplit.test (w : Sampler.WordSplit _) c.pass s

/-- **The test agrees with the gate on every sampled challenge.** -/
theorem WordSplit.test_iff : {g : GrindRound} → {S : Sampler k e (g.widen X)} →
    (w : g.WordSplit S) → ∀ s y, S.sample s = some y → (w.test s = true ↔ g.Passes y)
  | .off, _, _, _, _, _ => iff_of_true rfl trivial
  | .nonce _, _, _, _, _, _ => iff_of_true rfl trivial
  | .check c, _, w, s, y, hs => Sampler.WordSplit.test_iff (w : Sampler.WordSplit _) c.pass s y hs

/-- **The test passes with the density of the gate.** -/
theorem WordSplit.card_test : {g : GrindRound} → {S : Sampler k e (g.widen X)} →
    (w : g.WordSplit S) →
    (Finset.univ.filter fun s => w.test s = true).card * Fintype.card (g.widen X) =
      (Finset.univ.filter (g.Passes (X := X))).card * Fintype.card (Fin (k + e) → Byte)
  | .off, _, w => by
    have h1 : (Finset.univ.filter fun s => w.test s = true) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ => rfl
    have h2 : (Finset.univ.filter (Passes (X := X) .off)) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ => trivial
    rw [h1, h2, Finset.card_univ, Finset.card_univ, mul_comm]
  | .nonce nb, _, w => by
    have h1 : (Finset.univ.filter fun s => w.test s = true) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ => rfl
    have h2 : (Finset.univ.filter (Passes (X := X) (.nonce nb))) = Finset.univ :=
      Finset.filter_true_of_mem fun _ _ => trivial
    rw [h1, h2, Finset.card_univ, Finset.card_univ, mul_comm]
  | .check c, _, w => Sampler.WordSplit.card_test (w : Sampler.WordSplit _) c.pass

/-- **The test is independent of rejection.** -/
theorem WordSplit.card_test_reject : {g : GrindRound} → {S : Sampler k e (g.widen X)} →
    (w : g.WordSplit S) →
    (Finset.univ.filter fun s => w.test s = true ∧ S.sample s = none).card *
        Fintype.card (Fin (k + e) → Byte) =
      (Finset.univ.filter fun s => S.sample s = none).card *
        (Finset.univ.filter fun s => w.test s = true).card
  | .off, _, _ => by
    simp only [WordSplit.test, true_and, Finset.filter_true_of_mem (fun _ _ => trivial),
      Finset.card_univ, mul_comm]
  | .nonce _, _, _ => by
    simp only [WordSplit.test, true_and, Finset.filter_true_of_mem (fun _ _ => trivial),
      Finset.card_univ, mul_comm]
  | .check c, _, w => Sampler.WordSplit.card_test_reject (w : Sampler.WordSplit _) c.pass

end GordieHowe.IOP.GrindRound

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP

/-! ### The reader of the word first -/

namespace Reader

variable {α β W : Type}

/-- Cutting off a mapped reader is mapping the cut-off reader. -/
theorem limit_map (g : α → β) : ∀ (N : ℕ) (R : Reader α), (R.map g).limit N = (R.limit N).map g
  | _, .done _ => by cases ‹ℕ› <;> rfl
  | _, .fail => by cases ‹ℕ› <;> rfl
  | 0, .read _ => rfl
  | N + 1, .read f => by
    simp only [map, limit]
    congr 1
    funext b
    exact limit_map g N (f b)

/-- **Cutting off after `b` bytes read and `N` more** is reading the `b` bytes, then cutting the
rest off after `N`. -/
theorem limit_bytes_bind (N : ℕ) :
    ∀ {b : ℕ} (k : (Fin b → Byte) → Reader β),
      ((bytes b).bind k).limit (N + b) = (bytes b).bind fun v => (k v).limit N
  | 0, _ => rfl
  | b + 1, k => by
    show Reader.limit (N + b + 1) (Reader.read fun x => ((bytes b).map (Fin.cons x)).bind k) =
      Reader.read fun x => ((bytes b).map (Fin.cons x)).bind fun v => (k v).limit N
    simp only [limit, bind_map]
    congr 1
    funext x
    exact limit_bytes_bind N fun v => k (Fin.cons x v)

/-- **The word read first**: on a stream of `M ≥ N ≥ b` bytes, the reader of a `b`-byte word
and then `R'`, cut off after `N` bytes, returns the word of the first `b` bytes with what `R'`,
cut off after `N − b` bytes, returns on the rest. -/
theorem sampleOf_limit_bytesReader_prod {b N M : ℕ} (e : (Fin b → Byte) ≃ W) (R' : Reader β)
    (hbN : b ≤ N) (hNM : N ≤ M) (s : Fin M → Byte) :
    (((bytesReader e).prod R').limit N).sampleOf s =
      ((R'.limit (N - b)).run (List.ofFn (streamSplit (hbN.trans hNM) s).2)).map
        fun p => (e (streamSplit (hbN.trans hNM) s).1, p.1) := by
  have hr : (bytesReader e).prod R' = (bytes b).bind fun v => R'.map (e v, ·) := by
    rw [bytesReader, prod, bind_map]
    rfl
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hbN
  rw [hr, limit_bytes_bind, sampleOf, run_bind, run_bytes, dif_pos (by simp; omega),
    Option.bind_some, Nat.add_sub_cancel, limit_map, run_map, drop_ofFn_streamSplit (hbN.trans hNM),
    Option.map_map]
  congr 1
  funext p
  simp only [Function.comp, Prod.mk.injEq, and_true]
  congr 1
  funext i
  simp [streamSplit, Fin.castLE]

/-- **The sampler of a word read first**: on the `k + e`-byte stream, the reader of a `b`-byte
word and then `R'`, cut off after `N` bytes, reads the word off the first `b` bytes and the rest
off the rest of the stream (`sampleOf_limit_bytesReader_prod`). -/
def wordSplit_bytesReader_prod {k e b N : ℕ} {X : Type} [Fintype W] [DecidableEq W] [Fintype X]
    [DecidableEq X] (e' : (Fin b → Byte) ≃ W) (R' : Reader X)
    (hR : ((bytesReader e').prod R').Uniform) (d : W × X) (hbN : b ≤ N) (hN : N ≤ k + e) :
    (Sampler.ofReader (k := k) (e := e) (((bytesReader e').prod R').limit N) (hR.limit N)
      d).WordSplit where
  len := b
  len_le := hbN.trans hN
  word := e'
  rest u := ((R'.limit (N - b)).run (List.ofFn u)).map Prod.fst
  sample_eq s := by
    simp only [Sampler.ofReader, sampleOf_limit_bytesReader_prod e' R' hbN hN, Option.map_map]
    rfl

end Reader

/-! ### The samplers of the readers with grinding -/

namespace CReader

variable {X : Type} [Fintype X] [DecidableEq X] {k e : ℕ}

/-- **The sampler of a challenge with grinding reads its gate's word first**: on the
`k + e`-byte stream, cut off after `N` bytes with the word within them. -/
def wordSplit_widen : (g : GrindRound) → (w : g.WordReader) → (r : CReader X) → (N : ℕ) →
    N ≤ k + e → g.wordLen w ≤ N →
    g.WordSplit (Sampler.ofReader (k := k) (e := e) (((widen g w r).R N).limit N)
      (((widen g w r).uniform' N).limit N) (widen g w r).default)
  | .off, _, _, _, _, _ => ()
  | .nonce _, _, _, _, _, _ => ()
  | .check _, w, r, _, hN, hw =>
    Reader.wordSplit_bytesReader_prod w.equiv (r.R _) ((widen (.check _) w r).uniform' _) _ hw hN

end CReader

namespace SpecReaders

variable {n : ℕ} {P : ProtocolSpec n} {k e : ℕ}

/-- **The samplers of the readers with grinding read each gate's word first**
(`CReader.wordSplit_widen`), when each round's stream of `N i ≤ k + e` bytes holds its word. -/
def wordSplit_withGrinding [hF : ∀ i, Fintype (P.Challenge i)]
    [hD : ∀ i, DecidableEq (P.Challenge i)]
    (R : SpecReaders P) (r : Fin n → GrindRound) (wr : ∀ i : P.ChallengeIdx, (r i.1).WordReader)
    (N : (P.withGrinding r).ChallengeIdx → ℕ) (hN : ∀ i, N i ≤ k + e)
    (hw : ∀ i : (P.withGrinding r).ChallengeIdx, (r i.1).wordLen (wr ⟨i.1, i.2⟩) ≤ N i)
    (i : (P.withGrinding r).ChallengeIdx) :
    @GrindRound.WordSplit k e _ (hF ⟨i.1, i.2⟩) (hD ⟨i.1, i.2⟩) (r i.1)
      (@sampler _ (P.withGrinding r) (fun i => @GrindRound.widenFintype (r i.1) _ (hF ⟨i.1, i.2⟩))
        (fun i => @GrindRound.widenDecEq (r i.1) _ (hD ⟨i.1, i.2⟩)) (R.withGrinding r wr) k e N i) :=
  @CReader.wordSplit_widen _ (hF ⟨i.1, i.2⟩) (hD ⟨i.1, i.2⟩) k e (r i.1) (wr ⟨i.1, i.2⟩)
    (R ⟨i.1, i.2⟩) (N i) (hN i) (hw i)

end SpecReaders

end GordieHowe.SPBCS
