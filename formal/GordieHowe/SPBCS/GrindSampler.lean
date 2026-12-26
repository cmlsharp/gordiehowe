-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.Extraction.Transcript
public import GordieHowe.Model.IOP.GrindSearch
public import GordieHowe.SPBCS.Sampler.GrindReader

/-!
# Searched and sampled challenges

The honest search at a challenge with a gate (`GordieHowe/Model/IOP/GrindSearch.lean`) tries `A`
independent uniform answers and keeps the first that passes a test `ok`, else the last. This file
bounds the distribution of the answer it keeps and of the challenge a sampler reads from it.

* `searchOut ok v`: the answer the search keeps among the attempts `v`; `searchOut_cons`: the
  search keeps the first attempt if it passes, else searches the rest.
* `card_searchOut_mul_le`: an event inside the passing answers is hit by the kept answer at most
  as often, relative to the passing answers, as by a uniform answer.
* `prob_searchOut_fail`: the search fails exactly when every attempt fails;
  `GrindRound.WordSplit.prob_test_false`: a uniform answer fails the test of a sampler that reads
  its word first with the probability that a uniform challenge fails.
* `prob_searchOut_pass_none_le`: a passing kept answer is rejected by a sampler at most as often
  as a uniform answer.
* `prob_search_sample_mul_le`, `prob_search_sample_le`: searched and sampled challenges are
  dominated by uniform challenges conditioned on the tests.
-/

@[expose] public section

namespace GordieHowe.SPBCS

open GordieHowe.IOP GordieHowe.QROM
open scoped ENNReal

variable {k e : ℕ}

/-! ## The answer the search keeps -/

/-- **The attempts as a sequence**: attempt `j` of `v`, the default answer past the last. -/
def attemptSeq {A : ℕ} (v : Fin A → Out k e) (j : ℕ) : Out k e :=
  if h : j < A then v ⟨j, h⟩ else SPBCS.defaultOut

/-- **The attempt the honest search takes** among the answers `v` of `A` attempts with the test
`ok`: the first passing one, else the last (`searchAt`). -/
def searchOut {A : ℕ} (ok : Out k e → Bool) (v : Fin A → Out k e) : Out k e :=
  (searchAt A ok fun j => if h : j < A then v ⟨j, h⟩ else SPBCS.defaultOut).1

/-- **The search reads the attempts as a sequence.** -/
theorem searchOut_eq {A : ℕ} (ok : Out k e → Bool) (v : Fin A → Out k e) :
    searchOut ok v = (searchAt A ok (attemptSeq v)).1 := rfl

/-- **An attempt of the sequence** is the attempt of `v`. -/
theorem attemptSeq_of_lt {A : ℕ} (v : Fin A → Out k e) {j : ℕ} (h : j < A) :
    attemptSeq v j = v ⟨j, h⟩ := by
  simp [attemptSeq, h]

/-- **Past the last attempt** the sequence is the default answer. -/
theorem attemptSeq_of_le {A : ℕ} (v : Fin A → Out k e) {j : ℕ} (h : A ≤ j) :
    attemptSeq v j = SPBCS.defaultOut := by
  simp [attemptSeq, Nat.not_lt.2 h]

/-- **The first attempt of a prepended sequence** is the prepended answer. -/
theorem attemptSeq_cons_zero {A : ℕ} (y : Out k e) (v : Fin A → Out k e) :
    attemptSeq (Fin.cons y v : Fin (A + 1) → Out k e) 0 = y :=
  attemptSeq_of_lt _ (Nat.succ_pos A)

/-- **The later attempts of a prepended sequence** are the attempts of the rest. -/
theorem attemptSeq_cons_succ {A : ℕ} (y : Out k e) (v : Fin A → Out k e) (j : ℕ) :
    attemptSeq (Fin.cons y v : Fin (A + 1) → Out k e) (j + 1) = attemptSeq v j := by
  by_cases h : j < A
  · rw [attemptSeq_of_lt _ (Nat.succ_lt_succ h), attemptSeq_of_lt _ h]
    exact Fin.cons_succ (α := fun _ => Out k e) y v ⟨j, h⟩
  · rw [attemptSeq_of_le _ (by omega), attemptSeq_of_le _ (by omega)]

/-- **A single attempt is kept.** -/
theorem searchOut_one (ok : Out k e → Bool) (v : Fin 1 → Out k e) : searchOut ok v = v 0 := by
  rw [searchOut_eq, searchAt_one, attemptSeq_of_lt _ Nat.one_pos]
  rfl

/-- **The search keeps the first attempt if it passes, else searches the rest.** -/
theorem searchOut_cons {A : ℕ} (ok : Out k e → Bool) (y : Out k e) (v : Fin (A + 1) → Out k e) :
    searchOut ok (Fin.cons y v : Fin (A + 1 + 1) → Out k e) =
      if ok y then y else searchOut ok v := by
  rw [searchOut_eq, searchOut_eq]
  simp only [searchAt]
  rw [show searchIndex (A + 1 + 1) _ = _ from searchIndex_add_two A _]
  by_cases h : ok y <;> simp [h, attemptSeq_cons_zero, attemptSeq_cons_succ]

/-! ## Counting the kept answers -/

/-- **An event on a single kept answer** is counted by the event on answers. -/
theorem card_searchOut_one (ok : Out k e → Bool) (E : Out k e → Prop) [DecidablePred E] :
    (Finset.univ.filter fun v : Fin 1 → Out k e => E (searchOut ok v)).card =
      (Finset.univ.filter E).card := by
  refine Finset.card_bij (fun v _ => v 0) ?_ ?_ ?_
  · intro v hv
    simpa [searchOut_one] using hv
  · intro a _ b _ h
    funext i
    rw [Subsingleton.elim i 0]
    exact h
  · intro y hy
    exact ⟨fun _ => y, by simpa [searchOut_one] using hy, rfl⟩

/-- **The count of an event on the kept answer, one attempt at a time**: the first attempt
passes and lies in the event, or it fails and the rest of the search hits the event. -/
theorem card_searchOut_cons (ok : Out k e → Bool) (E : Out k e → Prop) [DecidablePred E]
    (A : ℕ) :
    (Finset.univ.filter fun v : Fin (A + 1 + 1) → Out k e => E (searchOut ok v)).card =
      (Finset.univ.filter fun y => ok y = true ∧ E y).card * Fintype.card (Out k e) ^ (A + 1) +
        (Finset.univ.filter fun y => ok y = false).card *
          (Finset.univ.filter fun v : Fin (A + 1) → Out k e => E (searchOut ok v)).card := by
  have hbij : (Finset.univ.filter fun v : Fin (A + 1 + 1) → Out k e => E (searchOut ok v)).card =
      (Finset.univ.filter fun p : Out k e × (Fin (A + 1) → Out k e) =>
        E (if ok p.1 then p.1 else searchOut ok p.2)).card := by
    refine Finset.card_bij' (fun v _ => (v 0, Fin.tail v)) (fun p _ => Fin.cons p.1 p.2)
      ?_ ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      rwa [← searchOut_cons, Fin.cons_self_tail]
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rwa [searchOut_cons]
    · intro v _
      exact Fin.cons_self_tail v
    · intro p _
      simp
  have hsplit : (Finset.univ.filter fun p : Out k e × (Fin (A + 1) → Out k e) =>
      E (if ok p.1 then p.1 else searchOut ok p.2)) =
        ((Finset.univ.filter fun y => ok y = true ∧ E y) ×ˢ Finset.univ) ∪
          ((Finset.univ.filter fun y => ok y = false) ×ˢ
            (Finset.univ.filter fun v : Fin (A + 1) → Out k e => E (searchOut ok v))) := by
    ext ⟨y, w⟩
    by_cases h : ok y <;> simp [h]
  have hdisj : Disjoint ((Finset.univ.filter fun y => ok y = true ∧ E y) ×ˢ
      (Finset.univ : Finset (Fin (A + 1) → Out k e)))
        ((Finset.univ.filter fun y => ok y = false) ×ˢ
          (Finset.univ.filter fun v : Fin (A + 1) → Out k e => E (searchOut ok v))) := by
    refine Finset.disjoint_left.2 fun p h1 h2 => ?_
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1.1.1] at h2
    exact absurd h2.1 (by simp)
  rw [hbij, hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_product,
    Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

/-- The passing and failing answers partition the answers. -/
theorem card_ok_add_card_fail (ok : Out k e → Bool) :
    (Finset.univ.filter fun y : Out k e => ok y = true).card +
      (Finset.univ.filter fun y : Out k e => ok y = false).card = Fintype.card (Out k e) := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Out k e)))
    (fun y => ok y = true)
  simpa using h

/-- **The kept answer hits an event inside the passing answers at most as often, relative to
the passing answers, as a uniform answer**: `#{v | searchOut v ∈ E} · #ok ≤ #E · |O|^(A+1)`. -/
theorem card_searchOut_mul_card_ok_le (ok : Out k e → Bool) (E : Out k e → Prop)
    [DecidablePred E] (hE : ∀ y, E y → ok y = true) : ∀ A : ℕ,
    (Finset.univ.filter fun v : Fin (A + 1) → Out k e => E (searchOut ok v)).card *
        (Finset.univ.filter fun y : Out k e => ok y = true).card ≤
      (Finset.univ.filter E).card * Fintype.card (Out k e) ^ (A + 1)
  | 0 => by
    rw [card_searchOut_one, pow_one]
    exact Nat.mul_le_mul_left _ (Finset.card_le_univ _)
  | A + 1 => by
    have ih := card_searchOut_mul_card_ok_le ok E hE A
    have hokE : (Finset.univ.filter fun y => ok y = true ∧ E y) = Finset.univ.filter E :=
      Finset.filter_congr fun y _ => ⟨fun h => h.2, fun h => ⟨hE y h, h⟩⟩
    have hsum := card_ok_add_card_fail ok
    rw [card_searchOut_cons, hokE]
    set N := (Finset.univ.filter fun v : Fin (A + 1) → Out k e => E (searchOut ok v)).card
    set s := (Finset.univ.filter fun y : Out k e => ok y = true).card
    set f := (Finset.univ.filter fun y : Out k e => ok y = false).card
    set m := (Finset.univ.filter E).card
    set o := Fintype.card (Out k e)
    calc (m * o ^ (A + 1) + f * N) * s = m * o ^ (A + 1) * s + f * (N * s) := by ring
      _ ≤ m * o ^ (A + 1) * s + f * (m * o ^ (A + 1)) :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ ih) _
      _ = m * o ^ (A + 1) * (s + f) := by ring
      _ = m * o ^ (A + 1 + 1) := by rw [hsum, pow_succ]; ring

/-- **An event inside the passing answers is hit by the kept answer at most in proportion**:
when `#E · a ≤ b · #ok`, the kept answers of `A` attempts satisfy
`#{v | searchOut v ∈ E} · a ≤ b · |O|^A`. -/
theorem card_searchOut_mul_le {A : ℕ} (hA : 0 < A) (ok : Out k e → Bool) (E : Out k e → Prop)
    [DecidablePred E] (hE : ∀ y, E y → ok y = true) {a b : ℕ}
    (h : (Finset.univ.filter E).card * a ≤
      b * (Finset.univ.filter fun y : Out k e => ok y = true).card) :
    (Finset.univ.filter fun v : Fin A → Out k e => E (searchOut ok v)).card * a ≤
      b * Fintype.card (Out k e) ^ A := by
  obtain ⟨A, rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
  set N := (Finset.univ.filter fun v : Fin (A + 1) → Out k e => E (searchOut ok v)).card
  set s := (Finset.univ.filter fun y : Out k e => ok y = true).card
  set m := (Finset.univ.filter E).card
  by_cases hm : m = 0
  · have hN : N = 0 := by
      refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun v _ hv => ?_)
      exact Finset.card_ne_zero.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hv⟩⟩ hm
    simp [hN]
  · have hs : 0 < s := by
      obtain ⟨y, hy⟩ := Finset.card_pos.1 (Nat.pos_of_ne_zero hm)
      exact Finset.card_pos.2 ⟨y, Finset.mem_filter.2
        ⟨Finset.mem_univ _, hE y (Finset.mem_filter.1 hy).2⟩⟩
    have core := card_searchOut_mul_card_ok_le ok E hE A
    refine Nat.le_of_mul_le_mul_right ?_ hs
    calc N * a * s = N * s * a := by ring
      _ ≤ m * Fintype.card (Out k e) ^ (A + 1) * a := Nat.mul_le_mul_right _ core
      _ = m * a * Fintype.card (Out k e) ^ (A + 1) := by ring
      _ ≤ b * s * Fintype.card (Out k e) ^ (A + 1) := Nat.mul_le_mul_right _ h
      _ = _ := by ring

/-- **The search fails exactly when every attempt fails**, counted:
`#{v | ok (searchOut v) = false} = #{y | ok y = false}^(A+1)`. -/
theorem card_searchOut_fail (ok : Out k e → Bool) : ∀ A : ℕ,
    (Finset.univ.filter fun v : Fin (A + 1) → Out k e => ok (searchOut ok v) = false).card =
      (Finset.univ.filter fun y : Out k e => ok y = false).card ^ (A + 1)
  | 0 => by rw [card_searchOut_one (E := fun y => ok y = false), pow_one]
  | A + 1 => by
    rw [card_searchOut_cons (E := fun y => ok y = false), card_searchOut_fail ok A]
    have h0 : (Finset.univ.filter fun y : Out k e => ok y = true ∧ ok y = false) = ∅ :=
      Finset.filter_eq_empty_iff.2 fun y _ h => by simp [h.1] at h
    rw [h0, Finset.card_empty, zero_mul, zero_add, pow_succ' _ (A + 1)]

/-! ## Probabilities of the kept answer -/

/-- (fail) The search fails exactly when every attempt fails. -/
theorem prob_searchOut_fail {A : ℕ} (hA : 0 < A) (ok : Out k e → Bool) :
    Pr[v ← (Fin A → Out k e) : ok (searchOut ok v) = false] =
      Pr[y ← Out k e : ok y = false] ^ A := by
  obtain ⟨A, rfl⟩ : ∃ A', A = A' + 1 := ⟨A - 1, by omega⟩
  rw [probUniform_eq_card_div, probUniform_eq_card_div, card_searchOut_fail, Fintype.card_fun,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_pow, div_eq_mul_inv, div_eq_mul_inv, mul_pow,
    ENNReal.inv_pow]

/-! ## The test of a sampler that reads its word first -/

/-- **The test of a sampler that reads its word first passes a uniform answer with the
probability that a uniform challenge passes** (`GrindRound.WordSplit.card_test`). -/
theorem _root_.GordieHowe.IOP.GrindRound.WordSplit.prob_test {X : Type} [Fintype X]
    [DecidableEq X] [Nonempty X] {g : GrindRound} {S : Sampler k e (g.widen X)}
    (W : g.WordSplit S) :
    Pr[y ← Out k e : W.test y.stream = true] = Pr[c ← g.widen X : g.Passes c] := by
  classical
  rw [probUniform_eq_card_div, probUniform_eq_card_div,
    Sampler.card_filter_stream (fun s => W.test s = true), Fintype.card_congr Out.streamEquiv,
    ENNReal.div_eq_div_iff (by simp) (by simp) (by simp) (by simp)]
  exact_mod_cast (mul_comm _ _).trans (W.card_test.trans (mul_comm _ _))

/-- **The test of a sampler that reads its word first fails a uniform answer with the probability
that a uniform challenge fails.** -/
theorem _root_.GordieHowe.IOP.GrindRound.WordSplit.prob_test_false {X : Type} [Fintype X]
    [DecidableEq X] [Nonempty X] {g : GrindRound} {S : Sampler k e (g.widen X)}
    (W : g.WordSplit S) :
    Pr[y ← Out k e : W.test y.stream = false] = 1 - Pr[c ← g.widen X : g.Passes c] := by
  classical
  rw [← W.prob_test, probUniform_eq_card_div, probUniform_eq_card_div]
  have hN : (Finset.univ.filter fun y : Out k e => W.test y.stream = false).card =
      Fintype.card (Out k e) - (Finset.univ.filter fun y : Out k e => W.test y.stream = true).card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Out k e)))
      (fun y => W.test y.stream = true)
    simp only [Bool.not_eq_true, Finset.card_univ] at h
    omega
  rw [hN, ENNReal.natCast_sub, ENNReal.sub_div (fun _ _ => by simp),
    ENNReal.div_self (by simp) (by simp)]

/-- **A passing attempt of a sampler that reads its word first is rejected no more often than a
uniform answer** (`GrindRound.WordSplit.card_test_reject`, counted over answers). -/
theorem _root_.GordieHowe.IOP.GrindRound.WordSplit.card_reject_le {X : Type} [Fintype X]
    [DecidableEq X] {g : GrindRound} {S : Sampler k e (g.widen X)} (W : g.WordSplit S) :
    (Finset.univ.filter fun y : Out k e => W.test y.stream = true ∧ S.sample y.stream = none).card *
        Fintype.card (Out k e) ≤
      (Finset.univ.filter fun y : Out k e => S.sample y.stream = none).card *
        (Finset.univ.filter fun y : Out k e => W.test y.stream = true).card := by
  classical
  rw [Sampler.card_filter_stream (fun s => W.test s = true ∧ S.sample s = none),
    Sampler.card_filter_stream (fun s => S.sample s = none),
    Sampler.card_filter_stream (fun s => W.test s = true), Fintype.card_congr Out.streamEquiv]
  exact W.card_test_reject.le

/-- (reject) A passing attempt is rejected by the sampler at most as often as a uniform answer,
when rejection is no likelier among passing streams (`hrej`). -/
theorem prob_searchOut_pass_none_le {C : Type} [Fintype C] [DecidableEq C] {A : ℕ} (hA : 0 < A)
    (ok : Out k e → Bool) (S : Sampler k e C)
    (hrej : (Finset.univ.filter fun y : Out k e => ok y = true ∧ S.sample y.stream = none).card *
        Fintype.card (Out k e) ≤
      (Finset.univ.filter fun y : Out k e => S.sample y.stream = none).card *
        (Finset.univ.filter fun y : Out k e => ok y = true).card) :
    Pr[v ← (Fin A → Out k e) :
        ok (searchOut ok v) = true ∧ S.sample (searchOut ok v).stream = none] ≤
      Pr[y ← Out k e : S.sample y.stream = none] := by
  have h := card_searchOut_mul_le hA ok (fun y => ok y = true ∧ S.sample y.stream = none)
    (fun y hy => hy.1) hrej
  rw [probUniform_eq_card_div, probUniform_eq_card_div, Fintype.card_fun, Fintype.card_fin]
  exact natCast_div_le_natCast_div (pow_ne_zero _ Fintype.card_ne_zero) Fintype.card_ne_zero h

/-! ## Searched and sampled challenges -/

/-- **The challenges passing a test are few relative to one fibre**: a sampler whose accepted
streams pass `ok` exactly when the challenge passes `T` has
`#{y | sample y = some c} · #{c' | T c'} ≤ #{y | ok y}`. -/
theorem Sampler.card_fibre_mul_card_test_le {C : Type} [Fintype C] [DecidableEq C] [Nonempty C]
    (S : Sampler k e C) (ok : Out k e → Bool) (T : C → Bool)
    (hT : ∀ (y : Out k e) (c : C), S.sample y.stream = some c → ok y = T c) (c : C) :
    (Finset.univ.filter fun y : Out k e => S.sample y.stream = some c).card *
        (Finset.univ.filter fun c' : C => T c' = true).card ≤
      1 * (Finset.univ.filter fun y : Out k e => ok y = true).card := by
  have hN : ∀ c', (Finset.univ.filter fun y : Out k e => S.sample y.stream = some c').card =
      (Finset.univ.filter fun y : Out k e => S.sample y.stream = some c).card := fun c' => by
    rw [Sampler.card_filter_stream (fun s => S.sample s = some c'),
      Sampler.card_filter_stream (fun s => S.sample s = some c), S.card_eq]
  rw [one_mul, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  calc _ = ∑ c' ∈ Finset.univ.filter fun c' : C => T c' = true,
        (Finset.univ.filter fun y : Out k e => S.sample y.stream = some c').card :=
        Finset.sum_congr rfl fun c' _ => (hN c').symm
    _ = ((Finset.univ.filter fun c' : C => T c' = true).biUnion fun c' =>
          Finset.univ.filter fun y : Out k e => S.sample y.stream = some c').card := by
        refine (Finset.card_biUnion fun a _ b _ hab => ?_).symm
        refine Finset.disjoint_left.2 fun y ha hb => hab ?_
        simp only [Finset.mem_filter] at ha hb
        exact Option.some_inj.1 (ha.2.symm.trans hb.2)
    _ ≤ _ := by
        refine Finset.card_le_card fun y hy => ?_
        obtain ⟨c', hc', hy⟩ := Finset.mem_biUnion.1 hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc' hy ⊢
        exact (hT y c' hy).trans hc'

/-- (main) **Searched and sampled challenges are dominated by uniform challenges conditioned on
the tests**: when each round `i` keeps the first of `A i` uniform answers passing `ok i` and a
sampler reads a challenge passing `T i` exactly from the passing streams (`hT`), the probability
that every round passes, every sampler accepts and the challenges lie in `R`, times the uniform
probability that every challenge passes its test, is at most the uniform probability that every
challenge passes and the challenges lie in `R`. -/
theorem prob_search_sample_mul_le {ι : Type*} [Fintype ι] [DecidableEq ι] {C : ι → Type}
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Nonempty (C i)]
    (A : ι → ℕ) (hA : ∀ i, 0 < A i) (ok : (i : ι) → Out k e → Bool)
    (S : (i : ι) → Sampler k e (C i)) (T : (i : ι) → C i → Bool)
    (hT : ∀ i (y : Out k e) (c : C i), (S i).sample y.stream = some c → ok i y = T i c)
    (R : ((i : ι) → C i) → Prop) :
    Pr[v ← ((i : ι) → Fin (A i) → Out k e) :
        (∀ i, ok i (searchOut (ok i) (v i)) = true ∧
          ((S i).sample (searchOut (ok i) (v i)).stream).isSome) ∧
        R fun i => ((S i).sample (searchOut (ok i) (v i)).stream).getD (S i).default] *
      Pr[c ← ((i : ι) → C i) : ∀ i, T i (c i) = true] ≤
    Pr[c ← ((i : ι) → C i) : (∀ i, T i (c i) = true) ∧ R c] := by
  classical
  -- the kept answers of round `i` sampling the challenge `c`
  let fib : (i : ι) → C i → Finset (Fin (A i) → Out k e) := fun i c =>
    Finset.univ.filter fun w => (S i).sample (searchOut (ok i) w).stream = some c
  let pass : (i : ι) → Finset (C i) := fun i => Finset.univ.filter fun c => T i c = true
  have hfib : ∀ i (c : C i), T i c = true →
      (fib i c).card * (pass i).card ≤ Fintype.card (Out k e) ^ A i := fun i c hc => by
    have h := card_searchOut_mul_le (hA i) (ok i) (fun y => (S i).sample y.stream = some c)
      (fun y hy => (hT i y c hy).trans hc)
      ((S i).card_fibre_mul_card_test_le (ok i) (T i) (hT i) c)
    simpa [fib, pass] using h
  let ev : Finset ((i : ι) → Fin (A i) → Out k e) := Finset.univ.filter fun v =>
    (∀ i, ok i (searchOut (ok i) (v i)) = true ∧
      ((S i).sample (searchOut (ok i) (v i)).stream).isSome) ∧
    R fun i => ((S i).sample (searchOut (ok i) (v i)).stream).getD (S i).default
  let good : Finset ((i : ι) → C i) := Finset.univ.filter fun c => (∀ i, T i (c i) = true) ∧ R c
  have hsub : ev ⊆ good.biUnion fun c => Fintype.piFinset fun i => fib i (c i) := by
    intro v hv
    simp only [ev, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have hc : ∀ i, (S i).sample (searchOut (ok i) (v i)).stream =
        some (((S i).sample (searchOut (ok i) (v i)).stream).getD (S i).default) := fun i => by
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hv.1 i).2
      simp [hc]
    refine Finset.mem_biUnion.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, hv.2⟩, ?_⟩
    · intro i
      exact (hT i _ _ (hc i)).symm.trans (hv.1 i).1
    · exact Fintype.mem_piFinset.2 fun i => Finset.mem_filter.2 ⟨Finset.mem_univ _, hc i⟩
  have hpass : (Finset.univ.filter fun c : (i : ι) → C i => ∀ i, T i (c i) = true) =
      Fintype.piFinset pass := by
    ext c
    simp [pass, Fintype.mem_piFinset]
  have hdom : Fintype.card ((i : ι) → Fin (A i) → Out k e) =
      ∏ i, Fintype.card (Out k e) ^ A i := by
    simp [Fintype.card_pi]
  have hnat : (Fintype.piFinset pass).card * ev.card ≤
      good.card * Fintype.card ((i : ι) → Fin (A i) → Out k e) := by
    rw [Fintype.card_piFinset, hdom, mul_comm]
    calc ev.card * ∏ i, (pass i).card
        ≤ (good.biUnion fun c => Fintype.piFinset fun i => fib i (c i)).card *
            ∏ i, (pass i).card := Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
      _ ≤ (∑ c ∈ good, (Fintype.piFinset fun i => fib i (c i)).card) * ∏ i, (pass i).card :=
          Nat.mul_le_mul_right _ Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ good, ∏ i, Fintype.card (Out k e) ^ A i := by
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun c hc => ?_
          have hcT := (Finset.mem_filter.1 hc).2.1
          rw [Fintype.card_piFinset, ← Finset.prod_mul_distrib]
          exact Finset.prod_le_prod fun i _ => hfib i (c i) (hcT i)
      _ = _ := by rw [Finset.sum_const, smul_eq_mul]
  rw [probUniform_eq_card_div, probUniform_eq_card_div, probUniform_eq_card_div, hpass,
    ← mul_div_assoc]
  refine ENNReal.div_le_div_right ?_ _
  rw [mul_comm, ← mul_div_assoc]
  refine ENNReal.div_le_of_le_mul ?_
  exact_mod_cast hnat

/-- **Searched and sampled challenges are dominated by uniform challenges conditioned on the
tests**, as a conditional bound: when the uniform probability of `R` among the challenges
passing their tests is at most `ε` (`hε`), so is the probability that every round passes, every
sampler accepts and the sampled challenges lie in `R`. -/
theorem prob_search_sample_le {ι : Type*} [Fintype ι] [DecidableEq ι] {C : ι → Type}
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] [∀ i, Nonempty (C i)]
    (A : ι → ℕ) (hA : ∀ i, 0 < A i) (ok : (i : ι) → Out k e → Bool)
    (S : (i : ι) → Sampler k e (C i)) (T : (i : ι) → C i → Bool)
    (hT : ∀ i (y : Out k e) (c : C i), (S i).sample y.stream = some c → ok i y = T i c)
    (R : ((i : ι) → C i) → Prop) {ε : ℝ≥0∞}
    (hε : Pr[c ← ((i : ι) → C i) : (∀ i, T i (c i) = true) ∧ R c] ≤
      ε * Pr[c ← ((i : ι) → C i) : ∀ i, T i (c i) = true]) :
    Pr[v ← ((i : ι) → Fin (A i) → Out k e) :
        (∀ i, ok i (searchOut (ok i) (v i)) = true ∧
          ((S i).sample (searchOut (ok i) (v i)).stream).isSome) ∧
        R fun i => ((S i).sample (searchOut (ok i) (v i)).stream).getD (S i).default] ≤ ε := by
  classical
  by_cases hev : ∃ v : (i : ι) → Fin (A i) → Out k e,
      (∀ i, ok i (searchOut (ok i) (v i)) = true ∧
        ((S i).sample (searchOut (ok i) (v i)).stream).isSome) ∧
      R fun i => ((S i).sample (searchOut (ok i) (v i)).stream).getD (S i).default
  · obtain ⟨v, hv, -⟩ := hev
    -- the sampled challenges of `v` pass their tests, so the tests have positive probability
    have hcT : ∀ i, T i (((S i).sample (searchOut (ok i) (v i)).stream).getD (S i).default) =
        true := fun i => by
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 (hv i).2
      rw [hc, Option.getD_some, ← hT i _ c hc]
      exact (hv i).1
    have hpos : Pr[c ← ((i : ι) → C i) : ∀ i, T i (c i) = true] ≠ 0 := by
      rw [probUniform_eq_card_div]
      refine (ENNReal.div_pos_iff.2 ⟨?_, ENNReal.natCast_ne_top _⟩).ne'
      exact_mod_cast Finset.card_ne_zero.2 ⟨_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcT⟩⟩
    have htop : Pr[c ← ((i : ι) → C i) : ∀ i, T i (c i) = true] ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top (probUniform_le_one _)
    refine (ENNReal.mul_le_mul_iff_left hpos htop).1 ?_
    exact (prob_search_sample_mul_le A hA ok S T hT R).trans hε
  · rw [probUniform_eq_zero fun v hv => hev ⟨v, hv⟩]
    exact zero_le

end GordieHowe.SPBCS
