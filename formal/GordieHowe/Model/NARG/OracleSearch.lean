-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.NARG.OracleProg
public import GordieHowe.Model.IOP.GrindSearch

/-!
# The search over attempts as an oracle program

`OracleProg.search N f`: the attempts `f 0, f 1, …` in order, each returning its outcome and a
value, stopping at the first passing attempt or after the last attempt `N − 1`; the result is the
value and the counter of the attempt taken. Its result is `GordieHowe.IOP.searchAt` of the
attempts' results (`run_search`), and it makes at most `N` attempts' queries
(`length_trace_search_le`).
-/

@[expose] public section

namespace GordieHowe.OracleProg

open GordieHowe.IOP

variable {A B R : Type*} (h : A → B)

/-- **The search over the attempts `f 0, …, f (N − 1)`** (module docstring; the sequential loop of
`BasicTranscript::grind`, `lib/random/transcript.h` at v2-grind f34e391a7, line 423): each attempt
returns its outcome and a value; the search stops at the first passing attempt, or after attempt
`N − 1`, and returns its value and its counter. -/
def search : ℕ → (ℕ → OracleProg A B (Bool × R)) → OracleProg A B (R × ℕ)
  | 0, f => (f 0).bind fun r => pure (r.2, 0)
  | 1, f => (f 0).bind fun r => pure (r.2, 0)
  | N + 2, f => (f 0).bind fun r =>
    if r.1 then pure (r.2, 0) else (search (N + 1) fun j => f (j + 1)).bind fun r' =>
      pure (r'.1, r'.2 + 1)

/-- **The search takes the attempt `searchAt`** of the attempts' results. -/
theorem run_search : ∀ (N : ℕ) (f : ℕ → OracleProg A B (Bool × R)),
    (search N f).run h = Prod.map Prod.snd id (searchAt N Prod.fst fun j => (f j).run h)
  | 0, f => by simp [search, searchAt, run_bind, run_pure]
  | 1, f => by simp [search, searchAt, run_bind, run_pure]
  | N + 2, f => by
    rw [search, run_bind]
    by_cases h0 : ((f 0).run h).1 = true
    · simp [h0, run_pure, searchAt, searchIndex_add_two]
    · simp only [h0, Bool.false_eq_true, ite_false, run_bind, run_pure,
        run_search (N + 1) fun j => f (j + 1)]
      simp [searchAt, searchIndex_add_two, h0]

/-- **The search makes at most `N` attempts' queries**, for attempts of at most `K` queries. -/
theorem length_trace_search_le {K : ℕ} :
    ∀ {N : ℕ} {f : ℕ → OracleProg A B (Bool × R)}, 0 < N → (∀ j, ((f j).trace h).length ≤ K) →
      ((search N f).trace h).length ≤ N * K
  | 0, _, hN, _ => absurd hN (lt_irrefl _)
  | 1, f, _, hK => by
    simp only [search, trace_bind, List.length_append, trace_pure, List.length_nil, add_zero,
      one_mul]
    exact hK 0
  | N + 2, f, _, hK => by
    simp only [search, trace_bind, List.length_append]
    split_ifs
    · simp only [trace_pure, List.length_nil, add_zero]
      exact (hK 0).trans (Nat.le_mul_of_pos_left _ (by omega))
    · simp only [trace_bind, List.length_append, trace_pure, List.length_nil, add_zero]
      have := length_trace_search_le (N := N + 1) (f := fun j => f (j + 1)) (by omega)
        fun j => hK (j + 1)
      have := hK 0
      nlinarith

end GordieHowe.OracleProg
