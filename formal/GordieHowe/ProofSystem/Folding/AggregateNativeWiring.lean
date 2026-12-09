-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Combining equal GKR wiring monomials

After the low left and right bits have been bound, many stored corners
have the same two remaining addresses. The prover adds their weights.
Ordering affects how often this saves a multiplication. Evaluation is
preserved for every ordering and every pair of challenges.
-/

namespace GordieHowe.Folding.AggregateNativeWiring

structure Term (K : Type) where
  left : ℕ
  right : ℕ
  weight : K

variable {K : Type} [Field K]

def value (l r : ℕ → K) (t : Term K) : K :=
  t.weight * l t.left * r t.right

def total (l r : ℕ → K) (ts : List (Term K)) : K :=
  (ts.map (value l r)).sum

def insertTerm (t : Term K) : List (Term K) → List (Term K)
  | [] => [t]
  | a :: rest =>
    if t.left = a.left ∧ t.right = a.right then
      { a with weight := a.weight + t.weight } :: rest
    else t :: a :: rest

theorem total_insertTerm (t : Term K) (l r : ℕ → K) (ts : List (Term K)) :
    total l r (insertTerm t ts) = value l r t + total l r ts := by
  cases ts with
  | nil => simp [insertTerm, total]
  | cons a rest =>
    by_cases h : t.left = a.left ∧ t.right = a.right
    · simp [insertTerm, h, total, value]
      ring
    · simp [insertTerm, h, total]

/-- The head is the most recently emitted output term, corresponding to
the last occupied slot of the in-place native array. -/
def collect (ts acc : List (Term K)) : List (Term K) :=
  ts.foldl (fun out t => insertTerm t out) acc

theorem total_collect (l r : ℕ → K) (ts acc : List (Term K)) :
    total l r (collect ts acc) = total l r ts + total l r acc := by
  induction ts generalizing acc with
  | nil => simp [collect, total]
  | cons t ts ih =>
    change total l r (collect ts (insertTerm t acc)) = _
    rw [ih, total_insertTerm]
    simp [total, add_left_comm, add_assoc]

def selector (x : K) (address : ℕ) : K :=
  if address % 2 = 1 then x else 1 - x

def bindPair (x y : K) (t : Term K) : Term K :=
  ⟨t.left / 2, t.right / 2, (t.weight * selector x t.left) * selector y t.right⟩

theorem binding_and_collecting (x y : K) (l r : ℕ → K) (ts : List (Term K)) :
    total l r (collect (ts.map (bindPair x y)) []) =
      total (fun i => selector x i * l (i / 2))
        (fun j => selector y j * r (j / 2)) ts := by
  rw [total_collect]
  simp only [total, List.map_nil, List.sum_nil, add_zero, List.map_map]
  apply congrArg List.sum
  apply List.map_congr_left
  intro t _
  simp [value, bindPair]
  ring

end GordieHowe.Folding.AggregateNativeWiring
