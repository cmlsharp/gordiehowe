-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.QROM.Instability
public import GordieHowe.Model.QROM.Expansion

@[expose] public section

/-!
# The classical random-oracle model

The classical counterpart of the quantum model of `GordieHowe/Model/QROM/Lifting.lean`: the oracle is a
uniformly random function `h : A → B` on a finite domain (CY24 Definition 2.1.1, p. 20; BCS16
section 2.1, p. 12), and an adversary is a classical oracle algorithm making at most `t` queries
(CY24 p. 20, "an oracle algorithm `A` is `t`-query if `A` makes at most `t` queries"; BCS16
section 2.1, p. 12; CMS19 Definition 4.1, p. 18, the class `C_t`). The query log of a run, the
table of its queries and their answers kept by a lazily sampled oracle (CY24 section 2.2, p. 22;
CMS19 footnote 5, p. 18), is a database `DB A B` (`GordieHowe/Model/QROM/Database.lean`), the
object CMS19's database properties and their flip probabilities (`GordieHowe/Model/QROM/Instability.lean`,
CMS19 section 5) are stated about.

- `Alg A B C t`: a deterministic classical oracle algorithm that makes `t` queries, each computed
  from the answers to the earlier ones (`next`), then outputs `out` of all the answers. Fixing
  exactly `t` queries loses no generality: an algorithm with fewer queries is padded with further
  queries (a repeated one, or a fresh dummy query when it made none) whose answers `out` ignores;
  a dummy query does enter the log, and every bound holds for every `t`-query `Alg`.
- `Alg.queries`, `Alg.output`, `Alg.log`: its queries, output and query log against `h`.
- `Adversary A B C t`: a randomized classical `t`-query algorithm, a law on coins independent of
  the oracle and a deterministic algorithm for each value of the coins.
- `Alg.append`: the algorithm followed by an expansion (`Expansion`, the shape of CMS19's
  `BCSExpand`, p. 39) on its output, the classical expanded adversary of CMS19 Proposition 8.11
  (p. 42).

What is proved:
- **Lazy sampling at a fresh query** (`prob_step_le`): the answer to a query outside the log so
  far is uniform and independent of the run so far, so the step that records it moves the log
  from outside a property `R` into `R` with probability at most `flip(R̄ → R, t)` (CMS19
  Definition 5.4, p. 21). The proof resamples the oracle at that query (`resample`, an involution
  of `(A → B) × B` that preserves the uniform law); the run up to the query reads the oracle only
  on the log (`queries_update`).
- **The classical measured-database bound** (`prob_log_mem_le`): for `∅ ∉ R`,
  `Pr[log ∈ R] ≤ t · flip(R̄ → R, t)`, by a union bound over the `t` steps. It is the classical
  counterpart of CMS19 Lemmas 5.9 and 5.10 (`Pr[D ∈ R] ≤ 6 t² I(R, t)`, `Lifting.measured_le`);
  CMS19 footnote 6 (p. 22) states the classical bound `t · I(P, t)`.
- **The weighted union bound** (`prob_log_mem_le_avg`, `prob_log_mem_le_of_weight`): a weight per
  step and oracle that bounds the step's flip at a fresh query; `Pr[log ∈ R]` is at most the
  average over oracles of the summed weights, and at most `β` when every oracle's weights sum to
  at most `β`. The uniform bounds `prob_step_le` and `prob_log_mem_le` are its constant case.
  `sum_fresh_eq`: the weights of the fresh steps sum to the weight of the distinct queries.
-/

namespace GordieHowe.ROM

open GordieHowe.QROM GordieHowe.IOP
open scoped ENNReal

/-! ### Classical oracle algorithms -/

/-- **A deterministic classical oracle algorithm making `t` queries** with queries in `A`,
answers in `B` and output in `C` (CMS19 Definition 4.1, p. 18: `C_t`, "classical algorithms that
make at most `t` queries to an oracle"): query `i` is `next ans` on the answers `ans` to the
queries before it, and the output is `out` of the `t` answers. An algorithm with fewer queries is
padded to `t` with queries whose answers `out` ignores (a repeated query records nothing new; a
fresh dummy query, needed when it made none, enters the log), so fixing `t` loses no generality.
-/
structure Alg (A B C : Type*) (t : ℕ) where
  /-- The next query, from the answers to the earlier queries. -/
  next : List B → A
  /-- The output, from the answers to the `t` queries. -/
  out : List B → C

/-- **A randomized classical `t`-query adversary**: coins drawn from the law `coins`, independently
of the oracle, then the deterministic algorithm `alg c`. -/
structure Adversary (A B C : Type) (t : ℕ) where
  /-- The coins. -/
  Coins : Type
  /-- The law of the coins. -/
  coins : PMF Coins
  /-- The algorithm at each value of the coins. -/
  alg : Coins → Alg A B C t

namespace Adversary

variable {A B C : Type} {t : ℕ} (𝒜 : Adversary A B C t)

/-- An average over the coins of bounds `x r ≤ y r + c` is a bound `∑ x ≤ ∑ y + c`. -/
theorem tsum_le_tsum_add {x y : 𝒜.Coins → ℝ≥0∞} {c : ℝ≥0∞} (h : ∀ r, x r ≤ y r + c) :
    ∑' r, 𝒜.coins r * x r ≤ ∑' r, 𝒜.coins r * y r + c := by
  calc ∑' r, 𝒜.coins r * x r ≤ ∑' r, (𝒜.coins r * y r + 𝒜.coins r * c) :=
        ENNReal.tsum_le_tsum fun r => by rw [← mul_add]; gcongr; exact h r
    _ = ∑' r, 𝒜.coins r * y r + c := by
        rw [ENNReal.tsum_add, ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

end Adversary

/-! ### Query logs -/

section Log

variable {A B : Type*} [DecidableEq A]

/-- **The query log of the queries `l` against `h`**: the database recording `h a` at every
`a ∈ l` (the list of query-answer pairs of a lazily sampled oracle, CY24 section 2.2, p. 22). -/
def logOf (h : A → B) : List A → DB A B
  | [] => ∅
  | a :: l => (logOf h l).extend a (h a)

theorem lookup_logOf (h : A → B) (l : List A) (x : A) :
    (logOf h l).lookup x = if x ∈ l then some (h x) else none := by
  induction l with
  | nil => simp [logOf]
  | cons a l ih =>
    by_cases hxa : x = a
    · subst hxa
      simp [logOf, DB.lookup_extend_self]
    · rw [logOf, DB.lookup_extend_of_ne hxa, ih]
      simp [hxa]

theorem mem_logOf {h : A → B} {l : List A} {x : A} : x ∈ logOf h l ↔ x ∈ l := by
  rw [DB.mem_iff_lookup, lookup_logOf]
  by_cases hx : x ∈ l <;> simp [hx]

theorem lookup_logOf_of_mem {h : A → B} {l : List A} {x : A} (hx : x ∈ l) :
    (logOf h l).lookup x = some (h x) := by
  simp [lookup_logOf, hx]

theorem logOf_nil (h : A → B) : logOf h [] = ∅ := rfl

theorem size_logOf_le (h : A → B) (l : List A) : (logOf h l).size ≤ l.length := by
  induction l with
  | nil => simp [logOf, DB.size]
  | cons a l ih =>
    exact DB.size_extend_le.trans (by simp only [List.length_cons]; omega)

/-- Logs with the same lookups are equal. -/
theorem logOf_eq_of_lookup {h h' : A → B} {l l' : List A}
    (H : ∀ x, (logOf h l).lookup x = (logOf h' l').lookup x) : logOf h l = logOf h' l' :=
  Finmap.ext_lookup H

/-- Appending a query already in the list leaves the log unchanged. -/
theorem logOf_append_of_mem {h : A → B} {l : List A} {a : A} (ha : a ∈ l) :
    logOf h (l ++ [a]) = logOf h l :=
  logOf_eq_of_lookup fun x => by
    rw [lookup_logOf, lookup_logOf]
    by_cases hx : x ∈ l
    · simp [hx]
    · have : x ≠ a := fun e => hx (e ▸ ha)
      simp [hx, this]

/-- Appending a query records its answer. -/
theorem logOf_append (h : A → B) (l : List A) (a : A) :
    logOf h (l ++ [a]) = (logOf h l).extend a (h a) :=
  Finmap.ext_lookup fun x => by
    by_cases hxa : x = a
    · subst hxa
      rw [DB.lookup_extend_self, lookup_logOf_of_mem (by simp)]
    · rw [DB.lookup_extend_of_ne hxa, lookup_logOf, lookup_logOf]
      simp [hxa]

/-- Changing the oracle off the queries does not change the log. -/
theorem logOf_update {h : A → B} {l : List A} {v : A} (hv : v ∉ l) (y : B) :
    logOf (Function.update h v y) l = logOf h l :=
  logOf_eq_of_lookup fun x => by
    rw [lookup_logOf, lookup_logOf]
    by_cases hx : x ∈ l
    · have : x ≠ v := fun e => hv (e ▸ hx)
      simp [hx, Function.update_of_ne this]
    · simp [hx]

end Log

namespace Alg

variable {A B C : Type*} {t : ℕ}

/-- The first `i` queries of `𝒜` against `h`. -/
def queries (𝒜 : Alg A B C t) (h : A → B) : ℕ → List A
  | 0 => []
  | i + 1 => queries 𝒜 h i ++ [𝒜.next ((queries 𝒜 h i).map h)]

variable (𝒜 : Alg A B C t) (h : A → B)

@[simp]
theorem length_queries : ∀ i, (𝒜.queries h i).length = i
  | 0 => rfl
  | i + 1 => by simp [queries, length_queries i]

/-- Query `i` of `𝒜` against `h`, from the answers to the first `i`. -/
def queryAt (i : ℕ) : A := 𝒜.next ((𝒜.queries h i).map h)

theorem queries_succ (i : ℕ) : 𝒜.queries h (i + 1) = 𝒜.queries h i ++ [𝒜.queryAt h i] := rfl

/-- **The first `i` queries are a prefix of the first `j`** for `i ≤ j`. -/
theorem queries_prefix {i j : ℕ} (hij : i ≤ j) : 𝒜.queries h i <+: 𝒜.queries h j := by
  induction j, hij using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ j _ ih => exact ih.trans (by rw [queries_succ]; exact List.prefix_append _ _)

/-- **The answers before step `i` are a prefix of the answers before step `j`.** -/
theorem take_map_queries {i j : ℕ} (hij : i ≤ j) :
    ((𝒜.queries h j).map h).take i = (𝒜.queries h i).map h := by
  obtain ⟨l, hl⟩ := 𝒜.queries_prefix h hij
  rw [← hl, List.map_append, List.take_left' (by simp)]

/-- **The answer at an earlier step**: entry `i` of the answers before step `j > i` is the answer
to query `i`. -/
theorem getElem?_map_queries {i j : ℕ} (hij : i < j) :
    ((𝒜.queries h j).map h)[i]? = some (h (𝒜.queryAt h i)) := by
  obtain ⟨l, hl⟩ := 𝒜.queries_prefix h (Nat.succ_le_of_lt hij)
  rw [← hl, queries_succ, List.map_append, List.map_append, List.append_assoc,
    List.getElem?_append_right (by simp)]
  simp

/-- **The output of `𝒜` against `h`**: `out` of the answers to its `t` queries. -/
def output : C := 𝒜.out ((𝒜.queries h t).map h)

variable [DecidableEq A]

/-- **The query log of `𝒜` after `i` queries against `h`**. -/
def log (i : ℕ) : DB A B := logOf h (𝒜.queries h i)

theorem log_zero : 𝒜.log h 0 = ∅ := rfl

theorem size_log_le (i : ℕ) : (𝒜.log h i).size ≤ i :=
  (size_logOf_le h _).trans (by simp)

/-- **A recorded answer stays recorded**: the log after `i` queries is contained in the log after
`j ≥ i` queries. -/
theorem lookup_log_of_le {i j : ℕ} (hij : i ≤ j) {a : A} {b : B}
    (ha : (𝒜.log h i).lookup a = some b) : (𝒜.log h j).lookup a = some b := by
  unfold log at ha ⊢
  rw [lookup_logOf] at ha ⊢
  split_ifs at ha with hm
  rw [if_pos ((𝒜.queries_prefix h hij).subset hm)]
  exact ha

omit [DecidableEq A] in
/-- **Query `i` is among the first `j > i` queries.** -/
theorem queryAt_mem_queries {i j : ℕ} (hij : i < j) : 𝒜.queryAt h i ∈ 𝒜.queries h j :=
  (𝒜.queries_prefix h (Nat.succ_le_of_lt hij)).subset (by
    rw [queries_succ]
    exact List.mem_append_right _ (List.mem_singleton_self _))

/-- **A query is fresh at one step at most**: the steps `j < t` whose query is `a` and fresh, and
whose log before them satisfies a property `p` that the log keeps (`hp`), number at most one,
and none unless the final log satisfies `p`. -/
theorem sum_freshPad_le (a : A) (p : DB A B → Prop) [DecidablePred p]
    (hp : ∀ j ≤ t, p (𝒜.log h j) → p (𝒜.log h t)) :
    ∑ j : Fin t, (if 𝒜.queryAt h j = a ∧ 𝒜.queryAt h j ∉ 𝒜.queries h j ∧ p (𝒜.log h j)
      then (1 : ℝ≥0∞) else 0) ≤ if p (𝒜.log h t) then 1 else 0 := by
  classical
  rw [Finset.sum_boole]
  by_cases hpt : p (𝒜.log h t)
  · rw [if_pos hpt]
    refine Nat.cast_le_one.2 (Finset.card_le_one.2 fun i hi i' hi' => ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hi'
    by_contra hne
    rcases lt_or_gt_of_ne (fun e : (i : ℕ) = i' => hne (Fin.ext e)) with hlt | hlt
    · exact hi'.2.1 (hi'.1 ▸ hi.1 ▸ 𝒜.queryAt_mem_queries h hlt)
    · exact hi.2.1 (hi.1 ▸ hi'.1 ▸ 𝒜.queryAt_mem_queries h hlt)
  · rw [if_neg hpt, nonpos_iff_eq_zero, Nat.cast_eq_zero, Finset.card_eq_zero,
      Finset.filter_eq_empty_iff]
    exact fun i _ hi => hpt (hp i i.2.le hi.2.2)

variable {𝒜 h}

/-- **The run up to step `j` reads the oracle only on its queries**: changing `h` at a point `v`
that none of the first `j` queries hits does not change them. -/
theorem queries_update {v : A} (y : B) :
    ∀ {j}, v ∉ 𝒜.queries h j → 𝒜.queries (Function.update h v y) j = 𝒜.queries h j
  | 0, _ => rfl
  | j + 1, hv => by
    rw [queries_succ, List.mem_append, not_or] at hv
    have ih := queries_update y hv.1
    have hmap : (𝒜.queries h j).map (Function.update h v y) = (𝒜.queries h j).map h :=
      List.map_congr_left fun x hx => Function.update_of_ne (fun (e : x = v) => hv.1 (e ▸ hx)) _ _
    rw [queries_succ, queries_succ, queryAt, queryAt, ih, hmap]

theorem queryAt_update {v : A} (y : B) {j : ℕ} (hv : v ∉ 𝒜.queries h j) :
    𝒜.queryAt (Function.update h v y) j = 𝒜.queryAt h j := by
  have hmap : (𝒜.queries h j).map (Function.update h v y) = (𝒜.queries h j).map h :=
    List.map_congr_left fun x hx => Function.update_of_ne (fun (e : x = v) => hv (e ▸ hx)) _ _
  rw [queryAt, queryAt, queries_update y hv, hmap]

/-! ### Lazy sampling at a fresh query -/

variable (𝒜) (j : ℕ)

/-- **Resampling the oracle at query `j`**: when query `j` is not among the earlier queries, the
oracle's value there is replaced by `y` and the old value returned in place of `y`; otherwise
nothing changes. It is an involution (`resample_involutive`), so it preserves the uniform law on
`(A → B) × B`. -/
def resample (p : (A → B) × B) : (A → B) × B :=
  if 𝒜.queryAt p.1 j ∈ 𝒜.queries p.1 j then p
  else (Function.update p.1 (𝒜.queryAt p.1 j) p.2, p.1 (𝒜.queryAt p.1 j))

theorem resample_involutive : Function.Involutive (𝒜.resample j) := by
  rintro ⟨h, y⟩
  by_cases hq : 𝒜.queryAt h j ∈ 𝒜.queries h j
  · simp only [resample, hq, ite_true]
  · have hq' : 𝒜.queryAt (Function.update h (𝒜.queryAt h j) y) j = 𝒜.queryAt h j :=
      queryAt_update y hq
    have hs : 𝒜.queries (Function.update h (𝒜.queryAt h j) y) j = 𝒜.queries h j :=
      queries_update y hq
    simp only [resample, hq, ite_false, hq', hs, Function.update_idem, Function.update_eq_self,
      Function.update_self]

/-- **One step moves the log into `R` at an unguarded fresh query** with probability at most the
average over oracles `h` of a weight `w h` that bounds the flip of the log by the step's query
whenever that query is fresh, the guard `G` fails on the answers before the step, and the log is
not in `R`: a query already in the log adds nothing, and the answer to a fresh query is uniform
and independent of the run so far, the guard included (`resample`). -/
theorem prob_step_le_avg_unguarded [Fintype A] [Fintype B] [Nonempty B] {R : Set (DB A B)}
    (G : List B → Prop) (w : (A → B) → ℝ≥0∞)
    (hw : ∀ h, 𝒜.queryAt h j ∉ 𝒜.queries h j → ¬ G ((𝒜.queries h j).map h) → 𝒜.log h j ∉ R →
      Pr[y ← B : (𝒜.log h j).extend (𝒜.queryAt h j) y ∈ R] ≤ w h) :
    Pr[h ← (A → B) : 𝒜.log h j ∉ R ∧ 𝒜.log h (j + 1) ∈ R ∧
        (𝒜.queryAt h j ∉ 𝒜.queries h j → ¬ G ((𝒜.queries h j).map h))] ≤
      (∑ h, w h) / Fintype.card (A → B) := by
  classical
  set F : (A → B) → Prop := fun h => 𝒜.log h j ∉ R ∧ 𝒜.log h (j + 1) ∈ R ∧
    (𝒜.queryAt h j ∉ 𝒜.queries h j → ¬ G ((𝒜.queries h j).map h))
  set G' : (A → B) × B → Prop := fun p =>
    𝒜.queryAt p.1 j ∉ 𝒜.queries p.1 j ∧ ¬ G ((𝒜.queries p.1 j).map p.1) ∧ 𝒜.log p.1 j ∉ R ∧
      (𝒜.log p.1 j).extend (𝒜.queryAt p.1 j) p.2 ∈ R
  have hFG : ∀ p, F (𝒜.resample j p).1 → G' p := by
    rintro ⟨h, y⟩ hF
    by_cases hq : 𝒜.queryAt h j ∈ 𝒜.queries h j
    · simp only [resample, hq, ite_true, F] at hF
      have h1 : 𝒜.log h (j + 1) = 𝒜.log h j := logOf_append_of_mem hq
      exact absurd (h1 ▸ hF.2.1) hF.1
    · simp only [resample, hq, ite_false, F] at hF
      have hs : 𝒜.queries (Function.update h (𝒜.queryAt h j) y) j = 𝒜.queries h j :=
        queries_update y hq
      have hq' : 𝒜.queryAt (Function.update h (𝒜.queryAt h j) y) j = 𝒜.queryAt h j :=
        queryAt_update y hq
      have hmap : (𝒜.queries h j).map (Function.update h (𝒜.queryAt h j) y) =
          (𝒜.queries h j).map h :=
        List.map_congr_left fun x hx =>
          Function.update_of_ne (fun (e : x = 𝒜.queryAt h j) => hq (e ▸ hx)) _ _
      have e1 : 𝒜.log (Function.update h (𝒜.queryAt h j) y) j = 𝒜.log h j := by
        change logOf _ (𝒜.queries _ j) = logOf h (𝒜.queries h j)
        rw [hs, logOf_update hq]
      have e2 : 𝒜.log (Function.update h (𝒜.queryAt h j) y) (j + 1) =
          (𝒜.log h j).extend (𝒜.queryAt h j) y := by
        change logOf _ (𝒜.queries _ j ++ [𝒜.queryAt _ j]) = (logOf h (𝒜.queries h j)).extend _ y
        rw [hs, hq', logOf_append, logOf_update hq, Function.update_self]
      rw [e1, e2, hs, hq', hmap] at hF
      exact ⟨hq, hF.2.2 hq, hF.1, hF.2.1⟩
  have hstep : ∀ h, Pr[y ← B : G' (h, y)] ≤ w h := by
    intro h
    by_cases hG : 𝒜.queryAt h j ∉ 𝒜.queries h j ∧ ¬ G ((𝒜.queries h j).map h) ∧ 𝒜.log h j ∉ R
    · exact (QROM.probUniform_mono fun y hy => hy.2.2.2).trans (hw h hG.1 hG.2.1 hG.2.2)
    · exact le_of_eq_of_le (probUniform_eq_zero fun y hy => hG ⟨hy.1, hy.2.1, hy.2.2.1⟩) zero_le
  let e : (A → B) × B ≃ (A → B) × B := (resample_involutive 𝒜 j).toPerm _
  calc Pr[h ← (A → B) : F h]
      = Pr[p ← (A → B) × B : F p.1] := (QROM.probUniform_prod_fst F).symm
    _ = Pr[p ← (A → B) × B : F (e p).1] := (QROM.probUniform_equiv e fun p => F p.1).symm
    _ ≤ Pr[p ← (A → B) × B : G' p] := QROM.probUniform_mono hFG
    _ = Pr[p ← B × (A → B) : G' (Equiv.prodComm B (A → B) p)] :=
        (QROM.probUniform_equiv (Equiv.prodComm B (A → B)) G').symm
    _ ≤ _ := QROM.probUniform_prod_le_avg _ w fun h => hstep h

/-- **One step moves the log into `R`** with probability at most the average over oracles `h` of
a weight `w h` that bounds the flip of the log by the step's query whenever that query is fresh
and the log is not in `R` (`prob_step_le_avg_unguarded` at the guard that never holds). -/
theorem prob_step_le_avg [Fintype A] [Fintype B] [Nonempty B] {R : Set (DB A B)}
    (w : (A → B) → ℝ≥0∞)
    (hw : ∀ h, 𝒜.queryAt h j ∉ 𝒜.queries h j → 𝒜.log h j ∉ R →
      Pr[y ← B : (𝒜.log h j).extend (𝒜.queryAt h j) y ∈ R] ≤ w h) :
    Pr[h ← (A → B) : 𝒜.log h j ∉ R ∧ 𝒜.log h (j + 1) ∈ R] ≤
      (∑ h, w h) / Fintype.card (A → B) :=
  (QROM.probUniform_mono fun _ hh => ⟨hh.1, hh.2, fun _ hG => hG⟩).trans
    (𝒜.prob_step_le_avg_unguarded j (fun _ => False) w fun h hq _ hD => hw h hq hD)

/-- **A property of the answer to a fresh query** has probability at most `β` when, for every
oracle at which the query is fresh, its probability at a uniform answer is at most `β`, and the
property reads the oracle only away from the step's query (`hP`): the answer to a fresh query is
uniform and independent of the run so far (`resample`). -/
theorem prob_fresh_le [Fintype A] [Fintype B] [Nonempty B] (Pj : (A → B) → B → Prop)
    (hP : ∀ h y, 𝒜.queryAt h j ∉ 𝒜.queries h j →
      Pj (Function.update h (𝒜.queryAt h j) y) = Pj h)
    {β : ℝ≥0∞} (hβ : ∀ h, 𝒜.queryAt h j ∉ 𝒜.queries h j → Pr[y ← B : Pj h y] ≤ β) :
    Pr[h ← (A → B) : 𝒜.queryAt h j ∉ 𝒜.queries h j ∧ Pj h (h (𝒜.queryAt h j))] ≤ β := by
  classical
  set F : (A → B) → Prop := fun h => 𝒜.queryAt h j ∉ 𝒜.queries h j ∧ Pj h (h (𝒜.queryAt h j))
  set G' : (A → B) × B → Prop := fun p => 𝒜.queryAt p.1 j ∉ 𝒜.queries p.1 j ∧ Pj p.1 p.2
  have hFG : ∀ p, F (𝒜.resample j p).1 → G' p := by
    rintro ⟨h, y⟩ hF
    by_cases hq : 𝒜.queryAt h j ∈ 𝒜.queries h j
    · simp only [resample, hq, ite_true, F, not_true_eq_false, false_and] at hF
    · simp only [resample, hq, ite_false, F] at hF
      rw [queries_update y hq, queryAt_update y hq, hP h y hq, Function.update_self] at hF
      exact ⟨hq, hF.2⟩
  have hstep : ∀ h, Pr[y ← B : G' (h, y)] ≤ β := by
    intro h
    by_cases hq : 𝒜.queryAt h j ∉ 𝒜.queries h j
    · exact (QROM.probUniform_mono fun y hy => hy.2).trans (hβ h hq)
    · exact le_of_eq_of_le (probUniform_eq_zero fun y hy => hq hy.1) zero_le
  let e : (A → B) × B ≃ (A → B) × B := (resample_involutive 𝒜 j).toPerm _
  calc Pr[h ← (A → B) : F h]
      = Pr[p ← (A → B) × B : F p.1] := (QROM.probUniform_prod_fst F).symm
    _ = Pr[p ← (A → B) × B : F (e p).1] := (QROM.probUniform_equiv e fun p => F p.1).symm
    _ ≤ Pr[p ← (A → B) × B : G' p] := QROM.probUniform_mono hFG
    _ = Pr[p ← B × (A → B) : G' (Equiv.prodComm B (A → B) p)] :=
        (QROM.probUniform_equiv (Equiv.prodComm B (A → B)) G').symm
    _ ≤ (∑ _h : A → B, β) / Fintype.card (A → B) :=
        QROM.probUniform_prod_le_avg _ (fun _ => β) fun h => hstep h
    _ = β := QROM.sum_const_div_card β

/-- A fresh query at a log of size below `t` outside `R` moves it into `R` with probability at
most `flip(R̄ → R, t)`. -/
theorem flip_le_flipProb {R : Set (DB A B)} [Fintype B] [Nonempty B] (hj : j < t) (h : A → B)
    (hq : 𝒜.queryAt h j ∉ 𝒜.queries h j) (hD : 𝒜.log h j ∉ R) :
    Pr[y ← B : (𝒜.log h j).extend (𝒜.queryAt h j) y ∈ R] ≤ flipProb Rᶜ R t :=
  le_flipProb hD ((𝒜.size_log_le h j).trans_lt hj) (by rw [log, mem_logOf]; exact hq)

/-- **One step moves the log into `R`** with probability at most `flip(R̄ → R, t)` (CMS19
Definition 5.4, p. 21), for a step `j < t` (`prob_step_le_avg` at the constant weight). -/
theorem prob_step_le [Fintype A] [Fintype B] [Nonempty B] {R : Set (DB A B)} (hj : j < t) :
    Pr[h ← (A → B) : 𝒜.log h j ∉ R ∧ 𝒜.log h (j + 1) ∈ R] ≤ flipProb Rᶜ R t :=
  (𝒜.prob_step_le_avg j (fun _ => flipProb Rᶜ R t)
    fun h hq hD => 𝒜.flip_le_flipProb j hj h hq hD).trans_eq (QROM.sum_const_div_card _)

/-- A property false at `0` and true at `n` turns true at some step below `n`. -/
theorem exists_step_of {P : ℕ → Prop} (h0 : ¬ P 0) :
    ∀ {n}, P n → ∃ j < n, ¬ P j ∧ P (j + 1)
  | 0, hn => absurd hn h0
  | n + 1, hn => by
    by_cases hP : P n
    · obtain ⟨j, hj, h⟩ := exists_step_of h0 hP
      exact ⟨j, by omega, h⟩
    · exact ⟨n, by omega, hP, hn⟩

/-- **The weighted union bound with a guard**: for a property `R` that the empty database does not
have, if the flip of the log at each step `j < t` by a fresh query at which the guard `G j` fails
on the answers before the step is at most `w j h`, the log of a `t`-query algorithm lies in `R`
while no fresh query is made at a guarded step with probability at most the average over oracles
of `∑ j, w j h` (`prob_step_le_avg_unguarded` at each step, summed). -/
theorem prob_log_mem_unguarded_le_avg [Fintype A] [Fintype B] [Nonempty B] {R : Set (DB A B)}
    (hR : (∅ : DB A B) ∉ R) (G : ℕ → List B → Prop) (w : ℕ → (A → B) → ℝ≥0∞)
    (hw : ∀ j < t, ∀ h, 𝒜.queryAt h j ∉ 𝒜.queries h j → ¬ G j ((𝒜.queries h j).map h) →
      𝒜.log h j ∉ R → Pr[y ← B : (𝒜.log h j).extend (𝒜.queryAt h j) y ∈ R] ≤ w j h) :
    Pr[h ← (A → B) : 𝒜.log h t ∈ R ∧
        ∀ j < t, 𝒜.queryAt h j ∉ 𝒜.queries h j → ¬ G j ((𝒜.queries h j).map h)] ≤
      (∑ h, ∑ j : Fin t, w j h) / Fintype.card (A → B) := by
  calc Pr[h ← (A → B) : 𝒜.log h t ∈ R ∧
        ∀ j < t, 𝒜.queryAt h j ∉ 𝒜.queries h j → ¬ G j ((𝒜.queries h j).map h)]
      ≤ Pr[h ← (A → B) : ∃ j : Fin t, 𝒜.log h j ∉ R ∧ 𝒜.log h (j + 1) ∈ R ∧
          (𝒜.queryAt h j ∉ 𝒜.queries h j → ¬ G j ((𝒜.queries h j).map h))] :=
        QROM.probUniform_mono fun h hh => by
          obtain ⟨j, hj, h1, h2⟩ := exists_step_of (P := fun i => 𝒜.log h i ∈ R)
            (by rw [log_zero]; exact hR) hh.1
          exact ⟨⟨j, hj⟩, h1, h2, hh.2 j hj⟩
    _ ≤ ∑ j : Fin t, Pr[h ← (A → B) : 𝒜.log h j ∉ R ∧ 𝒜.log h (j + 1) ∈ R ∧
          (𝒜.queryAt h j ∉ 𝒜.queries h j → ¬ G j ((𝒜.queries h j).map h))] :=
        probUniform_exists_le _
    _ ≤ ∑ j : Fin t, (∑ h, w j h) / Fintype.card (A → B) :=
        Finset.sum_le_sum fun j _ => 𝒜.prob_step_le_avg_unguarded j (G j) (w j) (hw j j.2)
    _ = _ := by
        simp only [ENNReal.div_eq_inv_mul, ← Finset.mul_sum]
        rw [Finset.sum_comm]

/-- **The weighted union bound**: for a property `R` that the empty database does not have, if
the flip of the log at each step `j < t` by a fresh query is at most `w j h`, the log of a
`t`-query algorithm lies in `R` with probability at most the average over oracles of
`∑ j, w j h` (`prob_log_mem_unguarded_le_avg` at the guard that never holds). -/
theorem prob_log_mem_le_avg [Fintype A] [Fintype B] [Nonempty B] {R : Set (DB A B)}
    (hR : (∅ : DB A B) ∉ R) (w : ℕ → (A → B) → ℝ≥0∞)
    (hw : ∀ j < t, ∀ h, 𝒜.queryAt h j ∉ 𝒜.queries h j → 𝒜.log h j ∉ R →
      Pr[y ← B : (𝒜.log h j).extend (𝒜.queryAt h j) y ∈ R] ≤ w j h) :
    Pr[h ← (A → B) : 𝒜.log h t ∈ R] ≤
      (∑ h, ∑ j : Fin t, w j h) / Fintype.card (A → B) :=
  (QROM.probUniform_mono fun _ hh => ⟨hh, fun _ _ _ hG => hG⟩).trans
    (𝒜.prob_log_mem_unguarded_le_avg hR (fun _ _ => False) w fun j hj h hq _ hD => hw j hj h hq hD)

/-- **The weighted union bound with a guard at a bound per oracle**: `Pr[log ∈ R` while no fresh
query is made at a guarded step`] ≤ β` when the weights of every oracle sum to at most `β`. -/
theorem prob_log_mem_unguarded_le [Fintype A] [Fintype B] [Nonempty B] {R : Set (DB A B)}
    (hR : (∅ : DB A B) ∉ R) (G : ℕ → List B → Prop) (w : ℕ → (A → B) → ℝ≥0∞)
    (hw : ∀ j < t, ∀ h, 𝒜.queryAt h j ∉ 𝒜.queries h j → ¬ G j ((𝒜.queries h j).map h) →
      𝒜.log h j ∉ R → Pr[y ← B : (𝒜.log h j).extend (𝒜.queryAt h j) y ∈ R] ≤ w j h)
    {β : ℝ≥0∞} (hβ : ∀ h, ∑ j : Fin t, w j h ≤ β) :
    Pr[h ← (A → B) : 𝒜.log h t ∈ R ∧
      ∀ j < t, 𝒜.queryAt h j ∉ 𝒜.queries h j → ¬ G j ((𝒜.queries h j).map h)] ≤ β :=
  (𝒜.prob_log_mem_unguarded_le_avg hR G w hw).trans <|
    (ENNReal.div_le_div_right (Finset.sum_le_sum fun h _ => hβ h) _).trans_eq
      (QROM.sum_const_div_card β)

/-- **The weighted union bound at a bound per oracle**: `Pr[log ∈ R] ≤ β` when the weights of
every oracle sum to at most `β` (`prob_log_mem_unguarded_le` at the guard that never holds). -/
theorem prob_log_mem_le_of_weight [Fintype A] [Fintype B] [Nonempty B] {R : Set (DB A B)}
    (hR : (∅ : DB A B) ∉ R) (w : ℕ → (A → B) → ℝ≥0∞)
    (hw : ∀ j < t, ∀ h, 𝒜.queryAt h j ∉ 𝒜.queries h j → 𝒜.log h j ∉ R →
      Pr[y ← B : (𝒜.log h j).extend (𝒜.queryAt h j) y ∈ R] ≤ w j h)
    {β : ℝ≥0∞} (hβ : ∀ h, ∑ j : Fin t, w j h ≤ β) :
    Pr[h ← (A → B) : 𝒜.log h t ∈ R] ≤ β :=
  (QROM.probUniform_mono fun _ hh => ⟨hh, fun _ _ _ hG => hG⟩).trans
    (𝒜.prob_log_mem_unguarded_le hR (fun _ _ => False) w
      (fun j hj h hq _ hD => hw j hj h hq hD) hβ)

/-- **The classical measured-database bound**: for a property `R` that the empty database does
not have, the log of a `t`-query algorithm lies in `R` with probability at most
`t · flip(R̄ → R, t)`. The classical counterpart of CMS19 Lemmas 5.9 and 5.10
(`Lifting.measured_le`, `Pr[D ∈ R] ≤ 6 t² I(R, t)`): the log starts empty, and each of the `t`
steps moves it into `R` with probability at most `flip(R̄ → R, t)` (`prob_log_mem_le_of_weight`
at the constant weight). -/
theorem prob_log_mem_le [Fintype A] [Fintype B] [Nonempty B] {R : Set (DB A B)}
    (hR : (∅ : DB A B) ∉ R) :
    Pr[h ← (A → B) : 𝒜.log h t ∈ R] ≤ t * flipProb Rᶜ R t :=
  𝒜.prob_log_mem_le_of_weight hR (fun _ _ => flipProb Rᶜ R t)
    (fun j hj h hq hD => 𝒜.flip_le_flipProb j hj h hq hD) fun h => by simp

variable (h) in
/-- **Fresh weights charge each distinct query once**: the weights of the steps whose query is
fresh sum to the sum of the weight over the distinct queries. -/
theorem sum_fresh_eq (g : A → ℝ≥0∞) :
    ∀ i, ∑ j ∈ Finset.range i,
        (if 𝒜.queryAt h j ∈ 𝒜.queries h j then 0 else g (𝒜.queryAt h j)) =
      ∑ a ∈ (𝒜.queries h i).toFinset, g a
  | 0 => by simp [queries]
  | i + 1 => by
    rw [Finset.sum_range_succ, sum_fresh_eq g i, queries_succ, List.toFinset_append]
    by_cases ha : 𝒜.queryAt h i ∈ 𝒜.queries h i
    · simp [ha, Finset.insert_eq_of_mem (List.mem_toFinset.2 ha)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false ha), List.toFinset_cons, List.toFinset_nil,
        insert_empty_eq, Finset.union_singleton, Finset.sum_insert (mt List.mem_toFinset.1 ha),
        add_comm]

end Alg

/-! ### The flip probability into a union -/

section Union

variable {X Y : Type*} [DecidableEq X] [Fintype Y] [Nonempty Y] {P Q : Set (DB X Y)} {t : ℕ}

/-- `flip(\overline{P ∪ Q} → P ∪ Q, t) ≤ flip(P | Q̄, t) + flip(Q̄ → Q, t)`, the first half of
CMS19 Proposition 5.12 (3) (p. 24). -/
theorem flipProb_compl_union_le :
    flipProb (P ∪ Q)ᶜ (P ∪ Q) t ≤ condFlip P Qᶜ t + flipProb Qᶜ Q t := by
  have hsplit : P ∪ Q ⊆ (P ∩ Qᶜ) ∪ Q := by
    intro D hD
    by_cases hq : D ∈ Q
    · exact Or.inr hq
    · exact Or.inl ⟨hD.resolve_right hq, hq⟩
  rw [Set.compl_union]
  calc flipProb (Pᶜ ∩ Qᶜ) (P ∪ Q) t
      ≤ flipProb (Pᶜ ∩ Qᶜ) ((P ∩ Qᶜ) ∪ Q) t := flipProb_mono le_rfl hsplit
    _ ≤ flipProb (Pᶜ ∩ Qᶜ) (P ∩ Qᶜ) t + flipProb (Pᶜ ∩ Qᶜ) Q t := flipProb_union_right_le
    _ ≤ condFlip P Qᶜ t + flipProb Qᶜ Q t :=
        add_le_add le_rfl (flipProb_mono Set.inter_subset_right le_rfl)

end Union

/-! ### Appending an expansion -/

namespace Alg

variable {A B C : Type*} {t : ℕ}

/-- **`𝒜` followed by the expansion `X` on its output**: the `t + kq`-query algorithm that runs
`𝒜`, then the `kq` queries of `X` on `𝒜`'s output (the classical expanded adversary of CMS19
Proposition 8.11, p. 42), and outputs `𝒜`'s output.

Running time: that of `𝒜`, then the `kq` queries of `X`, each input computed by `X` from `𝒜`'s
output and the earlier answers. `𝒜`'s output function is evaluated on its first `t` answers at
each of the `kq` queries of `X` and once more for the output, `kq + 1` evaluations; polynomial
when `𝒜` and `X` are. The bound `t + kq` is the result type's. The local computation is argued
here, not proved in Lean. -/
def append (𝒜 : Alg A B C t) (X : Expansion A B C) (kq : ℕ) : Alg A B C (t + kq) where
  next ans := if ans.length < t then 𝒜.next ans else X.next (𝒜.out (ans.take t)) (ans.drop t)
  out ans := 𝒜.out (ans.take t)

variable (𝒜 : Alg A B C t) (X : Expansion A B C) (kq : ℕ) (h : A → B)

/-- The first `i ≤ t` queries of the appended algorithm are `𝒜`'s. -/
theorem queries_append_of_le : ∀ {i}, i ≤ t → (𝒜.append X kq).queries h i = 𝒜.queries h i
  | 0, _ => rfl
  | i + 1, hi => by
    rw [queries_succ, queries_succ, queryAt, queryAt, queries_append_of_le (by omega)]
    simp only [append, List.length_map, length_queries, show i < t by omega, ite_true]

/-- After `t + i` steps the appended algorithm has made `𝒜`'s queries and the first `i` queries of
`X` on `𝒜`'s output. -/
theorem queries_append_add :
    ∀ i, (𝒜.append X kq).queries h (t + i) = 𝒜.queries h t ++ X.run h (𝒜.output h) i
  | 0 => (queries_append_of_le 𝒜 X kq h le_rfl).trans (List.append_nil _).symm
  | i + 1 => by
    change (𝒜.append X kq).queries h (t + i + 1) = _
    rw [queries_succ, queryAt, queries_append_add i, Expansion.run, ← List.append_assoc]
    congr 2
    have hlen : ((𝒜.queries h t).map h).length = t := by simp
    simp only [append, List.map_append, List.length_append, hlen, List.length_map,
      Expansion.length_run, show ¬ t + i < t by omega, ite_false, output]
    rw [List.take_left' hlen, List.drop_left' hlen]

/-- The appended algorithm outputs `𝒜`'s output. -/
theorem output_append : (𝒜.append X kq).output h = 𝒜.output h := by
  have hlen : ((𝒜.queries h t).map h).length = t := by simp
  rw [output, queries_append_add]
  simp only [append, output, List.map_append]
  rw [List.take_left' hlen]

variable [DecidableEq A]

/-- The log of the appended algorithm records every query of `X` on `𝒜`'s output. -/
theorem lookup_log_append_of_mem {a : A} (ha : a ∈ X.run h (𝒜.output h) kq) :
    ((𝒜.append X kq).log h (t + kq)).lookup a = some (h a) := by
  rw [log, queries_append_add]
  exact lookup_logOf_of_mem (List.mem_append_right _ ha)

end Alg

end GordieHowe.ROM
