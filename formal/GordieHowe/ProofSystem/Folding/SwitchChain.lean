-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchLink
public import GordieHowe.ProofSystem.Folding.SwitchProximity

@[expose] public section

/-!
# Extraction from a chain of constrained 16-row switches

In the interactive oracle model each stage fixes a received table before
its challenges. The next table is sent before the current column queries.
The statement on the next table is computed from the transcript. The verifier
at the end receives the small message, checks its encoding against the final
oracle and evaluates the remaining linear constraints. Working backwards
recovers a nearby initial codeword satisfying all initial linear constraints
unless a specified bad event occurred at an actual stage.
-/

namespace GordieHowe.Folding.SwitchChain

open Finset Polynomial RSCode SwitchLink ConstrainedSwitch
open scoped Classical

variable {K : Type} [Field K]

structure Oracle (K : Type) [Field K] where
  n : ℕ
  code : RSCode K n
  nodes : Fin code.k → K
  distinct : Function.Injective nodes
  table : Matrix K (2^4) n

def Oracle.message (O : Oracle K) (fs : Fin (2^4) → K[X]) : Message K O.code.k (2^4) :=
  fun q i => (fs i).eval (O.nodes q)

structure State (K : Type) [Field K] where
  O : Oracle K
  num : ℕ
  claim : Fin num → Claim K O.code.k (2^4)

def State.Valid (state : State K) : Prop :=
  ∃ fs, Nearby state.O.code state.O.table fs ∧ ∀ j, (state.claim j).Holds (state.O.message fs)

structure Step (state : State K) where
  weights : Fin state.num → K
  roundMsg : Fin 4 → K × K
  point : Fin 4 → K
  child : Oracle K
  place : Placement state.O.code.k child.code.k 16
  queries : Finset (Fin state.O.n)

namespace Step

variable {state : State K} (S : Step state)

def merged : Claim K state.O.code.k 16 := batch state.claim S.weights

noncomputable def carry (j : Option {i // i ∈ S.queries}) : Claim K S.child.code.k 16 :=
  childClaims state.O.code state.O.nodes S.place state.O.table S.merged.weights S.merged.target
    S.roundMsg S.point S.queries j

/-- The sumcheck endpoint comes first. Column equations follow in increasing
order, with one equation per distinct queried column. -/
noncomputable def out : State K where
  O := S.child
  num := S.queries.card + 1
  claim := Fin.cases (S.carry none) (fun i => S.carry (some (S.queries.orderIsoOfFin rfl i)))

theorem out_claims (M : Message K S.child.code.k 16) :
    (∀ j, (S.out.claim j).Holds M) ↔ (∀ j, (S.carry j).Holds M) := by
  constructor
  · intro h j
    cases j with
    | none => exact h (0 : Fin (S.queries.card+1))
    | some j =>
      obtain ⟨i, hi⟩ := (S.queries.orderIsoOfFin rfl).surjective j
      subst j
      exact h i.succ
  · intro h i
    exact Fin.cases (h none) (fun j => h (some (S.queries.orderIsoOfFin rfl j))) i

/-- A false collection of constraints agrees at the independently sampled
batch coefficients. A fixed oracle has at most one candidate message. -/
def BatchError : Prop :=
  ∃ fs, Nearby state.O.code state.O.table fs ∧ (∃ j, ¬(state.claim j).Holds (state.O.message fs)) ∧
    S.merged.Holds (state.O.message fs)

def SumcheckError : Prop :=
  ∃ fs, Nearby state.O.code state.O.table fs ∧ ∃ j,
    PolyTest.Fold.RoundBad S.merged.weights (state.O.message fs)
      S.merged.target S.roundMsg S.point j

def FoldError : Prop :=
  (¬ ∃ fs, Nearby state.O.code state.O.table fs) ∧ ∃ p : K[X], p.natDegree < state.O.code.k ∧
    errorCount state.O.code (received state.O.table S.point) p ≤ state.O.code.e

/-- The polynomial is fixed by the child's unique decoding before the query
subset is selected. Query-dependent choices of this polynomial would
invalidate the column bound. -/
def QueryError : Prop :=
  ∃ gs, Nearby S.child.code S.child.table gs ∧
    let p := reassemble S.place state.O.nodes (S.child.message gs)
    state.O.code.e < errorCount state.O.code (received state.O.table S.point) p ∧
      queriesPass state.O.code state.O.table S.point p S.queries

def Bad : Prop := S.BatchError ∨ S.SumcheckError ∨ S.FoldError ∨ S.QueryError

/-- A valid child carries both the linear endpoint and *all* the queried
columns on one polynomial. A false ancestor implies a specific bad event. -/
theorem backwards (h : S.out.Valid) : state.Valid ∨ S.Bad := by
  obtain ⟨gs, hg, hclaims⟩ := h
  let M := S.child.message gs
  let p := reassemble S.place state.O.nodes M
  have hg' : Nearby S.child.code S.child.table gs := hg
  have hcarry := (S.out_claims M).mp hclaims
  have hchecks := (holds_childClaims_iff (v := 4) state.O.code state.O.nodes S.place state.O.table
    S.merged.weights S.merged.target S.roundMsg S.point S.queries M).mp hcarry
  have hdeg : p.natDegree < state.O.code.k :=
    degree_reassemble _ _ state.O.code.k_pos state.O.distinct _
  by_cases hd : errorCount state.O.code (received state.O.table S.point) p ≤ state.O.code.e
  · by_cases hparent : ∃ fs, Nearby state.O.code state.O.table fs
    · obtain ⟨fs, hf⟩ := hparent
      rcases sound_of_nearby (v := 4) state.O.code state.O.nodes state.O.table S.merged.weights S.merged.target
          S.roundMsg S.point fs hf p hdeg hd hchecks.1 with ⟨fs', hf', heq⟩ | hround
      · by_cases hall : ∀ j, (state.claim j).Holds (state.O.message fs')
        · exact Or.inl ⟨fs', hf', hall⟩
        · push Not at hall
          exact Or.inr (Or.inl ⟨fs', hf', hall, heq.symm⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨fs, hf, hround⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hparent, p, hdeg, hd⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨gs, hg', Nat.lt_of_not_ge hd, hchecks.2⟩)))

/-- At a fixed prefix, varying the distinct parent queries only changes the
query check. Uniqueness permits one hypergeometric count for all decodings. -/
theorem query_error_count (q : ℕ) :
    (((univ : Finset (Fin state.O.n)).powersetCard q).filter
      (fun Q => ({S with queries := Q} : Step state).QueryError)).card ≤
      (state.O.n - state.O.code.e - 1).choose q := by
  classical
  by_cases hgs : ∃ gs, Nearby S.child.code S.child.table gs
  · obtain ⟨gs, hg⟩ := hgs
    let p := reassemble S.place state.O.nodes (S.child.message gs)
    by_cases hd : state.O.code.e < errorCount state.O.code (received state.O.table S.point) p
    · apply le_trans (card_le_card ?_) (far_query_count (v := 4) state.O.code state.O.table S.point p q hd)
      intro Q hQ
      obtain ⟨hq, gs', hg', _, hpass⟩ := mem_filter.mp hQ
      have heq : gs' = gs := nearby_unique hg' hg
      subst gs'
      exact mem_filter.mpr ⟨hq, hpass⟩
    · have he (Q : Finset (Fin state.O.n)) : ¬({S with queries := Q} : Step state).QueryError := by
        rintro ⟨gs', hg', hd', _⟩
        have heq : gs' = gs := nearby_unique hg' hg
        subst gs'
        exact hd hd'
      simp [he]
  · have he (Q : Finset (Fin state.O.n)) : ¬({S with queries := Q} : Step state).QueryError :=
      fun ⟨gs, hg, _⟩ => hgs ⟨gs, hg⟩
    simp [he]

theorem batch_error_count [Fintype K] :
    (univ.filter fun u : Fin state.num → K => ({S with weights := u} : Step state).BatchError).card *
        Fintype.card K ≤ Fintype.card K ^ state.num := by
  classical
  by_cases hbad : ∃ fs, Nearby state.O.code state.O.table fs ∧
      ∃ j, ¬(state.claim j).Holds (state.O.message fs)
  · obtain ⟨fs, hf, hreject⟩ := hbad
    apply le_trans (Nat.mul_le_mul_right _ (card_le_card ?_))
      (batch_false_count state.claim (state.O.message fs) hreject)
    intro u hu
    obtain ⟨gs, hg, _, hheal⟩ := (mem_filter.mp hu).2
    have heq := nearby_unique hg hf
    subst gs
    exact mem_filter.mpr ⟨mem_univ _, hheal⟩
  · have he (u : Fin state.num → K) : ¬({S with weights := u} : Step state).BatchError :=
      fun ⟨fs, hf, hj, _⟩ => hbad ⟨fs, hf, hj⟩
    simp [he]

open scoped NNReal in
/-- The honest decoded polynomials are fixed by the parent oracle. Prefix
messages and the current round polynomial are fixed before this challenge. -/
theorem sumcheck_error_count [Fintype K] (j : Fin 4) :
    ((univ.filter fun x : K => ∃ fs, Nearby state.O.code state.O.table fs ∧
      PolyTest.Fold.RoundBad S.merged.weights (state.O.message fs) S.merged.target S.roundMsg
        (Function.update S.point j x) j).card : ℝ≥0) ≤
      (2 / Fintype.card K : ℝ≥0) * Fintype.card K := by
  classical
  by_cases hfs : ∃ fs, Nearby state.O.code state.O.table fs
  · obtain ⟨fs, hf⟩ := hfs
    apply PolyTest.Fold.card_roundBad_le_of_imp S.merged.weights (state.O.message fs)
      (Function.Embedding.refl K) S.merged.target S.roundMsg S.point j
    rintro x ⟨gs, hg, hb⟩
    have heq := nearby_unique hg hf
    subst gs
    exact hb
  · have he (x : K) : ¬ ∃ fs, Nearby state.O.code state.O.table fs ∧
        PolyTest.Fold.RoundBad S.merged.weights (state.O.message fs) S.merged.target S.roundMsg
          (Function.update S.point j x) j := fun ⟨fs, hf, _⟩ => hfs ⟨fs, hf⟩
    rw [filter_eq_empty_iff.mpr (fun {x} _ => he x)]
    simp

theorem fold_error_count [Fintype K] :
    (univ.filter fun r : Fin 4 → K => ({S with point := r} : Step state).FoldError).card ≤
      15 * state.O.n * Fintype.card K ^ 3 := by
  classical
  by_cases hparent : ∃ fs, Nearby state.O.code state.O.table fs
  · rw [filter_eq_empty_iff.mpr (fun {_} _ h => h.1 hparent)]
    simp
  · simpa only [FoldError, hparent, not_false_eq_true, true_and] using
      SwitchProximity.sixteen_row_far_count state.O.code state.O.table hparent

end Step

/-- At the base the verifier checks the entire revealed message against its
oracle and checks every carried claim. The oracle may be obtained by encoding
the disclosure before the preceding stage draws its columns. -/
def baseAccepts (state : State K) (M : Message K state.O.code.k 16) : Prop :=
  (∀ i j, state.O.table i j =
    (LigeroInterpolation.interpolate state.O.nodes (fun q => M q i)).eval (state.O.code.D j)) ∧
    ∀ j, (state.claim j).Holds M

theorem valid_of_base (state : State K) (M : Message K state.O.code.k 16) (h : baseAccepts state M) :
    state.Valid := by
  let fs := fun i => LigeroInterpolation.interpolate state.O.nodes (fun q => M q i)
  have hf : Nearby state.O.code state.O.table fs := by
    constructor
    · intro i
      exact LigeroInterpolation.interpolate_degree state.O.code.k_pos state.O.distinct _
    · have he : columnErrors state.O.code state.O.table fs = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro j hj
        obtain ⟨i, hi⟩ := mem_columnErrors.mp hj
        exact hi (h.1 i j)
      simp [he]
  have heq : state.O.message fs = M := by
    funext q i
    exact LigeroInterpolation.interpolate_eval state.O.distinct _ q
  exact ⟨fs, hf, heq ▸ h.2⟩

inductive Chain : State K → Type where
  | disclose {state : State K} (M : Message K state.O.code.k 16) : Chain state
  | switch {state : State K} (S : Step state) (rest : Chain S.out) : Chain state

def Chain.accepts {state : State K} : Chain state → Prop
  | .disclose M => baseAccepts _ M
  | .switch _ rest => rest.accepts

def Chain.badEvent {state : State K} : Chain state → Prop
  | .disclose _ => False
  | .switch S rest => S.Bad ∨ rest.badEvent

/-- Extraction through any finite number of switches in the oracle model.
The initial message satisfies every original constraint whenever the chain
accepts and no enumerated challenge event occurs. -/
theorem Chain.extract {state : State K} (T : Chain state) (h : T.accepts) (hok : ¬T.badEvent) : state.Valid := by
  induction T with
  | disclose M => exact valid_of_base _ M h
  | switch S rest ih =>
    exact (S.backwards (ih h (fun he => hok (Or.inr he)))).resolve_right (fun he => hok (Or.inl he))

/-- The ordinary GH Berlekamp--Welch decoder on the first committed oracle.
The extraction argument uses its computed coefficients, independent of every
later prover message and challenge. -/
def Oracle.decodeMessage [DecidableEq K] (O : Oracle K) : Option (Message K O.code.k 16) :=
  (RSCode.decode O.code O.table).map
    (fun cs q i => BerlekampWelch.evalCoeffs (cs i) (O.nodes q))

/-- The computed message of a nearby table is the value of its unique row
polynomials on the message grid. -/
theorem Oracle.decodeMessage_of_nearby [DecidableEq K] (O : Oracle K) {fs}
    (hf : Nearby O.code O.table fs) : O.decodeMessage = some (O.message fs) := by
  have hco (i) : BerlekampWelch.ofCoeffs (fun q : Fin O.code.k => (fs i).coeff q) = fs i :=
    BerlekampWelch.ofCoeffs_coeff (hf.degree i)
  have hd : RSCode.decode O.code O.table = some (fun i (q : Fin O.code.k) => (fs i).coeff q) :=
    RSCode.decode_eq_some_iff.mpr (by simpa only [hco] using hf)
  simp only [Oracle.decodeMessage, hd, Option.map_some, Option.some.injEq]
  funext q i
  rw [← BerlekampWelch.eval_ofCoeffs, hco]
  rfl

/-- The straight-line candidate depends only on the initial committed table. -/
theorem State.decode_satisfies [DecidableEq K] {state : State K} (h : state.Valid) :
    ∃ M, state.O.decodeMessage = some M ∧ ∀ j, (state.claim j).Holds M := by
  obtain ⟨fs, hf, hall⟩ := h
  exact ⟨state.O.message fs, state.O.decodeMessage_of_nearby hf, hall⟩

theorem Chain.decode_satisfies [DecidableEq K] {state : State K} (T : Chain state)
    (h : T.accepts) (hok : ¬T.badEvent) : ∃ M, state.O.decodeMessage = some M ∧
      ∀ j, (state.claim j).Holds M :=
  State.decode_satisfies (T.extract h hok)

end GordieHowe.Folding.SwitchChain
