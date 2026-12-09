-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatSPIOP

@[expose] public section

/-!
# Transporting the flat verifier check to the full committed tables

The verifier's sparse tables are an implementation of authenticated leaf
reads. The ideal bad events are evaluated on the complete fixed round-0 and
round-10 commitments. This file identifies the deterministic checks under
replacement of unqueried columns; no probability claim is made for sparse
tables, whose defaults depend on the query challenges.
-/

namespace GordieHowe.Folding.SwitchFlatTransport

open GordieHowe.IOP GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchTerminal
open GordieHowe.Folding.SwitchFlatProtocol
open Polynomial RSCode SwitchLink ConstrainedSwitch

variable {K : Type} [Field K]
  (state : State K)
  (middle : Shape K state.O.code.k)
  (final : Shape K middle.code.k)

theorem sparse_query₀ (tr : (spec state middle final).Transcript (Fin.last 23)) :
    query₀ state middle final (sparseTranscript state middle final tr) =
      query₀ state middle final tr := by
  simp [query₀, SwitchFlatProtocol.read, sparseTranscript]
  rfl

theorem sparse_query₁ (tr : (spec state middle final).Transcript (Fin.last 23)) :
    query₁ state middle final (sparseTranscript state middle final tr) =
      query₁ state middle final tr := by
  simp [query₁, SwitchFlatProtocol.read, sparseTranscript]
  rfl

theorem sparse_other (tr : (spec state middle final).Transcript (Fin.last 23))
    (i : Fin 23) (h₀ : i ≠ 0) (h₁ : i ≠ 10) :
    SwitchFlatProtocol.read state middle final (sparseTranscript state middle final tr) i =
      SwitchFlatProtocol.read state middle final tr i := by
  change (sparseTranscript state middle final tr) i = tr i
  simp [sparseTranscript, h₀, h₁]

/-- Every carried query claim reads one authenticated parent column; the
endpoint claim reads none. -/
theorem childClaims_congr_query {N w m v : ℕ} (C : RSCode K N)
    (nodes : Fin C.k → K) (I : Placement C.k w m)
    (U V : Matrix K (2^v) N) (W : Message K C.k (2^v))
    (c : K) (msg : Fin v → K × K) (r : Fin v → K)
    (Q : Finset (Fin N))
    (hcol : ∀ j ∈ Q, ∀ i, U i j = V i j)
    (j : Option {j // j ∈ Q}) :
    childClaims C nodes I U W c msg r Q j =
      childClaims C nodes I V W c msg r Q j := by
  cases j with
  | none => rfl
  | some j =>
    have hword : (fun i => U i j.val) = (fun i => V i j.val) := by
      funext i
      exact hcol j.val j.property i
    have hrecv : received U r j.val = received V r j.val := by
      exact congrArg (fun word => PolyTest.Fold.mle word r) hword
    simp only [childClaims, hrecv]

theorem first_merged_eq (tr : (spec state middle final).Transcript (Fin.last 23)) :
    (firstStep state middle final (sparseTranscript state middle final tr)).merged =
      (firstStep state middle final tr).merged := by
  simp [firstStep, Step.merged, sparse_other]
  rfl

theorem first_roundMsg_eq (tr : (spec state middle final).Transcript (Fin.last 23)) :
    (firstStep state middle final (sparseTranscript state middle final tr)).roundMsg =
      (firstStep state middle final tr).roundMsg := by
  funext j
  fin_cases j <;> simp [firstStep, sparse_other]

theorem first_point_eq (tr : (spec state middle final).Transcript (Fin.last 23)) :
    (firstStep state middle final (sparseTranscript state middle final tr)).point =
      (firstStep state middle final tr).point := by
  funext j
  fin_cases j <;> simp [firstStep, sparse_other]

theorem first_queries_eq (tr : (spec state middle final).Transcript (Fin.last 23)) :
    (firstStep state middle final (sparseTranscript state middle final tr)).queries =
      (firstStep state middle final tr).queries := by
  rfl

/-- The first switch's query equations are identical on the sparse verifier
view and on the full round-0 commitment. -/
theorem first_queriesPass_iff (tr : (spec state middle final).Transcript (Fin.last 23))
    (r : Fin 4 → K) (p : K[X]) :
    queriesPass state.O.code
      (initialOracle state middle final (sparseTranscript state middle final tr)).table
      r p (query₀ state middle final tr).val ↔
    queriesPass state.O.code (initialOracle state middle final tr).table
      r p (query₀ state middle final tr).val := by
  have hrecv (j : Fin state.O.n) (hj : j ∈ (query₀ state middle final tr).val) :
      received (initialOracle state middle final (sparseTranscript state middle final tr)).table
        r j = received (initialOracle state middle final tr).table r j := by
    have hcol := sparse_parent₀_on_query state middle final tr j hj
    exact congrArg (fun word => PolyTest.Fold.mle word r) (by
      funext i
      exact congrFun hcol i)
  constructor <;> intro h j hj
  · exact (hrecv j hj).symm.trans (h j hj)
  · exact (hrecv j hj).trans (h j hj)

/-- The second switch's query equations are identical on the sparse verifier
view and on the full, already fixed round-10 commitment. -/
theorem second_queriesPass_iff (tr : (spec state middle final).Transcript (Fin.last 23))
    (r : Fin 4 → K) (p : K[X]) :
    queriesPass middle.code
      (middleOracle state middle final (sparseTranscript state middle final tr)).table
      r p (query₁ state middle final tr).val ↔
    queriesPass middle.code (middleOracle state middle final tr).table
      r p (query₁ state middle final tr).val := by
  have hrecv (j : Fin middle.n) (hj : j ∈ (query₁ state middle final tr).val) :
      received (middleOracle state middle final (sparseTranscript state middle final tr)).table
        r j = received (middleOracle state middle final tr).table r j := by
    have hcol := sparse_parent₁_on_query state middle final tr j hj
    exact congrArg (fun word => PolyTest.Fold.mle word r) (by
      funext i
      exact congrFun hcol i)
  constructor <;> intro h j hj
  · exact (hrecv j hj).symm.trans (h j hj)
  · exact (hrecv j hj).trans (h j hj)

theorem first_carry_eq (tr : (spec state middle final).Transcript (Fin.last 23))
    (j : Option {a // a ∈ (query₀ state middle final tr).val}) :
    (firstStep state middle final (sparseTranscript state middle final tr)).carry j =
      (firstStep state middle final tr).carry j := by
  have hcol : ∀ a ∈ (query₀ state middle final tr).val, ∀ i,
      (initialOracle state middle final (sparseTranscript state middle final tr)).table i a =
        (initialOracle state middle final tr).table i a := by
    intro a ha i
    exact congrFun (sparse_parent₀_on_query state middle final tr a ha) i
  cases j with
  | none =>
    simp [Step.carry, SwitchLink.childClaims, Step.merged, firstStep, initialOracle,
      sparse_other, sparse_query₀]
    rfl
  | some j =>
    have hrecv : received
        (initialOracle state middle final (sparseTranscript state middle final tr)).table
        (firstStep state middle final tr).point j.val =
      received (initialOracle state middle final tr).table
        (firstStep state middle final tr).point j.val := by
      exact congrArg (fun word => PolyTest.Fold.mle word _)
        (by funext i; exact hcol j.val j.property i)
    simp [Step.carry, SwitchLink.childClaims, firstStep, initialOracle,
      sparse_other, sparse_query₀]
    congr 1

theorem first_out_claim_eq (tr : (spec state middle final).Transcript (Fin.last 23))
    (j : Fin ((firstStep state middle final tr).out.num)) :
    (firstStep state middle final (sparseTranscript state middle final tr)).out.claim
        j =
      (firstStep state middle final tr).out.claim j := by
  cases j using Fin.cases with
  | zero =>
    convert first_carry_eq state middle final tr none using 1; rfl
  | succ j =>
    convert first_carry_eq state middle final tr
      (some ((firstStep state middle final tr).queries.orderIsoOfFin rfl j)) using 1; rfl

theorem second_merged_eq (tr : (spec state middle final).Transcript (Fin.last 23)) :
    (secondStep state middle final (sparseTranscript state middle final tr)).merged =
      (secondStep state middle final tr).merged := by
  unfold Step.merged
  congr 1
  · funext j
    exact first_out_claim_eq state middle final tr j

theorem second_roundMsg_eq (tr : (spec state middle final).Transcript (Fin.last 23)) :
    (secondStep state middle final (sparseTranscript state middle final tr)).roundMsg =
      (secondStep state middle final tr).roundMsg := by
  funext j
  fin_cases j <;> simp [secondStep, sparse_other]

theorem second_point_eq (tr : (spec state middle final).Transcript (Fin.last 23)) :
    (secondStep state middle final (sparseTranscript state middle final tr)).point =
      (secondStep state middle final tr).point := by
  funext j
  fin_cases j <;> simp [secondStep, sparse_other]

theorem second_queries_eq (tr : (spec state middle final).Transcript (Fin.last 23)) :
    (secondStep state middle final (sparseTranscript state middle final tr)).queries =
      (secondStep state middle final tr).queries := by
  rfl

theorem second_carry_eq (tr : (spec state middle final).Transcript (Fin.last 23))
    (j : Option {a // a ∈ (query₁ state middle final tr).val}) :
    (secondStep state middle final (sparseTranscript state middle final tr)).carry j =
      (secondStep state middle final tr).carry j := by
  have hcol : ∀ a ∈ (query₁ state middle final tr).val, ∀ i,
      (middleOracle state middle final (sparseTranscript state middle final tr)).table i a =
        (middleOracle state middle final tr).table i a := by
    intro a ha i
    exact congrFun (sparse_parent₁_on_query state middle final tr a ha) i
  unfold Step.carry
  rw [second_merged_eq state middle final tr,
    second_roundMsg_eq state middle final tr,
    second_point_eq state middle final tr]
  exact childClaims_congr_query middle.code middle.nodes final.place
    (middleOracle state middle final (sparseTranscript state middle final tr)).table
    (middleOracle state middle final tr).table
    (secondStep state middle final tr).merged.weights
    (secondStep state middle final tr).merged.target
    (secondStep state middle final tr).roundMsg
    (secondStep state middle final tr).point
    (query₁ state middle final tr).val hcol j

theorem second_out_claim_eq (tr : (spec state middle final).Transcript (Fin.last 23))
    (j : Fin ((secondStep state middle final tr).out.num)) :
    (secondStep state middle final (sparseTranscript state middle final tr)).out.claim j =
      (secondStep state middle final tr).out.claim j := by
  cases j using Fin.cases with
  | zero =>
    convert second_carry_eq state middle final tr none using 1; rfl
  | succ j =>
    convert second_carry_eq state middle final tr
      (some ((secondStep state middle final tr).queries.orderIsoOfFin rfl j)) using 1; rfl

/-- Acceptance transports from the opened-leaf verifier view to the full
round-0 and round-10 commitments. Both bad-event predicates below are
evaluated on those full committed tables. -/
theorem accepted_full_extraction
    (tr : (spec state middle final).Transcript (Fin.last 23))
    (h : terminalCheck state middle final tr) :
    ({ state with O := initialOracle state middle final tr }).Valid ∨
      (firstStep state middle final tr).Bad ∨
      (secondStep state middle final tr).Bad := by
  let S₀ := firstStep state middle final tr
  let S₁ := secondStep state middle final tr
  let M := read state middle final tr 21
  have hfinal : S₁.out.Valid := by
    apply valid_of_base S₁.out M
    constructor
    · intro i j
      rfl
    · intro j
      rw [← second_out_claim_eq state middle final tr j]
      exact h j
  rcases S₁.backwards hfinal with hmiddle | hbad₁
  · rcases S₀.backwards hmiddle with hparent | hbad₀
    · exact Or.inl hparent
    · exact Or.inr (Or.inl hbad₀)
  · exact Or.inr (Or.inr hbad₁)

/-- Satisfaction of the entire first-stage output claim set is invariant
under sparse query reads, although validity and proximity still refer to
the full committed middle table. -/
theorem first_out_holds_iff (tr : (spec state middle final).Transcript (Fin.last 23))
    (M : Message K middle.code.k 16) :
    (∀ j, ((firstStep state middle final (sparseTranscript state middle final tr)).out.claim j).Holds M) ↔
      (∀ j, ((firstStep state middle final tr).out.claim j).Holds M) := by
  let Ss := firstStep state middle final (sparseTranscript state middle final tr)
  let Sf := firstStep state middle final tr
  constructor
  · intro h
    have hs := (Ss.out_claims M).mp h
    apply (Sf.out_claims M).mpr
    intro j
    rw [← first_carry_eq state middle final tr j]
    exact hs j
  · intro h
    have hs := (Sf.out_claims M).mp h
    apply (Ss.out_claims M).mpr
    intro j
    rw [first_carry_eq state middle final tr j]
    exact hs j

end GordieHowe.Folding.SwitchFlatTransport
