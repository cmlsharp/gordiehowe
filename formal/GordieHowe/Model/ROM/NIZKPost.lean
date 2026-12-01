-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.ROM.SaltedZKLastProofQuery
public import GordieHowe.Model.Quantum.Interactive.PreReprog

@[expose] public section

/-!
# Zero knowledge under post-processing of the proofs

A prover and a simulator whose proofs are post-processed by an oracle program `f` of at most `q`
queries: the prover runs `f` against the oracle on its proof, the simulator against the oracle in
force after its assignments (`ProverFn.post`, `SimulatorFn.post`). Everlasting zero knowledge
with error `ε` gives it for the post-processed pair at error `ε (t + Q q) Q`
(`EverlastingZeroKnowledge.post`).

**The reduction** (`postRed`). An adversary `A'` of the post-processed pair becomes an adversary
of the original pair: it runs `A'`, and after each of the first `Q` proof responses that carry a
proof it makes the `q` padded queries of `f` on that proof (`OracleProg.paddedTrace`) against the
oracle in force, reads `f`'s result from their answers (`OracleProg.runOn`) and hands it to `A'`.
After `A'`'s steps it queries a fixed point. Against a responder `R` its run follows the run of
`A'` against `R` post-processed (`postResponder`): `postRed_accepts`. Before each proof query it
has made the queries of `A'` before the corresponding one and at most `Q q` queries of `f`
(`postRed_requestBudget`). Against the real and the simulated environments the post-processed
responders are the environments of the post-processed prover and simulator.
-/

open Finset
open scoped BigOperators ENNReal

namespace GordieHowe.ROM.NIZK

open GordieHowe.Quantum GordieHowe.QROM

variable {X Y Stmt Wit Proof Proof' Coins SimCoins : Type}

/-- **A prover with post-processed proofs**: the proof, then `f` on it against the oracle. -/
def _root_.GordieHowe.NARG.ProverFn.post (P : NARG.ProverFn X Y Stmt Wit Proof Coins)
    (f : Stmt → Proof → OracleProg X Y Proof') : NARG.ProverFn X Y Stmt Wit Proof' Coins where
  prove H x w c := (f x (P.prove H x w c)).run H

/-- **A simulator with post-processed proofs**: the simulated proof, then `f` on it against the
oracle in force after the simulator's assignments; the assignments are kept.

Running time: one run of `S`, then one run of `f` on the statement and the simulated proof, its
queries answered by the oracle `H` reprogrammed at `S`'s assignments; the oracle points read are
`S`'s and `f`'s, the assignment list and the coins are `S`'s; polynomial when `S` and `f` are.
This running time is argued here, not proved in Lean. -/
def _root_.GordieHowe.NARG.SimulatorFn.post [DecidableEq X]
    (S : NARG.SimulatorFn X Y Stmt Proof SimCoins)
    (f : Stmt → Proof → OracleProg X Y Proof') : NARG.SimulatorFn X Y Stmt Proof' SimCoins where
  run H x c :=
    ⟨(f x (S.run H x c).proof).run (H.reprogram (S.run H x c).assignments),
      (S.run H x c).assignments⟩
  coins_nonempty := S.coins_nonempty

/-! ### Programs followed by an oracle program -/

/-- **A prover program followed by `f`**: the proof, then `f` on it, at `P.q + q` queries. -/
def _root_.GordieHowe.NARG.Prover.post (P : NARG.Prover X Y Stmt Wit Proof Coins)
    (f : Stmt → Proof → OracleProg X Y Proof') {q : ℕ} (hf : ∀ x π, (f x π).QueriesLE q) :
    NARG.Prover X Y Stmt Wit Proof' Coins where
  prog x w c := (P.prog x w c).bind (f x)
  q := P.q + q
  prog_queries x w c h := by
    rw [OracleProg.trace_bind, List.length_append]
    exact Nat.add_le_add (P.prog_queries x w c h) (hf x _ h)

theorem _root_.GordieHowe.NARG.Prover.toFn_post (P : NARG.Prover X Y Stmt Wit Proof Coins)
    (f : Stmt → Proof → OracleProg X Y Proof') {q : ℕ} (hf : ∀ x π, (f x π).QueriesLE q) :
    (P.post f hf).toFn = P.toFn.post f := by
  unfold NARG.Prover.toFn NARG.ProverFn.post NARG.Prover.post
  congr 1
  funext H x w c
  exact OracleProg.run_bind _ _ _

theorem _root_.GordieHowe.NARG.Prover.post_comap {Stmt' Wit' : Type}
    (P : NARG.Prover X Y Stmt Wit Proof Coins) (f : Stmt → Proof → OracleProg X Y Proof') {q : ℕ}
    (hf : ∀ x π, (f x π).QueriesLE q) (fx : Stmt' → Stmt) (fw : Wit' → Wit) :
    (P.post f hf).comap fx fw = (P.comap fx fw).post (fun x => f (fx x)) (fun x => hf (fx x)) :=
  rfl

/-- **A simulator program followed by `f`**: the simulated proof, then `f` on it against the
oracle in force after the simulator's assignments (`OracleProg.withAssign`), the assignments
kept, at `S.q + q` queries.

Running time: the program of `S`, then the program `f` on the statement and the simulated proof,
its queries at points of `S`'s assignment list answered from that list and the others (at most
`q`) asked of the oracle; at most `S.q + q` oracle queries, the assignment list and the coins
`S`'s; polynomial when `S` and `f` are. This running time is argued here, not proved in Lean. -/
def _root_.GordieHowe.NARG.Simulator.post [DecidableEq X]
    (S : NARG.Simulator X Y Stmt Proof SimCoins) (f : Stmt → Proof → OracleProg X Y Proof')
    {q : ℕ} (hf : ∀ x π, (f x π).QueriesLE q) : NARG.Simulator X Y Stmt Proof' SimCoins where
  prog x c := (S.prog x c).bind fun r =>
    ((f x r.proof).withAssign r.assignments).mapOutput fun π' => ⟨π', r.assignments⟩
  coins_nonempty := S.coins_nonempty
  q := S.q + q
  prog_queries x c h := by
    rw [OracleProg.trace_bind, List.length_append, OracleProg.trace_mapOutput]
    exact Nat.add_le_add (S.prog_queries x c h)
      ((OracleProg.length_trace_withAssign_le _ _ _).trans (hf x _ _))

theorem _root_.GordieHowe.NARG.Simulator.toFn_post [DecidableEq X]
    (S : NARG.Simulator X Y Stmt Proof SimCoins) (f : Stmt → Proof → OracleProg X Y Proof')
    {q : ℕ} (hf : ∀ x π, (f x π).QueriesLE q) : (S.post f hf).toFn = S.toFn.post f := by
  unfold NARG.Simulator.toFn NARG.SimulatorFn.post NARG.Simulator.post
  congr 1
  funext H x c
  rw [OracleProg.run_bind, OracleProg.run_mapOutput, OracleProg.run_withAssign]

theorem _root_.GordieHowe.NARG.Simulator.post_comap [DecidableEq X] {Stmt' : Type}
    (S : NARG.Simulator X Y Stmt Proof SimCoins) (f : Stmt → Proof → OracleProg X Y Proof')
    {q : ℕ} (hf : ∀ x π, (f x π).QueriesLE q) (fx : Stmt' → Stmt) :
    (S.post f hf).comap fx = (S.comap fx).post (fun x => f (fx x)) (fun x => hf (fx x)) :=
  rfl

section Reduction

variable (Q q : ℕ) (f : Stmt → Proof → OracleProg X Y Proof')

/-- **The responder `R` post-processed**: the first `Q` responses carrying a proof are replaced by
`f` on the proof against the oracle after the response; later ones by `none`. -/
def postResponder (R : Responder X Y Stmt Wit Proof) : Responder X Y Stmt Wit Proof' :=
  fun i req O => ⟨if i < Q then (R i req O).response.map fun π =>
      (f req.stmt π).run (R i req O).state else none, (R i req O).state⟩

variable {m' : ℕ} (A' : IAlg X Y Stmt Wit Proof' m')

/-- **The state the reduction reads from its replies**: the replies of `A'`, the post-processing
in progress (statement, proof and the answers so far), the number of proof queries of `A'`, the
queries of `f` made and the padding queries made. -/
structure PostState (X Y Stmt Proof Proof' : Type) where
  /-- The replies of `A'`. -/
  hA : List (Reply Y Proof')
  /-- The post-processing in progress. -/
  blk : Option (Stmt × Proof × List Y)
  /-- The proof queries of `A'`. -/
  nr : ℕ
  /-- The queries of `f` made. -/
  fs : ℕ
  /-- The padding queries made. -/
  pd : ℕ

/-- **One reply read by the reduction** (module docstring). -/
def postFeed (s : PostState X Y Stmt Proof Proof') (r : Reply Y Proof) :
    PostState X Y Stmt Proof Proof' :=
  match s.blk, r with
  | some (x, π, ans), .answer y =>
    if ans.length + 1 = q then
      ⟨s.hA ++ [.response ((f x π).runOn (ans ++ [y]))], none, s.nr, s.fs + 1, s.pd⟩
    else ⟨s.hA, some (x, π, ans ++ [y]), s.nr, s.fs + 1, s.pd⟩
  | some _, .response _ => s
  | none, r =>
    if s.hA.length < m' then
      match A'.next s.hA, r with
      | .query _, .answer y => ⟨s.hA ++ [.answer y], none, s.nr, s.fs, s.pd⟩
      | .request req, .response o =>
        if s.nr < Q ∧ 0 < q ∧ o.isSome then
          ⟨s.hA, o.map fun π => (req.stmt, π, []), s.nr + 1, s.fs, s.pd⟩
        else
          ⟨s.hA ++ [.response (if s.nr < Q then o.bind fun π => (f req.stmt π).runOn [] else none)],
            none, s.nr + 1, s.fs, s.pd⟩
      | _, _ => s
    else
      match r with
      | .answer _ => ⟨s.hA, none, s.nr, s.fs, s.pd + 1⟩
      | .response _ => s

/-- **The state the reduction reads from its replies.** -/
def postInterp (hist : List (Reply Y Proof)) : PostState X Y Stmt Proof Proof' :=
  hist.foldl (postFeed Q q f A') ⟨[], none, 0, 0, 0⟩

/-- **The reduction** (module docstring), with `m' + Q q` steps.

Running time: the number of steps `m' + Q q` is the type's. Each `next` evaluates `postInterp` on
the history three times (the `match`, the length test and the argument of `A'.next`, as written)
and `post` once; each evaluation folds `postFeed` over the at most `m' + Q q` replies, and one
`postFeed` makes at most one choice of `A'` (`A'.next`) and one run of `f` on its answers
(`OracleProg.runOn`). Beyond that, a step makes one choice of `A'` or one query choice of `f`
(`(f x π).next`), and `post` one run of `A'.post`. That is `O(m' + Q q)` choices of `A'` and runs
of `f` per step, polynomial when `A'` and `f` are.
The local computation is argued here, not proved in Lean. -/
def postRed [Inhabited X] : IAlg X Y Stmt Wit Proof (m' + Q * q) where
  next hist :=
    match (postInterp Q q f A' hist).blk with
    | some (x, π, ans) => .query ((f x π).next default ans)
    | none =>
      if (postInterp Q q f A' hist).hA.length < m' then
        match A'.next (postInterp Q q f A' hist).hA with
        | .query x => .query x
        | .request req => .request req
      else .query default
  post O hist := A'.post O (postInterp Q q f A' hist).hA

end Reduction

section Run

variable {Q q : ℕ} {f : Stmt → Proof → OracleProg X Y Proof'} {m' : ℕ}
  {A' : IAlg X Y Stmt Wit Proof' m'}

theorem postInterp_nil : postInterp Q q f A' [] = ⟨[], none, 0, 0, 0⟩ := rfl

theorem postInterp_snoc (hist : List (Reply Y Proof)) (r : Reply Y Proof) :
    postInterp Q q f A' (hist ++ [r]) = postFeed Q q f A' (postInterp Q q f A' hist) r := by
  simp only [postInterp, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem postFeed_close {s : PostState X Y Stmt Proof Proof'} {x : Stmt} {π : Proof}
    {ans : List Y} (h : s.blk = some (x, π, ans)) (hq : ans.length + 1 = q) (y : Y) :
    postFeed Q q f A' s (.answer y) =
      ⟨s.hA ++ [.response ((f x π).runOn (ans ++ [y]))], none, s.nr, s.fs + 1, s.pd⟩ := by
  simp only [postFeed, h, hq, ↓reduceIte]

theorem postFeed_cont {s : PostState X Y Stmt Proof Proof'} {x : Stmt} {π : Proof}
    {ans : List Y} (h : s.blk = some (x, π, ans)) (hq : ans.length + 1 ≠ q) (y : Y) :
    postFeed Q q f A' s (.answer y) = ⟨s.hA, some (x, π, ans ++ [y]), s.nr, s.fs + 1, s.pd⟩ := by
  simp only [postFeed, h, hq, ↓reduceIte]

theorem postFeed_query {s : PostState X Y Stmt Proof Proof'} (h : s.blk = none)
    (hl : s.hA.length < m') {x : X} (hx : A'.next s.hA = .query x) (y : Y) :
    postFeed Q q f A' s (.answer y) = ⟨s.hA ++ [.answer y], none, s.nr, s.fs, s.pd⟩ := by
  simp only [postFeed, h, hl, ↓reduceIte, hx]

theorem postFeed_open {s : PostState X Y Stmt Proof Proof'} (h : s.blk = none)
    (hl : s.hA.length < m') {req : ProofQuery Stmt Wit} (hx : A'.next s.hA = .request req)
    {π : Proof} (hc : s.nr < Q ∧ 0 < q) :
    postFeed Q q f A' s (.response (some π)) =
      ⟨s.hA, some (req.stmt, π, []), s.nr + 1, s.fs, s.pd⟩ := by
  simp [postFeed, h, hl, hx, hc]

theorem postFeed_response {s : PostState X Y Stmt Proof Proof'} (h : s.blk = none)
    (hl : s.hA.length < m') {req : ProofQuery Stmt Wit} (hx : A'.next s.hA = .request req)
    {o : Option Proof} (hc : ¬ (s.nr < Q ∧ 0 < q ∧ o.isSome)) :
    postFeed Q q f A' s (.response o) =
      ⟨s.hA ++ [.response (if s.nr < Q then o.bind fun π => (f req.stmt π).runOn [] else none)],
        none, s.nr + 1, s.fs, s.pd⟩ := by
  simp only [postFeed, h, hl, ↓reduceIte, hx, hc]

theorem postFeed_pad {s : PostState X Y Stmt Proof Proof'} (h : s.blk = none)
    (hl : ¬ s.hA.length < m') (y : Y) :
    postFeed Q q f A' s (.answer y) = ⟨s.hA, none, s.nr, s.fs, s.pd + 1⟩ := by
  simp only [postFeed, h, hl, ↓reduceIte]

variable [Inhabited X]

theorem postRed_next_some {hist : List (Reply Y Proof)} {x : Stmt} {π : Proof} {ans : List Y}
    (h : (postInterp Q q f A' hist).blk = some (x, π, ans)) :
    (postRed Q q f A').next hist = .query ((f x π).next default ans) := by
  simp only [postRed, h]

theorem postRed_next_query {hist : List (Reply Y Proof)}
    (h : (postInterp Q q f A' hist).blk = none) (hl : (postInterp Q q f A' hist).hA.length < m')
    {x : X} (hx : A'.next (postInterp Q q f A' hist).hA = .query x) :
    (postRed Q q f A').next hist = .query x := by
  simp only [postRed, h, hl, ↓reduceIte, hx]

theorem postRed_next_request {hist : List (Reply Y Proof)}
    (h : (postInterp Q q f A' hist).blk = none) (hl : (postInterp Q q f A' hist).hA.length < m')
    {req : ProofQuery Stmt Wit} (hx : A'.next (postInterp Q q f A' hist).hA = .request req) :
    (postRed Q q f A').next hist = .request req := by
  simp only [postRed, h, hl, ↓reduceIte, hx]

theorem postRed_next_pad {hist : List (Reply Y Proof)}
    (h : (postInterp Q q f A' hist).blk = none)
    (hl : ¬ (postInterp Q q f A' hist).hA.length < m') :
    (postRed Q q f A').next hist = .query default := by
  simp only [postRed, h, hl, ↓reduceIte]

end Run

section Invariant

theorem IAlg.length_run_hist {m : ℕ} (A : IAlg X Y Stmt Wit Proof m)
    (R : Responder X Y Stmt Wit Proof) (O : X → Y) : ∀ k, (A.run R O k).hist.length = k
  | 0 => rfl
  | k + 1 => by
    rw [IAlg.run_succ]
    unfold IAlg.step
    split <;> simp [IAlg.length_run_hist A R O k]

variable {Q q : ℕ} {f : Stmt → Proof → OracleProg X Y Proof'} {m' : ℕ}
  {A' : IAlg X Y Stmt Wit Proof' m'} (R : Responder X Y Stmt Wit Proof) (O : X → Y)
  [Inhabited X]

/-- The cost still to come of the post-processing in progress. -/
def PostState.cost (q : ℕ) (s : PostState X Y Stmt Proof Proof') : ℕ :=
  match s.blk with
  | some (_, _, ans) => q - ans.length
  | none => 0

/-- **The invariant of the reduction's run** against `R` from `O` (module docstring). -/
structure PostInv (st : GameState X Y Proof) (s : PostState X Y Stmt Proof Proof') : Prop where
  hist : s.hA = (A'.run (postResponder Q f R) O s.hA.length).hist
  len : s.hA.length ≤ m'
  idle : s.blk = none → st.oracle = (A'.run (postResponder Q f R) O s.hA.length).oracle ∧
    st.nreq = s.nr ∧ (A'.run (postResponder Q f R) O s.hA.length).nreq = s.nr
  busy : ∀ x π ans, s.blk = some (x, π, ans) → ∃ req, A'.next s.hA = .request req ∧
    x = req.stmt ∧ s.hA.length < m' ∧
    (A'.run (postResponder Q f R) O s.hA.length).nreq < Q ∧
    s.nr = (A'.run (postResponder Q f R) O s.hA.length).nreq + 1 ∧ st.nreq = s.nr ∧
    (R (A'.run (postResponder Q f R) O s.hA.length).nreq req
      (A'.run (postResponder Q f R) O s.hA.length).oracle).response = some π ∧
    st.oracle = (R (A'.run (postResponder Q f R) O s.hA.length).nreq req
      (A'.run (postResponder Q f R) O s.hA.length).oracle).state ∧
    ans.length < q ∧
    ans = (List.range ans.length).map (st.oracle ∘ (f x π).paddedTrace st.oracle default)
  pad : s.pd ≠ 0 → s.hA.length = m'
  cost : s.fs + s.cost q ≤ q * min s.nr Q

/-- **The run of the reduction** keeps the invariant; its steps are those of `A'`, the queries
of `f` and the padding, with one more step while a post-processing is in progress; its queries
are those of `A'`, of `f` and the padding. -/
theorem postInv_run (hf : ∀ x π, (f x π).QueriesLE q) : ∀ k,
    PostInv (Q := Q) (q := q) (f := f) (A' := A') R O ((postRed Q q f A').run R O k)
      (postInterp Q q f A' ((postRed Q q f A').run R O k).hist) ∧
    k = (postInterp Q q f A' ((postRed Q q f A').run R O k).hist).hA.length +
      (postInterp Q q f A' ((postRed Q q f A').run R O k).hist).fs +
      (postInterp Q q f A' ((postRed Q q f A').run R O k).hist).pd +
      (if (postInterp Q q f A' ((postRed Q q f A').run R O k).hist).blk.isSome then 1 else 0) ∧
    (postRed Q q f A').queriesBefore R O k =
      A'.queriesBefore (postResponder Q f R) O
        (postInterp Q q f A' ((postRed Q q f A').run R O k).hist).hA.length +
      (postInterp Q q f A' ((postRed Q q f A').run R O k).hist).fs +
      (postInterp Q q f A' ((postRed Q q f A').run R O k).hist).pd
  | 0 => by
    have h0 : (postRed Q q f A').run R O 0 = ⟨[], O, 0⟩ := rfl
    rw [h0, postInterp_nil]
    refine ⟨⟨rfl, Nat.zero_le _, fun _ => ⟨rfl, rfl, rfl⟩, fun _ _ _ h => (by cases h),
      fun h => absurd rfl h, ?_⟩, rfl, ?_⟩
    · simp [PostState.cost]
    · simp [IAlg.queriesBefore]
  | k + 1 => by
    obtain ⟨inv, hk, hqb⟩ := postInv_run hf k
    set A := postRed Q q f A'
    set st := A.run R O k with hst
    set s := postInterp Q q f A' st.hist with hs
    have hpd0 : s.hA.length < m' → s.pd = 0 := fun hl => by
      by_contra h; exact absurd (inv.pad h) (Nat.ne_of_lt hl)
    rcases hb : s.blk with _ | ⟨x, π, ans⟩
    · obtain ⟨ho, hnr, hnr'⟩ := inv.idle hb
      have hcost : s.fs ≤ q * min s.nr Q := by
        have := inv.cost; simp only [PostState.cost, hb, add_zero] at this; exact this
      simp only [hb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero] at hk
      by_cases hl : s.hA.length < m'
      · have hpd := hpd0 hl
        cases hx : A'.next s.hA with
        | query x =>
          have hnext : A.next st.hist = .query x := postRed_next_query hb hl hx
          have hrun : A.run R O (k + 1) = ⟨st.hist ++ [.answer (st.oracle x)], st.oracle,
              st.nreq⟩ := by rw [IAlg.run_succ, IAlg.step_of_query hnext]
          have hfeed : postInterp Q q f A' (A.run R O (k + 1)).hist =
              ⟨s.hA ++ [.answer (st.oracle x)], none, s.nr, s.fs, s.pd⟩ := by
            rw [hrun, postInterp_snoc, postFeed_query hb hl hx]
          have hx' : A'.next (A'.run (postResponder Q f R) O s.hA.length).hist = .query x := by
            rw [← inv.hist]; exact hx
          have hrun' : A'.run (postResponder Q f R) O (s.hA.length + 1) =
              ⟨(A'.run (postResponder Q f R) O s.hA.length).hist ++
                [.answer ((A'.run (postResponder Q f R) O s.hA.length).oracle x)],
                (A'.run (postResponder Q f R) O s.hA.length).oracle,
                (A'.run (postResponder Q f R) O s.hA.length).nreq⟩ := by
            rw [IAlg.run_succ, IAlg.step_of_query hx']
          rw [hfeed]
          refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
            simp only [List.length_append, List.length_singleton]
          · rw [hrun', ← inv.hist, ho]
          · omega
          · intro _
            rw [hrun, hrun']
            exact ⟨ho, hnr, hnr'⟩
          · intro _ _ _ h; cases h
          · intro h; exact absurd hpd h
          · simpa [PostState.cost] using hcost
          · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero]
            omega
          · rw [IAlg.queriesBefore_succ, hqb, IAlg.queriesBefore_succ, hnext, hx']
            simp only [Action.IsQuery, ↓reduceIte]
            omega
        | request req =>
          have hnext : A.next st.hist = .request req := postRed_next_request hb hl hx
          set o := (R st.nreq req st.oracle).response with ho_def
          have hrun : A.run R O (k + 1) = ⟨st.hist ++ [.response o],
              (R st.nreq req st.oracle).state, st.nreq + 1⟩ := by
            rw [IAlg.run_succ, IAlg.step_of_request hnext]
          have hx' : A'.next (A'.run (postResponder Q f R) O s.hA.length).hist =
              .request req := by rw [← inv.hist]; exact hx
          have hstn : (A'.run (postResponder Q f R) O s.hA.length).nreq = st.nreq := by
            rw [hnr', hnr]
          have hsto : (A'.run (postResponder Q f R) O s.hA.length).oracle = st.oracle := ho.symm
          by_cases hc : s.nr < Q ∧ 0 < q ∧ o.isSome
          · obtain ⟨π, hπ⟩ := Option.isSome_iff_exists.1 hc.2.2
            have hfeed : postInterp Q q f A' (A.run R O (k + 1)).hist =
                ⟨s.hA, some (req.stmt, π, []), s.nr + 1, s.fs, s.pd⟩ := by
              rw [hrun, postInterp_snoc, hπ, postFeed_open hb hl hx ⟨hc.1, hc.2.1⟩]
            rw [hfeed]
            refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> try dsimp only
            · exact inv.hist
            · exact inv.len
            · intro h; cases h
            · intro x' π' ans' h
              obtain ⟨rfl, rfl, rfl⟩ : req.stmt = x' ∧ π = π' ∧ ([] : List Y) = ans' := by
                simpa using h
              refine ⟨req, hx, rfl, hl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
              · rw [hnr']; exact hc.1
              · rw [hnr']
              · rw [hrun, hnr]
              · rw [hstn, hsto]; exact hπ
              · rw [hrun, hstn, hsto]
              · simpa using hc.2.1
              · simp
            · intro h; exact absurd hpd h
            · simp only [PostState.cost, List.length_nil, Nat.sub_zero]
              have : min (s.nr + 1) Q = min s.nr Q + 1 := by omega
              rw [this, Nat.mul_add, Nat.mul_one]
              omega
            · simp only [Option.isSome_some, ↓reduceIte]
              omega
            · rw [IAlg.queriesBefore_succ, hqb, hnext]
              simp only [Action.IsQuery, ↓reduceIte, add_zero]
          · have hfeed : postInterp Q q f A' (A.run R O (k + 1)).hist =
                ⟨s.hA ++ [.response (if s.nr < Q then o.bind fun π => (f req.stmt π).runOn []
                  else none)], none, s.nr + 1, s.fs, s.pd⟩ := by
              rw [hrun, postInterp_snoc, postFeed_response hb hl hx hc]
            have hrun' : A'.run (postResponder Q f R) O (s.hA.length + 1) =
                ⟨(A'.run (postResponder Q f R) O s.hA.length).hist ++
                  [.response (postResponder Q f R (A'.run (postResponder Q f R) O s.hA.length).nreq
                    req (A'.run (postResponder Q f R) O s.hA.length).oracle).response],
                  (postResponder Q f R (A'.run (postResponder Q f R) O s.hA.length).nreq req
                    (A'.run (postResponder Q f R) O s.hA.length).oracle).state,
                  (A'.run (postResponder Q f R) O s.hA.length).nreq + 1⟩ := by
              rw [IAlg.run_succ, IAlg.step_of_request hx']
            have hresp : (if s.nr < Q then o.bind fun π => (f req.stmt π).runOn [] else none) =
                (postResponder Q f R (A'.run (postResponder Q f R) O s.hA.length).nreq req
                  (A'.run (postResponder Q f R) O s.hA.length).oracle).response := by
              simp only [postResponder, hstn, hsto]
              rw [← ho_def]
              by_cases hQ : s.nr < Q
              · have hQ' : st.nreq < Q := hnr ▸ hQ
                simp only [hQ, hQ', ↓reduceIte]
                cases ho' : o with
                | none => rfl
                | some π =>
                  have hq0 : q = 0 := by
                    by_contra h0
                    exact hc ⟨hQ, Nat.pos_of_ne_zero h0, by rw [ho']; rfl⟩
                  subst hq0
                  have := OracleProg.runOn_paddedTrace (R st.nreq req st.oracle).state default
                    (f req.stmt π) 0 (hf req.stmt π _)
                  simpa using this
              · have hQ' : ¬ st.nreq < Q := hnr ▸ hQ
                simp only [hQ, hQ', ↓reduceIte]
            rw [hfeed]
            refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
              simp only [List.length_append, List.length_singleton]
            · rw [hrun', ← inv.hist, hresp]
            · omega
            · intro _
              rw [hrun, hrun']
              refine ⟨?_, by rw [hnr], by rw [hnr']⟩
              simp only [postResponder, hstn, hsto]
            · intro _ _ _ h; cases h
            · intro h; exact absurd hpd h
            · simp only [PostState.cost, add_zero]
              exact hcost.trans (Nat.mul_le_mul_left _ (by omega))
            · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero]
              omega
            · rw [IAlg.queriesBefore_succ, hqb, IAlg.queriesBefore_succ, hnext, hx']
              simp only [Action.IsQuery, ↓reduceIte, add_zero]
      · have hnext : A.next st.hist = .query default := postRed_next_pad hb hl
        have hrun : A.run R O (k + 1) = ⟨st.hist ++ [.answer (st.oracle default)], st.oracle,
            st.nreq⟩ := by rw [IAlg.run_succ, IAlg.step_of_query hnext]
        have hfeed : postInterp Q q f A' (A.run R O (k + 1)).hist =
            ⟨s.hA, none, s.nr, s.fs, s.pd + 1⟩ := by
          rw [hrun, postInterp_snoc, postFeed_pad hb hl]
        rw [hfeed]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> try dsimp only
        · exact inv.hist
        · exact inv.len
        · intro _; rw [hrun]; exact ⟨ho, hnr, hnr'⟩
        · intro _ _ _ h; cases h
        · intro _; exact le_antisymm inv.len (not_lt.1 hl)
        · simpa [PostState.cost] using hcost
        · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero]
          omega
        · rw [IAlg.queriesBefore_succ, hqb, hnext]
          simp only [Action.IsQuery, ↓reduceIte]
          omega
    · obtain ⟨req, hx, hxs, hl, hQ, hnr, hstn, hπ, hso, hlen, hans⟩ := inv.busy x π ans hb
      have hpd := hpd0 hl
      simp only [hb, Option.isSome_some, ↓reduceIte] at hk
      have hnext : A.next st.hist = .query ((f x π).next default ans) := postRed_next_some hb
      set a := (f x π).next default ans with ha
      have hrun : A.run R O (k + 1) = ⟨st.hist ++ [.answer (st.oracle a)], st.oracle,
          st.nreq⟩ := by rw [IAlg.run_succ, IAlg.step_of_query hnext]
      have hpt : (f x π).paddedTrace st.oracle default ans.length = a := by
        rw [OracleProg.paddedTrace_eq_next, ← hans]
      have hans' : ans ++ [st.oracle a] = (List.range (ans.length + 1)).map
          (st.oracle ∘ (f x π).paddedTrace st.oracle default) := by
        rw [List.range_succ, List.map_append, ← hans]
        simp [hpt]
      have hcostb : s.fs + (q - ans.length) ≤ q * min s.nr Q := by
        have := inv.cost; simp only [PostState.cost, hb] at this; exact this
      by_cases hq : ans.length + 1 = q
      · have hfeed : postInterp Q q f A' (A.run R O (k + 1)).hist =
            ⟨s.hA ++ [.response ((f x π).runOn (ans ++ [st.oracle a]))], none, s.nr,
              s.fs + 1, s.pd⟩ := by
          rw [hrun, postInterp_snoc, postFeed_close hb hq]
        have hx' : A'.next (A'.run (postResponder Q f R) O s.hA.length).hist = .request req := by
          rw [← inv.hist]; exact hx
        have hrun' : A'.run (postResponder Q f R) O (s.hA.length + 1) =
            ⟨(A'.run (postResponder Q f R) O s.hA.length).hist ++
              [.response (postResponder Q f R (A'.run (postResponder Q f R) O s.hA.length).nreq
                req (A'.run (postResponder Q f R) O s.hA.length).oracle).response],
              (postResponder Q f R (A'.run (postResponder Q f R) O s.hA.length).nreq req
                (A'.run (postResponder Q f R) O s.hA.length).oracle).state,
              (A'.run (postResponder Q f R) O s.hA.length).nreq + 1⟩ := by
          rw [IAlg.run_succ, IAlg.step_of_request hx']
        have hres : (f x π).runOn (ans ++ [st.oracle a]) =
            (postResponder Q f R (A'.run (postResponder Q f R) O s.hA.length).nreq req
              (A'.run (postResponder Q f R) O s.hA.length).oracle).response := by
          rw [hans', hq, OracleProg.runOn_paddedTrace _ _ _ _ (hf x π st.oracle)]
          simp only [postResponder, hQ, ↓reduceIte, hπ, Option.map_some, hxs, hso]
        rw [hfeed]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;>
          simp only [List.length_append, List.length_singleton]
        · rw [hrun', ← inv.hist, hres]
        · omega
        · intro _
          rw [hrun, hrun']
          exact ⟨by simpa [postResponder] using hso, hstn, by rw [hnr]⟩
        · intro _ _ _ h; cases h
        · intro h; exact absurd hpd h
        · simp only [PostState.cost, add_zero]
          omega
        · simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero]
          omega
        · rw [IAlg.queriesBefore_succ, hqb, IAlg.queriesBefore_succ, hnext, hx']
          simp only [Action.IsQuery, ↓reduceIte, add_zero]
          omega
      · have hfeed : postInterp Q q f A' (A.run R O (k + 1)).hist =
            ⟨s.hA, some (x, π, ans ++ [st.oracle a]), s.nr, s.fs + 1, s.pd⟩ := by
          rw [hrun, postInterp_snoc, postFeed_cont hb hq]
        rw [hfeed]
        refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> try dsimp only
        · exact inv.hist
        · exact inv.len
        · intro h; cases h
        · intro x' π' ans' h
          obtain ⟨rfl, rfl, rfl⟩ : x = x' ∧ π = π' ∧ ans ++ [st.oracle a] = ans' := by
            simpa using h
          refine ⟨req, hx, hxs, hl, hQ, hnr, ?_, hπ, ?_, ?_, ?_⟩
          · rw [hrun]; exact hstn
          · rw [hrun]; exact hso
          · simp; omega
          · rw [hrun]
            simpa using hans'
        · intro h; exact absurd hpd h
        · simp only [PostState.cost, List.length_append, List.length_singleton]
          omega
        · simp only [Option.isSome_some, ↓reduceIte]
          omega
        · rw [IAlg.queriesBefore_succ, hqb, hnext]
          simp only [Action.IsQuery, ↓reduceIte]
          omega

end Invariant

section Transfer

variable {Q q : ℕ} {f : Stmt → Proof → OracleProg X Y Proof'} {m' : ℕ}
  {A' : IAlg X Y Stmt Wit Proof' m'} [Inhabited X]

/-- **The reduction accepts as `A'` against the post-processed responder.** -/
theorem postRed_accepts (hf : ∀ x π, (f x π).QueriesLE q) (R : Responder X Y Stmt Wit Proof)
    (O : X → Y) :
    (postRed Q q f A').accepts R O = A'.accepts (postResponder Q f R) O := by
  obtain ⟨inv, hk, -⟩ := postInv_run R O hf (m' + Q * q)
  set st := (postRed Q q f A').run R O (m' + Q * q)
  set s := postInterp Q q f A' st.hist
  have hn : s.hA.length = m' := by
    by_contra hne
    have hl : s.hA.length < m' := lt_of_le_of_ne inv.len hne
    have hpd : s.pd = 0 := by
      by_contra h; exact hne (inv.pad h)
    have hc := inv.cost
    have hmin : q * min s.nr Q ≤ Q * q := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (min_le_right _ _)
    rcases hb : s.blk with _ | ⟨x, π, ans⟩
    · simp only [hb, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, add_zero] at hk
      simp only [PostState.cost, hb, add_zero] at hc
      omega
    · obtain ⟨-, -, -, -, -, -, -, -, -, hlen, -⟩ := inv.busy x π ans hb
      simp only [hb, Option.isSome_some, ↓reduceIte] at hk
      simp only [PostState.cost, hb] at hc
      omega
  have hb : s.blk = none := by
    rcases hb : s.blk with _ | ⟨x, π, ans⟩
    · rfl
    · obtain ⟨-, -, -, hl, -⟩ := inv.busy x π ans hb
      omega
  obtain ⟨ho, -, -⟩ := inv.idle hb
  have hh := inv.hist
  rw [hn] at hh ho
  change A'.post st.oracle s.hA = A'.post _ _
  rw [ho, ← hh]

/-- **The reduction's query budget before each proof query**: that of `A'` and at most `Q q`
queries of `f`. -/
theorem postRed_requestBudget (hf : ∀ x π, (f x π).QueriesLE q) {t : ℕ}
    (h : A'.RequestBudget t) : (postRed Q q f A').RequestBudget (t + Q * q) := by
  intro R O k _ req hreq
  obtain ⟨inv, -, hqb⟩ := postInv_run R O hf k
  set st := (postRed Q q f A').run R O k
  set s := postInterp Q q f A' st.hist
  rcases hb : s.blk with _ | ⟨x, π, ans⟩
  · by_cases hl : s.hA.length < m'
    · cases hx : A'.next s.hA with
      | query x' =>
        rw [postRed_next_query hb hl hx] at hreq; cases hreq
      | request req' =>
        have hpd : s.pd = 0 := by
          by_contra hp; exact absurd (inv.pad hp) (Nat.ne_of_lt hl)
        have hx' : A'.next (A'.run (postResponder Q f R) O s.hA.length).hist = .request req' := by
          rw [← inv.hist]; exact hx
        have h1 := h (postResponder Q f R) O s.hA.length hl req' hx'
        have hc := inv.cost
        simp only [PostState.cost, hb, add_zero] at hc
        have hmin : q * min s.nr Q ≤ Q * q := by
          rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (min_le_right _ _)
        rw [hqb]
        omega
    · rw [postRed_next_pad hb hl] at hreq; cases hreq
  · rw [postRed_next_some hb] at hreq; cases hreq

end Transfer

section ZK

variable [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] {rel : Stmt → Wit → Prop}
  [DecidableRel rel] [Fintype Coins] [Fintype SimCoins] [Inhabited X]

omit [Inhabited X] in
/-- The real environment of the post-processed prover is the real environment post-processed. -/
theorem postResponder_realEnv (P : NARG.ProverFn X Y Stmt Wit Proof Coins) (μ : PMF Coins)
    (Q : ℕ) (f : Stmt → Proof → OracleProg X Y Proof') (ω : (X → Y) × (Fin Q → Coins)) :
    postResponder Q f (envResponder (realEnv rel P μ Q) ω) =
      envResponder (realEnv rel (P.post f) μ Q) ω := by
  funext i req O
  by_cases hi : i < Q
  · simp only [postResponder, envResponder, hi, ↓reduceIte, ↓reduceDIte, realEnv,
      NARG.ProverFn.post]
    split_ifs <;> rfl
  · simp [postResponder, envResponder, hi]

omit [Inhabited X] in
/-- The simulated environment of the post-processed simulator is the simulated environment
post-processed. -/
theorem postResponder_simEnv (S : NARG.SimulatorFn X Y Stmt Proof SimCoins) (Q : ℕ)
    (f : Stmt → Proof → OracleProg X Y Proof') (ω : (X → Y) × (Fin Q → SimCoins)) :
    postResponder Q f (envResponder (simEnv (Wit := Wit) rel S Q) ω) =
      envResponder (simEnv rel (S.post f) Q) ω := by
  funext i req O
  by_cases hi : i < Q
  · simp only [postResponder, envResponder, hi, ↓reduceIte, ↓reduceDIte, simEnv,
      NARG.SimulatorFn.post]
    split_ifs <;> rfl
  · simp [postResponder, envResponder, hi]

/-- **Everlasting zero knowledge is kept by post-processing** at `Q q` more queries before the
proof queries (module docstring): the reduction `postRed` of an adversary of the post-processed
pair is an adversary of the original pair with the same advantage. -/
theorem EverlastingZeroKnowledge.post {P : NARG.ProverFn X Y Stmt Wit Proof Coins}
    {μ : PMF Coins} {S : NARG.SimulatorFn X Y Stmt Proof SimCoins} {ε : ℕ → ℕ → ℝ}
    (h : EverlastingZeroKnowledge rel P μ S ε) (f : Stmt → Proof → OracleProg X Y Proof')
    {q : ℕ} (hq : ∀ x π, (f x π).QueriesLE q) :
    EverlastingZeroKnowledge rel (P.post f) μ (S.post f) fun t Q => ε (t + Q * q) Q := by
  intro m T t Q 𝒜' hb
  let 𝒜 : Adversary X Y Stmt Wit Proof (m + Q * q) (m + Q * q) :=
    { Coins := 𝒜'.Coins
      coins := 𝒜'.coins
      alg := fun r => postRed Q q f (𝒜'.alg r)
      budget := fun _ _ _ => (card_filter_le _ _).trans (card_range _).le }
  have hacc : ∀ {Ω : Type} (E : Env Ω (ProofQuery Stmt Wit) Proof X Y Q)
      (E' : Env Ω (ProofQuery Stmt Wit) Proof' X Y Q), E'.μ = E.μ → E'.oracle₀ = E.oracle₀ →
      (∀ ω, postResponder Q f (envResponder E ω) = envResponder E' ω) →
      𝒜'.acceptProb E' = 𝒜.acceptProb E := by
    intro Ω E E' hμ ho hR
    unfold Adversary.acceptProb IAlg.acceptProb
    congr 1
    refine tsum_congr fun r => ?_
    congr 1
    rw [hμ]
    congr 1
    ext ω
    change (𝒜'.alg r).accepts (envResponder E' ω) (E'.oracle₀ ω) = true ↔
      (postRed Q q f (𝒜'.alg r)).accepts (envResponder E ω) (E.oracle₀ ω) = true
    rw [postRed_accepts hq, hR, ho]
  have h1 := h (m + Q * q) (m + Q * q) (t + Q * q) Q 𝒜 fun r =>
    postRed_requestBudget hq (hb r)
  unfold Adversary.advantage at h1 ⊢
  rwa [hacc (realEnv rel P μ Q) (realEnv rel (P.post f) μ Q) rfl rfl
      (postResponder_realEnv P μ Q f),
    hacc (simEnv rel S Q) (simEnv rel (S.post f) Q) rfl rfl (postResponder_simEnv S Q f)]

end ZK

section SaltedPost

variable [Fintype X] [DecidableEq X] [Fintype Y] [Nonempty Y] {Sd C SC : Type}
  [Fintype Sd] [DecidableEq Sd] [Nonempty Sd] [Fintype C] [Nonempty C] [Fintype SC]
  [Nonempty SC] [Fintype Proof] [DecidableEq Proof] [Fintype Proof'] [DecidableEq Proof']
  {saltOf : X → Option Sd} {rel : Stmt → Wit → Prop} [DecidableRel rel]
  {P : NARG.ProverFn X Y Stmt Wit Proof (SaltedCoins Sd C)} {μ : PMF (SaltedCoins Sd C)}
  {S : NARG.SimulatorFn X Y Stmt Proof (SaltedCoins Sd SC)}
  (f : Stmt → Proof → OracleProg X Y Proof')

omit [Fintype X] [Fintype Y] [Nonempty Y] [Fintype Sd] [DecidableEq Sd] [Nonempty Sd] in
/-- **Reprogramming by one list keeps agreement on a slice.** -/
theorem _root_.GordieHowe.QROM.AgreeOnSlice.reprogram {σ : Sd} :
    ∀ (l : List (Assignment X Y)) {O O' : X → Y}, AgreeOnSlice saltOf σ O O' →
      AgreeOnSlice saltOf σ (O.reprogram l) (O'.reprogram l)
  | [], _, _, h => h
  | a :: l, O, O', h => by
    have hu : AgreeOnSlice saltOf σ (Function.update O a.input a.output)
        (Function.update O' a.input a.output) := fun y hy => by
      by_cases hya : y = a.input
      · subst hya; simp
      · rw [Function.update_of_ne hya, Function.update_of_ne hya, h y hy]
    exact GordieHowe.QROM.AgreeOnSlice.reprogram l hu

omit [Fintype X] [Fintype Y] [Nonempty Y] [DecidableEq Sd] [Fintype SC] [Nonempty SC]
  [Fintype Proof] [DecidableEq Proof] [Fintype Proof'] [DecidableEq Proof'] in
/-- **Locality is kept by a post-processing local in the salt** (`SaltedLocal`): when `f` reads
the oracle only on the salt-free inputs and the slice of the coins' salt, on the prover's and on
the simulator's proofs, the post-processed prover and simulator are local in their salt. -/
theorem _root_.GordieHowe.QROM.SaltedLocal.post (h : SaltedLocal saltOf P μ S)
    (hP : ∀ H x w (c : SaltedCoins Sd C) O O', AgreeOnSlice saltOf c.salt O O' →
      (f x (P.prove H x w c)).run O = (f x (P.prove H x w c)).run O')
    (hS : ∀ H x (s : SaltedCoins Sd SC) O O', AgreeOnSlice saltOf s.salt O O' →
      (f x (S.run H x s).proof).run O = (f x (S.run H x s).proof).run O') :
    SaltedLocal saltOf (P.post f) μ (S.post f) where
  prove_congr H H' x w c hH := by
    change (f x (P.prove H x w c)).run H = (f x (P.prove H' x w c)).run H'
    rw [h.prove_congr H H' x w c hH]
    exact hP H' x w c H H' hH
  run_congr H H' x s hH := by
    change (⟨_, _⟩ : NARG.SimOutput X Y Proof') = ⟨_, _⟩
    rw [h.run_congr H H' x s hH]
    congr 1
    exact hS H' x s _ _ (GordieHowe.QROM.AgreeOnSlice.reprogram _ hH)
  run_salt H x s a ha := h.run_salt H x s a ha
  coins_eq := h.coins_eq

omit [Fintype Sd] [Nonempty Sd] [Fintype Proof] [DecidableEq Proof]
  [Fintype Proof'] [DecidableEq Proof'] [DecidableRel rel] in
/-- **Slice closeness is kept by post-processing** (`SliceCloseAt`): the post-processed slice
laws are the slice laws mapped by one function, the post-processing of the response against the
oracle after it. -/
theorem SliceCloseAt.post {η : (X → Y) → ℝ} (h : SliceCloseAt saltOf rel P S η) :
    SliceCloseAt saltOf rel (P.post f) (S.post f) η where
  close σ H x w hw := by
    let φ : Quantum.EnvReply Proof (X → Y) → Quantum.EnvReply Proof' (X → Y) := fun r =>
      ⟨r.response.map fun π => (f x π).run r.state, r.state⟩
    have hr : realSliceAt saltOf (P.post f) σ H x w = (realSliceAt saltOf P σ H x w).map φ := by
      unfold realSliceAt
      rw [PMF.map_comp]
      rfl
    have hs : simSliceAt saltOf (S.post f) σ H x = (simSliceAt saltOf S σ H x).map φ := by
      unfold simSliceAt
      rw [PMF.map_comp]
      rfl
    rw [hr, hs]
    exact (PMF.tvDist_map_le _ _ φ).trans (h.close σ H x w hw)
  nonneg := h.nonneg
  congr := h.congr

end SaltedPost

end GordieHowe.ROM.NIZK
