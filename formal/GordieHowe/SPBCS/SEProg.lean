-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.SimExtractGame
public import GordieHowe.SPBCS.Extractor
public import GordieHowe.SPBCS.Extraction.KnowledgeError
public import GordieHowe.Model.QROM.QueryBits
public import GordieHowe.Model.QROM.QueryCount
public import GordieHowe.Model.ROM.Model
public import GordieHowe.SPBCS.Merkle.TreeProg

@[expose] public section

/-!
# Simulation-sound extractability in the classical random-oracle model

Weak simulation-sound extractability with straight-line extraction (Unruh 2017, ePrint 2017/398,
Definition 14, p. 21, eq. (6), weak variant: the adversary's statement is none of its simulation
proof queries), against classical adversaries: the adversary trees and the composed run of the
game.

**The adversary** (`SEProg`): a classical interactive algorithm as a tree; at each node it queries
the oracle in force at a point, sends a statement to the simulation oracle, or outputs a claim (a
statement and a proof). `QueryBound p tq`: on every branch at most `tq` oracle queries; proof queries are
not counted.

**The game** (`SEProg.compose`). The base oracle `h` is uniform. A query of the adversary is answered by
the oracle in force, `h` reprogrammed by the simulator's assignments so far; proof query number
`i < Q` runs the simulator program on the queried statement with coins `c i` against the oracle
in force, returns its proof and appends its assignments; later proof queries are refused. The whole run
is a classical program against the base oracle (`SEProg.compose`), followed by the verifier's queries on
the output under the final oracle (`GordieHowe.SPBCS.romGame`), so its query table is a database of base
answers (`GordieHowe.SPBCS.gameLog`): the adversary's, the simulator's and the verifier's queries,
each recorded with the base answer; simulator-programmed values do not enter it.

The objects: `SEProg`, `SEProg.QueryBound`, `SEProg.Result`, `SEProg.inForce` (with
`run_inForce`, `trace_inForce`), `SEProg.compose` (with `length_trace_compose`); for the spBCS
compiler, `ROMAdversary` and `baseAlg`. The game, its result, its win event and its query table at the spBCS
compiler are `GordieHowe.SPBCS.romGame`, `romResult`, `WinsROM` and `gameLog`
(`GordieHowe/SPBCS/SimExtractROM.lean`).

**The theorem** is the spBCS compiler's (`GordieHowe.SPBCS.simulation_sound_extractability_rom_joint`, CY24
Definition 5.1.1 joint form, `GordieHowe/SPBCS/SimExtractROM.lean`): its extractor reads the query
table of this game, and is straight-line with no queries.
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM
open scoped NNReal ENNReal

variable {k kN kS L e : ℕ}

/-! ### Classical interactive adversaries and the composed run -/

/-- **A classical interactive adversary** of the simulation-extraction game, as a tree: query the
oracle in force at a point, send a proof query to the simulation oracle (the reply is a proof, or
`none` once the proof queries are exhausted), or output. -/
inductive SEProg (A B Req Resp C : Type) where
  /-- Output. -/
  | done (c : C)
  /-- Query the oracle in force at `a`. -/
  | query (a : A) (k : B → SEProg A B Req Resp C)
  /-- Send the proof query `r`. -/
  | request (r : Req) (k : Option Resp → SEProg A B Req Resp C)

namespace SEProg

variable {A B Req Resp C : Type}

/-- **At most `n` oracle queries on every branch** (proof queries are not counted). -/
inductive QueryBound : SEProg A B Req Resp C → ℕ → Prop
  | done (c : C) (n : ℕ) : QueryBound (.done c) n
  | query (a : A) (k : B → SEProg A B Req Resp C) (n : ℕ) :
      (∀ b, QueryBound (k b) n) → QueryBound (.query a k) (n + 1)
  | request (r : Req) (k : Option Resp → SEProg A B Req Resp C) (n : ℕ) :
      (∀ o, QueryBound (k o) n) → QueryBound (.request r k) n

/-- The result of a composed run: the adversary's output, the assignments in force and the
statements sent to the simulator. -/
structure Result (A B Req C : Type) where
  /-- The adversary's output. -/
  out : C
  /-- The assignments in force at the end. -/
  ass : List (Assignment A B)
  /-- The statements sent to the simulator. -/
  queried : List Req

variable [DecidableEq A] {SC : Type} (Sim : Req → SC → OracleProg A B (NARG.SimOutput A B Resp))
  {Q : ℕ} (c : Fin Q → SC)

/-- A program run against the oracle `h` reprogrammed by `ass`, as a program against `h`. -/
def inForce (ass : List (Assignment A B)) {R : Type} (p : OracleProg A B R) : OracleProg A B R :=
  OracleProg.translate id (fun a b => (lastAssign ass a).getD b) p

theorem run_inForce (ass : List (Assignment A B)) {R : Type} (p : OracleProg A B R) (h : A → B) :
    (inForce ass p).run h = p.run (h.reprogram ass) := by
  rw [inForce, OracleProg.run_translate]
  congr 1
  funext a
  exact (reprogram_apply_eq_lastAssign h ass a).symm

theorem trace_inForce (ass : List (Assignment A B)) {R : Type} (p : OracleProg A B R) (h : A → B) :
    (inForce ass p).trace h = p.trace (h.reprogram ass) := by
  rw [inForce, OracleProg.trace_translate, List.map_id]
  congr 1
  funext a
  exact (reprogram_apply_eq_lastAssign h ass a).symm

/-- **The composed run** of the adversary with the simulation oracle, as a classical program
against the base oracle: a query is answered by the oracle in force; proof query number `i < Q` runs
the simulator with coins `c i` against the oracle in force and appends its assignments. -/
def compose : SEProg A B Req Resp C → List (Assignment A B) → ℕ → List Req →
    OracleProg A B (Result A B Req C)
  | .done o, ass, _, qs => .pure ⟨o, ass, qs⟩
  | .query a k, ass, i, qs => .query a fun b => compose (k ((lastAssign ass a).getD b)) ass i qs
  | .request r k, ass, i, qs =>
    if hi : i < Q then
      (inForce ass (Sim r (c ⟨i, hi⟩))).bind fun so =>
        compose (k (some so.proof)) (ass ++ so.assignments) (i + 1) (qs ++ [r])
    else compose (k none) ass i qs

/-- **The composed run makes at most `n + Q · q` queries**: `n` of the adversary and `q` per
answered proof query. -/
theorem length_trace_compose {q : ℕ} (hq : ∀ r s G, ((Sim r s).trace G).length ≤ q) :
    ∀ (p : SEProg A B Req Resp C) (n : ℕ), p.QueryBound n → ∀ ass i qs (h : A → B), i ≤ Q →
      ((compose Sim c p ass i qs).trace h).length ≤ n + (Q - i) * q := by
  intro p n hp
  induction hp with
  | done o n => intro ass i qs h _; simp [compose]
  | query a k n _ ih =>
    intro ass i qs h hi
    simp only [compose, OracleProg.trace_query, List.length_cons]
    have := ih ((lastAssign ass a).getD (h a)) ass i qs h hi
    omega
  | request r k n _ ih =>
    intro ass i qs h hi
    unfold compose
    split_ifs with hi'
    · rw [OracleProg.trace_bind, List.length_append, trace_inForce]
      have h1 := hq r (c ⟨i, hi'⟩) (h.reprogram ass)
      set so := (inForce ass (Sim r (c ⟨i, hi'⟩))).run h
      have h2 := ih (some so.proof) (ass ++ so.assignments) (i + 1) (qs ++ [r]) h hi'
      have : (Q - i) * q = q + (Q - (i + 1)) * q := by
        rw [show Q - i = (Q - (i + 1)) + 1 by omega, Nat.add_mul, one_mul, Nat.add_comm]
      omega
    · exact ih none ass i qs h hi

/-! ### Post-processing the responses -/

/-- **The adversary running an oracle program**: the program's queries as queries of the oracle in
force, then `cont` on its result. -/
def ofProg {R : Type} : OracleProg A B R → (R → SEProg A B Req Resp C) → SEProg A B Req Resp C
  | .pure r, cont => cont r
  | .query a g, cont => .query a fun b => ofProg (g b) cont

/-- **An adversary whose responses are post-processed**: an adversary `p` receiving responses in
`Resp'` as an adversary receiving responses in `Resp`, which on each of the first `Q` proof
responses (`i` counts them) runs `f` on the proof against the oracle in force and hands its result
to `p`; later responses are handed as refusals. -/
def mapResp {Resp' : Type} (Q : ℕ) (f : Req → Resp → OracleProg A B Resp') :
    SEProg A B Req Resp' C → ℕ → SEProg A B Req Resp C
  | .done o, _ => .done o
  | .query a k, i => .query a fun b => mapResp Q f (k b) i
  | .request r k, i => .request r fun o =>
    match o with
    | some π => if i < Q then ofProg (f r π) fun π' => mapResp Q f (k (some π')) (i + 1)
      else mapResp Q f (k none) i
    | none => mapResp Q f (k none) i

omit [DecidableEq A] in
theorem QueryBound.mono {p : SEProg A B Req Resp C} {n n' : ℕ} (hp : p.QueryBound n)
    (hn : n ≤ n') : p.QueryBound n' := by
  induction hp generalizing n' with
  | done o n => exact .done o n'
  | query a k n _ ih =>
    obtain ⟨n'', rfl⟩ : ∃ n'', n' = n'' + 1 := ⟨n' - 1, by omega⟩
    exact .query a k n'' fun b => ih b (by omega)
  | request r k n _ ih => exact .request r k n' fun o => ih o hn

omit [DecidableEq A] in
/-- **Running a program of depth `q` adds at most `q` queries.** -/
theorem QueryBound.ofProg {R : Type} {p : OracleProg A B R} {q : ℕ} (hp : p.Depth q)
    {cont : R → SEProg A B Req Resp C} {n : ℕ} (hc : ∀ r, (cont r).QueryBound n) :
    (ofProg p cont).QueryBound (n + q) := by
  induction hp with
  | pure r q => exact (hc r).mono (Nat.le_add_right _ _)
  | query a g q _ ih =>
    rw [← Nat.add_assoc]
    exact .query a _ _ fun b => ih b

omit [DecidableEq A] in
/-- **The post-processed adversary's query bound**: `n` and `q` per post-processed response. -/
theorem QueryBound.mapResp {Resp' : Type} {Q : ℕ} {f : Req → Resp → OracleProg A B Resp'}
    {q : ℕ} (hf : ∀ r π, (f r π).Depth q) {p : SEProg A B Req Resp' C} {n : ℕ}
    (hp : p.QueryBound n) : ∀ i, (mapResp Q f p i).QueryBound (n + (Q - i) * q) := by
  induction hp with
  | done o n => intro i; exact .done _ _
  | query a k n _ ih =>
    intro i
    have : n + 1 + (Q - i) * q = (n + (Q - i) * q) + 1 := by omega
    rw [this]
    exact .query a _ _ fun b => ih b i
  | request r k n _ ih =>
    intro i
    unfold SEProg.mapResp
    refine .request r _ _ fun o => ?_
    rcases o with _ | π
    · exact ih none i
    · dsimp only
      split_ifs with hi
      · have h1 := QueryBound.ofProg (hf r π) (cont := fun π' => SEProg.mapResp Q f (k (some π'))
          (i + 1)) fun π' => ih (some π') (i + 1)
        refine h1.mono ?_
        have : (Q - i) * q = (Q - (i + 1)) * q + q := by
          rw [show Q - i = (Q - (i + 1)) + 1 by omega, Nat.add_mul, one_mul]
        omega
      · exact ih none i

/-- **Two reprogrammings in a row are one.** -/
theorem lastAssign_append (ass ass' : List (Assignment A B)) (a : A) :
    lastAssign (ass ++ ass') a = (lastAssign ass' a).or (lastAssign ass a) := by
  induction ass' using List.reverseRecOn with
  | nil => simp [lastAssign]
  | append_singleton l c ih =>
    rw [← List.append_assoc, lastAssign_append_singleton, lastAssign_append_singleton, ih]
    split_ifs <;> rfl

theorem inForce_bind (ass : List (Assignment A B)) {R S : Type} (p : OracleProg A B R)
    (g : R → OracleProg A B S) :
    inForce ass (p.bind g) = (inForce ass p).bind fun r => inForce ass (g r) :=
  OracleProg.translate_bind _ _ p g

theorem inForce_inForce (ass ass' : List (Assignment A B)) {R : Type} (p : OracleProg A B R) :
    inForce ass (inForce ass' p) = inForce (ass ++ ass') p := by
  rw [inForce, inForce, inForce, OracleProg.translate_translate]
  congr 1
  funext a b
  rw [lastAssign_append]
  cases lastAssign ass' a <;> rfl

/-- **The composed run of an adversary running a program** runs the program against the oracle
in force. -/
theorem compose_ofProg {R : Type} (ass : List (Assignment A B)) (i : ℕ) (qs : List Req) :
    ∀ (p : OracleProg A B R) (cont : R → SEProg A B Req Resp C),
      compose Sim c (ofProg p cont) ass i qs =
        (inForce ass p).bind fun r => compose Sim c (cont r) ass i qs
  | .pure _, _ => rfl
  | .query a g, cont => by
    simp only [ofProg, compose, inForce, OracleProg.translate, OracleProg.bind, id]
    congr 1
    funext b
    exact compose_ofProg ass i qs (g _) cont

/-- **The simulator followed by the post-processing** of its proof, against the oracle in force
after its assignments. -/
def postSim {Resp' : Type} (f : Req → Resp → OracleProg A B Resp') :
    Req → SC → OracleProg A B (NARG.SimOutput A B Resp') :=
  fun r s => (Sim r s).bind fun so =>
    (inForce so.assignments (f r so.proof)).mapOutput fun π' => ⟨π', so.assignments⟩

/-- **The composed run with the post-processed simulator is the composed run of the
post-processed adversary.** -/
theorem compose_postSim {Resp' : Type} (f : Req → Resp → OracleProg A B Resp') :
    ∀ (p : SEProg A B Req Resp' C) (ass : List (Assignment A B)) (i : ℕ) (qs : List Req),
      compose (postSim Sim f) c p ass i qs = compose Sim c (mapResp Q f p i) ass i qs
  | .done o, _, _, _ => rfl
  | .query a k, ass, i, qs => by
    simp only [mapResp, compose]
    congr 1
    funext b
    exact compose_postSim f (k _) ass i qs
  | .request r k, ass, i, qs => by
    simp only [mapResp, compose]
    split_ifs with hi
    · rw [postSim, inForce_bind, OracleProg.bind_assoc]
      congr 1
      funext so
      rw [OracleProg.mapOutput, inForce_bind, inForce_inForce, OracleProg.bind_assoc]
      rw [compose_ofProg]
      congr 1
      funext π'
      exact compose_postSim f (k _) _ _ _
    · exact compose_postSim f (k none) ass i qs

end SEProg

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t} {X : Type}
  (M : SPBCS Mg P X k kN kS L e) (B : ℕ) [∀ j i, Fintype ((M.comp j).MessageWrite i)]

/-! ### The game -/

variable {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x)
  {E₀ : (j : ι) → (M.comp j).Encoder} (VE : M.ViewEncoder E₀ Qs) {Pub : Type} (pub : X → Pub)
  (S : CausalJointSimulator VE.MV Pub) (T : M.Preimages) {X' : Type} (fx : X' → X)

/-- The trivial algorithm the game is appended to. -/
def baseAlg : ROM.Alg (Query k kN kS L) (Out k e) Unit 0 :=
  ⟨fun _ => .xof (fun _ => 0) fun _ => 0, fun _ => ()⟩

end

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t} {X : Type}
  (M : SPBCS Mg P X k kN kS L e) (B : ℕ) [∀ j i, Fintype ((M.comp j).MessageWrite i)]

/-! ### The game -/

variable {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x)
  {E₀ : (j : ι) → (M.comp j).Encoder} (VE : M.ViewEncoder E₀ Qs) {Pub : Type} (pub : X → Pub)
  (S : CausalJointSimulator VE.MV Pub) (T : M.Preimages) {X' : Type} (fx : X' → X)

/-- A classical adversary of the game: proof queries in `X'`, replies the simulator's proofs, output a
claim. -/
abbrev ROMAdversary (X' : Type) : Type :=
  SEProg (Query k kN kS L) (Out k e) X' (M.Response B) (Claim X M.NIProof)

end

end GordieHowe.SPBCS
