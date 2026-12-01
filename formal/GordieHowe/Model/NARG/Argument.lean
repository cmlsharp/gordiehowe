-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.NARG.Claim
public import GordieHowe.Model.NARG.QROM
public import GordieHowe.Model.NARG.WitnessIndist
public import GordieHowe.Model.NARG.SimExtract

public section

/-!
# A non-interactive argument in the quantum random-oracle model

The paper's `def:narg`: a non-interactive argument with oracle `{0,1}^m → Out k e`, with its
properties stated as separate predicates.

- `Argument m k e Qy Stmt Wit Proof Pf Coins`: the honest prover (proofs `Proof`, `none` the missing
  proof), the verifier on claims `Claim Stmt Pf`, the verifier as a claim check on the query
  alphabet `Qy` with its encoding into the oracle's domain and the pad point of the extraction run,
  and the proof the verifier reads of a sent proof (`toPf`).
- `Argument.Verifies`: the verifier accepts a sent proof of a statement at an oracle.
  `Argument.CheckCovers`: the verifier's acceptance implies the claim check's.
- `Argument.proofLaw`: the law of an honest proof over uniform coins.
- `Argument.CompleteFor`: adaptive completeness (Unruh 2017 Definition 5) against classical
  oracle programs choosing the pair.
- `Argument.ZeroKnowledge`: everlasting zero knowledge (Unruh 2017 Definition 6, the paper's
  `def:narg-zk-post`) at statements and witnesses read from finite types.
- `Argument.SimExtractable`: straight-line simulation-sound extractability with freshness
  (`SimulationSoundExtractableFresh`) at the argument's claim check, encoding, pad point and query
  count.
- `Argument.QueriesWithin`: the prover's and the verifier's queries lie in a set of points;
  `QueriesWithin.accepted_congr`, `QueriesWithin.run_prover_congr`,
  `QueriesWithin.proofLaw_congr`: the verifier, the prover and the proof law then read the oracle
  only there.
- `RingArgumentFacts`: the properties a ring theorem over an argument needs, as one bundle.
-/

namespace GordieHowe.NARG.QROM

open GordieHowe.QROM
open scoped ENNReal NNReal

/-- **A non-interactive argument in the quantum random-oracle model** with oracle
`{0,1}^m → Out k e` (the paper's `def:narg`): the honest prover, a classical oracle program on the
oracle `Bits m → XOut k e` returning a proof in `Proof` (`none` is the missing proof); the verifier
on claims `Claim Stmt Pf`; the verifier as a claim check on the query alphabet `Qy`, with the
encoding `enc` of its queries into `Bits m` and the pad point `pad` of the extraction run; and the
proof `toPf π` the verifier reads of a sent proof `π`, the statement of a claim its statement. Types
are parameters; the structure holds the algorithms and the law `verifier_stmt`, and the properties
are separate predicates. -/
structure Argument (m k e : ℕ) (Qy Stmt Wit Proof Pf Coins : Type) where
  /-- The honest prover on the bit oracle; `none` is the missing proof. -/
  prover : NARG.Prover (Bits m) (XOut k e) Stmt Wit (Option Proof) Coins
  /-- The verifier as a query expansion (knowledge bound, binding route, forgery test). -/
  verifier : Verifier m k e (Claim Stmt Pf) Stmt
  /-- The verifier as a claim check on the query alphabet (the simulation-extraction game). -/
  check : NARG.ClaimCheck Qy (Out k e) Stmt Pf
  /-- The encoding of the check's queries into the oracle's domain. -/
  enc : Qy → Bits m
  /-- The pad point of the extraction run. -/
  pad : Bits m
  /-- The proof the verifier reads of a sent proof. -/
  toPf : Proof → Pf
  /-- The statement of a claim is its statement. -/
  verifier_stmt : ∀ c, verifier.stmt c = c.stmt

namespace Argument

variable {m k e : ℕ} {Qy Stmt Wit Proof Pf Coins : Type}
  (A : Argument m k e Qy Stmt Wit Proof Pf Coins)

/-- **The verifier accepts the sent proof `π` of `x` at the oracle `H`**: `π` is a proof (not the
missing one) whose claim `(x, toPf π)` the verifier accepts against `outEquiv k e ∘ H`. -/
@[expose] def Verifies (H : Bits m → XOut k e) (x : Stmt) (π : Option Proof) : Prop :=
  ∃ p ∈ π, A.verifier.Accepted (outEquiv k e ∘ H) ⟨x, A.toPf p⟩

/-- **The verifier accepts a sent proof exactly when it accepts its claim.** -/
theorem verifies_iff {H : Bits m → XOut k e} {x : Stmt} {π : Option Proof} :
    A.Verifies H x π ↔ ∃ p ∈ π, A.verifier.Accepted (outEquiv k e ∘ H) ⟨x, A.toPf p⟩ :=
  Iff.rfl

/-- **The missing proof is not accepted.** -/
theorem not_verifies_none (H : Bits m → XOut k e) (x : Stmt) : ¬ A.Verifies H x none := by
  rintro ⟨p, hp, -⟩
  exact Option.not_mem_none p hp

/-- **The verifier's acceptance implies the claim check's**: whenever the verifier accepts a
claim against an oracle `h`, the claim check accepts it against `h` read on the query alphabet
through `enc`. -/
@[expose] def CheckCovers : Prop :=
  ∀ (h : Bits m → Out k e) (c : Claim Stmt Pf), A.verifier.Accepted h c →
    A.check.accepts (h ∘ A.enc) c.stmt c.proof

/-- **The law of an honest proof** of `x` with the witness `w` at the oracle `H`: the prover run
against `H` at uniform coins. -/
@[expose] noncomputable def proofLaw [Fintype Coins] [Nonempty Coins] (H : Bits m → XOut k e)
    (x : Stmt) (w : Wit) : PMF (Option Proof) :=
  (PMF.uniformOfFintype Coins).map fun c => (A.prover.prog x w c).run H

/-- **The law of an honest proof is the run of the prover at uniform coins.** -/
theorem proofLaw_eq [Fintype Coins] [Nonempty Coins] (H : Bits m → XOut k e) (x : Stmt)
    (w : Wit) :
    A.proofLaw H x w = (PMF.uniformOfFintype Coins).map fun c => (A.prover.prog x w c).run H :=
  rfl

/-- **Adaptive completeness at error `ε`** (Unruh 2017 Definition 5, p. 14, with the pair chosen
by a classical oracle program): for every query bound `T`, every finite nonempty type of coins `C`
and every classical oracle program `G` on them with at most `T` queries outputting a pair or
nothing, over a uniform oracle `H`, uniform coins of `G` and uniform prover coins, the probability
that `G` outputs a pair `(x, w)` in `rel` and the verifier does not accept the honest proof of `x`
with the witness `w` at `H` is at most `ε T`. -/
@[expose] def CompleteFor [Fintype Coins] [Nonempty Coins] (rel : Set (Stmt × Wit))
    (ε : ℕ → ℝ≥0∞) : Prop :=
  ∀ (T : ℕ) (C : Type) [Fintype C] [Nonempty C]
    (G : C → OracleProg (Bits m) (XOut k e) (Option (Stmt × Wit))),
    (∀ c, (G c).QueriesLE T) →
      Pr[d ~ PMF.uniformOfFintype ((Bits m → XOut k e) × C × Coins) :
        ∃ p, (G d.2.1).run d.1 = some p ∧ p ∈ rel ∧
          ¬ A.Verifies d.1 p.1 ((A.prover.prog p.1 p.2 d.2.2).run d.1)] ≤ ε T

/-- **The bound of adaptive completeness** at a program `G` with at most `T` queries. -/
theorem CompleteFor.le [Fintype Coins] [Nonempty Coins]
    {A : Argument m k e Qy Stmt Wit Proof Pf Coins} {rel : Set (Stmt × Wit)} {ε : ℕ → ℝ≥0∞}
    (h : A.CompleteFor rel ε) {T : ℕ} {C : Type}
    [Fintype C] [Nonempty C] (G : C → OracleProg (Bits m) (XOut k e) (Option (Stmt × Wit)))
    (hG : ∀ c, (G c).QueriesLE T) :
    Pr[d ~ PMF.uniformOfFintype ((Bits m → XOut k e) × C × Coins) :
      ∃ p, (G d.2.1).run d.1 = some p ∧ p ∈ rel ∧
        ¬ A.Verifies d.1 p.1 ((A.prover.prog p.1 p.2 d.2.2).run d.1)] ≤ ε T :=
  h T C G hG

/-- **Adaptive completeness at a larger error.** -/
theorem CompleteFor.mono [Fintype Coins] [Nonempty Coins]
    {A : Argument m k e Qy Stmt Wit Proof Pf Coins} {rel : Set (Stmt × Wit)} {ε ε' : ℕ → ℝ≥0∞}
    (h : A.CompleteFor rel ε) (hε : ∀ T, ε T ≤ ε' T) :
    A.CompleteFor rel ε' :=
  fun T C _ _ G hG => (h T C G hG).trans (hε T)

/-- **Everlasting zero knowledge at statements and witnesses read from finite types** (Unruh 2017
Definition 6, p. 14; the paper's `def:narg-zk-post`) with the simulator `S`, the prover's coins
drawn from `μ`: for all finite types `X'` and `W'` and maps `fx : X' → Stmt`, `fw : W' → Wit`, the
prover read through `fx` and `fw` (`NARG.Prover.comap`) is everlasting zero knowledge with the
simulator read through `fx` at the relation `rel` read back along `fx` and `fw`, at error `εzk`
(`GordieHowe.QROM.EverlastingZeroKnowledge`, a valid proof query answered by the prover's or the
simulator's optional proof). -/
@[expose] def ZeroKnowledge [Fintype Proof] [DecidableEq Proof] [Fintype Coins]
    [DecidableEq Coins] {SC : Type} [Fintype SC] [DecidableEq SC] (μ : PMF Coins)
    (rel : Set (Stmt × Wit))
    (S : NARG.Simulator (Bits m) (XOut k e) Stmt (Option Proof) SC) (εzk : ℕ → ℕ → ℝ) : Prop :=
  ∀ (X' W' : Type) [Fintype X'] [DecidableEq X'] [Fintype W'] [DecidableEq W'] (fx : X' → Stmt)
    (fw : W' → Wit),
    open Classical in
    GordieHowe.QROM.EverlastingZeroKnowledge (fun x w => (fx x, fw w) ∈ rel)
      (A.prover.comap fx fw) μ (S.comap fx) εzk

/-- **Simulation-sound extractability with freshness at the argument's own claim check**
(`SimulationSoundExtractableFresh`: Unruh 2017 Definition 14, eq. (6), weak variant, `d = p = 1`,
query-free tests, against the fixed extraction run of the compressed oracle, the claim check's
queries under the final oracle, the simulator's query inputs, padding at `pad` and the database
extractor `ext`), with the simulator `S`, at the verifier's query count `kq` and error `εse`. -/
abbrev SimExtractable [Fintype Proof] [DecidableEq Proof] {W SC : Type} [Fintype SC]
    [DecidableEq SC] (rel : Set (Stmt × W)) (ext : Stmt → DB (Bits m) (Out k e) → Multiset W)
    (S : NARG.Simulator (Bits m) (XOut k e) Stmt (Option Proof) SC) (εse : ℕ → ℕ → ℝ≥0∞) :
    Prop :=
  SimulationSoundExtractableFresh A.check A.enc A.pad rel ext A.verifier.kq S εse

/-- **The argument's queries lie in `D`**: every query of the honest prover, at every oracle, and
every query of the verifier's expansion is a point of `D` (the domain separation the split
oracles of the public-`w1` ring read). -/
structure QueriesWithin (D : Set (Bits m)) : Prop where
  /-- The prover's queries lie in `D`. -/
  prover : ∀ x w c (H : Bits m → XOut k e), ∀ z ∈ (A.prover.prog x w c).trace H, z ∈ D
  /-- The verifier's queries lie in `D`. -/
  verifier : ∀ (h : Bits m → Out k e) (c : Claim Stmt Pf) (i : Fin A.verifier.kq),
    A.verifier.expansion.queries h c i ∈ D

variable {A}

/-- **The verifier reads the oracle only on `D`**: for an argument whose queries lie in `D`, the
verifier accepts a claim at two oracles agreeing on `D` alike (its queries and their answers are
the same, `QROM.Expansion.queries_congr_of_mem`). -/
theorem QueriesWithin.accepted_congr {D : Set (Bits m)} (hD : A.QueriesWithin D)
    {h h' : Bits m → Out k e} (hh : ∀ z ∈ D, h z = h' z) (c : Claim Stmt Pf) :
    A.verifier.Accepted h c ↔ A.verifier.Accepted h' c := by
  have hq : ∀ i, A.verifier.expansion.queries h c i = A.verifier.expansion.queries h' c i :=
    A.verifier.expansion.queries_congr_of_mem h c hh (hD.verifier h c)
  have hans : A.verifier.answers h c = A.verifier.answers h' c := funext fun i => by
    simp only [NARG.Verifier.answers, ← hq i]
    exact hh _ (hD.verifier h c i)
  simp only [NARG.Verifier.Accepted, hans]

/-- **The prover reads the oracle only on `D`**: for an argument whose queries lie in `D`, the
honest proof is the same at two oracles agreeing on `D`. -/
theorem QueriesWithin.run_prover_congr {D : Set (Bits m)} (hD : A.QueriesWithin D)
    {H H' : Bits m → XOut k e} (hH : ∀ z ∈ D, H z = H' z) (x : Stmt) (w : Wit) (c : Coins) :
    (A.prover.prog x w c).run H = (A.prover.prog x w c).run H' :=
  OracleProg.run_congr _ fun z hz => hH z (hD.prover x w c H z hz)

/-- **The law of an honest proof reads the oracle only on `D`**: for an argument whose queries lie
in `D`, the proof law is the same at two oracles agreeing on `D`. -/
theorem QueriesWithin.proofLaw_congr [Fintype Coins] [Nonempty Coins] {D : Set (Bits m)}
    (hD : A.QueriesWithin D) {H H' : Bits m → XOut k e} (hH : ∀ z ∈ D, H z = H' z) (x : Stmt)
    (w : Wit) : A.proofLaw H x w = A.proofLaw H' x w := by
  simp only [proofLaw]
  congr 1
  funext c
  exact hD.run_prover_congr hH x w c

end Argument

variable {m k e : ℕ} {Qy Stmt Wit Proof Pf Coins : Type}

/-- **The properties of an argument that a ring theorem over it needs**, at the knowledge relation
`rel` with the database extractor `ext`, the honest inputs `relH`, the simulator `S` and the
empty-ring test `isNil` with its fixed answer `p₀`:
* the verifier's acceptance implies the claim check's (`covers`);
* adaptive completeness for `relH` at `εc` (`complete`);
* everlasting zero knowledge for `relH` with `S`, the prover's coins uniform, at `εzk` (`zk`);
* simulation-sound extractability with freshness for `rel` with `ext`, at the simulator that
  answers `p₀` without queries on the statements `isNil` accepts and runs `S` elsewhere
  (`S.abortOn isNil p₀`), at `εse` (`se`);
* a knowledge bound of the verifier for `rel` with `ext` at the database bound `β` (CMS19
  Proposition 8.12 and Lemmas 5.9–5.10; `knowledge`);
* choice-count witness indistinguishability of the proof law for `relH` at `εwi` (`wi`). -/
structure RingArgumentFacts [Fintype Proof] [DecidableEq Proof] [Fintype Coins]
    [DecidableEq Coins] [Nonempty Coins] {W SC : Type} [Fintype SC] [DecidableEq SC]
    (A : Argument m k e Qy Stmt Wit Proof Pf Coins) (rel : Set (Stmt × W))
    (relH : Set (Stmt × Wit)) (S : NARG.Simulator (Bits m) (XOut k e) Stmt (Option Proof) SC)
    (isNil : Stmt → Bool) (p₀ : Option Proof) (ext : Stmt → DB (Bits m) (Out k e) → Multiset W)
    (εc : ℕ → ℝ≥0∞) (εzk : ℕ → ℕ → ℝ) (εse : ℕ → ℕ → ℝ≥0∞) (β : ℕ → ℝ≥0∞) (εwi : ℕ → ℝ) :
    Prop where
  /-- The verifier's acceptance implies the claim check's. -/
  covers : A.CheckCovers
  /-- Adaptive completeness for the honest inputs. -/
  complete : A.CompleteFor relH εc
  /-- Everlasting zero knowledge with `S`, the prover's coins uniform. -/
  zk : A.ZeroKnowledge (PMF.uniformOfFintype Coins) relH S εzk
  /-- Simulation-sound extractability at the empty-ring-aborting simulator. -/
  se : A.SimExtractable rel ext (S.abortOn isNil p₀) εse
  /-- A knowledge bound of the verifier. -/
  knowledge : Nonempty (A.verifier.KnowledgeBound rel ext β)
  /-- Choice-count witness indistinguishability of the proof law. -/
  wi : NARG.WitnessIndistinguishable A.proofLaw relH εwi

end GordieHowe.NARG.QROM
