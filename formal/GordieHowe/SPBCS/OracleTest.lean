-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.SimExtractTest
public import GordieHowe.SPBCS.ProverProg
public import GordieHowe.Model.Quantum.Interactive.ProgAlg
public import GordieHowe.Model.Quantum.Interactive.KeptTestAdaptive
public import GordieHowe.Model.Quantum.Interactive.Embed
public import GordieHowe.Model.Quantum.Interactive.Test
public import GordieHowe.Model.Quantum.OracleTestBoundary
public import GordieHowe.Model.QROM.Instability
public import GordieHowe.SPBCS.Extraction.ProveLemmas
public import GordieHowe.SPBCS.Extractor
public import GordieHowe.SPBCS.Extraction.KnowledgeError
public import GordieHowe.Model.QROM.QueryBits
public import GordieHowe.Model.QROM.QueryCount
public import GordieHowe.SPBCS.Extraction.OnlineExtract
public import GordieHowe.SPBCS.Extraction.OnlineExtractROM
public import GordieHowe.Model.ROM.Model
public import GordieHowe.Headline

@[expose] public section

/-!
# The oracle-test gap lemma for the spBCS compiler: eq. (6) fails for oracle tests

The counterexample to eq. (6) of Unruh 2017 (ePrint 2017/398, Definition 14, p. 21) for tests that
query the oracle (the oracle-test gap lemma of `GordieHowe/Model/Quantum/OracleTestBoundary.lean`) for the spBCS
compiler: the generic construction (below) at the acceptance of the
spBCS verifier (`Accepts`) and the honest spBCS prover `niProver` at a site layout `Λ`, run through
`queryEncoding`.

- `honestOracleTestQB`, `honestOracleTestQBTest`: the adversary of the oracle-test gap lemma, a
  query-bounded adversary of `def:adversary` with one query more than the honest prover
  (`GordieHowe.SPBCS.oracleTestQB`), and its test with one query
  (`GordieHowe.SPBCS.oracleTestQBTest`); the spBCS verifier rejects the claim of the
  honest prover program with probability at most `completenessError ε`
  (`prob_not_accepts_claimProg_le`).
- `oracleTest_eq6_fails_eventually`: along a family of spBCS compilers within the bounds
  `GordieHowe.SPBCS.OracleTestBounds`, with polynomially bounded assignment lists, eq. (6) fails for all
  large `η`, for every polynomially bounded `p`, every `d` and every negligible `µ`.
-/

/-! ### The oracle-test gap lemma for an acceptance predicate

The counterexample to eq. (6) of Unruh 2017 (ePrint 2017/398, Definition 14, p. 21) for tests that
query the oracle (the oracle-test gap lemma of `GordieHowe/Model/Quantum/OracleTestBoundary.lean`), stated for
the simulation-extraction game and generic in
the verifier's acceptance predicate `acc` and the honest prover program `Pv`, so that it applies to
the spBCS compiler (`acc = GordieHowe.SPBCS.Accepts`, `Pv` the prover `GordieHowe.SPBCS.Grinding.niProver` run through `queryEncoding`,
`GordieHowe.SPBCS.oracleTest_eq6_fails_eventually`).

- `WinsWith acc`, `winTestProbWith acc`: the event of Prove with the acceptance predicate `acc` (a
  fresh statement accepted under the final oracle), and the probability that an adversary with
  run-time kinds wins it with a query-free test of its workspace; the spBCS compiler's
  `GordieHowe.SPBCS.Wins` and `GordieHowe.SPBCS.winTestProb` are the case `acc = Accepts`.
- `SimExtractionAdversary.acceptsQTestWith acc`: Prove with `acc` and a residual-state test that
  queries the oracle; the spBCS compiler's `GordieHowe.SPBCS.acceptsQTest` is the case `acc = Accepts`.
- `FixedSimExtractionAdversary`: adversaries with a static schedule (`Quantum.IAlg`); with
  channels as steps, their embedding is a query-bounded adversary of `def:adversary`
  (`toQueryBounded`).
- `oracleTestAdversary Pv π₀ law x wit X'`: the honest prover program on `x` with a witness drawn
  from `wit` and coins drawn from `law`, plus one kept query on the uniform superposition of the Merkle-node inputs (`nodeInputs`),
  no proof query; `oracleTestQB`: its embedding, a query-bounded adversary with one query more than the
  prover program; `oracleTestQBTest`: its test (one query to the final oracle, then the projective
  measurement onto that superposition), a residual-state test of the adversaries with run-time
  kinds (`IAlg.QTest.toAdaptive`); the statements below are about them, in the form of the
  query-free headlines (`acceptsQTest`, Unruh's Prove with the test).
- `winTestProbWith_oracleTestQB`: Prove with the test is the probability that `acc` holds for the
  claim of the prover program (the pure run of the adversary followed by the test,
  `OracleProg.pureRun_withTest_keptTest_toAdaptive`).
- `oracleTest_acceptsQTestWith_ge`: Prove passes the test with probability at least `1 − εc` when
  `acc` rejects the claim of the honest prover program with probability at most `εc`.
- `oracleTest_eq6_fails_eventually_with` (and `GordieHowe.SPBCS.oracleTest_eq6_fails_eventually` for the
  spBCS compiler): along a family of instances within the bounds `OracleTestBounds` (statements,
  witness laws and rejection bounds depending on `η`; digests of at least `η` bytes, completeness
  error eventually at most `1/2`), with polynomially bounded assignment lists, eq. (6) fails
  (`Quantum.Eq6Fails`) for all large `η`, for every positive polynomially bounded `p`
  (`Quantum.PolyBounded`), every `d` and every negligible `µ` (`Quantum.Negligible`).
-/

section

namespace GordieHowe.SPBCS

open Finset GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM
open scoped NNReal ENNReal BigOperators

variable {k kN kS L e : ℕ}

/-! ### Oracle inputs -/

/-- **A uniform oracle on bit strings seen through the query encoding is uniform**: an event on
`chainOracle H` for `H` uniform has the probability of that event on a uniform oracle on queries
(the encoding `Query.toBits` is injective). -/
theorem probUniform_chainOracle (E : (Query k kN kS L → Out k e) → Prop) :
    Pr[H ← (Bits (queryBits k kN kS L) → XOut k e) : E (chainOracle H)] =
      Pr[h ← (Query k kN kS L → Out k e) : E h] := by
  have h1 : Pr[H ← (Bits (queryBits k kN kS L) → XOut k e) : E (chainOracle H)] =
      Pr[H ← (Bits (queryBits k kN kS L) → XOut k e) :
        (fun g : Query k kN kS L → XOut k e => E (outEquiv k e ∘ g)) (H ∘ Query.toBits)] := rfl
  rw [h1]
  exact (probUniform_comp_embedding Query.toBits _).trans
    (QROM.probUniform_equiv (Equiv.arrowCongr (Equiv.refl _) (outEquiv k e)) E)

/-- **The Merkle-node inputs** `H(0x02 ‖ left ‖ right)` (`Query.node`), as oracle inputs: the set
`X0` of the oracle-test gap lemma. -/
def nodeInputs : Finset (Bits (queryBits k kN kS L)) :=
  Finset.univ.image fun lr : Digest k × Digest k => Query.toBits (.node lr.1 lr.2 : Query k kN kS L)

theorem nodeInputs_nonempty : (nodeInputs (k := k) (kN := kN) (kS := kS) (L := L)).Nonempty :=
  Finset.univ_nonempty.image _

/-- There are `|Digest k|^2` Merkle-node inputs: the query encoding is injective. -/
theorem card_nodeInputs :
    (nodeInputs (k := k) (kN := kN) (kS := kS) (L := L)).card = Fintype.card (Digest k) ^ 2 := by
  rw [nodeInputs, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_prod, sq]
  intro a b h
  have h' := Query.toBits.injective h
  simp only [Query.node.injEq] at h'
  exact Prod.ext h'.1 h'.2

/-- At least `2^k` Merkle-node inputs. -/
theorem two_pow_le_card_nodeInputs :
    2 ^ k ≤ (nodeInputs (k := k) (kN := kN) (kS := kS) (L := L)).card := by
  rw [card_nodeInputs]
  simp only [Digest, Byte, Fintype.card_fun, Fintype.card_fin]
  calc 2 ^ k ≤ 256 ^ k := Nat.pow_le_pow_left (by norm_num) _
    _ ≤ (256 ^ k) ^ 2 := Nat.le_self_pow (by norm_num) _

/-- At least `2^k` oracle answers: an answer has `k + e` bytes. -/
theorem two_pow_le_card_xOut : 2 ^ k ≤ Fintype.card (XOut k e) := by
  simp only [XOut, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  calc 2 ^ k ≤ 2 ^ (8 * (k + e)) := Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = (2 ^ 8) ^ (k + e) := by rw [pow_mul]

/-- **The error of the oracle-test gap lemma is negligible along a family** whose digests grow (`k η ≥ η`) and whose
assignment lists are polynomially bounded (`ℓ η ≤ C' η^c'`): `(1/√|Y| + √(ℓ/N))² ≤ 2/|Y| + 2ℓ/N`,
both below `2^-η` times a polynomial, so it is eventually below `η^-j` for every `j`. -/
theorem lemma1Error_negligible {k kN kS L e ℓ : ℕ → ℕ} (hk : ∀ η, η ≤ k η) {C' : ℝ} {c' : ℕ}
    (hC' : 0 ≤ C') (hℓ : ∀ᶠ η in Filter.atTop, (ℓ η : ℝ) ≤ C' * (η : ℝ) ^ c') (j : ℕ) :
    ∀ᶠ η : ℕ in Filter.atTop, (η : ℝ) ^ j *
      ((√(Fintype.card (XOut (k η) (e η)) : ℝ))⁻¹ +
        √(ℓ η / (nodeInputs (k := k η) (kN := kN η) (kS := kS η) (L := L η)).card)) ^ 2 ≤ 1 := by
  have ht1 := tendsto_pow_const_div_const_pow_of_one_lt j (by norm_num : (1 : ℝ) < 2)
  have ht2 := tendsto_pow_const_div_const_pow_of_one_lt (j + c') (by norm_num : (1 : ℝ) < 2)
  filter_upwards [hℓ, (tendsto_order.1 ht1).2 (1 / 4) (by norm_num),
    (tendsto_order.1 ht2).2 (1 / (4 * (C' + 1))) (by positivity)] with η hℓη h1 h2
  have h2η : (0 : ℝ) < 2 ^ η := by positivity
  have hY : (2 : ℝ) ^ η ≤ Fintype.card (XOut (k η) (e η)) := by
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (hk η)).trans two_pow_le_card_xOut
  have hN : (2 : ℝ) ^ η ≤ (nodeInputs (k := k η) (kN := kN η) (kS := kS η) (L := L η)).card := by
    exact_mod_cast (Nat.pow_le_pow_right (by norm_num) (hk η)).trans two_pow_le_card_nodeInputs
  have hYpos : (0 : ℝ) < Fintype.card (XOut (k η) (e η)) := h2η.trans_le hY
  have hNpos : (0 : ℝ) < (nodeInputs (k := k η) (kN := kN η) (kS := kS η) (L := L η)).card :=
    h2η.trans_le hN
  set u := (√(Fintype.card (XOut (k η) (e η)) : ℝ))⁻¹
  set v := √((ℓ η : ℝ) / (nodeInputs (k := k η) (kN := kN η) (kS := kS η) (L := L η)).card)
  have hu : u ^ 2 ≤ ((2 : ℝ) ^ η)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt hYpos.le]
    exact inv_anti₀ h2η hY
  have hv : v ^ 2 ≤ C' * (η : ℝ) ^ c' / 2 ^ η := by
    rw [Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hNpos.le)]
    exact div_le_div₀ (by positivity) hℓη h2η hN
  have hsq : (u + v) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (u - v)]
  have hxk : (0 : ℝ) ≤ (η : ℝ) ^ j := by positivity
  calc (η : ℝ) ^ j * (u + v) ^ 2 ≤
        (η : ℝ) ^ j * (2 * ((2 : ℝ) ^ η)⁻¹ + 2 * (C' * (η : ℝ) ^ c' / 2 ^ η)) :=
        mul_le_mul_of_nonneg_left (hsq.trans (by linarith)) hxk
    _ = 2 * ((η : ℝ) ^ j / 2 ^ η) + 2 * C' * ((η : ℝ) ^ (j + c') / 2 ^ η) := by
        rw [pow_add]
        field_simp
    _ ≤ 2 * (1 / 4) + 2 * C' * (1 / (4 * (C' + 1))) := by
        gcongr
    _ ≤ 1 := by
        rw [show 2 * C' * (1 / (4 * (C' + 1))) = C' / (2 * (C' + 1)) by field_simp; ring]
        have : C' / (2 * (C' + 1)) ≤ 1 / 2 := by
          rw [div_le_iff₀ (by positivity)]
          linarith
        linarith

/-- A fixed oracle input, the padding query of the compiled program after the prover's last
query. -/
def padInput : Bits (queryBits k kN kS L) := fun _ => false

/-- The basis state of the kept pair that the test accepts. -/
def keptAccept : Bits (queryBits k kN kS L) × XOut k e := (padInput, 0)

theorem norm_graphState {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    {X0 : Finset X} (hX0 : X0.Nonempty) (G : X → Y) : ‖graphState X0 G‖ = 1 := by
  have hN : (0 : ℝ) < X0.card := Nat.cast_pos.2 hX0.card_pos
  have h : ‖graphState X0 G‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    have hx : ∀ x, ∑ y, ‖graphState X0 G (x, y)‖ ^ 2 =
        if x ∈ X0 then ((√(X0.card : ℝ))⁻¹) ^ 2 else 0 := by
      intro x
      rw [Fintype.sum_eq_single (G x) fun y hy => by simp [graphState, hy]]
      by_cases hx : x ∈ X0
      · simp [graphState, hx]
      · simp [graphState, hx]
    rw [Fintype.sum_congr _ _ hx, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
      nsmul_eq_mul, inv_pow, Real.sq_sqrt hN.le, mul_inv_cancel₀ hN.ne']
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).1 (by rw [h, one_pow])

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t} {X : Type}
  {M : SPBCS Mg P X k kN kS L e} {B : ℕ} [∀ j i, Fintype ((M.comp j).MessageWrite i)]
  {X' : Type} [Fintype X'] [DecidableEq X'] {SC : Type} [Fintype SC] [DecidableEq SC]

/-! ### Prove with an acceptance predicate -/

section Wins

variable (acc : (Bits (queryBits k kN kS L) → XOut k e) → Claim X M.NIProof → Prop)

/-- **The event of Prove with the acceptance predicate `acc`**: no statement sent to the simulator
is the adversary's statement, and `acc` holds for its output under the base oracle `H`
reprogrammed by the simulator's assignments. `Wins` is the case of the composite verifier. -/
def WinsWith {ksA : KindShape (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B)} (A : KindAlg ksA (Claim X M.NIProof))
    (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B) SC) (Q : ℕ)
    (fx : X' → X) (H : Bits (queryBits k kN kS L) → XOut k e) (v : M.Register B A Psim Q) : Prop :=
  (∀ x' ∈ queried A Psim Q v, fx x' ≠ (advOut A Psim Q v).stmt) ∧
    acc (H.reprogram (finalAss A Psim Q v)) (advOut A Psim Q v)

/-- **The probability that an adversary with run-time kinds wins Prove with `acc` and the
query-free test `ok` accepts.** -/
noncomputable def winTestProbWith
    {shA : AlgShape (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B)} (A : AdaptiveIAlg shA (Claim X M.NIProof))
    (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B) SC) (Q : ℕ)
    (fx : X' → X) (ok : A.W → Prop) : ℝ≥0∞ :=
  ((A.toKindAlg.composeBothOut (simExtChallenger Psim Q) id).realLaw (outEquiv k e)).toOuterMeasure
    {p | ∃ v, p.out = some v ∧ WinsWith acc A.toTPKindAlg Psim Q fx ((outEquiv k e).symm ∘ p.oracle) v ∧
      ok (advWorkspace A.toTPKindAlg Psim Q v).1}

/-- **The probability that an adversary with run-time kinds wins Prove with `acc` and the test
`ok` accepts**, averaged over its auxiliary input. -/
noncomputable def SimExtractionAdversary.acceptsTestWith {tq Q : ℕ}
    (𝒜 : M.SimExtractionAdversary B X' tq Q)
    (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B) SC)
    (fx : X' → X) (ok : (a : 𝒜.Aux) → (𝒜.alg a).W → Prop) : ℝ≥0∞ :=
  ∑' a, 𝒜.aux a * winTestProbWith acc (𝒜.alg a) Psim Q fx (ok a)

/-- **The probability that `𝒜` wins Prove with `acc` and its residual-state test accepts** (Unruh
2017, Definition 14, p. 21, Prove with the test `Π^{H_final}`): `acceptsTestWith` of the
adversary followed by the test (`A^Π`). The composite's `acceptsQTest` is the case of its
verifier's acceptance. -/
noncomputable def SimExtractionAdversary.acceptsQTestWith {tq Q tTest : ℕ}
    (𝒜 : M.SimExtractionAdversary B X' tq Q)
    (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B) SC)
    (fx : X' → X) (T : 𝒜.QTest tTest) : ℝ≥0∞ :=
  SimExtractionAdversary.acceptsTestWith acc (𝒜.withTest T) Psim fx T.okWithTest

end Wins

/-! ### Adversaries with a static schedule -/

variable (M B) in
/-- **An adversary with a static schedule in the simulation-extraction game** (proof-internal):
auxiliary input, then an interactive adversary with a static schedule (`Quantum.IAlg`) with
proof queries in the finite type `X'`, replies the simulator's proofs, and output a statement and a
proof; at most `Q` request slots, and at most `tq` queries of its own over its query slots and its
post phase. -/
structure FixedSimExtractionAdversary (X' : Type) [Fintype X'] [DecidableEq X'] (tq Q : ℕ) where
  /-- The values of the auxiliary input. -/
  Aux : Type
  /-- The distribution of the auxiliary input, independent of the oracle. -/
  aux : PMF Aux
  /-- The interactive adversary run on each value. -/
  alg : Aux → IAlg (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B) (Claim X M.NIProof)
  /-- At most `Q` request slots. -/
  requests_le : ∀ a, (alg a).requests ≤ Q
  /-- At most `tq` queries of its own: the query slots and the post phase. -/
  queries_le : ∀ a, (alg a).width * ((alg a).querySlots + (alg a).post) ≤ tq

/-- **A static-schedule adversary whose steps are channels as a query-bounded adversary**
(`Quantum.QueryBoundedAdversary`, the paper's `def:adversary`): at every auxiliary value the
embedding `IAlg.toAdaptive` (`Quantum.QueryBoundedAdversary.ofIAlg`), with the query count of the
static schedule. -/
def FixedSimExtractionAdversary.toQueryBounded {tq Q : ℕ}
    (𝒜 : M.FixedSimExtractionAdversary B X' tq Q) (h : ∀ a, (𝒜.alg a).TracePreserving) :
    M.QBSimExtractionAdversary B X' tq :=
  QueryBoundedAdversary.ofIAlg 𝒜.aux 𝒜.alg h 𝒜.queries_le

/-! ### The adversary of the oracle-test gap lemma and its test -/

section Lemma1

variable {Wit C : Type}
  (Pv : NARG.Prover (Bits (queryBits k kN kS L)) (XOut k e) X Wit (M.Response B) C)
  (π₀ : X → Wit → C → M.NIProof) (law : PMF C)

/-- A response read as a proof, with the fallback `π₀` where no proof was built. -/
def responseProof (π₀ : M.NIProof) : M.Response B → M.NIProof
  | none => π₀
  | some π => π.1

/-- **The honest prover program as a claim program**: `Pv` at the statement `x`, the witness `w`
and the coins `c`, its response read as a proof of `x` (the fallback `π₀ x w c` where the response
is `unparsed`).

Running time: that of the prover program (at most `Pv.q` queries), then a constant-time read of
the response. This running time is argued here, not proved in Lean. -/
def claimProg (x : X) (w : Wit) (c : C) :
    OracleProg (Bits (queryBits k kN kS L)) (XOut k e) (Claim X M.NIProof) :=
  (Pv.prog x w c).bind fun r => .pure ⟨x, responseProof (π₀ x w c) r⟩

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
theorem length_trace_claimProg_le (x : X) (w : Wit) (c : C)
    (H : Bits (queryBits k kN kS L) → XOut k e) :
    ((claimProg Pv π₀ x w c).trace H).length ≤ Pv.q := by
  rw [claimProg, OracleProg.trace_bind, OracleProg.trace_pure, List.append_nil]
  exact Pv.prog_queries x w c H

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The claim of the claim program** is the statement with the proof read from the prover's
response. -/
theorem run_claimProg (x : X) (w : Wit) (c : C) (H : Bits (queryBits k kN kS L) → XOut k e) :
    (claimProg Pv π₀ x w c).run H = ⟨x, responseProof (π₀ x w c) (Pv.toFn.prove H x w c)⟩ := by
  rw [claimProg, OracleProg.run_bind]
  rfl

variable (M B) in
/-- **The adversary of the oracle-test gap lemma**: on the auxiliary input of a
witness `w` (drawn from `wit`) and the prover's coins `c` (drawn from `law`), the compilation of
`claimProg Pv π₀ x w c` with one extra query on the uniform superposition of the Merkle-node
inputs with the answer register at `0`, whose registers it keeps (`OracleProg.toIAlg`); its
statement is `x`, it makes no proof query (`Q = 0`) and at most `Pv.q + 1` queries.

Running time: the prover program with basis-state queries (a classical deterministic computation
given the coins, made reversible), each answer recorded in a table of `Pv.q` answers, plus one
query on the uniform superposition of the Merkle-node inputs, prepared from `|padInput, 0⟩` by one
`X` gate on the tag bit and `16k` Hadamard gates (`GordieHowe/Model/QROM/QueryBits.lean`); polynomial when the
prover program is. This running time is argued here, not proved in Lean. -/
noncomputable def oracleTestAdversary (x : X) (wit : PMF Wit) (X' : Type) [Fintype X']
    [DecidableEq X'] [Nonempty X'] : M.FixedSimExtractionAdversary B X' (Pv.q + 1) 0 where
  Aux := Wit × C
  aux := wit.bind fun w => law.map fun c => (w, c)
  alg a := OracleProg.toIAlg (Req := X') (claimProg Pv π₀ x a.1 a.2) Pv.q padInput
    (zeroUniform nodeInputs) (norm_graphState nodeInputs_nonempty 0)
  requests_le a := by
    simp [IAlg.requests]
  queries_le a := by
    simp [IAlg.querySlots, IAlg.querySlotSet]

variable (M B) in
/-- **The adversary of the oracle-test gap lemma as a query-bounded adversary** (`def:adversary`): the embedding of
`oracleTestAdversary` into the adversaries with run-time kinds (`Quantum.QueryBoundedAdversary.ofIAlg`),
whose steps are basis permutations (`OracleProg.toIAlg_tracePreserving`), with at most `Pv.q + 1`
queries and no proof query.

Running time: that of `oracleTestAdversary`. This running time is argued here, not proved in
Lean. -/
noncomputable def oracleTestQB (x : X) (wit : PMF Wit) (X' : Type) [Fintype X'] [DecidableEq X']
    [Nonempty X'] : M.QBSimExtractionAdversary B X' (Pv.q + 1) :=
  (oracleTestAdversary M B Pv π₀ law x wit X').toQueryBounded fun a =>
    OracleProg.toIAlg_tracePreserving (Req := X') (Resp := M.Response B)
      (claimProg Pv π₀ x a.1 a.2) Pv.q padInput (zeroUniform nodeInputs)
      (norm_graphState nodeInputs_nonempty 0)

/-- **The test of the oracle-test gap lemma**, for the query-bounded adversary
`oracleTestQB`: at each auxiliary value, the test of the kept registers (`OracleProg.keptTest`),
lifted to the embedding (`IAlg.QTest.toAdaptive`): one query that uncomputes the kept answer,
then the projective measurement onto the uniform superposition of the Merkle-node inputs with the
answer register at `0`; one query.

Running time: one query and the inverse of the state preparation (`O(k)` gates).
This running time is argued here, not proved in Lean. -/
noncomputable def oracleTestQBTest (x : X) (wit : PMF Wit) (X' : Type) [Fintype X']
    [DecidableEq X'] [Nonempty X'] :
        ((oracleTestQB M B Pv π₀ law x wit X').toSimExtraction 0).QTest 1 where
  test a := (OracleProg.keptTest (Req := X') (claimProg Pv π₀ x a.1 a.2) Pv.q padInput
    (zeroUniform nodeInputs) (norm_graphState nodeInputs_nonempty 0) keptAccept).toAdaptive
  queries_le _ := le_rfl

variable [Nonempty X'] (acc : (Bits (queryBits k kN kS L) → XOut k e) → Claim X M.NIProof → Prop)

set_option hygiene false in
/-- The compiled claim program, in the proof below. -/
local notation "𝔸" => OracleProg.toIAlg (Req := X') (Resp := M.Response B)
  (claimProg Pv π₀ x a.1 a.2) Pv.q padInput (zeroUniform nodeInputs)
  (norm_graphState nodeInputs_nonempty 0)

set_option hygiene false in
/-- The lifted test, in the proof below. -/
local notation "𝕋" => (OracleProg.keptTest (Req := X') (Resp := M.Response B)
  (claimProg Pv π₀ x a.1 a.2) Pv.q padInput (zeroUniform nodeInputs)
  (norm_graphState nodeInputs_nonempty 0) keptAccept).toAdaptive

omit [∀ j i, Nonempty ((P j).Challenge i)] in
-- TODO(unbundle-M4): `oracleTestDStar`, `oracleTestVStar`, `outLaw_oracleTest_withTest` and
-- `winsWith_oracleTestVStar_iff` split `winTestProbWith_oracleTestQB` to fit the default heartbeat
-- budget; fold back once the shape comparisons there are syntactic
/-- The final basis state of the compiled claim program followed by its kept test, at the
oracle `H`. -/
noncomputable abbrev oracleTestDStar (x : X) (a : Wit × C) (H : Bits (queryBits k kN kS L) → XOut k e) :
    DReg ((𝔸).toAdaptive.withTest 𝕋).W ((𝔸).toAdaptive.withTest 𝕋).width (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B) :=
    (𝔸).toAdaptive.copySplit.symm ((𝔸).cntSplit.symm
      ((((OracleProg.tab (claimProg Pv π₀ x a.1 a.2) Pv.q padInput H Pv.q, keptAccept),
        (OracleProg.req₀, none)),
        fun _ => (OracleProg.xs (claimProg Pv π₀ x a.1 a.2) padInput H Pv.q, 0)), (𝔸).cntFinal),
      (𝔸).toAdaptive.outRep ((OracleProg.tab (claimProg Pv π₀ x a.1 a.2) Pv.q padInput H Pv.q,
        keptAccept), (𝔸).cntFinal))

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- The final classical state of the compiled claim program followed by its kept test, composed
with the challenger `Ch`, at the oracle `H` and the coins `c`. -/
noncomputable abbrev oracleTestVStar (x : X) (a : Wit × C) (Ch : Challenger (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B))
    (H : Bits (queryBits k kN kS L) → XOut k e) (c : Ch.Coins) :
    ((𝔸).toAdaptive.withTest 𝕋).toKindAlg.CW Ch :=
    ((𝔸).toAdaptive.withTest 𝕋).core.cwLift Ch (queryCount (𝔸).sched) (cntAt (𝔸).sched ((𝔸).toAdaptive.withTest 𝕋).core.slots)
      (((𝔸).toAdaptive.withTest 𝕋).core.blankReg Ch (oracleTestDStar (M := M) (B := B) (X' := X') Pv π₀ x a H) c)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The output law of the compiled claim program followed by its kept test**: the final basis
state, with the challenger's coins. -/
theorem outLaw_oracleTest_withTest (x : X) (a : Wit × C) (Ch : Challenger (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B))
    (H : Bits (queryBits k kN kS L) → XOut k e) :
    (((𝔸).toAdaptive.withTest 𝕋).toKindAlg.composeBothOut Ch id).outLaw H =
      Ch.coins.map fun c => some (oracleTestVStar (M := M) (B := B) (X' := X') Pv π₀ x a Ch H c) := by
  classical
  set C := Ch
  set dStar := oracleTestDStar (M := M) (B := B) (X' := X') Pv π₀ x a
  set vStar := oracleTestVStar (M := M) (B := B) (X' := X') Pv π₀ x a Ch
  have hinit := (𝔸).toAdaptive.withTest_init_of_proj ((𝔸).toKindAlg_init_of_proj
    (ψ := OracleProg.initVec (claimProg Pv π₀ x a.1 a.2) Pv.q padInput (zeroUniform nodeInputs)) rfl)
  refine pmf_eq_of_apply_some fun v => ?_
  have h := ((𝔸).toAdaptive.withTest 𝕋).core.outLaw_composeBothOut_toAdaptive_of_pure C (sched := (𝔸).sched)
          (fun w => (𝔸).toKindAlg_kind_eq_false (fun _ => rfl) w.1) (fun _ => rfl)
    ((𝔸).toAdaptive.withTestMat 𝕋 (fun k => (𝔸).cntMat ((1 : Matrix _ _ ℂ).submatrix (OracleProg.stepPerm (claimProg Pv π₀ x a.1 a.2) Pv.q padInput k).symm (Equiv.refl _)) k) (fun b => (𝔸).cntLift (OracleProg.keptTestMat Pv.q (zeroUniform nodeInputs) (norm_graphState nodeInputs_nonempty 0) keptAccept b))) ((𝔸).toAdaptive.withTestStep_pureAt 𝕋
      (fun _ => ⟨(), (𝔸).toKindAlg_step_pureAt (KrausMap.pureAt_ofPerm _)⟩)
      (fun b => ⟨(), IAlg.QTest.toAdaptive_step_pureAt _
        (OracleProg.keptTest_step_pureAt _ _ _ _ _ _ b)⟩)) hinit
    id H v
  -- transport along the shape first, so that the comparison of the two shapes (the budget
  -- `queryCount (𝔸).sched` against the copy shape's) happens once, at the shape
  have key : ∀ {sh' : AlgShape (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B)}
      (B' : AdaptiveIAlg sh' (Claim X M.NIProof)) (_ : (𝔸).toAdaptive.toShape.withTestS (𝕋).batches (𝕋).R = sh')
      (_ : HEq ((𝔸).toAdaptive.withTest 𝕋) B') (v' : B'.toKindAlg.CW C), HEq v v' →
      (((𝔸).toAdaptive.withTest 𝕋).toKindAlg.composeBothOut C id).outLaw H (some v) =
        (B'.toKindAlg.composeBothOut C id).outLaw H (some v') := by
    rintro _ _ rfl ⟨⟩ _ ⟨⟩
    rfl
  refine (key (((𝔸).toAdaptive.withTest 𝕋).core.toAdaptive (queryCount (𝔸).sched)) rfl HEq.rfl v
    HEq.rfl).trans (h.trans ?_)
  -- TODO(unbundle-M4): replace by a named copy register (`A.CopyReg`, a def with a one-step
  -- instance, so that instance search stops at it) in AdaptiveTest.lean; the default search
  -- exceeds its size limit
  let : Fintype (DReg ((𝔸).toAdaptive.withTest 𝕋).W ((𝔸).toAdaptive.withTest 𝕋).width
      (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B)) :=
    @instFintypeProd _ _ (@instFintypeProd _ _ inferInstance inferInstance) inferInstance
  simp only [OracleProg.pureRun_withTest_keptTest_toAdaptive (Req := X') (Resp := M.Response B)
    (claimProg Pv π₀ x a.1 a.2) Pv.q padInput H (zeroUniform nodeInputs)
    (norm_graphState nodeInputs_nonempty 0) keptAccept]
  refine Eq.trans (congrArg ENNReal.ofReal (Finset.sum_congr rfl fun c _ =>
    congrArg ((C.coins c).toReal * ·) (?_ : _ = if vStar H c = v then (1 : ℝ) else 0))) ?_
  · refine (Finset.sum_eq_single (dStar H) (fun d _ hd => ?_)
      (fun h => absurd (Finset.mem_univ _) h)).trans ?_
    · simp only [OracleProg.norm_copyVec_liftCnt_regVec_single_sq (Req := X') (Resp := M.Response B)
        (claimProg Pv π₀ x a.1 a.2) Pv.q padInput (zeroUniform nodeInputs)
        (norm_graphState nodeInputs_nonempty 0)]
      split_ifs <;> rfl
    · simp only [OracleProg.norm_copyVec_liftCnt_regVec_single_sq (Req := X') (Resp := M.Response B)
        (claimProg Pv π₀ x a.1 a.2) Pv.q padInput (zeroUniform nodeInputs)
        (norm_graphState nodeInputs_nonempty 0)]
      by_cases hv : vStar H c = v
      · simp only [hv, ↓reduceIte]
        split_ifs with h1 h2 <;> first | rfl | exact absurd rfl h2 | exact absurd hv h1
      · simp only [hv, ↓reduceIte]
        split_ifs with h1 h2 <;> first | rfl | exact absurd h1 hv
  rw [PMF.map_apply, tsum_fintype, ENNReal.ofReal_sum_of_nonneg fun c _ => by positivity]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hv : vStar H c = v
  · simp [hv, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
  · simp [hv, Ne.symm hv]


omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The event of the Prove-with-test probability at the final state**: the adversary makes no
proof query and its output is the claim of the prover program, so the event holds iff `acc`
holds for that claim. -/
theorem winsWith_oracleTestVStar_iff (x : X) (wit : PMF Wit) (a : Wit × C)
    (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B) SC)
    (fx : X' → X) (H : Bits (queryBits k kN kS L) → XOut k e) (c : (simExtChallenger Psim 0).Coins) :
    (WinsWith acc ((𝔸).toAdaptive.withTest 𝕋).toTPKindAlg Psim 0 fx H (oracleTestVStar (M := M) (B := B) (X' := X') Pv π₀ x a (simExtChallenger Psim 0) H c) ∧
      (oracleTestQBTest Pv π₀ law x wit X').okWithTest a
        (advWorkspace ((𝔸).toAdaptive.withTest 𝕋).toTPKindAlg Psim 0 (oracleTestVStar (M := M) (B := B) (X' := X') Pv π₀ x a (simExtChallenger Psim 0) H c)).1) ↔
      acc H ((claimProg Pv π₀ x a.1 a.2).run H) := by
  set vStar := oracleTestVStar (M := M) (B := B) (X' := X') Pv π₀ x a (simExtChallenger Psim 0)
  -- the event at each oracle and coins
  have hq : ∀ H c, queried ((𝔸).toAdaptive.withTest 𝕋).toTPKindAlg Psim 0 (vStar H c) = [] := fun H c => by
    unfold queried KindAlg.stateAt
    erw [Challenger.regState_blank]
    rfl
  have hf : ∀ H c, finalAss ((𝔸).toAdaptive.withTest 𝕋).toTPKindAlg Psim 0 (vStar H c) = [] := fun H c => by
    unfold finalAss KindAlg.postAss KindAlg.stateAt
    erw [Challenger.regState_blank]
  have ho : ∀ H c, advOut ((𝔸).toAdaptive.withTest 𝕋).toTPKindAlg Psim 0 (vStar H c) =
      (claimProg Pv π₀ x a.1 a.2).run H := fun H c => by
    show (𝔸).toAdaptive.out ((𝔸).toAdaptive.outRep
      ((OracleProg.tab (claimProg Pv π₀ x a.1 a.2) Pv.q padInput H Pv.q, keptAccept),
        (𝔸).cntFinal)) = _
    refine ((𝔸).toAdaptive.out_outRep _).trans ?_
    show (OracleProgAns.result (claimProg Pv π₀ x a.1 a.2) (OracleProg.answers Pv.q
      (OracleProg.tab (claimProg Pv π₀ x a.1 a.2) Pv.q padInput H Pv.q) Pv.q)).getD
        ((claimProg Pv π₀ x a.1 a.2).run 0) = _
    rw [OracleProg.result_answers_tab (claimProg Pv π₀ x a.1 a.2) Pv.q padInput H
      (length_trace_claimProg_le Pv π₀ x a.1 a.2 H), Option.getD_some]
  have hok : (oracleTestQBTest Pv π₀ law x wit X').okWithTest a
      (advWorkspace ((𝔸).toAdaptive.withTest 𝕋).toTPKindAlg Psim 0 (vStar H c)).1 := rfl
  rw [WinsWith, hq, hf, ho]
  simp only [List.not_mem_nil, IsEmpty.forall_iff, forall_const, true_and, and_iff_left hok]
  rfl


-- TODO(unbundle-M4): `key`/`t2` transport and the folded `show`; remove once M1b's named register
-- types and shape-indexed AdaptiveIAlg make both sides one instance path
omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The Prove-with-test probability of one auxiliary value** is the probability that `acc`
holds for the claim of the prover program, over a uniform oracle `H`: the adversary makes no
proof query, so the final oracle is `H`, the kept registers hold the graph state of `H` on the
Merkle-node inputs and the test accepts. -/
theorem winTestProbWith_oracleTestQB (x : X) (wit : PMF Wit) (a : Wit × C)
    (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B) SC)
    (fx : X' → X) :
    winTestProbWith acc ((((oracleTestQB M B Pv π₀ law x wit X').toSimExtraction 0).alg a).withTest
      ((oracleTestQBTest Pv π₀ law x wit X').test a)) Psim 0 fx
      ((oracleTestQBTest Pv π₀ law x wit X').okWithTest a) =
      Pr[H ← (Bits (queryBits k kN kS L) → XOut k e) : acc H ((claimProg Pv π₀ x a.1 a.2).run H)] := by
  classical
  set C := simExtChallenger Psim 0
  set vStar := oracleTestVStar (M := M) (B := B) (X' := X') Pv π₀ x a C
  have hlaw := outLaw_oracleTest_withTest Pv π₀ x a C
  have hwin := winsWith_oracleTestVStar_iff (acc := acc) Pv π₀ law x wit a Psim fx
  -- the probability
  show winTestProbWith acc ((𝔸).toAdaptive.withTest 𝕋) Psim 0 fx
    ((oracleTestQBTest Pv π₀ law x wit X').okWithTest a) = _
  unfold winTestProbWith
  show (((((𝔸).toAdaptive.withTest 𝕋).toKindAlg.composeBothOut C id).realLaw (outEquiv k e)).toOuterMeasure
    {o | ∃ v, o.out = some v ∧ WinsWith acc ((𝔸).toAdaptive.withTest 𝕋).toTPKindAlg Psim 0 fx ((outEquiv k e).symm ∘ o.oracle) v ∧
      (oracleTestQBTest Pv π₀ law x wit X').okWithTest a
        (advWorkspace ((𝔸).toAdaptive.withTest 𝕋).toTPKindAlg Psim 0 v).1}) = _
  unfold Alg.realLaw
  rw [PMF.toOuterMeasure_bind_apply, probUniform, PMF.toOuterMeasure_apply]
  refine tsum_congr fun H => ?_
  rw [hlaw, PMF.map_comp, PMF.toOuterMeasure_map_apply]
  have hset : ((fun o => (⟨o, outEquiv k e ∘ H⟩ : Outcome _ _ _)) ∘
      fun c => some (vStar H c)) ⁻¹'
      {o | ∃ v, o.out = some v ∧ WinsWith acc ((𝔸).toAdaptive.withTest 𝕋).toTPKindAlg Psim 0 fx ((outEquiv k e).symm ∘ o.oracle) v ∧
        (oracleTestQBTest Pv π₀ law x wit X').okWithTest a
          (advWorkspace ((𝔸).toAdaptive.withTest 𝕋).toTPKindAlg Psim 0 v).1} =
      {_c | acc H ((claimProg Pv π₀ x a.1 a.2).run H)} := by
    ext c
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, Option.some.injEq,
      exists_eq_left', ← Function.comp_assoc, Equiv.symm_comp_self, Function.id_comp]
    exact hwin H c
  rw [hset]
  by_cases hG : acc H ((claimProg Pv π₀ x a.1 a.2).run H)
  · have h1 : C.coins.toOuterMeasure {_c | acc H ((claimProg Pv π₀ x a.1 a.2).run H)} = 1 :=
      (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun _ _ => hG
    rw [h1]
    simp [Set.indicator]
    exact hG
  · have h0 : C.coins.toOuterMeasure {_c | acc H ((claimProg Pv π₀ x a.1 a.2).run H)} = 0 :=
      (PMF.toOuterMeasure_apply_eq_zero_iff _ _).2 (Set.disjoint_left.2 fun _ _ h => hG h)
    rw [h0]
    simp [Set.indicator]
    exact fun h => absurd h hG

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- The Prove-with-test probability is at most `1`. -/
theorem oracleTest_acceptsQTestWith_le_one (x : X) (wit : PMF Wit)
    (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B) SC)
    (fx : X' → X) :
    SimExtractionAdversary.acceptsQTestWith acc
      ((oracleTestQB M B Pv π₀ law x wit X').toSimExtraction 0) Psim fx
      (oracleTestQBTest Pv π₀ law x wit X') ≤ 1 := by
  show ∑' a, (oracleTestAdversary M B Pv π₀ law x wit X').aux a * winTestProbWith acc _ Psim 0 fx _
    ≤ 1
  calc _ ≤ ∑' a, (oracleTestAdversary M B Pv π₀ law x wit X').aux a * 1 :=
        ENNReal.tsum_le_tsum fun a => mul_le_mul' le_rfl (PMF.toOuterMeasure_apply_le_one _ _)
    _ = 1 := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The oracle-test gap lemma, for Prove**: for the query-bounded adversary
`oracleTestQB M B Pv π₀ law x wit X'` and its test `oracleTestQBTest`, the probability of winning Prove
with `acc` and the test accepting is at least `1 − εc`, against any simulator, when `acc` rejects
the claim of the prover program on `x` with probability at most `εc` at every witness of `wit` and
all coins (`hc`). -/
theorem oracleTest_acceptsQTestWith_ge {εc : ℝ≥0∞} (x : X) (wit : PMF Wit)
    (hc : ∀ w ∈ wit.support, ∀ c, Pr[H ← (Bits (queryBits k kN kS L) → XOut k e) :
      ¬ acc H ((claimProg Pv π₀ x w c).run H)] ≤ εc)
    (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B) SC)
    (fx : X' → X) :
    1 - εc ≤ SimExtractionAdversary.acceptsQTestWith acc
      ((oracleTestQB M B Pv π₀ law x wit X').toSimExtraction 0) Psim fx
      (oracleTestQBTest Pv π₀ law x wit X') := by
  have hper : ∀ a, (oracleTestAdversary M B Pv π₀ law x wit X').aux a ≠ 0 →
      1 - εc ≤ winTestProbWith acc ((((oracleTestQB M B Pv π₀ law x wit X').toSimExtraction 0).alg
        a).withTest ((oracleTestQBTest Pv π₀ law x wit X').test a)) Psim 0 fx
        ((oracleTestQBTest Pv π₀ law x wit X').okWithTest a) := by
    intro a ha
    have hw : a.1 ∈ wit.support := by
      obtain ⟨w, hw, hc⟩ := (PMF.mem_support_bind_iff
        (wit) (fun w => law.map fun c => (w, c)) a).1 ha
      rw [PMF.support_map] at hc
      obtain ⟨c, _, rfl⟩ := hc
      exact hw
    rw [winTestProbWith_oracleTestQB Pv π₀ law acc x wit a Psim fx]
    have hadd := probUniform_add_not (C := Bits (queryBits k kN kS L) → XOut k e) fun H =>
      acc H ((claimProg Pv π₀ x a.1 a.2).run H)
    rw [ENNReal.eq_sub_of_add_eq (ne_top_of_le_ne_top ENNReal.one_ne_top
      (le_of_le_of_eq le_add_self hadd)) hadd]
    exact tsub_le_tsub_left (hc a.1 hw a.2) 1
  show 1 - εc ≤ ∑' a, (oracleTestAdversary M B Pv π₀ law x wit X').aux a *
    winTestProbWith acc ((((oracleTestQB M B Pv π₀ law x wit X').toSimExtraction 0).alg a).withTest
      ((oracleTestQBTest Pv π₀ law x wit X').test a)) Psim 0 fx
      ((oracleTestQBTest Pv π₀ law x wit X').okWithTest a)
  calc 1 - εc
      = ∑' a, (oracleTestAdversary M B Pv π₀ law x wit X').aux a * (1 - εc) := by
        rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    _ ≤ _ := ENNReal.tsum_le_tsum fun a => by
        by_cases ha : (oracleTestAdversary M B Pv π₀ law x wit X').aux a = 0
        · simp [ha]
        · exact mul_le_mul' le_rfl (hper a ha)

end Lemma1

/-! ### Families: eq. (6) fails eventually -/

section Family

variable [Nonempty X']

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **Eq. (6) fails eventually along a family, for every blind extractor** (Unruh 2017, Definition
14, p. 21: "a polynomial `p > 0`" and "a negligible `µ`"): for a family of
models `M η` with digests of at least `η` bytes (`hk`), prover programs `Pv η` with coin laws `law η` and acceptance
predicates `acc η` that reject the claim of the prover program on the statement `x η` with
probability at most `εc η` at every witness of the witness law `wit η` and all coins (`hc`), `εc η` eventually at most `1/2` (`hεc`), and
extractors blind on the Merkle-node inputs whose assignment lists have polynomially bounded length
`ℓ η` (`hℓ`), the adversary of the oracle-test gap lemma, a query-bounded adversary of
`def:adversary` (`oracleTestQB`), and its test (`oracleTestQBTest`) make eq. (6) fail for all large
`η`, for every positive polynomially bounded `p`, every exponent `d` and every negligible `µ`
(`Quantum.eq6_fails_eventually`, `lemma1Error_negligible`). -/
theorem oracleTest_eq6_fails_eventually_with {k kN kS L e : ℕ → ℕ}
    {M : ∀ η, SPBCS Mg P X (k η) (kN η) (kS η) (L η) (e η)} {B : ℕ → ℕ}
    [∀ η j i, Fintype (((M η).comp j).MessageWrite i)] {Wit : Type} {Cn : ℕ → Type}
    (Pv : ∀ η, NARG.Prover (Bits (queryBits (k η) (kN η) (kS η) (L η))) (XOut (k η) (e η)) X Wit
      ((M η).Response (B η)) (Cn η))
    (π₀ : ∀ η, X → Wit → Cn η → (M η).NIProof) (law : ∀ η, PMF (Cn η))
    (acc : ∀ η, (Bits (queryBits (k η) (kN η) (kS η) (L η)) → XOut (k η) (e η)) →
      Claim X (M η).NIProof → Prop)
    {εc : ℕ → ℝ≥0∞} (x : ℕ → X) (wit : ℕ → PMF Wit)
    (hc : ∀ η, ∀ w ∈ (wit η).support, ∀ c,
      Pr[H ← (Bits (queryBits (k η) (kN η) (kS η) (L η)) → XOut (k η) (e η)) :
        ¬ acc η H ((claimProg (Pv η) (π₀ η) (x η) w c).run H)] ≤ εc η)
    (hεc : ∀ᶠ η in Filter.atTop, εc η ≤ 1 / 2) (hk : ∀ η, η ≤ k η)
    (Psim : ∀ η, NARG.Simulator (Bits (queryBits (k η) (kN η) (kS η) (L η))) (XOut (k η) (e η)) X'
      ((M η).Response (B η)) SC)
    (fx : X' → X) {ℓ : ℕ → ℕ} (hℓ : PolyBounded fun η => (ℓ η : ℝ))
    (Ext : ∀ η, BlindExtractor (Bits (queryBits (k η) (kN η) (kS η) (L η))) (XOut (k η) (e η))
      nodeInputs (ℓ η))
    {p μ : ℕ → ℝ} (hp : ∀ η, 0 < p η) (hpoly : PolyBounded p) (d : ℕ) (hμ : Negligible μ) :
    ∀ᶠ η in Filter.atTop, Eq6Fails (Ext η).extractAccept
      (SimExtractionAdversary.acceptsQTestWith (acc η)
          ((oracleTestQB (M η) (B η) (Pv η) (π₀ η) (law η) (x η) (wit η) X').toSimExtraction 0)
          (Psim η) fx
          (oracleTestQBTest (Pv η) (π₀ η) (law η) (x η) (wit η) X')).toReal (p η) d (μ η) := by
  obtain ⟨C', c', hℓ⟩ := hℓ
  have hC' : 0 ≤ C' := by
    obtain ⟨η, hη, h1⟩ := (hℓ.and (Filter.eventually_ge_atTop 1)).exists
    have hpos : (0 : ℝ) < (η : ℝ) ^ c' := pow_pos (by exact_mod_cast h1) _
    exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans hη) hpos
  refine Quantum.eq6_fails_eventually (a := fun η => ((√(Fintype.card (XOut (k η) (e η)) : ℝ))⁻¹ +
      √(ℓ η / (nodeInputs (k := k η) (kN := kN η) (kS := kS η) (L := L η)).card)) ^ 2)
    (ε := fun η => (εc η).toReal) hp hpoly ?_ ?_ ?_ (lemma1Error_negligible hk hC' hℓ) hμ
  · filter_upwards [hεc] with η hη
    have hη1 : εc η ≤ 1 := hη.trans (by norm_num)
    have h1 := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top
      (oracleTest_acceptsQTestWith_le_one (Pv η) (π₀ η) (law η) (acc η) (x η) (wit η) (Psim η) fx))
      (oracleTest_acceptsQTestWith_ge (Pv η) (π₀ η) (law η) (acc η) (x η) (wit η) (hc η) (Psim η) fx)
    rwa [ENNReal.toReal_sub_of_le hη1 ENNReal.one_ne_top, ENNReal.toReal_one] at h1
  · filter_upwards [hεc] with η hη
    have := ENNReal.toReal_mono (by norm_num) hη
    simpa using this
  · exact Filter.Eventually.of_forall fun η => (Ext η).extractAccept_le nodeInputs_nonempty

end Family

end
end GordieHowe.SPBCS

end

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM
open scoped NNReal ENNReal BigOperators

variable {ι : Type} {t : SPTerm ι} {Mg : Merges t} {k kN kS L e : ℕ} {n : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (n j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)] {X : Type}

/-- **The bounds of a family of instances for the oracle test**, for a family of models `M η` of
one composite and IOP rejection bounds `ε η`:
- `k_ge`: digests of at least `η` bytes;
- `completenessError_le`: the completeness error `completenessError (ε η)` is eventually at most
  `1/2`.

These are the hypotheses the probability inequality of `oracleTest_eq6_fails_eventually` uses.
Unruh's Definition 14 (p. 21) also quantifies over polynomial-time adversaries and tests. The
development has no cost model for quantum algorithms, so that the adversary and test of the
oracle-test gap lemma run in polynomial time is argued in the paper, not proved in Lean: the honest
IOP prover's running time is polynomial in the lengths of the statement and the witness, the
compiled honest prover adds hashing and Merkle trees on inputs of at most `L` bytes, and the
adversary and test add one query each, one `X` gate and `16k` Hadamard gates
(`oracleTestAdversary`, `oracleTestQBTest`). -/
structure OracleTestBounds {ρ : GrindRoles n} {k kN kS L e : ℕ → ℕ}
    (M : ∀ η, SPBCS Mg (withGrindingP P ρ) X (k η) (kN η) (kS η) (L η) (e η)) (ε : ℕ → ℝ≥0∞) :
    Prop where
  /-- Digests have at least `η` bytes. -/
  k_ge : ∀ η, η ≤ k η
  /-- The completeness error is eventually at most `1/2`. -/
  completenessError_le : ∀ᶠ η in Filter.atTop, (M η).completenessError (ε η) ≤ 1 / 2

section

variable {ρ : GrindRoles n} {M : SPBCS Mg (withGrindingP P ρ) X k kN kS L e} {B : ℕ}
  [∀ j i, Fintype ((M.comp j).MessageWrite i)] (Λ : SiteLayout Mg)
  {X' : Type} [Fintype X'] [DecidableEq X'] {SC : Type} [Fintype SC] [DecidableEq SC]
  (G : Internal.GrindSearch M) {E : (j : ι) → (M.comp j).Encoder} {V : X → FullTr P t → Bool}
  {Qs : ∀ x, M.IOPQueries (withGrindingV V ρ) x} {Wit R : Type} [Fintype R] [Nonempty R]
  (honest : Wit → R → CausalProver P t X)

variable (E Qs) in
/-- **The fallback proof of the claim program** at the honest spBCS prover grinding over `honest`:
the honest proof against the zero oracle (never read for an honest proof within the proof
bound). -/
noncomputable def honestFallback (x : X) (w : Wit)
    (c : SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R)) : M.NIProof :=
  Internal.prove G ((honest w c.coins.iop).withGrinding ρ) x c.salt E c.coins.merkleSalts (chainOracle 0)
    (Qs x)

variable (M E) in
/-- **The encoded honest spBCS prover** grinding over `honest`: `niProver` with an optional proof,
run through `queryEncoding`. -/
abbrev honestEncoded (hb : M.FormatBounds Qs B B) :=
  ((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding ρ) G E hb).mapOutput some).encode
    queryEncoding

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The claim program of the honest spBCS prover returns the honest proof** when `B` bounds
the proof format (`hb`). -/
theorem run_claimProg_niProver (hc : ColsIgnoreNonce E) {MV : CausalViews (withGrindingP P ρ) t} (VE : M.ViewEncoder E Qs MV)
    (hb : M.FormatBounds Qs B B) (x : X)
    (w : Wit) (c : SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R))
    (H : Bits (queryBits k kN kS L) → XOut k e) :
    (claimProg (M.honestEncoded Λ G E honest hb) (honestFallback G E Qs honest) x w c).run H =
      ⟨x, Internal.prove G ((honest w c.coins.iop).withGrinding ρ) x c.salt E c.coins.merkleSalts
        (chainOracle H) (Qs x)⟩ := by
  rw [run_claimProg, NARG.Prover.toFn_encode_prove, NARG.Prover.toFn_mapOutput_prove,
    decode_queryEncoding]
  exact congrArg (Claim.mk x) (M.toFn_niProver Λ _ G E hc VE hb _ x w c)

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The spBCS verifier rejects the claim of the honest prover program** with probability at
most `completenessError ε` (`prob_not_accepts_prove_le`). -/
theorem prob_not_accepts_claimProg_le (hc : ColsIgnoreNonce E) {MV : CausalViews (withGrindingP P ρ) t} (VE : M.ViewEncoder E Qs MV)
    (hb : M.FormatBounds Qs B B)
    {ε : ℝ≥0∞} (x : X) (w : Wit) (c : SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R))
    (hε : Pr[ch ← Chs P t : V x ((honest w c.coins.iop).run x ch) ≠ true] ≤ ε) :
    Pr[H ← (Bits (queryBits k kN kS L) → XOut k e) :
        ¬ (fun H (o : Claim X M.NIProof) => M.Accepts (chainOracle H) o.stmt o.proof (Qs o.stmt)) H
          ((claimProg (M.honestEncoded Λ G E honest hb) (honestFallback G E Qs honest) x w c).run
            H)] ≤
      M.completenessError ε := by
  have hfun : ∀ H, ((fun H (o : Claim X M.NIProof) => M.Accepts (chainOracle H) o.stmt o.proof
      (Qs o.stmt)) H
        ((claimProg (M.honestEncoded Λ G E honest hb) (honestFallback G E Qs honest) x w c).run
          H)) =
      M.Accepts (chainOracle H) x
        (Internal.prove G ((honest w c.coins.iop).withGrinding ρ) x c.salt E c.coins.merkleSalts
          (chainOracle H) (Qs x))
        (Qs x) := fun H =>
    congrArg (fun o : Claim X M.NIProof => M.Accepts (chainOracle H) o.stmt o.proof (Qs o.stmt))
      (run_claimProg_niProver Λ G honest hc VE hb x w c H)
  simp only [hfun]
  refine (probUniform_chainOracle (fun h =>
    ¬ M.Accepts h x
      (Internal.prove G ((honest w c.coins.iop).withGrinding ρ) x c.salt E c.coins.merkleSalts h (Qs x))
      (Qs x))).trans_le ?_
  exact Internal.prob_not_accepts_prove_le G x c.salt (honest w c.coins.iop) E c.coins.merkleSalts (Qs x) hε

variable [Nonempty X']

variable (M B E Qs) in
/-- **The adversary of the oracle-test gap lemma at the honest spBCS prover**, a query-bounded adversary of
`def:adversary` (`SPBCS.oracleTestQB` at the honest prover `niProver` run through `queryEncoding`): the
honest prover on `x` with a witness drawn from `wit`, plus one kept query on the uniform
superposition of the Merkle-node inputs; no proof query, at most one query more than the honest
prover. -/
noncomputable abbrev honestOracleTestQB (hb : M.FormatBounds Qs B B) (x : X) (wit : PMF Wit) (X' : Type) [Fintype X']
    [DecidableEq X'] [Nonempty X'] :
    M.QBSimExtractionAdversary B X' ((M.honestEncoded Λ G E honest hb).q + 1) :=
  oracleTestQB M B (M.honestEncoded Λ G E honest hb) (honestFallback G E Qs honest)
    (PMF.uniformOfFintype _) x wit X'

variable (M B E Qs) in
/-- **The test of the oracle-test gap lemma for `honestOracleTestQB`** (`SPBCS.oracleTestQBTest`): one query
to the final oracle, then the projective measurement onto the uniform superposition of the
Merkle-node inputs with the answer register at `0`. -/
noncomputable abbrev honestOracleTestQBTest (hb : M.FormatBounds Qs B B) (x : X) (wit : PMF Wit) (X' : Type) [Fintype X']
    [DecidableEq X'] [Nonempty X'] :
    ((honestOracleTestQB M B Λ G E Qs honest hb x wit X').toSimExtraction 0).QTest 1 :=
  oracleTestQBTest (M.honestEncoded Λ G E honest hb) (honestFallback G E Qs honest)
    (PMF.uniformOfFintype _) x wit X'

/-- **Eq. (6) fails eventually for the spBCS compiler, for every blind extractor** (Unruh
2017, Definition 14, p. 21: "a polynomial `p > 0`" and "a negligible `µ`"): for a family of spBCS
compilers `M η` of one composite with grinding and one term with merges, at one site layout `Λ`
and honest searches `G η`, within the bounds `SPBCS.OracleTestBounds` (digests of at least `η`
bytes, completeness error `completenessError (ε η)` eventually at most `1/2`), with `B η` bounding
the proof format (`hb`) and encoders whose columns ignore the nonce (`hc`), when the composite
verifier rejects the run of the base prover `honest` on the statement `x η` with probability at
most `ε η` at every witness of `wit η` and all coins (`hε`), and for extractors blind on the
Merkle-node inputs whose assignment lists have polynomially bounded length `ℓ η`, the adversary
`honestOracleTestQB` and its test `honestOracleTestQBTest` make eq. (6) fail (`Eq6Fails`) for all
large `η`, for every positive polynomially bounded `p`, every exponent `d` and every negligible
`µ`. Lean proves this probability inequality. That the adversary and the test run in time
polynomial in `η`, which Unruh's quantifiers also require, is argued in the paper and not proved
(`SPBCS.OracleTestBounds`).

The proof device that the headline `oracleTest_eq6_fails_eventually` at a grinding instantiates. -/
theorem Internal.oracleTest_eq6_fails_eventually {k kN kS L e : ℕ → ℕ}
    {M : ∀ η, SPBCS Mg (withGrindingP P ρ) X (k η) (kN η) (kS η) (L η) (e η)} {B : ℕ → ℕ}
    [∀ η j i, Fintype (((M η).comp j).MessageWrite i)] (G : ∀ η, Internal.GrindSearch (M η))
    {E : ∀ η, (j : ι) → ((M η).comp j).Encoder} (hc : ∀ η, ColsIgnoreNonce (E η))
    {Qs : ∀ η x, (M η).IOPQueries (withGrindingV V ρ) x}
    {MV : ∀ η, CausalViews (withGrindingP P ρ) t} (VE : ∀ η, (M η).ViewEncoder (E η) (Qs η) (MV η))
    (hb : ∀ η, (M η).FormatBounds (Qs η) (B η) (B η))
    {ε : ℕ → ℝ≥0∞} (x : ℕ → X) (wit : ℕ → PMF Wit)
    (hε : ∀ η, ∀ w ∈ (wit η).support, ∀ r,
      Pr[ch ← Chs P t : V (x η) ((honest w r).run (x η) ch) ≠ true] ≤ ε η)
    (hS : SPBCS.OracleTestBounds (fun η => (M η)) ε)
    (Psim : ∀ η, NARG.Simulator (Bits (queryBits (k η) (kN η) (kS η) (L η))) (XOut (k η) (e η)) X'
      ((M η).Response (B η)) SC)
    (fx : X' → X) {ℓ : ℕ → ℕ} (hℓ : PolyBounded fun η => (ℓ η : ℝ))
    (Ext : ∀ η, BlindExtractor (Bits (queryBits (k η) (kN η) (kS η) (L η))) (XOut (k η) (e η))
      nodeInputs (ℓ η))
    {p μ : ℕ → ℝ} (hp : ∀ η, 0 < p η) (hpoly : PolyBounded p) (d : ℕ) (hμ : Negligible μ) :
    ∀ᶠ η in Filter.atTop, Eq6Fails (Ext η).extractAccept
      (acceptsQTest (Qs η)
        ((honestOracleTestQB (M η) (B η) Λ (G η) (E η) (Qs η) honest (hb η) (x η) (wit η)
          X').toSimExtraction 0)
        (Psim η) fx
        (honestOracleTestQBTest (M η) (B η) Λ (G η) (E η) (Qs η) honest (hb η) (x η) (wit η)
          X')).toReal
      (p η) d (μ η) :=
  SPBCS.oracleTest_eq6_fails_eventually_with
    (fun η => (M η).honestEncoded Λ (G η) (E η) honest (hb η))
    (fun η => honestFallback (G η) (E η) (Qs η) honest) (fun _ => PMF.uniformOfFintype _)
    (fun η H o => (M η).Accepts (chainOracle H) o.stmt o.proof (Qs η o.stmt)) x wit
    (fun η w hw c =>
      prob_not_accepts_claimProg_le Λ (G η) honest (hc η) (VE η) (hb η) (x η) w c (hε η w hw _))
    hS.completenessError_le hS.k_ge Psim fx hℓ Ext hp hpoly d hμ

end

section Grinding

variable {ρ : GrindRoles n} {M : SPBCS Mg P X k kN kS L e} {B : ℕ}
  [∀ j i, Fintype ((M.comp j).MessageWrite i)] (S : M.Grinding ρ) (Λ : SiteLayout Mg)
  (E : (j : ι) → (M.comp j).Encoder) {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x)
  {Wit R : Type} [Fintype R] [Nonempty R] (honest : Wit → R → CausalProver P t X)

/-- **The adversary of the oracle-test gap lemma at a grinding** (`honestOracleTestQB`): at the
compiled grinding prover of `S.model = M.withGrinding ρ S` (ethSTARK v1.2 §6.3; ArkLib PR #1807,
`withGrinding`) over the honest prover `honest`. -/
noncomputable abbrev Grinding.honestOracleTestQB (hb : M.FormatBounds Qs B B) (x : X)
    (wit : PMF Wit) (X' : Type) [Fintype X'] [DecidableEq X'] [Nonempty X'] :=
  SPBCS.honestOracleTestQB S.model B Λ (M.grindSearch ρ S) (M.encodersWithGrinding ρ S E)
    (S.queries Qs) honest (hb.withGrinding ρ S) x wit X'

/-- **The test of the oracle-test gap lemma at a grinding** (`honestOracleTestQBTest`), for
`S.honestOracleTestQB`. -/
noncomputable abbrev Grinding.honestOracleTestQBTest (hb : M.FormatBounds Qs B B) (x : X)
    (wit : PMF Wit) (X' : Type) [Fintype X'] [DecidableEq X'] [Nonempty X'] :=
  SPBCS.honestOracleTestQBTest S.model B Λ (M.grindSearch ρ S) (M.encodersWithGrinding ρ S E)
    (S.queries Qs) honest (hb.withGrinding ρ S) x wit X'

end Grinding

variable {X' : Type} [Fintype X'] [DecidableEq X'] [Nonempty X'] {SC : Type} [Fintype SC]
  [DecidableEq SC] {ρ : GrindRoles n} {Wit R : Type} [Fintype R] [Nonempty R]
  {honest : Wit → R → CausalProver P t X} in
/-- **Eq. (6) fails eventually for the spBCS compiler, for every blind extractor** (Unruh
2017, Definition 14, p. 21: "a polynomial `p > 0`" and "a negligible `µ`"): for a family of
grindings `S η` of spBCS compilers `M η` of one composite and one term with merges, at one site
layout `Λ`, with compiled models `(S η).model = (M η).withGrinding ρ (S η)` (ethSTARK v1.2 §6.3;
ArkLib PR #1807, `withGrinding`) within the bounds `SPBCS.OracleTestBounds` (digests of at least
`η` bytes, completeness error eventually at most `1/2`), with `B η` bounding the proof format
(`hb`), when the composite verifier rejects the run of the base prover `honest` on the statement
`x η` with probability at most `ε η` at every witness of `wit η` and all coins (`hε`), and for
extractors blind on the Merkle-node inputs whose assignment lists have polynomially bounded length
`ℓ η`, the adversary `honestOracleTestQB` and its test `honestOracleTestQBTest` at `S η` make
eq. (6) fail (`Eq6Fails`) for all large `η`, for every positive polynomially bounded `p`, every
exponent `d` and every negligible `µ`. Lean proves this probability inequality. That the
adversary and the test run in time polynomial in `η`, which Unruh's quantifiers also require, is
argued in the paper and not proved (`SPBCS.OracleTestBounds`). -/
@[headline]
theorem oracleTest_eq6_fails_eventually {k kN kS L e : ℕ → ℕ}
    {M : ∀ η, SPBCS Mg P X (k η) (kN η) (kS η) (L η) (e η)} {B : ℕ → ℕ}
    [∀ η j i, Fintype (((M η).comp j).MessageWrite i)] (S : ∀ η, (M η).Grinding ρ)
    (Λ : SiteLayout Mg) {E : ∀ η, (j : ι) → ((M η).comp j).Encoder} {V : X → FullTr P t → Bool}
    {Qs : ∀ η x, (M η).IOPQueries V x} {MV : ∀ η, CausalViews P t}
    (VE : ∀ η, (M η).ViewEncoder (E η) (Qs η) (MV η))
    (hb : ∀ η, (M η).FormatBounds (Qs η) (B η) (B η)) {ε : ℕ → ℝ≥0∞} (x : ℕ → X)
    (wit : ℕ → PMF Wit)
    (hε : ∀ η, ∀ w ∈ (wit η).support, ∀ r,
      Pr[ch ← Chs P t : V (x η) ((honest w r).run (x η) ch) ≠ true] ≤ ε η)
    (hS : SPBCS.OracleTestBounds (fun η => (S η).model) ε)
    (Psim : ∀ η, NARG.Simulator (Bits (queryBits (k η) (kN η) (kS η) (L η))) (XOut (k η) (e η)) X'
      ((S η).model.Response (B η)) SC)
    (fx : X' → X) {ℓ : ℕ → ℕ} (hℓ : PolyBounded fun η => (ℓ η : ℝ))
    (Ext : ∀ η, BlindExtractor (Bits (queryBits (k η) (kN η) (kS η) (L η))) (XOut (k η) (e η))
      nodeInputs (ℓ η))
    {p μ : ℕ → ℝ} (hp : ∀ η, 0 < p η) (hpoly : PolyBounded p) (d : ℕ) (hμ : Negligible μ) :
    ∀ᶠ η in Filter.atTop, Eq6Fails (Ext η).extractAccept
      (acceptsQTest ((S η).queries (Qs η))
        (((S η).honestOracleTestQB Λ (E η) (Qs η) honest (hb η) (x η) (wit η) X').toSimExtraction
          0)
        (Psim η) fx
        ((S η).honestOracleTestQBTest Λ (E η) (Qs η) honest (hb η) (x η) (wit η) X')).toReal
      (p η) d (μ η) :=
  Internal.oracleTest_eq6_fails_eventually Λ (honest := honest) (fun η => (M η).grindSearch ρ (S η))
    (fun η => (M η).colsIgnoreNonce_withGrinding ρ (S η) (E η))
    (fun η => (VE η).withGrinding ρ (S η)) (fun η => (hb η).withGrinding ρ (S η)) x wit hε hS Psim
    fx hℓ Ext hp hpoly d hμ

end GordieHowe.SPBCS
