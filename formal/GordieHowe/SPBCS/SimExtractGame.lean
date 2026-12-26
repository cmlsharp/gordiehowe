-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.Knowledge
public import GordieHowe.Headline
public import GordieHowe.SPBCS.SimAssign
public import GordieHowe.SPBCS.SimProg
public import GordieHowe.SPBCS.Extractor
public import GordieHowe.SPBCS.Extraction.KnowledgeError
public import GordieHowe.Model.QROM.QueryBits
public import GordieHowe.Model.QROM.QueryCount
public import GordieHowe.SPBCS.Merkle.TreeProg
public import GordieHowe.Model.Quantum.Interactive.SimChallenger
public import GordieHowe.Model.Quantum.Interactive.Adaptive
public import GordieHowe.Model.Quantum.Interactive.QueryBounded
public import GordieHowe.Model.NARG.SimExtract

@[expose] public section

/-!
# The simulation-sound extractability game of the spBCS compiler

The objects of the weak simulation-sound extractability game (Unruh 2017, ePrint 2017/398,
Definition 14, p. 21, eq. (6), for residual-state tests that make no oracle queries) for the
spBCS compiler (`GordieHowe/SPBCS/Basic.lean`), and the classical facts about one run. The registers, the adversary's
output, the assignments in force, the queried statements, the simulator's query inputs and the
final answers are `Register`, `advOut`, `finalAss`, `queried`, `simQueryInputs` and `finalAnswer`
(below).

- `SimAssignsAtKeys`: the property of a counted simulator program that the argument uses (paper
  `def:bcs-base-game`, third condition): at every proof query and coins, it assigns only at the `xof`
  point of the coins' salt at the digest of a queried `transcript` input whose content holds the
  salt and the queried statement. The bits form of `GordieHowe.SPBCS.AssignsAtKeys`
  (`GordieHowe/SPBCS/SimAssign.lean`); `simAssignsAtKeys_of_mapQuery` derives it for a program that maps
  a plain one.
- `ClaimCheck`: the functions a verifier supplies to the game (acceptance and the query program);
  `claimCheck` is the spBCS verifier's.
- `SimExtractionAdversaryOf`, `RegisterOf`, `SimAssignsAtKeysOf` (any response and proof
  types), `ClaimCheck.Wins`, `ClaimCheck.simExtGame` (any claim check) and `extractionProgFor`,
  `simExtractionExpansionFor` (any query program): the game objects in general.
  `SimExtractionAdversary`, `Register`, `SimAssignsAtKeys`, `Wins`, `extractionProg`,
  `simExtractionExpansion` and `simExtGame` are them at the composite's responses, its proofs and
  the spBCS verifier `Accepts` with its
  queries `queries`.
- `exists_input_of_xof_mem_queries`: an `xof` query of the verifier is the point at the key of
  one of its chain inputs, at the proof's salt; the chain input encodes the proof's salted
  statement.
- `cover_simExtGame`: a database consistent with a tuple of `simExtGame` extracts
  (`extracts`), is in `bad`, or has a digest collision (paper `lem:sse-cover`). A
  programmed verifier `xof` query would equate the digests of a verifier chain input (encoding the
  adversary's statement) and a simulator chain input (encoding a queried statement), which differ
  by freshness.
-/

/-!
## The registers and the classical facts about one run

The objects of the weak simulation-sound extractability game (Unruh 2017, ePrint 2017/398,
Definition 14, p. 21, eq. (6), for residual-state tests that make no oracle queries) that do not
read the verifier, and the classical facts about one run. The game (below) uses them with the
spBCS verifier.

- `SimExtractionAdversary`: an adaptive interactive adversary with proof queries in `X'`;
  `QBSimExtractionAdversary`: the query-bounded adversaries (`Quantum.QueryBoundedAdversary`),
  with `QBSimExtractionAdversary.toSimExtraction`.
- `Register`, `advOut`, `advWorkspace`, `finalAss`, `queried`, `simQueryInputs`, `assBytes`,
  `finalAnswer`, `padQuery`: the composed registers with the simulation challenger and what is
  read from them.
- `stateAt_of_consistent`, `finalAss_of_consistent`, `queried_of_consistent`, `mem_queried`,
  `simQueryInputs_length_le`, `mem_simQueryInputs`, `finalAnswer_eq`: the facts about one run on
  consistent registers.
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM
open scoped NNReal ENNReal

variable {k kN kS L e : ℕ}

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t} {X : Type}
  (M : SPBCS Mg P X k kN kS L e) (B : ℕ) [∀ j i, Fintype ((M.comp j).MessageWrite i)]

/-! ### The game objects -/

/-- **An adversary of the simulation-sound extractability game** with responses in `R` and proofs
in `Pf` (`NARG.QROM.SimExtractionAdversaryOf` on the query bits of the compiler). -/
abbrev SimExtractionAdversaryOf (k kN kS L e : ℕ) (X R Pf X' : Type) [Fintype R] [DecidableEq R]
    [Fintype X'] [DecidableEq X'] (tq Q : ℕ) : Type 1 :=
  NARG.QROM.SimExtractionAdversaryOf (queryBits k kN kS L) k e X R Pf X' tq Q

/-- **A query-bounded adversary as an adversary of the simulation-extraction game** answered on
`Q` proof queries (`NARG.QROM.SimExtractionAdversaryOf.ofQB`).

Running time: that of `𝒜`, unchanged (`NARG.QROM.SimExtractionAdversaryOf.ofQB`). This running
time is argued here, not proved in Lean. -/
abbrev SimExtractionAdversaryOf.ofQB {R Pf X' : Type} [Fintype R] [DecidableEq R] [Fintype X']
    [DecidableEq X'] {tq : ℕ} (Q : ℕ)
    (𝒜 : QueryBoundedAdversary (Bits (queryBits k kN kS L)) (XOut k e) X' R (Claim X Pf) tq) :
    SimExtractionAdversaryOf k kN kS L e X R Pf X' tq Q :=
  NARG.QROM.SimExtractionAdversaryOf.ofQB Q 𝒜

/-- **An adversary of the simulation-sound extractability game** of the composite: responses
`M.Response B` and proofs `M.NIProof` (`SimExtractionAdversaryOf`). -/
abbrev SimExtractionAdversary (X' : Type) [Fintype X'] [DecidableEq X'] (tq Q : ℕ) : Type 1 :=
  SimExtractionAdversaryOf k kN kS L e X (M.Response B) M.NIProof X' tq Q

/-- **The query-bounded adversaries of the simulation-extraction game** of the composite with
proof queries in `X'` (`Quantum.QueryBoundedAdversary`, the paper's `(t, Q)`-adversaries). -/
abbrev QBSimExtractionAdversary (X' : Type) [Fintype X'] [DecidableEq X'] (tq : ℕ) : Type 1 :=
  QueryBoundedAdversary (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B)
    (Claim X M.NIProof) tq

variable {M B} in
/-- **A query-bounded adversary as an adversary of the simulation-extraction game** answered on
`Q` proof queries (proof-internal): the same auxiliary input, algorithms and query bound. -/
abbrev QBSimExtractionAdversary.toSimExtraction {X' : Type} [Fintype X'] [DecidableEq X'] {tq : ℕ}
    (Q : ℕ) (𝒜 : M.QBSimExtractionAdversary B X' tq) :
    M.SimExtractionAdversary B X' tq Q :=
  SimExtractionAdversaryOf.ofQB Q 𝒜

variable {X' : Type} [Fintype X'] [DecidableEq X'] {SC : Type} [Fintype SC] [DecidableEq SC]

-- The registers of the game and the facts about one run (`GordieHowe/Model/NARG/SimExtract.lean`).
export GordieHowe.NARG.QROM (RegisterOf advOut advWorkspace finalAss queried simQueryInputs assBytes
  finalAnswer stateAt_of_consistent finalAss_of_consistent queried_of_consistent mem_queried
  simQueryInputs_length_le mem_simQueryInputs)

/-- The composed registers of an adversary of the composite with the simulation challenger
(`RegisterOf`). -/
abbrev Register {ksA : KindShape (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B)} (A : KindAlg ksA (Claim X M.NIProof))
    (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B) SC) (Q : ℕ) :
    Type :=
  RegisterOf A Psim Q

variable {M B} {R Pf : Type} [Fintype R] [DecidableEq R]
  {ksA : KindShape (Bits (queryBits k kN kS L)) (XOut k e) X' R}
  (A : KindAlg ksA (Claim X Pf))
  (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R SC) (Q : ℕ)

variable {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x)

/-- The padding query of the expansion. -/
def padQuery : Bits (queryBits k kN kS L) := Query.toBits (.node (fun _ => 0) fun _ => 0)

/-! ### One run -/

section Run

variable {Qs}

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The final answer read from the base oracle's answer is the final oracle's answer.** -/
theorem finalAnswer_eq (H : Bits (queryBits k kN kS L) → XOut k e) (v : RegisterOf A Psim Q)
    (q : Query k kN kS L) :
    finalAnswer A Psim Q v (Query.toBits q) (outEquiv k e (H (Query.toBits q))) =
      chainOracle (H.reprogram (finalAss A Psim Q v)) q :=
  NARG.QROM.finalAnswer_eq A Psim Q H v (Query.toBits q)

end Run

end
end GordieHowe.SPBCS

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM
open scoped NNReal ENNReal

variable {ι : Type} {t : SPTerm ι} {Mg : Merges t} {k kN kS L e : ℕ} {n : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (n j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)] {X : Type}

section

variable (M : SPBCS Mg P X k kN kS L e) (B : ℕ) [∀ j i, Fintype ((M.comp j).MessageWrite i)]

/-! ### The simulator property -/

/-- **The counted simulator program assigns only at the keys of its chain inputs** (module
docstring): at every proof query `r` and coins `c`, under every oracle `G`, each assignment programs
the `xof` point at the salt of `c` and the digest of `G` at a queried `transcript` input whose
content holds the salt of `c` and the statement `fx r`; responses in any type `R`. -/
def SimAssignsAtKeysOf {X' R C : Type}
    (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R
      (SaltedCoins (FiatShamirSalt kS) C)) (fx : X' → X) : Prop :=
  ∀ (r : X') (c : SaltedCoins (FiatShamirSalt kS) C) (G : Bits (queryBits k kN kS L) → XOut k e)
    (qa : Assignment (Bits (queryBits k kN kS L)) (XOut k e)),
    qa ∈ ((Psim.prog r c).run G).assignments →
      ∃ (bT : Bytes L) (cnt : M.MContent), Query.toBits (.transcript bT) ∈ (Psim.prog r c).trace G ∧
        M.senc.decode bT = some cnt ∧ cnt.stmt = ⟨c.salt, fx r⟩ ∧
        qa.input = Query.toBits (.xof (outEquiv k e (G (Query.toBits (.transcript bT)))).digest c.salt)

/-- **The counted simulator program of the composite assigns only at the keys of its chain
inputs** (`SimAssignsAtKeysOf` at the responses `M.Response B`). -/
abbrev SimAssignsAtKeys {X' C : Type}
    (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B)
      (SaltedCoins (FiatShamirSalt kS) C)) (fx : X' → X) : Prop :=
  M.SimAssignsAtKeysOf Psim fx

variable {M B}

/-- **A counted program that maps a plain program assigning at keys assigns at keys**: the
program `(plain r c).bind (pure ∘ map to bits)` read through `Query.toBits` and `outEquiv`, for
plain programs `plain r c` with `M.AssignsAtKeys (plain r c) ⟨c.salt, fx r⟩`. -/
theorem simAssignsAtKeys_of_mapQuery {X' R C : Type}
    {Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R
      (SaltedCoins (FiatShamirSalt kS) C)} {fx : X' → X}
    (plain : X' → SaltedCoins (FiatShamirSalt kS) C →
      OracleProg (Query k kN kS L) (Out k e) (NARG.SimOutput (Query k kN kS L) (Out k e) R))
    (hprog : ∀ r c, Psim.prog r c = ((plain r c).bind fun s => .pure ⟨s.proof,
      s.assignments.map fun qa => ⟨Query.toBits qa.input, (outEquiv k e).symm qa.output⟩⟩).mapQuery
        Query.toBits (outEquiv k e))
    (hplain : ∀ r c, M.AssignsAtKeys (plain r c) ⟨c.salt, fx r⟩) : M.SimAssignsAtKeysOf Psim fx := by
  intro r c G qa hqa
  rw [hprog, OracleProg.run_mapQuery, OracleProg.run_bind, OracleProg.run_pure] at hqa
  obtain ⟨qa₀, hqa₀, rfl⟩ := List.mem_map.1 hqa
  obtain ⟨bT, cnt, hT, hdec, hst, hin⟩ := hplain r c _ qa₀ hqa₀
  refine ⟨bT, cnt, ?_, hdec, hst, ?_⟩
  · rw [hprog, OracleProg.trace_mapQuery, OracleProg.trace_bind, OracleProg.trace_pure,
      List.append_nil]
    exact List.mem_map_of_mem hT
  · show Query.toBits qa₀.input = _
    rw [hin]
    rfl

/-- **Reading the proof queries through `fx` keeps the property.** -/
theorem SimAssignsAtKeysOf.comap {R C : Type}
    {Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X R
      (SaltedCoins (FiatShamirSalt kS) C)} (h : M.SimAssignsAtKeysOf Sim id) {X' : Type}
    (fx : X' → X) : M.SimAssignsAtKeysOf (Sim.comap fx) fx :=
  fun r c G qa hqa => h (fx r) c G qa hqa

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The property passes from coins read through a surjection that keeps the salt to the
simulator on the read coins**: every coin `c` of `Psim` is `f c'` for some `c'` with the salt of
`c`, and `Psim.comapCoins f` on `c'` runs `Psim` on `c`. -/
theorem SimAssignsAtKeysOf.of_comapCoins {X' R C C' : Type} [Nonempty (SaltedCoins (FiatShamirSalt kS) C')]
    {Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R
      (SaltedCoins (FiatShamirSalt kS) C)} {fx : X' → X}
    {f : SaltedCoins (FiatShamirSalt kS) C' → SaltedCoins (FiatShamirSalt kS) C}
    (hf : Function.Surjective f) (hsalt : ∀ c, (f c).salt = c.salt)
    (h : M.SimAssignsAtKeysOf (Psim.comapCoins f) fx) : M.SimAssignsAtKeysOf Psim fx := by
  intro r c G qa hqa
  obtain ⟨c', rfl⟩ := hf c
  rw [hsalt]
  exact h r c' G qa hqa

/-- **Aborting on the statements of `Z` keeps the property**: the aborting simulator
(`NARG.Simulator.abortOn`) makes no assignment on `Z` and runs `Psim` elsewhere. -/
theorem SimAssignsAtKeysOf.abortOn {X' R C : Type}
    {Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R
      (SaltedCoins (FiatShamirSalt kS) C)} {fx : X' → X} (h : M.SimAssignsAtKeysOf Psim fx)
    (Z : X' → Bool) (p₀ : R) : M.SimAssignsAtKeysOf (Psim.abortOn Z p₀) fx := by
  intro r c G qa hqa
  cases hZ : Z r
  · rw [NARG.Simulator.prog_abortOn_of_not Psim p₀ hZ] at hqa ⊢
    exact h r c G qa hqa
  · rw [NARG.Simulator.prog_abortOn_of Psim p₀ hZ] at hqa
    exact nomatch hqa

/-- **Reading the proof queries through `fx` keeps the property** (`SimAssignsAtKeysOf.comap` at
the composite's responses). -/
theorem SimAssignsAtKeys.comap {C : Type}
    {Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B)
      (SaltedCoins (FiatShamirSalt kS) C)} (h : M.SimAssignsAtKeys B Sim id) {X' : Type}
    (fx : X' → X) : M.SimAssignsAtKeys B (Sim.comap fx) fx :=
  SimAssignsAtKeysOf.comap h fx

/-! ### Verifier queries -/

section Queries

variable (h : Query k kN kS L → Out k e) (x : X) (π : M.NIProof) {V : X → FullTr P t → Bool}
  (Q : M.IOPQueries V x)

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **An `xof` query of the spBCS verifier is the point at the key of one of its chain
inputs**, at the proof's salt; the chain input is well formed, holds the proof's salted statement
and is a verifier query. -/
theorem exists_input_of_xof_mem_queries {d : Digest k} {s : FiatShamirSalt kS}
    (hq : Query.xof d s ∈ M.queries x π h Q) :
    s = π.salt ∧ ∃ c : M.MContent, c.WF n (fun j => chainWF (P j)) ∧ c.stmt = M.ssOf x π ∧
      d = (h (.transcript (M.senc.encode c))).digest ∧
      Query.transcript (M.senc.encode c) ∈ M.queries x π h Q := by
  have hR : ∀ q, q ∈ (M.roundsProg x π).trace h → q ∈ M.queries x π h Q := fun q hq => by
    rw [queries_eq]
    exact List.mem_append_left _ hq
  rw [queries_eq, List.mem_append] at hq
  rcases hq with hq | hq
  swap
  · obtain ⟨τ, -, hτ⟩ := List.mem_flatMap.1 hq
    exact absurd hτ (M.opening.not_xof_mem_trace h d s)
  obtain ⟨o, ho⟩ := (M.mem_roundsProg_iff x π h).1 hq
  cases o with
  | sink s' => simp [honestTrace] at ho
  | leaf p =>
    simp only [honestTrace, leafProg] at ho
    rw [ComponentModel.mem_trace_chainProg_iff] at ho
    obtain ⟨j, hj, hq' | hq'⟩ := ho
    · cases hq'
    · obtain ⟨rfl, rfl⟩ := Query.xof.inj hq'
      refine ⟨rfl, _, wf_roundContent_chains p ((M.comp p.label).chainWF_chainWith _ _ _ _ j _)
        (by rw [ComponentModel.length_chainWith]; exact hj), rfl, rfl, hR _ ?_⟩
      exact (M.mem_roundsProg_input x π h p j hj).1

end Queries

/-! ### The game objects -/

/-- **The functions a verifier supplies to the game** (`NARG.ClaimCheck` on the compiler's queries
`Query k kN kS L` with answers `Out k e`): acceptance of a statement and a proof under an oracle,
and the program of its queries. -/
abbrev ClaimCheck (k kN kS L e : ℕ) (X Pf : Type) : Type :=
  NARG.ClaimCheck (Query k kN kS L) (Out k e) X Pf

variable (M) in
/-- **The spBCS verifier as a claim check** on the IOP queries `Qs`. -/
abbrev claimCheck {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x) :
    ClaimCheck k kN kS L e X M.NIProof :=
  ⟨fun h x π => M.Accepts h x π (Qs x), fun x π => M.queryProg x π (Qs x)⟩

variable {X' : Type} [Fintype X'] [DecidableEq X'] {SC : Type} [Fintype SC] [DecidableEq SC]

section Generic

variable {R Pf : Type} [Fintype R] [DecidableEq R]
  {ksA : KindShape (Bits (queryBits k kN kS L)) (XOut k e) X' R}
  (cv : ClaimCheck k kN kS L e X Pf) (A : KindAlg ksA (Claim X Pf))
  (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R SC) (Q : ℕ)

/-- **The adversary wins the game of simulation soundness** against the claim check `cv`: a
statement no proof query was, with a proof `cv` accepts under the final oracle. -/
abbrev ClaimCheck.Wins (fx : X' → X) (H : Bits (queryBits k kN kS L) → XOut k e)
    (v : RegisterOf A Psim Q) : Prop :=
  NARG.ClaimCheck.Wins cv Query.toBits A Psim Q fx H v

/-- **The extraction queries** of a verifier with the query program `prog`: its queries under
the final oracle, then the simulator's query inputs. Only the query program enters, so the
expansion carries no hypothesis of the verifier's acceptance. -/
noncomputable abbrev extractionProgFor
    (prog : X → Pf → GordieHowe.OracleProg (Query k kN kS L) (Out k e) Unit)
    (v : RegisterOf A Psim Q) :
    GordieHowe.OracleProg (Bits (queryBits k kN kS L)) (Out k e) (List (Out k e)) :=
  NARG.QROM.extractionProgFor A Psim Q Query.toBits prog v

/-- **The expansion for extraction**: `extractionProgFor`, padded with `padQuery`. -/
noncomputable abbrev simExtractionExpansionFor
    (prog : X → Pf → GordieHowe.OracleProg (Query k kN kS L) (Out k e) Unit) :
    Expansion (Bits (queryBits k kN kS L)) (Out k e) (RegisterOf A Psim Q) :=
  NARG.QROM.simExtractionExpansionFor A Psim Q Query.toBits (SPBCS.padQuery (kS := kS)) prog

variable (M) in
/-- **The base game of the expanded tuples** against the claim check `cv` with `K` queries: a fresh
statement; an oracle under which `cv` accepts, each of its queries in the tuple with that answer
as its final answer; and each assignment the `xof` point of a salt at the digest of the answer to
a `transcript` query of the tuple whose merge content of `M` holds that salt and a queried
statement. -/
def ClaimCheck.simExtGame (fx : X' → X) (K : ℕ) :
    GordieHowe.QROM.BaseGame (Bits (queryBits k kN kS L)) (Out k e) (RegisterOf A Psim Q) K :=
  {o | (∀ x' ∈ SPBCS.queried A Psim Q o.out,
      fx x' ≠ (SPBCS.advOut A Psim Q o.out).stmt) ∧
    (∃ h, cv.accepts h (SPBCS.advOut A Psim Q o.out).stmt (SPBCS.advOut A Psim Q o.out).proof ∧
      ∀ q ∈ cv.queries (SPBCS.advOut A Psim Q o.out).stmt (SPBCS.advOut A Psim Q o.out).proof h,
        ∃ i, o.queries i = Query.toBits q ∧
          SPBCS.finalAnswer A Psim Q o.out (o.queries i) (o.answers i) = h q) ∧
    ∀ qa ∈ SPBCS.finalAss A Psim Q o.out, ∃ (i : Fin K) (bT : Bytes L)
      (σ : FiatShamirSalt kS) (c : M.MContent) (x' : X'),
      o.queries i = Query.toBits (.transcript bT) ∧ M.senc.decode bT = some c ∧
      c.stmt = ⟨σ, fx x'⟩ ∧ x' ∈ SPBCS.queried A Psim Q o.out ∧
      qa.input = Query.toBits (.xof (o.answers i).digest σ)}

end Generic

variable {R : Type} [Fintype R] [DecidableEq R]
  {ksA : KindShape (Bits (queryBits k kN kS L)) (XOut k e) X' R}
  (A : KindAlg ksA (Claim X M.NIProof))
  (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R SC) (Q : ℕ)
  {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x)

/-- **The adversary wins the game of simulation soundness**: a statement no proof query was, with a
proof the spBCS verifier accepts under the final oracle (`ClaimCheck.Wins` at `M.claimCheck Qs`). -/
abbrev Wins (fx : X' → X) (H : Bits (queryBits k kN kS L) → XOut k e) (v : RegisterOf A Psim Q) :
    Prop :=
  (M.claimCheck Qs).Wins A Psim Q fx H v

/-- **The extraction queries**: the spBCS verifier's queries under the final oracle, then the
simulator's query inputs (`extractionProgFor` at the spBCS verifier's `queryProg`). -/
noncomputable abbrev extractionProg (v : RegisterOf A Psim Q) :
    GordieHowe.OracleProg (Bits (queryBits k kN kS L)) (Out k e) (List (Out k e)) :=
  extractionProgFor A Psim Q (fun x π => M.queryProg x π (Qs x)) v

/-- **The expansion for extraction**: `extractionProg`, padded with `padQuery`
(`simExtractionExpansionFor` at the spBCS verifier's `queryProg`). -/
noncomputable abbrev simExtractionExpansion :
    Expansion (Bits (queryBits k kN kS L)) (Out k e) (RegisterOf A Psim Q) :=
  simExtractionExpansionFor A Psim Q fun x π => M.queryProg x π (Qs x)

/-- **The base game of the expanded tuples** with `K` queries: a fresh statement; an oracle under
which the spBCS verifier accepts, each of its queries in the tuple with that answer as its
final answer; and each assignment the `xof` point of a salt at the digest of the answer to a
`transcript` query of the tuple whose merge content holds that salt and a queried
statement (`ClaimCheck.simExtGame` at `M.claimCheck Qs`). -/
abbrev simExtGame (fx : X' → X) (K : ℕ) :
    GordieHowe.QROM.BaseGame (Bits (queryBits k kN kS L)) (Out k e) (RegisterOf A Psim Q) K :=
  (M.claimCheck Qs).simExtGame M A Psim Q fx K

/-! ### One run -/

section ClaimCheckProps

variable {Pf : Type} {V : X → FullTr P t → Bool}

/-- **A claim check refines the spBCS verifier through the map `u`** on the IOP queries `Qs`: a
claim it accepts under an oracle has its proof read through `u` accepted by the spBCS verifier
under that oracle, and its query program is the spBCS verifier's on the proof read through `u`. -/
def ClaimCheck.Refines (cv : ClaimCheck k kN kS L e X Pf) (Qs : ∀ x, M.IOPQueries V x)
    (u : Pf → M.NIProof) : Prop :=
  (∀ h x π, cv.accepts h x π → M.Accepts h x (u π) (Qs x)) ∧
    ∀ x π, cv.prog x π = M.queryProg x (u π) (Qs x)

/-- **A claim check's acceptance depends on the oracle only at its queries**: an oracle that
agrees with an accepting one at the check's queries under it is accepting. -/
def ClaimCheck.QueryDetermined (cv : ClaimCheck k kN kS L e X Pf) : Prop :=
  ∀ h h' x π, cv.accepts h x π → (∀ q ∈ cv.queries x π h, h' q = h q) → cv.accepts h' x π

/-- **Accepting runs of a claim check make at most `kq` queries.** -/
def ClaimCheck.QueriesAtMost (cv : ClaimCheck k kN kS L e X Pf) (kq : ℕ) : Prop :=
  ∀ x h π, cv.accepts h x π → (cv.queries x π h).length ≤ kq

/-- The spBCS verifier refines itself. -/
theorem claimCheck_refines (Qs : ∀ x, M.IOPQueries V x) : (M.claimCheck Qs).Refines Qs id :=
  ⟨fun _ _ _ hv => hv, fun _ _ => rfl⟩

/-- A query bound of the spBCS verifier is one of its claim check. -/
theorem QueriesAtMost.claimCheck {Qs : ∀ x, M.IOPQueries V x} {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) : (M.claimCheck Qs).QueriesAtMost kq :=
  fun x h π hv => hkq x h π hv

end ClaimCheckProps

section RunFor

variable {Pf : Type} {cv : ClaimCheck k kN kS L e X Pf}
  {ksA : KindShape (Bits (queryBits k kN kS L)) (XOut k e) X' R} (A : KindAlg ksA (Claim X Pf))
  (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R SC) (Q : ℕ)

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The extraction queries** of the query program `prog`: its queries under the final oracle,
then the simulator's queries read from the registers. -/
theorem trace_extractionProgFor
    (prog : X → Pf → GordieHowe.OracleProg (Query k kN kS L) (Out k e) Unit)
    (H : Bits (queryBits k kN kS L) → XOut k e) (v : RegisterOf A Psim Q) :
    (extractionProgFor A Psim Q prog v).trace (fun a => outEquiv k e (H a)) =
      ((prog (SPBCS.advOut A Psim Q v).stmt (SPBCS.advOut A Psim Q v).proof).trace
        (chainOracle (H.reprogram (SPBCS.finalAss A Psim Q v)))).map Query.toBits ++
      SPBCS.simQueryInputs A Psim Q v :=
  NARG.QROM.trace_extractionProgFor A Psim Q Query.toBits prog H v

variable (fx : X' → X)

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- A non-`xof` query is never programmed in a tuple of `simExtGame`. -/
theorem lastAssign_eq_none_of_not_xof {K : ℕ}
    {o : GordieHowe.QROM.BaseGame.Tuple (Bits (queryBits k kN kS L)) (Out k e) (RegisterOf A Psim
        Q) K}
    (ho : o ∈ cv.simExtGame M A Psim Q fx K) (q : Query k kN kS L) (hq : ∀ d σ, q ≠ .xof d σ) :
    lastAssign (SPBCS.assBytes A Psim Q o.out) (Query.toBits q) = none := by
  rw [SPBCS.assBytes, lastAssign_map, lastAssign_eq_none fun qa hqa heq => ?_]
  · rfl
  obtain ⟨i, bT, σ, c, x', -, -, -, -, h⟩ := ho.2.2 qa hqa
  rw [h] at heq
  exact hq _ _ (Query.toBits.injective heq).symm

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **Without digest collisions, every query of the spBCS verifier on a proof `π'` covered by a
tuple of `simExtGame` is read from the database with its base answer**: a programmed verifier
`xof` query would equate the digest of a verifier chain input's answer with the digest of a
simulator chain input's answer; both inputs are in the database and hold different statements by
freshness. -/
theorem lookup_of_mem_queries_of_no_collision {K : ℕ}
    {o : GordieHowe.QROM.BaseGame.Tuple (Bits (queryBits k kN kS L)) (Out k e) (RegisterOf A Psim
        Q) K}
    (ho : o ∈ cv.simExtGame M A Psim Q fx K) {D : GordieHowe.QROM.DB (Bits (queryBits k kN kS L))
        (Out k e)}
    (hD : o.InDB D) (hcol : D.restrict Query.toBits ∉ digestCollision)
    {V : X → FullTr P t → Bool} {Qs : ∀ x, M.IOPQueries V x}
    {h : Query k kN kS L → Out k e} {π' : M.NIProof}
    (hcov : ∀ q ∈ M.queries (SPBCS.advOut A Psim Q o.out).stmt π' h
        (Qs (SPBCS.advOut A Psim Q o.out).stmt),
      ∃ i, o.queries i = Query.toBits q ∧
        SPBCS.finalAnswer A Psim Q o.out (o.queries i) (o.answers i) = h q) :
    ∀ q ∈ M.queries (SPBCS.advOut A Psim Q o.out).stmt π' h
        (Qs (SPBCS.advOut A Psim Q o.out).stmt),
      (D.restrict Query.toBits).lookup q = some (h q) := by
  have hnone := lastAssign_eq_none_of_not_xof A Psim Q fx ho
  obtain ⟨hfresh, -, hstruct⟩ := ho
  set x := (SPBCS.advOut A Psim Q o.out).stmt
  intro q hq
  have hunprogrammed : lastAssign (SPBCS.assBytes A Psim Q o.out) (Query.toBits q) = none := by
    rw [SPBCS.assBytes, lastAssign_map, lastAssign_eq_none fun qa hqa heq => ?_]
    · rfl
    obtain ⟨i, bT, σ, c, x', hi, hdec, hst, hx', hqa⟩ := hstruct qa hqa
    rw [hqa] at heq
    have hqx := Query.toBits.injective heq
    subst hqx
    obtain ⟨-, cV, hwfV, hstV, hd, hT⟩ := exists_input_of_xof_mem_queries h x π' (Qs x) hq
    obtain ⟨i', hi'1, hi'2⟩ := hcov _ hT
    rw [SPBCS.finalAnswer, hi'1, hnone _ (fun d σ h => by cases h)] at hi'2
    simp only [Option.getD_none] at hi'2
    apply hcol
    refine ⟨Query.transcript bT, ?_, Query.transcript (M.senc.encode cV), ?_, ?_, ?_⟩
    · rw [GordieHowe.QROM.DB.mem_restrict, GordieHowe.QROM.DB.mem_iff_lookup, ← hi]
      exact ⟨_, hD i⟩
    · rw [GordieHowe.QROM.DB.mem_restrict, GordieHowe.QROM.DB.mem_iff_lookup, ← hi'1]
      exact ⟨_, hD i'⟩
    · intro heq
      obtain rfl := Query.transcript.inj heq
      rw [M.senc.decode_encode _ hwfV] at hdec
      obtain rfl := Option.some_inj.1 hdec
      exact hfresh x' hx' (congrArg SaltedStatement.stmt (hst.symm.trans hstV))
    · rw [GordieHowe.QROM.DB.lookup_restrict, GordieHowe.QROM.DB.lookup_restrict, ← hi, ← hi'1, hD i, hD i']
      simp only [Option.map_some, Option.some_inj]
      rw [hi'2]
      exact hd
  obtain ⟨i, hi1, hi2⟩ := hcov q hq
  rw [GordieHowe.QROM.DB.lookup_restrict, ← hi1, hD i, ← hi2, SPBCS.finalAnswer, hi1, hunprogrammed]
  rfl

variable {V : X → FullTr P t → Bool} {Qs : ∀ x, M.IOPQueries V x}
  {Wit : Type} {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit}
  (St : CausalStateFn P t X) {ε : ChIdx P t → ℝ≥0}

/-- **A database consistent with a tuple of `simExtGame` extracts, is in `bad`, or has a digest
collision**, at simulator responses in any type `R` and a claim check refining the spBCS
verifier (`hcv`). -/
theorem cover_simExtGameFor [DecidableEq X] (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    {u : Pf → M.NIProof} (hcv : cv.Refines Qs u) {K : ℕ}
    {o : GordieHowe.QROM.BaseGame.Tuple (Bits (queryBits k kN kS L)) (Out k e) (RegisterOf A Psim
        Q) K}
    (ho : o ∈ cv.simExtGame M A Psim Q fx K)
    {D : GordieHowe.QROM.DB (Bits (queryBits k kN kS L)) (Out k e)} (hD : o.InDB D) :
    D.restrict Query.toBits ∈ M.extracts rel E (SPBCS.advOut A Psim Q o.out).stmt ∨
      D.restrict Query.toBits ∈ M.bad rel E St ∪ digestCollision := by
  by_cases hcol : D.restrict Query.toBits ∈ digestCollision
  · exact Or.inr (Or.inr hcol)
  obtain ⟨h, hv, hcov⟩ := ho.2.1
  have hv' := hcv.1 h _ _ hv
  have hQ := lookup_of_mem_queries_of_no_collision A Psim Q fx ho hD hcol
    (Qs := Qs) (π' := u (SPBCS.advOut A Psim Q o.out).proof) fun q hq => hcov q (by
      show q ∈ (cv.prog _ _).trace h
      rw [hcv.2]
      exact hq)
  rcases mem_of_verify rel E St hrbr hv' (D := D.restrict Query.toBits) hQ with hc | hE | hb
  · exact Or.inr (Or.inr hc)
  · exact Or.inl hE
  · exact Or.inr (Or.inl hb)

end RunFor

section Run

variable {Qs}

variable (Qs) in
omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The extraction queries**: the spBCS verifier's queries under the final oracle, then the
simulator's queries read from the registers. -/
theorem trace_extProg (H : Bits (queryBits k kN kS L) → XOut k e) (v : RegisterOf A Psim Q) :
    (extractionProg A Psim Q Qs v).trace (fun a => outEquiv k e (H a)) =
      (M.queries (SPBCS.advOut A Psim Q v).stmt (SPBCS.advOut A Psim Q v).proof
        (chainOracle (H.reprogram (SPBCS.finalAss A Psim Q v)))
        (Qs (SPBCS.advOut A Psim Q v).stmt)).map Query.toBits ++
      SPBCS.simQueryInputs A Psim Q v :=
  trace_extractionProgFor A Psim Q _ H v

end Run

section RunComposite

variable {ksA : KindShape (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B)}
  (A : KindAlg ksA (Claim X M.NIProof))
  (Psim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' (M.Response B) SC) (Q : ℕ)
  {V : X → FullTr P t → Bool} {Qs : ∀ x, M.IOPQueries V x} (fx : X' → X)
  {Wit : Type} {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit}
  (St : CausalStateFn P t X) {ε : ChIdx P t → ℝ≥0}

/-- **A database consistent with a tuple of `simExtGame` extracts, is in `bad`, or has a digest
collision.** -/
@[headline]
theorem cover_simExtGame [DecidableEq X] (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    {K : ℕ}
    {o : GordieHowe.QROM.BaseGame.Tuple (Bits (queryBits k kN kS L)) (Out k e) (M.Register B A Psim Q) K}
    (ho : o ∈ simExtGame A Psim Q Qs fx K) {D : GordieHowe.QROM.DB (Bits (queryBits k kN kS L)) (Out k e)}
    (hD : o.InDB D) :
    D.restrict Query.toBits ∈ M.extracts rel E (SPBCS.advOut A Psim Q o.out).stmt ∨
      D.restrict Query.toBits ∈ M.bad rel E St ∪ digestCollision :=
  cover_simExtGameFor A Psim Q fx St hrbr (claimCheck_refines Qs) ho hD

end RunComposite

/-! ### The simulator's assignments in a run -/

section SimRun

variable (fx : X' → X)
  {Pf : Type} {ksA' : KindShape (Bits (queryBits k kN kS L)) (XOut k e) X' R}
  (A' : KindAlg ksA' (Claim X Pf))
  {C : Type} [Fintype C] [DecidableEq (SaltedCoins (FiatShamirSalt kS) C)]
  {Psim' : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R
    (SaltedCoins (FiatShamirSalt kS) C)}

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The structure of the assignments in force**: each was made by the program of a logged
proof query numbered below `Q`, programs the `xof` point of that proof query's salt at the digest of the
oracle in force at a `transcript` input the program queried, whose merge content holds the
salt and the queried statement. -/
theorem ass_structure (hA : M.SimAssignsAtKeysOf Psim' fx)
    (H : Bits (queryBits k kN kS L) → XOut k e) (c : Fin Q → SaltedCoins (FiatShamirSalt kS) C)
    (lg : LogReg X' A'.slots) (J : ℕ) {qa : Assignment (Bits (queryBits k kN kS L)) (XOut k e)}
    (hqa : qa ∈ ((simExtChallenger Psim' Q).stateAfter H c (requestsBefore lg J)).ass) :
    ∃ (j : Fin A'.slots) (r : X') (hQ : (requestsBefore lg j).length < Q) (bT : Bytes L)
      (cont : M.MContent), (j : ℕ) < J ∧ lg j = some r ∧
      Query.toBits (.transcript bT) ∈ (Psim'.prog r (c ⟨_, hQ⟩)).trace
        ((simExtChallenger Psim' Q).oracleAfter H c (requestsBefore lg j)) ∧
      M.senc.decode bT = some cont ∧ cont.stmt = ⟨(c ⟨_, hQ⟩).1, fx r⟩ ∧
      qa.input = Query.toBits (.xof (outEquiv k e
        ((simExtChallenger Psim' Q).oracleAfter H c (requestsBefore lg j)
          (Query.toBits (.transcript bT)))).digest (c ⟨_, hQ⟩).1) := by
  obtain ⟨j, r, hj, hr, hQ, hmem⟩ := (simExtChallenger Psim' Q).mem_ass_stateAfter H c lg J qa hqa
  have hQ' : (requestsBefore lg j).length < Q := hQ
  rw [progAfter_simExtChallenger Psim' Q H c _ r hQ', OracleProg.run_bind] at hmem
  obtain ⟨bT, cont, hT, hdec, hst, hqa1⟩ := hA r (c ⟨_, hQ'⟩) _ qa hmem
  exact ⟨j, r, hQ', bT, cont, hj, hr, hT, hdec, hst, hqa1⟩

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The oracle in force answers `transcript` queries as the base oracle.** -/
theorem oracleAfter_transcript (hA : M.SimAssignsAtKeysOf Psim' fx)
    (H : Bits (queryBits k kN kS L) → XOut k e) (c : Fin Q → SaltedCoins (FiatShamirSalt kS) C)
    (lg : LogReg X' A'.slots) (J : ℕ) (bT : Bytes L) :
    (simExtChallenger Psim' Q).oracleAfter H c (requestsBefore lg J)
      (Query.toBits (.transcript bT)) = H (Query.toBits (.transcript bT)) := by
  refine reprogram_apply_of_forall_ne H fun qa hqa heq => ?_
  obtain ⟨j, r, hQ, bT', cont, _, _, _, _, _, h⟩ := ass_structure Q fx A' hA H c lg J hqa
  rw [h] at heq
  cases Query.toBits.injective heq

/-- **A win, expanded by the extraction queries, is in the base game** `simExtGame` with
`kq + Q · q` queries, on registers consistent with the base oracle, for a claim check `cv`.
Hypotheses: `hkq`, accepting runs of `cv` make at most `kq` queries; `hA`, the simulator program
assigns only at the keys of its chain inputs. -/
theorem expand_mem_simExtGameFor {cv : ClaimCheck k kN kS L e X Pf} {kq : ℕ}
    (hkq : cv.QueriesAtMost kq)
    (hA : M.SimAssignsAtKeysOf Psim' fx)
    {H : Bits (queryBits k kN kS L) → XOut k e} {v : RegisterOf A' Psim' Q}
    (hv : A'.Consistent (simExtChallenger Psim' Q) H v) (hw : cv.Wins A' Psim' Q fx H v) :
    (simExtractionExpansionFor A' Psim' Q cv.prog).expand (fun a => outEquiv k e (H a)) v ∈
      cv.simExtGame M A' Psim' Q fx (kq + Q * Psim'.q) := by
  set h := chainOracle (H.reprogram (SPBCS.finalAss A' Psim' Q v))
  have htr := trace_extractionProgFor A' Psim' Q cv.prog H v
  have hlen : ((extractionProgFor A' Psim' Q cv.prog v).trace (fun a => outEquiv k e (H
      a))).length ≤
      kq + Q * Psim'.q := by
    rw [htr, List.length_append, List.length_map]
    exact Nat.add_le_add (hkq _ h _ hw.2) (SPBCS.simQueryInputs_length_le A' Psim' Q v)
  have hmem : ∀ y ∈ (extractionProgFor A' Psim' Q cv.prog v).trace (fun a => outEquiv k e (H a)),
      ∃ i : Fin (kq + Q * Psim'.q),
        ((simExtractionExpansionFor A' Psim' Q cv.prog).expand
          (fun a => outEquiv k e (H a)) v).queries i = y ∧
        ((simExtractionExpansionFor A' Psim' Q cv.prog).expand
          (fun a => outEquiv k e (H a)) v).answers i = outEquiv k e (H y) :=
    fun y hy => OracleProg.mem_expand_toExpansion _ _ _ v hlen hy
  refine ⟨hw.1, ⟨h, hw.2, fun q hq => ?_⟩, fun qa hqa => ?_⟩
  · obtain ⟨i, hi1, hi2⟩ := hmem (Query.toBits q)
      (by rw [htr]; exact List.mem_append_left _ (List.mem_map_of_mem hq))
    refine ⟨i, hi1, ?_⟩
    rw [hi1, hi2]
    exact SPBCS.finalAnswer_eq A' Psim' Q H v q
  · change qa ∈ SPBCS.finalAss A' Psim' Q v at hqa
    rw [SPBCS.finalAss_of_consistent A' Psim' Q hv] at hqa
    obtain ⟨j, r, hQ, bT, cont, -, hr, hT, hdec, hst, hqa1⟩ :=
      ass_structure Q fx A' hA H v.chal.coins v.chal.logs A'.slots hqa
    obtain ⟨i, hi1, hi2⟩ := hmem _ (by
      rw [htr]
      exact List.mem_append_right _ (SPBCS.mem_simQueryInputs A' Psim' Q hv hr hQ hT))
    refine ⟨i, bT, _, cont, r, hi1, hdec, hst, SPBCS.mem_queried A' Psim' Q hv hr hQ, ?_⟩
    rw [hqa1, hi2, oracleAfter_transcript Q fx A' hA H v.chal.coins v.chal.logs j bT]

/-- **A win, expanded by the extraction queries, is in the base game** `simExtGame` with
`kq + Q · q` queries, on registers consistent with the base oracle. Hypotheses: `hk`, a nonzero
digest length; `hkq`, accepting runs make at most `kq` verifier queries; `hA`, the simulator
program assigns only at the keys of its chain inputs. -/
theorem expand_mem_simExtGame (A'' : KindAlg ksA' (Claim X M.NIProof)) {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq)
    (hA : M.SimAssignsAtKeysOf Psim' fx)
    {H : Bits (queryBits k kN kS L) → XOut k e} {v : RegisterOf A'' Psim' Q}
    (hv : A''.Consistent (simExtChallenger Psim' Q) H v) (hw : Wins A'' Psim' Q Qs fx H v) :
    (simExtractionExpansion A'' Psim' Q Qs).expand (fun a => outEquiv k e (H a)) v ∈
      simExtGame A'' Psim' Q Qs fx (kq + Q * Psim'.q) :=
  expand_mem_simExtGameFor Q fx A'' (QueriesAtMost.claimCheck hkq) hA hv hw

end SimRun

end

end GordieHowe.SPBCS
