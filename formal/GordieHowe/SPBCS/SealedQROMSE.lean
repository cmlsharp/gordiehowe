-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.SimExtractUnruh
public import GordieHowe.SPBCS.SimExtractJoint
public import GordieHowe.SPBCS.SimOracle
public import GordieHowe.SPBCS.SealedQROM

@[expose] public section

/-!
# Simulation-sound extractability of the sealed spBCS argument in the QROM

The sealed simulation-extraction theorems hold for every counted simulator program that assigns
only at the keys of its chain inputs (`SimAssignsAtKeysOf`), with any response type, such as the
spBCS simulator followed by the seal program (`NARG.Simulator.post`), the simulator of the sealed
zero-knowledge theorems, whose assignments are the spBCS simulator's (`assignsAtKeys_post`,
`SimAssignsAtKeysOf.encode`). The sealed verifier as a claim check (`claimCheckSealed`) accepts by
`AcceptsSealed` and queries what the spBCS verifier queries on the claim without its seal, so it
refines the spBCS verifier (`claimCheckSealed_refines`) and keeps its query bound
(`QueriesAtMost.claimCheckSealed`). The simulation-sound extractability forms at a claim check
refining the spBCS verifier then give the sealed forms, at the knowledge error with the collision
coefficient of the flips by entry class (`condInstab_bad_le_slot`) and the simulator's queries per
proof query (Unruh's form at `simExtractionError`):

- `simulation_sound_extractability_sealed`: with freshness in both experiments
  (`ClaimCheck.SimulationSoundExtractableFresh`);
- `simulation_sound_extractability_query_free_sealed`: for query-free tests with Unruh's Prove
  (`ClaimCheck.SimulationSoundExtractableQueryFree`);
- `simulation_sound_extractability_query_free_unruh_sealed`: for query-free tests in Unruh's form
  (`ClaimCheck.SimulationSoundExtractableQueryFreeUnruh`);
- `simulation_sound_extractability_sim_oracle_sealed`: for tests that query the oracle, answered by
  the simulated oracle after extraction, with the targeted extractor on the proof without its seal
  (`ClaimCheck.SimulationSoundExtractableSimOracle` at `SealedProof.proof`);
- `weak_online_simulation_extractability_qrom_sealed`: the joint form
  (`ClaimCheck.WeakOnlineSimulationExtractable`). It reads the verdict from the answers the
  extraction run received, so it needs a seal leaf with a round (`hz`), at which the seal is read
  from the verifier's queries (`claimCheckSealed_queryDetermined`).
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum
open scoped ENNReal NNReal

variable {ι : Type} {t : SPTerm ι} {Mg : Merges t} {k kN kS L e : ℕ} {n : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (n j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)] {X : Type}

section Post

variable {M : SPBCS Mg P X k kN kS L e}

/-- **A classical simulator program followed by a program assigns only at the keys of its chain
inputs** when the simulator does: the assignments of `S.post f hf` are those of `S`, and the trace
of `S` is a prefix of its trace. -/
theorem assignsAtKeys_post {X' R R' C : Type}
    {S : NARG.Simulator (Query k kN kS L) (Out k e) X' R (SaltedCoins (FiatShamirSalt kS) C)}
    {fx : X' → X} (h : ∀ r c, M.AssignsAtKeys (S.prog r c) ⟨c.salt, fx r⟩)
    (f : X' → R → GordieHowe.OracleProg (Query k kN kS L) (Out k e) R') {q : ℕ}
    (hf : ∀ x π, (f x π).QueriesLE q) (r : X') (c : SaltedCoins (FiatShamirSalt kS) C) :
    M.AssignsAtKeys ((S.post f hf).prog r c) ⟨c.salt, fx r⟩ := by
  intro O qa hqa
  simp only [NARG.Simulator.post, GordieHowe.OracleProg.run_bind,
    GordieHowe.OracleProg.run_mapOutput] at hqa
  obtain ⟨bT, cnt, hT, hrest⟩ := h r c O qa hqa
  refine ⟨bT, cnt, ?_, hrest⟩
  simp only [NARG.Simulator.post, GordieHowe.OracleProg.trace_bind]
  exact List.mem_append_left _ hT

/-- **A classical simulator program run through `queryEncoding` assigns only at the keys of its
chain inputs** when it does in the classical model (`simAssignsAtKeys_of_mapQuery`). -/
theorem SimAssignsAtKeysOf.encode [∀ j i, Fintype ((M.comp j).MessageWrite i)] {X' R C : Type}
    {S : NARG.Simulator (Query k kN kS L) (Out k e) X' R (SaltedCoins (FiatShamirSalt kS) C)}
    {fx : X' → X} (h : ∀ r c, M.AssignsAtKeys (S.prog r c) ⟨c.salt, fx r⟩) :
    M.SimAssignsAtKeysOf (S.encode queryEncoding) fx :=
  simAssignsAtKeys_of_mapQuery S.prog (fun _ _ => rfl) h

/-- **The queries of a simulator program followed by a program**: those of the simulator plus
those of the program. -/
theorem q_post {X' R R' C : Type}
    (S : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X' R C)
    (f : X' → R → GordieHowe.OracleProg (Bits (queryBits k kN kS L)) (XOut k e) R') {q : ℕ}
    (hf : ∀ x π, (f x π).QueriesLE q) : (S.post f hf).q = S.q + q :=
  rfl

end Post

section Sealed

variable (M : SPBCS Mg P X k kN kS L e) (z : t.Leaf) {V : X → FullTr P t → Bool}

/-- **The sealed verifier as a claim check** on the IOP queries `Qs`: acceptance by
`AcceptsSealed`, the queries of the spBCS verifier on the proof without its seal. -/
abbrev claimCheckSealed (Qs : ∀ x, M.IOPQueries V x) : ClaimCheck k kN kS L e X M.SealedProof :=
  ⟨fun h x σ => M.AcceptsSealed z h x σ (Qs x), fun x σ => M.queryProg x σ.proof (Qs x)⟩

variable {M}

/-- **The sealed verifier refines the spBCS verifier**: a sealed proof it accepts has a proof the
spBCS verifier accepts, read through `SealedProof.proof`, with the same query program
(`AcceptsSealed.accepts`). -/
theorem claimCheckSealed_refines (Qs : ∀ x, M.IOPQueries V x) :
    (M.claimCheckSealed z Qs).Refines Qs SealedProof.proof :=
  ⟨fun _ _ _ hv => hv.accepts, fun _ _ => rfl⟩

/-- **A query bound of the spBCS verifier is one of the sealed verifier.** -/
theorem QueriesAtMost.claimCheckSealed {Qs : ∀ x, M.IOPQueries V x} {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) : (M.claimCheckSealed z Qs).QueriesAtMost kq :=
  fun x h σ hv => hkq x h σ.proof hv.accepts

/-- **The sealed verifier's acceptance depends on the oracle only at its queries** for a seal leaf
with a round (`hz`): the verifier's (`accepts_of_eqOn_queries`) and the seal's
(`sealOf_eq_of_eqOn_queries`). -/
theorem claimCheckSealed_queryDetermined (Qs : ∀ x, M.IOPQueries V x) (hz : 0 < n z.label) :
    (M.claimCheckSealed z Qs).QueryDetermined :=
  fun _ _ _ _ hv hh =>
    ⟨accepts_of_eqOn_queries hh hv.1, hv.2.trans (sealOf_eq_of_eqOn_queries M z hz hh).symm⟩

variable [∀ j i, Fintype ((M.comp j).MessageWrite i)] {Qs : ∀ x, M.IOPQueries V x} {R C : Type}
  [Fintype R] [DecidableEq R] [Fintype C] [DecidableEq (SaltedCoins (FiatShamirSalt kS) C)]

/-- **Simulation-sound extractability of the sealed spBCS argument in the QROM**, with freshness
in both experiments (`ClaimCheck.SimulationSoundExtractableFresh` at the sealed verifier
`claimCheckSealed`): for a composite causally round-by-round knowledge sound at the causal
extractor `E` with errors `ε` (`hrbr`), query phases whose accepting runs make at most `kq`
verifier queries (`hkq`), and a counted simulator program `Sim` that assigns only at the keys of
its chain inputs (`hA`): against every query-bounded adversary outputting sealed proofs, the spBCS
knowledge error at `kq + Q q` appended queries and `tq + Q q + kq + Q q` queries in all, `q` the
queries of one run of `Sim`, with the collision coefficient `max 2 T + 1`, `T` the Merkle trees
(`condInstab_bad_le_slot`), the extractor `dbExtract`. -/
theorem simulation_sound_extractability_sealed [DecidableEq X] {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X R
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeysOf Sim id) :
    (M.claimCheckSealed z Qs).SimulationSoundExtractableFresh M rel E kq Sim fun tq Q =>
      knowledgeError k e (kq + Q * Sim.q) (tq + Q * Sim.q + (kq + Q * Sim.q))
        (Fintype.card M.TreeSig) 0 (maxError ε) :=
  ((M.claimCheckSealed z Qs).simulation_sound_extractability_game_of
    (claimCheckSealed_refines z Qs) (QueriesAtMost.claimCheckSealed z hkq) hrbr _ 0
    (fun b => by
      simpa only [Nat.add_zero] using M.condInstab_bad_le_slot rel E St hrbr (tq := b))
    Sim hA).queryBounded

/-- **Simulation-sound extractability of the sealed spBCS argument in the QROM at a simulator
aborting on the statements of `Z`** (`simulation_sound_extractability_sealed` at `Sim.abortOn Z p₀`,
which assigns only at the keys of its chain inputs, `SimAssignsAtKeysOf.abortOn`): the error of
`simulation_sound_extractability_sealed` at `Sim`'s query count. -/
theorem simulation_sound_extractability_sealed_abortOn [DecidableEq X] {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X R
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeysOf Sim id) (Z : X → Bool)
    (p₀ : R) :
    (M.claimCheckSealed z Qs).SimulationSoundExtractableFresh M rel E kq (Sim.abortOn Z p₀)
      fun tq Q =>
        knowledgeError k e (kq + Q * Sim.q) (tq + Q * Sim.q + (kq + Q * Sim.q))
          (Fintype.card M.TreeSig) 0 (maxError ε) :=
  simulation_sound_extractability_sealed z hkq hrbr (Sim.abortOn Z p₀) (hA.abortOn Z p₀)

/-- **Simulation-sound extractability of the sealed spBCS argument for query-free tests, with
Unruh's Prove** (`ClaimCheck.SimulationSoundExtractableQueryFree` at the sealed verifier): at the
hypotheses and the error of `simulation_sound_extractability_sealed`. -/
theorem simulation_sound_extractability_query_free_sealed [DecidableEq X] {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X R
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeysOf Sim id) :
    (M.claimCheckSealed z Qs).SimulationSoundExtractableQueryFree M rel E kq Sim fun tq Q =>
      knowledgeError k e (kq + Q * Sim.q) (tq + Q * Sim.q + (kq + Q * Sim.q))
        (Fintype.card M.TreeSig) 0 (maxError ε) :=
  ((M.claimCheckSealed z Qs).simulation_sound_extractability_game_of
    (claimCheckSealed_refines z Qs) (QueriesAtMost.claimCheckSealed z hkq) hrbr _ 0
    (fun b => by
      simpa only [Nat.add_zero] using M.condInstab_bad_le_slot rel E St hrbr (tq := b))
    Sim hA).toFolded.toQueryFree

/-- **Simulation-sound extractability of the sealed spBCS argument for query-free tests, in
Unruh's form** (`ClaimCheck.SimulationSoundExtractableQueryFreeUnruh` at the sealed verifier): at
the hypotheses of `simulation_sound_extractability_sealed`, Unruh's Prove with the test is at most
Unruh's Extract with the test at the coherent database extractor reading the sealed verifier's
queries, plus `simExtractionError kq (maxError ε) q tq Q`. -/
theorem simulation_sound_extractability_query_free_unruh_sealed [DecidableEq X] {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X R
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeysOf Sim id) :
    (M.claimCheckSealed z Qs).SimulationSoundExtractableQueryFreeUnruh M rel E kq Sim
      (M.simExtractionError kq (maxError ε) Sim.q) :=
  (M.claimCheckSealed z Qs).simulation_sound_extractability_query_free_unruh
    (claimCheckSealed_refines z Qs) (QueriesAtMost.claimCheckSealed z hkq) hrbr Sim hA

/-- **Simulation-sound extractability of the sealed spBCS argument for tests that query the oracle**
(`ClaimCheck.SimulationSoundExtractableSimOracle` at the sealed verifier, with the targeted
extractor `E_T` on the proof without its seal): at the hypotheses of
`simulation_sound_extractability_sealed`, the test in Extract′ answered by the simulated oracle
after extraction, the error of `simulation_sound_extractability_sealed` at `tq + tTest` queries
plus `swapError tTest`. -/
theorem simulation_sound_extractability_sim_oracle_sealed [DecidableEq X] {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X R
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeysOf Sim id) :
    (M.claimCheckSealed z Qs).SimulationSoundExtractableSimOracle SealedProof.proof rel E kq Sim
      fun tq tTest Q =>
        knowledgeError k e (kq + Q * Sim.q) (tq + tTest + Q * Sim.q + (kq + Q * Sim.q))
          (Fintype.card M.TreeSig) 0 (maxError ε) + M.swapError tTest :=
  ((M.claimCheckSealed z Qs).simulation_sound_extractability_sim_oracle_game_of
    SealedProof.proof (claimCheckSealed_refines z Qs) (QueriesAtMost.claimCheckSealed z hkq) hrbr
    _ 0 (fun b => by
      simpa only [Nat.add_zero] using M.condInstab_bad_le_slot rel E St hrbr (tq := b))
    Sim hA).queryBounded

/-- **Weak online simulation extractability of the sealed spBCS argument in the QROM** (the joint
form, `ClaimCheck.WeakOnlineSimulationExtractable` at the sealed verifier): at the hypotheses of
`simulation_sound_extractability_sealed` and for a seal leaf with a round (`hz`), against every
query-bounded adversary outputting sealed proofs, the extraction run of the database extractor
`dbExtract` leaves the control, the verdict and the adversary's unmeasured workspace in the model's
simulated run's state, and wins without extraction with probability at most the error of
`simulation_sound_extractability_sealed`. -/
theorem weak_online_simulation_extractability_qrom_sealed [DecidableEq X] (hz : 0 < n z.label)
    {kq : ℕ} (hkq : M.QueriesAtMost Qs kq) {Wit : Type}
    {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
    {ε : ChIdx P t → ℝ≥0} (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    (Sim : NARG.Simulator (Bits (queryBits k kN kS L)) (XOut k e) X R
      (SaltedCoins (FiatShamirSalt kS) C)) (hA : M.SimAssignsAtKeysOf Sim id) :
    (M.claimCheckSealed z Qs).WeakOnlineSimulationExtractable M rel E kq Sim fun tq Q =>
      knowledgeError k e (kq + Q * Sim.q) (tq + Q * Sim.q + (kq + Q * Sim.q))
        (Fintype.card M.TreeSig) 0 (maxError ε) :=
  (M.claimCheckSealed z Qs).weak_online_simulation_extractability_qrom_of
    (claimCheckSealed_refines z Qs) (QueriesAtMost.claimCheckSealed z hkq)
    (claimCheckSealed_queryDetermined z Qs hz) hrbr _ 0
    (fun b => by
      simpa only [Nat.add_zero] using M.condInstab_bad_le_slot rel E St hrbr (tq := b))
    Sim hA

end Sealed

end GordieHowe.SPBCS
