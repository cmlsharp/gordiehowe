-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.Sealed
public import GordieHowe.SPBCS.ZeroKnowledgeROM
public import GordieHowe.Model.ROM.NIZKPost

@[expose] public section

/-!
# Zero knowledge of the sealed spBCS argument in the ROM

The sealed argument's prover and simulator are the spBCS prover and simulator followed by the
seal program (`sealPost`): on a proof, the verifier's rounds queries and the seal leaf's first
chain input, through the bit encoding of the oracle (`queryEncoding`); on a refused proof query,
nothing. The seal program makes `sealQueries = 2 · t.size n + |Site| + 1` queries
(`sealPost_queriesLE`, `sealProg_depth`), all on the slice of the proof's salt
(`querySalt_mem_trace_sealProg`), so the post-processed prover and simulator are local in their
salt and slice-close at the bound of the unsealed pair (`SaltedLocal.post`, `SliceCloseAt.post`):
`zeroKnowledgeROM_sealed`, `everlastingZeroKnowledge_rom_games_sealed`, at the error
`zkErrorROM δ` of the unsealed argument, for the prover with grinding and the simulator with
grinding `niGrindSimulator`.
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM
open scoped ENNReal NNReal BigOperators

variable {ι : Type} {k kN kS L e : ℕ} {t : SPTerm ι}

section Seal

variable {Mg : Merges t} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {X : Type}
  (M : SPBCS Mg P X k kN kS L e) (z : t.Leaf)

/-- **The seal program**: the verifier's rounds queries on the proof, then the seal leaf's
first chain input, returning its digest. -/
def sealProg (x : X) (π : M.NIProof) :
    GordieHowe.OracleProg (Query k kN kS L) (Out k e) (Digest k) :=
  (M.roundsProg x π).bind fun st =>
    .query (.transcript (M.senc.encode (roundContent (M.ssOf x π) st.chains st.finals z [])))
      fun a => .pure a.digest

/-- **The seal program computes the seal.** -/
theorem run_sealProg (h : Query k kN kS L → Out k e) (x : X) (π : M.NIProof) :
    (M.sealProg z x π).run h = M.sealOf z h x π := by
  have hf : ((M.roundsProg x π).run h).finals = M.finals h (M.ssOf x π) π.writes :=
    funext fun s => M.agrees_roundsProg x π h (.sink s)
  simp only [sealProg, GordieHowe.OracleProg.run_bind, GordieHowe.OracleProg.run_query,
    GordieHowe.OracleProg.run_pure, M.chains_roundsProg, hf]
  rfl

/-- The number of queries of the seal program. -/
def sealQueries : ℕ := 2 * t.size n + Fintype.card Mg.Site + 1

/-- **The seal program makes `sealQueries` queries on every branch.** -/
theorem sealProg_depth (x : X) (π : M.NIProof) :
    (M.sealProg z x π).Depth (sealQueries (Mg := Mg) (n := n)) := by
  rw [sealQueries, size_eq_sum]
  exact (M.depth_roundsProg x π).bind fun _ => .query _ _ 0 fun _ => .pure _ 0

/-- **The seal program makes `sealQueries` queries.** -/
theorem sealProg_queriesLE (x : X) (π : M.NIProof) :
    (M.sealProg z x π).QueriesLE (sealQueries (Mg := Mg) (n := n)) := fun h => by
  simp only [sealProg, GordieHowe.OracleProg.trace_bind, GordieHowe.OracleProg.trace_query,
    GordieHowe.OracleProg.trace_pure, List.length_append, List.length_cons, List.length_nil,
    M.length_trace_roundsProg, sealQueries, size_eq_sum]
  omega

variable (B : ℕ)

/-- **A sealed response**: a bounded proof with its seal, or a refused proof query. -/
abbrev SealedResponse : Type := Option (M.BProof B × Digest k)

/-- **The seal post-processing of a response** through the bit encoding of the oracle. -/
def sealPost (x : X) : M.Response B →
    GordieHowe.OracleProg (Bits (queryBits k kN kS L)) (XOut k e) (M.SealedResponse B)
  | none => .pure none
  | some π => ((M.sealProg z x π.1).mapQuery Query.toBits (outEquiv k e)).mapOutput
      fun d => some (π, d)

/-- **The seal post-processing makes at most `sealQueries` queries.** -/
theorem sealPost_queriesLE (x : X) (r : M.Response B) :
    (M.sealPost z B x r).QueriesLE (sealQueries (Mg := Mg) (n := n)) := by
  cases r with
  | none => exact GordieHowe.OracleProg.QueriesLE.pure _ _
  | some π =>
    intro H
    simp only [sealPost, GordieHowe.OracleProg.trace_mapOutput,
      GordieHowe.OracleProg.trace_mapQuery, List.length_map]
    exact M.sealProg_queriesLE z x π.1 _

/-- **The seal post-processing seals the proof** against the oracle read through the encoding. -/
theorem run_sealPost (x : X) (π : M.BProof B) (H : Bits (queryBits k kN kS L) → XOut k e) :
    (M.sealPost z B x (some π)).run H = some (π, M.sealOf z (chainOracle H) x π.1) := by
  simp only [sealPost, GordieHowe.OracleProg.run_mapOutput, GordieHowe.OracleProg.run_mapQuery,
    run_sealProg]
  rfl

/-- **The seal program reads only the slice of the proof's salt**: every query of its run is a
chain input or a final input with the proof's salted statement, or a stream point at the proof's
salt. -/
theorem querySalt_mem_trace_sealProg (hz : 0 < n z.label) (h : Query k kN kS L → Out k e)
    (x : X) (π : M.NIProof) {q : Query k kN kS L} (hq : q ∈ (M.sealProg z x π).trace h) :
    M.querySalt q = some π.salt := by
  have hf : ((M.roundsProg x π).run h).finals = M.finals h (M.ssOf x π) π.writes :=
    funext fun s => M.agrees_roundsProg x π h (.sink s)
  simp only [sealProg, GordieHowe.OracleProg.trace_bind, GordieHowe.OracleProg.trace_query,
    GordieHowe.OracleProg.trace_pure, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, M.chains_roundsProg, hf] at hq
  rcases hq with hq | rfl
  · obtain ⟨o, ho⟩ := (M.mem_roundsProg_iff x π h).1 hq
    cases o with
    | leaf p =>
      obtain ⟨j, hj, rfl | rfl⟩ := (ComponentModel.mem_trace_chainProg_iff _ _ _ _ h _ _).1 ho
      · exact M.querySalt_transcript_encode (wf_roundContent_chains (M := M) (h := h)
          (ss := M.ssOf x π) (wr := π.writes) p (ComponentModel.chainWF_chainWith _ _ _ _ _ _ _)
          (by rw [ComponentModel.length_chainWith]; exact hj))
      · rfl
    | sink s =>
      rw [honestTrace, List.mem_singleton] at ho
      subst ho
      exact M.querySalt_transcript_encode (wf_finalContent_chains (M := M) (h := h)
        (ss := M.ssOf x π) (wr := π.writes) s)
  · exact M.querySalt_transcript_encode (wf_roundContent_chains (M := M) (h := h)
      (ss := M.ssOf x π) (wr := π.writes) z (l := []) (fun _ hj => absurd hj (by simp))
      (by simpa using hz))

/-- **The seal post-processing reads only the slice of the proof's salt.** -/
theorem sealPost_congr (hz : 0 < n z.label) (x : X) {r : M.Response B}
    {σ : FiatShamirSalt kS} (hr : ∀ π, r = some π → π.1.salt = σ)
    {O O' : Bits (queryBits k kN kS L) → XOut k e} (hO : AgreeOnSlice M.saltOfBits σ O O') :
    (M.sealPost z B x r).run O = (M.sealPost z B x r).run O' := by
  cases r with
  | none => rfl
  | some π =>
    rw [run_sealPost, run_sealPost, ← run_sealProg, ← run_sealProg]
    congr 2
    refine GordieHowe.OracleProg.run_congr _ fun q hq => ?_
    have hs := M.querySalt_mem_trace_sealProg z hz _ x π.1 hq
    rw [hr π rfl] at hs
    simp only [chainOracle]
    rw [hO _ (Or.inr (by rw [M.saltOfBits_toBits]; exact hs))]

end Seal

section ZK

variable {Mg : Merges t} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {γ : GrindRoles n}
  {X : Type} {M : SPBCS Mg (withGrindingP P γ) X k kN kS L e} [∀ j i, Nonempty ((P j).Challenge i)]
  {E : (j : ι) → (M.comp j).Encoder} {V : X → FullTr (withGrindingP P γ) t → Bool}
  {Qs : ∀ x, M.IOPQueries V x} {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) (B : ℕ) (G : Internal.GrindSearch M)
  [∀ j i, Fintype ((M.comp j).MessageWrite i)] {Wit R : Type} [Fintype R] [Nonempty R]
  (honest : Wit → R → CausalProver P t X) {Pub : Type} (pub : X → Pub) {Sim : CausalJointSimulator MV₀ Pub} (T : M.Preimages)
  {rel : Set (X × Wit)} {δ : ℝ≥0} (z : t.Leaf)

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] [∀ j i, Nonempty ((P j).Challenge i)] [Fintype R]
  [Nonempty R] in
/-- **The prover's proof carries the coins' salt.** -/
theorem niProverZKM_salt (H : Bits (queryBits k kN kS L) → XOut k e) (x : X) (w : Wit)
    (c : SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R)) (π : M.BProof B)
    (hπ : (M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs).prove H x w c =
      some π) : π.1.salt = c.salt := by
  change SPBCS.Internal.encodeTotal M B _ = some π at hπ
  unfold SPBCS.Internal.encodeTotal at hπ
  split_ifs at hπ
  cases hπ
  rfl

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The simulator's proof carries the coins' salt.** -/
theorem niGrindSimulator_salt (H : Bits (queryBits k kN kS L) → XOut k e) (x : X)
    (s : SaltedCoins (FiatShamirSalt kS) (GrindSimCoins G T Sim)) (π : M.BProof B)
    (hπ : ((niGrindSimulator VE.toViewRead B G pub Sim T).run H x s).proof = some π) :
    π.1.salt = s.salt := by
  change (grindRun VE.toViewRead B G T H x s.salt _ s.coins.draw).proof = some π at hπ
  unfold grindRun at hπ
  have hsome : ∀ {W : Type} (o : Option W)
      (f : W → NARG.SimOutput (Bits (queryBits k kN kS L)) (XOut k e) (M.Response B)),
      (o.elim ⟨none, []⟩ f).proof = some π → ∃ w, (f w).proof = some π := by
    rintro W (_ | w) f h
    · cases h
    · exact ⟨w, h⟩
  obtain ⟨wr, hwr⟩ := hsome _ _ hπ
  change SPBCS.Internal.encodeTotal M B _ = some π at hwr
  unfold SPBCS.Internal.encodeTotal at hwr
  split_ifs at hwr
  cases hwr
  rfl

/-- **Everlasting zero knowledge of the sealed spBCS argument in the classical random-oracle
model**: the prover `niProverZKM` with grinding and the simulator `niGrindSimulator` followed by
the seal post-processing (`sealPost`) are indistinguishable with the error `zkErrorROM δ` of the
unsealed argument: the seal program reads only the slice of the proof's salt
(`querySalt_mem_trace_sealProg`), so the post-processed pair is local in its salt
(`SaltedLocal.post`) and slice-close at the same bound (`SliceCloseAt.post`), and the salted
hybrid argument of `zeroKnowledgeROM` applies to it. Hypotheses: the encoders' columns ignore the
nonce (`hc`), and the base composite is honest-verifier zero knowledge on its views `MV₀`
(`hvzk`). -/
theorem zeroKnowledgeROM_sealed [DecidablePred (· ∈ rel)] (hz : 0 < n z.label)
    (hc : ColsIgnoreNonce E) (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    ROM.NIZK.EverlastingZeroKnowledge (fun x w => (x, w) ∈ rel)
      ((M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs).post (M.sealPost z B))
      (PMF.uniformOfFintype _)
      ((niGrindSimulator VE.toViewRead B G pub Sim T).post (M.sealPost z B))
      (M.zkErrorROM δ) := by
  have hloc := (saltedLocal B G VE honest pub Sim T).post (M.sealPost z B)
    (fun H x w c O O' hO => M.sealPost_congr z B hz x
      (fun π hπ => niProverZKM_salt B G honest H x w c π hπ) hO)
    (fun H x s O O' hO => M.sealPost_congr z B hz x
      (fun π hπ => niGrindSimulator_salt VE B G pub T H x s π hπ) hO)
  refine (ROM.NIZK.everlastingZeroKnowledge_of_sliceCloseAt hloc
    ((sliceCloseAt VE B G honest pub T hc hvzk).post (M.sealPost z B))).mono fun tq Q => ?_
  have hsalt : (Fintype.card (FiatShamirSalt kS) : ℝ) = 2 ^ (8 * kS) := by
    rw [show Fintype.card (FiatShamirSalt kS) = 2 ^ (8 * kS) from Out.card_digest]
    push_cast
    ring
  rw [hsalt, SPBCS.zkErrorROM]
  gcongr
  exact M.expect_oneProofBound_le δ

/-- **Zero knowledge of the sealed spBCS argument in the classical random-oracle model against
query-bounded adversaries**, from `zeroKnowledgeROM_sealed`, at the error `zkErrorROM δ` of the
unsealed argument. -/
theorem everlastingZeroKnowledge_rom_games_sealed [DecidablePred (· ∈ rel)] (hz : 0 < n z.label)
    (hc : ColsIgnoreNonce E) (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    GordieHowe.ROM.EverlastingZeroKnowledge (fun x w => (x, w) ∈ rel)
      ((M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs).post (M.sealPost z B))
      (PMF.uniformOfFintype _)
      ((niGrindSimulator VE.toViewRead B G pub Sim T).post (M.sealPost z B))
      (M.zkErrorROM δ) :=
  ROM.QueryBoundedAdversary.everlastingZeroKnowledge_of_nizk
    (zeroKnowledgeROM_sealed VE B G honest pub T z hz hc hvzk)

/-- **Everlasting zero knowledge of the sealed spBCS argument in the QROM** (the prover and
simulator functions, `EverlastingZeroKnowledgePure`, statements and witnesses read through `fx`
and `fw`), at the error `zkError δ` of the unsealed argument (`everlastingZeroKnowledge`): the
post-processed pair is local in its salt (`SaltedLocal.post`) and slice-close at the same bound
(`SliceCloseAt.post`, averaged by `SliceCloseAt.sliceClose`). -/
theorem everlastingZeroKnowledge_sealed [DecidablePred (· ∈ rel)] (hz : 0 < n z.label)
    {X' W' : Type} [Fintype X'] [DecidableEq X'] [Fintype W'] [DecidableEq W'] (fx : X' → X)
    (fw : W' → Wit) (hc : ColsIgnoreNonce E) (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    EverlastingZeroKnowledgePure (fun x w => (fx x, fw w) ∈ rel)
      (((M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs).post
        (M.sealPost z B)).comap fx fw) (PMF.uniformOfFintype _)
      (((niGrindSimulator VE.toViewRead B G pub Sim T).post (M.sealPost z B)).comap fx)
      (M.zkError δ) := by
  have hloc := (saltedLocal B G VE honest pub Sim T).post (M.sealPost z B)
    (fun H x w c O O' hO => M.sealPost_congr z B hz x
      (fun π hπ => niProverZKM_salt B G honest H x w c π hπ) hO)
    (fun H x s O O' hO => M.sealPost_congr z B hz x
      (fun π hπ => niGrindSimulator_salt VE B G pub T H x s π hπ) hO)
  have hzk := everlastingZeroKnowledgePure_of_sliceClose _ _ _ _ _ (hloc.comap fx fw)
    ((((sliceCloseAt VE B G honest pub T hc hvzk).post (M.sealPost z B)).sliceClose).comap
      fx fw)
  refine EverlastingZeroKnowledgePure.mono hzk fun tq Q => ?_
  unfold SPBCS.zkError
  have hsalt : (Fintype.card (FiatShamirSalt kS) : ℝ) = 2 ^ (8 * kS) := by
    rw [show Fintype.card (FiatShamirSalt kS) = 2 ^ (8 * kS) from Out.card_digest]
    push_cast
    ring
  have hsqrt : √(Fintype.card (FiatShamirSalt kS) : ℝ) = 2 ^ (4 * kS) := by
    rw [hsalt, show 8 * kS = 4 * kS * 2 by ring, pow_mul, Real.sqrt_sq (by positivity)]
  have hE := M.expect_oneProofBound_le δ
  rw [hsqrt, hsalt]
  gcongr

end ZK

end GordieHowe.SPBCS
