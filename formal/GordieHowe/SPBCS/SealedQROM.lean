-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.SealedZK
public import GordieHowe.SPBCS.Online
public import GordieHowe.Model.NARG.VerifierComap

@[expose] public section

/-!
# Knowledge soundness of the sealed spBCS argument in the QROM and the ROM

The sealed verifier as a `NARG.QROM.Verifier` with `kq` queries (`toQVerifierSealed`): the queries
of the spBCS verifier (`toQVerifier`) on the claim without its seal, accepting when some oracle with
the answers at these queries makes the sealed verifier accept (`NARG.Verifier.strengthen`);
`qVerifierSealed` is it at the query budget of the format bounds. For a query budget and a seal leaf
with a round it accepts exactly the claims the sealed verifier accepts
(`accepted_toQVerifierSealed_iff`, `accepted_qVerifierSealed_iff`; classically
`accepted_toRVerifierSealed_iff`). It accepts less than the spBCS verifier on the unsealed claim, so
the spBCS knowledge bound is one of it (`NARG.QROM.Verifier.KnowledgeBound.strengthen`), at the same
queries: online extractability and soundness at the errors of `onlineExtracts_toQVerifier` and
`soundness_toQVerifier` for a query budget `kq` of the accepting runs
(`onlineExtracts_toQVerifierSealed`, `soundness_toQVerifierSealed`), at the format bounds
(`onlineExtracts_qrom_sealed`, `soundness_qrom_sealed`), and the state clause
(`state_clause_qrom_sealed`). Classically, the sealed verifier is its own `NARG.ROM.Verifier`
(`toRVerifierSealed`, `rVerifierSealed` at the format bounds) on the sealed expansion
(`expansionSealed`), accepting what the sealed verifier accepts; the sealed knowledge bound
(`knowledge_of_causalRBR_rom_joint_sealed`) is its joint bound (`jointBound_sealed`), at
`knowledgeErrorROMSealed`: online extractability and soundness in the ROM
(`onlineExtracts_toRVerifierSealed`, `soundness_toRVerifierSealed`, `onlineExtracts_rom_sealed`,
`soundness_rom_sealed`).
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm
open scoped ENNReal NNReal BigOperators

variable {ι : Type} {t : SPTerm ι} {Mg : Merges t} {k kN kS L e : ℕ} {n : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (n j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] [∀ j i, Nonempty ((P j).Challenge i)] {X : Type}

section

variable (M : SPBCS Mg P X k kN kS L e) (z : t.Leaf) {V : X → FullTr P t → Bool}

/-- **The sealed verifier in the QROM** with `kq` queries: the queries of `toQVerifier` on the
unsealed claim, accepted when an oracle with these answers at them makes the sealed verifier
(`AcceptsSealed`) accept. -/
def toQVerifierSealed (Qs : ∀ x, M.IOPQueries V x) (kq : ℕ) :
    NARG.QROM.Verifier (queryBits k kN kS L) k e (Claim X M.SealedProof) X :=
  (M.toQVerifier Qs kq).strengthen M.unsealClaim fun c a =>
    ∃ h : Bits (queryBits k kN kS L) → Out k e,
      (∀ i, h ((M.toQVerifier Qs kq).expansion.queriesOn (M.unsealClaim c) a i) = a i) ∧
        M.AcceptsSealed z (h ∘ Query.toBits) c.stmt c.proof (Qs c.stmt)

theorem acceptsOn_toQVerifierSealed (Qs : ∀ x, M.IOPQueries V x) (kq : ℕ)
    (c : Claim X M.SealedProof) (a : Fin (M.toQVerifier Qs kq).kq → Out k e) :
    (M.toQVerifierSealed z Qs kq).AcceptsOn c a → (M.toQVerifier Qs kq).AcceptsOn
      (M.unsealClaim c) a :=
  fun ⟨h, hag, hv⟩ => ⟨h, hag, hv.accepts⟩

/-- **The sealed verifier at its query budget** under format bounds `NQ`, `N`
(`toQVerifierSealed` at `kqOf Mg n NQ N`). -/
def qVerifierSealed (Qs : ∀ x, M.IOPQueries V x) (NQ N : ℕ) :
    NARG.QROM.Verifier (queryBits k kN kS L) k e (Claim X M.SealedProof) X :=
  M.toQVerifierSealed z Qs (kqOf Mg n NQ N)

/-- **The seal depends on the oracle only at the verifier's queries.** -/
theorem sealOf_eq_of_eqOn_queries (hz : 0 < n z.label) {x' : X} {π : M.NIProof}
    {Q : M.IOPQueries V x'} {h h' : Query k kN kS L → Out k e}
    (hh : ∀ q ∈ M.queries x' π h Q, h' q = h q) : M.sealOf z h' x' π = M.sealOf z h x' π := by
  rw [← run_sealProg, ← run_sealProg]
  refine (GordieHowe.OracleProg.run_congr _ fun q hq => (hh q ?_).symm).symm
  have hf : ((M.roundsProg x' π).run h).finals = M.finals h (M.ssOf x' π) π.writes :=
    funext fun s => M.agrees_roundsProg x' π h (.sink s)
  simp only [sealProg, GordieHowe.OracleProg.trace_bind, GordieHowe.OracleProg.trace_query,
    GordieHowe.OracleProg.trace_pure, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false, M.chains_roundsProg, hf] at hq
  rw [queries_eq]
  refine List.mem_append_left _ ?_
  rcases hq with hq | rfl
  · exact hq
  · exact (M.mem_roundsProg_input x' π h z 0 hz).1

/-- **The sealed verifier in the QROM accepts exactly the claims the sealed verifier accepts**
under the oracle read through `Query.toBits`, for a query budget `kq` of every accepting run
(`hkq`) and a seal leaf with a round (`hz`). -/
theorem accepted_toQVerifierSealed_iff (hz : 0 < n z.label) {Qs : ∀ x, M.IOPQueries V x}
    {kq : ℕ} (hkq : M.QueriesAtMost Qs kq) {h : Bits (queryBits k kN kS L) → Out k e}
    {c : Claim X M.SealedProof} :
    (M.toQVerifierSealed z Qs kq).Accepted h c ↔
      M.AcceptsSealed z (h ∘ Query.toBits) c.stmt c.proof (Qs c.stmt) := by
  change (NARG.Verifier.ofOracle kq
      (((M.expansion Qs).map Query.toBits).comap M.unsealClaim)
      (fun h c => M.AcceptsSealed z (h ∘ Query.toBits) c.stmt c.proof (Qs c.stmt))
      Claim.stmt).Accepted h c ↔ _
  refine NARG.Verifier.ofOracle_accepted_iff fun h₀ h' c' hag hv => ?_
  have hag' : ∀ q ∈ M.queries c'.stmt c'.proof.proof (h' ∘ Query.toBits) (Qs c'.stmt),
      (h₀ ∘ Query.toBits) q = (h' ∘ Query.toBits) q := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    have hk := hkq _ _ _ hv.accepts
    have := hag ⟨j, hj.trans_le hk⟩
    rw [QROM.Expansion.queries_comap, QROM.Expansion.queries_map, queries_expansion] at this
    dsimp only [unsealClaim] at this
    rw [List.getElem?_eq_getElem hj, Option.getD_some] at this
    exact this.symm
  refine ⟨accepts_of_eqOn_queries hag' hv.accepts, ?_⟩
  rw [hv.2]
  exact (sealOf_eq_of_eqOn_queries M z hz hag').symm

/-- **The sealed verifier's acceptance is decidable** for a query budget `kq` of every accepting
run (`hkq`) and a seal leaf with a round (`hz`): by `accepted_toQVerifierSealed_iff`, from the
decision of the sealed verifier (`AcceptsSealed`: the verifier's acceptance and the seal's
equality). -/
def decAcceptedQSealed (hz : 0 < n z.label) {Qs : ∀ x, M.IOPQueries V x} {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) (h : Bits (queryBits k kN kS L) → Out k e) :
    DecidablePred ((M.toQVerifierSealed z Qs kq).Accepted h) :=
  fun c =>
    haveI : Decidable (M.AcceptsSealed z (h ∘ Query.toBits) c.stmt c.proof (Qs c.stmt)) :=
      inferInstanceAs (Decidable (_ ∧ _))
    decidable_of_iff _ (M.accepted_toQVerifierSealed_iff z hz hkq).symm

/-- **The sealed verifier in the QROM accepts what the sealed verifier accepts under the
oracle**, at every query budget `kq`. -/
theorem accepted_toQVerifierSealed_of (Qs : ∀ x, M.IOPQueries V x) (kq : ℕ)
    {h : Bits (queryBits k kN kS L) → Out k e} {c : Claim X M.SealedProof}
    (hv : M.AcceptsSealed z (h ∘ Query.toBits) c.stmt c.proof (Qs c.stmt)) :
    (M.toQVerifierSealed z Qs kq).Accepted h c := by
  change (NARG.Verifier.ofOracle kq
      (((M.expansion Qs).map Query.toBits).comap M.unsealClaim)
      (fun h c => M.AcceptsSealed z (h ∘ Query.toBits) c.stmt c.proof (Qs c.stmt))
      Claim.stmt).Accepted h c
  exact NARG.Verifier.ofOracle_accepted_of hv

/-- **The sealed verifier at its query budget accepts exactly the claims the sealed verifier
accepts** under the oracle read through `Query.toBits`, for format bounds `NQ`, `N` (`hb`) and a
seal leaf with a round (`hz`). -/
theorem accepted_qVerifierSealed_iff (hz : 0 < n z.label) {Qs : ∀ x, M.IOPQueries V x}
    {NQ N : ℕ} (hb : M.FormatBounds Qs NQ N) {h : Bits (queryBits k kN kS L) → Out k e}
    {c : Claim X M.SealedProof} :
    (M.qVerifierSealed z Qs NQ N).Accepted h c ↔
      M.AcceptsSealed z (h ∘ Query.toBits) c.stmt c.proof (Qs c.stmt) :=
  M.accepted_toQVerifierSealed_iff z hz hb.queriesAtMost

/-- **The sealed verifier in the ROM** with `kq` queries: the sealed expansion (`expansionSealed`,
the verifier's queries on the unsealed claim padded with a Merkle-node query), accepted when an
oracle with these answers at them makes the sealed verifier (`AcceptsSealed`) accept
(`NARG.Verifier.ofOracle`). -/
def toRVerifierSealed (Qs : ∀ x, M.IOPQueries V x) (kq : ℕ) :
    NARG.ROM.Verifier (Query k kN kS L) (Out k e) (Claim X M.SealedProof) X :=
  NARG.Verifier.ofOracle kq (M.expansionSealed Qs (.node 0 0))
    (fun h c => M.AcceptsSealed z h c.stmt c.proof (Qs c.stmt)) Claim.stmt

/-- **The sealed verifier in the ROM accepts exactly the claims the sealed verifier accepts**,
for a query budget `kq` of every accepting run (`hkq`) and a seal leaf with a round (`hz`). -/
theorem accepted_toRVerifierSealed_iff (hz : 0 < n z.label) {Qs : ∀ x, M.IOPQueries V x}
    {kq : ℕ} (hkq : M.QueriesAtMost Qs kq) {h : Query k kN kS L → Out k e}
    {c : Claim X M.SealedProof} :
    (M.toRVerifierSealed z Qs kq).Accepted h c ↔
      M.AcceptsSealed z h c.stmt c.proof (Qs c.stmt) := by
  refine NARG.Verifier.ofOracle_accepted_iff fun h₀ h' c' hag hv => ?_
  have hag' : ∀ q ∈ M.queries c'.stmt c'.proof.proof h' (Qs c'.stmt), h₀ q = h' q := fun q hq => by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    have := hag ⟨j, hj.trans_le (hkq _ _ _ hv.accepts)⟩
    rw [queries_expansionSealed, List.getElem?_eq_getElem hj, Option.getD_some] at this
    exact this.symm
  refine ⟨accepts_of_eqOn_queries hag' hv.accepts, ?_⟩
  rw [hv.2]
  exact (sealOf_eq_of_eqOn_queries M z hz hag').symm

/-- **The sealed verifier in the ROM accepts what the sealed verifier accepts under the
oracle**, at every query budget `kq` (`NARG.Verifier.ofOracle_accepted_of`). -/
theorem accepted_toRVerifierSealed_of (Qs : ∀ x, M.IOPQueries V x) (kq : ℕ)
    {h : Query k kN kS L → Out k e} {c : Claim X M.SealedProof}
    (hv : M.AcceptsSealed z h c.stmt c.proof (Qs c.stmt)) :
    (M.toRVerifierSealed z Qs kq).Accepted h c :=
  NARG.Verifier.ofOracle_accepted_of hv

/-- **The sealed verifier at its query budget, classically** under format bounds `NQ`, `N`
(`toRVerifierSealed` at `kqOf Mg n NQ N`). -/
def rVerifierSealed (Qs : ∀ x, M.IOPQueries V x) (NQ N : ℕ) :
    NARG.ROM.Verifier (Query k kN kS L) (Out k e) (Claim X M.SealedProof) X :=
  M.toRVerifierSealed z Qs (kqOf Mg n NQ N)

end

variable {M : SPBCS Mg P X k kN kS L e} {z : t.Leaf} {V : X → FullTr P t → Bool} {Wit : Type}
  {rel : Set (X × Wit)} {E : CausalExtractor P t X Wit} {St : CausalStateFn P t X}
  {ε : ChIdx P t → ℝ≥0}

/-- **The knowledge bound of the sealed verifier** with a query budget `kq` of its accepting runs
(`hkq`): the spBCS knowledge bound at the unsealed claims (`KnowledgeBound.strengthen`). -/
noncomputable def knowledgeBoundSealed [DecidableEq X] (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    {Qs : ∀ x, M.IOPQueries V x} {kq : ℕ} (hkq : M.QueriesAtMost Qs kq) :
    (M.toQVerifierSealed z Qs kq).KnowledgeBound rel (M.dbExtractBits E) (M.dbBound ε) :=
  (M.knowledgeBound rel E St hrbr Qs kq hkq).strengthen M.unsealClaim _
    (M.acceptsOn_toQVerifierSealed z Qs kq)

/-- **Online extractability of the sealed spBCS verifier in the QROM** with a query budget `kq`
of its accepting runs (`hkq`), at the error of `onlineExtracts_toQVerifier`. -/
theorem onlineExtracts_toQVerifierSealed [DecidableEq X]
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) {Qs : ∀ x, M.IOPQueries V x} {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Z : Type} {t : ℕ}
    (𝒢 : NARG.QROM.Adversary (queryBits k kN kS L) k e (Claim X M.SealedProof × Z) t) :
    𝒢.OnlineExtracts (M.toQVerifierSealed z Qs kq) NARG.QROM.compressedSim rel
      (NARG.QROM.compressedExt (M.dbExtractBits E)) 0
      (knowledgeError k e kq (t + kq) M.senc.digestsPerInput Mg.nJ (maxError ε)) :=
  QROM.onlineExtracts _ (knowledgeBoundSealed hrbr hkq) 𝒢

/-- **Soundness of the sealed spBCS verifier in the QROM** with a query budget `kq` (`hkq`), at
the error of `onlineExtracts_toQVerifierSealed`. -/
theorem soundness_toQVerifierSealed [DecidableEq X] (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    {Qs : ∀ x, M.IOPQueries V x} {kq : ℕ} (hkq : M.QueriesAtMost Qs kq) {t : ℕ}
    (𝒜 : NARG.QROM.Adversary (queryBits k kN kS L) k e (Claim X M.SealedProof) t) :
    𝒜.acceptsFalse (M.toQVerifierSealed z Qs kq) rel ≤
      knowledgeError k e kq (t + kq) M.senc.digestsPerInput Mg.nJ (maxError ε) :=
  QROM.soundness _ (knowledgeBoundSealed hrbr hkq) 𝒜

/-- **Online extractability of the sealed spBCS argument in the QROM** at the query budget of the
format bounds (`onlineExtracts_toQVerifierSealed` at `kqOf Mg n NQ N`). -/
theorem onlineExtracts_qrom_sealed [DecidableEq X] (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    {Qs : ∀ x, M.IOPQueries V x} {NQ N : ℕ} (hb : M.FormatBounds Qs NQ N) {Z : Type} {t : ℕ}
    (𝒢 : NARG.QROM.Adversary (queryBits k kN kS L) k e (Claim X M.SealedProof × Z) t) :
    𝒢.OnlineExtracts (M.qVerifierSealed z Qs NQ N) NARG.QROM.compressedSim rel
      (NARG.QROM.compressedExt (M.dbExtractBits E)) 0
      (knowledgeError k e (kqOf Mg n NQ N) (t + kqOf Mg n NQ N) M.senc.digestsPerInput Mg.nJ
        (maxError ε)) :=
  onlineExtracts_toQVerifierSealed hrbr hb.queriesAtMost 𝒢

/-- **Soundness of the sealed spBCS argument in the QROM** at the query budget of the format
bounds (`soundness_toQVerifierSealed` at `kqOf Mg n NQ N`). -/
theorem soundness_qrom_sealed [DecidableEq X] (hrbr : CausalRBRKnowledgeSound rel V E St ε)
    {Qs : ∀ x, M.IOPQueries V x} {NQ N : ℕ} (hb : M.FormatBounds Qs NQ N) {t : ℕ}
    (𝒜 : NARG.QROM.Adversary (queryBits k kN kS L) k e (Claim X M.SealedProof) t) :
    𝒜.acceptsFalse (M.qVerifierSealed z Qs NQ N) rel ≤
      knowledgeError k e (kqOf Mg n NQ N) (t + kqOf Mg n NQ N) M.senc.digestsPerInput Mg.nJ
        (maxError ε) :=
  soundness_toQVerifierSealed hrbr hb.queriesAtMost 𝒜

/-- **The state clause of the sealed spBCS argument in the QROM**: at every query budget, every
auxiliary input and every value of the output and the verdict, the state of the adversary's
register after measuring only its output in the extraction run is its state in the model's run. -/
theorem state_clause_qrom_sealed {Qs : ∀ x, M.IOPQueries V x} {kq : ℕ} {Z : Type} {t : ℕ}
    (𝒢 : NARG.QROM.Adversary (queryBits k kN kS L) k e (Claim X M.SealedProof × Z) t)
    (a : 𝒢.Aux) (vo : NARG.VerifiedOutput (Claim X M.SealedProof × Z)) :
    (M.toQVerifierSealed z Qs kq).extractionOutputState Prod.fst NARG.QROM.compressedSim
        (𝒢.run a) (𝒢.run a).defaultOut vo =
      (M.toQVerifierSealed z Qs kq).realOutputState Prod.fst (𝒢.modelRun a) vo :=
  (QROM.extractionOutputState_eq _ Prod.fst (𝒢.run a) _ vo).trans
    (𝒢.realOutputState_eq_model _ a vo)

/-- **The joint knowledge bound of the sealed verifier in the ROM** at a seal leaf `z` (`hz`), with
a query budget `kq` of its accepting runs (`hkq`): the sealed knowledge bound
(`knowledge_of_causalRBR_rom_joint_sealed`) at the database extractor `dbExtract`, with error
`knowledgeErrorROMSealed k (b - kq) kq T (maxError ε)` at `b` queries in all, `T` the number of
Merkle trees. -/
theorem jointBound_sealed [DecidableEq X] (hz : SealLeaf Mg P z)
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) {Qs : ∀ x, M.IOPQueries V x} {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) :
    (M.toRVerifierSealed z Qs kq).JointBound rel (M.dbExtract E)
      fun b => knowledgeErrorROMSealed k (b - kq) kq (Fintype.card M.TreeSig) (maxError ε) :=
  fun 𝒜 =>
  (QROM.probUniform_mono fun _ hh =>
    ⟨(M.accepted_toRVerifierSealed_iff z hz.pos hkq).1 hh.1, hh.2⟩).trans
    ((M.knowledge_of_causalRBR_rom_joint_sealed rel E St hz Qs hrbr (le_maxError ε) hkq 𝒜).trans_eq
      (by simp only [show (M.toRVerifierSealed z Qs kq).kq = kq from rfl, Nat.add_sub_cancel]))

/-- **Online extractability of the sealed spBCS verifier in the ROM** at a seal leaf `z` (`hz`),
with a query budget `kq` (`hkq`), at
`knowledgeErrorROMSealed k t kq T (maxError ε)`, `T` the number of Merkle trees. -/
theorem onlineExtracts_toRVerifierSealed [DecidableEq X] (hz : SealLeaf Mg P z)
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) {Qs : ∀ x, M.IOPQueries V x} {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Z : Type} {t : ℕ}
    (𝒢 : NARG.ROM.Adversary (Query k kN kS L) (Out k e) (Claim X M.SealedProof × Z) t) :
    𝒢.OnlineExtracts (M.toRVerifierSealed z Qs kq) NARG.ROM.OracleSampler.lazy.law rel
      (M.dbExtract E) 0
      (knowledgeErrorROMSealed k t kq (Fintype.card M.TreeSig) (maxError ε)) := by
  have := ROM.onlineExtracts (V := M.toRVerifierSealed z Qs kq) (rel := rel) (ext := M.dbExtract E)
    (β := fun b => knowledgeErrorROMSealed k (b - kq) kq (Fintype.card M.TreeSig) (maxError ε))
    (jointBound_sealed hz hrbr hkq) 𝒢
  simpa only [show (M.toRVerifierSealed z Qs kq).kq = kq from rfl, Nat.add_sub_cancel] using this

/-- **Soundness of the sealed spBCS verifier in the ROM** at a seal leaf `z` (`hz`), with a query
budget `kq` (`hkq`), at the error of `onlineExtracts_toRVerifierSealed`. -/
theorem soundness_toRVerifierSealed [DecidableEq X] (hz : SealLeaf Mg P z)
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) {Qs : ∀ x, M.IOPQueries V x} {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {t : ℕ}
    (𝒜 : NARG.ROM.Adversary (Query k kN kS L) (Out k e) (Claim X M.SealedProof) t) :
    𝒜.acceptsFalse (M.toRVerifierSealed z Qs kq) rel ≤
      knowledgeErrorROMSealed k t kq (Fintype.card M.TreeSig) (maxError ε) := by
  have := ROM.soundness (V := M.toRVerifierSealed z Qs kq) (ext := M.dbExtract E)
    (β := fun b => knowledgeErrorROMSealed k (b - kq) kq (Fintype.card M.TreeSig) (maxError ε))
    (jointBound_sealed hz hrbr hkq) 𝒜
  simpa only [show (M.toRVerifierSealed z Qs kq).kq = kq from rfl, Nat.add_sub_cancel] using this

/-- **Online extractability of the sealed spBCS argument in the ROM** at the query budget of the
format bounds (`onlineExtracts_toRVerifierSealed` at `kqOf Mg n NQ N`). -/
theorem onlineExtracts_rom_sealed [DecidableEq X] (hz : SealLeaf Mg P z)
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) {Qs : ∀ x, M.IOPQueries V x} {NQ N : ℕ}
    (hb : M.FormatBounds Qs NQ N) {Z : Type} {t : ℕ}
    (𝒢 : NARG.ROM.Adversary (Query k kN kS L) (Out k e) (Claim X M.SealedProof × Z) t) :
    𝒢.OnlineExtracts (M.rVerifierSealed z Qs NQ N) NARG.ROM.OracleSampler.lazy.law rel
      (M.dbExtract E) 0
      (knowledgeErrorROMSealed k t (kqOf Mg n NQ N) (Fintype.card M.TreeSig) (maxError ε)) :=
  onlineExtracts_toRVerifierSealed hz hrbr hb.queriesAtMost 𝒢

/-- **Soundness of the sealed spBCS argument in the ROM** at the query budget of the format
bounds (`soundness_toRVerifierSealed` at `kqOf Mg n NQ N`). -/
theorem soundness_rom_sealed [DecidableEq X] (hz : SealLeaf Mg P z)
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) {Qs : ∀ x, M.IOPQueries V x} {NQ N : ℕ}
    (hb : M.FormatBounds Qs NQ N) {t : ℕ}
    (𝒜 : NARG.ROM.Adversary (Query k kN kS L) (Out k e) (Claim X M.SealedProof) t) :
    𝒜.acceptsFalse (M.rVerifierSealed z Qs NQ N) rel ≤
      knowledgeErrorROMSealed k t (kqOf Mg n NQ N) (Fintype.card M.TreeSig) (maxError ε) :=
  soundness_toRVerifierSealed hz hrbr hb.queriesAtMost 𝒜

/-- **Online extractability of the sealed spBCS verifier in the QROM at the slot constant**
(`onlineExtracts_toQVerifier_slot` at the sealed verifier): at
`knowledgeError k e kq (t + kq) T 0 (maxError ε)`, `T` the Merkle trees. -/
theorem onlineExtracts_toQVerifierSealed_slot [DecidableEq X]
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) {Qs : ∀ x, M.IOPQueries V x} {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {Z : Type} {t : ℕ}
    (𝒢 : NARG.QROM.Adversary (queryBits k kN kS L) k e (Claim X M.SealedProof × Z) t) :
    𝒢.OnlineExtracts (M.toQVerifierSealed z Qs kq) NARG.QROM.compressedSim rel
      (NARG.QROM.compressedExt (M.dbExtractBits E)) 0
      (knowledgeError k e kq (t + kq) (Fintype.card M.TreeSig) 0 (maxError ε)) :=
  QROM.onlineExtracts _ ((M.knowledgeBoundSlot rel E St hrbr Qs kq hkq).strengthen M.unsealClaim _
    (M.acceptsOn_toQVerifierSealed z Qs kq)) 𝒢

/-- **Soundness of the sealed spBCS verifier in the QROM at the slot constant**, at the error
of `onlineExtracts_toQVerifierSealed_slot`. -/
theorem soundness_toQVerifierSealed_slot [DecidableEq X]
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) {Qs : ∀ x, M.IOPQueries V x} {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {t : ℕ}
    (𝒜 : NARG.QROM.Adversary (queryBits k kN kS L) k e (Claim X M.SealedProof) t) :
    𝒜.acceptsFalse (M.toQVerifierSealed z Qs kq) rel ≤
      knowledgeError k e kq (t + kq) (Fintype.card M.TreeSig) 0 (maxError ε) :=
  QROM.soundness _ ((M.knowledgeBoundSlot rel E St hrbr Qs kq hkq).strengthen M.unsealClaim _
    (M.acceptsOn_toQVerifierSealed z Qs kq)) 𝒜

end GordieHowe.SPBCS
