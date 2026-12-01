-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.Transcript.SealedSetting
public import GordieHowe.ProofSystem.Program.Transcript.MergeGuarantees
public import GordieHowe.SPBCS.SealedQROMSE
public import GordieHowe.SPBCS.SealedQuery
public import GordieHowe.SPBCS.SealedWI
public import GordieHowe.SPBCS.SealedComplete

@[expose] public section

/-!
# The guarantees of the sealed argument of a configuration with forked domains

The sealed argument-level theorems (`GordieHowe/SPBCS/Sealed*.lean`) at the sealed setting of the
transcript data (`ProofSystemTranscript.sealedSetting`), its view encoder
(`ProofSystemTranscript.sealedViewEncoder`), the seal leaf of the sealed composite
(`RealizedProgram.ProofSystem.IOP.sealLeaf`, a seal leaf by `sealLeaf_sealLeaf`) and the sealed
statements of the composite (`Sound.causal_rbr_sealed`, `hvzk_sealed`), stated through the named
objects of the sealed setting (`sealedVerifierQ`, `sealedVerifierROM`, `sealedProofFormat`,
`sealedQueryBudget`, `sealedProver`, `sealedSimulatorProg`, `sealedSimulatorQROM`,
`sealedSimProgQueries`), the counterparts of the objects the guarantees
of the composite's setting are stated through
(`GordieHowe/ProofSystem/Program/Transcript/MergeGuarantees.lean`):

* the figure inputs: the query figure of the sealed verifier (`kqOf_sealed`: `2 (rounds + 1)`
  chain queries, one final query per site, `m + Σ_d nb d`, and the openings), the digests per
  chain input (`digestsPerInput_sealed`: `(rounds + 1) · m`, against `rounds · m` at the
  composite's setting, `digests`), the trees (`card_treeSig_sealed`: `m`, as `card_treeSig_eq`) and
  the positions (`card_pos_sealed`: `Σ_d nLeaves d`, as `card_pos`);
* knowledge soundness in the ROM, joint form with the seal-leaf property
  (`sealedKnowledgeROM_joint`) and its form on the unsealed log
  (`sealedKnowledgeROM_unsealedLog`); the acceptance of the sealed verifier
  (`accepted_sealedVerifierQ_iff`, `accepted_sealedVerifierROM_iff`); online extractability and
  soundness in the QROM and the ROM (`sealedKnowledge`, `sealedSoundness`, `sealedKnowledgeROM`,
  `sealedSoundnessROM`), at the slot constant (`sealedKnowledge_slot`, `sealedSoundness_slot`)
  and by entry class (`sealedKnowledgeROM_typed`, `sealedSoundnessROM_typed`), at a query
  budget `kq` of the sealed verifier, a budget from the figure inputs by `sealedQueryBudget_of_le`;
* everlasting zero knowledge in the QROM and the ROM and the classical zero-knowledge forms, and
  witness indistinguishability, at the honest prover's completeness error taken as a constant
  `errc` (`Hc.app.ErrorBound fun _ => errc`), as the guarantees of the composite's setting take it
  (`ProofSystemTranscript.guarantees`): `hvzk_sealed` at the constant error is
  `CausalHVZK … errc`;
* completeness at every value of the honest coins (`sealedCompleteness`) and against adversaries
  choosing the statement in the ROM and the QROM (`sealedCompleteROM`, `sealedCompleteQROM`), at
  the overrun of the setting (`overrun_sealed`) and the key collisions of the rounds and the seal
  round (`keyCollisionBound_sealed`);
* simulation-sound extractability (fresh, query-free, Unruh's, with the simulated oracle) and weak
  online simulation extractability in the QROM, and simulation-sound extractability in the ROM, at
  the sealed simulator programs.

Several corollaries are proved by `have` then `exact`: the argument-level theorem is elaborated
once at its hypotheses, without the stated type, and its type is then checked against the stated
one.
-/

namespace GordieHowe.SPBCS

open IOP IOP.ProtocolSpec IOP.SPTerm SPBCS GordieHowe.QROM RealizedProgram.ProofSystem
open RealizedProgram.ProofSystem.IOP (sealedHonest sealedSimulator hvzk_sealed)
open scoped NNReal ENNReal

variable {Stmt W : Type} {rel : Set (Stmt × W)}

namespace ProofSystemTranscript

variable {C : RealizedProgram.ProofSystem.IOP Stmt W rel} {T : ProofSystemTranscript C} {kS : ℕ}
  {hb : T.MergeBounds kS}

/-! ### The figure inputs -/

/-- **The query figure of the sealed verifier**: two queries per round of the composite and one
for the seal leaf's round, one final query per site (one per domain and one per branch), and the
openings. -/
theorem kqOf_sealed (NQ N : ℕ) :
    kqOf C.sealedMerges (sealRounds C.rounds) NQ N =
      2 * (C.term.size C.rounds + 1) + (C.m + ∑ d, C.shape.nb d) +
        NQ * (1 + Nat.log 2 (2 * N)) := by
  rw [kqOf, C.size_sealedTerm, C.card_site_sealed]

/-- **The digests per chain input of the sealed setting**: `m` per round of the sealed composite,
one round more than the composite's (`digestsPerInput_eq`; the composite's setting's is `digests`,
`rounds · m`). -/
theorem digestsPerInput_sealed :
    (T.sealedSetting kS hb).model.senc.digestsPerInput = (C.term.size C.rounds + 1) * C.m := by
  rw [Setting.digestsPerInput_eq, ← SPTerm.size_eq_sum (n := sealRounds C.rounds),
    C.size_sealedTerm]
  rfl

/-- **The sealed setting has `C.m` Merkle trees**, the composite's: the seal message has no tree
(`card_treeSig_eq`). -/
theorem card_treeSig_sealed : Fintype.card (T.sealedSetting kS hb).model.TreeSig = C.m := by
  have h0 : Fintype.card (TreeIdx (sealP C.P (.inr ()))
      ((T.sealedSetting kS hb).model.comp (.inr ())).nTrees) = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun x => x.tree.elim0⟩
  rw [Fintype.card_sigma, sum_label_sealTerm C.term fun j => Fintype.card
    (TreeIdx (sealP C.P j) ((T.sealedSetting kS hb).model.comp j).nTrees)]
  rw [h0, add_zero, ← card_treeSig_eq T kS hb, Fintype.card_sigma]
  rfl

/-- **The positions of the sealed setting** are the composite's, the leaves of the domains'
trees: the seal message has no tree (`card_pos`). -/
theorem card_pos_sealed :
    Fintype.card (T.sealedSetting kS hb).model.Pos = ∑ d, (C.oracle d).nLeaves := by
  have h0 : Fintype.card (Position (sealP C.P (.inr ()))
      ((T.sealedSetting kS hb).model.comp (.inr ())).nTrees
      ((T.sealedSetting kS hb).model.comp (.inr ())).nLeaves) = 0 :=
    Fintype.card_eq_zero_iff.2 ⟨fun a => a.tree.elim0⟩
  rw [Fintype.card_congr (SPBCS.Pos.equivSigma _), Fintype.card_sigma,
    sum_label_sealTerm C.term fun j => Fintype.card
      (Position (sealP C.P j) ((T.sealedSetting kS hb).model.comp j).nTrees
        ((T.sealedSetting kS hb).model.comp j).nLeaves)]
  rw [h0, add_zero, ← card_pos hb, Fintype.card_congr (SPBCS.Pos.equivSigma _),
    Fintype.card_sigma]
  rfl

/-- **The sealed setting's verifier queries at most `kqOf_sealed`** on every accepting run, for
openings of at most `NQ` positions of the composite and trees of at most `N` leaves. -/
theorem sealedQueriesAtMost {N NQ : ℕ} (hN : ∀ d, (C.oracle d).nLeaves ≤ N)
    (hq : ∀ ch, (C.queryList ch).length ≤ NQ) :
    T.sealedQueryBudget kS hb (kqOf C.sealedMerges (sealRounds C.rounds) NQ N) :=
  (sealedFormatBounds hN hq).queriesAtMost

/-- **A query budget of the sealed setting's verifier from the figure inputs**: every `kq` at
least the sealed query figure `2 (rounds + 1) + (m + Σ_d nb d) + NQ (1 + log₂ 2N)`
(`kqOf_sealed`), for openings of at most `NQ` positions and trees of at most `N` leaves. -/
theorem sealedQueryBudget_of_le {N NQ kq : ℕ} (hN : ∀ d, (C.oracle d).nLeaves ≤ N)
    (hq : ∀ ch, (C.queryList ch).length ≤ NQ)
    (hk : 2 * (C.term.size C.rounds + 1) + (C.m + ∑ d, C.shape.nb d) +
      NQ * (1 + Nat.log 2 (2 * N)) ≤ kq) :
    T.sealedQueryBudget kS hb kq := fun x h π hv =>
  (sealedQueriesAtMost (T := T) hN hq x h π hv).trans ((kqOf_sealed NQ N).trans_le hk)

/-! ### The acceptance of the sealed verifier -/

/-- **The sealed verifier of the sealed setting in the QROM accepts exactly the claims the sealed
verifier accepts** under the oracle read through `Query.toBits`, for a query budget `kq` of the
sealed setting's verifier (`hkq`; `accepted_toQVerifierSealed_iff` at the seal leaf, whose round
is `sealRounds_sealLeaf_pos`). -/
theorem accepted_sealedVerifierQ_iff {kq : ℕ} (hkq : T.sealedQueryBudget kS hb kq)
    {h : Bits (queryBits (T.sealedSetting kS hb).k (T.sealedSetting kS hb).kN
      (T.sealedSetting kS hb).kS (T.sealedSetting kS hb).L) →
        Out (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e}
    {c : Claim Stmt (T.sealedSetting kS hb).model.SealedProof} :
    (T.sealedVerifierQ kS hb kq).Accepted h c ↔
      (T.sealedSetting kS hb).model.AcceptsSealed C.sealLeaf (h ∘ Query.toBits) c.stmt c.proof
        ((T.sealedSetting kS hb).queries c.stmt) :=
  (T.sealedSetting kS hb).model.accepted_toQVerifierSealed_iff C.sealLeaf
    C.sealRounds_sealLeaf_pos hkq

/-- **The sealed verifier of the sealed setting in the ROM accepts exactly the claims the sealed
verifier accepts**, for a query budget `kq` (`hkq`; `accepted_toRVerifierSealed_iff`). -/
theorem accepted_sealedVerifierROM_iff {kq : ℕ} (hkq : T.sealedQueryBudget kS hb kq)
    {h : Query (T.sealedSetting kS hb).k (T.sealedSetting kS hb).kN (T.sealedSetting kS hb).kS
      (T.sealedSetting kS hb).L → Out (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e}
    {c : Claim Stmt (T.sealedSetting kS hb).model.SealedProof} :
    (T.sealedVerifierROM kS hb kq).Accepted h c ↔
      (T.sealedSetting kS hb).model.AcceptsSealed C.sealLeaf h c.stmt c.proof
        ((T.sealedSetting kS hb).queries c.stmt) :=
  (T.sealedSetting kS hb).model.accepted_toRVerifierSealed_iff C.sealLeaf
    C.sealRounds_sealLeaf_pos hkq

/-! ### Knowledge soundness -/

section Knowledge

variable [Inhabited W] [DecidableEq Stmt] (Sd : C.Sound) {W' : Type} {rel' : Set (Stmt × W')}
  {g : Stmt → W → W'} (hg : ∀ x w, (x, w) ∈ rel → (x, g x w) ∈ rel')

include hg

/-- **Knowledge soundness of the sealed argument in the ROM, joint form**
(`knowledge_of_causalRBR_rom_joint_sealed` at the seal leaf of the sealed composite): an
algorithm's accepted sealed claim whose query log, followed by the padded sealed expansion, the
extractor fails on has probability at most `knowledgeErrorROMSealed`, for round errors at most
`κ`. Its coefficient reads the digests per chain input `(rounds + 1) · m`
(`digestsPerInput_sealed`) and the `m` trees (`card_treeSig_sealed`). -/
theorem sealedKnowledgeROM_joint {κ : ℝ≥0} (hκ : ∀ c, Sd.sealedError c ≤ κ) {kq : ℕ}
    (hkq : T.sealedQueryBudget kS hb kq) {tq : ℕ}
    (𝒜 : ROM.Alg (Query (T.sealedSetting kS hb).k (T.sealedSetting kS hb).kN
        (T.sealedSetting kS hb).kS (T.sealedSetting kS hb).L)
      (Out (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e)
      (Claim Stmt (T.sealedSetting kS hb).model.SealedProof) tq) :
    Pr[h ← (T.sealedSetting kS hb).Oracle :
        (T.sealedSetting kS hb).model.AcceptsSealed C.sealLeaf h (𝒜.output h).stmt
          (𝒜.output h).proof ((T.sealedSetting kS hb).queries (𝒜.output h).stmt) ∧
        (𝒜.append ((T.sealedSetting kS hb).model.expansionSealed (T.sealedSetting kS hb).queries)
          kq).log h (tq + kq) ∉
          (T.sealedSetting kS hb).model.extracts rel' (C.sealedExtractor.mapWit g)
            (𝒜.output h).stmt] ≤
      knowledgeErrorROMSealed (T.sealedSetting kS hb).k tq kq
        (Fintype.card (T.sealedSetting kS hb).model.TreeSig)
        (T.sealedSetting kS hb).model.senc.digestsPerInput C.sealedMerges.nJ κ :=
  (T.sealedSetting kS hb).model.knowledge_of_causalRBR_rom_joint_sealed rel'
    (C.sealedExtractor.mapWit g) _ C.sealLeaf_sealLeaf (T.sealedSetting kS hb).queries
        (Sd.causal_rbr_sealed.mapWit hg) hκ hkq 𝒜

/-- **Knowledge soundness of the sealed argument in the ROM, joint form on the unsealed log**
(`knowledge_of_causalRBR_rom_joint_typed_sealed` at the seal leaf of the sealed composite): the
extractor reads the unsealed log of the algorithm followed by the unsealed expansion. -/
theorem sealedKnowledgeROM_unsealedLog {κ : ℝ≥0} (hκ : ∀ c, Sd.sealedError c ≤ κ) {kq : ℕ}
    (hkq : T.sealedQueryBudget kS hb kq) {tq : ℕ}
    (𝒜 : ROM.Alg (Query (T.sealedSetting kS hb).k (T.sealedSetting kS hb).kN
        (T.sealedSetting kS hb).kS (T.sealedSetting kS hb).L)
      (Out (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e)
      (Claim Stmt (T.sealedSetting kS hb).model.SealedProof) tq) :
    Pr[h ← (T.sealedSetting kS hb).Oracle :
        (T.sealedSetting kS hb).model.AcceptsSealed C.sealLeaf h (𝒜.output h).stmt
          (𝒜.output h).proof ((T.sealedSetting kS hb).queries (𝒜.output h).stmt) ∧
        (((T.sealedSetting kS hb).model.unsealAlg 𝒜).append
          ((T.sealedSetting kS hb).model.expansion (T.sealedSetting kS hb).queries) kq).log h
            (tq + kq) ∉
          (T.sealedSetting kS hb).model.extracts rel' (C.sealedExtractor.mapWit g)
            (𝒜.output h).stmt] ≤
      knowledgeErrorROMTyped (T.sealedSetting kS hb).k tq kq
        (Fintype.card (T.sealedSetting kS hb).model.TreeSig) κ (∑ c, Sd.sealedError c) :=
  (T.sealedSetting kS hb).model.knowledge_of_causalRBR_rom_joint_typed_sealed rel'
    (C.sealedExtractor.mapWit g) _ (z := C.sealLeaf) (T.sealedSetting kS hb).queries
        (Sd.causal_rbr_sealed.mapWit hg) hκ hkq 𝒜

/-- **Online extractability of the sealed argument in the QROM with `kq` queries**
(`onlineExtracts_toQVerifierSealed` at the seal leaf), for a query budget `kq` of the sealed
setting's verifier (`hkq`; `sealedQueryBudget_of_le` from the figure inputs), at the digests per
chain input `(rounds + 1) · m` (`digestsPerInput_sealed`) and the largest sealed round error. -/
theorem sealedKnowledge {kq : ℕ} (hkq : T.sealedQueryBudget kS hb kq) {Zo : Type} {t : ℕ}
    (𝒢 : (T.sealedSetting kS hb).QROMAdversary
      (Claim Stmt (T.sealedSetting kS hb).model.SealedProof × Zo) t) :
    𝒢.OnlineExtracts (T.sealedVerifierQ kS hb kq) NARG.QROM.compressedSim rel'
      (NARG.QROM.compressedExt
        ((T.sealedSetting kS hb).model.dbExtractBits (C.sealedExtractor.mapWit g))) 0
      (knowledgeError (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e kq (t + kq)
        (T.sealedSetting kS hb).model.senc.digestsPerInput C.sealedMerges.nJ
        (maxError Sd.sealedError)) :=
  have h := onlineExtracts_toQVerifierSealed (z := C.sealLeaf)
    (Sd.causal_rbr_sealed.mapWit hg) hkq 𝒢
  h

omit [DecidableEq Stmt] in
open Classical in
/-- **Soundness of the sealed argument in the QROM with `kq` queries**
(`soundness_toQVerifierSealed`), at the error of `sealedKnowledge`. -/
theorem sealedSoundness {kq : ℕ} (hkq : T.sealedQueryBudget kS hb kq) {t : ℕ}
    (𝒜 : (T.sealedSetting kS hb).QROMAdversary
      (Claim Stmt (T.sealedSetting kS hb).model.SealedProof) t) :
    𝒜.acceptsFalse (T.sealedVerifierQ kS hb kq) rel' ≤
      knowledgeError (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e kq (t + kq)
        (T.sealedSetting kS hb).model.senc.digestsPerInput C.sealedMerges.nJ
        (maxError Sd.sealedError) :=
  have h := soundness_toQVerifierSealed (z := C.sealLeaf) (E := C.sealedExtractor.mapWit g)
    (Sd.causal_rbr_sealed.mapWit hg) hkq 𝒜
  h

/-- **Online extractability of the sealed argument in the ROM with `kq` queries**
(`onlineExtracts_toRVerifierSealed`), at the digests per chain input of
`sealedKnowledge`. -/
theorem sealedKnowledgeROM {kq : ℕ} (hkq : T.sealedQueryBudget kS hb kq) {Zo : Type}
    {t : ℕ} (𝒢 : (T.sealedSetting kS hb).ROMAdversary
      (Claim Stmt (T.sealedSetting kS hb).model.SealedProof × Zo) t) :
    𝒢.OnlineExtracts (T.sealedVerifierROM kS hb kq) NARG.ROM.OracleSampler.lazy.law rel'
      ((T.sealedSetting kS hb).model.dbExtract (C.sealedExtractor.mapWit g)) 0
      (knowledgeErrorROM (T.sealedSetting kS hb).k (t + kq)
        (T.sealedSetting kS hb).model.senc.digestsPerInput C.sealedMerges.nJ
        (maxError Sd.sealedError)) :=
  have h := onlineExtracts_toRVerifierSealed (z := C.sealLeaf)
    (Sd.causal_rbr_sealed.mapWit hg) hkq 𝒢
  h

omit [DecidableEq Stmt] in
open Classical in
/-- **Soundness of the sealed argument in the ROM with `kq` queries**
(`soundness_toRVerifierSealed`), at the error of `sealedKnowledgeROM`. -/
theorem sealedSoundnessROM {kq : ℕ} (hkq : T.sealedQueryBudget kS hb kq) {t : ℕ}
    (𝒜 : (T.sealedSetting kS hb).ROMAdversary
      (Claim Stmt (T.sealedSetting kS hb).model.SealedProof) t) :
    𝒜.acceptsFalse (T.sealedVerifierROM kS hb kq) rel' ≤
      knowledgeErrorROM (T.sealedSetting kS hb).k (t + kq)
        (T.sealedSetting kS hb).model.senc.digestsPerInput C.sealedMerges.nJ
        (maxError Sd.sealedError) :=
  have h := soundness_toRVerifierSealed (z := C.sealLeaf) (E := C.sealedExtractor.mapWit g)
    (Sd.causal_rbr_sealed.mapWit hg) hkq 𝒜
  h

open Classical in
/-- **Online extractability of the sealed argument in the QROM at the slot constant**
(`onlineExtracts_toQVerifierSealed_slot` at the seal leaf): as `sealedKnowledge`, at the
knowledge error with the collision coefficient `max 2 m + 1`, `m = C.m` the number of domains
(the sealed setting's Merkle trees, `card_treeSig_sealed`). -/
theorem sealedKnowledge_slot {kq : ℕ} (hkq : T.sealedQueryBudget kS hb kq) {Zo : Type} {t : ℕ}
    (𝒢 : (T.sealedSetting kS hb).QROMAdversary
      (Claim Stmt (T.sealedSetting kS hb).model.SealedProof × Zo) t) :
    𝒢.OnlineExtracts (T.sealedVerifierQ kS hb kq) NARG.QROM.compressedSim rel'
      (NARG.QROM.compressedExt
        ((T.sealedSetting kS hb).model.dbExtractBits (C.sealedExtractor.mapWit g))) 0
      (knowledgeError (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e kq (t + kq) C.m 0
        (maxError Sd.sealedError)) := by
  have h := onlineExtracts_toQVerifierSealed_slot (z := C.sealLeaf)
    (Sd.causal_rbr_sealed.mapWit hg) hkq 𝒢
  rwa [card_treeSig_sealed (T := T) (kS := kS) (hb := hb)] at h

omit [DecidableEq Stmt] in
open Classical in
/-- **Soundness of the sealed argument in the QROM at the slot constant**
(`soundness_toQVerifierSealed_slot`), at the error of `sealedKnowledge_slot`. -/
theorem sealedSoundness_slot {kq : ℕ} (hkq : T.sealedQueryBudget kS hb kq) {t : ℕ}
    (𝒜 : (T.sealedSetting kS hb).QROMAdversary
      (Claim Stmt (T.sealedSetting kS hb).model.SealedProof) t) :
    𝒜.acceptsFalse (T.sealedVerifierQ kS hb kq) rel' ≤
      knowledgeError (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e kq (t + kq) C.m 0
        (maxError Sd.sealedError) := by
  have h := soundness_toQVerifierSealed_slot (z := C.sealLeaf) (E := C.sealedExtractor.mapWit g)
    (Sd.causal_rbr_sealed.mapWit hg) hkq 𝒜
  rwa [card_treeSig_sealed (T := T) (kS := kS) (hb := hb)] at h

/-- **Online extractability of the sealed argument in the ROM, with the round errors and the
collisions charged by entry class** (`onlineExtracts_toRVerifierSealed_typed` at the seal leaf):
as `sealedKnowledgeROM`, at
`knowledgeErrorROMTyped k t kq m (maxError Sd.sealedError) (∑ c, Sd.sealedError c)`, `m = C.m`
(`card_treeSig_sealed`). -/
theorem sealedKnowledgeROM_typed {kq : ℕ} (hkq : T.sealedQueryBudget kS hb kq) {Zo : Type}
    {t : ℕ} (𝒢 : (T.sealedSetting kS hb).ROMAdversary
      (Claim Stmt (T.sealedSetting kS hb).model.SealedProof × Zo) t) :
    𝒢.OnlineExtracts (T.sealedVerifierROM kS hb kq) NARG.ROM.OracleSampler.lazy.law rel'
      ((T.sealedSetting kS hb).model.dbExtract (C.sealedExtractor.mapWit g)) 0
      (knowledgeErrorROMTyped (T.sealedSetting kS hb).k t kq C.m (maxError Sd.sealedError)
        (∑ c, Sd.sealedError c)) := by
  have h := onlineExtracts_toRVerifierSealed_typed (z := C.sealLeaf)
    (Sd.causal_rbr_sealed.mapWit hg) hkq 𝒢
  rwa [card_treeSig_sealed (T := T) (kS := kS) (hb := hb)] at h

omit [DecidableEq Stmt] in
open Classical in
/-- **Soundness of the sealed argument in the ROM, with the round errors and the collisions
charged by entry class** (`soundness_toRVerifierSealed_typed`), at the error of
`sealedKnowledgeROM_typed`. -/
theorem sealedSoundnessROM_typed {kq : ℕ} (hkq : T.sealedQueryBudget kS hb kq) {t : ℕ}
    (𝒜 : (T.sealedSetting kS hb).ROMAdversary
      (Claim Stmt (T.sealedSetting kS hb).model.SealedProof) t) :
    𝒜.acceptsFalse (T.sealedVerifierROM kS hb kq) rel' ≤
      knowledgeErrorROMTyped (T.sealedSetting kS hb).k t kq C.m (maxError Sd.sealedError)
        (∑ c, Sd.sealedError c) := by
  have h := soundness_toRVerifierSealed_typed (z := C.sealLeaf) (E := C.sealedExtractor.mapWit g)
    (Sd.causal_rbr_sealed.mapWit hg) hkq 𝒜
  rwa [card_treeSig_sealed (T := T) (kS := kS) (hb := hb)] at h

end Knowledge

/-! ### Zero knowledge and witness indistinguishability -/

section Privacy

variable {I' : Type} {relI : Set (Stmt × I')} {SD : C.SimData} (Hc : C.Honest SD I' relI)
  {errc : ℝ≥0} (hE : Hc.app.ErrorBound fun _ => errc) {pB : ℕ}
  (hf : T.sealedProofFormat kS hb pB)

include hE

/-- **Honest-verifier zero knowledge of the sealed composite at the constant error `errc`**: the
completeness events of the honest prover have together probability at most `errc` at every
statement (`Hc.app.ErrorBound fun _ => errc`), so `hvzk_sealed` holds at the constant error, as
the guarantees of the composite's setting read `hvzk_of_errorBound`
(`ProofSystemTranscript.guarantees`). -/
theorem sealedHVZK :
    CausalHVZK C.sealedViews relI (sealedHonest Hc) id (sealedSimulator SD) errc :=
  hvzk_sealed Hc hE

open Classical in
/-- **Everlasting zero knowledge of the sealed argument in the QROM**
(`everlastingZeroKnowledge_qrom_sealed`): the sealed honest prover against the sealed simulator,
at the error `zkError errc` of the unsealed argument, for the completeness error `errc` of the
honest prover (`sealedHVZK`). -/
theorem sealedEverlastingZeroKnowledge {X' W' : Type} [Fintype X'] [DecidableEq X'] [Fintype W']
    [DecidableEq W'] (fx : X' → Stmt) (fw : W' → I') :
    NARG.QROM.EverlastingZeroKnowledge (fun x w => (fx x, fw w) ∈ relI) queryEncoding
      ((T.sealedProver kS hb hf (sealedHonest Hc)).comap fx fw) (PMF.uniformOfFintype _)
      ((T.sealedSimulatorProg kS hb hf SD).comap fx)
      ((T.sealedSetting kS hb).model.zkError errc) := by
  have h := everlastingZeroKnowledge_qrom_sealed (Λ := (T.sealedSetting kS hb).layout)
      (VE := T.sealedViewEncoder kS hb) (hb := hf) (honest := sealedHonest Hc) (pub := id)
      (T := T.sealedPreimages kS hb) (z := C.sealLeaf) C.sealRounds_sealLeaf_pos fx fw
      (sealedHVZK Hc hE)
  exact h

open Classical in
/-- **Everlasting zero knowledge of the sealed argument in the ROM**
(`everlastingZeroKnowledge_rom_sealed`), at the error `zkErrorROM errc`. -/
theorem sealedEverlastingZeroKnowledgeROM :
    NARG.ROM.EverlastingZeroKnowledge (fun x w => (x, w) ∈ relI)
      (T.sealedProver kS hb hf (sealedHonest Hc)) (PMF.uniformOfFintype _)
      (T.sealedSimulatorProg kS hb hf SD) ((T.sealedSetting kS hb).model.zkErrorROM errc) := by
  have h := everlastingZeroKnowledge_rom_sealed (Λ := (T.sealedSetting kS hb).layout)
      (VE := T.sealedViewEncoder kS hb) (hb := hf) (honest := sealedHonest Hc) (pub := id)
      (T := T.sealedPreimages kS hb) (z := C.sealLeaf) C.sealRounds_sealLeaf_pos
      (sealedHVZK Hc hE)
  exact h

open Classical in
/-- **Zero knowledge of the sealed argument against query-counted classical adversaries**
(`zeroKnowledge_rom_sealed`), at the error `zkErrorROMQuery errc`. -/
theorem sealedZeroKnowledgeROM :
    NARG.ROM.ZeroKnowledge (fun x w => (x, w) ∈ relI)
      (T.sealedProver kS hb hf (sealedHonest Hc)) (PMF.uniformOfFintype _)
      (T.sealedSimulatorProg kS hb hf SD)
      ((T.sealedSetting kS hb).model.zkErrorROMQuery errc) := by
  have h := zeroKnowledge_rom_sealed (VE := T.sealedViewEncoder kS hb) (B := pB)
      (honest := sealedHonest Hc) (pub := id) (T := T.sealedPreimages kS hb) (z := C.sealLeaf)
      (T.sealedSetting kS hb).layout hf C.sealRounds_sealLeaf_pos (sealedHVZK Hc hE)
  exact h

open Classical in
/-- **Zero knowledge of the sealed argument against query-counted quantum adversaries**
(`zeroKnowledgeQuery_queryBounded_sealed`), at the error `zkErrorQuery errc`. -/
theorem sealedZeroKnowledgeQuery {X' W' : Type} [Fintype X'] [DecidableEq X'] [Fintype W']
    [DecidableEq W'] (fx : X' → Stmt) (fw : W' → I') :
    NARG.QROM.ZeroKnowledge (fun x w => (fx x, fw w) ∈ relI) queryEncoding
      ((T.sealedProver kS hb hf (sealedHonest Hc)).comap fx fw) (PMF.uniformOfFintype _)
      ((T.sealedSimulatorProg kS hb hf SD).comap fx)
      ((T.sealedSetting kS hb).model.zkErrorQuery errc) := by
  have h := zeroKnowledgeQuery_queryBounded_sealed (VE := T.sealedViewEncoder kS hb) (B := pB)
      (honest := sealedHonest Hc) (pub := id) (T := T.sealedPreimages kS hb) (z := C.sealLeaf)
      (T.sealedSetting kS hb).layout hf C.sealRounds_sealLeaf_pos fx fw (sealedHVZK Hc hE)
  exact h

open Classical in
/-- **Everlasting zero knowledge of the sealed argument in the QROM at drawn honest inputs**
(`zeroKnowledgeOfSampler_sealed`): each proof query of `relU` is answered at an honest input drawn
by `D`, which misses `relI` with probability at most `η` (`hD`), at `zkError errc + Q η`. -/
theorem sealedZeroKnowledgeOfSampler {U : Type} (D : WitnessSampler U I')
    {relU : Set (Stmt × U)} {η : ℝ≥0} (hD : D.MissesAtMost relI relU η) :
    EverlastingZeroKnowledgeOfFinite (T.sealedProver kS hb hf (drawProver (sealedHonest Hc) D.draw))
      (T.sealedSimulatorProg kS hb hf SD) relU
      (fun tq Q => (T.sealedSetting kS hb).model.zkError errc tq Q + Q * η) := by
  have h := zeroKnowledgeOfSampler_sealed (Λ := (T.sealedSetting kS hb).layout)
    (VE := T.sealedViewEncoder kS hb) (hb := hf) (honest := sealedHonest Hc) (pub := id)
    (T := T.sealedPreimages kS hb) (z := C.sealLeaf) C.sealRounds_sealLeaf_pos D hD
    (sealedHVZK Hc hE)
  exact h

/-- **Witness indistinguishability of the sealed argument against adaptively chosen statements of
bounded length** (`unconditionallyWitnessIndistinguishable_sealedProg`), at `Q · wiError errc
(choiceCount ℓ)`. -/
theorem sealedWitnessIndistinguishable (eX : SPBCS.BitEncoding Stmt) (eW : SPBCS.BitEncoding I')
    (Q ℓ : ℕ) :
    WitnessIndistinguishableOfLength ((T.sealedSetting kS hb).model.sealedProofLaw
        (T.sealedProver kS hb hf (sealedHonest Hc)) (PMF.uniformOfFintype _)) eX eW relI Q ℓ
      (Q * (T.sealedSetting kS hb).model.wiError errc (SPBCS.choiceCount ℓ)) :=
  unconditionallyWitnessIndistinguishable_sealedProg C.sealLeaf (T.sealedSetting kS hb).layout
    (T.sealedViewEncoder kS hb) hf (sealedHVZK Hc hE) eX eW Q ℓ

end Privacy

/-! ### Completeness -/

section Completeness

variable (T kS hb) in
/-- **The overrun of the sealed setting is the setting's**: the seal leaf has no challenge. -/
theorem overrun_sealed :
    (T.sealedSetting kS hb).model.overrun = (T.setting kS hb).model.overrun := by
  have : IsEmpty (ChIdx (sealP C.P) (SPTerm.leaf (Sum.inr ()) : SPTerm (SealIdx C.shape.Idx))) :=
    ⟨fun ⟨p, i⟩ => by cases p; exact (isEmpty_challengeIdx_sealP C.P).false i⟩
  unfold SPBCS.overrun
  rw [← (ChIdx.nodeEquiv (P := sealP C.P) (k := .seq) (a := C.term.map Sum.inl)
    (b := SPTerm.leaf (Sum.inr ()))).sum_comp, Fintype.sum_sum_type]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero]
  exact ChIdx.sum_map Sum.inl fun j i =>
    (((T.sealedSetting kS hb).model.comp j).sampler i).rejectionProb

variable (T kS hb) in
/-- **The key-collision bound of the sealed setting** counts the composite's rounds and the seal
leaf's round, one key more than the setting's. -/
theorem keyCollisionBound_sealed :
    (T.sealedSetting kS hb).model.keyCollisionBound =
      SPBCS.keyCollision ((∑ q : C.shape.term.Leaf, C.rounds q.label) + 1) T.k := by
  simp only [SPBCS.keyCollisionBound]
  rw [C.size_sealedTerm, SPTerm.size_eq_sum]
  rfl

variable {I' : Type} {relI : Set (Stmt × I')} {SD : C.SimData} (Hc : C.Honest SD I' relI)
  {errc : ℝ≥0} (hE : Hc.app.ErrorBound fun _ => errc)

include hE

/-- **Completeness of the sealed argument at every value of the honest coins**
(`SPBCS.CompletenessGuarantees` at the sealed setting and the sealed honest prover at `c`, from
`completeness_sealed`), at `completenessError errc` of the sealed setting
(`sealedCompleteness_acceptsSealed` reads it through the sealed verifier). -/
theorem sealedCompleteness (c : Hc.Coins) :
    (T.sealedSetting kS hb).model.CompletenessGuarantees (T.sealedSetting kS hb).encoder
      (T.sealedSetting kS hb).queries (fun y (_ : Unit) => sealedHonest Hc y c) relI errc :=
  (T.sealedSetting kS hb).model.completenessGuarantees fun x y hy =>
    (ROM.probUniform_unit_prod _).trans_le
      (RealizedProgram.ProofSystem.IOP.completeness_sealed Hc hE c x y hy)

/-- **Completeness of the sealed argument for a fixed statement, through the sealed verifier**:
at every value `c` of the honest coins, every pair of `relI`, Merkle salts `ν` and salt `σ`, the
sealed verifier (`AcceptsSealed`) rejects the honest sealing of the sealed honest prover's proof
with probability at most `completenessError errc` of the sealed setting (`sealedCompleteness`,
`acceptsSealed_seal_iff`). -/
theorem sealedCompleteness_acceptsSealed (c : Hc.Coins) (x : Stmt) (y : I')
    (ν : (T.sealedSetting kS hb).model.Pos → MerkleSalt (T.sealedSetting kS hb).kN)
    (σ : FiatShamirSalt (T.sealedSetting kS hb).kS) (hy : (x, y) ∈ relI) :
    Pr[q ← Unit × (T.sealedSetting kS hb).Oracle :
        ¬ (T.sealedSetting kS hb).model.AcceptsSealed C.sealLeaf q.2 x
          ((T.sealedSetting kS hb).model.sealProof C.sealLeaf q.2 x
            (prove (sealedHonest Hc y c) x σ (T.sealedSetting kS hb).encoder ν q.2
              ((T.sealedSetting kS hb).queries x)))
          ((T.sealedSetting kS hb).queries x)] ≤
      (T.sealedSetting kS hb).model.completenessError errc := by
  simp only [acceptsSealed_seal_iff]
  exact (sealedCompleteness Hc hE c).completeness x y ν σ hy

variable {pB : ℕ} (hf : T.sealedProofFormat kS hb pB)

open Classical in
/-- **Completeness of the sealed argument in the ROM against adversaries choosing the
statement** (`complete_rom_sealed` at the seal leaf), at uniform coins, Merkle salts and salt:
`completenessError errc + t/2^(8 kS)` of the sealed setting, whose overrun is the setting's
(`overrun_sealed`) and whose key-collision bound counts one round more
(`keyCollisionBound_sealed`). -/
theorem sealedCompleteROM (kq : ℕ) :
    NARG.ROM.Complete (T.sealedProver kS hb hf (sealedHonest Hc)) (PMF.uniformOfFintype _)
      (T.sealedVerifierROM kS hb kq) (fun x p => Claim.mk x (SealedProof.ofBounded p)) relI
      fun t => (errc : ℝ≥0∞) + (T.sealedSetting kS hb).model.overrun +
        (T.sealedSetting kS hb).model.keyCollisionBound + t / 2 ^ (8 * kS) := by
  have h := (T.sealedSetting kS hb).model.complete_rom_sealed C.sealLeaf _
    (T.sealedSetting kS hb).encoder (T.sealedSetting kS hb).queries relI
    (T.sealedSetting kS hb).layout
    (T.sealedViewEncoder kS hb) hf
    (fun x y hy => ROM.probUniform_prod_le fun c =>
      RealizedProgram.ProofSystem.IOP.completeness_sealed Hc hE c x y hy) kq
  simp only [SPBCS.completenessError] at h
  exact h

open Classical in
/-- **Completeness of the sealed argument in the QROM against adversaries choosing the
statement** (`complete_qrom_sealed` at the seal leaf), at uniform coins, Merkle salts and salt:
`completenessError errc + 2t/2^(4 kS)` of the sealed setting. -/
theorem sealedCompleteQROM (kq : ℕ) :
    NARG.QROM.Complete queryEncoding (T.sealedProver kS hb hf (sealedHonest Hc))
      (PMF.uniformOfFintype _) (T.sealedVerifierQ kS hb kq)
      (fun x p => Claim.mk x (SealedProof.ofBounded p)) relI
      fun t => (errc : ℝ≥0∞) + (T.sealedSetting kS hb).model.overrun +
        (T.sealedSetting kS hb).model.keyCollisionBound + 2 * t / 2 ^ (4 * kS) := by
  have h := (T.sealedSetting kS hb).model.complete_qrom_sealed C.sealLeaf _
    (T.sealedSetting kS hb).encoder (T.sealedSetting kS hb).queries relI
    (T.sealedSetting kS hb).layout
    (T.sealedViewEncoder kS hb) hf
    (fun x y hy => ROM.probUniform_prod_le fun c =>
      RealizedProgram.ProofSystem.IOP.completeness_sealed Hc hE c x y hy) kq
  simp only [SPBCS.completenessError] at h
  exact h

open Classical in
/-- **The cost of sealing in completeness**: `sealedCompleteROM` and `sealedCompleteQROM` with
their errors written through the setting's quantities: the setting's overrun
(`overrun_sealed`) and the key collisions of one round more than the setting's
(`keyCollisionBound_sealed`); the IOP error `errc` and the salt terms are the setting's. -/
theorem sealedComplete_cost (kq : ℕ) :
    NARG.ROM.Complete (T.sealedProver kS hb hf (sealedHonest Hc)) (PMF.uniformOfFintype _)
        (T.sealedVerifierROM kS hb kq) (fun x p => Claim.mk x (SealedProof.ofBounded p)) relI
        (fun t => (errc : ℝ≥0∞) + (T.setting kS hb).model.overrun +
          SPBCS.keyCollision ((∑ q : C.shape.term.Leaf, C.rounds q.label) + 1) T.k +
            t / 2 ^ (8 * kS)) ∧
      NARG.QROM.Complete queryEncoding (T.sealedProver kS hb hf (sealedHonest Hc))
        (PMF.uniformOfFintype _) (T.sealedVerifierQ kS hb kq)
        (fun x p => Claim.mk x (SealedProof.ofBounded p)) relI
        (fun t => (errc : ℝ≥0∞) + (T.setting kS hb).model.overrun +
          SPBCS.keyCollision ((∑ q : C.shape.term.Leaf, C.rounds q.label) + 1) T.k +
            2 * t / 2 ^ (4 * kS)) := by
  have hr := sealedCompleteROM Hc hE hf kq
  have hq := sealedCompleteQROM Hc hE hf kq
  rw [overrun_sealed, keyCollisionBound_sealed] at hr hq
  exact ⟨hr, hq⟩

end Completeness

/-! ### Simulation extractability -/

section SimExtract

variable (SD : C.SimData) {pB : ℕ} (hf : T.sealedProofFormat kS hb pB)

variable (T kS hb) in
/-- **The simulator queries per proof query of the sealed argument**: those of the simulator of
the sealed views (`sealedSimProgQueries`: two per position, one per round of the sealed
composite, one per site) and those of the seal program run after it (`sealQueries_sealed`: two per
round of the sealed composite, one per site, one for the seal). -/
abbrev sealedSimQueries : ℕ :=
  T.sealedSimProgQueries kS hb + (2 * (C.term.size C.rounds + 1) + (C.m + ∑ d, C.shape.nb d) + 1)

/-- **The seal program's queries at the sealed composite**: two per round of the sealed composite,
one per site, one for the seal. -/
theorem sealQueries_sealed :
    sealQueries (Mg := C.sealedMerges) (n := sealRounds C.rounds) = 2 * (C.term.size C.rounds + 1)
        + (C.m + ∑ d, C.shape.nb d) + 1 := by
  rw [sealQueries, C.size_sealedTerm, C.card_site_sealed]

/-- **The sealed simulator's query figure is `sealedSimQueries`**: the sum of the figures of the
simulator of the sealed views and of the seal program (`size_sealedTerm`, `card_site_sealed`,
`sealQueries_sealed`). -/
theorem sealedSimulatorProg_q :
    (T.sealedSimulatorProg kS hb hf SD).q = T.sealedSimQueries kS hb := by
  change 2 * Fintype.card (T.sealedSetting kS hb).model.Pos +
      C.sealedTerm.size (sealRounds C.rounds) + Fintype.card C.sealedMerges.Site +
      sealQueries (Mg := C.sealedMerges) (n := sealRounds C.rounds) = _
  rw [sealQueries_sealed, C.size_sealedTerm, C.card_site_sealed]

/-- **The sealed simulator in the QROM makes at most `sealedSimQueries` queries per run**
(`sealedSimulatorProg_q`). -/
theorem sealedSimulatorQROM_q : (T.sealedSimulatorQROM kS hb hf SD).q = T.sealedSimQueries kS hb :=
  sealedSimulatorProg_q SD hf

/-- **The sealed simulator makes at most `sealedSimQueries` queries on every run**
(`sealedSimulatorProg_q`). -/
theorem length_trace_sealedSimulatorProg_le (x : Stmt) (a : T.sealedSimCoins kS hb SD)
    (G : (T.sealedSetting kS hb).Oracle) :
    (((T.sealedSimulatorProg kS hb hf SD).prog x a).trace G).length ≤ T.sealedSimQueries kS hb :=
  ((T.sealedSimulatorProg kS hb hf SD).prog_queries x a G).trans_eq (sealedSimulatorProg_q SD hf)

/-- **The sealed simulator assigns only at the keys of its chain inputs**: its assignments are
those of the simulator of the sealed views (`assignsAtKeys_post`, `assignsAtKeys_niSimulator`). -/
theorem assignsAtKeys_sealedSimulatorProg (x : Stmt) (a : T.sealedSimCoins kS hb SD) :
    (T.sealedSetting kS hb).model.AssignsAtKeys ((T.sealedSimulatorProg kS hb hf SD).prog x a)
      ⟨a.salt, x⟩ :=
  assignsAtKeys_post (fx := id)
    (fun r c => (T.sealedSetting kS hb).model.assignsAtKeys_niSimulator
      (T.sealedSetting kS hb).layout _ _ hb.k_pos _ _ _ _ r c) _ _ x a

/-- **The sealed simulator in the QROM assigns only at the keys of its chain inputs**
(`assignsAtKeys_sealedSimulatorProg`, `SimAssignsAtKeysOf.encode`). -/
theorem simAssignsAtKeys_sealedSimulatorQROM :
    (T.sealedSetting kS hb).model.SimAssignsAtKeysOf (T.sealedSimulatorQROM kS hb hf SD) id :=
  SimAssignsAtKeysOf.encode (assignsAtKeys_sealedSimulatorProg SD hf)

variable [Inhabited W] [DecidableEq Stmt] (Sd : C.Sound) {W' : Type} {rel' : Set (Stmt × W')}
  {g : Stmt → W → W'} (hg : ∀ x w, (x, w) ∈ rel → (x, g x w) ∈ rel')

include hg

open Classical in
/-- **Simulation-sound extractability of the sealed argument in the QROM, fresh form**
(`simulation_sound_extractability_sealed`) at the sealed simulator `sealedSimulatorQROM`, with
`sealedSimQueries` simulator queries per proof query (`sealedSimulatorQROM_q`), at the knowledge
error with the collision coefficient `max 2 m + 1`, `m = C.m` the sealed setting's Merkle trees
(`card_treeSig_sealed`). -/
theorem sealedSimulationSoundExtractable {kq : ℕ} (hkq : T.sealedQueryBudget kS hb kq) :
    ((T.sealedSetting kS hb).model.claimCheckSealed C.sealLeaf
        (T.sealedSetting kS hb).queries).SimulationSoundExtractableFresh
      (T.sealedSetting kS hb).model rel' (C.sealedExtractor.mapWit g) kq
      (T.sealedSimulatorQROM kS hb hf SD) fun tq Q =>
        knowledgeError (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e
          (kq + Q * T.sealedSimQueries kS hb)
          (tq + Q * T.sealedSimQueries kS hb + (kq + Q * T.sealedSimQueries kS hb)) C.m 0
          (maxError Sd.sealedError) := by
  have h := simulation_sound_extractability_sealed (M := (T.sealedSetting kS hb).model)
    (z := C.sealLeaf) hkq (Sd.causal_rbr_sealed.mapWit hg) (T.sealedSimulatorQROM kS hb hf SD)
    (simAssignsAtKeys_sealedSimulatorQROM SD hf)
  rw [sealedSimulatorQROM_q SD hf, card_treeSig_sealed (T := T) (kS := kS) (hb := hb)] at h
  exact h

open Classical in
/-- **Simulation-sound extractability of the sealed argument in the QROM for query-free tests**
(`simulation_sound_extractability_query_free_sealed`), at the error of
`sealedSimulationSoundExtractable`. -/
theorem sealedSimulationSoundExtractableQueryFree {kq : ℕ} (hkq : T.sealedQueryBudget kS hb kq) :
    ((T.sealedSetting kS hb).model.claimCheckSealed C.sealLeaf
        (T.sealedSetting kS hb).queries).SimulationSoundExtractableQueryFree
      (T.sealedSetting kS hb).model rel' (C.sealedExtractor.mapWit g) kq
      (T.sealedSimulatorQROM kS hb hf SD) fun tq Q =>
        knowledgeError (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e
          (kq + Q * T.sealedSimQueries kS hb)
          (tq + Q * T.sealedSimQueries kS hb + (kq + Q * T.sealedSimQueries kS hb)) C.m 0
          (maxError Sd.sealedError) := by
  have h := simulation_sound_extractability_query_free_sealed (M := (T.sealedSetting kS hb).model)
    (z := C.sealLeaf) hkq (Sd.causal_rbr_sealed.mapWit hg) (T.sealedSimulatorQROM kS hb hf SD)
    (simAssignsAtKeys_sealedSimulatorQROM SD hf)
  rw [sealedSimulatorQROM_q SD hf, card_treeSig_sealed (T := T) (kS := kS) (hb := hb)] at h
  exact h

open Classical in
/-- **Simulation-sound extractability of the sealed argument in the QROM in Unruh's weak form**
(Unruh 2017 Definition 14, `simulation_sound_extractability_query_free_unruh_sealed`). -/
theorem sealedSimulationSoundExtractableUnruh {kq : ℕ} (hkq : T.sealedQueryBudget kS hb kq) :
    ((T.sealedSetting kS hb).model.claimCheckSealed C.sealLeaf
        (T.sealedSetting kS hb).queries).SimulationSoundExtractableQueryFreeUnruh
      (T.sealedSetting kS hb).model rel' (C.sealedExtractor.mapWit g) kq
      (T.sealedSimulatorQROM kS hb hf SD)
      ((T.sealedSetting kS hb).model.simExtractionError kq (maxError Sd.sealedError)
        (T.sealedSimQueries kS hb)) := by
  have h := simulation_sound_extractability_query_free_unruh_sealed
    (M := (T.sealedSetting kS hb).model) (z := C.sealLeaf) hkq
    (Sd.causal_rbr_sealed.mapWit hg) (T.sealedSimulatorQROM kS hb hf SD)
    (simAssignsAtKeys_sealedSimulatorQROM SD hf)
  rw [sealedSimulatorQROM_q SD hf] at h
  exact h

open Classical in
/-- **Simulation-sound extractability of the sealed argument in the QROM for tests answered by the
simulated oracle** (`simulation_sound_extractability_sim_oracle_sealed`), at the error of
`sealedSimulationSoundExtractable` at `tq + tTest` queries plus the swap error. -/
theorem sealedSimulationSoundExtractableSimOracle {kq : ℕ} (hkq : T.sealedQueryBudget kS hb kq) :
    ((T.sealedSetting kS hb).model.claimCheckSealed C.sealLeaf
        (T.sealedSetting kS hb).queries).SimulationSoundExtractableSimOracle SealedProof.proof rel'
      (C.sealedExtractor.mapWit g) kq (T.sealedSimulatorQROM kS hb hf SD)
      fun tq tTest Q =>
        knowledgeError (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e
          (kq + Q * T.sealedSimQueries kS hb)
          (tq + tTest + Q * T.sealedSimQueries kS hb + (kq + Q * T.sealedSimQueries kS hb)) C.m 0
          (maxError Sd.sealedError) + (T.sealedSetting kS hb).model.swapError tTest := by
  have h := simulation_sound_extractability_sim_oracle_sealed
    (M := (T.sealedSetting kS hb).model) (z := C.sealLeaf) hkq
    (Sd.causal_rbr_sealed.mapWit hg) (T.sealedSimulatorQROM kS hb hf SD)
    (simAssignsAtKeys_sealedSimulatorQROM SD hf)
  rw [sealedSimulatorQROM_q SD hf, card_treeSig_sealed (T := T) (kS := kS) (hb := hb)] at h
  exact h

open Classical in
/-- **Weak online simulation extractability of the sealed argument in the QROM**
(`weak_online_simulation_extractability_qrom_sealed`, the seal leaf has a round), at the error of
`sealedSimulationSoundExtractable`. -/
theorem sealedWeakOnlineSimulationExtractable {kq : ℕ} (hkq : T.sealedQueryBudget kS hb kq) :
    ((T.sealedSetting kS hb).model.claimCheckSealed C.sealLeaf
        (T.sealedSetting kS hb).queries).WeakOnlineSimulationExtractable
      (T.sealedSetting kS hb).model rel' (C.sealedExtractor.mapWit g) kq
      (T.sealedSimulatorQROM kS hb hf SD) fun tq Q =>
        knowledgeError (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e
          (kq + Q * T.sealedSimQueries kS hb)
          (tq + Q * T.sealedSimQueries kS hb + (kq + Q * T.sealedSimQueries kS hb)) C.m 0
          (maxError Sd.sealedError) := by
  have h := weak_online_simulation_extractability_qrom_sealed
    (M := (T.sealedSetting kS hb).model) (z := C.sealLeaf) C.sealRounds_sealLeaf_pos hkq
    (Sd.causal_rbr_sealed.mapWit hg) (T.sealedSimulatorQROM kS hb hf SD)
    (simAssignsAtKeys_sealedSimulatorQROM SD hf)
  rw [sealedSimulatorQROM_q SD hf, card_treeSig_sealed (T := T) (kS := kS) (hb := hb)] at h
  exact h

open Classical in
/-- **Weak online simulation extractability of the sealed argument in the ROM**
(`ClaimCheck.weak_online_simulation_extractability_rom_slot` at the sealed verifier as a claim
check, `claimCheckSealed`, which refines the spBCS verifier, `claimCheckSealed_refines`), with the
sealed simulator `sealedSimulatorProg`, the simulator of the sealed zero-knowledge theorems, and its
`sealedSimQueries` queries per proof query (`length_trace_sealedSimulatorProg_le`): at the
classical knowledge error at `tq + Q · sealedSimQueries + kq` queries with the collision
coefficient `max 2 m + 1`, `m = C.m` the sealed setting's Merkle trees (`card_treeSig_sealed`). -/
theorem sealedWeakOnlineSimulationExtractableROM {kq : ℕ} (hkq : T.sealedQueryBudget kS hb kq) :
    ((T.sealedSetting kS hb).model.claimCheckSealed C.sealLeaf
        (T.sealedSetting kS hb).queries).WeakOnlineSimulationExtractableROM
      (T.sealedSetting kS hb).model rel' (C.sealedExtractor.mapWit g) kq
      (T.sealedSimulatorProg kS hb hf SD).prog (T.sealedSimQueries kS hb) fun tq Q =>
        knowledgeErrorROM (T.sealedSetting kS hb).k (tq + Q * T.sealedSimQueries kS hb + kq) C.m 0
          (maxError Sd.sealedError) := by
  have h := ClaimCheck.weak_online_simulation_extractability_rom_slot
    (claimCheckSealed_refines C.sealLeaf (T.sealedSetting kS hb).queries)
    (Sim := (T.sealedSimulatorProg kS hb hf SD).prog)
    (assignsAtKeys_sealedSimulatorProg SD hf)
    (length_trace_sealedSimulatorProg_le SD hf) (Sd.causal_rbr_sealed.mapWit hg)
    (QueriesAtMost.claimCheckSealed C.sealLeaf hkq)
  rw [card_treeSig_sealed (T := T) (kS := kS) (hb := hb)] at h
  exact h

end SimExtract

end ProofSystemTranscript

end GordieHowe.SPBCS
