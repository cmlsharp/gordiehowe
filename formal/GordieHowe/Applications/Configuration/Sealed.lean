-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.Configuration
public import GordieHowe.ProofSystem.Program.Transcript.SealedGuarantees

@[expose] public section

/-!
# The sealed argument of a configuration

A configuration's sealed argument is the spBCS argument of its sealed composite
(`ProofSystemTranscript.sealedSetting`): the composite followed by a one-round prover leaf, the
seal leaf, into which every domain merges, with the sealed verifier (`AcceptsSealed`: the
unsealed verifier accepts and the proof's digest is the seal). This file supplies the five fact
bundles of the headline templates (`KnowledgeFacts`, `CompletenessFacts`, `PrivacyFacts`,
`SimExtractionFacts`, `SimExtractionROMFacts`) at the sealed argument, from the guarantees of the
sealed setting (`GordieHowe/ProofSystem/Program/Transcript/SealedGuarantees.lean`) and the sealed
facts of the configuration (`SealedFacts`).

The configuration's figure fields hold the sealed values: `SealedFacts` states that `rounds` and
`keys` count the seal leaf's round and that `kq` bounds the verifier's queries at the sealed term
(`SealedFacts.rounds_lt`, `SealedFacts.keys_lt`, `SealedFacts.kq_ge_sealed`). One sealed simulator (`Sealed.simulator`:
the simulator of the sealed views followed by the seal program) is the simulator of the
zero-knowledge and the simulation-extraction statements, as at an unsealed configuration. The seal
program recomputes the verifier's chains, so its queries per proof query are within
`simQueriesBound`, `2 pos + 2 kq + (keys − rounds)` at a sealed configuration, by those facts
(`Sealed.simQueries_le`). The quantum knowledge and the simulation-extraction errors are the slot
forms (the `m` Merkle trees and no digest term), so they read none of the hidden branches of the
sealed term: the sealed verifier accepts less than the unsealed one.
The classical knowledge and simulation-extraction errors are the sealed ones
(`Sealed.extractionErrorROM`, `Sealed.simExtractionErrorROM`, `SPBCS.knowledgeErrorROMSealed`),
whose proofs read the seal-leaf property (`sealLeaf_sealLeaf`): a verifier step completes no
challenge, so it is charged no round error.

* `Sealed`: the named objects of the sealed argument (setting, extractor, verifiers, coin law,
  simulators, honest proof and rejection event, errors).
* `KnowledgeFacts.sealed`, `CompletenessFacts.sealed`, `PrivacyFacts.sealed`,
  `SimExtractionFacts.sealed`, `SimExtractionROMFacts.sealed`.
-/

namespace GordieHowe.Configuration

open IOP IOP.ProtocolSpec IOP.SPTerm GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations
open RealizedProgram.ProofSystem.IOP (baseSealedHonest sealedSimulator)
open scoped NNReal ENNReal

variable (R : Configuration) (F : R.GrantedFacts)

/-- **The sealed facts of a configuration**: the facts its sealed argument needs beyond
`GrantedFacts`, with the configuration's figures at the sealed values.
* `sealing_eq`: the configuration's seal form is `.sealed`, so the five fact bundles of this file
are
  had at a sealed configuration only, as the unsealed ones (`KnowledgeFacts.published`) at an
  unsealed one.
* `rounds_lt`: the figure `rounds` counts the seal leaf's round besides the composite's.
* `keys_lt`: the figure `keys` counts the seal leaf's round besides the honest prover's chain
  inputs.
* `kq_ge_sealed`: `kq` bounds the sealed verifier's queries, two per round, one final query per
  domain and per branch, and `1 + log₂ (2N)` per queried leaf (`kqOf_sealed`).
* `errorBound`: the completeness events of the honest prover at every strategy have together
  probability at most the strategy's error. -/
structure SealedFacts : Prop where
  /-- The configuration's argument form is the sealed one. -/
  sealing_eq : R.sealing = .sealed
  /-- The composite's rounds and the seal leaf's round are at most `rounds`. -/
  rounds_lt : ∀ C, ∑ q : (R.iop C).shape.term.Leaf, (R.iop C).rounds q.label + 1 ≤ R.rounds
  /-- The honest prover's chain inputs and the seal leaf's round are at most `keys`. -/
  keys_lt : ∀ C (hb : (R.T C).MergeBounds R.kS), ((R.T C).model R.kS hb).keyCount + 1 ≤ R.keys
  /-- `kq` bounds the sealed verifier's queries. -/
  kq_ge_sealed : ∀ C, 2 * R.rounds + ((R.iop C).m + ∑ d, (R.iop C).shape.nb d) +
    R.nq * (1 + Nat.log 2 (2 * R.N)) ≤ R.kq
  /-- The honest prover's completeness error at every strategy. -/
  errorBound : ∀ C {Inp : Type} {relH : Set (R.Val × Inp)} (H : R.Strategy Inp relH),
    (R.honest C H).app.ErrorBound fun _ => R.err H

variable {R} in
/-- **The sealed composite's rounds are at most `rounds`**: the composite's and the seal leaf's
(`SealedFacts.rounds_lt`). -/
theorem SealedFacts.size_add_one_le (SF : R.SealedFacts) (C : R.ProofSystem) :
    (R.iop C).term.size (R.iop C).rounds + 1 ≤ R.rounds := by
  rw [SPTerm.size_eq_sum]
  exact SF.rounds_lt C

namespace Sealed

open Common

/-! ## The named objects of the sealed argument -/

/-- The sealed setting of the configuration's IOP without grinding
(`ProofSystemTranscript.sealedSetting` of its transcript at `kS`-byte salts), from which `setting`
is built. -/
@[config_template sealedBaseSetting]
abbrev baseSetting (C : R.ProofSystem) :=
  (R.T C).sealedSetting R.kS (F.hb C)

/-- **The sealed setting of the configuration**: the grinding of the sealed setting of its IOP
without grinding (`ProofSystemTranscript.sealedGrinding` of its transcript at `kS`-byte salts;
ethSTARK v1.2 §6.3). -/
@[config_template sealedSetting]
abbrev setting (C : R.ProofSystem) :=
  (R.T C).sealedGrinding R.kS (F.hb C)

/-- **The sealed proofs of the configuration are inhabited** at nonempty statements
(`ProofSystemTranscript.nonempty_sealedNIProof` at the simulator data `sim C`). -/
theorem nonempty_sealedProof (C : R.ProofSystem) [Nonempty R.Stmt] :
    Nonempty (setting R F C).model.SealedProof :=
  (R.T C).nonempty_sealedNIProof R.kS (F.hb C) (R.sim C)

/-- **The extractor of the sealed statements**: the sealed composite's extractor
(`RealizedProgram.ProofSystem.IOP.sealedExtractor`), its witness read by `witnessMap`.

Running time: one run of the sealed composite's extractor (the composite's extractor read through
the renaming of the leaves; the seal leaf has no challenge) and one application of the witness map
`witnessMap`, as `Common.extractor`. This running time is argued here, not proved in Lean. -/
@[config_template sealedExtractor]
abbrev extractor (C : R.ProofSystem) :=
  (R.iop C).sealedExtractor.mapWit R.witnessMap

/-- **The sealed verifier in the QROM** with `kq` queries (`sealedVerifierQ`). -/
@[config_template sealedVerifierQROM]
abbrev verifierQROM (C : R.ProofSystem) :=
  (R.T C).sealedVerifierQ R.kS (F.hb C) R.kq

/-- **The sealed verifier in the ROM** with `kq` queries (`sealedVerifierROM`). -/
@[config_template sealedVerifierROM]
abbrev verifierROM (C : R.ProofSystem) :=
  (R.T C).sealedVerifierROM R.kS (F.hb C) R.kq

/-- **The proof format of the sealed zero-knowledge games** at `proofBound`. -/
theorem proofFormat (C : R.ProofSystem) :
    (R.T C).sealedProofFormat R.kS (F.hb C) R.proofBound :=
  ProofSystemTranscript.sealedFormatBounds
    (fun d => (F.leaves_le C d).trans (le_max_left _ _))
    fun ch => (F.queries_le C ch).trans (le_max_right _ _)

/-- **The coin law of the sealed honest prover at the strategy `H`**: uniform on the coins of the
sealed setting's prover of the sealed honest prover (`baseSealedHonest`) followed by the seal program
(`sealedProver`). The prover itself is written out where a statement reads it: it has no compiled
code exactly because `baseSealedHonest` has none, which the cost lint's runtime allowance already
counts, so a named sealed prover would count that one failure twice. -/
@[config_template sealedCoinLaw]
noncomputable abbrev coinLaw (C : R.ProofSystem) {Inp : Type}
    {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH) :=
  ((R.T C).sealedProver R.kS (F.hb C) (proofFormat R F C)
    (baseSealedHonest (honestProver R F C H))).uniformLaw

/-- **The sealed simulator** (`sealedSimulatorProg`): the simulator of every zero-knowledge and
simulation-extraction statement of the sealed argument.

Running time: that of `sealedSimulatorProg` (its Running time paragraph): the simulator of the
sealed views followed by the seal program. Oracle queries: at most `simQueries` per run, the proved
count (`sealedSimulatorProg_q` and the field `prog_queries`). The work outside the oracle queries is
argued here, not proved in Lean. -/
@[config_template sealedSimulator]
abbrev simulator (C : R.ProofSystem) :=
  (R.T C).sealedSimulatorProg R.kS (F.hb C) (proofFormat R F C) (R.sim C)

/-- **The sealed simulator in the QROM**: `simulator` run through `queryEncoding`.

Running time: that of `simulator` (its Running time paragraph), each oracle query encoded by
`queryEncoding` in one pass over its bytes. This running time is argued here, not proved in Lean. -/
@[config_template sealedSimulatorQROM]
abbrev simulatorQROM (C : R.ProofSystem) :=
  (simulator R F C).encode queryEncoding

/-- **The coins of the sealed honest prover** at the strategy `H`. -/
@[config_template sealedHonestCoins]
abbrev HonestCoins (C : R.ProofSystem) {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH) : Type :=
  SaltedCoins (FiatShamirSalt R.kS)
    ((argument (setting R F C)).ProverCoins (honestProver R F C H).Coins)

/-- **The honest proof before sealing**: the sealed setting's proof of the sealed honest prover
under the oracle `h`, at the statement `s`, the honest input `y` and the coins `r`. The sealed
honest prover (`sealedProver`) outputs this proof with its seal: the seal program computes the
seal (`SPBCS.run_sealProg`), so its output is `sealProof` of this proof (`Rejects` reads the
sealed verifier on it). -/
@[config_template sealedHonestProof]
noncomputable abbrev honestProof (C : R.ProofSystem) {Inp : Type}
    {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH) (h : Oracle (setting R F C))
    (s : R.Stmt) (y : Inp) (r : HonestCoins R F C H) : (argument (setting R F C)).NIProof :=
  (setting R F C).prove (baseSealedHonest (honestProver R F C H) y r.coins.iop) s r.salt
    (baseSetting R F C).encoder
    (r.coins.merkleSalts ∘ Pos.withGrinding (R.iop C).sealedGrind (setting R F C)) h
    ((baseSetting R F C).queries s)

/-- **The rejection event of the sealed verifier**: under the oracle `h`, the sealed verifier
rejects the honest sealing of the proof `π` at the statement `s`. -/
@[config_template sealedRejects]
abbrev Rejects (C : R.ProofSystem) (h : Oracle (setting R F C)) (s : R.Stmt)
    (π : (argument (setting R F C)).NIProof) : Prop :=
  ¬ (argument (setting R F C)).AcceptsSealed (R.iop C).sealLeaf h s
    ((argument (setting R F C)).sealProof (R.iop C).sealLeaf h s π) ((R.T C).sealedQueries R.kS (F.hb C) s)

/-- **The claim of the sealed honest prover's output**: the statement and the sealed proof. -/
abbrev claimOf (C : R.ProofSystem) :=
  fun (x : R.Stmt) (p : (argument (setting R F C)).BProof R.proofBound ×
      Digest (baseSetting R F C).k) =>
    Claim.mk x (SealedProof.ofBounded p)

/-- **The sealed simulator's queries per proof query** (`sealedSimQueries`). -/
@[config_template sealedSimQueries]
abbrev simQueries (C : R.ProofSystem) : ℕ :=
  (R.T C).sealedSimQueries R.kS (F.hb C)

/-- **The simulation-extraction error of the sealed argument in the QROM**, at the slot constant:
the spBCS knowledge error at `kq + Q q` appended queries and `tq + Q q + kq + Q q` queries in all,
with `q = simQueries` sealed simulator queries per proof query, the largest sealed round error and
the collision coefficient `max 2 m + 1`. -/
noncomputable abbrev simExtractionErrorQROM (C : R.ProofSystem) : ℕ → ℕ → ℝ≥0∞ :=
  fun tq Q => SPBCS.knowledgeError (R.T C).k (fsExtraBytes + (R.T C).maxGrant)
    (R.kq + Q * simQueries R F C) (tq + Q * simQueries R F C + (R.kq + Q * simQueries R F C))
    (R.iop C).m 0 (maxError (R.sound C).sealedError)

/-- **The simulation-extraction error of the sealed argument in the ROM**
(`SPBCS.knowledgeErrorROMSealed` at the `tq + Q q` queries of the adversary and of `Q` runs of the
sealed simulator, `q = simQueries` per proof query, the verifier's `kq` queries and one more, the
`m` Merkle trees and the largest sealed round error):
`(tq + Q q) κ + (max 2 m + 1) C(tq + Q q + kq + 1, 2)/2^(8k) + (kq + 1)/2^(8k)`. The verifier's
steps complete no challenge; the extra query pays for the padding of the composed run, which can
hit a stream point. -/
@[config_template sealedSimExtractionErrorROM]
noncomputable abbrev simExtractionErrorROM (C : R.ProofSystem) : ℕ → ℕ → ℝ≥0∞ :=
  fun tq Q => SPBCS.knowledgeErrorROMSealed (R.T C).k (tq + Q * simQueries R F C) (R.kq + 1)
    (R.iop C).m (maxError (R.sound C).sealedError)

/-- **The simulation-extraction error of the sealed argument in the ROM at the configuration's
figures** (`SPBCS.knowledgeErrorROMSealed` at the digests' `k` bytes, `q̄ = simQueriesBound`
simulator queries per proof query, the bound `domains` on the Merkle trees and the largest round
error `errorMax/2^errorExp`): `(tq + Q q̄) errorMax/2^errorExp +
(max 2 domains + 1) C(tq + Q q̄ + kq + 1, 2)/2^(8k) + (kq + 1)/2^(8k)`. It bounds
`simExtractionErrorROM` (`simExtractionErrorROM_le_atFigures`). -/
@[config_template sealedSimExtractionErrorROMAtFigures]
noncomputable abbrev simExtractionErrorROMAtFigures : ℕ → ℕ → ℝ≥0∞ :=
  fun tq Q => SPBCS.knowledgeErrorROMSealed R.k (tq + Q * simQueriesBound R F) (R.kq + 1)
    R.domains ((R.errorMax : ℝ≥0) / 2 ^ R.errorExp)

/-- **The sealed simulation-extraction error for tests that query the oracle.** -/
noncomputable abbrev simExtractionErrorSimOracle (C : R.ProofSystem) :=
  fun tq tTest Q => simExtractionErrorQROM R F C (tq + tTest) Q +
    (argument (setting R F C)).swapError tTest

/-- **The classical extraction error of the sealed argument against `t`-query adversaries**
(`SPBCS.knowledgeErrorROMSealed` at the digests' `k` bytes, the verifier's `kq` queries, the `m`
domains of the proof system's IOP, which are the sealed setting's Merkle trees, and the largest
round error `errorMax / 2^errorExp`):
`t · errorMax/2^errorExp + (max 2 m + 1) C(t + kq, 2)/2^(8k) + kq/2^(8k)`. The verifier's steps
complete no challenge, so it charges no sum of the round errors. -/
@[config_template sealedExtractionErrorROM]
noncomputable abbrev extractionErrorROM (C : R.ProofSystem) (t : ℕ) : ℝ≥0∞ :=
  SPBCS.knowledgeErrorROMSealed R.k t R.kq (R.iop C).m ((R.errorMax : ℝ≥0) / 2 ^ R.errorExp)

/-! ## The figures at the sealed term -/

variable {R}

/-- **The sealed classical extraction error is monotone in the adversary's queries**
(`SPBCS.knowledgeErrorROMSealed_mono_queries`). -/
theorem extractionErrorROM_mono (C : R.ProofSystem) : Monotone (extractionErrorROM R C) :=
  fun _ _ h => SPBCS.knowledgeErrorROMSealed_mono_queries h

/-- **The sealed verifier's queries are within `kq`** (`sealedQueryBudget_of_le`,
`SealedFacts.kq_ge_sealed`, `SealedFacts.rounds_lt`). -/
theorem queryBudget (SF : R.SealedFacts) (C : R.ProofSystem) :
    (R.T C).sealedQueryBudget R.kS (F.hb C) R.kq := by
  refine ProofSystemTranscript.sealedQueryBudget_of_le (F.leaves_le C) (F.queries_le C) ?_
  have h1 := SF.size_add_one_le C
  have h2 := SF.kq_ge_sealed C
  omega

/-- **The sealed simulator's queries per proof query are within `simQueriesBound`**,
`2 pos + 2 kq + (keys − rounds)` at a sealed configuration (`SealedFacts.sealing_eq`): two per
position (`card_pos_sealed`); for the simulator of the sealed views one per chain input of the
sealed setting's honest prover (`SealedFacts.keys_lt`) and one per site; for the seal program two
per round of the sealed composite, one per site and the seal (`sealedSimQueries`); the rounds and
sites within `kq` (`SealedFacts.kq_ge_sealed`, `SealedFacts.size_add_one_le`). -/
theorem simQueries_le (SF : R.SealedFacts) (C : R.ProofSystem) :
    simQueries R F C ≤ simQueriesBound R F := by
  have h1 : Fintype.card (argument (setting R F C)).Pos = R.pos :=
    ProofSystemTranscript.card_pos_sealed.trans (F.pos_eq C)
  have h2 := SF.size_add_one_le C
  have h3 := SF.kq_ge_sealed C
  have h4 := SF.keys_lt C (F.hb C)
  have h5 := ProofSystemTranscript.keyCount_sealed (R.T C) R.kS (F.hb C)
  have hs : simQueriesBound R F = 2 * R.pos + 2 * R.kq + (R.keys - R.rounds) := by
    show simQueriesBoundOf R.pos R.kq R.sealing + _ = _
    rw [SF.sealing_eq]
    rfl
  rw [hs]
  show 2 * Fintype.card (argument (setting R F C)).Pos +
      ((R.T C).sealedModel R.kS (F.hb C)).keyCount +
      ((R.iop C).m + ∑ d, (R.iop C).shape.nb d) +
      (2 * ((R.iop C).term.size (R.iop C).rounds + 1) +
        ((R.iop C).m + ∑ d, (R.iop C).shape.nb d) + 1) ≤
    2 * R.pos + 2 * R.kq + (R.keys - R.rounds)
  omega

include F in
/-- **The sealed round errors are within the configuration's bound** (`Sound.sealedError_le`,
`GrantedFacts.error_le`). -/
theorem maxError_le (C : R.ProofSystem) :
    maxError (R.sound C).sealedError ≤ (R.errorMax : ℝ≥0) / 2 ^ R.errorExp :=
  maxError_le_iff.2 ((R.sound C).sealedError_le (maxError_le_iff.1 (F.error_le C)))

/-- **The sealed knowledge error of the sealed argument is at most its classical extraction
error**: the `m` trees (`card_treeSig_sealed`), the sealed round errors within the configuration's
bound (`maxError_le`) and the digests' `k` bytes (`GrantedFacts.k_eq`). -/
theorem knowledgeErrorROMSealed_le_extractionErrorROM (C : R.ProofSystem) (t : ℕ) :
    knowledgeErrorROMSealed (baseSetting R F C).k t R.kq
        (Fintype.card (argument (setting R F C)).TreeSig) (maxError (R.sound C).sealedError) ≤
      extractionErrorROM R C t := by
  rw [ProofSystemTranscript.card_treeSig_sealed]
  show knowledgeErrorROMSealed (R.T C).k t R.kq (R.iop C).m (maxError (R.sound C).sealedError) ≤
    knowledgeErrorROMSealed R.k t R.kq (R.iop C).m ((R.errorMax : ℝ≥0) / 2 ^ R.errorExp)
  rw [F.k_eq C]
  exact knowledgeErrorROMSealed_mono le_rfl (maxError_le F C)

/-- **The sealed simulation-extraction error in the ROM is at most its value at the figures**: the
sealed simulator's queries within `simQueriesBound` (`simQueries_le`,
`SPBCS.knowledgeErrorROMSealed_mono_queries`), the `m` Merkle trees within `domains`
(`GrantedFacts.domains_le`), the sealed round errors within the configuration's bound
(`maxError_le`, `SPBCS.knowledgeErrorROMSealed_mono`) and the digests' `k` bytes
(`GrantedFacts.k_eq`). -/
theorem simExtractionErrorROM_le_atFigures (SF : R.SealedFacts) (C : R.ProofSystem) (tq Q : ℕ) :
    simExtractionErrorROM R F C tq Q ≤ simExtractionErrorROMAtFigures R F tq Q := by
  have hq := simQueries_le F SF C
  have hm := F.domains_le C
  show knowledgeErrorROMSealed (R.T C).k (tq + Q * simQueries R F C) (R.kq + 1) (R.iop C).m
      (maxError (R.sound C).sealedError) ≤
    knowledgeErrorROMSealed R.k (tq + Q * simQueriesBound R F) (R.kq + 1) R.domains
      ((R.errorMax : ℝ≥0) / 2 ^ R.errorExp)
  rw [F.k_eq C]
  exact (knowledgeErrorROMSealed_mono hm (maxError_le F C)).trans
    (knowledgeErrorROMSealed_mono_queries (by gcongr))

end Sealed

open Common

/-! ## The five fact bundles at the sealed argument -/

/-- **The knowledge facts of the configuration's sealed argument** (`KnowledgeFacts` at
`Sealed.setting R F C`, the proofs `SealedProof`): in the QROM from the slot forms
(`onlineExtracts_toQVerifierSealed_slot`, `soundness_toQVerifierSealed_slot`) and in the ROM from
the sealed forms at the seal leaf (`onlineExtracts_toRVerifierSealed`,
`soundness_toRVerifierSealed`, `sealLeaf_sealLeaf`), at the budget `Sealed.queryBudget`, and the
configuration's error bounds at the sealed round errors (`Sealed.maxError_le`,
`Sealed.knowledgeErrorROMSealed_le_extractionErrorROM`). The quantum error is the configuration's
own (`extractionErrorQROM`); the classical error is the sealed one (`Sealed.extractionErrorROM`). -/
theorem KnowledgeFacts.sealed (R : Configuration) (F : R.GrantedFacts) (SF : R.SealedFacts)
    (C : R.ProofSystem) :
    KnowledgeFacts R (Sealed.setting R F C) (argument (Sealed.setting R F C)).SealedProof R.kq
      (Sealed.verifierQROM R F C) (Sealed.verifierROM R F C) (Sealed.extractor R C)
      (maxError (R.sound C).sealedError)
      (extractionErrorQROM R F C) (Sealed.extractionErrorROM R C) where
  knowledge 𝒢 := onlineExtracts_toQVerifierSealed_slot (z := (R.iop C).sealLeaf)
    ((R.sound C).causal_rbr_sealed.mapWit F.witnessMap_mem) (Sealed.queryBudget F SF C) 𝒢
  soundness 𝒜 := soundness_toQVerifierSealed_slot (z := (R.iop C).sealLeaf)
    (E := Sealed.extractor R C)
    ((R.sound C).causal_rbr_sealed.mapWit F.witnessMap_mem) (Sealed.queryBudget F SF C) 𝒜
  knowledgeROM 𝒢 := (onlineExtracts_toRVerifierSealed (R.iop C).sealLeaf_sealLeaf
    ((R.sound C).causal_rbr_sealed.mapWit F.witnessMap_mem) (Sealed.queryBudget F SF C) 𝒢).mono
    le_rfl (Sealed.knowledgeErrorROMSealed_le_extractionErrorROM F C _)
  soundnessROM 𝒜 := (soundness_toRVerifierSealed (E := Sealed.extractor R C)
    (R.iop C).sealLeaf_sealLeaf
    ((R.sound C).causal_rbr_sealed.mapWit F.witnessMap_mem) (Sealed.queryBudget F SF C) 𝒜).trans
    (Sealed.knowledgeErrorROMSealed_le_extractionErrorROM F C _)
  knowledgeError_le t := by
    rw [ProofSystemTranscript.card_treeSig_sealed]
    exact (Configurations.knowledgeError_le (k := (R.T C).k)
      (e := fsExtraBytes + (R.T C).maxGrant) (t := t + R.kq) (D := max 2 (R.iop C).m + 1)
      F.kq_le le_rfl (Sealed.maxError_le F C)).trans_eq (by rw [F.k_eq C])
  errQ_mono := by
    intro a b h
    exact knowledgeErrorQROM_mono R F C (Nat.add_le_add_right h _)
  errR_mono := Sealed.extractionErrorROM_mono C

/-- **The completeness facts of the configuration's sealed argument** (`CompletenessFacts` at
`Sealed.setting R F C`): the sealed verifier rejects the honest sealing of the honest proof with
probability at most the completeness error (`sealedCompleteness_acceptsSealed`), completeness in
the ROM and the QROM against adversaries choosing the statement (`sealedCompleteROM`,
`sealedCompleteQROM`), the overrun of the unsealed setting (`overrun_sealed`) and the key
collisions of one chain input more (`keyCollisionBound_sealed`, `SealedFacts.keys_lt`), and the
search failure of the unsealed setting (`searchFailure_sealed`). -/
theorem CompletenessFacts.sealed (R : Configuration) (F : R.GrantedFacts) (SF : R.SealedFacts)
    (C : R.ProofSystem) :
    CompletenessFacts R F (Sealed.setting R F C) (Sealed.Rejects R F C)
      (Sealed.honestProof R F C)
      (fun {_} {_} H => (R.T C).sealedProver R.kS (F.hb C) (Sealed.proofFormat R F C)
        (baseSealedHonest (honestProver R F C H)))
      (Sealed.coinLaw R F C)
      (Sealed.verifierROM R F C) (Sealed.verifierQROM R F C) (Sealed.claimOf R F C) where
  complete := by
    intro Inp relH H r s y hy
    rcases r with ⟨σ, c, ν⟩
    have h := ProofSystemTranscript.sealedCompleteness_acceptsSealed (honestProver R F C H)
      (SF.errorBound C H) c s y (ν ∘ Pos.withGrinding (R.iop C).sealedGrind (Sealed.setting R F C))
      σ hy
    rwa [ROM.probUniform_unit_prod] at h
  overrun_le := (ProofSystemTranscript.overrun_sealed (R.T C) R.kS (F.hb C)).trans_le
    (Common.overrun_le R F C)
  keyCollision_le := by
    show _ ≤ SPBCS.keyCollision R.keys R.k
    rw [ProofSystemTranscript.keyCollisionBound_sealed, ← F.k_eq C]
    exact SPBCS.keyCollision_mono (SF.keys_lt C (F.hb C)) _
  searchFailure_le := (ProofSystemTranscript.searchFailure_sealed (R.T C) R.kS (F.hb C)).trans_le
    (F.searchFailure_le C)
  kS_eq := rfl
  completeROM H := ProofSystemTranscript.sealedCompleteROM (honestProver R F C H)
    (SF.errorBound C H) (Sealed.proofFormat R F C) R.kq
  completeQROM H := ProofSystemTranscript.sealedCompleteQROM (honestProver R F C H)
    (SF.errorBound C H) (Sealed.proofFormat R F C) R.kq

open Classical in
/-- **The privacy facts of the configuration's sealed argument** (`PrivacyFacts` at
`Sealed.setting R F C`, the proof law on sealed proofs `sealedProofLaw`): from the sealed
zero-knowledge and witness-indistinguishability theorems (`sealedEverlastingZeroKnowledge` and its
companions) at the honest prover's completeness error (`SealedFacts.errorBound`), and the sealed
setting's figures (`overrun_sealed`, `keyCollisionBound_sealed`, `card_pos_sealed`). -/
theorem PrivacyFacts.sealed (R : Configuration) (F : R.GrantedFacts) (SF : R.SealedFacts)
    (C : R.ProofSystem) :
    PrivacyFacts R F (Sealed.setting R F C)
      (fun {_} {_} H => (R.T C).sealedProver R.kS (F.hb C) (Sealed.proofFormat R F C)
        (baseSealedHonest (honestProver R F C H)))
      (Sealed.coinLaw R F C)
      (Sealed.simulator R F C)
      (fun {_} {_} H {_} D => (R.T C).sealedProver R.kS (F.hb C) (Sealed.proofFormat R F C)
        (drawProver (baseSealedHonest (honestProver R F C H)) D.draw))
      (fun H => (argument (Sealed.setting R F C)).sealedProofLaw
        ((R.T C).sealedProver R.kS (F.hb C) (Sealed.proofFormat R F C)
          (baseSealedHonest (honestProver R F C H))) (Sealed.coinLaw R F C H)) where
  zeroKnowledge := by
    intro Inp relH H X' W' _ _ _ _ fx fw
    exact .of_everlastingZeroKnowledge
      (ProofSystemTranscript.sealedEverlastingZeroKnowledge (honestProver R F C H)
        (SF.errorBound C H) (Sealed.proofFormat R F C) fx fw)
  zeroKnowledgeOfSampler := by
    intro Inp relH H U D relU η hD
    exact ProofSystemTranscript.sealedZeroKnowledgeOfSampler (honestProver R F C H)
      (SF.errorBound C H) (Sealed.proofFormat R F C) D hD
  zeroKnowledgeROM H := ProofSystemTranscript.sealedEverlastingZeroKnowledgeROM
    (honestProver R F C H) (SF.errorBound C H) (Sealed.proofFormat R F C)
  zeroKnowledgeQueryCounted := by
    intro Inp relH H X' W' _ _ _ _ fx fw
    exact .of_zeroKnowledge
      (ProofSystemTranscript.sealedZeroKnowledgeQuery (honestProver R F C H)
        (SF.errorBound C H) (Sealed.proofFormat R F C) fx fw)
  zeroKnowledgeROMQuery H := by
    unfold NARG.ROM.ZeroKnowledgeOn
    exact ProofSystemTranscript.sealedZeroKnowledgeROM (honestProver R F C H)
      (SF.errorBound C H) (Sealed.proofFormat R F C)
  witnessIndist H eX eW Q ℓ := ProofSystemTranscript.sealedWitnessIndistinguishable
    (honestProver R F C H) (SF.errorBound C H) (Sealed.proofFormat R F C) eX eW Q ℓ
  overrun_le := (ProofSystemTranscript.overrun_sealed (R.T C) R.kS (F.hb C)).trans_le
    (Common.overrun_le R F C)
  keyCollision_le := by
    show _ ≤ SPBCS.keyCollision R.keys R.k
    rw [ProofSystemTranscript.keyCollisionBound_sealed, ← F.k_eq C]
    exact SPBCS.keyCollision_mono (SF.keys_lt C (F.hb C)) _
  kS_eq := rfl
  kN_eq := by
    change 2 * (R.T C).k = _
    rw [F.k_eq C]
  card_pos := ProofSystemTranscript.card_pos_sealed.trans (F.pos_eq C)

open Classical in
/-- **The QROM simulation-extraction facts of the configuration's sealed argument**
(`SimExtractionFacts` at the sealed verifier as a claim check, `claimCheckSealed`, and the sealed
simulator run through `queryEncoding`, `Sealed.simulatorQROM`): from the sealed setting's forms
at the slot constant (`sealedWeakOnlineSimulationExtractable`, `sealedSimulationSoundExtractable`,
`sealedSimulationSoundExtractableSimOracle`) at the budget `Sealed.queryBudget`, and the sealed
simulator's queries within `simQueriesBound` (`Sealed.simQueries_le`,
`knowledgeError_le_simExtractionErrorQROMAtFigures`). -/
theorem SimExtractionFacts.sealed (R : Configuration) (F : R.GrantedFacts) (SF : R.SealedFacts)
    (C : R.ProofSystem) :
    SimExtractionFacts R F
      (fun ε => ((argument (Sealed.setting R F C)).claimCheckSealed (R.iop C).sealLeaf
        ((R.T C).sealedQueries R.kS (F.hb C))).WeakOnlineSimulationExtractable
        (argument (Sealed.setting R F C)) R.rel (Sealed.extractor R C) R.kq
        (Sealed.simulatorQROM R F C) ε)
      (fun ε => ((argument (Sealed.setting R F C)).claimCheckSealed (R.iop C).sealLeaf
        ((R.T C).sealedQueries R.kS (F.hb C))).SimulationSoundExtractableFresh
        (argument (Sealed.setting R F C)) R.rel (Sealed.extractor R C) R.kq
        (Sealed.simulatorQROM R F C) ε)
      (fun ε => ((argument (Sealed.setting R F C)).claimCheckSealed (R.iop C).sealLeaf
        ((R.T C).sealedQueries R.kS (F.hb C))).SimulationSoundExtractableSimOracle SealedProof.proof
        R.rel (Sealed.extractor R C) R.kq (Sealed.simulatorQROM R F C) ε)
      (Sealed.simExtractionErrorQROM R F C) (Sealed.simExtractionErrorSimOracle R F C) where
  weakOnline := by
    have h := ProofSystemTranscript.sealedWeakOnlineSimulationExtractable (SD := R.sim C)
      (hf := Sealed.proofFormat R F C) (Sd := R.sound C) (hg := F.witnessMap_mem)
      (Sealed.queryBudget F SF C)
    exact h
  weakOnline_mono := by
    intro ε ε' hε h
    exact h.mono hε
  errSE_le_atFigures tq Q :=
    knowledgeError_le_simExtractionErrorQROMAtFigures R F C (Sealed.simQueries_le F SF C)
      (Sealed.maxError_le F C) tq Q
  unruh := by
    have h := ProofSystemTranscript.sealedSimulationSoundExtractable (SD := R.sim C)
      (hf := Sealed.proofFormat R F C) (Sd := R.sound C) (hg := F.witnessMap_mem)
      (Sealed.queryBudget F SF C)
    exact h
  unruhSimOracle := by
    have h := ProofSystemTranscript.sealedSimulationSoundExtractableSimOracle
      (SD := R.sim C) (hf := Sealed.proofFormat R F C) (Sd := R.sound C) (hg := F.witnessMap_mem)
      (Sealed.queryBudget F SF C)
    exact h

open Classical in
/-- **The ROM simulation-extraction facts of the configuration's sealed argument**
(`SimExtractionROMFacts` at the sealed verifier as a claim check, `claimCheckSealed`, and the
sealed simulator `Sealed.simulator`): from the sealed setting's form
(`sealedWeakOnlineSimulationExtractableROM`) at the budget `Sealed.queryBudget`, at the error
`Sealed.simExtractionErrorROM` and the figure `Sealed.simExtractionErrorROMAtFigures`
(`Sealed.simExtractionErrorROM_le_atFigures`). -/
theorem SimExtractionROMFacts.sealed (R : Configuration) (F : R.GrantedFacts) (SF : R.SealedFacts)
    (C : R.ProofSystem) :
    SimExtractionROMFacts
      (fun ε => ((argument (Sealed.setting R F C)).claimCheckSealed (R.iop C).sealLeaf
        ((R.T C).sealedQueries R.kS (F.hb C))).WeakOnlineSimulationExtractableROM
        (argument (Sealed.setting R F C)) R.rel (Sealed.extractor R C) R.kq
        (Sealed.simulator R F C).prog (Sealed.simQueries R F C) ε)
      (Sealed.simExtractionErrorROM R F C) (Sealed.simExtractionErrorROMAtFigures R F) where
  weakOnline := by
    have h := ProofSystemTranscript.sealedWeakOnlineSimulationExtractableROM (SD := R.sim C)
      (hf := Sealed.proofFormat R F C) (Sd := R.sound C) (hg := F.witnessMap_mem)
      (Sealed.queryBudget F SF C)
    exact h
  weakOnline_mono := by
    intro ε ε' hε h
    exact h.mono hε
  errSE_le_atFigures := Sealed.simExtractionErrorROM_le_atFigures F SF C

end GordieHowe.Configuration
