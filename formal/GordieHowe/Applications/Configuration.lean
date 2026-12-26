-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.Transcript.MergeGuarantees
public import GordieHowe.ProofSystem.Program.Transcript.GrantedLoads
public import GordieHowe.Applications.Configuration.Instantiate
public import GordieHoweNative.Language.ProofForms

@[expose] public section

/-!
# The configurations under spBCS, generically

A configuration with forked domains (`GordieHowe.RealizedProgram.ProofSystem.IOP`) is compiled by spBCS
at its spBCS setting (`GordieHowe.SPBCS.ProofSystemTranscript.setting`). Its headline statements
are the statements of that setting (`GordieHowe/ProofSystem/Program/Transcript/MergeSetting.lean`,
`GordieHowe/SPBCS/CompleteAdaptive.lean`) at the configuration's IOP, transcript, salt
length, relations, honest prover and figures, with the figures' side conditions discharged once.

This module states them once, generically:

* `GordieHowe.Configuration`: the data of a configuration (the type of proof systems its code is generic over, the IOP, its soundness
  data, its transcript, the Fiat–Shamir salt length, the relation and the witness map,
  the honest prover and its completeness error as type families, the fixed honest strategy, and the
  figures: rounds, Chernoff exponent and point, leaves, queried leaves, verifier queries, the
  largest round error, the domains' bound, query caps, positions and the digest length);
* `GordieHowe.Configuration.GrantedFacts`: the facts the generic proofs use, and `GordieHowe.Configuration.Facts`, the form
  of a configuration without granted points, which extends it. Among them are the witness map
  into the relation (`witnessMap_mem`), from which the knowledge guarantees of the end-to-end
  theorem follow (`GrantedFacts.knowledge`), and the guarantees of the end-to-end theorem at the
  configuration's IOP (`e2e`), which a configuration proves as an instance of the proof system's
  end-to-end theorem (`GordieHowe.RealizedProgram.ProofSystem.FieldBranches.e2e`, paper
  `thm:e2e`); every headline follows from them and the figures;
* the templates (`@[config_template]`, `GordieHowe/Applications/Configuration/Instantiate.lean`) in
six families:
  `Common` (the setting, the extractor, the knowledge errors, the verifiers, the honest prover and
  the headlines every configuration has), `GordieHowe.Configuration.SimExtractionROM` (weak online
  simulation extractability in the ROM),
  `GordieHowe.Configuration.ZeroKnowledgeROM` (query-counted zero knowledge in the ROM, the
  ROM parameters' form), `GordieHowe.Configuration.ZeroKnowledgeQROM` (query-counted zero knowledge
  in the QROM, the QROM parameters' form), `GordieHowe.Configuration.AdaptiveCompleteness` (adaptive
  completeness) and `GordieHowe.Configuration.PaperRelation` (the honest inputs and the completeness
  of the pairs of a relation within the configuration's relation, `GordieHowe.Configuration.HonestOf`).

The definitions that only read a setting (`Common.Oracle`, `Common.argument`, the adversary
classes, the online extractors) are generic over the setting `S`, and the headline theorems are
generic over the argument: its setting, proof type, verifiers, extractor, honest prover, simulator
and errors are parameters. Each headline reads one of five hypotheses on them,
`GordieHowe.Configuration.KnowledgeFacts`, `GordieHowe.Configuration.CompletenessFacts`,
`GordieHowe.Configuration.PrivacyFacts` (zero knowledge and witness indistinguishability),
`GordieHowe.Configuration.SimExtractionFacts` (QROM simulation extraction) and
`GordieHowe.Configuration.SimExtractionROMFacts` (ROM simulation extraction), and only the
components that hypothesis is about. The configuration's own argument at its seal form
(`Configuration.sealing`) proves each: `KnowledgeFacts.published` and its companions at an
unsealed configuration (their hypothesis `R.sealing = .unsealed`), `KnowledgeFacts.sealed` and its
companions at a sealed one (`GordieHowe/Applications/Configuration/Sealed.lean`, through
`SealedFacts.sealing_eq`). A configuration so has the facts of one argument only, the one its seal
form names.

A configuration instantiates the templates with `instantiate_config N from [families]
(C : P) => (R := R) (F := F) (C := C) (S := setting R F C)
(Pf := (argument (setting R F C)).NIProof) (E := extractor R F C)
(knowledgeFacts := KnowledgeFacts.published R F C rfl)
(completenessFacts := CompletenessFacts.published R F C rfl)
(privacyFacts := PrivacyFacts.published R F C rfl)
(simExtractionFacts := SimExtractionFacts.published R F C rfl)
(simExtractionROMFacts := SimExtractionROMFacts.published R F C rfl) at p`, where `R` is its
record (`rfl` its seal form `.unsealed`), `F` its facts (`Facts` coerced to `GrantedFacts`), `P`
the type of its proof systems and `p` its proof system; the instances' statements show the
configuration's own definitions and figures. A configuration whose record depends on data (the
ring configurations' signer) instantiates them under one more binder,
`instantiate_config N from [families] {x : X} (C : P) => (R := R x) (F := F x) … at p`.

The fact `GordieHowe.SPBCS.ProofSystemTranscript.overrun_le_at_granted` (the overrun when rounds are granted extra
stream bytes) is generic in the IOP and stated here, before the record.
-/

namespace GordieHowe.SPBCS.ProofSystemTranscript

open IOP IOP.ProtocolSpec IOP.SPTerm SPBCS GordieHowe.SPBCS GordieHowe.QROM

variable {Stmt W : Type} {rel : Set (Stmt × W)} {C : RealizedProgram.ProofSystem.IOP Stmt W rel}
  {T : ProofSystemTranscript C} {kS : ℕ}

/-- **The overrun of the spBCS setting at a Chernoff exponent `E` with granted points**: when
every round's load passes the test `2^-E` at a point `z` on `k + fsExtraBytes` bytes plus its grant
(`SpecReaders.AllGranted`), the overrun is at most the round count over `2^E`. -/
theorem overrun_le_at_granted (hb : T.MergeBounds kS) (z : ℝ) (E : ℕ)
    (h : ∀ j, (T.readers j).AllGranted fun g L =>
      Configurations.PassesChernoff z ((1 / 2) ^ E) (T.k + Configurations.fsExtraBytes + g) L) :
    (T.model kS hb).overrun ≤ (∑ q : C.shape.term.Leaf, C.rounds q.label : ℕ) / 2 ^ E := by
  have hc := card_chIdx_le (C := C)
  calc (T.model kS hb).overrun
      = ∑ c : ChIdx C.P C.term, (C.samplersOf T.readers T.k (Configurations.fsExtraBytes + T.maxGrant) T.stream
          c.leaf.label c.idx).rejectionProb :=
        Finset.sum_congr rfl fun c _ => by rw [sampler_model hb]; rfl
    _ ≤ ∑ _c : ChIdx C.P C.term, ENNReal.ofReal ((1 / 2) ^ E) := by
        refine Finset.sum_le_sum fun c _ => ?_
        have hc' : Configurations.PassesChernoff z ((1 / 2) ^ E) (T.stream c.leaf.label c.idx)
            ((T.readers c.leaf.label) c.idx).load := h c.leaf.label c.idx
        unfold RealizedProgram.ProofSystem.IOP.samplersOf
        rw [SpecReaders.sampler_rejectionProb _ (stream_le hb.toBounds c.leaf.label c.idx)]
        exact ((T.readers c.leaf.label c.idx).failProb_le hc'.one_le hc'.pow_lt _ _).trans
          (ENNReal.ofReal_le_ofReal hc'.bound_le)
    _ = Fintype.card (ChIdx C.P C.term) * ENNReal.ofReal ((1 / 2) ^ E) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ _ := by
        rw [Configurations.nat_mul_ofReal_pow]
        exact ENNReal.div_le_div_right (by exact_mod_cast hc) _

end GordieHowe.SPBCS.ProofSystemTranscript

namespace GordieHowe.Configuration

open IOP IOP.ProtocolSpec IOP.SPTerm GordieHowe.SPBCS GordieHowe.SPBCS GordieHowe.QROM SPBCS.Configurations
open scoped NNReal ENNReal

/-- **The data of a configuration under spBCS**: the type of proof systems its code is generic
over, the IOP, its soundness data and transcript, the Fiat–Shamir salt length, the
relation and the witness map, the honest prover and its completeness error as type families, the
fixed honest strategy, and the figures. Every field is data; the facts the generic proofs use are
`Configuration.GrantedFacts`. -/
@[config_record]
structure _root_.GordieHowe.Configuration.{u} where
  /-- The proof systems the configuration's code is generic over (the program's
  `RealizedProgram.ProofSystem`, a `Type 1`). Its definitions take one and read it at run time; its
  statements are instantiated at the configuration's proof system (`instantiate_config … at`). -/
  ProofSystem : Type u
  /-- The statements. -/
  Stmt : Type
  /-- The decision of equality of statements: the database extractor (`SPBCS.dbExtract`) reads
  the recorded inputs whose statement is the one it extracts at. -/
  [decEq : DecidableEq Stmt]
  /-- The witnesses of the IOP's relation. -/
  IopWit : Type
  /-- The IOP's relation. -/
  iopRel : Set (Stmt × IopWit)
  /-- The multi-circuit IOP with forked domains at a proof system. -/
  iop : ProofSystem → RealizedProgram.ProofSystem.IOP Stmt IopWit iopRel
  /-- Its soundness data. -/
  sound : ∀ C, (iop C).Sound
  /-- Its transcript: label, digests, codecs and challenge readers. -/
  T : ∀ C, ProofSystemTranscript (iop C)
  /-- The Fiat–Shamir salt length in bytes. -/
  kS : ℕ
  /-- The witnesses of the relation. -/
  Wit : Type
  /-- The relation the argument is about (the paper's relation in `thm:e2e`). -/
  rel : Set (Stmt × Wit)
  /-- The witness map from the IOP's witnesses to the relation's, applied by the extractor. -/
  witnessMap : Stmt → IopWit → Wit
  /-- The valuations the honest strategies are stated over. -/
  Val : Type
  /-- The honest strategies on honest inputs `Inp` related to valuations by `relH`. -/
  Strategy : (Inp : Type) → Set (Val × Inp) → Type
  /-- The honest relation at the statements, from the strategy's relation at the valuations. -/
  hrel : {Inp : Type} → Set (Val × Inp) → Set (Stmt × Inp)
  /-- The simulator data of the IOP: data apart from the honest prover and the soundness data. -/
  sim : ∀ C, (iop C).SimData
  /-- The honest prover of the IOP at a strategy, simulated by `sim`. -/
  honest : ∀ C {Inp : Type} {relH : Set (Val × Inp)}, Strategy Inp relH →
    (iop C).Honest (sim C) Inp (hrel relH)
  /-- The completeness error of a strategy (the paper's `errc`): the summed probabilities of its
  completeness events. -/
  err : ∀ {Inp : Type} {relH : Set (Val × Inp)}, Strategy Inp relH → ℝ≥0
  /-- The honest inputs of the fixed honest strategy. -/
  HonestIn : Type
  /-- The relation of the fixed honest strategy at the valuations. -/
  relH : Set (Val × HonestIn)
  /-- The fixed honest strategy. -/
  strategy : Strategy HonestIn relH
  /-- The statement of an honest input of the fixed strategy. -/
  stmtOfHonest : HonestIn → Stmt
  /-- A default witness of the IOP's relation (for the extractor's failure output). -/
  inh : Inhabited IopWit
  /-- The bound on the rounds of the composite. -/
  rounds : ℕ
  /-- The bound on the chain inputs of the honest prover (`SPBCS.keyCount`): one per round of the
  composite and one per further attempt of its search. -/
  keys : ℕ
  /-- The bound on the probability that the honest prover's search fails (`SPBCS.searchFailure`). -/
  searchFailure : ℝ≥0∞
  /-- The Chernoff exponent of every round's load: each round's stream overruns with probability at
  most `2^-chernoff`. -/
  chernoff : ℕ
  /-- The numerator of the point `zNum / zDen` at which every round's load passes the Chernoff
  test. -/
  zNum : ℕ
  /-- The denominator of that point. -/
  zDen : ℕ
  /-- The bound on the leaves of every domain's tree. -/
  N : ℕ
  /-- The bound on the leaves the verifier queries. -/
  nq : ℕ
  /-- The bound on the verifier's queries on accepting runs. -/
  kq : ℕ
  /-- The numerator of the bound on the largest round error. -/
  errorMax : ℕ
  /-- The exponent of the denominator of the bound on the largest round error. -/
  errorExp : ℕ
  /-- The numerator of the bound on the sum of the round errors, at denominator `2^errorExp`. -/
  errorSum : ℕ
  /-- The bound on the domains of every proof system's IOP, one Merkle tree each. -/
  domains : ℕ
  /-- The query cap of the quantum headlines (`2^40` at the ROM parameters, `2^100` at the QROM
  parameters). -/
  qQ : ℕ
  /-- The query cap of the classical headlines. -/
  qR : ℕ
  /-- The positions: the leaves of all trees. -/
  pos : ℕ
  /-- The digest length in bytes. -/
  k : ℕ
  /-- The argument form: whether the proof carries a seal over the domains' joins. The unsealed
  argument's facts (`KnowledgeFacts.published` and its companions) are stated at `.unsealed`, the
  sealed argument's (`KnowledgeFacts.sealed` and its companions) at `.sealed`. -/
  sealing : RealizedProgram.SealForm

attribute [instance] Configuration.decEq Configuration.inh

section

variable (R : Configuration)

/-- **The proof bound of the zero-knowledge games**: the larger of the tree bound `N` and the
query bound `nq`, at least the leaves of every tree and the opened leaves. -/
@[config_reduce]
abbrev proofBound : ℕ := max R.N R.nq

/-- **The facts of a configuration the generic proofs use**: the setting's facts, the guarantees
of the end-to-end theorem at the configuration's IOP, the figures' bounds and the honest prover's
facts, every round's load at its own stream length (`k + fsExtraBytes` plus its grant,
`SpecReaders.AllGranted`). A configuration without granted points states `Facts`, which this
extends. -/
structure GrantedFacts : Prop where
  /-- The facts every spBCS setting is built from. -/
  hb : ∀ C, (R.T C).MergeBounds R.kS
  /-- **The end-to-end theorem** (paper `thm:e2e`) at every honest strategy, with the strategy's
  completeness error (an instance of `RealizedProgram.ProofSystem.FieldBranches.e2e`). -/
  e2e : ∀ C {Inp : Type} {relH : Set (R.Val × Inp)} (H : R.Strategy Inp relH)
    {kq : ℕ} (hkq : (R.T C).QueryBudget R.kS (hb C) kq) (hf : (R.T C).ProofFormat R.kS (hb C) R.proofBound),
    (R.T C).Guarantees R.kS (hb C) (R.sound C) R.rel R.witnessMap hkq hf (R.honest C H) (R.err H)
  /-- The witness map sends the IOP's relation into the relation. -/
  witnessMap_mem : ∀ x w, (x, w) ∈ R.iopRel → (x, R.witnessMap x w) ∈ R.rel
  /-- The composite has at most `rounds` rounds. -/
  rounds_le : ∀ C, ∑ q : (R.iop C).shape.term.Leaf, (R.iop C).rounds q.label ≤ R.rounds
  /-- The honest prover has at most `keys` chain inputs. -/
  keys_le : ∀ C, ((R.T C).model R.kS (hb C)).keyCount ≤ R.keys
  /-- The honest prover's search fails with probability at most `searchFailure`. -/
  searchFailure_le : ∀ C, ((R.T C).model R.kS (hb C)).searchFailure ≤ R.searchFailure
  /-- Every round's load passes the Chernoff test `2^-chernoff` at the point `zNum / zDen` on the
  round's own stream length, `k + fsExtraBytes` plus its grant. -/
  loadsGranted : ∀ C j, ((R.T C).readers j).AllGranted fun g L =>
    PassesChernoff ((R.zNum : ℝ) / R.zDen) ((1 / 2) ^ R.chernoff) ((R.T C).k + fsExtraBytes + g) L
  /-- Every domain's tree has at most `N` leaves. -/
  leaves_le : ∀ C d, ((R.iop C).oracle d).nLeaves ≤ R.N
  /-- The verifier queries at most `nq` leaves. -/
  queries_le : ∀ C ch, ((R.iop C).queryList ch).length ≤ R.nq
  /-- `kq` bounds the count of `length_queries_le`: two per round, one per branch and
  `1 + log₂ (2N)` per queried leaf. -/
  kq_ge : ∀ C, 2 * R.rounds + ∑ d, (R.iop C).shape.nb d + R.nq * (1 + Nat.log 2 (2 * R.N)) ≤ R.kq
  /-- The verifier makes at most `2^16` queries. -/
  kq_le : R.kq ≤ 2 ^ 16
  /-- The largest round error is at most `errorMax / 2^errorExp`. -/
  error_le : ∀ C, maxError (R.sound C).error ≤ (R.errorMax : ℝ≥0) / 2 ^ R.errorExp
  /-- The round errors sum to at most `errorSum / 2^errorExp`. -/
  errorSum_le : ∀ C, ∑ c, (R.sound C).error c ≤ (R.errorSum : ℝ≥0) / 2 ^ R.errorExp
  /-- The bound on the sum is at most `rounds` largest. -/
  errorSum_le_rounds : R.errorSum ≤ R.rounds * R.errorMax
  /-- Every proof system's IOP has at most `domains` domains. -/
  domains_le : ∀ C, (R.iop C).m ≤ R.domains
  /-- The trees have `pos` leaves in all. -/
  pos_eq : ∀ C, ∑ d, ((R.iop C).oracle d).nLeaves = R.pos
  /-- The transcript's digests have `k` bytes. -/
  k_eq : ∀ C, (R.T C).k = R.k
  /-- The fixed honest strategy has no completeness error. -/
  exact : R.err R.strategy = 0
  /-- An honest input of the fixed strategy is honest at its statement. -/
  stmtOfHonest_mem : ∀ y, (R.stmtOfHonest y, y) ∈ R.hrel R.relH

/-- **The facts of a configuration without granted points**: `GrantedFacts` with every round's
load passing the Chernoff test on `k + fsExtraBytes` bytes (`loads`), which a grant keeps
(`PassesChernoff.anti`, `SpecReaders.AllGranted.of_allLoads`). -/
structure Facts : Prop extends R.GrantedFacts where
  /-- Every round's load passes the Chernoff test `2^-chernoff` at the point `zNum / zDen`. -/
  loads : ∀ C j, ((R.T C).readers j).AllLoads
    (PassesChernoff ((R.zNum : ℝ) / R.zDen) ((1 / 2) ^ R.chernoff) ((R.T C).k + fsExtraBytes))
  loadsGranted := fun C j => SpecReaders.AllGranted.of_allLoads
    (fun _ _ h => h.anti (Nat.le_add_right _ _)) (loads C j)

variable {R} in
/-- **The end-to-end theorem, knowledge soundness** (paper `thm:e2e`(2)) at every query budget
of the spBCS verifier, for the relation at the extractor's witness read by `witnessMap`:
`SPBCS.ProofSystemTranscript.knowledgeGuarantees` at the soundness data and
`GrantedFacts.witnessMap_mem`. -/
theorem GrantedFacts.knowledge (F : R.GrantedFacts) (C : R.ProofSystem) {kq : ℕ}
    (hkq : (R.T C).QueryBudget R.kS (F.hb C) kq) :
    (R.T C).KnowledgeGuarantees R.kS (F.hb C) (R.sound C) R.rel R.witnessMap hkq :=
  ProofSystemTranscript.knowledgeGuarantees (R.sound C) F.witnessMap_mem hkq

/-- The facts of a configuration without granted points are its facts. -/
instance {R : Configuration} : CoeOut R.Facts R.GrantedFacts :=
  ⟨Facts.toGrantedFacts⟩

variable {R} in
/-- **The composite of a configuration has at most `rounds` challenges**
(`SPBCS.card_chIdx_le_size`, `GrantedFacts.rounds_le`). -/
theorem GrantedFacts.card_chIdx_le_rounds (F : R.GrantedFacts) (C : R.ProofSystem) :
    Fintype.card (ChIdx (R.iop C).P (R.iop C).term) ≤ R.rounds :=
  (SPBCS.card_chIdx_le_size _ _).trans ((size_eq_sum _ _).trans_le (F.rounds_le C))

variable {R} in
/-- **The verifier's query figure exceeds the number of challenges** when the composite has a
round (`card_chIdx_le_rounds`, `GrantedFacts.kq_ge`). -/
theorem GrantedFacts.card_chIdx_add_one_le_kq (F : R.GrantedFacts) (C : R.ProofSystem)
    (h : 1 ≤ R.rounds) : Fintype.card (ChIdx (R.iop C).P (R.iop C).term) + 1 ≤ R.kq := by
  have h1 := F.card_chIdx_le_rounds C
  have h2 := F.kq_ge C
  omega

end

namespace Common

variable (R : Configuration) (F : R.GrantedFacts)

/-! ## The setting, the extractor and the verifiers -/

/-- The spBCS setting of the configuration's IOP without grinding
(`SPBCS.ProofSystemTranscript.setting` of its transcript at `kS`-byte salts), from which `setting`
is built. -/
@[config_template]
abbrev baseSetting (C : R.ProofSystem) :
    Setting (R.iop C).baseCausalIOP (R.iop C).merges (R.T C).k :=
  (R.T C).setting R.kS (F.hb C)

/-- **The spBCS setting of the configuration**: the grinding of the setting of its IOP without
grinding (`SPBCS.ProofSystemTranscript.grinding` of its transcript at `kS`-byte salts; ethSTARK
v1.2 §6.3), whose compiled model `argument (setting R F C)` is the paper's spBCS transformation of
the IOP with grinding. -/
@[config_template]
abbrev setting (C : R.ProofSystem) :
    (baseSetting R F C).model.Grinding (R.iop C).grind :=
  (R.T C).grinding R.kS (F.hb C)

/-- **The valuations of the configuration's program** (`Configuration.Val`): the values the honest
strategies are stated over. -/
@[config_template]
abbrev Valuation (_F : R.GrantedFacts) : Type :=
  R.Val

/-- **The honest strategies of the configuration** on honest inputs `Inp` related to valuations by
`relH` (`Configuration.Strategy`). -/
@[config_template]
abbrev HonestStrategy (_F : R.GrantedFacts) {Inp : Type} (relH : Set (Valuation R _F × Inp)) : Type :=
  R.Strategy Inp relH

section Argument

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  {Sx : Type} {tm : SPTerm ι} {I : SPIOP P tm Sx} {Mg : Merges tm} {kMin : ℕ}
  {γ : GrindRoles n} {F₀ : Setting I Mg kMin}

/-- **The random oracle of a setting** (`SPBCS.Setting.Oracle` of the setting `F₀` it grinds):
the functions from the setting's queries to its answers, the paper's `RO`. -/
@[config_template]
abbrev Oracle (_S : F₀.model.Grinding γ) : Type :=
  F₀.Oracle

/-- **The argument of a setting**: its compiled model (`SPBCS.Grinding.model`, the model with
grinding of the setting `F₀` it grinds), the paper's spBCS transformation of the IOP with
grinding. -/
@[config_template]
abbrev argument (S : F₀.model.Grinding γ) :=
  S.model

end Argument


/-- **The query phase of the configuration's setting**: the query phases of the setting without
grinding, with grinding (`SPBCS.Grinding.queries`), decided by the IOP's verifier through query
locality. -/
@[config_template]
abbrev queries (C : R.ProofSystem) :=
  (R.T C).queries R.kS (F.hb C)

/-- **The proof bound of the zero-knowledge games** (`Configuration.proofBound`): the larger of the
tree bound `N` and the query bound `nq`. -/
@[config_template]
abbrev proofBound (_F : R.GrantedFacts) : ℕ :=
  R.proofBound

/-- **The extractor of the statements**: the composite's extractor (`RealizedProgram.ProofSystem.IOP.extractor`), its
witness read by the witness map `witnessMap` (`CausalExtractor.mapWit`).

Running time: one run of the composite's extractor (the application phase's extraction from the
domains' commit phases) and one application of the witness map `witnessMap`, polynomial when it is (the
configurations' maps read the witness at the statement's values: one `ExpandA` and one `H(pk)` for
ML-DSA, the key's coefficients for Falcon). This running time is argued here, not proved in Lean. -/
@[config_template]
def extractor (_F : R.GrantedFacts) (C : R.ProofSystem) :
    CausalExtractor (R.iop C).P (R.iop C).term R.Stmt R.Wit :=
  (R.iop C).extractor.mapWit R.witnessMap

/-- **The extractor of the statements is the composite's**, its witness read by `witnessMap`. -/
theorem extractor_eq (C : R.ProofSystem) :
    extractor R F C = (R.iop C).extractor.mapWit R.witnessMap :=
  rfl

/-- **The decoding of the database extractor's queries**: the decoder of the chain inputs of the
setting (`SPBCS.MergeEncoding.decode` of the spBCS compiler's encoding), which the database
extractor applies to every transcript query of the database (`SPBCS.candidate`) and to every input
it reads behind a final digest (`SPBCS.resolveSink`). It parses the label, the salt, the statement
writes by the transcript's statement codec, and the chain contents by the write codecs.

Running time: one pass over the input's bytes, with one parse of each write by its codec, the
statement codec's parse included (for ML-DSA-44, one decision of `ExpandAWithin`: `16 · 336`
SHAKE128 candidates). This running time is argued here, not proved in Lean. -/
@[config_template]
def queryDecoder (C : R.ProofSystem) :=
  ((R.T C).model R.kS (F.hb C)).senc.decode

/-- **The quantum knowledge error of a proof system at `t` queries**:
`2^9/2^(4k) + 6 t² (errorMax/2^errorExp + (max 2 m + 1) t/2^(8k))`, `m` the domains of the proof
system's IOP (its Merkle trees). It bounds the spBCS knowledge error at the collision coefficient
of the flips by entry class (`SPBCS.condInstab_bad_le_slot`), term by term
(`Configurations.knowledgeError_le`, `GrantedFacts.kq_le`, `GrantedFacts.error_le`), and is at
most `knowledgeErrorQROMAtFigures` (`knowledgeErrorQROM_le_atFigures`). -/
@[config_template]
noncomputable abbrev knowledgeErrorQROM (_F : R.GrantedFacts) (C : R.ProofSystem) (t : ℕ) :
    ℝ≥0∞ :=
  2 ^ 9 / 2 ^ (4 * R.k) + 6 * (t : ℝ≥0∞) ^ 2 *
    ((((R.errorMax : ℝ≥0) / 2 ^ R.errorExp : ℝ≥0) : ℝ≥0∞) +
      (((max 2 (R.iop C).m + 1) * t : ℕ) : ℝ≥0∞) / 2 ^ (8 * R.k))

/-- **The quantum knowledge error at `t` queries at the configuration's figures**:
`2^9/2^(4k) + 6 t² (errorMax/2^errorExp + (max 2 domains + 1) t/2^(8k))`, `domains` the
configuration's bound on the domains of every proof system's IOP. At `t + kq` it bounds the paper's
`errks(t)` (`thm:e2e`(2)), the spBCS error `2 √(kq/2^(8(k + e))) + 6 (t + kq)² (errk + c' (t +
kq)/2^(8k))` (`SPBCS.knowledgeError_eq`), term by term (`Configurations.knowledgeError_le`): the
first term `2^9/2^(4k)` bounds `2 √(kq/2^(8(k + e)))` since `kq ≤ 2^16` (`GrantedFacts.kq_le`),
`errorMax/2^errorExp` bounds the largest round error `errk` (`GrantedFacts.error_le`), and
`max 2 domains + 1` bounds the collision coefficient `c' = max 2 m + 1` of the proof system's `m`
domains (`GrantedFacts.domains_le`). It bounds `knowledgeErrorQROM`
(`knowledgeErrorQROM_le_atFigures`). -/
@[config_template]
noncomputable abbrev knowledgeErrorQROMAtFigures (_F : R.GrantedFacts) (t : ℕ) : ℝ≥0∞ :=
  2 ^ 9 / 2 ^ (4 * R.k) + 6 * (t : ℝ≥0∞) ^ 2 *
    ((((R.errorMax : ℝ≥0) / 2 ^ R.errorExp : ℝ≥0) : ℝ≥0∞) +
      (((max 2 R.domains + 1) * t : ℕ) : ℝ≥0∞) / 2 ^ (8 * R.k))

/-- **The paper's classical knowledge error at `t` queries** (the adversary's and the verifier's),
at the configuration's figures: `t (errorMax/2^errorExp + (max 2 domains + 1) t/2^(8k))`, with
`domains` the configuration's bound on the domains of every proof system's IOP. -/
@[config_template]
noncomputable abbrev knowledgeErrorROMAtFigures (_F : R.GrantedFacts) (t : ℕ) : ℝ≥0∞ :=
  (t : ℝ≥0∞) * ((((R.errorMax : ℝ≥0) / 2 ^ R.errorExp : ℝ≥0) : ℝ≥0∞) +
    (((max 2 R.domains + 1) * t : ℕ) : ℝ≥0∞) / 2 ^ (8 * R.k))

/-- **The paper's quantum extraction error against `t`-query adversaries** (paper `thm:e2e`(2),
`errks(t)`): the quantum knowledge error at the configuration's figures at the adversary's and
the verifier's queries, `t + kq`. The extraction error of the knowledge-soundness theorems is at
most it (`extractionErrorQROM_le_atFigures`). -/
@[config_template]
noncomputable abbrev extractionErrorQROMAtFigures (t : ℕ) : ℝ≥0∞ :=
  knowledgeErrorQROMAtFigures R F (t + R.kq)

/-- **The quantum extraction error of a proof system against `t`-query adversaries**: the quantum
knowledge error of the proof system at the adversary's and the verifier's queries, `t + kq`, at
most the paper's `errks(t)` (`extractionErrorQROM_le_atFigures`). -/
@[config_template]
noncomputable abbrev extractionErrorQROM (C : R.ProofSystem) (t : ℕ) : ℝ≥0∞ :=
  knowledgeErrorQROM R F C (t + R.kq)

/-- **The paper's classical extraction error against `t`-query adversaries** (paper `thm:e2e`(2),
`errks^C(t)`): the classical knowledge error at the adversary's and the verifier's queries,
`t + kq`. The extraction error of the knowledge-soundness theorems is at most it
(`extractionErrorROM_le_atFigures`). -/
@[config_template]
noncomputable abbrev extractionErrorROMAtFigures (t : ℕ) : ℝ≥0∞ :=
  knowledgeErrorROMAtFigures R F (t + R.kq)

/-- **The classical knowledge error with the round errors and the collisions charged by entry
class, at a bound `σ / 2^errorExp` on the sum of the round errors**
(`SPBCS.knowledgeErrorROMTyped` at the digests' `k` bytes, the verifier's `kq` queries, the `m`
domains of the proof system's IOP, which are its Merkle trees, and the largest round error
`errorMax / 2^errorExp`): `t · errorMax/2^errorExp + σ/2^errorExp + errorMax/2^errorExp +
(t + kq)(max 2 m + 1)(t + kq)/2^(8k)` against `t`-query adversaries. -/
@[config_template]
noncomputable abbrev knowledgeErrorROMSum (_F : R.GrantedFacts) (C : R.ProofSystem) (σ t : ℕ) :
    ℝ≥0∞ :=
  SPBCS.knowledgeErrorROMTyped R.k t R.kq (R.iop C).m ((R.errorMax : ℝ≥0) / 2 ^ R.errorExp)
    ((σ : ℝ≥0) / 2 ^ R.errorExp)

/-- **The classical extraction error of a proof system against `t`-query adversaries**, with the
round errors and the collisions charged by entry class:
`knowledgeErrorROMSum` at the configuration's bound `errorSum` on the sum of the round errors,
that is `t · errorMax/2^errorExp + errorSum/2^errorExp + errorMax/2^errorExp +
(t + kq)(max 2 m + 1)(t + kq)/2^(8k)` with `m` the domains of the proof system's IOP. It is at most
the paper's expression `errks^C(t)` (`thm:e2e`(2)), `extractionErrorROMAtFigures t`
(`extractionErrorROM_le_atFigures`). -/
@[config_template]
noncomputable abbrev extractionErrorROM (C : R.ProofSystem) (t : ℕ) : ℝ≥0∞ :=
  knowledgeErrorROMSum R F C R.errorSum t

/-- **The classical extraction error is monotone in the adversary's queries**
(`SPBCS.knowledgeErrorROMTyped_mono_queries`). -/
@[config_template]
theorem extractionErrorROM_mono (C : R.ProofSystem) {t t' : ℕ} (ht : t ≤ t') :
    extractionErrorROM R F C t ≤ extractionErrorROM R F C t' :=
  SPBCS.knowledgeErrorROMTyped_mono_queries ht

/-- **The bound on the overrun** (paper `errov`): `rounds / 2^chernoff` (`overrun_le`). -/
@[config_template]
noncomputable abbrev overrunBound (_F : R.GrantedFacts) : ℝ≥0∞ :=
  (R.rounds : ℝ≥0∞) / 2 ^ R.chernoff

/-- **The bound on the key collisions** (paper `errkey`): `C(keys, 2)/2^(8k)`
(`SPBCS.keyCollision` at `keys` chain inputs and `k`-byte digests). -/
@[config_template]
noncomputable abbrev keyCollisionBound (_F : R.GrantedFacts) : ℝ≥0∞ :=
  SPBCS.keyCollision R.keys R.k

/-- **The bound on the search failure** of the honest prover: `searchFailure`. -/
@[config_template]
noncomputable abbrev searchFailureBound (_F : R.GrantedFacts) : ℝ≥0∞ :=
  R.searchFailure

/-- **The verifier's queries on accepting runs**: at most `kq`, two per round, one per branch and
`1 + log₂ (2N)` per queried leaf (`SPBCS.ProofSystemTranscript.length_queries_le`). -/
@[config_template]
theorem verifierQueries_le (C : R.ProofSystem) (x : R.Stmt) (h)
    (π : (argument (setting R F C)).NIProof)
    (hv : (argument (setting R F C)).Accepts h x π (queries R F C x)) :
    ((argument (setting R F C)).queries x π h (queries R F C x)).length ≤ R.kq := by
  refine ((R.T C).length_queries_le (F.hb C) (F.leaves_le C) (F.queries_le C) x h π
    hv).trans (le_trans ?_ (F.kq_ge C))
  have := F.rounds_le C
  omega

/-- **The spBCS verifier in the QROM**, at its `kq` queries. -/
@[config_template]
abbrev verifierQROM (C : R.ProofSystem) :=
  (R.T C).verifier R.kS (F.hb C) R.kq

/-- **The spBCS verifier in the ROM**, at `kq` queries. -/
@[config_template]
abbrev verifierROM (C : R.ProofSystem) :=
  (R.T C).verifierROM R.kS (F.hb C) R.kq

section Argument

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  {Sx : Type} {tm : SPTerm ι} {I : SPIOP P tm Sx} {Mg : Merges tm} {kMin : ℕ}
  {γ : GrindRoles n} {F₀ : Setting I Mg kMin}

/-- **The knowledge adversaries in the QROM** (paper `def:narg-ks`): the `t`-query adversaries of
`def:adversary` against the setting `S` that make no proof queries, whose output is a claim (a
statement and a proof in `Pf`) and an auxiliary output in `Zo`. -/
@[config_template]
abbrev KnowledgeAdversaryQROM (_S : F₀.model.Grinding γ) (Pf Zo : Type) (t : ℕ) :=
  F₀.QROMAdversary (Claim Sx Pf × Zo) t

/-- **The soundness adversaries in the QROM** (paper `def:narg-sound`): the `t`-query adversaries
of `def:adversary` against the setting `S` that make no proof queries, whose output is a claim with
a proof in `Pf`. -/
@[config_template]
abbrev SoundnessAdversaryQROM (_S : F₀.model.Grinding γ) (Pf : Type) (t : ℕ) :=
  F₀.QROMAdversary (Claim Sx Pf) t

/-- **The knowledge adversaries in the ROM** (paper `def:narg-ks`): the classical `t`-query
adversaries against the setting `S` that make no proof queries, whose output is a claim with a
proof in `Pf` and an auxiliary output in `Zo`. -/
@[config_template]
abbrev KnowledgeAdversaryROM (_S : F₀.model.Grinding γ) (Pf Zo : Type) (t : ℕ) :=
  F₀.ROMAdversary (Claim Sx Pf × Zo) t

/-- **The soundness adversaries in the ROM** (paper `def:narg-sound`): the classical `t`-query
adversaries against the setting `S` that make no proof queries, whose output is a claim with a
proof in `Pf`. -/
@[config_template]
abbrev SoundnessAdversaryROM (_S : F₀.model.Grinding γ) (Pf : Type) (t : ℕ) :=
  F₀.ROMAdversary (Claim Sx Pf) t

/-- **The online extractor in the QROM**: the database extractor at the causal extractor `E` on
the bits of the compressed oracle's database (`SPBCS.dbExtractBits`, `NARG.QROM.compressedExt`),
DFMS22's online extractor.

Running time: one read of the compressed oracle's register slots into a database
(`NARG.QROM.compressedExt`, `slotsDB`), one pass over the slots, and one run of
`SPBCS.dbExtractBits` at `E` on it (its Running time paragraph). This running time is
argued here, not proved in Lean. -/
@[config_template]
abbrev extractorQROM [DecidableEq Sx] (S : F₀.model.Grinding γ) {W : Type}
    (E : CausalExtractor (withGrindingP P γ) tm Sx W) :=
  NARG.QROM.compressedExt ((argument S).dbExtractBits E)

/-- **The online extractor in the ROM**: the database extractor at the causal extractor `E` on the
table of the lazily sampled oracle (`SPBCS.dbExtract`).

Running time: one run of `SPBCS.dbExtract` at `E` (its Running time paragraph). This running time
is argued here, not proved in Lean. -/
@[config_template]
abbrev extractorROM [DecidableEq Sx] (S : F₀.model.Grinding γ) {W : Type}
    (E : CausalExtractor (withGrindingP P γ) tm Sx W) :=
  (argument S).dbExtract E

end Argument

/-- **The overrun of the spBCS setting**: at most `rounds / 2^chernoff`
(`SPBCS.ProofSystemTranscript.overrun_le_at_granted`, every round's load within `2^-chernoff` on
its own stream length). -/
@[config_template]
theorem overrun_le (C : R.ProofSystem) :
    (argument (setting R F C)).overrun ≤ overrunBound R F :=
  ((R.T C).overrun_le_at_granted (F.hb C) _ R.chernoff (F.loadsGranted C)).trans
    (ENNReal.div_le_div_right (by exact_mod_cast F.rounds_le C) _)

/-- **The positions of the spBCS setting**: `pos`, the leaves of all trees
(`SPBCS.ProofSystemTranscript.card_pos`). -/
@[config_template]
theorem card_pos (C : R.ProofSystem) : Fintype.card (argument (setting R F C)).Pos = R.pos :=
  ((R.T C).card_pos (F.hb C)).trans (F.pos_eq C)

/-- **A composite has a round**: the prefix's first message. -/
theorem one_le_sum_rounds (C : R.ProofSystem) :
    1 ≤ ∑ q : (R.iop C).shape.term.Leaf, (R.iop C).rounds q.label :=
  (R.iop C).pos_rounds_pre.trans_le (Finset.single_le_sum
    (f := fun q : (R.iop C).shape.term.Leaf => (R.iop C).rounds q.label)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (R.iop C).preLeafT))

/-- **The quantum knowledge error is monotone in the query count.** -/
@[config_template]
theorem knowledgeErrorQROM_mono (C : R.ProofSystem) {t t' : ℕ} (h : t ≤ t') :
    knowledgeErrorQROM R F C t ≤ knowledgeErrorQROM R F C t' := by
  unfold knowledgeErrorQROM
  gcongr

/-- **The quantum knowledge error at the figures is monotone in the query count.** -/
@[config_template]
theorem knowledgeErrorQROMAtFigures_mono {t t' : ℕ} (h : t ≤ t') :
    knowledgeErrorQROMAtFigures R F t ≤ knowledgeErrorQROMAtFigures R F t' := by
  unfold knowledgeErrorQROMAtFigures
  gcongr

/-- **The quantum knowledge error is at most its value at the figures**: the proof system's
`m` domains are at most `domains` (`GrantedFacts.domains_le`). -/
@[config_template]
theorem knowledgeErrorQROM_le_atFigures (C : R.ProofSystem) (t : ℕ) :
    knowledgeErrorQROM R F C t ≤ knowledgeErrorQROMAtFigures R F t := by
  unfold knowledgeErrorQROM knowledgeErrorQROMAtFigures
  gcongr
  exact F.domains_le C

/-- **The quantum extraction error is at most the paper's `errks(t)`**
(`knowledgeErrorQROM_le_atFigures`). -/
@[config_template]
theorem extractionErrorQROM_le_atFigures (C : R.ProofSystem) (t : ℕ) :
    extractionErrorQROM R F C t ≤ extractionErrorQROMAtFigures R F t :=
  knowledgeErrorQROM_le_atFigures R F C (t + R.kq)

/-- **The classical knowledge error is monotone in the query count.** -/
@[config_template]
theorem knowledgeErrorROMAtFigures_mono {t t' : ℕ} (h : t ≤ t') :
    knowledgeErrorROMAtFigures R F t ≤ knowledgeErrorROMAtFigures R F t' := by
  unfold knowledgeErrorROMAtFigures
  gcongr

/-- **The spBCS knowledge error at the slot constant is at most the quantum knowledge error of the
proof system** (`Configurations.knowledgeError_le` at `max 2 m + 1`, `GrantedFacts.kq_le`,
`GrantedFacts.error_le`). -/
theorem knowledgeError_slot_le (C : R.ProofSystem) (t : ℕ) :
    knowledgeError (R.T C).k (fsExtraBytes + (R.T C).maxGrant) R.kq t (R.iop C).m 0
      (maxError (R.sound C).error) ≤ knowledgeErrorQROM R F C t :=
  (Configurations.knowledgeError_le (k := (R.T C).k) (e := fsExtraBytes + (R.T C).maxGrant)
    (t := t) (D := max 2 (R.iop C).m + 1) F.kq_le le_rfl (F.error_le C)).trans_eq
    (by rw [F.k_eq C])

/-- **The classical extraction error is at most the paper's expression**:
`extractionErrorROM C t ≤ extractionErrorROMAtFigures t`, since `errorSum ≤ rounds · errorMax`
(`GrantedFacts.errorSum_le_rounds`), `rounds + 1 ≤ kq` (`GrantedFacts.kq_ge`, `one_le_sum_rounds`)
and `max 2 m + 1 ≤ max 2 domains + 1`, the proof system's `m` domains at most `domains`
(`GrantedFacts.domains_le`). -/
@[config_template]
theorem extractionErrorROM_le_atFigures (C : R.ProofSystem) (t : ℕ) :
    extractionErrorROM R F C t ≤ extractionErrorROMAtFigures R F t := by
  have hr : R.rounds + 1 ≤ R.kq := by
    have := F.kq_ge C
    have := (one_le_sum_rounds R C).trans (F.rounds_le C)
    omega
  have hD : max 2 (R.iop C).m + 1 ≤ max 2 R.domains + 1 := by
    have := F.domains_le C
    omega
  refine knowledgeErrorROMTyped_le_mul _ _ _ _ (max 2 R.domains + 1) ?_ hD
  calc (R.errorSum : ℝ≥0) / 2 ^ R.errorExp + (R.errorMax : ℝ≥0) / 2 ^ R.errorExp
      ≤ ((R.rounds * R.errorMax : ℕ) : ℝ≥0) / 2 ^ R.errorExp +
          (R.errorMax : ℝ≥0) / 2 ^ R.errorExp := by
        gcongr
        exact_mod_cast F.errorSum_le_rounds
    _ = ((R.rounds + 1 : ℕ) : ℝ≥0) * ((R.errorMax : ℝ≥0) / 2 ^ R.errorExp) := by
        push_cast; ring
    _ ≤ R.kq * ((R.errorMax : ℝ≥0) / 2 ^ R.errorExp) := by gcongr

/-! ## The honest prover -/

/-- **The proof format of the zero-knowledge games**: every query phase of the configuration's
setting opens at most `proofBound` positions and every tree has at most `proofBound` leaves, since
`proofBound` is the larger of the tree size `N` and the number `nq` of queried leaves. -/
@[config_template]
theorem proofFormat (C : R.ProofSystem) : (R.T C).ProofFormat R.kS (F.hb C) R.proofBound :=
  ProofSystemTranscript.formatBounds (F.hb C) (fun d => (F.leaves_le C d).trans (le_max_left _ _))
    fun ch => (F.queries_le C ch).trans (le_max_right _ _)

/-- **The honest prover of the configuration at a strategy**: the IOP's honest prover at the
strategy `H` (the proof system's phased honest prover and every forked domain's honest prover, read
at the statement). -/
@[config_template]
abbrev honestProver (_F : R.GrantedFacts) (C : R.ProofSystem) {Inp : Type}
    {relH : Set (Valuation R _F × Inp)} (H : HonestStrategy R _F relH) :
    (R.iop C).Honest (R.sim C) Inp (R.hrel relH) :=
  R.honest C H

/-- **The honest prover of the configuration's argument** at the strategy `H`: the compiled proof
of the IOP's honest prover, with coins, Merkle salts and salt whose law is an argument of each
statement (`coinLaw`), in the format `proofBound` (`ProofSystemTranscript.prover`). It is the
prover of every completeness, zero-knowledge and witness-indistinguishability statement of the
configuration. -/
@[config_template]
abbrev prover (C : R.ProofSystem) {Inp : Type}
    {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH) :=
  (R.T C).prover R.kS (F.hb C) (proofFormat R F C)
    (RealizedProgram.ProofSystem.IOP.honest (honestProver R F C H))

/-- **The coin law of the configuration's honest prover** at the strategy `H`: uniform on the
prover's coins, the Fiat–Shamir salt, the IOP prover's coins and a Merkle salt per position
(`NARG.Prover.uniformLaw`). It is named so that the inferred `Fintype` and `Nonempty` instance
terms of `PMF.uniformOfFintype` stay out of the templates' headline statements, which read
`coinLaw`. -/
@[config_template]
noncomputable abbrev coinLaw (C : R.ProofSystem) {Inp : Type}
    {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH) :=
  (prover R F C H).uniformLaw

/-- **The simulator of the configuration's argument**: the compiled simulator
(`ProofSystemTranscript.simulator`, `SPBCS.Grinding.niSimulator`) of the IOP's simulator at the
configuration's simulator data (`Configuration.sim`), its proofs in the format `proofBound`. It
reads no honest prover, strategy or witness, and it is the simulator of every zero-knowledge and
simulation-extractability statement of the configuration, at every strategy.

Running time: that of `SPBCS.Grinding.niSimulator` at the setting (its Running time paragraph). This running
time is argued here, not proved in Lean. -/
@[config_template]
abbrev simulator (C : R.ProofSystem) :=
  (R.T C).simulator R.kS (F.hb C) (proofFormat R F C) (R.sim C)

/-- **The coins of the configuration's honest prover** at the strategy `H` (`prover`): a
Fiat–Shamir salt, the IOP prover's coins and a Merkle salt per position (`SPBCS.ProverCoins`). -/
@[config_template]
abbrev HonestCoins (C : R.ProofSystem) {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH) : Type :=
  SaltedCoins (FiatShamirSalt R.kS)
    ((argument (setting R F C)).ProverCoins (honestProver R F C H).Coins)

/-- **The honest proof**: the proof of the configuration's honest prover at the strategy `H`
(`prover`) under the oracle `h`, at the statement `s`, the honest input `y` and the coins `r`. -/
@[config_template]
noncomputable abbrev honestProof (C : R.ProofSystem) {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH) (h : Oracle (setting R F C)) (s : R.Stmt) (y : Inp)
    (r : HonestCoins R F C H) :
    (argument (setting R F C)).NIProof :=
  ((prover R F C H).toFn.prove h s y r).val

/-- **The rejection event**: under the oracle `h`, the spBCS verifier rejects the proof `π` at the
statement `s` (its query phase `queries`). -/
@[config_template]
abbrev Rejects (C : R.ProofSystem) (h : Oracle (setting R F C)) (s : R.Stmt)
    (π : (argument (setting R F C)).NIProof) :
    Prop :=
  ¬ (argument (setting R F C)).Accepts h s π (queries R F C s)

/-- **The completeness error of a strategy at the configuration's figures** (paper
`errc + errov + errkey`, and the search failure): the strategy's completeness error `err H`, the
overrun bound, the key-collision bound and the search-failure bound. -/
@[config_template]
noncomputable abbrev completenessError {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH) : ℝ≥0∞ :=
  (R.err H : ℝ≥0∞) + overrunBound R F + keyCollisionBound R F + searchFailureBound R F

/-- **The largest round error of the configuration's IOP** (paper `errk`): the largest error of
its soundness data (`maxError`), at most `errorMax / 2^errorExp` (`GrantedFacts.error_le`). -/
@[config_template]
noncomputable abbrev maxRoundError (_F : R.GrantedFacts) (C : R.ProofSystem) : ℝ≥0 :=
  maxError (R.sound C).error

/-- **The simulator's queries per proof query** (paper `def:bcs-quantities`(1), `q_S`):
`ProofSystemTranscript.simQueries` of the configuration's transcript, two per position, one per
round of the composite and one per branch. -/
@[config_template]
abbrev simQueries (C : R.ProofSystem) : ℕ :=
  (R.T C).simQueries R.kS (F.hb C)

/-- **The configuration's simulator in the QROM**: `simulator` run through `queryEncoding`.

Running time: that of `simulator` (its Running time paragraph), each oracle query encoded by
`queryEncoding` in one pass over its bytes. This running time is argued here, not proved in Lean. -/
@[config_template]
abbrev simulatorQROM (C : R.ProofSystem) :=
  (simulator R F C).encode queryEncoding

/-- **The simulation-extraction error in the QROM** (paper `thm:e2e`(5), `errse(t, Q)`, at the
collision coefficient of the flips by entry class): the spBCS knowledge error at `kq + Q q`
appended queries and `tq + Q q + kq + Q q` queries in all, with `q = simQueries` simulator queries
per proof query, the largest round error and the collision coefficient `max 2 m + 1`, `m` the
domains of the proof system's IOP (`SPBCS.simulation_sound_extractability_slot`). It is at most
`simExtractionErrorQROMAtFigures` (`simExtractionErrorQROM_le_atFigures`). -/
@[config_template]
noncomputable abbrev simExtractionErrorQROM (C : R.ProofSystem) : ℕ → ℕ → ℝ≥0∞ :=
  fun tq Q => SPBCS.knowledgeError (R.T C).k (fsExtraBytes + (R.T C).maxGrant)
    (R.kq + Q * simQueries R F C) (tq + Q * simQueries R F C + (R.kq + Q * simQueries R F C))
    (R.iop C).m 0 (maxRoundError R F C)

/-- **The simulation-extraction error in the ROM** (paper `thm:e2e`(5), `errse^C(t, Q)`, at the
collision coefficient of the flips by entry class): the classical knowledge error at
`tq + Q q + kq` queries, with `q = simQueries` simulator queries per proof query, the largest round
error and the collision coefficient `max 2 m + 1`, `m` the domains of the proof system's IOP
(`SPBCS.weak_online_simulation_extractability_rom_slot`). It is at most
`simExtractionErrorROMAtFigures` (`simExtractionErrorROM_le_atFigures`). -/
@[config_template]
noncomputable abbrev simExtractionErrorROM (C : R.ProofSystem) : ℕ → ℕ → ℝ≥0∞ :=
  fun tq Q => SPBCS.knowledgeErrorROM (R.T C).k (tq + Q * simQueries R F C + R.kq) (R.iop C).m 0
    (maxRoundError R F C)

/-- **The simulation-extraction error for tests that query the oracle**: at `tq` adversary queries,
`tTest` test queries and `Q` proof queries, `simExtractionErrorQROM` at `tq + tTest` queries plus
the swap error of the test's queries (`SPBCS.swapError`). -/
@[config_template]
noncomputable abbrev simExtractionErrorSimOracle (C : R.ProofSystem) :=
  fun tq tTest Q => simExtractionErrorQROM R F C (tq + tTest) Q +
    (argument (setting R F C)).swapError tTest

/-- **The bound on the simulator's queries per proof query at a seal form**, by cases on the seal
form so that an instance at a literal seal form reads its case (`@[config_reduce]`): `2 pos + kq`
unsealed, `2 pos + 2 kq` sealed. -/
@[config_reduce]
def simQueriesBoundOf (pos kq : ℕ) : RealizedProgram.SealForm → ℕ
  | .unsealed => 2 * pos + kq
  | .sealed => 2 * pos + 2 * kq

/-- **The bound at a seal form is at least `2 pos + kq`.** -/
theorem le_simQueriesBoundOf (pos kq : ℕ) (s : RealizedProgram.SealForm) :
    2 * pos + kq ≤ simQueriesBoundOf pos kq s := by
  cases s <;> simp only [simQueriesBoundOf] <;> omega

/-- **The bound on the simulator's queries per proof query** (`simQueriesBoundOf` at the
configuration's seal form, and the chain inputs beyond the rounds, `keys − rounds`). At an unsealed
configuration it is `2 pos + kq + (keys − rounds)`, at least `simQueries` (`simQueries_le`). At a
sealed one it is `2 pos + 2 kq + (keys − rounds)`: the sealed simulator runs the seal program after
the simulator of the sealed views, which recomputes the verifier's chains (two queries per round of
the sealed composite and one per site, within `kq`) and queries the seal, so its queries can exceed
`2 pos + kq`; they are at most `2 pos + 2 kq + (keys − rounds)` (`Sealed.simQueries_le`). -/
@[config_template]
abbrev simQueriesBound (_F : R.GrantedFacts) : ℕ :=
  simQueriesBoundOf R.pos R.kq R.sealing + (R.keys - R.rounds)

/-- **The simulator's queries per proof query are at most `simQueriesBound`**: two per position
(`card_pos`), one per chain input (`GrantedFacts.keys_le`) and one per branch, the branches within
`kq` less two per round (`GrantedFacts.kq_ge`, `GrantedFacts.rounds_le`), at most
`2 pos + kq + (keys − rounds)`. -/
@[config_template]
theorem simQueries_le (C : R.ProofSystem) : simQueries R F C ≤ simQueriesBound R F := by
  have h1 : Fintype.card (argument (setting R F C)).Pos = R.pos := card_pos R F C
  have h2 := F.keys_le C
  have h3 := F.kq_ge C
  have h4 := le_simQueriesBoundOf R.pos R.kq R.sealing
  show 2 * Fintype.card (argument (setting R F C)).Pos +
    ((R.T C).model R.kS (F.hb C)).keyCount +
    ∑ d, (R.iop C).shape.nb d ≤ simQueriesBoundOf R.pos R.kq R.sealing + (R.keys - R.rounds)
  omega

/-- **The simulation-extraction error in the QROM at the configuration's figures**: the spBCS
knowledge error `2 √(kq'/2^(8k)) + 6 T² (errorMax/2^errorExp + (max 2 domains + 1) T/2^(8k))` at
`kq' = kq + Q q̄` appended queries and `T = tq + Q q̄ + kq'` queries in all, with
`q̄ = simQueriesBound` and `domains` the configuration's bound on the domains. It bounds
`simExtractionErrorQROM` (paper `thm:e2e`(5), `errse(t, Q)`) at the configuration's figures
(`simExtractionErrorQROM_le_atFigures`). -/
@[config_template]
noncomputable abbrev simExtractionErrorQROMAtFigures (_F : R.GrantedFacts) (tq Q : ℕ) : ℝ≥0∞ :=
  2 * esqrt (((R.kq + Q * simQueriesBound R _F : ℕ) : ℝ≥0∞) / 2 ^ (8 * R.k)) +
    6 * ((tq + Q * simQueriesBound R _F + (R.kq + Q * simQueriesBound R _F) : ℕ) : ℝ≥0∞) ^ 2 *
      ((((R.errorMax : ℝ≥0) / 2 ^ R.errorExp : ℝ≥0) : ℝ≥0∞) +
        (((max 2 R.domains + 1) *
          (tq + Q * simQueriesBound R _F + (R.kq + Q * simQueriesBound R _F)) : ℕ) : ℝ≥0∞) /
            2 ^ (8 * R.k))

/-- **The simulation-extraction error in the ROM at the configuration's figures**: the classical
knowledge error `knowledgeErrorROMAtFigures` at `tq + Q q̄ + kq` queries, with `q̄ =
simQueriesBound`. It
bounds `simExtractionErrorROM` (paper `thm:e2e`(5), `errse^C(t, Q)`) at the configuration's
figures (`simExtractionErrorROM_le_atFigures`). -/
@[config_template]
noncomputable abbrev simExtractionErrorROMAtFigures (_F : R.GrantedFacts) (tq Q : ℕ) : ℝ≥0∞ :=
  knowledgeErrorROMAtFigures R _F (tq + Q * simQueriesBound R _F + R.kq)

/-- **The spBCS knowledge error of a simulation-extraction bound is at most its value at the
figures**, for `q ≤ simQueriesBound` simulator queries per proof query (`hq`) and a largest round
error `κ ≤ errorMax/2^errorExp` (`hκ`): at the collision coefficient `max 2 m + 1`, the `m`
domains at most `domains` (`GrantedFacts.domains_le`), and the output space
`Out.two_pow_le_card`. -/
theorem knowledgeError_le_simExtractionErrorQROMAtFigures (C : R.ProofSystem) {q : ℕ}
    (hq : q ≤ simQueriesBound R F) {κ : ℝ≥0} (hκ : κ ≤ (R.errorMax : ℝ≥0) / 2 ^ R.errorExp)
    (tq Q : ℕ) :
    SPBCS.knowledgeError (R.T C).k (fsExtraBytes + (R.T C).maxGrant) (R.kq + Q * q)
        (tq + Q * q + (R.kq + Q * q)) (R.iop C).m 0 κ ≤
      simExtractionErrorQROMAtFigures R F tq Q := by
  have hkq : R.kq + Q * q ≤ R.kq + Q * simQueriesBound R F := by gcongr
  have hT : tq + Q * q + (R.kq + Q * q) ≤
      tq + Q * simQueriesBound R F + (R.kq + Q * simQueriesBound R F) := by gcongr
  have hD : max 2 (R.iop C).m + 0 + 1 ≤ max 2 R.domains + 1 := by
    have := F.domains_le C
    omega
  have hcard := Out.two_pow_le_card (R.T C).k (fsExtraBytes + (R.T C).maxGrant)
  unfold simExtractionErrorQROMAtFigures SPBCS.knowledgeError
  rw [← F.k_eq C]
  refine add_le_add ?_ (mul_le_mul' ?_ (add_le_add (by exact_mod_cast hκ) ?_))
  · have hc : ((2 ^ (8 * (R.T C).k) : ℕ) : ℝ≥0∞) ≤
        (Fintype.card (Out (R.T C).k (fsExtraBytes + (R.T C).maxGrant)) : ℝ≥0∞) :=
      Nat.cast_le.mpr hcard
    push_cast at hc
    exact mul_le_mul' le_rfl (esqrt_le_esqrt (ENNReal.div_le_div (Nat.cast_le.mpr hkq) hc))
  · gcongr
  · exact ENNReal.div_le_div_right (Nat.cast_le.mpr (Nat.mul_le_mul hD hT)) _

/-- **The simulation-extraction error in the QROM is at most its value at the figures**:
`simQueries_le` bounds the simulator's queries and `GrantedFacts.error_le` the round error
(`knowledgeError_le_simExtractionErrorQROMAtFigures`). -/
@[config_template]
theorem simExtractionErrorQROM_le_atFigures (C : R.ProofSystem) (tq Q : ℕ) :
    simExtractionErrorQROM R F C tq Q ≤ simExtractionErrorQROMAtFigures R F tq Q :=
  knowledgeError_le_simExtractionErrorQROMAtFigures R F C (simQueries_le R F C) (F.error_le C) tq Q

/-- **The simulation-extraction error in the ROM is at most its value at the figures**:
`simQueries_le` bounds the simulator's queries (`knowledgeErrorROMAtFigures_mono`), and
`Configurations.knowledgeErrorROM_le` the round error and the collision coefficient
`max 2 m + 1`, the `m` domains at most `domains` (`GrantedFacts.domains_le`). -/
@[config_template]
theorem simExtractionErrorROM_le_atFigures (C : R.ProofSystem) (tq Q : ℕ) :
    simExtractionErrorROM R F C tq Q ≤ simExtractionErrorROMAtFigures R F tq Q := by
  have hq := simQueries_le R F C
  have hT : tq + Q * simQueries R F C + R.kq ≤ tq + Q * simQueriesBound R F + R.kq := by gcongr
  have hD : max 2 (R.iop C).m + 1 ≤ max 2 R.domains + 1 := by
    have := F.domains_le C
    omega
  refine ((Configurations.knowledgeErrorROM_le (k := (R.T C).k)
    (t := tq + Q * simQueries R F C + R.kq) (D := max 2 R.domains + 1) hD
    (F.error_le C)).trans_eq
    (by rw [F.k_eq C])).trans (knowledgeErrorROMAtFigures_mono R F hT)

end Common

namespace ZeroKnowledgeROM

open Common

variable (R : Configuration) (F : R.GrantedFacts)

/-- **The query-counted zero-knowledge error in the ROM at the configuration's figures**:
`Q t/2^(8 kS) + Q (Q - 1)/(2 · 2^(8 kS)) + Q · keyCollisionBound
+ Q (4 · pos · t + 4 (pos² Q + pos))/2^(16 k) + Q (rounds/2^chernoff + err H)`, a bound of the spBCS
error `SPBCS.zkErrorROMQuery (err H)` (`zero_knowledge_rom`). -/
@[config_template]
noncomputable abbrev zkErrorQueryROM {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH) (t Q : ℕ) : ℝ :=
  Q * t / 2 ^ (8 * R.kS) + Q * (Q - 1) / (2 * 2 ^ (8 * R.kS)) +
    Q * (keyCollisionBound R F).toReal +
    Q * ((4 * t * R.pos + 4 * (Q * R.pos ^ 2 + R.pos)) / 2 ^ (16 * R.k)) +
    Q * (R.rounds / 2 ^ R.chernoff + R.err H)

end ZeroKnowledgeROM

namespace ZeroKnowledgeQROM

open Common

variable (R : Configuration) (F : R.GrantedFacts)

/-- **The query-counted zero-knowledge error in the QROM at the configuration's figures**:
`4 Q t/2^(4 kS) + Q (Q - 1)/2^(8 kS) + Q · keyCollisionBound + Q (4 t √pos/2^(8 k)
+ 3 (pos + pos² Q + pos²)/2^(16 k)) + Q (rounds/2^chernoff + err H)`, a bound of the spBCS error
`SPBCS.zkErrorQuery (err H)` (`zero_knowledge_qrom`). -/
@[config_template]
noncomputable abbrev zkErrorQueryQROM {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH) (t Q : ℕ) : ℝ :=
  4 * Q * t / 2 ^ (4 * R.kS) + Q * (Q - 1) / 2 ^ (8 * R.kS) +
    Q * (keyCollisionBound R F).toReal +
    Q * (4 * t * √R.pos / 2 ^ (8 * R.k) +
      3 * ((R.pos + Q * R.pos ^ 2 + R.pos ^ 2) / 2 ^ (16 * R.k))) +
    Q * (R.rounds / 2 ^ R.chernoff + R.err H)

end ZeroKnowledgeQROM

namespace AdaptiveCompleteness

open Common

variable (R : Configuration) (F : R.GrantedFacts)

/-- **The claim of a proof**: the statement and the proof's bytes (`SPBCS.Claim`), the claim the
verifiers of the completeness games read. -/
@[config_template]
abbrev claimOf (C : R.ProofSystem) :
    R.Stmt → (argument (setting R F C)).BProof (Common.proofBound R F) →
      Claim R.Stmt (argument (setting R F C)).NIProof :=
  fun x π => NARG.Claim.mk x π.val

/-- **The adaptive completeness error in the ROM** (paper `errcpl^C(t)`, `thm:e2e`(1)): the
completeness error of `H` plus `t/2^(8 kS)` against `t`-query adversaries. -/
@[config_template]
noncomputable abbrev completenessErrorROM {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH) (t : ℕ) : ℝ≥0∞ :=
  completenessError R F H + t / 2 ^ (8 * R.kS)

/-- **The adaptive completeness error in the QROM** (paper `errcpl(t)`, `thm:e2e`(1)): the
completeness error of `H` plus `2 t/2^(4 kS)` against `t`-query adversaries. -/
@[config_template]
noncomputable abbrev completenessErrorQROM {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH) (t : ℕ) : ℝ≥0∞ :=
  completenessError R F H + 2 * t / 2 ^ (4 * R.kS)

end AdaptiveCompleteness

/-- **The honest inputs of a relation's pairs**: a relation `rel` within the configuration's
relation `R.rel` and, for each of its pairs, an honest input of the fixed strategy at the pair's statement.
It carries the paper's relation (or its restriction to the pairs the honest prover supports, named
at the configuration) to the honest inputs the completeness, zero-knowledge and
witness-indistinguishability statements quantify over. -/
structure HonestOf (R : Configuration) where
  /-- The relation. -/
  rel : Set (R.Stmt × R.Wit)
  /-- It lies within the configuration's relation. -/
  rel_subset : rel ⊆ R.rel
  /-- The honest input of a pair. -/
  honestOf : (x : R.Stmt) → (w : R.Wit) → (x, w) ∈ rel → R.HonestIn
  /-- The honest input of a pair is at the pair's statement. -/
  stmtOfHonest_honestOf : ∀ x w (hp : (x, w) ∈ rel), R.stmtOfHonest (honestOf x w hp) = x

namespace PaperRelation

open Common

variable (R : Configuration) (F : R.GrantedFacts) (B : R.HonestOf)
include F

/-- **Every pair of the relation has an honest input at its statement**: the honest input
`B.honestOf x w hp` of a pair `(x, w)` of `B.rel` is in the honest relation at `x`, so the
completeness, zero-knowledge and witness-indistinguishability statements of the configuration on
its honest inputs hold on the honest inputs of the relation's pairs, the honest prover run on
`B.honestOf x w hp`. -/
@[config_template headline]
theorem honest_input_of_rel {x : R.Stmt} {w : R.Wit} (hp : (x, w) ∈ B.rel) :
    (x, B.honestOf x w hp) ∈ R.hrel R.relH := by
  have h := F.stmtOfHonest_mem (B.honestOf x w hp)
  rwa [B.stmtOfHonest_honestOf x w hp] at h

end PaperRelation

/-! ## The facts of an argument -/

section ArgumentFacts

variable (R : Configuration) (F : R.GrantedFacts)
  {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  {γ : GrindRoles n} {tm : SPTerm ι} {I : SPIOP P tm R.Stmt} {Mg : Merges tm}
  {kMin : ℕ} {F₀ : Setting I Mg kMin}

open Common

/-- **The knowledge facts of an argument**: online extractability and soundness in the QROM of the
verifier `VQ` on claims with proofs in `Pf`, at the database extractor of the causal extractor `E`
and the verifier's query bound `kq`, at the spBCS knowledge error spelled through the setting's
compiler data (`argument S`) at the bound `κ` on the largest round error, and its bound by the
headlines' quantum extraction error `errQ`; online extractability and soundness in the ROM of the
verifier `V` at the headlines' classical extraction error `errR`; both errors monotone. The
configuration's own argument proves it (`KnowledgeFacts.published`), and so does its sealed
argument (`KnowledgeFacts.sealed`). -/
structure KnowledgeFacts
    (S : F₀.model.Grinding γ)
    (Pf : Type)
    (kq : ℕ)
    (VQ : NARG.QROM.Verifier (queryBits F₀.k F₀.kN F₀.kS F₀.L) F₀.k F₀.e (Claim R.Stmt Pf) R.Stmt)
    (V : NARG.ROM.Verifier (Query F₀.k F₀.kN F₀.kS F₀.L) (Out F₀.k F₀.e) (Claim R.Stmt Pf) R.Stmt)
    (E : CausalExtractor (withGrindingP P γ) tm R.Stmt R.Wit)
    (κ : ℝ≥0)
    (errQ errR : ℕ → ℝ≥0∞) : Prop where
  /-- Knowledge soundness in the QROM: online extractability at the database extractor of `E`,
  at the spBCS knowledge error at the collision coefficient of the flips by entry class. -/
  knowledge : ∀ {Zo : Type} {t : ℕ} (𝒢 : KnowledgeAdversaryQROM S Pf Zo t),
    𝒢.OnlineExtracts VQ NARG.QROM.compressedSim R.rel (extractorQROM S E) 0
      (knowledgeError F₀.k F₀.e kq (t + kq) (Fintype.card (argument S).TreeSig) 0 κ)
  /-- Soundness in the QROM, at the error of `knowledge`. -/
  soundness : ∀ {t : ℕ} (𝒜 : SoundnessAdversaryQROM S Pf t),
    𝒜.acceptsFalse VQ R.rel ≤
      knowledgeError F₀.k F₀.e kq (t + kq) (Fintype.card (argument S).TreeSig) 0 κ
  /-- Knowledge soundness in the ROM: online extractability against the lazily sampled oracle,
  at `errR t` against `t`-query adversaries. -/
  knowledgeROM : ∀ {Zo : Type} {t : ℕ} (𝒢 : KnowledgeAdversaryROM S Pf Zo t),
    𝒢.OnlineExtracts V NARG.ROM.OracleSampler.lazy.law R.rel (extractorROM S E) 0 (errR t)
  /-- Soundness in the ROM, at the error of `knowledgeROM`. -/
  soundnessROM : ∀ {t : ℕ} (𝒜 : SoundnessAdversaryROM S Pf t), 𝒜.acceptsFalse V R.rel ≤ errR t
  /-- The quantum knowledge error is at most `errQ`. -/
  knowledgeError_le : ∀ t,
    knowledgeError F₀.k F₀.e kq (t + kq) (Fintype.card (argument S).TreeSig) 0 κ ≤ errQ t
  /-- `errQ` is monotone in the adversary's queries. -/
  errQ_mono : Monotone errQ
  /-- `errR` is monotone in the adversary's queries. -/
  errR_mono : Monotone errR

/-- **The completeness facts of an argument**: completeness at a fixed statement of the honest proof
`honestProof` on the coins `Co` against the rejection event `rej`, and completeness in the ROM and
the QROM against adversaries choosing the statement of the prover `prover` with its coin law
`coinLaw`, at the verifiers `Vc`, `VQc` and the claim map `claimOf` on the prover's query type
`Query k' kN' kS' L'`, at the compiled completeness error spelled through the setting's compiler
data (`argument S`); and the bounds of its overrun, key collisions and search failure by the
configuration's figures. The configuration's own argument proves it
(`CompletenessFacts.published`). -/
structure CompletenessFacts
    (S : F₀.model.Grinding γ)
    {Co : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)}, HonestStrategy R F relH → Type}
    (rej : Oracle S → R.Stmt → (argument S).NIProof → Prop)
    (honestProof : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)}
      (H : HonestStrategy R F relH), Oracle S → R.Stmt → Inp → Co H → (argument S).NIProof)
    {k' kN' kS' L' e' : ℕ}
    {Po Cl : Type}
    {Cp : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)}, HonestStrategy R F relH → Type}
    (prover : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH),
      NARG.Prover (Query k' kN' kS' L') (Out k' e') R.Stmt Inp Po (Cp H))
    (coinLaw : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH),
      PMF (Cp H))
    (Vc : NARG.ROM.Verifier (Query k' kN' kS' L') (Out k' e') Cl R.Stmt)
    (VQc : NARG.QROM.Verifier (queryBits k' kN' kS' L') k' e' Cl R.Stmt)
    (claimOf : R.Stmt → Po → Cl) : Prop where
  /-- Completeness at a fixed statement: on an honest input `y` at the statement `s`, at every
  value `r` of the coins, over a uniform oracle the honest proof is rejected with probability at
  most the compiled completeness error at the strategy's error. -/
  complete : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH)
    (r : Co H) {s : R.Stmt} {y : Inp}, (s, y) ∈ R.hrel relH →
    Pr[h ← Oracle S : rej h s (honestProof H h s y r)] ≤
      (argument S).completenessError (R.err H)
  /-- The overrun is at most the configuration's bound. -/
  overrun_le : (argument S).overrun ≤ overrunBound R F
  /-- The key collisions are at most the configuration's bound. -/
  keyCollision_le : (argument S).keyCollisionBound ≤ keyCollisionBound R F
  /-- The search failure is at most the configuration's bound. -/
  searchFailure_le : (argument S).searchFailure ≤ searchFailureBound R F
  /-- The salt length is the configuration's. -/
  kS_eq : F₀.kS = R.kS
  /-- Completeness in the ROM against adversaries choosing the statement. -/
  completeROM : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH),
    NARG.ROM.Complete (prover H) (coinLaw H) Vc claimOf (R.hrel relH) fun t =>
      (R.err H : ℝ≥0∞) + (argument S).overrun + (argument S).keyCollisionBound +
        (argument S).searchFailure + t / 2 ^ (8 * F₀.kS)
  /-- Completeness in the QROM against adversaries choosing the statement. -/
  completeQROM : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH),
    NARG.QROM.Complete queryEncoding (prover H) (coinLaw H) VQc claimOf (R.hrel relH) fun t =>
      (R.err H : ℝ≥0∞) + (argument S).overrun + (argument S).keyCollisionBound +
        (argument S).searchFailure + 2 * t / 2 ^ (4 * F₀.kS)

open Classical in
/-- **The privacy facts of an argument**: everlasting and query-counted zero knowledge in the QROM
and the ROM of the prover `prover` with its coin law `coinLaw` against the simulator `simulator`,
everlasting zero knowledge of the prover `drawn` drawing its input with a witness sampler, and
witness indistinguishability of the proof law `proofLaw` on proofs in `Pl`, at the errors spelled
through the setting's compiler data (`argument S`); and the facts that carry the query-counted
errors to the configuration's figures (overrun, key collisions, salt and Merkle salt lengths,
positions). The
configuration's own argument proves it (`PrivacyFacts.published`). -/
structure PrivacyFacts
    (S : F₀.model.Grinding γ)
    {k' kN' kS' L' e' : ℕ}
    {Po SC Pl : Type}
    [Fintype Po]
    [DecidableEq Po]
    [Fintype SC]
    [DecidableEq SC]
    {Cp : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)}, HonestStrategy R F relH → Type}
    [∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH),
      Fintype (Cp H)]
    [∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH),
      DecidableEq (Cp H)]
    (prover : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH),
      NARG.Prover (Query k' kN' kS' L') (Out k' e') R.Stmt Inp Po (Cp H))
    (coinLaw : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH),
      PMF (Cp H))
    (simulator : NARG.Simulator (Query k' kN' kS' L') (Out k' e') R.Stmt (Option Po) SC)
    {Cd : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)}, HonestStrategy R F relH →
      ∀ {U : Type}, WitnessSampler U Inp → Type}
    [∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH) {U : Type}
      (D : WitnessSampler U Inp), Fintype (Cd H D)]
    [∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH) {U : Type}
      (D : WitnessSampler U Inp), DecidableEq (Cd H D)]
    [∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH) {U : Type}
      (D : WitnessSampler U Inp), Nonempty (Cd H D)]
    (drawn : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH)
      {U : Type} (D : WitnessSampler U Inp),
      NARG.Prover (Query k' kN' kS' L') (Out k' e') R.Stmt U Po (Cd H D))
    (proofLaw : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)}, HonestStrategy R F relH →
      (Query F₀.k F₀.kN F₀.kS F₀.L → Out F₀.k F₀.e) → R.Stmt → Inp → PMF Pl) :
    Prop where
  /-- Everlasting zero knowledge in the QROM, for statements and honest inputs read from any
  finite types. -/
  zeroKnowledge : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH)
    {X' W' : Type} [Fintype X'] [DecidableEq X'] [Fintype W'] [DecidableEq W'] (fx : X' → R.Stmt)
    (fw : W' → Inp),
    NARG.QROM.EverlastingZeroKnowledgeOn (Prod.map fx fw ⁻¹' R.hrel relH) queryEncoding
      ((prover H).comap fx fw) (coinLaw H) (simulator.comap fx) ((argument S).zkError (R.err H))
  /-- Everlasting zero knowledge in the QROM at honest inputs drawn by a witness sampler. -/
  zeroKnowledgeOfSampler : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH) {U : Type} (D : WitnessSampler U Inp) {relU : Set (R.Stmt × U)}
    {η : ℝ≥0}, D.MissesAtMost (R.hrel relH) relU η →
    SPBCS.EverlastingZeroKnowledgeOfFinite (drawn H D) simulator relU
      (fun t Q => (argument S).zkError (R.err H) t Q + Q * η)
  /-- Everlasting zero knowledge in the ROM. -/
  zeroKnowledgeROM : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH),
    NARG.ROM.EverlastingZeroKnowledgeOn (R.hrel relH) (prover H) (coinLaw H) simulator
      ((argument S).zkErrorROM (R.err H))
  /-- Zero knowledge in the QROM with every query counted. -/
  zeroKnowledgeQueryCounted : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH) {X' W' : Type} [Fintype X'] [DecidableEq X'] [Fintype W']
    [DecidableEq W'] (fx : X' → R.Stmt) (fw : W' → Inp),
    NARG.QROM.ZeroKnowledgeOn (Prod.map fx fw ⁻¹' R.hrel relH) queryEncoding
      ((prover H).comap fx fw) (coinLaw H) (simulator.comap fx)
      ((argument S).zkErrorQuery (R.err H))
  /-- Zero knowledge in the ROM with every query counted. -/
  zeroKnowledgeROMQuery : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH),
    NARG.ROM.ZeroKnowledgeOn (R.hrel relH) (prover H) (coinLaw H) simulator
      ((argument S).zkErrorROMQuery (R.err H))
  /-- Unconditional adaptive multi-theorem witness indistinguishability of the proof law. -/
  witnessIndist : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH)
    (eX : SPBCS.BitEncoding R.Stmt) (eW : SPBCS.BitEncoding Inp) (Q ℓ : ℕ),
    SPBCS.WitnessIndistinguishableOfLength (proofLaw H) eX eW (R.hrel relH) Q ℓ
      (Q * (argument S).wiError (R.err H) (SPBCS.choiceCount ℓ))
  /-- The overrun is at most the configuration's bound. -/
  overrun_le : (argument S).overrun ≤ overrunBound R F
  /-- The key collisions are at most the configuration's bound. -/
  keyCollision_le : (argument S).keyCollisionBound ≤ keyCollisionBound R F
  /-- The salt length is the configuration's. -/
  kS_eq : F₀.kS = R.kS
  /-- The Merkle salt length is twice the configuration's digest length. -/
  kN_eq : F₀.kN = 2 * R.k
  /-- The positions are the configuration's. -/
  card_pos : Fintype.card (argument S).Pos = R.pos

open Classical in
/-- **The QROM simulation-extraction facts of an argument**: the weak online (`SEw`) and Unruh's
fresh (`SEf`) simulation extractability at the error `errSE`, Unruh's for tests answered by the
simulated oracle (`SEo`) at the error `errSEo`, `SEw` at every larger error, and `errSE` within the
configuration's figure. The configuration's own argument proves it (`SimExtractionFacts.published`).
-/
structure SimExtractionFacts
    (SEw SEf : (ℕ → ℕ → ℝ≥0∞) → Prop)
    (SEo : (ℕ → ℕ → ℕ → ℝ≥0∞) → Prop)
    (errSE : ℕ → ℕ → ℝ≥0∞)
    (errSEo : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop where
  /-- Weak online simulation extractability in the QROM at `errSE`. -/
  weakOnline : SEw errSE
  /-- `SEw` holds at every larger error. -/
  weakOnline_mono : ∀ {ε ε' : ℕ → ℕ → ℝ≥0∞}, (∀ tq Q, ε tq Q ≤ ε' tq Q) → SEw ε → SEw ε'
  /-- `errSE` is at most the configuration's figure. -/
  errSE_le_atFigures : ∀ tq Q, errSE tq Q ≤ simExtractionErrorQROMAtFigures R F tq Q
  /-- Unruh's simulation-sound extractability in the QROM, fresh, at `errSE`. -/
  unruh : SEf errSE
  /-- Unruh's simulation-sound extractability for tests answered by the simulated oracle, at
  `errSEo`. -/
  unruhSimOracle : SEo errSEo

/-- **The ROM simulation-extraction facts of an argument**: weak online simulation extractability
in the classical random-oracle model (`SEw`) at the error `errSE`, `SEw` at every larger error, and
`errSE` within its figure `errSEFig` at the configuration's figures:
`simExtractionErrorROMAtFigures` at the configuration's own argument
(`SimExtractionROMFacts.published`), `Sealed.simExtractionErrorROMAtFigures` at its sealed argument
(`SimExtractionROMFacts.sealed`). -/
structure SimExtractionROMFacts
    (SEw : (ℕ → ℕ → ℝ≥0∞) → Prop)
    (errSE errSEFig : ℕ → ℕ → ℝ≥0∞) : Prop where
  /-- Weak online simulation extractability in the ROM at `errSE`. -/
  weakOnline : SEw errSE
  /-- `SEw` holds at every larger error. -/
  weakOnline_mono : ∀ {ε ε' : ℕ → ℕ → ℝ≥0∞}, (∀ tq Q, ε tq Q ≤ ε' tq Q) → SEw ε → SEw ε'
  /-- `errSE` is at most its figure. -/
  errSE_le_atFigures : ∀ tq Q, errSE tq Q ≤ errSEFig tq Q

end ArgumentFacts

universe u

open Common in
/-- **The typed classical knowledge error of the configuration's argument is at most its
extraction error** (`GrantedFacts.error_le`, `GrantedFacts.errorSum_le`, `GrantedFacts.k_eq`, the
`m` trees by `card_treeSig_eq`). -/
theorem knowledgeErrorROMTyped_le_extractionErrorROM (R : Configuration.{u}) (F : R.GrantedFacts)
    (C : R.ProofSystem) (t : ℕ) :
    knowledgeErrorROMTyped (baseSetting R F C).k t R.kq
        (Fintype.card (argument (setting R F C)).TreeSig) (maxError (R.sound C).error)
        (∑ c, (R.sound C).error c) ≤ extractionErrorROM R F C t := by
  rw [show Fintype.card (argument (setting R F C)).TreeSig = (R.iop C).m from
    (R.T C).card_treeSig_eq R.kS (F.hb C)]
  show knowledgeErrorROMTyped (R.T C).k t R.kq (R.iop C).m (maxError (R.sound C).error)
    (∑ c, (R.sound C).error c) ≤ knowledgeErrorROMSum R F C R.errorSum t
  exact (knowledgeErrorROMTyped_mono le_rfl (F.error_le C) (F.errorSum_le C)).trans_eq
    (by rw [F.k_eq C])

open Common in
/-- **The knowledge facts of the configuration's argument** (`KnowledgeFacts` at `setting R F C`):
from the slot theorems (`SPBCS.onlineExtracts_toQVerifier_slot` and its companions), the typed
theorems in the ROM (`SPBCS.onlineExtracts_toRVerifier_typed`,
`SPBCS.soundness_toRVerifier_typed`) and the configuration's error bounds
(`knowledgeError_slot_le`, `knowledgeErrorROMTyped_le_extractionErrorROM`).

The hypothesis `R.sealing = .unsealed` ties the facts to the configuration's seal form; the proof
does not read it. -/
theorem KnowledgeFacts.published (R : Configuration.{u}) (F : R.GrantedFacts) (C : R.ProofSystem)
    (_hs : R.sealing = .unsealed) :
    KnowledgeFacts R (setting R F C) (argument (setting R F C)).NIProof R.kq (verifierQROM R F C)
      (verifierROM R F C) (extractor R F C) (maxError (R.sound C).error)
      (extractionErrorQROM R F C) (extractionErrorROM R F C) where
  knowledge 𝒢 := SPBCS.onlineExtracts_toQVerifier_slot
    ((R.sound C).causal_rbr.mapWit F.witnessMap_mem) (verifierQueries_le R F C) 𝒢
  soundness 𝒜 := SPBCS.soundness_toQVerifier_slot (E := (R.iop C).extractor.mapWit R.witnessMap)
    ((R.sound C).causal_rbr.mapWit F.witnessMap_mem) (verifierQueries_le R F C) 𝒜
  knowledgeROM 𝒢 := (SPBCS.onlineExtracts_toRVerifier_typed
    ((R.sound C).causal_rbr.mapWit F.witnessMap_mem) (verifierQueries_le R F C) 𝒢).mono le_rfl
    (knowledgeErrorROMTyped_le_extractionErrorROM R F C _)
  soundnessROM 𝒜 := (SPBCS.soundness_toRVerifier_typed
    (E := (R.iop C).extractor.mapWit R.witnessMap)
    ((R.sound C).causal_rbr.mapWit F.witnessMap_mem) (verifierQueries_le R F C) 𝒜).trans
    (knowledgeErrorROMTyped_le_extractionErrorROM R F C _)
  knowledgeError_le t := by
    rw [show Fintype.card (argument (setting R F C)).TreeSig = (R.iop C).m from
      (R.T C).card_treeSig_eq R.kS (F.hb C)]
    exact knowledgeError_slot_le R F C (t + R.kq)
  errQ_mono := by
    intro a b h
    exact knowledgeErrorQROM_mono R F C (Nat.add_le_add_right h _)
  errR_mono := by
    intro a b h
    exact extractionErrorROM_mono R F C h

open Common in
/-- **The completeness facts of the configuration's argument** (`CompletenessFacts` at `setting R F
C`): from the end-to-end theorem (`GrantedFacts.e2e`) and the configuration's bounds (`overrun_le`,
`keyCollision_mono`, `GrantedFacts.k_eq`).

The hypothesis `R.sealing = .unsealed` ties the facts to the configuration's seal form; the proof
does not read it. -/
theorem CompletenessFacts.published (R : Configuration.{u}) (F : R.GrantedFacts)
    (C : R.ProofSystem) (_hs : R.sealing = .unsealed) :
    CompletenessFacts R F (setting R F C) (Rejects R F C) (honestProof R F C) (prover R F C)
      (coinLaw R F C)
      (verifierROM R F C) (verifierQROM R F C) (AdaptiveCompleteness.claimOf R F C) where
  complete := by
    intro Inp relH H r s y hy
    rcases r with ⟨σ, c, ν⟩
    have hp : ∀ h, ((prover R F C H).toFn.prove h s y
        { salt := σ, coins := { iop := c, merkleSalts := ν } }).val =
          (setting R F C).prove (RealizedProgram.ProofSystem.IOP.honest (honestProver R F C H) y c) s
            σ (baseSetting R F C).encoder (ν ∘ Pos.withGrinding (R.iop C).grind (setting R F C)) h
            ((baseSetting R F C).queries s) := fun h =>
      (argument (setting R F C)).toFn_niProver (baseSetting R F C).layout _
        ((R.T C).grindSearch R.kS (F.hb C)) ((R.T C).encoders R.kS (F.hb C))
        ((R.T C).colsIgnoreNonce R.kS (F.hb C)) ((R.T C).viewEncoder R.kS (F.hb C))
        ((proofFormat R F C).withGrinding (R.iop C).grind (setting R F C)) h s y _
    refine le_of_eq_of_le (congrArg (probUniform _) (funext fun h => congrArg Not (congrArg
      (fun π => (argument (setting R F C)).Accepts h s π (queries R F C s)) (hp h)))) ?_
    have h := ((F.e2e C H (verifierQueries_le R F C)
      (proofFormat R F C)).completeness c).completeness
      s y (ν ∘ Pos.withGrinding (R.iop C).grind (setting R F C)) σ hy
    rwa [ROM.probUniform_unit_prod] at h
  overrun_le := Common.overrun_le R F C
  keyCollision_le := by
    show _ ≤ SPBCS.keyCollision R.keys R.k
    rw [← F.k_eq C, SPBCS.keyCollisionBound]
    exact SPBCS.keyCollision_mono (F.keys_le C) _
  searchFailure_le := F.searchFailure_le C
  kS_eq := rfl
  completeROM H := (F.e2e C H (verifierQueries_le R F C) (proofFormat R F C)).completeROM
  completeQROM H := (F.e2e C H (verifierQueries_le R F C) (proofFormat R F C)).completeQROM

open Common in
open Classical in
/-- **The privacy facts of the configuration's argument** (`PrivacyFacts` at `setting R F C`): from
the end-to-end theorem (`GrantedFacts.e2e`) and the configuration's bounds (`overrun_le`,
`keyCollision_mono`, `card_pos`, `GrantedFacts.k_eq`).

The hypothesis `R.sealing = .unsealed` ties the facts to the configuration's seal form; the proof
does not read it. -/
theorem PrivacyFacts.published (R : Configuration.{u}) (F : R.GrantedFacts) (C : R.ProofSystem)
    (_hs : R.sealing = .unsealed) :
    PrivacyFacts R F (setting R F C) (prover R F C) (coinLaw R F C) (simulator R F C)
      (fun {_} {_} H {_} D => (R.T C).prover R.kS (F.hb C) (proofFormat R F C)
        (drawProver (RealizedProgram.ProofSystem.IOP.honest (honestProver R F C H)) D.draw))
      (fun H => (argument (setting R F C)).proverProofLaw (prover R F C H) (coinLaw R F C H)) where
  zeroKnowledge := by
    intro Inp relH H X' W' _ _ _ _ fx fw
    classical
    exact .of_everlastingZeroKnowledge
      ((F.e2e C H (verifierQueries_le R F C) (proofFormat R F C)).zeroKnowledge.zeroKnowledge
        _ _ fx fw)
  zeroKnowledgeOfSampler := by
    intro Inp relH H U D relU η hD
    exact (F.e2e C H (verifierQueries_le R F C)
      (proofFormat R F C)).zeroKnowledge.zeroKnowledgeOfSampler
      D relU η hD
  zeroKnowledgeROM H :=
    (F.e2e C H (verifierQueries_le R F C) (proofFormat R F C)).zeroKnowledge.zeroKnowledgeROM
  zeroKnowledgeQueryCounted := by
    intro Inp relH H X' W' _ _ _ _ fx fw
    classical
    exact .of_zeroKnowledge
      ((F.e2e C H (verifierQueries_le R F C)
        (proofFormat R F C)).zeroKnowledge.zeroKnowledgeQueryCounted _ _ fx fw)
  zeroKnowledgeROMQuery H := by
    classical
    unfold NARG.ROM.ZeroKnowledgeOn
    exact (F.e2e C H (verifierQueries_le R F C)
      (proofFormat R F C)).zeroKnowledge.zeroKnowledgeROMQuery
  witnessIndist H eX eW Q ℓ :=
    (F.e2e C H (verifierQueries_le R F C) (proofFormat R F C)).witnessIndist eX eW Q ℓ
  overrun_le := Common.overrun_le R F C
  keyCollision_le := by
    show _ ≤ SPBCS.keyCollision R.keys R.k
    rw [← F.k_eq C, SPBCS.keyCollisionBound]
    exact SPBCS.keyCollision_mono (F.keys_le C) _
  kS_eq := rfl
  kN_eq := by
    change 2 * (R.T C).k = _
    rw [F.k_eq C]
  card_pos := Common.card_pos R F C

open Common in
open Classical in
/-- **The QROM simulation-extraction facts of the configuration's argument** (`SimExtractionFacts`
at `setting R F C`): from the slot theorems
(`SPBCS.ProofSystemTranscript.simOnlineExtractability_slot` and its companions) and
`simExtractionErrorQROM_le_atFigures`.

The hypothesis `R.sealing = .unsealed` ties the facts to the configuration's seal form; the proof
does not read it. -/
theorem SimExtractionFacts.published (R : Configuration.{u}) (F : R.GrantedFacts)
    (C : R.ProofSystem) (_hs : R.sealing = .unsealed) :
    SimExtractionFacts R F
      (fun ε => (argument (setting R F C)).WeakOnlineSimulationExtractable (Common.proofBound R F)
        (queries R F C) R.rel (extractor R F C) R.kq (simulatorQROM R F C) ε)
      (fun ε => (argument (setting R F C)).SimulationSoundExtractableFresh (Common.proofBound R F)
        (queries R F C) R.rel (extractor R F C) R.kq (simulatorQROM R F C) ε)
      (fun ε => (argument (setting R F C)).SimulationSoundExtractableSimOracle
        (Common.proofBound R F)
        (queries R F C) R.rel (extractor R F C) R.kq (simulatorQROM R F C) ε)
      (simExtractionErrorQROM R F C) (simExtractionErrorSimOracle R F C) where
  weakOnline := by
    show (argument (setting R F C)).WeakOnlineSimulationExtractable _ _ _ _ _ _ _
    rw [extractor_eq R F C]
    exact ProofSystemTranscript.simOnlineExtractability_slot (R.sound C) F.witnessMap_mem
      (verifierQueries_le R F C) (proofFormat R F C) (R.honest C R.strategy)
  weakOnline_mono := by
    intro ε ε' hε h
    exact SPBCS.WeakOnlineSimulationExtractable.mono (hse := h) (hε := hε)
  errSE_le_atFigures := simExtractionErrorQROM_le_atFigures R F C
  unruh := by
    show (argument (setting R F C)).SimulationSoundExtractableFresh _ _ _ _ _ _ _
    rw [extractor_eq R F C]
    exact ProofSystemTranscript.simExtractability_slot (R.sound C) F.witnessMap_mem
      (verifierQueries_le R F C) (proofFormat R F C) (R.honest C R.strategy)
  unruhSimOracle := by
    show (argument (setting R F C)).SimulationSoundExtractableSimOracle _ _ _ _ _ _ _
    rw [extractor_eq R F C]
    exact ProofSystemTranscript.simExtractabilitySimOracle_slot (R.sound C) F.witnessMap_mem
      (verifierQueries_le R F C) (proofFormat R F C) (R.honest C R.strategy)

open Common in
/-- **The ROM simulation-extraction facts of the configuration's argument**
(`SimExtractionROMFacts` at `setting R F C`): from the slot theorem
(`SPBCS.ProofSystemTranscript.simExtractabilityROM_slot`) and
`simExtractionErrorROM_le_atFigures`.

The hypothesis `R.sealing = .unsealed` ties the facts to the configuration's seal form; the proof
does not read it. -/
theorem SimExtractionROMFacts.published (R : Configuration.{u}) (F : R.GrantedFacts)
    (C : R.ProofSystem) (_hs : R.sealing = .unsealed) :
    SimExtractionROMFacts
      (fun ε => (argument (setting R F C)).WeakOnlineSimulationExtractableROM
        (Common.proofBound R F) (queries R F C) R.rel (extractor R F C) R.kq
        (simulator R F C).prog (simQueries R F C) ε)
      (simExtractionErrorROM R F C) (simExtractionErrorROMAtFigures R F) where
  weakOnline := by
    show (argument (setting R F C)).WeakOnlineSimulationExtractableROM _ _ _ _ _ _ _ _
    rw [extractor_eq R F C]
    exact ProofSystemTranscript.simExtractabilityROM_slot (R.sound C) F.witnessMap_mem
      (verifierQueries_le R F C) (proofFormat R F C) (R.honest C R.strategy)
  weakOnline_mono := by
    intro ε ε' hε h
    exact SPBCS.WeakOnlineSimulationExtractableROM.mono (hse := h) (hε := hε)
  errSE_le_atFigures := simExtractionErrorROM_le_atFigures R F C

section KnowledgeHeadlines

open Common

variable (R : Configuration)
  {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  {γ : GrindRoles n} {tm : SPTerm ι} {I : SPIOP P tm R.Stmt} {Mg : Merges tm}
  {kMin : ℕ} {F₀ : Setting I Mg kMin}
  {S : F₀.model.Grinding γ}
  {Pf : Type}
  {kq : ℕ}
  {VQ : NARG.QROM.Verifier (queryBits F₀.k F₀.kN F₀.kS F₀.L) F₀.k F₀.e (Claim R.Stmt Pf) R.Stmt}
  {V : NARG.ROM.Verifier (Query F₀.k F₀.kN F₀.kS F₀.L) (Out F₀.k F₀.e) (Claim R.Stmt Pf) R.Stmt}
  {E : CausalExtractor (withGrindingP P γ) tm R.Stmt R.Wit}
  {κ : ℝ≥0}
  {errQ errR : ℕ → ℝ≥0∞}
  (knowledgeFacts : KnowledgeFacts R S Pf kq VQ V E κ errQ errR)

include knowledgeFacts

namespace Common

/-! ## Knowledge soundness and soundness -/

/-- **Knowledge soundness of the argument at `t` quantum queries: online extractability**
(DFMS22 Definition 3.1, p. 10, with CMS19's compressed oracle as the oracle simulator,
`εsim = 0` and a quantum auxiliary output; `KnowledgeFacts.knowledge`) against every `t`-query
adversary of `def:adversary` that makes no proof queries (`Quantum.QueryBoundedAdversary`) whose
output is a statement, a proof and a classical value in `Z`: the state of the adversary's register
after measuring only its output is the same in the coherent extraction run as in the real run, and
in the extraction run the verifier `VQ` accepts while the database extractor at `E` returns no
witness of the relation with probability at most `errQ t`. At the configuration's argument,
the extraction error is the proof system's quantum knowledge error at `t + kq`
with the collision coefficient `max 2 m + 1`, `m` the domains of its IOP
(`SPBCS.ProofSystemTranscript.knowledge_slot`), at most the paper's `errks(t)` (`thm:e2e`(2),
`extractionErrorQROM_le_atFigures`). -/
@[config_template headline]
theorem knowledge_soundness_qrom_at {Zo : Type} {t : ℕ} (𝒢 : KnowledgeAdversaryQROM S Pf Zo t) :
    𝒢.OnlineExtracts VQ NARG.QROM.compressedSim R.rel (extractorQROM S E) 0 (errQ t) :=
  (knowledgeFacts.knowledge 𝒢).mono le_rfl (knowledgeFacts.knowledgeError_le t)

/-- **Soundness of the argument at `t` quantum queries** (`KnowledgeFacts.soundness`): every
`t`-query adversary of `def:adversary` that makes no proof queries outputs a statement without a
witness of the relation and a proof the verifier `VQ` accepts with probability at most `errQ t`;
at the configuration's argument, at most the paper's `errks(t)` (`thm:e2e`(2),
`extractionErrorQROM_le_atFigures`). -/
@[config_template headline]
theorem soundness_qrom_at {t : ℕ} (𝒜 : SoundnessAdversaryQROM S Pf t) :
    𝒜.acceptsFalse VQ R.rel ≤ errQ t :=
  (knowledgeFacts.soundness 𝒜).trans (knowledgeFacts.knowledgeError_le t)

/-- **Knowledge soundness of the argument in the classical random-oracle model at `t` queries:
online extractability against the lazily sampled oracle** (`KnowledgeFacts.knowledgeROM`): for
every classical `t`-query adversary that makes no proof queries (`ROM.QueryBoundedAdversary`) with
an auxiliary output in `Z`, the extraction run has the real run's law of the output and the
verdict, and in it the verifier `V` accepts while the database extractor at `E`, reading the table
of the adversary's and the verifier's `kq` queries, returns no witness of the relation with
probability at most `errR t`. At the configuration's argument, the extraction
error charges the round errors and the collisions by entry class: `t · errorMax/2^errorExp +
errorSum/2^errorExp + errorMax/2^errorExp + (t + kq)(max 2 m + 1)(t + kq)/2^(8k)`, `m` the domains
of the proof system's IOP (`SPBCS.ProofSystemTranscript.knowledgeROM_typed`,
`GrantedFacts.errorSum_le`), at most `extractionErrorROMAtFigures t`, the paper's `errks^C(t)`
at `t + kq` (`thm:e2e`(2), `extractionErrorROM_le_atFigures`). At the configuration's sealed
argument, the extraction error is the sealed one, `Sealed.extractionErrorROM`:
`t · errorMax/2^errorExp + (max 2 m + 1) C(t + kq, 2)/2^(8k) + kq/2^(8k)`
(`SPBCS.ProofSystemTranscript.sealedKnowledgeROM`). -/
@[config_template headline]
theorem knowledge_soundness_rom_at {Zo : Type} {t : ℕ} (𝒢 : KnowledgeAdversaryROM S Pf Zo t) :
    𝒢.OnlineExtracts V NARG.ROM.OracleSampler.lazy.law R.rel (extractorROM S E) 0 (errR t) :=
  knowledgeFacts.knowledgeROM 𝒢

/-- **Soundness of the argument in the classical random-oracle model at `t` queries**
(`KnowledgeFacts.soundnessROM`): every classical `t`-query adversary that makes no proof queries
outputs a statement without a witness of the relation and a proof the verifier `V` accepts with
probability at most `errR t`; at the configuration's argument, at most the paper's `errks^C(t)`
(`thm:e2e`(2), `extractionErrorROM_le_atFigures`); at the configuration's sealed argument, the
sealed extraction error `Sealed.extractionErrorROM`. -/
@[config_template headline]
theorem soundness_rom_at {t : ℕ} (𝒜 : SoundnessAdversaryROM S Pf t) :
    𝒜.acceptsFalse V R.rel ≤ errR t :=
  knowledgeFacts.soundnessROM 𝒜

/-- **Knowledge soundness of the argument at the quantum query cap `qQ`** (online
extractability, DFMS22 Definition 3.1, p. 10, with CMS19's compressed oracle as the oracle
simulator and simulation error `0`): for every adversary of `def:adversary` that makes no proof
queries, with at most `qQ` queries and an auxiliary output, the extraction run leaves the
adversary's register in its real-run state at every output and verdict, and in it the verifier
`VQ` accepts while the database extractor returns no witness with probability at most `errQ qQ`
(`knowledge_soundness_qrom_at`, `KnowledgeFacts.errQ_mono`). -/
@[config_template]
theorem knowledge_soundness_qrom {Zo : Type} {t : ℕ} (𝒢 : KnowledgeAdversaryQROM S Pf Zo t)
    (ht : t ≤ R.qQ) :
    𝒢.OnlineExtracts VQ NARG.QROM.compressedSim R.rel (extractorQROM S E) 0 (errQ R.qQ) :=
  (knowledge_soundness_qrom_at R knowledgeFacts 𝒢).mono le_rfl (knowledgeFacts.errQ_mono ht)

/-- **Soundness of the argument at the quantum query cap `qQ`**: every adversary of
`def:adversary` that makes no proof queries, with at most `qQ` queries, outputs a statement without
a witness of the relation and an accepted proof with probability at most `errQ qQ`
(`soundness_qrom_at`, `KnowledgeFacts.errQ_mono`). -/
@[config_template]
theorem soundness_qrom {t : ℕ} (𝒜 : SoundnessAdversaryQROM S Pf t) (ht : t ≤ R.qQ) :
    𝒜.acceptsFalse VQ R.rel ≤ errQ R.qQ :=
  (soundness_qrom_at R knowledgeFacts 𝒜).trans (knowledgeFacts.errQ_mono ht)

/-- **Knowledge soundness of the argument in the classical random-oracle model at the classical
query cap `qR`** (online extractability against the lazily sampled oracle): for every classical
adversary that makes no proof queries, with at most `qR` queries and an auxiliary output, the
extraction run has the real run's law of the output and the verdict, and in it the verifier `V`
accepts while the database extractor returns no witness with probability at most `errR qR`
(`knowledge_soundness_rom_at`, `KnowledgeFacts.errR_mono`). -/
@[config_template]
theorem knowledge_soundness_rom {Zo : Type} {t : ℕ} (𝒢 : KnowledgeAdversaryROM S Pf Zo t)
    (ht : t ≤ R.qR) :
    𝒢.OnlineExtracts V NARG.ROM.OracleSampler.lazy.law R.rel (extractorROM S E) 0 (errR R.qR) :=
  (knowledge_soundness_rom_at R knowledgeFacts 𝒢).mono le_rfl (knowledgeFacts.errR_mono ht)

/-- **Soundness of the argument in the classical random-oracle model at the classical query cap
`qR`**: every classical adversary that makes no proof queries, with at most `qR` queries, outputs a
statement without a witness of the relation and an accepted proof with probability at most
`errR qR` (`soundness_rom_at`, `KnowledgeFacts.errR_mono`). -/
@[config_template]
theorem soundness_rom {t : ℕ} (𝒜 : SoundnessAdversaryROM S Pf t) (ht : t ≤ R.qR) :
    𝒜.acceptsFalse V R.rel ≤ errR R.qR :=
  (soundness_rom_at R knowledgeFacts 𝒜).trans (knowledgeFacts.errR_mono ht)

end Common

end KnowledgeHeadlines

section CompletenessHeadlines

open Common

variable (R : Configuration) (F : R.GrantedFacts)
  {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  {γ : GrindRoles n} {tm : SPTerm ι} {I : SPIOP P tm R.Stmt} {Mg : Merges tm}
  {kMin : ℕ} {F₀ : Setting I Mg kMin}
  {S : F₀.model.Grinding γ}
  {Co : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)}, HonestStrategy R F relH → Type}
  {rej : Oracle S → R.Stmt → (argument S).NIProof → Prop}
  {honestProof : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)}
      (H : HonestStrategy R F relH), Oracle S → R.Stmt → Inp → Co H → (argument S).NIProof}
  {k' kN' kS' L' e' : ℕ}
  {Po Cl : Type}
  {Cp : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)}, HonestStrategy R F relH → Type}
  {prover : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH),
      NARG.Prover (Query k' kN' kS' L') (Out k' e') R.Stmt Inp Po (Cp H)}
  {coinLaw : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH),
      PMF (Cp H)}
  {Vc : NARG.ROM.Verifier (Query k' kN' kS' L') (Out k' e') Cl R.Stmt}
  {VQc : NARG.QROM.Verifier (queryBits k' kN' kS' L') k' e' Cl R.Stmt}
  {claimOf : R.Stmt → Po → Cl}
  (completenessFacts : CompletenessFacts R F S rej honestProof prover coinLaw Vc VQc claimOf)

include completenessFacts

namespace Common

/-! ## Completeness -/

/-- **Completeness of the argument** (paper `thm:e2e`(1) at a fixed statement:
`CompletenessFacts.complete` with `CompletenessFacts.overrun_le`,
`CompletenessFacts.keyCollision_le` and `CompletenessFacts.searchFailure_le`): on an honest input `y` at the statement `s`, at every value
`r` of the honest prover's coins (`Co`: at the configuration's argument the salt, the IOP prover's
coins and the Merkle salts), over a uniform oracle the honest proof is rejected (`rej`) with
probability at most `err H + rounds/2^chernoff + C(keys, 2)/2^(8k) + searchFailure` (the
strategy's completeness error, the overrun, the key collisions and the search failure). -/
@[config_template headline]
theorem completeness {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH)
    (r : Co H) {s : R.Stmt} {y : Inp} (hy : (s, y) ∈ R.hrel relH) :
    Pr[h ← Oracle S : rej h s (honestProof H h s y r)] ≤ completenessError R F H :=
  (completenessFacts.complete H r hy).trans <| by
    rw [SPBCS.completenessError]
    exact add_le_add (add_le_add (add_le_add le_rfl completenessFacts.overrun_le)
      completenessFacts.keyCollision_le) completenessFacts.searchFailure_le

/-- **Completeness of the argument at a drawn honest input** (the `completenessOfSampler` form of
`Common.completeness`, `WitnessSampler.prob_draw_le`): for a witness sampler `D` whose honest input
on the proof query `u` is outside the honest relation at the statement `s` with probability at most
`η` (`hD`), at every value `r` of the honest prover's coins, over the sampler's coins and a uniform
oracle the honest proof at the drawn input is rejected with probability at most
`err H + rounds/2^chernoff + C(keys, 2)/2^(8k) + searchFailure + η`. -/
@[config_template]
theorem completeness_of_sampler {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH) (r : Co H) {U : Type} (D : WitnessSampler U Inp)
    {s : R.Stmt} {u : U} {η : ℝ≥0} (hD : D.MissesAtMostAt (R.hrel relH) s u η) :
    Pr[d ← D.Draw (Oracle S) : rej d.oracle s (honestProof H d.oracle s (D.draw u d.coins) r)] ≤
      completenessError R F H + η :=
  D.prob_draw_le hD (fun y h => rej h s (honestProof H h s y r))
    fun _ hy => completeness R F completenessFacts H r hy

/-- **Completeness of the argument on its honest inputs** (`Common.completeness` at the fixed
honest strategy, whose completeness error is `0`): on a valid honest input `y` at its statement, at
every value of the honest prover's coins, over a uniform oracle the honest proof is rejected with
probability at most `rounds/2^chernoff + C(keys, 2)/2^(8k) + searchFailure`. -/
@[config_template headline]
theorem completeness_honest (r : Co R.strategy) (y : R.HonestIn) :
    Pr[h ← Oracle S : rej h (R.stmtOfHonest y)
        (honestProof R.strategy h (R.stmtOfHonest y) y r)] ≤
      overrunBound R F + keyCollisionBound R F + searchFailureBound R F := by
  have h := completeness R F completenessFacts R.strategy r (F.stmtOfHonest_mem y)
  rwa [completenessError, F.exact, ENNReal.coe_zero, zero_add] at h

end Common

namespace AdaptiveCompleteness

/-- **Completeness of the argument in the ROM** (paper `thm:e2e`(1) in the ROM; `def:narg-complete`,
`NARG.ROM.Complete`; Unruh 2017 Definition 5, p. 14; `CompletenessFacts.completeROM`): at every
honest strategy `H`, the prover `prover`, with its coin law, is complete for the verifier `Vc`:
every classical `t`-query adversary that outputs a statement and an honest input after its queries
makes the honest proof of a valid pair rejected with probability at most `err H + rounds/2^chernoff
+ C(keys, 2)/2^(8k) + searchFailure + t/2^(8 kS)`. -/
@[config_template headline]
theorem completeness_adaptive_rom {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH) :
    NARG.ROM.Complete (prover H) (coinLaw H) Vc claimOf (R.hrel relH)
      (completenessErrorROM R F H) :=
  fun t 𝒜 => (completenessFacts.completeROM H t 𝒜).trans <| by
    have hS : (t : ℝ≥0∞) / 2 ^ (8 * F₀.kS) = t / 2 ^ (8 * R.kS) := by
      rw [completenessFacts.kS_eq]
    beta_reduce
    rw [hS]
    exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl completenessFacts.overrun_le)
      completenessFacts.keyCollision_le) completenessFacts.searchFailure_le) le_rfl

/-- **Completeness of the argument in the QROM** (paper `thm:e2e`(1) in the QROM;
`def:narg-complete`, `NARG.QROM.Complete`; Unruh 2017 Definition 5, p. 14;
`CompletenessFacts.completeQROM`): at every honest strategy `H`, the prover `prover` run through
`queryEncoding`, with its coin law, is complete for the verifier `VQc`: every `t`-query adversary
of `def:adversary` that outputs a statement and an honest input after its queries makes the honest
proof of a valid pair rejected with probability at most
`err H + rounds/2^chernoff + C(keys, 2)/2^(8k) + searchFailure + 2 t/2^(4 kS)`. -/
@[config_template headline]
theorem completeness_adaptive_qrom {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH) :
    NARG.QROM.Complete queryEncoding (prover H) (coinLaw H) VQc claimOf (R.hrel relH)
      (completenessErrorQROM R F H) :=
  fun t 𝒜 => (completenessFacts.completeQROM H t 𝒜).trans <| by
    have hS : 2 * (t : ℝ≥0∞) / 2 ^ (4 * F₀.kS) = 2 * t / 2 ^ (4 * R.kS) := by
      rw [completenessFacts.kS_eq]
    beta_reduce
    rw [hS]
    exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl completenessFacts.overrun_le)
      completenessFacts.keyCollision_le) completenessFacts.searchFailure_le) le_rfl

/-- **Completeness of the argument in the ROM on its honest inputs** (`completeness_adaptive_rom`
at the fixed honest strategy, whose completeness error is `0`): the prover is complete for the
verifier at error `rounds/2^chernoff + C(keys, 2)/2^(8k) + searchFailure + t/2^(8 kS)` against
classical `t`-query adversaries. -/
@[config_template]
theorem completeness_adaptive_honest_rom :
    NARG.ROM.Complete (prover R.strategy) (coinLaw R.strategy) Vc claimOf (R.hrel R.relH)
      fun t => overrunBound R F + keyCollisionBound R F + searchFailureBound R F +
        t / 2 ^ (8 * R.kS) :=
  fun t 𝒜 => (completeness_adaptive_rom R F completenessFacts R.strategy t 𝒜).trans_eq <| by
    rw [completenessErrorROM, Common.completenessError, F.exact, ENNReal.coe_zero, zero_add]

/-- **Completeness of the argument in the QROM on its honest inputs** (`completeness_adaptive_qrom`
at the fixed honest strategy, whose completeness error is `0`): the prover is complete for the
verifier at error `rounds/2^chernoff + C(keys, 2)/2^(8k) + searchFailure + 2 t/2^(4 kS)` against
`t`-query adversaries of `def:adversary`. -/
@[config_template]
theorem completeness_adaptive_honest_qrom :
    NARG.QROM.Complete queryEncoding (prover R.strategy) (coinLaw R.strategy) VQc claimOf
      (R.hrel R.relH) fun t => overrunBound R F + keyCollisionBound R F + searchFailureBound R F +
        2 * t / 2 ^ (4 * R.kS) :=
  fun t 𝒜 => (completeness_adaptive_qrom R F completenessFacts R.strategy t 𝒜).trans_eq <| by
    rw [completenessErrorQROM, Common.completenessError, F.exact, ENNReal.coe_zero, zero_add]

end AdaptiveCompleteness

namespace PaperRelation

/-- **Completeness of the argument on the relation's pairs** (`Common.completeness_honest` at the
honest input `B.honestOf x w hp` of a pair `(x, w)` of `B.rel`, at the statement `x`): at every
value of the honest prover's coins, over a uniform oracle the honest proof of `p`'s statement is
rejected with probability at most `rounds/2^chernoff + C(keys, 2)/2^(8k) + searchFailure`. -/
@[config_template headline]
theorem completeness_of_rel (B : R.HonestOf) (r : Co R.strategy) {x : R.Stmt} {w : R.Wit}
    (hp : (x, w) ∈ B.rel) :
    Pr[h ← Oracle S : rej h x (honestProof R.strategy h x (B.honestOf x w hp) r)] ≤
      overrunBound R F + keyCollisionBound R F + searchFailureBound R F := by
  have h := completeness_honest R F completenessFacts r (B.honestOf x w hp)
  rwa [B.stmtOfHonest_honestOf x w hp] at h

end PaperRelation

end CompletenessHeadlines

section PrivacyHeadlines

-- The instances on the argument's types are implicit: the facts determine them.

open Common

variable (R : Configuration) (F : R.GrantedFacts)
  {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  {γ : GrindRoles n} {tm : SPTerm ι} {I : SPIOP P tm R.Stmt} {Mg : Merges tm}
  {kMin : ℕ} {F₀ : Setting I Mg kMin}
  {S : F₀.model.Grinding γ}
  {k' kN' kS' L' e' : ℕ}
  {Po SC : Type}
  {_ : Fintype Po}
  {_ : DecidableEq Po}
  {_ : Fintype SC}
  {_ : DecidableEq SC}
  {Cp : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)}, HonestStrategy R F relH → Type}
  {_ : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH),
    Fintype (Cp H)}
  {_ : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH),
    DecidableEq (Cp H)}
  {prover : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH),
      NARG.Prover (Query k' kN' kS' L') (Out k' e') R.Stmt Inp Po (Cp H)}
  {coinLaw : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH),
      PMF (Cp H)}
  {simulator : NARG.Simulator (Query k' kN' kS' L') (Out k' e') R.Stmt (Option Po) SC}
  {Cd : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)}, HonestStrategy R F relH →
      ∀ {U : Type}, WitnessSampler U Inp → Type}
  {_ : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH) {U : Type}
      (D : WitnessSampler U Inp), Fintype (Cd H D)}
  {_ : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH) {U : Type}
      (D : WitnessSampler U Inp), DecidableEq (Cd H D)}
  {_ : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH) {U : Type}
      (D : WitnessSampler U Inp), Nonempty (Cd H D)}
  {drawn : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH)
      {U : Type} (D : WitnessSampler U Inp),
      NARG.Prover (Query k' kN' kS' L') (Out k' e') R.Stmt U Po (Cd H D)}
  {Pl : Type}
  {proofLaw : ∀ {Inp : Type} {relH : Set (Valuation R F × Inp)}, HonestStrategy R F relH →
      (Query F₀.k F₀.kN F₀.kS F₀.L → Out F₀.k F₀.e) → R.Stmt → Inp → PMF Pl}
  (privacyFacts : PrivacyFacts R F S prover coinLaw simulator drawn proofLaw)

include privacyFacts

namespace Common

/-! ## Zero knowledge and witness indistinguishability -/

/-- **Zero knowledge of the argument** (paper `thm:e2e`(3) in the QROM:
`PrivacyFacts.zeroKnowledge`): everlasting zero knowledge for many adaptively chosen proofs (the
distinguisher receives the whole oracle after the last proof query) against query-bounded
adversaries (`NARG.QROM.EverlastingZeroKnowledge`) of the prover `prover` on the honest inputs,
against the simulator `simulator`, for statements and honest inputs read from any finite types, with
error `zkError (err H)`, the strategy's completeness error as the HVZK error. -/
@[config_template headline]
theorem everlasting_zero_knowledge_qrom {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH) {X' W' : Type} [Fintype X'] [DecidableEq X'] [Fintype W']
    [DecidableEq W'] (fx : X' → R.Stmt) (fw : W' → Inp) :
    NARG.QROM.EverlastingZeroKnowledgeOn (Prod.map fx fw ⁻¹' R.hrel relH) queryEncoding
      ((prover H).comap fx fw) (coinLaw H) (simulator.comap fx)
      ((argument S).zkError (R.err H)) :=
  privacyFacts.zeroKnowledge H fx fw

/-- **Zero knowledge of the argument at drawn honest inputs**
(`PrivacyFacts.zeroKnowledgeOfSampler`): the zero knowledge of `everlasting_zero_knowledge_qrom`
when each proof query of `relU` is answered at an honest input drawn by `D`, which misses the honest
relation with probability at most `η` (`hD`): against every query-bounded adversary, for statements
and proof queries read from any finite types (`SPBCS.EverlastingZeroKnowledgeOfFinite`), the prover
drawing its input (`drawn`) and the simulator are at most `zkError (err H) t Q + Q · η` apart. -/
@[config_template]
theorem everlasting_zero_knowledge_qrom_of_sampler {Inp : Type}
    {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH) {U : Type}
    (D : WitnessSampler U Inp) {relU : Set (R.Stmt × U)} {η : ℝ≥0}
    (hD : D.MissesAtMost (R.hrel relH) relU η) :
    SPBCS.EverlastingZeroKnowledgeOfFinite (drawn H D) simulator relU
      (fun t Q => (argument S).zkError (R.err H) t Q + Q * η) :=
  privacyFacts.zeroKnowledgeOfSampler H D hD

/-- **Witness indistinguishability of the argument** (paper `thm:e2e`(4):
`PrivacyFacts.witnessIndist`): unconditional (against a distinguisher given the whole random
oracle), adaptive multi-theorem witness indistinguishability (CY24 Definition 33.1.1, pp. 426-427,
at unbounded queries, p. 430) of the proof law `proofLaw` (at the configuration's argument, the
compiled honest prover's) on the honest inputs: for injective binary encodings `eX` of statements
and `eW` of honest inputs, against adversaries making `Q` proof queries, each a statement and two
honest inputs of total encoding length at most `ℓ` chosen as a function of the whole oracle and the
earlier proofs, every distinguisher of the oracle and the proofs has advantage at most
`Q · wiError (err H) (choiceCount ℓ)` (`SPBCS.WitnessIndistinguishableOfLength`), the strategy's
completeness error as the HVZK error. -/
@[config_template headline]
theorem unconditional_witness_indistinguishability {Inp : Type}
    {relH : Set (Valuation R F × Inp)} (H : HonestStrategy R F relH)
    (eX : SPBCS.BitEncoding R.Stmt) (eW : SPBCS.BitEncoding Inp) (Q ℓ : ℕ) :
    SPBCS.WitnessIndistinguishableOfLength (proofLaw H) eX eW (R.hrel relH) Q ℓ
      (Q * (argument S).wiError (R.err H) (SPBCS.choiceCount ℓ)) :=
  privacyFacts.witnessIndist H eX eW Q ℓ

/-- **Zero knowledge of the argument in the classical random-oracle model** (paper `thm:e2e`(3) in
the ROM: `PrivacyFacts.zeroKnowledgeROM`): everlasting zero knowledge for many adaptively chosen
proofs (the distinguisher receives the whole oracle after the last proof query) against
query-bounded classical adversaries (`NARG.ROM.EverlastingZeroKnowledge`), of the prover `prover`
against the simulator `simulator`, with error `zkErrorROM (err H)`. -/
@[config_template headline]
theorem everlasting_zero_knowledge_rom {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH) :
    NARG.ROM.EverlastingZeroKnowledgeOn (R.hrel relH) (prover H) (coinLaw H) simulator
      ((argument S).zkErrorROM (R.err H)) :=
  privacyFacts.zeroKnowledgeROM H

/-- **Zero knowledge of the argument on its honest inputs** (`everlasting_zero_knowledge_qrom` at
the fixed honest strategy, whose completeness error is `0`): everlasting zero knowledge for many
adaptively chosen proofs (the distinguisher receives the whole oracle after the last proof query)
against query-bounded adversaries of the prover on the valid honest inputs at their statements, at
the simulator, with error `zkError 0`. -/
@[config_template headline]
theorem everlasting_zero_knowledge_honest_qrom {X' W' : Type} [Fintype X'] [DecidableEq X']
    [Fintype W'] [DecidableEq W'] (fx : X' → R.Stmt) (fw : W' → R.HonestIn) :
    NARG.QROM.EverlastingZeroKnowledgeOn (Prod.map fx fw ⁻¹' R.hrel R.relH) queryEncoding
      ((prover R.strategy).comap fx fw) (coinLaw R.strategy) (simulator.comap fx)
      ((argument S).zkError 0) := by
  have h := everlasting_zero_knowledge_qrom R F privacyFacts R.strategy fx fw
  rwa [F.exact] at h

/-- **Zero knowledge of the argument in the ROM on its honest inputs**
(`everlasting_zero_knowledge_rom` at the fixed honest strategy, whose completeness error is `0`):
everlasting zero knowledge for many adaptively chosen proofs (the distinguisher receives the whole
oracle after the last proof query) against query-bounded classical adversaries of the prover on the
valid honest inputs at their statements, at the simulator, with error `zkErrorROM 0`. -/
@[config_template headline]
theorem everlasting_zero_knowledge_honest_rom :
    NARG.ROM.EverlastingZeroKnowledgeOn (R.hrel R.relH) (prover R.strategy)
      (coinLaw R.strategy) simulator ((argument S).zkErrorROM 0) := by
  have h := everlasting_zero_knowledge_rom R F privacyFacts R.strategy
  rwa [F.exact] at h

end Common

namespace ZeroKnowledgeROM

/-- **Query-counted zero knowledge of the argument in the classical random-oracle model**
(`PrivacyFacts.zeroKnowledgeROMQuery`): adaptive multi-theorem statistical zero knowledge (Unruh
2017 Definition 6, p. 14, with classical adversaries all of whose queries are counted,
`NARG.ROM.ZeroKnowledge`) of the prover against the simulator: every classical adversary with a
budget of `t` queries over all its steps, whose output does not read the final oracle, with `Q`
proof queries answered, has advantage at most
`Q t/2^(8 kS) + Q (Q - 1)/(2 · 2^(8 kS)) + Q · keyCollision keys k
+ Q (4 · pos · t + 4 (pos² Q + pos))/2^(16 k) + Q (rounds/2^chernoff + err H)`, a bound of the
spBCS error `SPBCS.zkErrorROMQuery (err H)` at the configuration's figures:
`PrivacyFacts.card_pos` gives `pos` positions, `PrivacyFacts.kN_eq` the Merkle salt length,
`PrivacyFacts.keyCollision_le` the key collisions and `PrivacyFacts.overrun_le` the overrun. -/
@[config_template]
theorem zero_knowledge_rom {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH) :
    NARG.ROM.ZeroKnowledgeOn (R.hrel relH) (prover H) (coinLaw H) simulator
      (zkErrorQueryROM R F H) := by
  classical
  unfold NARG.ROM.ZeroKnowledgeOn
  refine GordieHowe.ROM.ZeroKnowledge.mono (privacyFacts.zeroKnowledgeROMQuery H) fun t Q => ?_
  have hkc :
      (argument S).keyCollisionBound.toReal ≤ (SPBCS.keyCollision R.keys R.k).toReal :=
    ENNReal.toReal_mono (SPBCS.keyCollision_ne_top _ _) privacyFacts.keyCollision_le
  have hov : (argument S).overrun.toReal ≤ R.rounds / 2 ^ R.chernoff := by
    have h := ENNReal.toReal_mono (ENNReal.div_lt_top (by simp) (by simp)).ne
      privacyFacts.overrun_le
    rwa [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast,
      ENNReal.toReal_ofNat] at h
  have hU : (Fintype.card (argument S).Pos : ℝ) = R.pos := by
    exact_mod_cast privacyFacts.card_pos
  have hN : (2 : ℝ) ^ (8 * F₀.kN) = 2 ^ (16 * R.k) := by
    rw [privacyFacts.kN_eq]
    congr 1
    ring
  have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have hS : (2 : ℝ) ^ (8 * F₀.kS) = 2 ^ (8 * R.kS) := by rw [privacyFacts.kS_eq]
  rw [zkErrorQueryROM, Common.keyCollisionBound, SPBCS.zkErrorROMQuery, hU, hN, hS]
  exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl le_rfl)
    (mul_le_mul_of_nonneg_left hkc hQ)) le_rfl)
    (mul_le_mul_of_nonneg_left (add_le_add hov le_rfl) hQ)

end ZeroKnowledgeROM

namespace ZeroKnowledgeQROM

/-- **Query-counted zero knowledge of the argument in the QROM**
(`PrivacyFacts.zeroKnowledgeQueryCounted`): adaptive multi-theorem statistical zero knowledge with
every query counted (Unruh 2017 Definition 6, p. 14, over the paper's `(t, Q)`-adversaries,
`def:adversary`, `NARG.QROM.ZeroKnowledge`) of the prover against the simulator, for all finite
statement and witness types: every adversary making at most `t` queries on every branch, over all
its query slots and its post phase, with `Q` proof queries answered, has advantage at most
`4 Q t/2^(4 kS) + Q (Q - 1)/2^(8 kS) + Q · keyCollision keys k + Q (4 t √pos/2^(8 k)
+ 3 (pos + pos² Q + pos²)/2^(16 k)) + Q (rounds/2^chernoff + err H)`, a bound of the spBCS error
`SPBCS.zkErrorQuery (err H)` at the configuration's figures: `PrivacyFacts.card_pos` gives `pos`
positions, `PrivacyFacts.kN_eq` the Merkle salt length, `PrivacyFacts.keyCollision_le` the key
collisions and `PrivacyFacts.overrun_le` the overrun. -/
@[config_template]
theorem zero_knowledge_qrom {Inp : Type} {relH : Set (Valuation R F × Inp)}
    (H : HonestStrategy R F relH) {X' W' : Type} [Fintype X'] [DecidableEq X'] [Fintype W']
    [DecidableEq W'] (fx : X' → R.Stmt) (fw : W' → Inp) :
    NARG.QROM.ZeroKnowledgeOn (Prod.map fx fw ⁻¹' R.hrel relH) queryEncoding
      ((prover H).comap fx fw) (coinLaw H) (simulator.comap fx) (zkErrorQueryQROM R F H) := by
  have hb : ∀ t Q : ℕ, (argument S).zkErrorQuery (R.err H) t Q ≤ zkErrorQueryQROM R F H t Q := by
    intro t Q
    have hkc :
      (argument S).keyCollisionBound.toReal ≤ (SPBCS.keyCollision R.keys R.k).toReal :=
      ENNReal.toReal_mono (SPBCS.keyCollision_ne_top _ _) privacyFacts.keyCollision_le
    have hov : (argument S).overrun.toReal ≤ R.rounds / 2 ^ R.chernoff := by
      have h := ENNReal.toReal_mono (ENNReal.div_lt_top (by simp) (by simp)).ne
        privacyFacts.overrun_le
      rwa [ENNReal.toReal_div, ENNReal.toReal_pow, ENNReal.toReal_natCast,
        ENNReal.toReal_ofNat] at h
    have hU : (Fintype.card (argument S).Pos : ℝ) = R.pos := by
      exact_mod_cast privacyFacts.card_pos
    have h4 : (2 : ℝ) ^ (4 * F₀.kN) = 2 ^ (8 * R.k) := by
      rw [privacyFacts.kN_eq]
      congr 1
      ring
    have h8 : (2 : ℝ) ^ (8 * F₀.kN) = 2 ^ (16 * R.k) := by
      rw [privacyFacts.kN_eq]
      congr 1
      ring
    have hQ : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
    have hS4 : (2 : ℝ) ^ (4 * F₀.kS) = 2 ^ (4 * R.kS) := by rw [privacyFacts.kS_eq]
    have hS8 : (2 : ℝ) ^ (8 * F₀.kS) = 2 ^ (8 * R.kS) := by rw [privacyFacts.kS_eq]
    rw [zkErrorQueryQROM, Common.keyCollisionBound, SPBCS.zkErrorQuery, hU, h4, h8, hS4, hS8]
    exact add_le_add (add_le_add (add_le_add (add_le_add le_rfl le_rfl)
      (mul_le_mul_of_nonneg_left hkc hQ)) le_rfl)
      (mul_le_mul_of_nonneg_left (add_le_add hov le_rfl) hQ)
  exact (privacyFacts.zeroKnowledgeQueryCounted H fx fw).mono hb

end ZeroKnowledgeQROM

end PrivacyHeadlines

section SimExtractionHeadlines

open Common

variable (R : Configuration) (F : R.GrantedFacts)
  {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  {γ : GrindRoles n} {tm : SPTerm ι} {I : SPIOP P tm R.Stmt} {Mg : Merges tm}
  {kMin : ℕ} {F₀ : Setting I Mg kMin}
  {SEw SEf : (ℕ → ℕ → ℝ≥0∞) → Prop}
  {SEo : (ℕ → ℕ → ℕ → ℝ≥0∞) → Prop}
  {errSE : ℕ → ℕ → ℝ≥0∞}
  {errSEo : ℕ → ℕ → ℕ → ℝ≥0∞}
  (simExtractionFacts : SimExtractionFacts R F SEw SEf SEo errSE errSEo)

include simExtractionFacts

namespace Common

/-! ## Simulation extraction in the QROM -/

/-- **Weak online simulation extractability of the argument in the QROM** (paper `thm:e2e`(5) in the
QROM, the joint form of `def:bcs-se`: `SimExtractionFacts.weakOnline`): the predicate `SEw` at the
error `errSE`. At the configuration's argument, `SEw` is `SPBCS.WeakOnlineSimulationExtractable`
against query-bounded adversaries, with the counted simulator of the configuration's simulator and
the database extractor at `extractor`, at the verifier's `kq` queries: in the extraction run the
joint state of the adversary's output and its auxiliary output is as in the simulated run, and an
accepted proof of a fresh statement from which the extractor obtains no witness of the relation has
probability at most `simExtractionErrorQROM C t Q`, the spBCS knowledge error at the largest round
error, `simQueries` simulator queries per proof query and the collision coefficient `max 2 m + 1`
(`SPBCS.ProofSystemTranscript.simOnlineExtractability_slot`); it is at most the paper's `errse(t,
Q)` at the configuration's figures (`simExtractionErrorQROM_le_atFigures`). -/
@[config_template headline]
theorem weak_online_simulation_extractability_qrom : SEw errSE :=
  simExtractionFacts.weakOnline

/-- **Simulation-sound extractability of the argument in the QROM** (paper `thm:e2e`(5) in the
QROM: `SimExtractionFacts.unruh`): the predicate `SEf` at the error `errSE`. At the configuration's
argument, `SEf` is `SPBCS.SimulationSoundExtractableFresh` (Unruh 2017, Definition 14, p. 21, weak
variant, for residual-state tests that make no oracle queries, with straight-line extraction and
freshness in both events; `SPBCS.ProofSystemTranscript.simExtractability_slot`) against
query-bounded adversaries, with the counted simulator of the configuration's simulator and the
database extractor at `extractor`, at the verifier's `kq` queries, with the error
`simExtractionErrorQROM C` (`simExtractionErrorQROM_le_atFigures`). -/
@[config_template headline]
theorem unruh_simulation_extractability_qrom : SEf errSE :=
  simExtractionFacts.unruh

/-- **Simulation-sound extractability of the argument for tests that query the oracle**
(`SimExtractionFacts.unruhSimOracle`): the predicate `SEo` at the error `errSEo`. At the
configuration's argument, `SEo` is `SPBCS.SimulationSoundExtractableSimOracle`
(`SPBCS.ProofSystemTranscript.simExtractabilitySimOracle_slot`; Unruh 2017, Definition 14, p. 21,
weak variant, eq. (6) with the test in Extract′ answered by the simulated oracle after extraction)
against query-bounded adversaries, with the counted simulator of the configuration's simulator and
the targeted extractor at `extractor`, at the verifier's `kq` queries: for every adversary with at
most `tq` queries and `Q` proof queries and every residual-state test with at most `tTest` queries,
Prove with the test is at most Extract′ with the test plus `simExtractionErrorSimOracle tq tTest Q`,
that is `simExtractionErrorQROM (tq + tTest) Q + swapError tTest`. -/
@[config_template]
theorem unruh_simulation_extractability_sim_oracle_qrom : SEo errSEo :=
  simExtractionFacts.unruhSimOracle

/-- **Weak online simulation extractability of the argument in the QROM at the configuration's
figures** (paper `thm:e2e`(5) in the QROM): `weak_online_simulation_extractability_qrom` with the
error `simExtractionErrorQROMAtFigures tq Q`, at least `errSE tq Q`
(`SimExtractionFacts.errSE_le_atFigures`, `SimExtractionFacts.weakOnline_mono`). -/
@[config_template headline]
theorem weak_online_simulation_extractability_qrom_at_figures :
    SEw (simExtractionErrorQROMAtFigures R F) :=
  simExtractionFacts.weakOnline_mono simExtractionFacts.errSE_le_atFigures
    simExtractionFacts.weakOnline

end Common

end SimExtractionHeadlines

section SimExtractionROMHeadlines

open Common

variable {SEw : (ℕ → ℕ → ℝ≥0∞) → Prop} {errSE errSEFig : ℕ → ℕ → ℝ≥0∞}
  (simExtractionROMFacts : SimExtractionROMFacts SEw errSE errSEFig)

include simExtractionROMFacts

namespace SimExtractionROM

/-! ## Simulation extraction in the ROM

The family `SimExtractionROM`: the templates read `SimExtractionROMFacts`, which the configuration's
argument proves at its seal form (`SimExtractionROMFacts.published` at an unsealed configuration,
`SimExtractionROMFacts.sealed` at a sealed one). -/

/-- **Weak online simulation extractability of the argument in the classical random-oracle model**
(paper `thm:e2e`(5) in the ROM, the joint form of `def:bcs-se`:
`SimExtractionROMFacts.weakOnline`): the predicate `SEw` at the error `errSE`. At the
configuration's argument, `SEw` is `SPBCS.WeakOnlineSimulationExtractableROM`
(`SPBCS.ProofSystemTranscript.simExtractabilityROM_slot` at the configuration's soundness data,
witness map and honest strategy) against query-bounded classical adversaries with an auxiliary
output, with the classical simulator program of the configuration's simulator (`simulator`) on
uniform coins and the database extractor at `extractor` on the table of the lazily sampled
execution, at the verifier's `kq` queries: the extractor's execution has the simulated execution's
law of the claim, the auxiliary output, the statements of the proof queries and the verdict (oracle
simulation error `0`), and wins without extraction with probability at most
`simExtractionErrorROM C tq Q`, the classical knowledge error at the largest round error
`maxRoundError`, `simQueries` simulator queries per proof query and the collision coefficient
`max 2 m + 1`; it is at most the paper's `errse^C(t, Q)` at the configuration's figures
(`simExtractionErrorROM_le_atFigures`). At a sealed configuration, `SEw` is the claim-check form
`SPBCS.ClaimCheck.WeakOnlineSimulationExtractableROM` at the sealed verifier (`claimCheckSealed`),
with the sealed simulator `Sealed.simulator`, the simulator of the sealed zero-knowledge statements,
and the error `Sealed.simExtractionErrorROM` (`SimExtractionROMFacts.sealed`). -/
@[config_template headline]
theorem weak_online_simulation_extractability_rom : SEw errSE :=
  simExtractionROMFacts.weakOnline

/-- **Weak online simulation extractability of the argument in the classical random-oracle model at
the configuration's figures** (paper `thm:e2e`(5) in the ROM):
`weak_online_simulation_extractability_rom` with the error `errSEFig tq Q`, at least `errSE tq Q`
(`SimExtractionROMFacts.errSE_le_atFigures`, `SimExtractionROMFacts.weakOnline_mono`): at the
configuration's own argument `simExtractionErrorROMAtFigures tq Q`, at its sealed argument
`Sealed.simExtractionErrorROMAtFigures tq Q`. The extraction law still reads the simulator's
queries per proof query of `SEw`. -/
@[config_template headline]
theorem weak_online_simulation_extractability_rom_at_figures : SEw errSEFig :=
  simExtractionROMFacts.weakOnline_mono simExtractionROMFacts.errSE_le_atFigures
    simExtractionROMFacts.weakOnline

end SimExtractionROM

end SimExtractionROMHeadlines

end GordieHowe.Configuration
