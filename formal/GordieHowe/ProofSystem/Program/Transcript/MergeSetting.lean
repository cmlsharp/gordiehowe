-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.Transcript.TranscriptData
public import GordieHowe.ProofSystem.Program.ForkJoinMerge
public import GordieHowe.ProofSystem.Program.ForkJoinZK
public import GordieHowe.SPBCS.Setting
public import GordieHowe.SPBCS.Theorems
public import GordieHowe.SPBCS.KnowledgeTheorems

@[expose] public section

/-!
# The setting with merges of a configuration with forked domains

A configuration whose domains are forked circuit proofs is a multi-circuit IOP with forked domains
(`GordieHowe.RealizedProgram.ProofSystem.IOP`); its compiled argument with merges is spBCS's
(`GordieHowe/SPBCS/Setting.lean`) over the composite `GordieHowe.RealizedProgram.ProofSystem.IOP.toCausalIOP` and the merges of its
domains (`GordieHowe.RealizedProgram.ProofSystem.IOP.merges`: each domain merges its branches into its join part). This module is
generic in the IOP `C`.

- `SPBCS.ProofSystemTranscript.MergeBounds T kS`: the facts the setting is built from, `T.Bounds` and
  Fiat–Shamir salts of at most `2^10` bytes.
- `SPBCS.ProofSystemTranscript.setting T kS hb`: the setting with merges (`GordieHowe.SPBCS.Setting`) at
  `k`-byte digests, `2k`-byte Merkle salts, `kS`-byte Fiat–Shamir salts, `2^40`-byte inputs, writes
  of at most `2^20` bytes, the site layout `GordieHowe.RealizedProgram.ProofSystem.IOP.siteLayout`, oracle answers of
  `k + fsExtraBytes + g` bytes for the largest grant `g`, and the readers as samplers, each round
  reading at most its own stream length; `preimages`: the preimage samplers of its samplers.
- Its sizes: the overrun (`GordieHowe.SPBCS.ProofSystemTranscript.overrun_le_at_granted`, in
  `GordieHowe/Applications/Configuration.lean`: each round's Chernoff certificate), the positions
  (`card_pos`), the format bounds of its query phases (`formatBounds`), and the
  verifier's queries on accepting runs (`length_queries_le`).
- The statements at the setting, from the guarantees of spBCS
  (`GordieHowe.SPBCS.knowledgeGuarantees`, `GordieHowe.SPBCS.privacyGuarantees`, and completeness at fixed coins,
  `GordieHowe.SPBCS.prob_not_accepts_prove_le` and its adaptive forms): knowledge soundness and soundness in the QROM and the ROM,
  completeness, the four zero-knowledge forms, simulation-sound extractability and its form for
  tests that query the oracle.
-/

namespace GordieHowe.SPBCS

open IOP IOP.ProtocolSpec IOP.SPTerm SPBCS GordieHowe.SPBCS GordieHowe.QROM
open scoped NNReal ENNReal

variable {Stmt W : Type} {rel : Set (Stmt × W)}

namespace ProofSystemTranscript

variable {C : RealizedProgram.ProofSystem.IOP Stmt W rel}

/-- **The facts a setting with merges is built from**: the facts of a series–parallel setting
(`Bounds`) and Fiat–Shamir salts of at most `2^10` bytes. -/
structure MergeBounds (T : ProofSystemTranscript C) (kS : ℕ) : Prop extends T.Bounds where
  /-- The Fiat–Shamir salt has at most `2^10` bytes. -/
  kS_le : kS ≤ 2 ^ 10

variable {T : ProofSystemTranscript C}

/-- The final digests of one chain input have at most `2^18` bytes. -/
theorem nJ_mul_le (hb : T.Bounds) : C.merges.nJ * T.k ≤ 2 ^ 8 * 2 ^ 10 := by
  rw [C.nJ_merges]
  exact Nat.mul_le_mul (Finset.sup_le fun d _ => hb.nb_le d) hb.k_le

variable (T) in
/-- **The setting with merges of a configuration** (module docstring), over the composite without
grinding: the writes without grinding (`baseWriteOf`) and the samplers of the readers without
grinding (`baseReadersOf`) at the C++ stream lengths. Grinding is added by `grinding`. -/
def setting (kS : ℕ) (hb : T.MergeBounds kS) :
    Setting C.baseCausalIOP C.merges T.k where
  k := T.k
  kN := 2 * T.k
  kS := kS
  L := 2 ^ 40
  e := Configurations.fsExtraBytes + T.maxGrant
  kMin_le_k := le_rfl
  label := T.label
  stmt := T.stmt
  layout := C.siteLayout
  write := C.baseWriteOf (k := T.k) (SpecWrites.appendN C.m T.commitWrites ++ T.appWrites)
    T.branchWrites T.joinWrites
  leaf := C.leafOf T.leaf
  leaf_fit := C.leafOf_fit hb.leaf_le
  nd := C.m
  one_le_nd := NeZero.one_le
  nTrees_le := C.nTrees_le_m
  B := Configurations.maxWrite
  write_B_le j i := (C.baseWriteOf_B_le (roots_le hb.toBounds) j i).trans (by
    simp only [Configurations.maxWrite]
    omega)
  fits x o := by
    have h2 := C.length_label_le hb.nb_le o
    have key : ∀ a d g f : ℕ, a ≤ 2 ^ 10 + (9 + kS) + 2 ^ 20 → d ≤ C.m + 2 ^ 8 + 3 →
        g ≤ Configurations.maxRounds * Configurations.maxWrite → f ≤ 2 ^ 8 * 2 ^ 10 →
        a + d + g + f ≤ 2 ^ 40 := by
      have := hb.kS_le
      have := hb.m_le
      simp only [Configurations.maxRounds, Configurations.maxWrite]
      omega
    exact key _ _ _ _ (length_saltedCodec_le hb.toBounds x) h2 (rounds_mul_le hb.toBounds)
      (nJ_mul_le hb.toBounds)
  sampler j := SpecReaders.sampler
    (C.baseReadersOf T.commitReaders T.appReaders T.branchReaders T.joinReaders j) T.k
    (Configurations.fsExtraBytes + T.maxGrant) fun i => T.stream j ⟨i.1, i.2⟩


/-- **The IOP has a full transcript**: the transcript the simulator data `SD` assembles at any
statement, challenges and coins (`assembleView`, as in `simAt`). No witness is needed. -/
theorem _root_.GordieHowe.RealizedProgram.ProofSystem.IOP.SimData.nonempty_fullTr (SD : C.SimData)
    [Nonempty Stmt] : Nonempty (FullTr C.P C.term) := by
  obtain ⟨x⟩ := ‹Nonempty Stmt›
  have ch : Chs C.base C.term := fun _ => Classical.arbitrary _
  have s : SD.app.SimCoins × ∀ d, (SD.sim d).Coins := Classical.arbitrary _
  have f := C.assembleView (SD.app.sim x (C.appCh ch) s.1) fun d =>
    (SD.sim d).sim (C.app.pub d x (SD.app.sim x (C.appCh ch) s.1)) (chN C.m (C.commitCh ch) d)
      (fun b => C.branchCh d b ch) (C.joinCh d ch) (s.2 d)
  exact ⟨fun p i => (C.grind p.label i).lift (f p i)⟩

/-- **The word of a round with grinding fits in its stream**: the reader with grinding is granted
the word's bytes on top of the round's grant (`CReader.widen_grant`). -/
theorem wordLen_le_stream (j : C.shape.Idx) (i : (C.P j).ChallengeIdx) :
    (C.grind j i.1).wordLen (T.grindReaders j ⟨i.1, i.2⟩) ≤ T.stream j i := by
  have h := @CReader.widen_grant _ (RealizedProgram.ProofSystem.IOP.instFintypeBase C j _)
    (C.grind j i.1) (T.grindReaders j ⟨i.1, i.2⟩)
    (C.baseReadersOf T.commitReaders T.appReaders T.branchReaders T.joinReaders j ⟨i.1, i.2⟩)
  change _ ≤ T.k + Configurations.fsExtraBytes +
    (@CReader.widen _ (RealizedProgram.ProofSystem.IOP.instFintypeBase C j _) _ _ _).grant
  omega

variable (T) in
/-- **The grinding of the setting with merges** (`Setting.grinding`) at the roles `C.grind`: every
round's challenge read with its gate's word first (`SpecReaders.grindSplits`; the C++ tests the
word at the head of the point's stream, `lib/random/transcript.h:157-184`, `:400-408`), and the
widened writes, each base write followed by its nonce bytes (`writeOf`, `Setting.grinding`). -/
def grinding (kS : ℕ) (hb : T.MergeBounds kS) : (T.setting kS hb).model.Grinding C.grind :=
  (T.setting kS hb).grinding (fun j => GrindRoles.ofPoints_wf C.base C.points j)
    (fun j => SpecReaders.grindSplits
      (C.baseReadersOf T.commitReaders T.appReaders T.branchReaders T.joinReaders j)
      (T.grindReaders j) (T.stream j) (stream_le hb.toBounds j) (wordLen_le_stream j)
      (GrindRoles.ofPoints_wf C.base C.points j))
    (C.writeOf_B_le (roots_le hb.toBounds) hb.nonce_le)

variable (T) in
/-- **The compiled model of the setting with merges**: the model with grinding of the setting
(`grinding`). -/
abbrev model (kS : ℕ) (hb : T.MergeBounds kS) := (T.grinding kS hb).model

variable (T) in
/-- **The query phases of the setting with merges**: the setting's query phases with grinding
(`Grinding.queries`). -/
abbrev queries (kS : ℕ) (hb : T.MergeBounds kS) := (T.grinding kS hb).queries (T.setting kS hb).queries

/-- **The samplers of the compiled model are the samplers of the C++ readers**
(`SpecReaders.sampler_grindSplits`): round `i` of component `j` reads its stream as the readers
with grinding `T.readers` do, at the C++ stream length. -/
theorem sampler_model {kS : ℕ} (hb : T.MergeBounds kS) (j : C.shape.Idx)
    (i : (C.P j).ChallengeIdx) :
    ((T.model kS hb).comp j).sampler i =
      C.samplersOf T.readers T.k (Configurations.fsExtraBytes + T.maxGrant) T.stream j i :=
  SpecReaders.sampler_grindSplits _ (T.grindReaders j) (T.stream j) (stream_le hb.toBounds j)
    (wordLen_le_stream j) (GrindRoles.ofPoints_wf C.base C.points j) i

variable (T) in
/-- **The preimage sampler of round `i` of component `j` of the compiled model**: the C++
readers' (`RealizedProgram.ProofSystem.IOP.preimagesOf`), which read every stream as the compiled
model's sampler does (`sampler_model`). -/
def preimage (kS : ℕ) (hb : T.MergeBounds kS) (j : C.shape.Idx) (i : (C.P j).ChallengeIdx) :
    (((T.model kS hb).comp j).sampler i).Preimage :=
  Sampler.Preimage.ofSample (fun s => congrArg (Sampler.sample · s) (sampler_model hb j i).symm)
    (C.preimagesOf T.readers T.k (Configurations.fsExtraBytes + T.maxGrant) T.stream j i)

variable (T) in
/-- **The preimage samplers of the compiled model's samplers** (`preimage`). The zero-knowledge
simulator draws each round's stream from them at its simulated challenge. -/
def preimages (kS : ℕ) (hb : T.MergeBounds kS) : (T.grinding kS hb).Preimages := fun c =>
  T.preimage kS hb c.leaf.label c.idx

variable (T) in
/-- The search of the compiled model (`grindSearch`), a proof device. -/
abbrev grindSearch (kS : ℕ) (hb : T.MergeBounds kS) :=
  (T.setting kS hb).model.grindSearch C.grind (T.grinding kS hb)

variable (T) in
/-- The encoders of the compiled model (`encodersWithGrinding`), a proof device. -/
abbrev encoders (kS : ℕ) (hb : T.MergeBounds kS) :=
  (T.setting kS hb).model.encodersWithGrinding C.grind (T.grinding kS hb) (T.setting kS hb).encoder

variable (T) in
/-- The view laws of the compiled model (`ViewEncoder.withGrinding`), a proof device. -/
abbrev viewEncoder (kS : ℕ) (hb : T.MergeBounds kS) :=
  (T.setting kS hb).viewEncoder.withGrinding C.grind (T.grinding kS hb)

variable (T) in
/-- The columns of the compiled model's encoders ignore the nonce
(`colsIgnoreNonce_withGrinding`), a proof device. -/
theorem colsIgnoreNonce (kS : ℕ) (hb : T.MergeBounds kS) : ColsIgnoreNonce (T.encoders kS hb) :=
  (T.setting kS hb).model.colsIgnoreNonce_withGrinding C.grind (T.grinding kS hb)
    (T.setting kS hb).encoder

/-- **The non-interactive proofs of a setting with merges are inhabited**: the transcript the
simulator data `SD` assembles at any statement, challenges and coins (`assembleView`, as in
`simAt`) is a full transcript of the IOP (`SimData.nonempty_fullTr`, `Setting.nonempty_niProof`). No
witness is needed. -/
theorem nonempty_niProof (SD : C.SimData) [Nonempty Stmt] (kS : ℕ) (hb : T.MergeBounds kS) :
    Nonempty (T.model kS hb).NIProof := by
  have := SD.nonempty_fullTr
  exact SPBCS.nonempty_niProof (T.encoders kS hb)

variable (T) in
/-- **The compiled model has `C.m` Merkle trees**: the domains' trees of the prefix's first message,
none elsewhere (`nTrees_pre_of_eq`, `nTrees_comp_eq_zero`, `label_ne_pre`). -/
theorem card_treeSig_eq (kS : ℕ) (hb : T.MergeBounds kS) :
    Fintype.card (T.model kS hb).TreeSig = C.m := by
  classical
  rw [Fintype.card_sigma, Finset.sum_eq_single C.preLeafT]
  · rw [Fintype.card_congr TreeIdx.equivSigma, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    change ∑ i, (C.comp .pre).nTrees i = C.m
    refine (Finset.sum_eq_single C.oracleIdx (fun i _ hi => ?_) (by simp)).trans
      (C.nTrees_pre_of_eq rfl)
    exact C.nTrees_comp_eq_zero i (.inr fun h => hi (Subtype.ext (Fin.ext h)))
  · intro q _ hq
    rw [Fintype.card_congr TreeIdx.equivSigma, Fintype.card_sigma]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Fintype.card_fin]
      exact C.nTrees_comp_eq_zero i (.inl (C.label_ne_pre hq))
  · simp

/-! ### The sizes of the setting -/

/-- **The positions of the setting with merges** are the leaves of the domains' trees. -/
theorem card_pos {kS : ℕ} (hb : T.MergeBounds kS) :
    Fintype.card (T.model kS hb).Pos = ∑ d, (C.oracle d).nLeaves := by
  rw [Fintype.card_congr (SPBCS.Pos.equivSigma _), Fintype.card_sigma]
  simp only [Fintype.card_congr PositionAt.equivSigma, Fintype.card_sigma, Fintype.card_fin]
  change ∑ q : C.term.Leaf, ∑ i, ∑ t : Fin ((C.comp q.label).nTrees i), (C.comp q.label).nLeaves i t = _
  simp only [C.sum_nLeaves_comp]
  rw [Fintype.sum_eq_single C.preLeafT fun q hq => if_neg (C.label_ne_pre hq)]
  rfl

/-- **The components of a shape are finite**: every component is the label of its leaf
(`IOP.Shape.label_leafOf`). -/
abbrev _root_.GordieHowe.RealizedProgram.ProofSystem.IOP.Shape.fintypeIdx
    (S : RealizedProgram.ProofSystem.IOP.Shape) : Fintype S.Idx :=
  Fintype.ofSurjective (fun p : S.term.Leaf => p.label) fun j => ⟨S.leafOf j, S.label_leafOf j⟩

/-- **No two leaves of a shape's term share a label** (`IOP.Shape.leafOf_label`). -/
theorem _root_.GordieHowe.RealizedProgram.ProofSystem.IOP.Shape.injective_label
    (S : RealizedProgram.ProofSystem.IOP.Shape) : Function.Injective fun p : S.term.Leaf => p.label :=
  fun p q h => by
    rw [← S.leafOf_label p, ← S.leafOf_label q]
    exact congrArg S.leafOf h

/-- **The chain inputs of the setting's honest prover**: at most one per round of the composite and
`256^nb − 1` more per grinding point with a nonce of `nb` bytes (`SPBCS.keyCount_le_ofPoints`,
`IOP.Shape.injective_label`). -/
theorem keyCount_le {kS : ℕ} (hb : T.MergeBounds kS) :
    (T.model kS hb).keyCount ≤
      C.term.size C.rounds + (C.points.map fun p => 256 ^ p.2.nonceBytes - 1).sum :=
  have := C.shape.fintypeIdx
  SPBCS.keyCount_le_ofPoints (T.model kS hb) C.shape.injective_label

/-- **The search failure of the setting's honest prover**: at most `grindFailure bits nb` summed
over the grinding points (`SPBCS.searchFailure_le_ofPoints`). -/
theorem searchFailure_le {kS : ℕ} (hb : T.MergeBounds kS) :
    (T.model kS hb).searchFailure ≤
      (C.points.map fun p => grindFailure p.2.bits p.2.nonceBytes).sum :=
  have := C.shape.fintypeIdx
  SPBCS.searchFailure_le_ofPoints (T.model kS hb) C.shape.injective_label

/-- **The format bounds of the query phases of the setting with merges**: at most `nq` queried
leaves and trees of at most `N` leaves (`Setting.formatBounds`). -/
theorem formatBounds {kS : ℕ} (hb : T.MergeBounds kS) {N nq : ℕ}
    (hN : ∀ d, (C.oracle d).nLeaves ≤ N) (hq : ∀ ch, (C.queryList ch).length ≤ nq) :
    (T.setting kS hb).model.FormatBounds (T.setting kS hb).queries nq N :=
  (T.setting kS hb).formatBounds (fun ch => hq ch) fun p i τ => C.nLeaves_comp_le hN p.label i τ

/-- **The format bounds of the compiled model** (`FormatBounds.withGrinding`): those of the
setting, the grinding keeping the opened positions and the trees' leaves. -/
theorem formatBounds_model {kS : ℕ} (hb : T.MergeBounds kS) {N nq : ℕ}
    (hN : ∀ d, (C.oracle d).nLeaves ≤ N) (hq : ∀ ch, (C.queryList ch).length ≤ nq) :
    (T.model kS hb).FormatBounds (T.queries kS hb) nq N :=
  (formatBounds hb hN hq).withGrinding C.grind (T.grinding kS hb)

/-- **The query budget of the verifier with merges** of the setting: two per round, one per
branch, and `1 + log₂ (2N)` per queried leaf. -/
theorem kqOf_merges (N nq : ℕ) :
    SPBCS.kqOf C.merges C.rounds nq N =
      2 * ∑ q : C.shape.term.Leaf, C.rounds q.label + ∑ d, C.shape.nb d +
        nq * (1 + Nat.log 2 (2 * N)) := by
  rw [SPBCS.kqOf, SPTerm.size_eq_sum, C.card_site]

/-- **The verifier's queries on accepting runs of the setting with merges**: two per round, one
per branch, and `1 + log₂ (2N)` per queried leaf, for trees of at most `N` leaves and at most `nq`
queried leaves (`SPBCS.queries_length_le_of_formatBounds`). -/
theorem length_queries_le {kS : ℕ} (hb : T.MergeBounds kS) {N nq : ℕ}
    (hN : ∀ d, (C.oracle d).nLeaves ≤ N) (hq : ∀ ch, (C.queryList ch).length ≤ nq) (x : Stmt)
    (h : Query T.k (2 * T.k) kS (2 ^ 40) → Out T.k (Configurations.fsExtraBytes + T.maxGrant))
    (π : (T.model kS hb).NIProof)
    (hv : (T.model kS hb).Accepts h x π ((T.queries kS hb) x)) :
    ((T.model kS hb).queries x π h ((T.queries kS hb) x)).length ≤
      2 * ∑ q : C.shape.term.Leaf, C.rounds q.label + ∑ d, C.shape.nb d +
        nq * (1 + Nat.log 2 (2 * N)) :=
  (kqOf_merges (C := C) N nq) ▸
    SPBCS.queries_length_le_of_formatBounds (formatBounds_model hb hN hq) hv

/-! ### The statements at the setting -/

section Statements

variable (T) (kS : ℕ) (hb : T.MergeBounds kS)

/-- **The verifier with merges of the setting in the QROM** with `kq` queries, as a
`NARG.QROM.Verifier` (`SPBCS.toQVerifier`). -/
abbrev verifier (kq : ℕ) :=
  (T.model kS hb).toQVerifier (T.queries kS hb) kq

/-- **The verifier with merges of the setting in the ROM** with `kq` queries, as a
`NARG.ROM.Verifier` (`SPBCS.toRVerifier`). -/
abbrev verifierROM (kq : ℕ) :=
  (T.model kS hb).toRVerifier (T.queries kS hb) kq

/-- **The proof format of the zero-knowledge games at the setting** with the proof bound `pB`:
every query phase opens at most `pB` positions and every tree has at most `pB` leaves
(`FormatBounds` at `pB`). -/
abbrev ProofFormat (pB : ℕ) : Prop :=
  (T.setting kS hb).model.FormatBounds (T.setting kS hb).queries pB pB

/-- **The honest prover of the setting** at the causal honest prover `honest` of the composite
without grinding, with coins in `R`: the compiled grinding prover of the setting's grinding
(`SPBCS.Grinding.niProver`), with coins, Merkle salts and salt whose law is an argument of each
statement, its proofs in the format `pB` (`hf`). -/
abbrev prover {pB : ℕ} (hf : T.ProofFormat kS hb pB) {I' R : Type} [Fintype R] [Nonempty R]
    (honest : I' → R → CausalProver C.base C.term Stmt) :=
  (T.grinding kS hb).niProver (T.setting kS hb).layout honest (T.setting kS hb).encoder hf

/-- **The simulator of the setting** at the simulator data `SD`: the compiled grinding simulator
of the setting's grinding (`SPBCS.Grinding.niSimulator`) at the simulator
`RealizedProgram.ProofSystem.IOP.simulator SD` of the composite without grinding, its proofs in
the format `pB` (`hf`).

Running time: that of `SPBCS.Grinding.niSimulator` at the setting (its Running time paragraph).
This running time is argued here, not proved in Lean. -/
abbrev simulator {pB : ℕ} (hf : T.ProofFormat kS hb pB) (SD : C.SimData) :=
  (T.grinding kS hb).niSimulator (T.setting kS hb).layout (T.setting kS hb).viewEncoder hf id
    (RealizedProgram.ProofSystem.IOP.simulator SD) (T.preimages kS hb)

variable {T kS hb}

/-- **Knowledge soundness at the setting with merges: online extractability** (DFMS22
Definition 3.1, p. 10, with `εsim = 0` and a quantum auxiliary output;
`SPBCS.onlineExtracts_toQVerifier`, the `knowledge` clause of
`SPBCS.knowledgeGuarantees` at the budget `kq`, at the soundness of the multi-circuit IOP
with forked domains, `RealizedProgram.ProofSystem.IOP.Sound.causal_rbr`) against `t`-query adversaries without proof queries of
`def:adversary` (`Quantum.QueryBoundedAdversary`) with an auxiliary output in `Z`, for the relation
`rel'` at the extractor mapped by `g` (`hg`), with the verifier's query budget `kq` (`hkq`). The
final digests of a domain's branches add `C.merges.nJ` digests (`RealizedProgram.ProofSystem.IOP.nJ_merges`). -/
theorem knowledge [Inhabited W] [DecidableEq Stmt] (Sd : C.Sound) {W' : Type} {rel' : Set (Stmt × W')}
    {g : Stmt → W → W'} (hg : ∀ x w, (x, w) ∈ rel → (x, g x w) ∈ rel') {kq : ℕ}
    (hkq : ∀ x h π, (T.model kS hb).Accepts h x π ((T.queries kS hb) x) →
      ((T.model kS hb).queries x π h ((T.queries kS hb) x)).length ≤ kq)
    {Zo : Type} {t : ℕ} (𝒢 : (T.setting kS hb).QROMAdversary (Claim Stmt (T.model kS hb).NIProof × Zo) t) :
    𝒢.OnlineExtracts (T.verifier kS hb kq) NARG.QROM.compressedSim rel'
      (NARG.QROM.compressedExt ((T.model kS hb).dbExtractBits (C.extractor.mapWit g))) 0
      (knowledgeError T.k (Configurations.fsExtraBytes + T.maxGrant) kq (t + kq) (digests (C := C))
        C.merges.nJ (maxError Sd.error)) :=
  SPBCS.onlineExtracts_toQVerifier (Sd.causal_rbr.mapWit hg) hkq 𝒢

open Classical in
/-- **Soundness at the setting with merges** (`SPBCS.soundness_toQVerifier`, the `soundness`
clause of `SPBCS.knowledgeGuarantees` at the budget `kq`): every `t`-query adversary without proof
queries outputs a statement without a witness of `rel'` and a proof the verifier accepts with
probability at most the knowledge error of `knowledge`. -/
theorem soundness [Inhabited W] (Sd : C.Sound) {W' : Type} {rel' : Set (Stmt × W')}
    {g : Stmt → W → W'} (hg : ∀ x w, (x, w) ∈ rel → (x, g x w) ∈ rel') {kq : ℕ}
    (hkq : ∀ x h π, (T.model kS hb).Accepts h x π ((T.queries kS hb) x) →
      ((T.model kS hb).queries x π h ((T.queries kS hb) x)).length ≤ kq)
    {t : ℕ} (𝒜 : (T.setting kS hb).QROMAdversary (Claim Stmt (T.model kS hb).NIProof) t) :
    𝒜.acceptsFalse (T.verifier kS hb kq) rel' ≤
      knowledgeError T.k (Configurations.fsExtraBytes + T.maxGrant) kq (t + kq) (digests (C := C))
        C.merges.nJ (maxError Sd.error) :=
  SPBCS.soundness_toQVerifier (E := C.extractor.mapWit g) (Sd.causal_rbr.mapWit hg) hkq 𝒜

open Classical in
/-- **Knowledge soundness at the setting with merges at the slot constant**
(`SPBCS.onlineExtracts_toQVerifier_slot` at the budget `kq`): as `knowledge`, at the knowledge
error with the collision coefficient `max 2 m + 1`, `m = C.m` the number of domains (the setting's
Merkle trees, `card_treeSig_eq`). -/
theorem knowledge_slot [Inhabited W] [DecidableEq Stmt] (Sd : C.Sound) {W' : Type}
    {rel' : Set (Stmt × W')} {g : Stmt → W → W'} (hg : ∀ x w, (x, w) ∈ rel → (x, g x w) ∈ rel')
    {kq : ℕ} (hkq : ∀ x h π, (T.model kS hb).Accepts h x π ((T.queries kS hb) x) →
      ((T.model kS hb).queries x π h ((T.queries kS hb) x)).length ≤ kq)
    {Zo : Type} {t : ℕ}
    (𝒢 : (T.setting kS hb).QROMAdversary (Claim Stmt (T.model kS hb).NIProof × Zo) t) :
    𝒢.OnlineExtracts (T.verifier kS hb kq) NARG.QROM.compressedSim rel'
      (NARG.QROM.compressedExt ((T.model kS hb).dbExtractBits (C.extractor.mapWit g))) 0
      (knowledgeError T.k (Configurations.fsExtraBytes + T.maxGrant) kq (t + kq) C.m 0
        (maxError Sd.error)) := by
  have := SPBCS.onlineExtracts_toQVerifier_slot (Sd.causal_rbr.mapWit hg) hkq 𝒢
  rwa [card_treeSig_eq T kS hb] at this

open Classical in
/-- **Soundness at the setting with merges at the slot constant**
(`SPBCS.soundness_toQVerifier_slot` at the budget `kq`), at the error of `knowledge_slot`. -/
theorem soundness_slot [Inhabited W] (Sd : C.Sound) {W' : Type} {rel' : Set (Stmt × W')}
    {g : Stmt → W → W'} (hg : ∀ x w, (x, w) ∈ rel → (x, g x w) ∈ rel') {kq : ℕ}
    (hkq : ∀ x h π, (T.model kS hb).Accepts h x π ((T.queries kS hb) x) →
      ((T.model kS hb).queries x π h ((T.queries kS hb) x)).length ≤ kq)
    {t : ℕ} (𝒜 : (T.setting kS hb).QROMAdversary (Claim Stmt (T.model kS hb).NIProof) t) :
    𝒜.acceptsFalse (T.verifier kS hb kq) rel' ≤
      knowledgeError T.k (Configurations.fsExtraBytes + T.maxGrant) kq (t + kq) C.m 0
        (maxError Sd.error) := by
  have := SPBCS.soundness_toQVerifier_slot (E := C.extractor.mapWit g)
    (Sd.causal_rbr.mapWit hg) hkq 𝒜
  rwa [card_treeSig_eq T kS hb] at this

/-- **Knowledge soundness at the setting with merges in the ROM: online extractability against the
lazily sampled oracle** (`SPBCS.onlineExtracts_toRVerifier`, the `knowledgeROM` clause of
`SPBCS.knowledgeGuarantees` at the budget `kq`) against classical `t`-query adversaries without
proof queries (`ROM.QueryBoundedAdversary`) with an auxiliary output in `Z`. -/
theorem knowledgeROM [Inhabited W] [DecidableEq Stmt] (Sd : C.Sound) {W' : Type} {rel' : Set (Stmt × W')}
    {g : Stmt → W → W'} (hg : ∀ x w, (x, w) ∈ rel → (x, g x w) ∈ rel') {kq : ℕ}
    (hkq : ∀ x h π, (T.model kS hb).Accepts h x π ((T.queries kS hb) x) →
      ((T.model kS hb).queries x π h ((T.queries kS hb) x)).length ≤ kq)
    {Zo : Type} {t : ℕ} (𝒢 : (T.setting kS hb).ROMAdversary (Claim Stmt (T.model kS hb).NIProof × Zo) t) :
    𝒢.OnlineExtracts (T.verifierROM kS hb kq) NARG.ROM.OracleSampler.lazy.law rel' ((T.model kS hb).dbExtract (C.extractor.mapWit g)) 0
      (knowledgeErrorROM T.k (t + kq) (digests (C := C)) C.merges.nJ (maxError Sd.error)) :=
  SPBCS.onlineExtracts_toRVerifier (Sd.causal_rbr.mapWit hg) hkq 𝒢

open Classical in
/-- **Soundness at the setting with merges in the ROM** (`SPBCS.soundness_toRVerifier`, the
`soundnessROM` clause of `SPBCS.knowledgeGuarantees` at the budget `kq`): every classical `t`-query
adversary without proof queries outputs a statement without a witness of `rel'` and a proof the
verifier accepts with probability at most `knowledgeErrorROM`. -/
theorem soundnessROM [Inhabited W] (Sd : C.Sound) {W' : Type} {rel' : Set (Stmt × W')}
    {g : Stmt → W → W'} (hg : ∀ x w, (x, w) ∈ rel → (x, g x w) ∈ rel') {kq : ℕ}
    (hkq : ∀ x h π, (T.model kS hb).Accepts h x π ((T.queries kS hb) x) →
      ((T.model kS hb).queries x π h ((T.queries kS hb) x)).length ≤ kq)
    {t : ℕ} (𝒜 : (T.setting kS hb).ROMAdversary (Claim Stmt (T.model kS hb).NIProof) t) :
    𝒜.acceptsFalse (T.verifierROM kS hb kq) rel' ≤
      knowledgeErrorROM T.k (t + kq) (digests (C := C)) C.merges.nJ (maxError Sd.error) :=
  SPBCS.soundness_toRVerifier (E := C.extractor.mapWit g) (Sd.causal_rbr.mapWit hg) hkq 𝒜

/-- **Knowledge soundness at the setting with merges in the ROM, with the round errors and the
collisions charged by entry class** (`SPBCS.onlineExtracts_toRVerifier_typed` at the budget `kq`):
as `knowledgeROM`, at `knowledgeErrorROMTyped k t kq m (maxError Sd.error) (∑ c, Sd.error c)`
with `m = C.m` the number of domains (the setting's Merkle trees, `card_treeSig_eq`):
`t · errk + ∑ c, Sd.error c + errk + (t + kq)(max 2 m + 1)(t + kq) / 2^(8k)`. -/
theorem knowledgeROM_typed [Inhabited W] [DecidableEq Stmt] (Sd : C.Sound) {W' : Type}
    {rel' : Set (Stmt × W')} {g : Stmt → W → W'} (hg : ∀ x w, (x, w) ∈ rel → (x, g x w) ∈ rel')
    {kq : ℕ} (hkq : ∀ x h π, (T.model kS hb).Accepts h x π ((T.queries kS hb) x) →
      ((T.model kS hb).queries x π h ((T.queries kS hb) x)).length ≤ kq)
    {Zo : Type} {t : ℕ}
    (𝒢 : (T.setting kS hb).ROMAdversary (Claim Stmt (T.model kS hb).NIProof × Zo) t) :
    𝒢.OnlineExtracts (T.verifierROM kS hb kq) NARG.ROM.OracleSampler.lazy.law rel'
      ((T.model kS hb).dbExtract (C.extractor.mapWit g)) 0
      (knowledgeErrorROMTyped T.k t kq C.m (maxError Sd.error) (∑ c, Sd.error c)) := by
  have := SPBCS.onlineExtracts_toRVerifier_typed (Sd.causal_rbr.mapWit hg) hkq 𝒢
  rwa [card_treeSig_eq T kS hb] at this

open Classical in
/-- **Soundness at the setting with merges in the ROM, with the round errors and the collisions
charged by entry class** (`SPBCS.soundness_toRVerifier_typed` at the budget `kq`), at the error
of `knowledgeROM_typed`. -/
theorem soundnessROM_typed [Inhabited W] (Sd : C.Sound) {W' : Type} {rel' : Set (Stmt × W')}
    {g : Stmt → W → W'} (hg : ∀ x w, (x, w) ∈ rel → (x, g x w) ∈ rel') {kq : ℕ}
    (hkq : ∀ x h π, (T.model kS hb).Accepts h x π ((T.queries kS hb) x) →
      ((T.model kS hb).queries x π h ((T.queries kS hb) x)).length ≤ kq)
    {t : ℕ} (𝒜 : (T.setting kS hb).ROMAdversary (Claim Stmt (T.model kS hb).NIProof) t) :
    𝒜.acceptsFalse (T.verifierROM kS hb kq) rel' ≤
      knowledgeErrorROMTyped T.k t kq C.m (maxError Sd.error) (∑ c, Sd.error c) := by
  have := SPBCS.soundness_toRVerifier_typed (E := C.extractor.mapWit g)
    (Sd.causal_rbr.mapWit hg) hkq 𝒜
  rwa [card_treeSig_eq T kS hb] at this

variable (T kS hb) in
open Classical in
/-- **Everlasting zero knowledge at the setting with merges against query-bounded adversaries** (`NARG.QROM.EverlastingZeroKnowledge` at every finite statement and
honest-input types): the prover of `Hc` (`prover`, `SPBCS.Grinding.niProver`)
against the simulator of `RealizedProgram.ProofSystem.IOP.simulator SD` (`simulator`, `SPBCS.Grinding.niSimulator`),
with error `ε`. -/
def ZeroKnowledge {pB : ℕ} (hf : T.ProofFormat kS hb pB) {I' : Type} {relI : Set (Stmt × I')} {SD : C.SimData} (Hc : C.Honest SD I' relI)
    (ε : ℕ → ℕ → ℝ) : Prop :=
  ∀ (X' W' : Type) [Fintype X'] [DecidableEq X'] [Fintype W'] [DecidableEq W'] (fx : X' → Stmt)
    (fw : W' → I'),
    NARG.QROM.EverlastingZeroKnowledge (fun x w => (fx x, fw w) ∈ relI) queryEncoding
      ((T.prover kS hb hf (RealizedProgram.ProofSystem.IOP.honest Hc)).comap fx fw)
        (PMF.uniformOfFintype _)
      ((T.simulator kS hb hf SD).comap fx) ε

variable (T kS hb) in
open Classical in
/-- **Query-counted zero knowledge at the setting with merges against query-bounded adversaries**
(`NARG.QROM.ZeroKnowledge`, every query counted, at every finite statement and
honest-input types): the prover of `Hc` (`prover`, `SPBCS.Grinding.niProver`)
against the simulator of `RealizedProgram.ProofSystem.IOP.simulator SD` (`simulator`, `SPBCS.Grinding.niSimulator`),
with error `ε`. -/
def ZeroKnowledgeQuery {pB : ℕ} (hf : T.ProofFormat kS hb pB) {I' : Type} {relI : Set (Stmt × I')} {SD : C.SimData} (Hc : C.Honest SD I' relI)
    (ε : ℕ → ℕ → ℝ) : Prop :=
  ∀ (X' W' : Type) [Fintype X'] [DecidableEq X'] [Fintype W'] [DecidableEq W'] (fx : X' → Stmt)
    (fw : W' → I'),
    NARG.QROM.ZeroKnowledge (fun x w => (fx x, fw w) ∈ relI) queryEncoding
      ((T.prover kS hb hf (RealizedProgram.ProofSystem.IOP.honest Hc)).comap fx fw)
        (PMF.uniformOfFintype _)
      ((T.simulator kS hb hf SD).comap fx) ε

variable (T kS hb) in
open Classical in
/-- **Everlasting zero knowledge in the ROM at the setting with merges against query-bounded
classical adversaries** (`GordieHowe.ROM.EverlastingZeroKnowledge`):
the compiled prover of `Hc` against the compiled simulator of
`RealizedProgram.ProofSystem.IOP.simulator SD`, with error `ε`. -/
def ZeroKnowledgeROM {pB : ℕ} (hf : T.ProofFormat kS hb pB) {I' : Type} {relI : Set (Stmt × I')} {SD : C.SimData} (Hc : C.Honest SD I' relI)
    (ε : ℕ → ℕ → ℝ) : Prop :=
  NARG.ROM.EverlastingZeroKnowledge (fun x w => (x, w) ∈ relI)
    (T.prover kS hb hf (RealizedProgram.ProofSystem.IOP.honest Hc)) (PMF.uniformOfFintype _)
      (T.simulator kS hb hf SD) ε

variable (T kS hb) in
open Classical in
/-- **Query-counted zero knowledge in the ROM at the setting with merges**
(`GordieHowe.ROM.ZeroKnowledge`, all queries counted, no oracle read after the output):
the compiled prover of `Hc` against the compiled simulator of
`RealizedProgram.ProofSystem.IOP.simulator SD`, with error `ε`. -/
def ZeroKnowledgeROMQuery {pB : ℕ} (hf : T.ProofFormat kS hb pB) {I' : Type} {relI : Set (Stmt × I')} {SD : C.SimData} (Hc : C.Honest SD I' relI)
    (ε : ℕ → ℕ → ℝ) : Prop :=
  NARG.ROM.ZeroKnowledge (fun x w => (x, w) ∈ relI)
    (T.prover kS hb hf (RealizedProgram.ProofSystem.IOP.honest Hc)) (PMF.uniformOfFintype _)
      (T.simulator kS hb hf SD) ε

variable (T kS hb) in
open Classical in
/-- **Simulation-sound extractability at the setting with merges in the QROM**
(`SPBCS.SimulationSoundExtractableFresh`) with the counted simulator of
`RealizedProgram.ProofSystem.IOP.simulator SD`, the extractor `E` of `rel'` and the verifier's query budget `kq`, with
error `ε`. -/
def SimExtractable [DecidableEq Stmt] {pB : ℕ} (hf : T.ProofFormat kS hb pB) {I' : Type} {relI : Set (Stmt × I')} {SD : C.SimData} (Hc : C.Honest SD I' relI) {W' : Type}
    (rel' : Set (Stmt × W')) (E : CausalExtractor C.P C.term Stmt W') (kq : ℕ)
    (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  (T.model kS hb).SimulationSoundExtractableFresh pB
    (T.queries kS hb) rel' E kq ((T.simulator kS hb hf SD).encode queryEncoding) ε

open Classical in
/-- **Simulation-sound extractability at the setting with merges in the QROM**
(`SPBCS.simulation_sound_extractability`, the `simExtractability` clause of
`SPBCS.knowledgeGuarantees` at the budget `kq`) against query-bounded adversaries, with the
counted simulator of `RealizedProgram.ProofSystem.IOP.simulator SD` and the database extractor at the extractor mapped
by `g`, at the verifier's query budget `kq` (`hkq`), with `q = 2 |Pos| + keyCount + Σ_d nb d`
simulator queries per proof query (`RealizedProgram.ProofSystem.IOP.card_site`: one site per branch). -/
theorem simExtractability [Inhabited W] [DecidableEq Stmt] (Sd : C.Sound) {W' : Type} {rel' : Set (Stmt × W')}
    {g : Stmt → W → W'} (hg : ∀ x w, (x, w) ∈ rel → (x, g x w) ∈ rel') {kq : ℕ}
    (hkq : ∀ x h π, (T.model kS hb).Accepts h x π ((T.queries kS hb) x) →
      ((T.model kS hb).queries x π h ((T.queries kS hb) x)).length ≤ kq)
    {pB : ℕ} (hf : T.ProofFormat kS hb pB) {I' : Type} {relI : Set (Stmt × I')} {SD : C.SimData} (Hc : C.Honest SD I' relI) :
    T.SimExtractable kS hb hf Hc rel' (C.extractor.mapWit g) kq
      ((T.model kS hb).simExtractionError kq (maxError Sd.error)
        (2 * Fintype.card (T.model kS hb).Pos + (T.model kS hb).keyCount +
          ∑ d, C.shape.nb d)) := by
  have hk : 0 < (T.setting kS hb).k := hb.k_pos
  have h := SPBCS.simulation_sound_extractability (M := (T.model kS hb))
    (B := pB) (T.queries kS hb) hkq (Sd.causal_rbr.mapWit hg)
    ((T.model kS hb).niGrindSimulatorProg (T.setting kS hb).layout
      (T.viewEncoder kS hb).toViewRead pB (T.grindSearch kS hb) id
      (RealizedProgram.ProofSystem.IOP.simulator SD)
      (T.preimages kS hb))
    (SPBCS.simAssignsAtKeys_niGrindSimulatorProg hk (T.setting kS hb).layout
      (T.viewEncoder kS hb) pB (T.grindSearch kS hb) id
      (RealizedProgram.ProofSystem.IOP.simulator SD) (T.preimages kS hb))
  unfold SimExtractable
  rw [(T.model kS hb).encode_niGrindSimulatorBounded (T.setting kS hb).layout
    (T.encoders kS hb) (T.viewEncoder kS hb)
    (hf.withGrinding C.grind (T.grinding kS hb)) (T.grindSearch kS hb) id (RealizedProgram.ProofSystem.IOP.simulator SD)
    (T.preimages kS hb), ← C.card_site]
  exact h

open Classical in
/-- **Simulation-sound extractability at the setting with merges in the QROM at the slot
constant** (`SPBCS.simulation_sound_extractability_slot` at the budget `kq`): as
`simExtractability`, at the knowledge error with the collision coefficient `max 2 m + 1`, `m = C.m`
the number of domains (`card_treeSig_eq`). -/
theorem simExtractability_slot [Inhabited W] [DecidableEq Stmt] (Sd : C.Sound) {W' : Type}
    {rel' : Set (Stmt × W')} {g : Stmt → W → W'} (hg : ∀ x w, (x, w) ∈ rel → (x, g x w) ∈ rel')
    {kq : ℕ}
    (hkq : ∀ x h π, (T.model kS hb).Accepts h x π ((T.queries kS hb) x) →
      ((T.model kS hb).queries x π h ((T.queries kS hb) x)).length ≤ kq)
    {pB : ℕ} (hf : T.ProofFormat kS hb pB) {I' : Type} {relI : Set (Stmt × I')} {SD : C.SimData}
    (Hc : C.Honest SD I' relI) :
    T.SimExtractable kS hb hf Hc rel' (C.extractor.mapWit g) kq fun tq Q =>
      knowledgeError T.k (Configurations.fsExtraBytes + T.maxGrant)
        (kq + Q * (2 * Fintype.card (T.model kS hb).Pos +
          (T.model kS hb).keyCount + ∑ d, C.shape.nb d))
        (tq + Q * (2 * Fintype.card (T.model kS hb).Pos +
          (T.model kS hb).keyCount + ∑ d, C.shape.nb d) +
          (kq + Q * (2 * Fintype.card (T.model kS hb).Pos +
            (T.model kS hb).keyCount + ∑ d, C.shape.nb d)))
        C.m 0 (maxError Sd.error) := by
  have hk : 0 < (T.setting kS hb).k := hb.k_pos
  have h := SPBCS.simulation_sound_extractability_slot (M := (T.model kS hb))
    (B := pB) (T.queries kS hb) hkq (Sd.causal_rbr.mapWit hg)
    ((T.model kS hb).niGrindSimulatorProg (T.setting kS hb).layout
      (T.viewEncoder kS hb).toViewRead pB (T.grindSearch kS hb) id
      (RealizedProgram.ProofSystem.IOP.simulator SD)
      (T.preimages kS hb))
    (SPBCS.simAssignsAtKeys_niGrindSimulatorProg hk (T.setting kS hb).layout
      (T.viewEncoder kS hb) pB (T.grindSearch kS hb) id
      (RealizedProgram.ProofSystem.IOP.simulator SD) (T.preimages kS hb))
  rw [card_treeSig_eq T kS hb] at h
  unfold SimExtractable
  rw [(T.model kS hb).encode_niGrindSimulatorBounded (T.setting kS hb).layout
    (T.encoders kS hb) (T.viewEncoder kS hb)
    (hf.withGrinding C.grind (T.grinding kS hb)) (T.grindSearch kS hb) id (RealizedProgram.ProofSystem.IOP.simulator SD)
    (T.preimages kS hb), ← C.card_site]
  exact h

variable (T kS hb) in
/-- **Weak online simulation extractability at the setting with merges in the ROM**
(`SPBCS.WeakOnlineSimulationExtractableROM`) with the classical simulator program of
`RealizedProgram.ProofSystem.IOP.simulator SD` (the program of `simulator`), making at most `q` queries per proof query, the
extractor `E` of `rel'` and the verifier's query budget `kq`, with error `ε`. -/
def SimExtractableROM [DecidableEq Stmt] {pB : ℕ} (hf : T.ProofFormat kS hb pB) {I' : Type} {relI : Set (Stmt × I')} {SD : C.SimData} (Hc : C.Honest SD I' relI) {W' : Type}
    (rel' : Set (Stmt × W')) (E : CausalExtractor C.P C.term Stmt W') (kq q : ℕ)
    (ε : ℕ → ℕ → ℝ≥0∞) : Prop :=
  (T.model kS hb).WeakOnlineSimulationExtractableROM pB
    (T.queries kS hb) rel' E kq
    (T.simulator kS hb hf SD).prog q ε

/-- **Weak online simulation extractability at the setting with merges in the ROM**
(`SPBCS.weak_online_simulation_extractability_rom`, the `simExtractabilityROM` clause of
`SPBCS.knowledgeGuarantees` at the budget `kq`) against query-bounded classical adversaries
with an auxiliary output, with the classical simulator program of `RealizedProgram.ProofSystem.IOP.simulator SD` and
the database extractor at the extractor mapped by `g`, at the verifier's query budget `kq`
(`hkq`), with `q = 2 |Pos| + keyCount + Σ_d nb d` simulator queries per proof query
(`RealizedProgram.ProofSystem.IOP.card_site`: one site per branch): oracle simulation error `0` and extraction error
`simExtractionErrorROM kq (maxError ε) q`. -/
theorem simExtractabilityROM [Inhabited W] [DecidableEq Stmt] (Sd : C.Sound) {W' : Type} {rel' : Set (Stmt × W')}
    {g : Stmt → W → W'} (hg : ∀ x w, (x, w) ∈ rel → (x, g x w) ∈ rel') {kq : ℕ}
    (hkq : ∀ x h π, (T.model kS hb).Accepts h x π ((T.queries kS hb) x) →
      ((T.model kS hb).queries x π h ((T.queries kS hb) x)).length ≤ kq)
    {pB : ℕ} (hf : T.ProofFormat kS hb pB) {I' : Type} {relI : Set (Stmt × I')} {SD : C.SimData} (Hc : C.Honest SD I' relI) :
    T.SimExtractableROM kS hb hf Hc rel' (C.extractor.mapWit g) kq
      (2 * Fintype.card (T.model kS hb).Pos + (T.model kS hb).keyCount +
        ∑ d, C.shape.nb d)
      ((T.model kS hb).simExtractionErrorROM kq (maxError Sd.error)
        (2 * Fintype.card (T.model kS hb).Pos + (T.model kS hb).keyCount +
          ∑ d, C.shape.nb d)) := by
  have hk : 0 < (T.setting kS hb).k := hb.k_pos
  have h := SPBCS.weak_online_simulation_extractability_rom (M := (T.model kS hb))
    (B := pB) (Qs := (T.queries kS hb))
    (Sim := ((T.model kS hb).niGrindSimulatorTotal (T.setting kS hb).layout
      (T.viewEncoder kS hb).toViewRead pB (T.grindSearch kS hb) id
      (RealizedProgram.ProofSystem.IOP.simulator SD)
      (T.preimages kS hb)).prog)
    (fun x a => (T.model kS hb).assignsAtKeys_niGrindSimulatorTotal
      (T.setting kS hb).layout (T.viewEncoder kS hb).toViewRead pB (T.grindSearch kS hb)
      id _ (T.preimages kS hb) hk x a)
    (fun _ _ G => (T.model kS hb).length_trace_grindProg_le (h := G)
      (T.setting kS hb).layout (T.viewEncoder kS hb).toViewRead pB _ _ _ _ _ _ _ _ _)
    (Sd.causal_rbr.mapWit hg) hkq
  unfold SimExtractableROM
  rw [simulator, Grinding.niSimulator, Internal.niSimulatorOf,
    (T.model kS hb).niGrindSimulatorBounded_eq, ← C.card_site]
  exact h

/-- **Weak online simulation extractability at the setting with merges in the ROM at the slot
constant** (`SPBCS.weak_online_simulation_extractability_rom_slot` at the budget `kq`): as
`simExtractabilityROM`, at the classical knowledge error with the collision coefficient
`max 2 m + 1`, `m = C.m` the number of domains (`card_treeSig_eq`). -/
theorem simExtractabilityROM_slot [Inhabited W] [DecidableEq Stmt] (Sd : C.Sound) {W' : Type}
    {rel' : Set (Stmt × W')} {g : Stmt → W → W'} (hg : ∀ x w, (x, w) ∈ rel → (x, g x w) ∈ rel')
    {kq : ℕ}
    (hkq : ∀ x h π, (T.model kS hb).Accepts h x π ((T.queries kS hb) x) →
      ((T.model kS hb).queries x π h ((T.queries kS hb) x)).length ≤ kq)
    {pB : ℕ} (hf : T.ProofFormat kS hb pB) {I' : Type} {relI : Set (Stmt × I')} {SD : C.SimData}
    (Hc : C.Honest SD I' relI) :
    T.SimExtractableROM kS hb hf Hc rel' (C.extractor.mapWit g) kq
      (2 * Fintype.card (T.model kS hb).Pos + (T.model kS hb).keyCount +
        ∑ d, C.shape.nb d) fun tq Q =>
      knowledgeErrorROM T.k (tq + Q * (2 * Fintype.card (T.model kS hb).Pos +
        (T.model kS hb).keyCount + ∑ d, C.shape.nb d) + kq)
        C.m 0 (maxError Sd.error) := by
  have hk : 0 < (T.setting kS hb).k := hb.k_pos
  have h := SPBCS.weak_online_simulation_extractability_rom_slot (M := (T.model kS hb))
    (B := pB) (Qs := (T.queries kS hb))
    (Sim := ((T.model kS hb).niGrindSimulatorTotal (T.setting kS hb).layout
      (T.viewEncoder kS hb).toViewRead pB (T.grindSearch kS hb) id
      (RealizedProgram.ProofSystem.IOP.simulator SD)
      (T.preimages kS hb)).prog)
    (fun x a => (T.model kS hb).assignsAtKeys_niGrindSimulatorTotal
      (T.setting kS hb).layout (T.viewEncoder kS hb).toViewRead pB (T.grindSearch kS hb)
      id _ (T.preimages kS hb) hk x a)
    (fun _ _ G => (T.model kS hb).length_trace_grindProg_le (h := G)
      (T.setting kS hb).layout (T.viewEncoder kS hb).toViewRead pB _ _ _ _ _ _ _ _ _)
    (Sd.causal_rbr.mapWit hg) hkq
  rw [card_treeSig_eq T kS hb] at h
  unfold SimExtractableROM
  rw [simulator, Grinding.niSimulator, Internal.niSimulatorOf,
    (T.model kS hb).niGrindSimulatorBounded_eq, ← C.card_site]
  exact h

variable (T kS hb) in
open Classical in
/-- **Simulation-sound extractability for tests that query the oracle, at the setting with merges
in the QROM** (`SPBCS.SimulationSoundExtractableSimOracle`), with the counted simulator of
`RealizedProgram.ProofSystem.IOP.simulator SD`, the causal extractor `E` of `rel'` (from which the targeted extractor
is built) and the verifier's query budget `kq`, with error `ε`. -/
def SimExtractableSimOracle [DecidableEq Stmt] {pB : ℕ} (hf : T.ProofFormat kS hb pB) {I' : Type} {relI : Set (Stmt × I')} {SD : C.SimData} (Hc : C.Honest SD I' relI)
    {W' : Type} (rel' : Set (Stmt × W')) (E : CausalExtractor C.P C.term Stmt W') (kq : ℕ)
    (ε : ℕ → ℕ → ℕ → ℝ≥0∞) : Prop :=
  (T.model kS hb).SimulationSoundExtractableSimOracle pB
    (T.queries kS hb) rel' E kq ((T.simulator kS hb hf SD).encode queryEncoding) ε

open Classical in
/-- **Simulation-sound extractability for tests that query the oracle, at the setting with merges in
the QROM** (`SPBCS.simulation_sound_extractability_sim_oracle`, the
`simExtractabilitySimOracle` clause of `SPBCS.knowledgeGuarantees` at the budget `kq`) against
query-bounded adversaries, with the counted simulator of `RealizedProgram.ProofSystem.IOP.simulator SD` and the targeted
extractor at the extractor mapped by `g`, at the verifier's query budget `kq` (`hkq`), with
`q = 2 |Pos| + keyCount + Σ_d nb d` simulator queries per proof query (`RealizedProgram.ProofSystem.IOP.card_site`: one site
per branch) and the swap error at the test's queries. -/
theorem simExtractabilitySimOracle [Inhabited W] [DecidableEq Stmt] (Sd : C.Sound) {W' : Type}
    {rel' : Set (Stmt × W')} {g : Stmt → W → W'} (hg : ∀ x w, (x, w) ∈ rel → (x, g x w) ∈ rel')
    {kq : ℕ}
    (hkq : ∀ x h π, (T.model kS hb).Accepts h x π ((T.queries kS hb) x) →
      ((T.model kS hb).queries x π h ((T.queries kS hb) x)).length ≤ kq)
    {pB : ℕ} (hf : T.ProofFormat kS hb pB) {I' : Type} {relI : Set (Stmt × I')} {SD : C.SimData} (Hc : C.Honest SD I' relI) :
    T.SimExtractableSimOracle kS hb hf Hc rel' (C.extractor.mapWit g) kq
      fun tq tTest Q => (T.model kS hb).simExtractionError kq (maxError Sd.error)
          (2 * Fintype.card (T.model kS hb).Pos + (T.model kS hb).keyCount +
            ∑ d, C.shape.nb d) (tq + tTest) Q +
        (T.model kS hb).swapError tTest := by
  have hk : 0 < (T.setting kS hb).k := hb.k_pos
  have h := SPBCS.simulation_sound_extractability_sim_oracle
    (M := (T.model kS hb)) (B := pB) (T.queries kS hb) hkq
    (Sd.causal_rbr.mapWit hg)
    ((T.model kS hb).niGrindSimulatorProg (T.setting kS hb).layout
      (T.viewEncoder kS hb).toViewRead pB (T.grindSearch kS hb) id
      (RealizedProgram.ProofSystem.IOP.simulator SD)
      (T.preimages kS hb))
    (SPBCS.simAssignsAtKeys_niGrindSimulatorProg hk (T.setting kS hb).layout
      (T.viewEncoder kS hb) pB (T.grindSearch kS hb) id
      (RealizedProgram.ProofSystem.IOP.simulator SD) (T.preimages kS hb))
  unfold SimExtractableSimOracle
  rw [(T.model kS hb).encode_niGrindSimulatorBounded (T.setting kS hb).layout
    (T.encoders kS hb) (T.viewEncoder kS hb)
    (hf.withGrinding C.grind (T.grinding kS hb)) (T.grindSearch kS hb) id (RealizedProgram.ProofSystem.IOP.simulator SD)
    (T.preimages kS hb), ← C.card_site]
  exact h

open Classical in
/-- **Simulation-sound extractability for tests that query the oracle, at the setting with merges in
the QROM, at the slot constant** (`SPBCS.simulation_sound_extractability_sim_oracle_slot` at the
budget `kq`): as `simExtractabilitySimOracle`, at the knowledge error with the collision coefficient
`max 2 m + 1`, `m = C.m` the number of domains (`card_treeSig_eq`). -/
theorem simExtractabilitySimOracle_slot [Inhabited W] [DecidableEq Stmt] (Sd : C.Sound) {W' : Type}
    {rel' : Set (Stmt × W')} {g : Stmt → W → W'} (hg : ∀ x w, (x, w) ∈ rel → (x, g x w) ∈ rel')
    {kq : ℕ}
    (hkq : ∀ x h π, (T.model kS hb).Accepts h x π ((T.queries kS hb) x) →
      ((T.model kS hb).queries x π h ((T.queries kS hb) x)).length ≤ kq)
    {pB : ℕ} (hf : T.ProofFormat kS hb pB) {I' : Type} {relI : Set (Stmt × I')} {SD : C.SimData}
    (Hc : C.Honest SD I' relI) :
    T.SimExtractableSimOracle kS hb hf Hc rel' (C.extractor.mapWit g) kq
      fun tq tTest Q => knowledgeError T.k (Configurations.fsExtraBytes + T.maxGrant)
          (kq + Q * (2 * Fintype.card (T.model kS hb).Pos +
            (T.model kS hb).keyCount + ∑ d, C.shape.nb d))
          (tq + tTest + Q * (2 * Fintype.card (T.model kS hb).Pos +
            (T.model kS hb).keyCount + ∑ d, C.shape.nb d) +
            (kq + Q * (2 * Fintype.card (T.model kS hb).Pos +
              (T.model kS hb).keyCount + ∑ d, C.shape.nb d)))
          C.m 0 (maxError Sd.error) +
        (T.model kS hb).swapError tTest := by
  have hk : 0 < (T.setting kS hb).k := hb.k_pos
  have h := SPBCS.simulation_sound_extractability_sim_oracle_slot
    (M := (T.model kS hb)) (B := pB) (T.queries kS hb) hkq
    (Sd.causal_rbr.mapWit hg)
    ((T.model kS hb).niGrindSimulatorProg (T.setting kS hb).layout
      (T.viewEncoder kS hb).toViewRead pB (T.grindSearch kS hb) id
      (RealizedProgram.ProofSystem.IOP.simulator SD)
      (T.preimages kS hb))
    (SPBCS.simAssignsAtKeys_niGrindSimulatorProg hk (T.setting kS hb).layout
      (T.viewEncoder kS hb) pB (T.grindSearch kS hb) id
      (RealizedProgram.ProofSystem.IOP.simulator SD) (T.preimages kS hb))
  rw [card_treeSig_eq T kS hb] at h
  unfold SimExtractableSimOracle
  rw [(T.model kS hb).encode_niGrindSimulatorBounded (T.setting kS hb).layout
    (T.encoders kS hb) (T.viewEncoder kS hb)
    (hf.withGrinding C.grind (T.grinding kS hb)) (T.grindSearch kS hb) id (RealizedProgram.ProofSystem.IOP.simulator SD)
    (T.preimages kS hb), ← C.card_site]
  exact h

end Statements

end ProofSystemTranscript

end GordieHowe.SPBCS
