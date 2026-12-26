-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Program.Transcript.MergeSetting
public import GordieHowe.ProofSystem.Program.ForkJoinSeal
public import GordieHowe.SPBCS.SealedPrograms
public import GordieHowe.SPBCS.SealedQROM
public import GordieHowe.SPBCS.SealedZK

@[expose] public section

/-!
# The setting of the sealed composite of a configuration with forked domains

The setting with merges (`GordieHowe.SPBCS.Setting`) of the sealed composite
(`GordieHowe.RealizedProgram.ProofSystem.IOP.sealedCausalIOP`, over the sealed merges
`sealedMerges`), built from the transcript data of the configuration
(`GordieHowe.SPBCS.ProofSystemTranscript`) and the facts of its setting with merges
(`ProofSystemTranscript.MergeBounds`).

- `sealedWrite`, `sealedLeaf`, `sealedSampler`, `sealedPreimage`: the per-component data. At a
  component of the composite, those of the composite's setting
  (`ProofSystemTranscript.setting`, `ProofSystemTranscript.preimages`); at the seal, the seal
  message's write (`SPBCS.sealWrite`), no leaf codec (the seal message has no tree) and no sampler
  (the seal has no challenge round).
- `sealedSetting T kS hb`: the setting, at the parameters of the composite's setting, the sealed
  site layout `sealedSiteLayout`. Its chain inputs fit: one more round
  (`sealedRounds_mul_le`), labels of at most `m + 2^8 + 6` bytes
  (`RealizedProgram.ProofSystem.IOP.length_sealedLabel_le`) and `max (sup nb) m` hidden branches
  (`sealedNJ_mul_le`).
- `sealedPreimages`: the preimage samplers of its samplers.
- `sealedViewEncoder`, `sealedColsIgnoreNonce`: the view laws of the sealed compiled model and its
  columns ignoring the nonce, proof devices.
- `sealedFormatBounds`: the format bounds of its query phases.
- The named objects the sealed guarantees are stated through, the sealed counterparts of the
  setting's (`ProofSystemTranscript.verifier`, `verifierROM`, `ProofFormat`, `QueryBudget`,
  `prover`, `simulator`, `simQueries`): `sealedVerifierQ`, `sealedVerifierROM`,
  `sealedProofFormat`, `sealedQueryBudget`, `sealedProver`, `sealedSimulatorProg`,
  `sealedSimulatorQROM`, `sealedSimProgQueries`, with the coins of the simulator
  `sealedSimCoins`. The sealed simulator `sealedSimulatorProg` is the simulator of every
  zero-knowledge and simulation-extraction statement of the sealed setting; `sealedSimulatorQROM`
  is it run through `queryEncoding`.
-/

namespace GordieHowe.SPBCS

open IOP IOP.ProtocolSpec IOP.SPTerm SPBCS GordieHowe.QROM
open scoped NNReal ENNReal

variable {Stmt W : Type} {rel : Set (Stmt × W)}

namespace ProofSystemTranscript

variable {C : RealizedProgram.ProofSystem.IOP Stmt W rel} {T : ProofSystemTranscript C}

/-- **The rounds' writes of the sealed composite fit in `(maxRounds + 1) · maxWrite` bytes**:
the composite's rounds and the seal's one (`size_sealedTerm`). -/
theorem sealedRounds_mul_le (hb : T.Bounds) :
    (∑ q : C.sealedTerm.Leaf, sealRounds C.rounds q.label) *
        max Configurations.maxWrite (9 + T.k) ≤
      (Configurations.maxRounds + 1) * Configurations.maxWrite := by
  have := hb.k_le
  rw [max_eq_left (by simp only [Configurations.maxWrite]; omega), ← SPTerm.size_eq_sum, C.size_sealedTerm, SPTerm.size_eq_sum]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hb.n_le 1)

/-- **The final digests of one chain input of the sealed composite have at most `2^18` bytes**:
at most `max (sup nb) m ≤ 2^8` hidden branches (`nJ_sealedMerges`). -/
theorem sealedNJ_mul_le (hb : T.Bounds) : C.sealedMerges.nJ * T.k ≤ 2 ^ 8 * 2 ^ 10 := by
  rw [C.nJ_sealedMerges]
  exact Nat.mul_le_mul (max_le (Finset.sup_le fun d _ => hb.nb_le d) hb.m_le) hb.k_le

variable (T) (kS : ℕ) (hb : T.MergeBounds kS)

/-- **The write of every prover message of the sealed composite without grinding**: the
composite's setting's at the composite's components, the seal message's write (`sealWrite`) at the
seal. -/
def sealedWrite : ∀ j i, WriteCodec (CompWrite C.baseSealedCausalIOP T.k j i)
  | .inl j, i => (T.setting kS hb).write j i
  | .inr (), _ => sealWrite T.k

/-- **The leaf codec of every tree of the sealed composite**: the composite's setting's at the
composite's components. The seal message has no tree. -/
def sealedLeaf :
    ∀ j i (τ : Fin ((C.baseSealedCausalIOP.comp j).nTrees i)),
      Codec ((C.baseSealedCausalIOP.comp j).Leaf i τ)
  | .inl j, i, τ => (T.setting kS hb).leaf j i τ
  | .inr (), _, τ => τ.elim0

/-- **The challenge samplers of the sealed composite without grinding**: the composite's
setting's at the composite's components. The seal has no challenge round. -/
def sealedSampler : ∀ j (i : (sealP C.base j).ChallengeIdx),
    Sampler T.k (Configurations.fsExtraBytes + T.maxGrant) ((sealP C.base j).Challenge i)
  | .inl j, i => (T.setting kS hb).sampler j i
  | .inr (), i => ((isEmpty_challengeIdx_sealP C.base).false i).elim

/-- A serialized leaf of the sealed composite has at most `2^40` bytes. -/
theorem sealedLeaf_fit :
    ∀ j i τ c, ((T.sealedLeaf kS hb j i τ).ser c).length ≤ 2 ^ 40
  | .inl j, i, τ, c => (T.setting kS hb).leaf_fit j i τ c
  | .inr (), _, τ, _ => τ.elim0

/-- A write of the sealed composite has at most `maxWrite` bytes. -/
theorem sealedWrite_B_le : ∀ j i, (T.sealedWrite kS hb j i).B ≤ Configurations.maxWrite
  | .inl j, i => (T.setting kS hb).write_B_le j i
  | .inr (), _ => (sealWrite_B_le T.k).trans (by simp only [Configurations.maxWrite]; omega)

/-- A message of the sealed composite carries at most one tree per domain. -/
theorem sealedNTrees_le_m : ∀ j i, (C.baseSealedCausalIOP.comp j).nTrees i ≤ C.m
  | .inl j, i => C.nTrees_le_m j i
  | .inr (), _ => Nat.zero_le _

/-- **The setting with merges of the sealed composite** (module docstring), over the sealed
composite without grinding: the parameters of the composite's setting
(`ProofSystemTranscript.setting`, read off its fields), the sealed site layout and the sealed
per-component data. Grinding is added by `sealedGrinding`. -/
def sealedSetting : Setting C.baseSealedCausalIOP C.sealedMerges T.k where
  k := (T.setting kS hb).k
  kN := (T.setting kS hb).kN
  kS := (T.setting kS hb).kS
  L := (T.setting kS hb).L
  e := (T.setting kS hb).e
  kMin_le_k := (T.setting kS hb).kMin_le_k
  label := (T.setting kS hb).label
  stmt := (T.setting kS hb).stmt
  layout := C.sealedSiteLayout
  write := T.sealedWrite kS hb
  leaf := T.sealedLeaf kS hb
  leaf_fit := T.sealedLeaf_fit kS hb
  nd := (T.setting kS hb).nd
  one_le_nd := (T.setting kS hb).one_le_nd
  nTrees_le := sealedNTrees_le_m
  B := (T.setting kS hb).B
  write_B_le := T.sealedWrite_B_le kS hb
  fits x o := by
    have h2 := C.length_sealedLabel_le hb.nb_le o
    have key : ∀ a d g f : ℕ, a ≤ 2 ^ 10 + (9 + kS) + 2 ^ 20 → d ≤ C.m + 2 ^ 8 + 6 →
        g ≤ (Configurations.maxRounds + 1) * Configurations.maxWrite → f ≤ 2 ^ 8 * 2 ^ 10 →
        a + d + g + f ≤ 2 ^ 40 := by
      have := hb.kS_le
      have := hb.m_le
      simp only [Configurations.maxRounds, Configurations.maxWrite]
      omega
    exact key _ _ _ _ (length_saltedCodec_le hb.toBounds x) h2 (sealedRounds_mul_le hb.toBounds)
      (sealedNJ_mul_le hb.toBounds)
  sampler := T.sealedSampler kS hb

/-- **The grinding of the sealed setting** (`Setting.grinding`) at the roles `C.sealedGrind`: at
the composite's components, the composite's (`grinding`); the seal has no challenge round and
no grinding (`sealRoles_wf`). -/
def sealedGrinding : (T.sealedSetting kS hb).model.Grinding C.sealedGrind :=
  (T.sealedSetting kS hb).grinding (sealRoles_wf fun j => GrindRoles.ofPoints_wf C.base C.points j)
    (fun j i => match j, i with
      | .inl j, i => (T.grinding kS hb).split j i
      | .inr (), i => ((isEmpty_challengeIdx_sealP C.base).false i).elim)
    fun j i => match j, i with
      | .inl j, i => C.writeOf_B_le (roots_le hb.toBounds) hb.nonce_le j i
      | .inr (), i => T.sealedWrite_B_le kS hb (.inr ()) ⟨i.1, i.2⟩

/-- **The compiled model of the sealed setting**: the model with grinding of the sealed setting
(`sealedGrinding`). -/
abbrev sealedModel := (T.sealedGrinding kS hb).model

/-- **The query phases of the sealed setting**: the sealed setting's query phases with grinding
(`Grinding.queries`). -/
abbrev sealedQueries := (T.sealedGrinding kS hb).queries (T.sealedSetting kS hb).queries

/-- **The preimage samplers of the sealed compiled model's samplers**: the composite's
(`preimage`) at the composite's components. The seal has no challenge round. -/
def sealedPreimage :
    ∀ j (i : (C.sealedP j).ChallengeIdx), (((T.sealedModel kS hb).comp j).sampler i).Preimage
  | .inl j, i => T.preimage kS hb j i
  | .inr (), i => ((isEmpty_challengeIdx_sealP C.base).false i).elim

/-- **The preimage samplers of the sealed compiled model's samplers** (`sealedPreimage`), from
which the zero-knowledge simulator draws each round's stream at its simulated challenge. -/
def sealedPreimages : (T.sealedGrinding kS hb).Preimages := fun c =>
  T.sealedPreimage kS hb c.leaf.label c.idx

/-- The honest search of the sealed compiled model (`grindSearch`), a proof device. -/
abbrev sealedGrindSearch :=
  (T.sealedSetting kS hb).model.grindSearch C.sealedGrind (T.sealedGrinding kS hb)

/-- The encoders of the sealed compiled model (`encodersWithGrinding`). -/
abbrev sealedEncoders :=
  (T.sealedSetting kS hb).model.encodersWithGrinding C.sealedGrind (T.sealedGrinding kS hb)
    (T.sealedSetting kS hb).encoder

/-- **The sealed proofs of the sealed compiled model are inhabited**: a proof
(`SPBCS.nonempty_niProof`) from a full transcript of the sealed composite
(`nonempty_fullTr_sealTerm` at the composite's, `SimData.nonempty_fullTr` at the simulator data
`SD`) and the all-zero seal. No witness is needed. -/
theorem nonempty_sealedNIProof (SD : C.SimData) [Nonempty Stmt] :
    Nonempty (T.sealedModel kS hb).SealedProof := by
  obtain ⟨f⟩ := SD.nonempty_fullTr
  have : Nonempty (FullTr C.base C.term) := ⟨f.dropGrinding⟩
  obtain ⟨g⟩ : Nonempty (FullTr (sealP C.base) C.sealedTerm) := nonempty_fullTr_sealTerm C.base
  have : Nonempty (FullTr C.sealedP C.sealedTerm) :=
    ⟨fun p i => (C.sealedGrind p.label i).lift (g p i)⟩
  obtain ⟨π⟩ := SPBCS.nonempty_niProof (T.sealedEncoders kS hb)
  exact ⟨⟨π, fun _ => 0⟩⟩

/-- The view laws of the sealed compiled model (`ViewEncoder.withGrinding` at the sealed
setting's, `Setting.viewEncoder`), a proof device. -/
abbrev sealedViewEncoder :=
  (T.sealedSetting kS hb).viewEncoder.withGrinding C.sealedGrind (T.sealedGrinding kS hb)

/-- The columns of the sealed compiled model's encoders ignore the nonce
(`colsIgnoreNonce_withGrinding`), a proof device. -/
theorem sealedColsIgnoreNonce : ColsIgnoreNonce (T.sealedEncoders kS hb) :=
  (T.sealedSetting kS hb).model.colsIgnoreNonce_withGrinding C.sealedGrind (T.sealedGrinding kS hb)
    (T.sealedSetting kS hb).encoder

variable {T kS hb}

/-- **Every tree of the sealed composite has at most `N` leaves** when every domain's tree has. -/
theorem sealedNLeaves_le {N : ℕ} (hN : ∀ d, (C.oracle d).nLeaves ≤ N) :
    ∀ j i (τ : Fin ((C.baseSealedCausalIOP.comp j).nTrees i)),
      (C.baseSealedCausalIOP.comp j).nLeaves i τ ≤ N
  | .inl j, i, τ => C.nLeaves_comp_le hN j i τ
  | .inr (), _, τ => τ.elim0

/-- **The format bounds of the query phases of the sealed setting**: at most `nq` queried leaves
and trees of at most `N` leaves, from the composite's (`formatBounds`): the sealed composite
queries the composite's positions (`length_pos_baseSealedCausalIOP`). -/
theorem sealedFormatBounds {N nq : ℕ} (hN : ∀ d, (C.oracle d).nLeaves ≤ N)
    (hq : ∀ ch, (C.queryList ch).length ≤ nq) :
    (T.sealedSetting kS hb).model.FormatBounds (T.sealedSetting kS hb).queries nq N :=
  (T.sealedSetting kS hb).formatBounds
    (fun ch => (C.length_pos_baseSealedCausalIOP ch).trans_le (hq _))
    fun p i τ => sealedNLeaves_le hN p.label i τ

/-! ### The named objects of the sealed setting -/

section Statements

variable (T kS hb)

/-- **The sealed verifier of the sealed setting in the QROM** with `kq` queries
(`SPBCS.toQVerifierSealed` at the seal leaf). -/
abbrev sealedVerifierQ (kq : ℕ) :
    NARG.QROM.Verifier
      (queryBits (T.sealedSetting kS hb).k (T.sealedSetting kS hb).kN (T.sealedSetting kS hb).kS
        (T.sealedSetting kS hb).L)
      (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e
      (Claim Stmt (T.sealedModel kS hb).SealedProof) Stmt :=
  (T.sealedModel kS hb).toQVerifierSealed C.sealLeaf (T.sealedQueries kS hb) kq

/-- **The sealed verifier of the sealed setting in the ROM** with `kq` queries
(`SPBCS.toRVerifierSealed` at the seal leaf). -/
abbrev sealedVerifierROM (kq : ℕ) :
    NARG.ROM.Verifier
      (Query (T.sealedSetting kS hb).k (T.sealedSetting kS hb).kN (T.sealedSetting kS hb).kS
        (T.sealedSetting kS hb).L)
      (Out (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e)
      (Claim Stmt (T.sealedModel kS hb).SealedProof) Stmt :=
  (T.sealedModel kS hb).toRVerifierSealed C.sealLeaf (T.sealedQueries kS hb) kq

/-- **The proof format of the zero-knowledge games at the sealed setting** with the proof bound
`pB` (`FormatBounds` at `pB`, as `ProofFormat`). -/
abbrev sealedProofFormat (pB : ℕ) : Prop :=
  (T.sealedSetting kS hb).model.FormatBounds (T.sealedSetting kS hb).queries pB pB

/-- **A query budget of the sealed setting's verifier**: on every accepting run it makes at most
`kq` queries (`QueriesAtMost`, the body of `QueryBudget`). -/
abbrev sealedQueryBudget (kq : ℕ) : Prop :=
  (T.sealedModel kS hb).QueriesAtMost (T.sealedQueries kS hb) kq

/-- **The sealed honest prover of the sealed setting** at the causal honest prover `honest` of
the sealed composite without grinding: the compiled grinding prover of the sealed setting's
grinding (`SPBCS.Grinding.niProver` at `sealedGrinding`, as `prover`) followed by the seal program
`sealProgB`. -/
abbrev sealedProver {pB : ℕ} (hf : T.sealedProofFormat kS hb pB) {I' R : Type} [Fintype R]
    [Nonempty R] (honest : I' → R → CausalProver (sealP C.base) C.sealedTerm Stmt) :
    NARG.Prover
      (Query (T.sealedSetting kS hb).k (T.sealedSetting kS hb).kN (T.sealedSetting kS hb).kS
        (T.sealedSetting kS hb).L)
      (Out (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e) Stmt I'
      ((T.sealedModel kS hb).BProof pB × Digest (T.sealedSetting kS hb).k)
      (SaltedCoins (FiatShamirSalt (T.sealedSetting kS hb).kS)
        ((T.sealedModel kS hb).ProverCoins R)) :=
  ((T.sealedGrinding kS hb).niProver (T.sealedSetting kS hb).layout honest
      (T.sealedSetting kS hb).encoder hf).post
    ((T.sealedModel kS hb).sealProgB C.sealLeaf pB)
    ((T.sealedModel kS hb).sealProgB_queriesLE C.sealLeaf pB)

/-- **The coins of the sealed simulators** at the simulator data `SD`: the Fiat-Shamir salt and
the coins of the compiled grinding simulator (`GrindSimCoins` at the sealed compiled model's
search and `sealedSimulator SD`). -/
abbrev sealedSimCoins (SD : C.SimData) : Type :=
  SaltedCoins (FiatShamirSalt (T.sealedSetting kS hb).kS)
    (GrindSimCoins (T.sealedGrindSearch kS hb) (T.sealedPreimages kS hb)
      (RealizedProgram.ProofSystem.IOP.sealedSimulator SD))

/-- **The sealed simulator of the sealed setting** at the simulator data `SD`: the compiled
grinding simulator of the sealed setting's grinding (`SPBCS.Grinding.niSimulator` at
`sealedGrinding` and the simulator `sealedSimulator SD` of the sealed composite without grinding,
as `simulator`) followed by
the seal program `sealProgOpt`, run against the oracle in force after the simulator's assignments
(`NARG.Simulator.post`). It is the simulator of every zero-knowledge and simulation-extraction
statement of the sealed setting.

Running time: that of `Grinding.niSimulator` at the sealed setting and of the seal
program.
This running time is argued here, not proved in Lean. -/
abbrev sealedSimulatorProg {pB : ℕ} (hf : T.sealedProofFormat kS hb pB) (SD : C.SimData) :
    NARG.Simulator
      (Query (T.sealedSetting kS hb).k (T.sealedSetting kS hb).kN (T.sealedSetting kS hb).kS
        (T.sealedSetting kS hb).L)
      (Out (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e) Stmt
      (Option ((T.sealedModel kS hb).BProof pB × Digest (T.sealedSetting kS hb).k))
      (T.sealedSimCoins kS hb SD) :=
  ((T.sealedGrinding kS hb).niSimulator (T.sealedSetting kS hb).layout
      (T.sealedSetting kS hb).viewEncoder hf id (RealizedProgram.ProofSystem.IOP.sealedSimulator SD) (T.sealedPreimages kS hb)).post
    ((T.sealedModel kS hb).sealProgOpt C.sealLeaf pB)
    ((T.sealedModel kS hb).sealProgOpt_queriesLE C.sealLeaf pB)

/-- **The sealed simulator in the QROM**: `sealedSimulatorProg` run through `queryEncoding`.

Running time: that of `sealedSimulatorProg` (its Running time paragraph), each oracle query
encoded by `queryEncoding` in one pass over its bytes. This running time is argued here, not proved
in Lean. -/
abbrev sealedSimulatorQROM {pB : ℕ} (hf : T.sealedProofFormat kS hb pB) (SD : C.SimData) :
    NARG.Simulator
      (Bits (queryBits (T.sealedSetting kS hb).k (T.sealedSetting kS hb).kN
        (T.sealedSetting kS hb).kS (T.sealedSetting kS hb).L))
      (XOut (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e) Stmt
      ((T.sealedModel kS hb).SealedResponse pB) (T.sealedSimCoins kS hb SD) :=
  (T.sealedSimulatorProg kS hb hf SD).encode queryEncoding

/-- **The queries per proof query of the simulator with grinding of the sealed setting** (as
`simQueries`): two per position, one per chain input of the sealed setting's honest prover
(`keyCount`) and one per site. -/
abbrev sealedSimProgQueries : ℕ :=
  2 * Fintype.card (T.sealedModel kS hb).Pos + (T.sealedModel kS hb).keyCount +
    (C.m + ∑ d, C.shape.nb d)

end Statements

end ProofSystemTranscript

end GordieHowe.SPBCS
