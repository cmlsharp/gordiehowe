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
- `sealedViewEncoder`: the view encoder of the setting at the sealed views.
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

/-- **The rounds' writes of the sealed composite fit in `(maxRounds + 1) · 2^20` bytes**: the
composite's rounds and the seal's one (`size_sealedTerm`). -/
theorem sealedRounds_mul_le (hb : T.Bounds) :
    (∑ q : C.sealedTerm.Leaf, sealRounds C.rounds q.label) * max (2 ^ 20) (9 + T.k) ≤
      (Configurations.maxRounds + 1) * 2 ^ 20 := by
  have := hb.k_le
  rw [max_eq_left (by omega), ← SPTerm.size_eq_sum, C.size_sealedTerm, SPTerm.size_eq_sum]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hb.n_le 1)

/-- **The final digests of one chain input of the sealed composite have at most `2^18` bytes**:
at most `max (sup nb) m ≤ 2^8` hidden branches (`nJ_sealedMerges`). -/
theorem sealedNJ_mul_le (hb : T.Bounds) : C.sealedMerges.nJ * T.k ≤ 2 ^ 8 * 2 ^ 10 := by
  rw [C.nJ_sealedMerges]
  exact Nat.mul_le_mul (max_le (Finset.sup_le fun d _ => hb.nb_le d) hb.m_le) hb.k_le

variable (T) (kS : ℕ) (hb : T.MergeBounds kS)

/-- **The write of every prover message of the sealed composite**: the composite's setting's at
the composite's components, the seal message's write (`sealWrite`) at the seal. -/
def sealedWrite : ∀ j i, WriteCodec (CompWrite C.sealedCausalIOP T.k j i)
  | .inl j, i => (T.setting kS hb).write j i
  | .inr (), _ => sealWrite T.k

/-- **The leaf codec of every tree of the sealed composite**: the composite's setting's at the
composite's components. The seal message has no tree. -/
def sealedLeaf :
    ∀ j i (τ : Fin ((C.sealedCausalIOP.comp j).nTrees i)),
      Codec ((C.sealedCausalIOP.comp j).Leaf i τ)
  | .inl j, i, τ => (T.setting kS hb).leaf j i τ
  | .inr (), _, τ => τ.elim0

/-- **The challenge samplers of the sealed composite**: the composite's setting's at the
composite's components. The seal has no challenge round. -/
def sealedSampler : ∀ j (i : (sealP C.P j).ChallengeIdx),
    Sampler T.k (Configurations.fsExtraBytes + T.maxGrant) ((sealP C.P j).Challenge i)
  | .inl j, i => (T.setting kS hb).sampler j i
  | .inr (), i => ((isEmpty_challengeIdx_sealP C.P).false i).elim

/-- A serialized leaf of the sealed composite has at most `2^40` bytes. -/
theorem sealedLeaf_fit :
    ∀ j i τ c, ((T.sealedLeaf kS hb j i τ).ser c).length ≤ 2 ^ 40
  | .inl j, i, τ, c => (T.setting kS hb).leaf_fit j i τ c
  | .inr (), _, τ, _ => τ.elim0

/-- A write of the sealed composite has at most `2^20` bytes. -/
theorem sealedWrite_B_le : ∀ j i, (T.sealedWrite kS hb j i).B ≤ 2 ^ 20
  | .inl j, i => (T.setting kS hb).write_B_le j i
  | .inr (), _ => sealWrite_B_le T.k

/-- A message of the sealed composite carries at most one tree per domain. -/
theorem sealedNTrees_le_m : ∀ j i, (C.sealedCausalIOP.comp j).nTrees i ≤ C.m
  | .inl j, i => C.nTrees_le_m j i
  | .inr (), _ => Nat.zero_le _

/-- **The setting with merges of the sealed composite** (module docstring): the parameters of
the composite's setting (`ProofSystemTranscript.setting`, read off its fields), the sealed site
layout and the sealed per-component data. -/
def sealedSetting : Setting C.sealedCausalIOP C.sealedMerges T.k where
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
        g ≤ (Configurations.maxRounds + 1) * 2 ^ 20 → f ≤ 2 ^ 8 * 2 ^ 10 →
        a + d + g + f ≤ 2 ^ 40 := by
      have := hb.kS_le
      have := hb.m_le
      simp only [Configurations.maxRounds]
      omega
    exact key _ _ _ _ (length_saltedCodec_le hb.toBounds x) h2 (sealedRounds_mul_le hb.toBounds)
      (sealedNJ_mul_le hb.toBounds)
  sampler := T.sealedSampler kS hb

/-- **The preimage samplers of the sealed composite's samplers**: the composite's
(`RealizedProgram.ProofSystem.IOP.preimagesOf`) at the composite's components. The seal has no
challenge round. -/
def sealedPreimage : ∀ j (i : (sealP C.P j).ChallengeIdx), (T.sealedSampler kS hb j i).Preimage
  | .inl j, i =>
    C.preimagesOf T.readers T.k (Configurations.fsExtraBytes + T.maxGrant) T.stream j i
  | .inr (), i => ((isEmpty_challengeIdx_sealP C.P).false i).elim

/-- **The preimage samplers of the sealed setting's samplers** (`sealedPreimage`), from which the
zero-knowledge simulator draws each round's stream at its simulated challenge. -/
def sealedPreimages : (T.sealedSetting kS hb).model.Preimages := fun c =>
  T.sealedPreimage kS hb c.leaf.label c.idx

/-- **The sealed proofs of the sealed setting are inhabited**: a proof of the setting
(`Setting.nonempty_niProof`) from a full transcript of the sealed composite
(`nonempty_fullTr_sealTerm` at the composite's, `SimData.nonempty_fullTr` at the simulator data
`SD`) and the all-zero seal. No witness is needed. -/
theorem nonempty_sealedNIProof (SD : C.SimData) [Nonempty Stmt] :
    Nonempty (T.sealedSetting kS hb).model.SealedProof := by
  have := SD.nonempty_fullTr
  have : Nonempty (FullTr (sealP C.P) C.sealedTerm) := nonempty_fullTr_sealTerm C.P
  obtain ⟨π⟩ := (T.sealedSetting kS hb).nonempty_niProof
  exact ⟨⟨π, fun _ => 0⟩⟩

/-- **The view encoder of the sealed setting** (`sealedViewEncoder` at `sealedSetting`): the
sealed views, and the writes and the opened columns read off them. -/
abbrev sealedViewEncoder :
    SPBCS.ViewEncoder (M := (T.sealedSetting kS hb).model) (T.sealedSetting kS hb).encoder
      (T.sealedSetting kS hb).queries :=
  C.sealedViewEncoder (T.sealedSetting kS hb)

variable {T kS hb}

/-- **Every tree of the sealed composite has at most `N` leaves** when every domain's tree has. -/
theorem sealedNLeaves_le {N : ℕ} (hN : ∀ d, (C.oracle d).nLeaves ≤ N) :
    ∀ j i (τ : Fin ((C.sealedCausalIOP.comp j).nTrees i)),
      (C.sealedCausalIOP.comp j).nLeaves i τ ≤ N
  | .inl j, i, τ => C.nLeaves_comp_le hN j i τ
  | .inr (), _, τ => τ.elim0

/-- **The format bounds of the query phases of the sealed setting**: at most `nq` queried leaves
and trees of at most `N` leaves, from the composite's (`formatBounds`): the sealed composite
queries the composite's positions (`length_pos_sealedCausalIOP`). -/
theorem sealedFormatBounds {N nq : ℕ} (hN : ∀ d, (C.oracle d).nLeaves ≤ N)
    (hq : ∀ ch, (C.queryList ch).length ≤ nq) :
    (T.sealedSetting kS hb).model.FormatBounds (T.sealedSetting kS hb).queries nq N :=
  (T.sealedSetting kS hb).formatBounds
    (fun ch => (C.length_pos_sealedCausalIOP ch).trans_le (hq _))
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
      (Claim Stmt (T.sealedSetting kS hb).model.SealedProof) Stmt :=
  (T.sealedSetting kS hb).model.toQVerifierSealed C.sealLeaf (T.sealedSetting kS hb).queries kq

/-- **The sealed verifier of the sealed setting in the ROM** with `kq` queries
(`SPBCS.toRVerifierSealed` at the seal leaf). -/
abbrev sealedVerifierROM (kq : ℕ) :
    NARG.ROM.Verifier
      (Query (T.sealedSetting kS hb).k (T.sealedSetting kS hb).kN (T.sealedSetting kS hb).kS
        (T.sealedSetting kS hb).L)
      (Out (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e)
      (Claim Stmt (T.sealedSetting kS hb).model.SealedProof) Stmt :=
  (T.sealedSetting kS hb).model.toRVerifierSealed C.sealLeaf (T.sealedSetting kS hb).queries kq

/-- **The proof format of the zero-knowledge games at the sealed setting** with the proof bound
`pB` (`FormatBounds` at `pB`, as `ProofFormat`). -/
abbrev sealedProofFormat (pB : ℕ) : Prop :=
  (T.sealedSetting kS hb).model.FormatBounds (T.sealedSetting kS hb).queries pB pB

/-- **A query budget of the sealed setting's verifier**: on every accepting run it makes at most
`kq` queries (`QueriesAtMost`, the body of `QueryBudget`). -/
abbrev sealedQueryBudget (kq : ℕ) : Prop :=
  (T.sealedSetting kS hb).model.QueriesAtMost (T.sealedSetting kS hb).queries kq

/-- **The sealed honest prover of the sealed setting** at the causal honest prover `honest`: the
prover of the setting (`SPBCS.niProver`, as `prover`) followed by the seal program `sealProgB`. -/
abbrev sealedProver {pB : ℕ} (hf : T.sealedProofFormat kS hb pB) {I' R : Type} [Fintype R]
    [Nonempty R] (honest : I' → R → CausalProver (sealP C.P) C.sealedTerm Stmt) :
    NARG.Prover
      (Query (T.sealedSetting kS hb).k (T.sealedSetting kS hb).kN (T.sealedSetting kS hb).kS
        (T.sealedSetting kS hb).L)
      (Out (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e) Stmt I'
      ((T.sealedSetting kS hb).model.BProof pB × Digest (T.sealedSetting kS hb).k)
      (SaltedCoins (FiatShamirSalt (T.sealedSetting kS hb).kS)
        ((T.sealedSetting kS hb).model.ProverCoins R)) :=
  ((T.sealedSetting kS hb).model.niProver (T.sealedSetting kS hb).layout honest
      (T.sealedSetting kS hb).encoder hf).post
    ((T.sealedSetting kS hb).model.sealProgB C.sealLeaf pB)
    ((T.sealedSetting kS hb).model.sealProgB_queriesLE C.sealLeaf pB)

/-- **The coins of the sealed simulators** at the simulator data `SD`: the Fiat-Shamir salt and
the coins of the joint simulator of the sealed views (`JointSimCoins` at `sealedSimulator SD`). -/
abbrev sealedSimCoins (SD : C.SimData) : Type :=
  SaltedCoins (FiatShamirSalt (T.sealedSetting kS hb).kS)
    ((T.sealedSetting kS hb).model.JointSimCoins (T.sealedViewEncoder kS hb).toViewRead
      (RealizedProgram.ProofSystem.IOP.sealedSimulator SD) (T.sealedPreimages kS hb))

/-- **The sealed simulator of the sealed setting** at the simulator data `SD`: the simulator of
the sealed views (`ViewEncoder.niSimulator` at `sealedSimulator SD`, as `simulator`) followed by
the seal program `sealProgOpt`, run against the oracle in force after the simulator's assignments
(`NARG.Simulator.post`). It is the simulator of every zero-knowledge and simulation-extraction
statement of the sealed setting.

Running time: that of `ViewEncoder.niSimulator` at the sealed setting and of the seal program.
This running time is argued here, not proved in Lean. -/
abbrev sealedSimulatorProg {pB : ℕ} (hf : T.sealedProofFormat kS hb pB) (SD : C.SimData) :
    NARG.Simulator
      (Query (T.sealedSetting kS hb).k (T.sealedSetting kS hb).kN (T.sealedSetting kS hb).kS
        (T.sealedSetting kS hb).L)
      (Out (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e) Stmt
      (Option ((T.sealedSetting kS hb).model.BProof pB × Digest (T.sealedSetting kS hb).k))
      (T.sealedSimCoins kS hb SD) :=
  ((T.sealedViewEncoder kS hb).niSimulator (T.sealedSetting kS hb).layout hf id
      (RealizedProgram.ProofSystem.IOP.sealedSimulator SD) (T.sealedPreimages kS hb)).post
    ((T.sealedSetting kS hb).model.sealProgOpt C.sealLeaf pB)
    ((T.sealedSetting kS hb).model.sealProgOpt_queriesLE C.sealLeaf pB)

/-- **The sealed simulator in the QROM**: `sealedSimulatorProg` run through `queryEncoding`.

Running time: that of `sealedSimulatorProg` (its Running time paragraph), each oracle query
encoded by `queryEncoding` in one pass over its bytes. This running time is argued here, not proved
in Lean. -/
abbrev sealedSimulatorQROM {pB : ℕ} (hf : T.sealedProofFormat kS hb pB) (SD : C.SimData) :
    NARG.Simulator
      (Bits (queryBits (T.sealedSetting kS hb).k (T.sealedSetting kS hb).kN
        (T.sealedSetting kS hb).kS (T.sealedSetting kS hb).L))
      (XOut (T.sealedSetting kS hb).k (T.sealedSetting kS hb).e) Stmt
      ((T.sealedSetting kS hb).model.SealedResponse pB) (T.sealedSimCoins kS hb SD) :=
  (T.sealedSimulatorProg kS hb hf SD).encode queryEncoding

/-- **The queries per proof query of the simulator of the sealed views** (as `simQueries`): two per
position, one per round of the sealed composite and one per site. -/
abbrev sealedSimProgQueries : ℕ :=
  2 * Fintype.card (T.sealedSetting kS hb).model.Pos + (C.term.size C.rounds + 1) +
    (C.m + ∑ d, C.shape.nb d)

end Statements

end ProofSystemTranscript

end GordieHowe.SPBCS
