-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.ZeroKnowledgeROM
public import GordieHowe.Model.ROM.LeafZK

@[expose] public section

/-!
# Query-counted zero knowledge of the spBCS compiler in the classical ROM

Zero knowledge of the spBCS compiler against classical adversaries all of whose queries are
counted (`ROM.NIZK.ZeroKnowledgeQueryBounded`, Unruh 2017 Definition 6, p. 14, with classical
adversaries): the prover `niProverZKM` with grinding and simulator `niGrindSimulator` of
`GordieHowe.SPBCS.zeroKnowledgeROM`, with the leaf term charged per query. The argument builds on the pieces below with the merge chain inputs
(`buildAssignAtt`, `saltOfBits`): the leaf kernel `leafKernel` replies with the honest proof built
from fresh attempt streams, the digests of the positions not opened at the challenges read from a value
per position. The error is the compiler's `SPBCS.zkErrorROMQuery δ`:

    Q t / 2^(8 kS) + Q (Q - 1) / (2 · 2^(8 kS)) + Q · keyCollisionBound
    + Q (4 t U + 4 (Q U² + U)) / 2^(8kN) + Q · (overrun + δ)          (`U = |Pos|`).
-/

/-!
## Query-counted zero knowledge in the classical ROM: the pieces

The pieces of zero knowledge against
classical adversaries all of whose queries are counted (`ROM.NIZK.ZeroKnowledgeQueryBounded`, Unruh
2017 Definition 6, p. 14, with classical adversaries): the honest prover `GordieHowe.SPBCS.niProverZKM`
and simulator `GordieHowe.SPBCS.niGrindSimulator` of `GordieHowe.SPBCS.zeroKnowledgeROM`, with the leaf term
charged per query, over the challenges of all leaves. The error (`GordieHowe.SPBCS.zkErrorROMQuery`) is

    Q t / 2^(8kS) + Q (Q - 1) / (2 · 2^(8kS))          (Fiat–Shamir salts)
    + Q · keyCollisionBound                            (lazy sampling of the attempt streams)
    + Q (4 t U + 4 (Q U² + U)) / 2^(8kN)                (hidden leaf digests, `U = |Pos|`)
    + Q · (overrun + δ)                                 (the observation).

**The leaf kernel** (`leafKernel`): the honest reply built from fresh attempt streams, with the digests of
the positions not opened at the challenges read from a value per position. The salt slot is the
Merkle salt of a `leaf` query (`leafSaltOfBits`); the only public salt is the default leaf's
(`defaultSalt`).
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM
open scoped ENNReal NNReal BigOperators

variable {k kN kS L e : ℕ}

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t}
  {X : Type} (M : SPBCS Mg P X k kN kS L e)

/-! ### Step 3: the uniform-digest kernel against the simulator -/

section Observation

/-- The digests of uniform values are uniform, with the further coins. -/
theorem map_digests_uniform :
    (PMF.uniformOfFintype (FiatShamirSalt kS × (M.Pos → MerkleSalt kN) × (M.Pos → XOut k e))).map
        (fun a => (a.1, a.2.1, fun p => (outEquiv k e (a.2.2 p)).digest)) =
      PMF.uniformOfFintype (FiatShamirSalt kS × (M.Pos → MerkleSalt kN) × (M.Pos → Digest k)) := by
  let eY : (M.Pos → XOut k e) ≃ (M.Pos → Digest k) × (M.Pos → Fin e → Byte) :=
    (Equiv.arrowCongr (Equiv.refl _) ((outEquiv k e).trans Out.equivProd)).trans
      (Equiv.arrowProdEquivProdArrow _ _ _)
  let eA : FiatShamirSalt kS × (M.Pos → MerkleSalt kN) × (M.Pos → XOut k e) ≃
      (FiatShamirSalt kS × (M.Pos → MerkleSalt kN) × (M.Pos → Digest k)) ×
        (M.Pos → Fin e → Byte) :=
    { toFun := fun a => ((a.1, a.2.1, (eY a.2.2).1), (eY a.2.2).2)
      invFun := fun b => (b.1.1, b.1.2.1, eY.symm (b.1.2.2, b.2))
      left_inv := fun a => by simp
      right_inv := fun b => by simp }
  conv_rhs => rw [← PMF.map_fst_uniformOfFintype (β := M.Pos → Fin e → Byte),
    ← PMF.map_uniformOfFintype_equiv eA, PMF.map_comp]
  rfl

end Observation

end

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {t : SPTerm ι}
  {Mg : Merges t} {γ : GrindRoles n} {X : Type} (M : SPBCS Mg (withGrindingP P γ) X k kN kS L e)

/-! ### The theorem -/

/-- **The query-counted zero-knowledge error of the composite in the classical random-oracle
model** at the HVZK error `δ`, `t` queries and `Q` proof queries:
`Q t / 2^(8kS) + Q (Q - 1) / (2 · 2^(8kS)) + Q · keyCollisionBound +
Q (4 t U + 4 (Q U² + U)) / 2^(8kN) + Q · (overrun + δ)` with `U = |Pos|`
(`zeroKnowledgeROMQuery`). -/
noncomputable def zkErrorROMQuery (δ : ℝ≥0) (tq Q : ℕ) : ℝ :=
  Q * tq / 2 ^ (8 * kS) + Q * (Q - 1) / (2 * 2 ^ (8 * kS)) +
    Q * M.keyCollisionBound.toReal +
    Q * ((4 * tq * Fintype.card M.Pos + 4 * (Q * Fintype.card M.Pos ^ 2 + Fintype.card M.Pos)) /
      2 ^ (8 * kN)) + Q * (M.overrun.toReal + δ)

end

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t}
  {X : Type} (M : SPBCS Mg P X k kN kS L e)

/-! ### Reading the oracle off the leaves -/

section Build

variable {h₁ h₂ : Query k kN kS L → Out k e}

/-- The leaf digests of a tree read the oracle only at the default leaf. -/
theorem leafDigestsOf_congr_default (hdef : ∀ c, h₁ (.leaf defaultSalt c) = h₂ (.leaf defaultSalt c))
    (ld : M.Pos → Digest k) (p : t.Leaf) (i : (P p.label).MessageIdx)
    (τ : Fin ((M.comp p.label).nTrees i)) :
    M.leafDigestsOf h₁ ld p i τ = M.leafDigestsOf h₂ ld p i τ := by
  funext j
  simp only [leafDigestsOf, defaultLeafDigest, MerkleTree.leafDigest]
  split_ifs
  · rfl
  · rw [show (fun _ : Fin kN => (0 : Byte)) = defaultSalt from rfl, hdef]

theorem nodeDigest_leafDigestsOf_congr_default
    (hdef : ∀ c, h₁ (.leaf defaultSalt c) = h₂ (.leaf defaultSalt c))
    (hnode : ∀ l r, h₁ (.node l r) = h₂ (.node l r)) (ld : M.Pos → Digest k) (p : t.Leaf)
    (i : (P p.label).MessageIdx) (τ : Fin ((M.comp p.label).nTrees i)) :
    MerkleTree.nodeDigest h₁ ((M.comp p.label).nLeaves i τ) (M.leafDigestsOf h₁ ld p i τ) =
      MerkleTree.nodeDigest h₂ ((M.comp p.label).nLeaves i τ) (M.leafDigestsOf h₂ ld p i τ) := by
  funext j
  rw [M.leafDigestsOf_congr_default hdef, MerkleTree.nodeDigest_congr hnode]

theorem rootsOf_congr_default (hdef : ∀ c, h₁ (.leaf defaultSalt c) = h₂ (.leaf defaultSalt c))
    (hnode : ∀ l r, h₁ (.node l r) = h₂ (.node l r)) (ld : M.Pos → Digest k) (p : t.Leaf)
    (i : (P p.label).MessageIdx) :
    M.rootsOf h₁ ld p i = M.rootsOf h₂ ld p i := by
  funext τ
  simp only [rootsOf, M.nodeDigest_leafDigestsOf_congr_default hdef hnode]

/-- **The built proof reads the oracle only at `node` queries and the default leaf**, the leaf
digests being given. -/
theorem buildProof_congr_default (hdef : ∀ c, h₁ (.leaf defaultSalt c) = h₂ (.leaf defaultSalt c))
    (hnode : ∀ l r, h₁ (.node l r) = h₂ (.node l r)) (σ : FiatShamirSalt kS) (wr : M.RootWriteFn)
    (ld : M.Pos → Digest k) (ops : List (MerkleLeaf kN L)) (ps : List M.Pos) :
    M.buildProof h₁ σ wr ld ops ps = M.buildProof h₂ σ wr ld ops ps := by
  simp only [buildProof, M.nodeDigest_leafDigestsOf_congr_default hdef hnode,
    M.rootsOf_congr_default hdef hnode]

/-- The built chains read the oracle only at `node` queries and the default leaf. -/
theorem buildLeaf_congr_default (hdef : ∀ c, h₁ (.leaf defaultSalt c) = h₂ (.leaf defaultSalt c))
    (hnode : ∀ l r, h₁ (.node l r) = h₂ (.node l r)) (ρ : ChIdx P t → Out k e) (wr : M.RootWriteFn)
    (ld : M.Pos → Digest k) (p : t.Leaf) (r : ℕ) :
    M.buildLeaf h₁ ρ wr ld p r = M.buildLeaf h₂ ρ wr ld p r := by
  have hroots : M.rootsOf h₁ ld = M.rootsOf h₂ ld :=
    funext fun p => funext (M.rootsOf_congr_default hdef hnode ld p)
  have hitem : M.buildItem h₁ ρ wr ld = M.buildItem h₂ ρ wr ld := by
    funext p r
    unfold buildItem
    rw [hroots]
  induction r with
  | zero => rfl
  | succ r ih => rw [buildLeaf, buildLeaf, ih, hitem]

end Build

end

end GordieHowe.SPBCS
namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM
open scoped ENNReal NNReal BigOperators

variable {ι : Type} {k kN kS L e : ℕ} {t : SPTerm ι}

section

variable {Mg : Merges t} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {X : Type}
  (M : SPBCS Mg P X k kN kS L e)

/-! ### Reading the oracle off the leaves -/

section Build

variable (ss : SaltedStatement kS X) (ρ : ChIdx P t → Out k e) (wr : M.RootWriteFn)
  (ld : M.Pos → Digest k) {h₁ h₂ : Query k kN kS L → Out k e}

/-- **A built key reads the oracle only at `node` and `transcript` queries and the default leaf**,
the leaf digests being given. -/
theorem buildKey_congr_default (hdef : ∀ c, h₁ (.leaf defaultSalt c) = h₂ (.leaf defaultSalt c))
    (hnode : ∀ l r, h₁ (.node l r) = h₂ (.node l r)) (htr : ∀ b, h₁ (.transcript b) = h₂ (.transcript b))
    (c : ChIdx P t) :
    M.buildKey h₁ ss ρ wr ld c = M.buildKey h₂ ss ρ wr ld c := by
  have hch : M.buildChains h₁ ρ wr ld = M.buildChains h₂ ρ wr ld :=
    funext fun q => M.buildLeaf_congr_default hdef hnode ρ wr ld q _
  have hfin : M.buildFinals h₁ ss ρ wr ld = M.buildFinals h₂ ss ρ wr ld := by
    unfold buildFinals
    rw [hch]
    exact finalsWith_congr_oracle fun _ _ => htr _
  simp only [buildKey, key, hch, hfin, M.buildLeaf_congr_default hdef hnode, htr]

variable {ss ρ wr ld} in
/-- **The built assignment list reads the oracle only at queries other than `leaf` queries and the
default leaf.** -/
theorem buildAssign_congr_default (hdef : ∀ c, h₁ (.leaf defaultSalt c) = h₂ (.leaf defaultSalt c))
    (hnl : ∀ q : Query k kN kS L, q.leafSalt = none → h₁ q = h₂ q) :
    M.buildAssign h₁ ss ρ wr ld = M.buildAssign h₂ ss ρ wr ld := by
  simp only [buildAssign, M.buildKey_congr_default ss ρ wr ld hdef (fun l r => hnl _ rfl)
    (fun b => hnl _ rfl)]

variable {ss ρ wr ld} in
/-- The built assignment list programs only `xof` inputs at the salt of `ss`. -/
theorem exists_xof_of_mem_buildAssign {h : Query k kN kS L → Out k e}
    {qa : Assignment (Query k kN kS L) (Out k e)} (hqa : qa ∈ M.buildAssign h ss ρ wr ld) :
    ∃ κ, qa.input = .xof κ ss.salt := by
  simp only [buildAssign, List.mem_map] at hqa
  obtain ⟨c, -, rfl⟩ := hqa
  exact ⟨_, rfl⟩

end Build

end

/-! ### The leaf kernel with grinding -/

section Grind

variable {Mg : Merges t} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  {γ : GrindRoles n} {X : Type} {M : SPBCS Mg (withGrindingP P γ) X k kN kS L e}

section Build

variable {h₁ h₂ : Query k kN kS L → Out k e} {ss : SaltedStatement kS X}
  {s : M.Att → Out k e} {ρ : ChIdx (withGrindingP P γ) t → Out k e}
  {wr : (ChIdx (withGrindingP P γ) t → ℕ) → M.RootWriteFn} {ld : M.Pos → Digest k}
  {J : ChIdx (withGrindingP P γ) t → ℕ}

/-- **The assignment list of the attempts reads the oracle only at queries other than `leaf`
queries and the default leaf.** -/
theorem buildAssignAtt_congr_default
    (hdef : ∀ c, h₁ (.leaf defaultSalt c) = h₂ (.leaf defaultSalt c))
    (hnl : ∀ q : Query k kN kS L, q.leafSalt = none → h₁ q = h₂ q) :
    M.buildAssignAtt h₁ ss s ρ wr ld J = M.buildAssignAtt h₂ ss s ρ wr ld J := by
  simp only [buildAssignAtt, M.buildKey_congr_default ss ρ _ ld hdef (fun l r => hnl _ rfl)
    (fun b => hnl _ rfl)]

/-- The assignment list of the attempts programs only `xof` inputs at the salt of `ss`. -/
theorem exists_xof_of_mem_buildAssignAtt {h : Query k kN kS L → Out k e}
    {qa : Assignment (Query k kN kS L) (Out k e)} (hqa : qa ∈ M.buildAssignAtt h ss s ρ wr ld J) :
    ∃ κ, qa.input = .xof κ ss.salt := by
  simp only [buildAssignAtt, List.mem_map] at hqa
  obtain ⟨a, -, rfl⟩ := hqa
  exact ⟨_, rfl⟩

end Build

variable (M) in
/-- **The further coins of the leaf kernel**: the Fiat–Shamir salt, the causal prover's coins and
one stream per attempt of the search. -/
@[ext]
structure LeafMain (R : Type) where
  /-- The Fiat–Shamir salt. -/
  salt : FiatShamirSalt kS
  /-- The causal prover's coins. -/
  iop : R
  /-- The stream of each attempt. -/
  atts : M.Att → Out k e

variable (M) in
/-- The further coins as their three parts. -/
def LeafMain.equivProd (R : Type) :
    M.LeafMain R ≃ FiatShamirSalt kS × R × (M.Att → Out k e) where
  toFun c := (c.salt, c.iop, c.atts)
  invFun p := ⟨p.1, p.2.1, p.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (R : Type) [Fintype R] : Fintype (M.LeafMain R) :=
  Fintype.ofEquiv _ (LeafMain.equivProd M R).symm

instance (R : Type) [Nonempty R] : Nonempty (M.LeafMain R) :=
  ⟨⟨Classical.arbitrary _, Classical.arbitrary _, fun _ => Classical.arbitrary _⟩⟩

variable [∀ j i, Nonempty ((P j).Challenge i)] {E : (j : ι) → (M.comp j).Encoder}
  {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x}
  {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) (B : ℕ)
  (G : Internal.GrindSearch M)
  [∀ j i, Fintype ((M.comp j).MessageWrite i)] {Wit R : Type} [Fintype R] [Nonempty R]
  (honest : Wit → R → CausalProver P t X)

/-- **The merge reply built from fresh attempt streams**: the honest proof of the causal prover
`prv` with the Merkle salts `ν`, built on the oracle `O` from the attempt streams `s` at the
counters the search takes on them, with the digest of each position not opened at the challenges
read from the value `dY` of the position, and each attempt's stream at the `xof` input of its
key. -/
def leafRun (O : Bits (queryBits k kN kS L) → XOut k e) (x : X)
    (prv : CausalProver (withGrindingP P γ) t X) (σ : FiatShamirSalt kS) (s : M.Att → Out k e)
    (ν : M.Pos → MerkleSalt kN) (dY : M.Pos → XOut k e) :
    NARG.SimOutput (Bits (queryBits k kN kS L)) (XOut k e) (M.Response B) :=
  ⟨SPBCS.Internal.encodeTotal M B (M.buildProof (chainOracle O) σ
      (SPBCS.honestWrite' E prv x (attStreams G s) (attCounters G s))
      (SPBCS.mixDigest VE O x prv ν (fun p => (outEquiv k e (dY p)).digest) (attStreams G s)
        (attCounters G s))
      (SPBCS.honestOpened E prv x ν (attStreams G s) (attCounters G s)
        (VE.posC x (M.chOfStreams (attStreams G s))))
      (VE.posC x (M.chOfStreams (attStreams G s)))),
    (M.buildAssignAtt (chainOracle O) ⟨σ, x⟩ s (attStreams G s)
      (SPBCS.honestWrite' E prv x (attStreams G s))
      (SPBCS.mixDigest VE O x prv ν (fun p => (outEquiv k e (dY p)).digest) (attStreams G s)
        (attCounters G s)) (attCounters G s)).map fun qa =>
        ⟨Query.toBits qa.input, (outEquiv k e).symm qa.output⟩⟩

/-- **The leaf kernel of the spBCS compiler with grinding** (module docstring): the reply
`leafRun` at the proof query's statement and the causal prover `honest` with grinding at the
proof query's witness; the hidden positions are those not opened at the challenges of the taken
streams; the leaf input of a position with a salt is the `leaf` query of that salt and the
position's honest column. -/
def leafKernel :
    ROM.NIZK.LeafKernel (Bits (queryBits k kN kS L)) (XOut k e) X Wit (M.Response B)
      (M.LeafMain R) M.Pos (MerkleSalt kN) where
  run req O m ν dY :=
    leafRun VE B G O req.stmt ((honest req.wit m.iop).withGrinding γ) m.salt m.atts ν dY
  hidden req m p := decide (p ∉ VE.posC req.stmt (M.chOfStreams (attStreams G m.atts)))
  point req m p a := Query.toBits (.leaf a ((E p.leaf.label).cols p.pos.msg
    (M.honestMsg ((honest req.wit m.iop).withGrinding γ) req.stmt
      (M.chOfStreams (attStreams G m.atts)) (attCounters G m.atts) p.leaf p.pos.msg)
    p.pos.tree p.pos.leaf))

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] [Fintype R] [Nonempty R] in
/-- **The laws of the merge leaf kernel**, for the Merkle salt slot and the default leaf's
salt. -/
theorem leafKernel_laws :
    (leafKernel VE B G honest).Laws leafSaltOfBits {defaultSalt} where
  point_salt req m p a := by
    simp only [leafKernel, leafSaltOfBits_toBits]
    rfl
  run_digests req O m ν d d' h := by
    simp only [leafKernel, leafRun]
    have : SPBCS.mixDigest VE O req.stmt ((honest req.wit m.iop).withGrinding γ) ν
        (fun p => (outEquiv k e (d p)).digest) (attStreams G m.atts) (attCounters G m.atts) =
        SPBCS.mixDigest VE O req.stmt ((honest req.wit m.iop).withGrinding γ) ν
          (fun p => (outEquiv k e (d' p)).digest) (attStreams G m.atts) (attCounters G m.atts) := by
      funext p
      simp only [SPBCS.mixDigest]
      split_ifs with hp
      · rfl
      · rw [h p (by simp [leafKernel, hp])]
    rw [this]
  run_salts req O m ν ν' d h := by
    have hν : ∀ p ∈ VE.posC req.stmt (M.chOfStreams (attStreams G m.atts)), ν p = ν' p :=
      fun p hp => h p (by simp [leafKernel, hp])
    simp only [leafKernel, leafRun]
    have hmix : SPBCS.mixDigest VE O req.stmt ((honest req.wit m.iop).withGrinding γ) ν
        (fun p => (outEquiv k e (d p)).digest) (attStreams G m.atts) (attCounters G m.atts) =
        SPBCS.mixDigest VE O req.stmt ((honest req.wit m.iop).withGrinding γ) ν'
          (fun p => (outEquiv k e (d p)).digest) (attStreams G m.atts) (attCounters G m.atts) := by
      funext p
      simp only [SPBCS.mixDigest, SPBCS.honestDigest]
      split_ifs with hp
      · rw [hν p hp]
      · rfl
    have hop : SPBCS.honestOpened E ((honest req.wit m.iop).withGrinding γ) req.stmt ν
        (attStreams G m.atts) (attCounters G m.atts)
        (VE.posC req.stmt (M.chOfStreams (attStreams G m.atts))) =
        SPBCS.honestOpened E ((honest req.wit m.iop).withGrinding γ) req.stmt ν'
          (attStreams G m.atts) (attCounters G m.atts)
          (VE.posC req.stmt (M.chOfStreams (attStreams G m.atts))) :=
      List.map_congr_left fun p hp => by rw [hν p hp]
    rw [hmix, hop]
  run_oracle req O O' m ν d h := by
    have hq : ∀ q : Query k kN kS L, (q.leafSalt = none ∨
        (∃ a ∈ ({defaultSalt} : Finset (MerkleSalt kN)), q.leafSalt = some a) ∨
        ∃ p, (leafKernel VE B G honest).hidden req m p = false ∧ q.leafSalt = some (ν p)) →
        chainOracle O q = chainOracle O' q := fun q hq' => by
      simp only [chainOracle]
      rw [h _ (by simpa only [leafSaltOfBits_toBits] using hq')]
    have hnl : ∀ q : Query k kN kS L, q.leafSalt = none → chainOracle O q = chainOracle O' q :=
      fun q hq' => hq q (Or.inl hq')
    have hdef : ∀ c, chainOracle O (.leaf defaultSalt c) = chainOracle O' (.leaf defaultSalt c) :=
      fun c => hq _ (Or.inr (Or.inl ⟨defaultSalt, Finset.mem_singleton_self _, rfl⟩))
    have hnode : ∀ l r, chainOracle O (.node l r) = chainOracle O' (.node l r) := fun l r =>
      hnl _ rfl
    have hmix : SPBCS.mixDigest VE O req.stmt ((honest req.wit m.iop).withGrinding γ) ν
        (fun p => (outEquiv k e (d p)).digest) (attStreams G m.atts) (attCounters G m.atts) =
        SPBCS.mixDigest VE O' req.stmt ((honest req.wit m.iop).withGrinding γ) ν
          (fun p => (outEquiv k e (d p)).digest) (attStreams G m.atts) (attCounters G m.atts) := by
      funext p
      simp only [SPBCS.mixDigest, SPBCS.honestDigest, MerkleTree.leafDigest]
      split_ifs with hp
      · rw [hq _ (Or.inr (Or.inr ⟨p, by simp [leafKernel, hp], rfl⟩))]
      · rfl
    simp only [leafKernel, leafRun]
    rw [hmix, M.buildProof_congr_default hdef hnode, buildAssignAtt_congr_default hdef hnl]
  assignment_salt req O m ν d a ha := by
    simp only [leafKernel, leafRun, List.mem_map] at ha
    obtain ⟨qa, hqa, rfl⟩ := ha
    obtain ⟨κ, hκ⟩ := exists_xof_of_mem_buildAssignAtt hqa
    rw [leafSaltOfBits_toBits, hκ]
    rfl

/-! ### Step 1: the honest prover against the honest-digest kernel -/

variable (M) in
/-- **The coins of the lazily sampled honest reply after the Fiat–Shamir salt**: the causal
prover's coins, a stream per attempt, a Merkle salt per position and a value per position (unused
by the honest-digest kernel). -/
@[ext]
structure LazyCoins (R : Type) where
  /-- The causal prover's coins. -/
  iop : R
  /-- The stream of each attempt. -/
  atts : M.Att → Out k e
  /-- The Merkle salt of each position. -/
  merkleSalts : M.Pos → MerkleSalt kN
  /-- The value of each position. -/
  digests : M.Pos → XOut k e

variable (M) in
/-- The lazy coins as their four parts. -/
def LazyCoins.equivProd (R : Type) : M.LazyCoins R ≃
    R × (M.Att → Out k e) × (M.Pos → MerkleSalt kN) × (M.Pos → XOut k e) where
  toFun c := (c.iop, c.atts, c.merkleSalts, c.digests)
  invFun p := ⟨p.1, p.2.1, p.2.2.1, p.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (R : Type) [Fintype R] : Fintype (M.LazyCoins R) :=
  Fintype.ofEquiv _ (LazyCoins.equivProd M R).symm

instance (R : Type) [Nonempty R] : Nonempty (M.LazyCoins R) :=
  ⟨⟨Classical.arbitrary _, fun _ => Classical.arbitrary _, fun _ => Classical.arbitrary _,
    fun _ => Classical.arbitrary _⟩⟩

variable (M) in
/-- The salted lazy coins as the leaf kernel's coins. -/
def lazyEquiv (R : Type) : SaltedCoins (FiatShamirSalt kS) (M.LazyCoins R) ≃
    ROM.NIZK.LeafCoins (M.LeafMain R) M.Pos (MerkleSalt kN) (XOut k e) where
  toFun c := ⟨⟨c.salt, c.coins.iop, c.coins.atts⟩, c.coins.merkleSalts, c.coins.digests⟩
  invFun c := ⟨c.main.salt, ⟨c.main.iop, c.main.atts, c.salts, c.digests⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] [Fintype R] [Nonempty R] in
/-- The value of a position at its honest leaf is the honest digest, so the mixed digests of the
honest-digest kernel are the honest digests. -/
theorem mixDigest_honestLeaf (O : Bits (queryBits k kN kS L) → XOut k e) (x : X)
    (prv : CausalProver (withGrindingP P γ) t X) (ν : M.Pos → MerkleSalt kN)
    (ρ : ChIdx (withGrindingP P γ) t → Out k e) (J : ChIdx (withGrindingP P γ) t → ℕ) :
    mixDigest VE O x prv ν (fun p => (outEquiv k e (O (Query.toBits (.leaf (ν p)
      ((E p.leaf.label).cols p.pos.msg (M.honestMsg prv x (M.chOfStreams ρ) J p.leaf p.pos.msg)
        p.pos.tree p.pos.leaf))))).digest) ρ J =
      honestDigest E prv x ν (chainOracle O) ρ J := by
  funext p
  simp only [mixDigest]
  split_ifs <;> rfl

/-- **The lazily sampled merge reply** as a kernel on salted coins: the honest-digest kernel of
`leafKernel` through `lazyEquiv`. -/
def lazyKernel :
    ROM.NIZK.Kernel (Bits (queryBits k kN kS L)) (XOut k e) X Wit (M.Response B)
      (SaltedCoins (FiatShamirSalt kS) (M.LazyCoins R)) :=
  fun req O c => (leafKernel VE B G honest).kL req O (M.lazyEquiv R c)

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
open Classical in
/-- **The lazily sampled merge reply is local in its salt**, with the honest prover with
grinding. -/
theorem saltedLocal_lazy :
    SaltedLocal M.saltOfBits
      (M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs).liftReq
      (PMF.uniformOfFintype _) (lazyKernel VE B G honest).toSimulator where
  prove_congr H H' r _ c hH := by
    simp only [NARG.ProverFn.liftReq, niProverZKM]
    rw [prove_eq_honestProof, prove_eq_honestProof,
      honestProof_congr_salt G E ((honest r.wit c.coins.iop).withGrinding γ) r.stmt
        c.coins.merkleSalts c.salt (Qs r.stmt) fun q hq => by
        simp only [chainOracle]
        rw [hH _ (by rw [M.saltOfBits_toBits]; exact hq)]]
    rfl
  run_congr H H' r s hH := by
    have hh : ∀ q, M.querySalt q = none ∨ M.querySalt q = some s.salt →
        chainOracle H q = chainOracle H' q := fun q hq => by
      simp only [chainOracle]
      rw [hH _ (by rw [M.saltOfBits_toBits]; exact hq)]
    have hleaf : ∀ a b, chainOracle H (.leaf a b) = chainOracle H' (.leaf a b) := fun a b =>
      hh _ (Or.inl rfl)
    have hnode : ∀ l r, chainOracle H (.node l r) = chainOracle H' (.node l r) := fun l r =>
      hh _ (Or.inl rfl)
    have hleafB : ∀ a b, H (Query.toBits (.leaf a b)) = H' (Query.toBits (.leaf a b)) :=
      fun a b => hH _ (Or.inl (by rw [M.saltOfBits_toBits]; rfl))
    simp only [ROM.NIZK.Kernel.toSimulator, lazyKernel, ROM.NIZK.LeafKernel.kL, leafKernel,
      leafRun, lazyEquiv, Equiv.coe_fn_mk, hleafB]
    have hmix : ∀ d : M.Pos → Digest k, SPBCS.mixDigest VE H r.stmt
        ((honest r.wit s.coins.iop).withGrinding γ) s.coins.merkleSalts d
        (attStreams G s.coins.atts) (attCounters G s.coins.atts) =
        SPBCS.mixDigest VE H' r.stmt ((honest r.wit s.coins.iop).withGrinding γ)
          s.coins.merkleSalts d (attStreams G s.coins.atts) (attCounters G s.coins.atts) :=
      fun d => by
        funext p
        simp only [SPBCS.mixDigest, SPBCS.honestDigest, MerkleTree.leafDigest, hleaf]
    rw [hmix, M.buildProof_congr hleaf hnode]
    congr 2
    simp only [buildAssignAtt]
    congr 1
    funext a
    rw [M.buildKey_congr _ _ _ _ hleaf hnode (fun b hb => hh _ (Or.inr hb))]
  run_salt H r s a ha := by
    simp only [ROM.NIZK.Kernel.toSimulator, lazyKernel, ROM.NIZK.LeafKernel.kL, leafKernel,
      leafRun, List.mem_map] at ha
    obtain ⟨qa, hqa, rfl⟩ := ha
    obtain ⟨κ, hκ⟩ := exists_xof_of_mem_buildAssignAtt hqa
    rw [M.saltOfBits_toBits, hκ]
    rfl
  coins_eq := rfl

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The simulated slice law of the lazily sampled merge reply is `innerL`.** -/
theorem simSliceAt_lazy (σ : FiatShamirSalt kS) (H : Bits (queryBits k kN kS L) → XOut k e)
    (x : X) (w : Wit) :
    ROM.NIZK.simSliceAt M.saltOfBits (lazyKernel VE B G honest).toSimulator σ H ⟨x, w⟩ =
      innerL VE G B H x (fun r => (honest w r).withGrinding γ) σ := by
  let eq : FreshSlice (Bits (queryBits k kN kS L)) (XOut k e) (M.LazyCoins R) ≃
      (M.ProverCoins R × M.AttDraw) × (M.Pos → XOut k e) :=
    { toFun := fun a => ((⟨a.coins.iop, a.coins.merkleSalts⟩, ⟨a.slice, a.coins.atts⟩),
        a.coins.digests)
      invFun := fun b => ⟨⟨b.1.1.iop, b.1.2.atts, b.1.1.merkleSalts, b.2⟩, b.1.2.slice⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [ROM.NIZK.simSliceAt, ← PMF.map_uniformOfFintype_equiv eq.symm, PMF.map_comp, innerL]
  conv_rhs => rw [← PMF.map_fst_uniformOfFintype (α := M.ProverCoins R × M.AttDraw)
    (β := M.Pos → XOut k e), PMF.map_comp]
  congr 1
  funext b
  simp only [Function.comp_apply, eq, Equiv.coe_fn_symm_mk, ROM.NIZK.Kernel.toSimulator,
    lazyKernel, ROM.NIZK.LeafKernel.kL, leafKernel, leafRun, lazyEquiv,
    Equiv.coe_fn_mk, lazyOutA, outBA]
  rw [mixDigest_honestLeaf VE]
  have hd : SPBCS.honestDigest E ((honest w b.1.1.iop).withGrinding γ) x b.1.1.merkleSalts
      (chainOracle (replaceSlice M.saltOfBits σ H b.1.2.slice)) (attStreams G b.1.2.atts)
        (attCounters G b.1.2.atts) =
      SPBCS.honestDigest E ((honest w b.1.1.iop).withGrinding γ) x b.1.1.merkleSalts
        (chainOracle H) (attStreams G b.1.2.atts) (attCounters G b.1.2.atts) := by
    funext p
    simp only [SPBCS.honestDigest]
    exact leafDigest_replaceSlice H σ b.1.2.slice _
  rw [hd]

open Classical in
/-- **The honest prover against the lazily sampled merge reply**: at every salt the real slice
law (`innerR`) and the lazily sampled one (`innerL`) are within `keyCollisionBound`. -/
theorem sliceCloseAt_lazy (hc : ColsIgnoreNonce E) {rel : Set (X × Wit)} :
    ROM.NIZK.SliceCloseAt M.saltOfBits (ROM.NIZK.liftRel fun x w => (x, w) ∈ rel)
      (M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs).liftReq
      (lazyKernel VE B G honest).toSimulator
      fun _ => M.keyCollisionBound.toReal where
  close σ H r _ _ := by
    rw [simSliceAt_lazy VE B G honest σ H r.stmt r.wit]
    exact tvDist_innerR_innerL_le VE G B H r.stmt (fun c => (honest r.wit c).withGrinding γ) hc σ
  nonneg _ := ENNReal.toReal_nonneg
  congr _ _ _ := rfl

/-! ### Step 3: the uniform-digest kernel against the simulator -/

section Observation

variable {Pub : Type} (pub : X → Pub)
  {Sim : CausalJointSimulator MV₀ Pub} (T : M.Preimages) {rel : Set (X × Wit)} {δ : ℝ≥0}

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] [Fintype R] [Nonempty R] in
open Classical in
/-- **The reply of the uniform-digest kernel is the reply of `innerDF` on the oracle itself.** -/
theorem kernelReply_kD {x : X} {w : Wit} (hw : (x, w) ∈ rel)
    (O : Bits (queryBits k kN kS L) → XOut k e)
    (c : ROM.NIZK.LeafCoins (M.LeafMain R) M.Pos (MerkleSalt kN) (XOut k e)) :
    ROM.NIZK.kernelReply (fun x w => (x, w) ∈ rel) (leafKernel VE B G honest).kD c ⟨x, w⟩ O =
      mixOutA VE G B O x c.main.salt ((honest w c.main.iop).withGrinding γ) ⟨O, c.main.atts⟩
        (fun p => (c.salts p, (outEquiv k e (c.digests p)).digest)) := by
  simp only [ROM.NIZK.kernelReply, hw, ↓reduceIte, ROM.NIZK.LeafKernel.kD, leafKernel, leafRun,
    mixOutA, outBA, replaceSlice_self]

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
open Classical in
/-- **The reply of the simulator is the simulated reply on the oracle itself.** -/
theorem kernelReply_grind {x : X} {w : Wit} (hw : (x, w) ∈ rel)
    (O : Bits (queryBits k kN kS L) → XOut k e)
    (c : SaltedCoins (FiatShamirSalt kS) (GrindSimCoins G T Sim)) :
    ROM.NIZK.kernelReply (fun x w => (x, w) ∈ rel)
        ((niGrindSimulator VE.toViewRead B G pub Sim T).toKernel (Wit := Wit)) c ⟨x, w⟩ O =
      simOutG B G VE T O x c.salt (Sim.sim (pub x) c.coins.sim) c.coins.draw O := by
  simp only [ROM.NIZK.kernelReply, hw, ↓reduceIte, NARG.SimulatorFn.toKernel, simOutG,
    replaceSlice_self]
  rfl

open Classical in
/-- **The uniform-digest kernel against the simulator**: at a valid proof query and any oracle,
their reply laws are within `overrun + δ` (`tvDist_innerDF_innerSF_le` on the oracle itself). -/
theorem tvDist_kD_grind_le (hvzk : CausalHVZK MV₀ rel honest pub Sim δ)
    (req : ProofQuery X Wit) (O : Bits (queryBits k kN kS L) → XOut k e)
    (hr : (req.stmt, req.wit) ∈ rel) :
    PMF.tvDist ((PMF.uniformOfFintype (ROM.NIZK.LeafCoins (M.LeafMain R) M.Pos (MerkleSalt kN)
        (XOut k e))).map fun c =>
          ROM.NIZK.kernelReply (fun x w => (x, w) ∈ rel) (leafKernel VE B G honest).kD c req O)
      ((PMF.uniformOfFintype (SaltedCoins (FiatShamirSalt kS) (GrindSimCoins G T Sim))).map
        fun c => ROM.NIZK.kernelReply (fun x w => (x, w) ∈ rel)
          ((niGrindSimulator VE.toViewRead B G pub Sim T).toKernel (Wit := Wit)) c req O) ≤
      M.overrun.toReal + δ := by
  obtain ⟨x, w⟩ := req
  let e₁ : ROM.NIZK.LeafCoins (M.LeafMain R) M.Pos (MerkleSalt kN) (XOut k e) ≃
      (FiatShamirSalt kS × (M.Pos → MerkleSalt kN) × (M.Pos → XOut k e)) ×
        (R × (M.Att → Out k e)) :=
    { toFun := fun c => ((c.main.salt, c.salts, c.digests), (c.main.iop, c.main.atts))
      invFun := fun b => ⟨⟨b.1.1, b.2.1, b.2.2⟩, b.1.2.1, b.1.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e₂ : (FiatShamirSalt kS × (M.Pos → MerkleSalt kN) × (M.Pos → Digest k)) ×
        (R × (M.Att → Out k e)) ≃ FiatShamirSalt kS × (R × M.AttLeaves) :=
    { toFun := fun b => (b.1.1, (b.2.1, (b.2.2, fun p => (b.1.2.1 p, b.1.2.2 p))))
      invFun := fun a => ((a.1, (fun p => (a.2.2.2 p).1), fun p => (a.2.2.2 p).2),
        (a.2.1, a.2.2.1))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let φ : ROM.NIZK.LeafCoins (M.LeafMain R) M.Pos (MerkleSalt kN) (XOut k e) →
      FiatShamirSalt kS × (R × M.AttLeaves) := fun c =>
    (c.main.salt, (c.main.iop, (c.main.atts, fun p => (c.salts p,
      (outEquiv k e (c.digests p)).digest))))
  have hφ : (PMF.uniformOfFintype (ROM.NIZK.LeafCoins (M.LeafMain R) M.Pos (MerkleSalt kN)
      (XOut k e))).map φ = PMF.uniformOfFintype (FiatShamirSalt kS × (R × M.AttLeaves)) := by
    rw [← PMF.map_uniformOfFintype_equiv e₁.symm, PMF.map_comp]
    have hc : φ ∘ e₁.symm = e₂ ∘ fun p => ((p.1.1, p.1.2.1, fun q => (outEquiv k e
        (p.1.2.2 q)).digest), p.2) := rfl
    rw [hc, ← PMF.map_comp, map_fst_uniform_eq (SPBCS.map_digests_uniform M),
      PMF.map_uniformOfFintype_equiv]
  have hL : (PMF.uniformOfFintype (ROM.NIZK.LeafCoins (M.LeafMain R) M.Pos (MerkleSalt kN)
        (XOut k e))).map (fun c => ROM.NIZK.kernelReply (fun x w => (x, w) ∈ rel)
          (leafKernel VE B G honest).kD c ⟨x, w⟩ O) =
      (PMF.uniformOfFintype (FiatShamirSalt kS)).bind fun σ =>
        innerDF B G VE O x (fun r => (honest w r).withGrinding γ) σ O := by
    simp_rw [kernelReply_kD VE B G honest hr O]
    simp only [innerDF]
    rw [uniform_bind_map_eq, ← hφ, PMF.map_comp]
    rfl
  have hR : (PMF.uniformOfFintype (SaltedCoins (FiatShamirSalt kS) (GrindSimCoins G T Sim))).map
        (fun c => ROM.NIZK.kernelReply (fun x w => (x, w) ∈ rel)
          ((niGrindSimulator VE.toViewRead B G pub Sim T).toKernel (Wit := Wit)) c ⟨x, w⟩ O) =
      (PMF.uniformOfFintype (FiatShamirSalt kS)).bind fun σ =>
        innerSF B G VE pub Sim T O x σ O := by
    simp_rw [kernelReply_grind VE B G pub T hr O]
    let e₃ : SaltedCoins (FiatShamirSalt kS) (GrindSimCoins G T Sim) ≃
        FiatShamirSalt kS × (Sim.Coins × GrindDraw G T) :=
      { toFun := fun c => (c.salt, (c.coins.sim, c.coins.draw))
        invFun := fun b => ⟨b.1, ⟨b.2.1, b.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← PMF.map_uniformOfFintype_equiv e₃.symm, PMF.map_comp]
    simp only [innerSF, CausalJointSimulator.law, PMF.bind_map, Function.comp_def,
      uniform_bind_map_eq]
    rfl
  rw [hL, hR]
  refine (PMF.tvDist_uniformOfFintype_bind_le _ _).trans ?_
  exact (Finset.expect_le_expect fun σ _ =>
    tvDist_innerDF_innerSF_le B G VE honest pub Sim T O x w hvzk hr σ O).trans_eq
      (Finset.expect_const Finset.univ_nonempty _)

end Observation

/-! ### The theorem -/

variable {Pub : Type} (pub : X → Pub)
  {Sim : CausalJointSimulator MV₀ Pub} (T : M.Preimages) {rel : Set (X × Wit)} {δ : ℝ≥0}

open Classical in
/-- **Query-counted zero knowledge of the spBCS compiler in the classical random-oracle
model** (module docstring; Unruh 2017 Definition 6, p. 14, with classical adversaries all of whose
queries are counted): where the encoders' columns ignore the nonce (`hc`), at honest-verifier zero
knowledge of the base composite in the form of CY24 Definition 23.1.8 (`hvzk`) on its views `MV₀`,
the compiled views the views with grinding, every classical adversary with a budget of `t` queries
whose output does not read the final oracle distinguishes the prover `niProverZKM` with grinding
from the simulator `niGrindSimulator` with `Q` proof queries answered with advantage at most
`zkErrorROMQuery δ t Q`. -/
theorem zeroKnowledgeROMQuery (hc : ColsIgnoreNonce E)
    (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    ROM.NIZK.ZeroKnowledgeQueryBounded (fun x w => (x, w) ∈ rel)
      (M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs)
        (PMF.uniformOfFintype _)
      (niGrindSimulator VE.toViewRead B G pub Sim T) (M.zkErrorROMQuery δ) := by
  have h1 := ROM.NIZK.zeroKnowledge_of_sliceCloseAt (saltedLocal_lazy VE B G honest)
    (sliceCloseAt_lazy VE B G honest hc (rel := rel))
  have hε₃ : (0 : ℝ) ≤ M.overrun.toReal + δ := add_nonneg ENNReal.toReal_nonneg δ.2
  refine (ROM.NIZK.zeroKnowledgeQueryBounded_of_leafKernel (leafKernel_laws VE B G honest)
    (M.lazyEquiv R) (fun _ _ _ => rfl) h1 hε₃
    fun req O hr => tvDist_kD_grind_le VE B G honest pub T hvzk req O hr).mono fun tq Q => ?_
  have hsalt : (Fintype.card (FiatShamirSalt kS) : ℝ) = 2 ^ (8 * kS) := by
    rw [show Fintype.card (FiatShamirSalt kS) = 2 ^ (8 * kS) from Out.card_digest]
    push_cast
    ring
  have hN : (Fintype.card (MerkleSalt kN) : ℝ) = 2 ^ (8 * kN) := by
    rw [show Fintype.card (MerkleSalt kN) = 2 ^ (8 * kN) from Out.card_digest]
    push_cast
    ring
  have hE : 𝔼 _H : Bits (queryBits k kN kS L) → XOut k e, M.keyCollisionBound.toReal =
      M.keyCollisionBound.toReal :=
    Finset.expect_const Finset.univ_nonempty _
  rw [hsalt, hN, hE, Finset.card_singleton, SPBCS.zkErrorROMQuery]
  apply le_of_eq
  push_cast
  ring

open Classical in
/-- **Query-counted zero knowledge of the spBCS compiler in the classical random-oracle model
over query-bounded adversaries** (`GordieHowe.ROM.ZeroKnowledge`, Unruh 2017
Definition 6, p. 14, with classical adversaries all of whose queries are counted), from
`zeroKnowledgeROMQuery`. -/
theorem zeroKnowledgeROMQuery_games (hc : ColsIgnoreNonce E)
    (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    GordieHowe.ROM.ZeroKnowledge (fun x w => (x, w) ∈ rel)
      (M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs) (PMF.uniformOfFintype _)
      (niGrindSimulator VE.toViewRead B G pub Sim T) (M.zkErrorROMQuery δ) :=
  ROM.QueryBoundedAdversary.zeroKnowledge_of_queryBounded
    (zeroKnowledgeROMQuery VE B G honest pub T hc hvzk)

end Grind

/-- **The query-counted zero-knowledge error of a grinding in the ROM**: `zkErrorROMQuery` of its compiled model `S.model`. -/
noncomputable abbrev Grinding.zkErrorROMQuery {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
    [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
    {t : SPTerm ι} {Mg : Merges t} {X : Type} {M : SPBCS Mg P X k kN kS L e} {ρ : GrindRoles n}
    (S : M.Grinding ρ) (δ : ℝ≥0) (tq Q : ℕ) : ℝ :=
  S.model.zkErrorROMQuery δ tq Q

end GordieHowe.SPBCS
