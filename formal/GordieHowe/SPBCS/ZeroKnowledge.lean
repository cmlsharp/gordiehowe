-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.Salt
public import GordieHowe.SPBCS.Complete
public import GordieHowe.Model.QROM.SaltedZKProofQuery
public import Mathlib.Data.Set.Finite.List
public import GordieHowe.Foundations.ToMathlib.ListLength
public import GordieHowe.Model.QROM.QueryBits
public import GordieHowe.SPBCS.Merkle.LeafHidingAdaptive
public import GordieHowe.SPBCS.Extraction.LazySampling
public import GordieHowe.Model.QROM.SaltedZK
public import GordieHowe.Model.IOP.HVZK
public import GordieHowe.SPBCS.Sampler.Preimage
public import GordieHowe.SPBCS.Merkle.TreeProg
public import GordieHowe.Model.IOP.CausalHVZK
public import GordieHowe.SPBCS.Attempts
public import GordieHowe.SPBCS.KeyCollision
public import GordieHowe.SPBCS.Sampler.GrindPreimage
public import GordieHowe.Model.IOP.CausalGrind

@[expose] public section

/-!
# Zero knowledge of the spBCS compiler

Everlasting zero knowledge of the compiler on a series–parallel term with merges
(`GordieHowe/SPBCS/Basic.lean`, paper `thm:bcs-zk`) in the quantum random-oracle model, from
honest-verifier zero knowledge of the composite's observation (`GordieHowe.IOP.CausalHVZK`, CY24
Definition 23.1.8). The argument uses the built chains, proofs and leaf hiding (below), with the chain inputs with
merges:

* the slice of the salt `σ` (`saltOfBits`): the `transcript` inputs whose content carries `σ`,
  and the `xof` inputs of `σ`. Every query of the honest prover and every point the simulator
  reads lies in it or is salt-free;
* the built chains (`buildChains`) read no key; the final digests of the built chains are the
  solution of their equation (`buildFinals`, `GordieHowe.SPBCS.finalsWith`), and a challenge's key is
  the digest of its chain input on the built chains and final digests (`buildKey`);
* the honest proof (`honestProof`) is the built proof at the honest streams `honestStreams`,
  the solution of `ρ c = h (xof (key of c at ρ) σ)`: a key reads only the streams of earlier
  challenges in global round order (`buildKey_honest_congr`), so iterating the equation once per
  round reaches its only solution (`honestStreams_eq`, `eq_honestStreams`);
* lazy sampling: the final digests are answers of the slice at encodings of well-formed final
  contents, a set fixed in advance that contains no chain input of a challenge (a chain input is a
  round content), so given the slice there the keys are digests of the slice at distinct further
  inputs, and two keys collide with probability at most `keyCollision (t.size n) k`
  (`prob_lazyKey_not_injective_le`);
* the simulator (`niGrindSimulator`) runs a joint simulator of the base composite's observation,
  draws one stream per attempt of the search and each challenge's rest by preimage, builds every
  leaf's chain, reads the final digests and the keys from the oracle and programs each attempt's
  stream at the `xof` input of its key and the salt.

The bound per proof query is the compiler's `oneProofBound δ`: `keyCollisionBound + overrun + δ +
|Pos| · leafMax`; the error of the game is the compiler's `zkError δ`.
-/

/-!
## Zero knowledge: the pieces that do not read the chain inputs

The pieces of everlasting zero knowledge in the quantum random-oracle model that do not read the
chain inputs, from
honest-verifier zero knowledge of the composite's observation in the form of CY24 Definition
23.1.8, over the challenges of all leaves: bounded proofs, the view laws, the chains and proofs
built from streams (`buildLeaf`, `buildProof`), the honest digests (`honestDigest`), the stream
and leaf draws, and the one-proof bound. The theorem is `everlastingZeroKnowledge` (below). The argument:

* the challenges are ordered by their global round (`chOrder`: round `r` of leaf `p` is global
  round `p.off + r`); a challenge's chain input reads only the streams of earlier challenges in
  this order, since every leaf in its causal past is earlier in term order
  (`buildLeaf_honest_congr`), so lazy sampling applies (`tvDist_lazy_le`);
* distinct challenges have distinct chain inputs (`GordieHowe.SPBCS.lazyInput_injective`: the contents differ in the
  leaf or in the number of own items), so the keys collide with probability at most
  `keyCollision (t.size n) k`;
* the simulator (`GordieHowe.SPBCS.niGrindSimulator`) runs a joint simulator of the base
  composite's observation, draws one stream per attempt of the search, builds every leaf's chain
  and programs each attempt's stream at the `xof` input of the key of its chain input and the
  salt.

The bound per proof query is `keyCollisionBound + overrun + δ + |Pos| · leafMax`, and the
game's bound `zkError` adds the two O2H steps and the salt collisions.
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM
open scoped ENNReal NNReal BigOperators

variable {k kN kS L e : ℕ}

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t}
  {X : Type} (M : SPBCS Mg P X k kN kS L e)

/-! ### Finiteness of trees and positions -/

instance : Fintype M.Tree := Fintype.ofEquiv _ (Tree.equivSigma M).symm

instance : Fintype M.Pos := Fintype.ofEquiv _ (Pos.equivSigma M).symm

/-! ### Bounded proofs -/

/-- A proof has at most `B` opened leaves and at most `pathCap B` path digests per tree
(`MerkleFormat.pathCap`: `B` for multiproofs, `B · ⌊log₂ 2B⌋` for authentication paths). -/
structure Bounded (B : ℕ) (π : M.NIProof) : Prop where
  leaves_le : π.leaves.length ≤ B
  paths_le : ∀ τ, (π.paths τ).length ≤ M.opening.pathCap B

/-- The proofs with at most `B` opened leaves and at most `pathCap B` path digests per tree: a
finite type. -/
def BProof (B : ℕ) : Type :=
  {π : M.NIProof // M.Bounded B π}

/-- **A bounded proof is its salt, its writes, its opened leaves and its path digests per tree**,
each list of bounded length (`Bounded` bounds exactly these lengths). -/
def BProof.equivProd (B : ℕ) :
    M.BProof B ≃ FiatShamirSalt kS × M.Writes × {l : List (MerkleLeaf kN L) // l.length ≤ B} ×
      ((τ : M.Tree) → {l : List (Digest k) // l.length ≤ M.opening.pathCap B}) where
  toFun π := (π.1.salt, π.1.writes, ⟨π.1.leaves, π.2.leaves_le⟩,
    fun τ => ⟨π.1.paths τ, π.2.paths_le τ⟩)
  invFun x := ⟨⟨x.1, x.2.1, x.2.2.1.1, fun τ => (x.2.2.2 τ).1⟩,
    ⟨x.2.2.1.2, fun τ => (x.2.2.2 τ).2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bounded proofs are a finite type (`BProof.equivProd`), with compiled code. -/
instance (B : ℕ) [∀ j i, Fintype ((M.comp j).MessageWrite i)] : Fintype (M.BProof B) :=
  letI : Fintype {l : List (MerkleLeaf kN L) // l.length ≤ B} := List.fintypeLengthLe _ _
  letI : Fintype {l : List (Digest k) // l.length ≤ M.opening.pathCap B} :=
    List.fintypeLengthLe _ _
  Fintype.ofEquiv _ (BProof.equivProd M B).symm

/-- **Bounded proofs have decidable equality** (`BProof.equivProd`, the writes' decidable
equality `ComponentModel.instDecEqMessageWrite`), with compiled code. -/
instance (B : ℕ) : DecidableEq (M.BProof B) :=
  letI : DecidableEq (FiatShamirSalt kS) := inferInstance
  letI : DecidableEq M.Writes := inferInstance
  letI : DecidableEq {l : List (MerkleLeaf kN L) // l.length ≤ B} := inferInstance
  letI : DecidableEq (M.Tree → {l : List (Digest k) // l.length ≤ M.opening.pathCap B}) :=
    inferInstance
  (BProof.equivProd M B).decidableEq

/-- **A response in the proof-query register of the zero-knowledge games**: a proof in the format
`B`, or none (a simulator that fails). The prover's proofs are in the format by its format bounds
(`FormatBounds`), the simulator's by those of its views. -/
abbrev Response (B : ℕ) : Type := Option (M.BProof B)

namespace Internal

end Internal

/-! ### The view laws -/

/-- A write function of the roots: the write of each prover round of each leaf as a function of
the roots of its trees. -/
abbrev RootWriteFn : Type := (p : t.Leaf) → (i : (P p.label).MessageIdx) →
  (Fin ((M.comp p.label).nTrees i) → Digest k) → (M.comp p.label).MessageWrite i

variable {M} in
/-- **The verifier's view of the composite determines every write and every opened column**
(with the observation the composite view `CausalView` of the
message views `MV`, the observation of `CausalHVZK`): read-off functions agreeing with the
transcript's writes and opened columns. Correspondence obligations of the instance. -/
structure Reveal (E : (j : ι) → (M.comp j).Encoder) {V : X → FullTr P t → Bool}
    (Qs : ∀ x, M.IOPQueries V x) (MV : CausalViews P t) where
  /-- The writes read off a view, as functions of the roots. -/
  writesOf : X → Chs P t → CausalView MV → Option M.RootWriteFn
  /-- The column bytes of a position read off a view. -/
  colOf : X → Chs P t → CausalView MV → M.Pos → Bytes L
  writesOf_obs : ∀ x ρ (tr : FullTr P t),
    writesOf x ρ (MV.view tr) = some fun p i rts => (E p.label).write i (tr p i.1) rts
  colOf_obs : ∀ x chs ρ (tr : FullTr P t), tr.challenges = ρ → ∀ q ∈ (Qs x).pos chs ρ,
    colOf x ρ (MV.view tr) q = (E q.leaf.label).cols q.pos.msg (tr q.leaf q.pos.msg.1) q.pos.tree
      q.pos.leaf

variable {M} in
/-- **The view laws**: the observation, and the opened positions as a function of the challenges on
chains with a write at every prover round. -/
structure ViewEncoder (E : (j : ι) → (M.comp j).Encoder) {V : X → FullTr P t → Bool}
    (Qs : ∀ x, M.IOPQueries V x) (MV : CausalViews P t) extends Reveal E Qs MV where
  /-- The opened positions as a function of the statement and the challenges. -/
  posC : X → Chs P t → List M.Pos
  /-- On chains with a write at every prover round, the queried positions are `posC`. -/
  pos_eq : ∀ x (chs : (p : t.Leaf) → M.Items p) ch, M.WritesAll chs → (Qs x).pos chs ch = posC x ch

/-- **The format bounds of the query phases**: every query phase opens at most `NQ` positions and
every tree of every component has at most `N` leaves. A property of the model and the query
phases. -/
structure FormatBounds {V : X → FullTr P t → Bool} (Qs : ∀ x, M.IOPQueries V x) (NQ N : ℕ) : Prop where
  /-- At most `NQ` opened positions. -/
  pos_le : ∀ x chs ch, ((Qs x).pos chs ch).length ≤ NQ
  /-- At most `N` leaves per tree. -/
  nLeaves_le : ∀ (p : t.Leaf) i τ, (M.comp p.label).nLeaves i τ ≤ N

variable {M} in
/-- **Larger bounds are format bounds.** -/
theorem FormatBounds.mono {V : X → FullTr P t → Bool} {Qs : ∀ x, M.IOPQueries V x}
    {NQ N NQ' N' : ℕ} (hb : M.FormatBounds Qs NQ N) (hNQ : NQ ≤ NQ') (hN : N ≤ N') :
    M.FormatBounds Qs NQ' N' where
  pos_le x chs ch := (hb.pos_le x chs ch).trans hNQ
  nLeaves_le p i τ := (hb.nLeaves_le p i τ).trans hN

variable {M} in
/-- **The larger of the two bounds bounds both.** -/
theorem FormatBounds.max {V : X → FullTr P t → Bool} {Qs : ∀ x, M.IOPQueries V x} {NQ N : ℕ}
    (hb : M.FormatBounds Qs NQ N) : M.FormatBounds Qs (max NQ N) (max NQ N) :=
  hb.mono (le_max_left _ _) (le_max_right _ _)

/-! ### Streams -/

variable [∀ j i, Nonempty ((P j).Challenge i)]

/-- The challenges read from the streams `ρ`: the sampler on each challenge's stream, an
arbitrary challenge where it rejects. -/
def chOfStreams (ρ : ChIdx P t → Out k e) : Chs P t := fun c =>
  (((M.comp c.leaf.label).sampler c.idx).sample (ρ c).stream).getD
    ((M.comp c.leaf.label).sampler c.idx).default

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **Some challenge rejects its uniform stream with probability at most the overrun.** -/
theorem prob_reject_le :
    Pr[ρ ← (ChIdx P t → Out k e) : ∃ c : ChIdx P t,
      ((M.comp c.leaf.label).sampler c.idx).sample (ρ c).stream = none] ≤ M.overrun := by
  refine (probUniform_exists_le _).trans (Finset.sum_le_sum fun c _ => ?_)
  let φ1 : Unit ↪ ChIdx P t := ⟨fun _ => c, fun _ _ _ => rfl⟩
  have h1 : Pr[a ← (ChIdx P t → Out k e) :
      ((M.comp c.leaf.label).sampler c.idx).sample (a c).stream = none] =
      Pr[g ← (Unit → Out k e) : ((M.comp c.leaf.label).sampler c.idx).sample (g ()).stream = none] :=
    probUniform_comp_embedding (Y := Out k e) φ1
      fun g => ((M.comp c.leaf.label).sampler c.idx).sample (g ()).stream = none
  rw [h1]
  calc Pr[g ← (Unit → Out k e) : ((M.comp c.leaf.label).sampler c.idx).sample (g ()).stream = none]
      = Pr[y ← Out k e : ((M.comp c.leaf.label).sampler c.idx).sample y.stream = none] :=
        (QROM.probUniform_equiv (Equiv.funUnique Unit (Out k e)).symm
          (fun g => ((M.comp c.leaf.label).sampler c.idx).sample (g ()).stream = none)).symm
    _ = Pr[s ← (Fin (k + e) → Byte) : ((M.comp c.leaf.label).sampler c.idx).sample s = none] :=
        QROM.probUniform_equiv Out.streamEquiv
          (fun s => ((M.comp c.leaf.label).sampler c.idx).sample s = none)
    _ ≤ _ := ((M.comp c.leaf.label).sampler c.idx).prob_none_le

/-! ### The prover of the game -/

section Prover

variable {M}

variable (M) in
/-- **The honest prover's coins after the salt**: the causal prover's coins and a Merkle salt per
position. -/
@[ext]
structure ProverCoins (R : Type) where
  /-- The causal prover's coins. -/
  iop : R
  /-- The Merkle salt of each position. -/
  merkleSalts : M.Pos → MerkleSalt kN

variable (M) in
/-- The honest prover's coins as their two parts. -/
def ProverCoins.equivProd (R : Type) : M.ProverCoins R ≃ R × (M.Pos → MerkleSalt kN) where
  toFun c := (c.iop, c.merkleSalts)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (R : Type) [Fintype R] : Fintype (M.ProverCoins R) :=
  Fintype.ofEquiv _ (ProverCoins.equivProd M R).symm

/-- The honest prover's coins have decidable equality when the causal prover's coins do. -/
instance (R : Type) [DecidableEq R] : DecidableEq (M.ProverCoins R) :=
  (ProverCoins.equivProd M R).decidableEq

instance (R : Type) [Nonempty R] : Nonempty (M.ProverCoins R) :=
  ⟨⟨Classical.arbitrary _, fun _ => Classical.arbitrary _⟩⟩

end Prover

/-! ### The simulator -/

/-- **What a simulator reads off a composite view** of the message views `MV`: the writes and
opened columns read off a view, and the opened positions of the challenges. The view laws without their
laws and without the query phases. -/
structure ViewRead (MV : CausalViews P t) where
  /-- The writes read off a view, as functions of the roots. -/
  writesOf : X → Chs P t → CausalView MV → Option M.RootWriteFn
  /-- The column bytes of a position read off a view. -/
  colOf : X → Chs P t → CausalView MV → M.Pos → Bytes L
  /-- The opened positions of the challenges. -/
  posC : X → Chs P t → List M.Pos

variable {M} in
/-- **The format bounds of the simulated views**: wherever writes can be read off a view, the
opened positions number at most `B`; and every tree has at most `B` leaves. A property of the
read-off functions, discharged from the format bounds of the query phases
(`ViewEncoder.formatBounds`). -/
structure ViewRead.FormatBounds {MV : CausalViews P t} (VR : M.ViewRead MV) (B : ℕ) : Prop where
  /-- At most `B` opened positions where the view decodes. -/
  posC_le : ∀ x ch o wr, VR.writesOf x ch o = some wr → (VR.posC x ch).length ≤ B
  /-- At most `B` leaves per tree. -/
  nLeaves_le : ∀ (p : t.Leaf) i τ, (M.comp p.label).nLeaves i τ ≤ B

/-- **What a simulator reads off the view of the view laws `VE`.** -/
abbrev ViewEncoder.toViewRead {M : SPBCS Mg P X k kN kS L e} {E : (j : ι) → (M.comp j).Encoder}
    {V : X → FullTr P t → Bool} {Qs : ∀ x, M.IOPQueries V x} {MV : CausalViews P t}
    (VE : ViewEncoder E Qs MV) : M.ViewRead MV where
  writesOf := VE.writesOf
  colOf := VE.colOf
  posC := VE.posC

/-- **The preimage samplers of the composite**: one per challenge, for its sampler. -/
abbrev Preimages : Type 1 := ∀ c : ChIdx P t, ((M.comp c.leaf.label).sampler c.idx).Preimage

end

/-! ### The view laws with grinding -/

section WithGrinding

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {t : SPTerm ι}
  {Mg : Merges t} {X : Type} {M : SPBCS Mg P X k kN kS L e} {E : (j : ι) → (M.comp j).Encoder}
  {V : X → FullTr P t → Bool} {Qs : ∀ x, M.IOPQueries V x} {MV : CausalViews P t}

/-- **What the compiled proof reveals, with grinding**: the reveal laws `Rv` at the model with
grinding `M.withGrinding ρ S`, its encoders (`encodersWithGrinding`), its query phases
(`IOPQueries.withGrinding`) and the views with grinding `MV.withGrinding ρ`: the writes read off
the view without grinding (`CausalView.dropGrinding`) with what grinding adds read off the extra
entries (`CausalView.extras`), the columns of `Rv` without grinding. -/
def Reveal.withGrinding (Rv : M.Reveal E Qs MV) (ρ : GrindRoles n) (S : M.Grinding ρ) :
    (M.withGrinding ρ S).Reveal (M.encodersWithGrinding ρ S E)
      (fun x => (Qs x).withGrinding ρ S) (MV.withGrinding ρ) where
  writesOf x ch v := (Rv.writesOf x ch.dropGrinding v.dropGrinding).bind fun wr =>
    v.extras.map fun ex p i rts => (ρ p.label i.1).attach (wr p ⟨i.1, i.2⟩ rts) (ex p i)
  colOf x ch v q := Rv.colOf x ch.dropGrinding v.dropGrinding q.dropGrinding
  writesOf_obs x ch tr := by
    show (Rv.writesOf x ch.dropGrinding ((MV.withGrinding ρ).view tr).dropGrinding).bind _ = _
    rw [CausalViews.view_dropGrinding, Rv.writesOf_obs, Option.bind_some,
      CausalViews.extras_view]
    exact congrArg some (funext fun p => funext fun i => funext fun rts =>
      GrindRound.attach_map_drop (ρ p.label i.1) (fun m => (E p.label).write ⟨i.1, i.2⟩ m rts)
        (tr p i.1))
  colOf_obs x chs ch tr hch q hq := by
    obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.1 hq
    show Rv.colOf x ch.dropGrinding ((MV.withGrinding ρ).view tr).dropGrinding q₀ = _
    rw [CausalViews.view_dropGrinding]
    exact Rv.colOf_obs x (M.dropChains S chs) ch.dropGrinding tr.dropGrinding
      (by rw [FullTr.challenges_dropGrinding, hch]) q₀ hq₀

/-- **The view laws with grinding** of the view laws `VE`: what the compiled proof reveals with
grinding (`Reveal.withGrinding`), and the positions of `VE` at the positions with grinding
(`Pos.withGrinding`). -/
def ViewEncoder.withGrinding (VE : M.ViewEncoder E Qs MV) (ρ : GrindRoles n) (S : M.Grinding ρ) :
    (M.withGrinding ρ S).ViewEncoder (M.encodersWithGrinding ρ S E)
      (fun x => (Qs x).withGrinding ρ S) (MV.withGrinding ρ) where
  toReveal := VE.toReveal.withGrinding ρ S
  posC x ch := (VE.posC x ch.dropGrinding).map (Pos.withGrinding ρ S)
  pos_eq x chs ch hW := by
    show ((Qs x).pos (M.dropChains S chs) ch.dropGrinding).map (Pos.withGrinding ρ S) = _
    rw [VE.pos_eq x _ _ (writesAll_dropChains hW)]

/-- **The preimage samplers of a grinding**: those of its compiled model `S.model`, one per
challenge with grinding, for its sampler (at a `check` round, the split's). -/
abbrev Grinding.Preimages {ρ : GrindRoles n} (S : M.Grinding ρ) : Type 1 := S.model.Preimages

/-- **The format bounds with grinding**: the query phases with grinding open the positions of the
query phases, and the trees keep their leaves. -/
theorem FormatBounds.withGrinding {NQ N : ℕ} (hb : M.FormatBounds Qs NQ N) (ρ : GrindRoles n)
    (S : M.Grinding ρ) :
    (M.withGrinding ρ S).FormatBounds (fun x => (Qs x).withGrinding ρ S) NQ N where
  pos_le x chs ch := by
    show (List.map _ ((Qs x).pos _ _)).length ≤ NQ
    rw [List.length_map]
    exact hb.pos_le x _ _
  nLeaves_le p i τ := hb.nLeaves_le p ⟨i.1, i.2⟩ τ

end WithGrinding

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t}
  {X : Type} (M : SPBCS Mg P X k kN kS L e)

/-- Boundedness of a proof is decidable. -/
instance (B : ℕ) (π : M.NIProof) : Decidable (M.Bounded B π) :=
  decidable_of_iff (π.leaves.length ≤ B ∧ ∀ τ, (π.paths τ).length ≤ M.opening.pathCap B)
    ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.leaves_le, h.paths_le⟩⟩

namespace Internal

/-- **A proof as a response**: the proof itself when it is in the format `B`, none otherwise. The
hybrid games of this file (below) and of `GordieHowe/SPBCS/ZeroKnowledgeROMQuery.lean` build their
replies with it; within the format bounds it is the constructor of a bounded proof
(`encodeTotal_of_bounded`), which is how the theorems about the prover `niProver` and the simulator
`niGrindSimulatorBounded` are reached. The simulator with the total encoding
(`niGrindSimulatorTotal`) replies with it. -/
def encodeTotal (B : ℕ) (π : M.NIProof) : M.Response B :=
  if h : M.Bounded B π then some ⟨π, h⟩ else none

/-- **The device is the constructor on proofs in the format.** -/
theorem encodeTotal_of_bounded {B : ℕ} {π : M.NIProof} (h : M.Bounded B π) :
    encodeTotal M B π = some ⟨π, h⟩ :=
  dite_eq_left h

end Internal

/-! ### Streams -/

variable [∀ j i, Nonempty ((P j).Challenge i)]

/-! ### The proof built from streams, writes and leaf digests -/

section Build

variable (h : Query k kN kS L → Out k e)

/-- The digest of the default leaf, read past the last leaf of a tree. -/
def defaultLeafDigest : Digest k :=
  MerkleTree.leafDigest h (⟨fun _ => 0, ⟨0, Fin.elim0⟩⟩ : MerkleLeaf kN L)

/-- The leaf digests of tree `τ` of round `i` of leaf `p` read from a digest per position. -/
def leafDigestsOf (d : M.Pos → Digest k) (p : t.Leaf) (i : (P p.label).MessageIdx)
    (τ : Fin ((M.comp p.label).nTrees i)) (j : ℕ) : Digest k :=
  if hj : j < (M.comp p.label).nLeaves i τ then d ⟨p, ⟨i, τ, ⟨j, hj⟩⟩⟩ else defaultLeafDigest h

/-- The roots of the trees of round `i` of leaf `p` over the leaf digests `d`. -/
def rootsOf (d : M.Pos → Digest k) (p : t.Leaf) (i : (P p.label).MessageIdx) :
    Fin ((M.comp p.label).nTrees i) → Digest k :=
  fun τ => MerkleTree.nodeDigest h ((M.comp p.label).nLeaves i τ) (M.leafDigestsOf h d p i τ) 1

/-- Round `r` of leaf `p`'s built chain: the write at the roots of the leaf digests, or the
first `k` bytes of the challenge's stream. -/
def buildItem (ρ : ChIdx P t → Out k e) (wr : M.RootWriteFn) (ld : M.Pos → Digest k) (p : t.Leaf)
    (r : ℕ) : Item k (M.comp p.label).W :=
  if hr : r < n p.label then
    if hd : (P p.label).dir ⟨r, hr⟩ = .P_to_V then
      .write ⟨⟨⟨r, hr⟩, hd⟩, wr p _ (M.rootsOf h ld p _)⟩
    else .absorb (ρ ⟨p, (P p.label).chIdx ⟨r, hr⟩ hd⟩).digest
  else .absorb fun _ => 0

/-- The first `r` items of leaf `p`'s built chain. -/
def buildLeaf (ρ : ChIdx P t → Out k e) (wr : M.RootWriteFn) (ld : M.Pos → Digest k) (p : t.Leaf) :
    ℕ → M.Items p
  | 0 => []
  | r + 1 => buildLeaf ρ wr ld p r ++ [M.buildItem h ρ wr ld p r]

/-- **The built proof**: the salt, the writes at the roots of the leaf digests, the opened leaves
`ops` at the positions `ps`, and each tree's opening from its heap. -/
def buildProof (σ : FiatShamirSalt kS) (wr : M.RootWriteFn) (ld : M.Pos → Digest k)
    (ops : List (MerkleLeaf kN L)) (ps : List M.Pos) : M.NIProof where
  salt := σ
  writes p i := wr p i (M.rootsOf h ld p i)
  leaves := ops
  paths τ := (M.opening.sibs ((M.comp τ.leaf.label).nLeaves τ.tree.msg τ.tree.tree)
      ((M.openedIn τ ps ops).map Prod.fst)).map
    (MerkleTree.nodeDigest h ((M.comp τ.leaf.label).nLeaves τ.tree.msg τ.tree.tree)
      (M.leafDigestsOf h ld τ.leaf τ.tree.msg τ.tree.tree))

omit [∀ j i, Nonempty ((P j).Challenge i)] in
theorem length_buildLeaf (ρ : ChIdx P t → Out k e) (wr : M.RootWriteFn) (ld : M.Pos → Digest k)
    (p : t.Leaf) : ∀ r, (M.buildLeaf h ρ wr ld p r).length = r
  | 0 => rfl
  | r + 1 => by simp [buildLeaf, length_buildLeaf ρ wr ld p r]

omit [∀ j i, Nonempty ((P j).Challenge i)] in
theorem buildLeaf_getElem? (ρ : ChIdx P t → Out k e) (wr : M.RootWriteFn) (ld : M.Pos → Digest k)
    (p : t.Leaf) : ∀ r j, j < r → (M.buildLeaf h ρ wr ld p r)[j]? = some (M.buildItem h ρ wr ld p j)
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | r + 1, j, hj => by
    rw [buildLeaf]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · rw [List.getElem?_append_left (by rw [length_buildLeaf]; exact hj'),
        buildLeaf_getElem? ρ wr ld p r j hj']
    · rw [List.getElem?_append_right (by rw [length_buildLeaf]), length_buildLeaf]
      simp

omit [∀ j i, Nonempty ((P j).Challenge i)] in
theorem chainWF_buildLeaf (ρ : ChIdx P t → Out k e) (wr : M.RootWriteFn) (ld : M.Pos → Digest k)
    (p : t.Leaf) {r : ℕ} (hr : r ≤ n p.label) : chainWF (P p.label) (M.buildLeaf h ρ wr ld p r) := by
  intro j hj
  rw [length_buildLeaf] at hj
  have hget := M.buildLeaf_getElem? h ρ wr ld p r j hj
  rw [List.getElem?_eq_getElem (by rw [length_buildLeaf]; exact hj)] at hget
  rw [Option.some_inj.1 hget]
  unfold buildItem
  have hjn : j < n p.label := by omega
  rw [dite_eq_left hjn]
  by_cases hd : (P p.label).dir ⟨j, hjn⟩ = .P_to_V
  · rw [dite_eq_left hd]
    rfl
  · rw [dite_eq_right hd]
    exact ⟨hjn, by cases h' : (P p.label).dir ⟨j, hjn⟩ <;> simp_all⟩

omit [∀ j i, Nonempty ((P j).Challenge i)] in
theorem leafDigestsOf_congr {h₁ h₂ : Query k kN kS L → Out k e}
    (hleaf : ∀ a b, h₁ (.leaf a b) = h₂ (.leaf a b)) (ld : M.Pos → Digest k) (p : t.Leaf)
    (i : (P p.label).MessageIdx) (τ : Fin ((M.comp p.label).nTrees i)) :
    M.leafDigestsOf h₁ ld p i τ = M.leafDigestsOf h₂ ld p i τ := by
  funext j
  simp [leafDigestsOf, defaultLeafDigest, MerkleTree.leafDigest, hleaf]

omit [∀ j i, Nonempty ((P j).Challenge i)] in
theorem nodeDigest_leafDigestsOf_congr {h₁ h₂ : Query k kN kS L → Out k e}
    (hleaf : ∀ a b, h₁ (.leaf a b) = h₂ (.leaf a b)) (hnode : ∀ l r, h₁ (.node l r) = h₂ (.node l r))
    (ld : M.Pos → Digest k) (p : t.Leaf) (i : (P p.label).MessageIdx)
    (τ : Fin ((M.comp p.label).nTrees i)) :
    MerkleTree.nodeDigest h₁ ((M.comp p.label).nLeaves i τ) (M.leafDigestsOf h₁ ld p i τ) =
      MerkleTree.nodeDigest h₂ ((M.comp p.label).nLeaves i τ) (M.leafDigestsOf h₂ ld p i τ) := by
  funext j
  rw [M.leafDigestsOf_congr hleaf, MerkleTree.nodeDigest_congr hnode]

omit [∀ j i, Nonempty ((P j).Challenge i)] in
theorem rootsOf_congr {h₁ h₂ : Query k kN kS L → Out k e}
    (hleaf : ∀ a b, h₁ (.leaf a b) = h₂ (.leaf a b)) (hnode : ∀ l r, h₁ (.node l r) = h₂ (.node l r))
    (ld : M.Pos → Digest k) (p : t.Leaf) (i : (P p.label).MessageIdx) :
    M.rootsOf h₁ ld p i = M.rootsOf h₂ ld p i := by
  funext τ
  simp only [rootsOf, M.nodeDigest_leafDigestsOf_congr hleaf hnode]

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- The built proof reads the oracle only at `leaf` and `node` queries. -/
theorem buildProof_congr {h₁ h₂ : Query k kN kS L → Out k e}
    (hleaf : ∀ a b, h₁ (.leaf a b) = h₂ (.leaf a b)) (hnode : ∀ l r, h₁ (.node l r) = h₂ (.node l r))
    (σ : FiatShamirSalt kS) (wr : M.RootWriteFn) (ld : M.Pos → Digest k)
    (ops : List (MerkleLeaf kN L)) (ps : List M.Pos) :
    M.buildProof h₁ σ wr ld ops ps = M.buildProof h₂ σ wr ld ops ps := by
  simp only [buildProof, M.nodeDigest_leafDigestsOf_congr hleaf hnode, M.rootsOf_congr hleaf hnode]

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- The built chains read the oracle only at `leaf` and `node` queries. -/
theorem buildLeaf_congr {h₁ h₂ : Query k kN kS L → Out k e}
    (hleaf : ∀ a b, h₁ (.leaf a b) = h₂ (.leaf a b)) (hnode : ∀ l r, h₁ (.node l r) = h₂ (.node l r))
    (ρ : ChIdx P t → Out k e) (wr : M.RootWriteFn) (ld : M.Pos → Digest k) (p : t.Leaf) (r : ℕ) :
    M.buildLeaf h₁ ρ wr ld p r = M.buildLeaf h₂ ρ wr ld p r := by
  have hroots : M.rootsOf h₁ ld = M.rootsOf h₂ ld :=
    funext fun p => funext (M.rootsOf_congr hleaf hnode ld p)
  have hitem : M.buildItem h₁ ρ wr ld = M.buildItem h₂ ρ wr ld := by
    funext p r
    unfold buildItem
    rw [hroots]
  induction r with
  | zero => rfl
  | succ r ih => rw [buildLeaf, buildLeaf, ih, hitem]

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **A built chain reads the writes only at the prover rounds below its length.** -/
theorem buildLeaf_congr_wr (h : Query k kN kS L → Out k e) (ρ : ChIdx P t → Out k e)
    {wr wr' : M.RootWriteFn} (ld : M.Pos → Digest k) (p : t.Leaf) : ∀ r,
      (∀ i : (P p.label).MessageIdx, i.1.1 < r → wr p i = wr' p i) →
      M.buildLeaf h ρ wr ld p r = M.buildLeaf h ρ wr' ld p r
  | 0, _ => rfl
  | r + 1, hw => by
    rw [buildLeaf, buildLeaf, buildLeaf_congr_wr h ρ ld p r fun i hi => hw i (by omega)]
    congr 2
    unfold buildItem
    by_cases hr : r < n p.label
    · rw [dite_eq_left hr, dite_eq_left hr]
      by_cases hd : (P p.label).dir ⟨r, hr⟩ = .P_to_V
      · rw [dite_eq_left hd, dite_eq_left hd, hw ⟨⟨r, hr⟩, hd⟩ (by simp)]
      · rw [dite_eq_right hd, dite_eq_right hd]
    · rw [dite_eq_right hr, dite_eq_right hr]

end Build

/-! ### The built chains in the streams -/

section Streams

variable {M}

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- The roots of round `i` of leaf `p` depend only on the leaf digests of its trees. -/
theorem rootsOf_congr_ld (h : Query k kN kS L → Out k e) {ld ld' : M.Pos → Digest k} (p : t.Leaf)
    (i : (P p.label).MessageIdx) (hld : ∀ τ j, ld ⟨p, ⟨i, τ, j⟩⟩ = ld' ⟨p, ⟨i, τ, j⟩⟩) :
    M.rootsOf h ld p i = M.rootsOf h ld' p i := by
  funext τ
  have : M.leafDigestsOf h ld p i τ = M.leafDigestsOf h ld' p i τ := by
    funext j
    simp only [leafDigestsOf]
    split_ifs with hj
    · exact hld τ ⟨j, hj⟩
    · rfl
  simp only [rootsOf, this]

/-- The derived challenges of the leaves before `p` read only the streams of earlier global
rounds. -/
theorem chOfStreams_congr_before {ρ ρ' : ChIdx P t → Out k e} {p : t.Leaf}
    (hρ : ∀ j : ChIdx P t, gIdx j < p.off n → ρ j = ρ' j) (c : ChIdx P t) (hc : c.leaf.Before p) :
    M.chOfStreams ρ c = M.chOfStreams ρ' c := by
  have := Leaf.Before.off_add_le n hc
  have := c.idx.1.2
  simp only [chOfStreams]
  rw [hρ c (by unfold gIdx; omega)]

end Streams

/-! ### One proof on a fresh slice -/

variable (P t k kN kS L e) in
/-- **The stream draw** of the one-proof argument: a fresh slice and one stream per
challenge. -/
@[ext]
structure StreamDraw where
  /-- The fresh answers on the slice of the salt. -/
  slice : Bits (queryBits k kN kS L) → XOut k e
  /-- The stream of each challenge. -/
  streams : ChIdx P t → Out k e

variable (P t k kN kS L e) in
/-- A stream draw as its slice and its streams. -/
def StreamDraw.equivProd : StreamDraw k kN kS L e P t ≃
    (Bits (queryBits k kN kS L) → XOut k e) × (ChIdx P t → Out k e) where
  toFun d := (d.slice, d.streams)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (StreamDraw k kN kS L e P t) :=
  Fintype.ofEquiv _ (StreamDraw.equivProd k kN kS L e P t).symm

instance : Nonempty (StreamDraw k kN kS L e P t) :=
  ⟨⟨fun _ => Classical.arbitrary _, fun _ => Classical.arbitrary _⟩⟩

section OneProof

variable {M} {E : (j : ι) → (M.comp j).Encoder} {V : X → FullTr P t → Bool}
  {Qs : ∀ x, M.IOPQueries V x} {MV : CausalViews P t} (VE : M.ViewEncoder E Qs MV) (B : ℕ)
  [∀ j i, Fintype ((M.comp j).MessageWrite i)]
  (H : Bits (queryBits k kN kS L) → XOut k e) (x : X)

variable {R : Type} [Fintype R] [Nonempty R] (prv : R → CausalProver P t X)

section Lazy

variable (σ : FiatShamirSalt kS)
  (Fo : {b // b ∉ Set.range (SPBCS.xofEmb (k := k) (kN := kN) (L := L) σ)} → XOut k e)

variable (prv₀ : CausalProver P t X) (ν : M.Pos → MerkleSalt kN)

/-- The streams `ρX` (quantum-oracle answers) as byte answers. -/
abbrev outs (ρX : ChIdx P t → XOut k e) : ChIdx P t → Out k e := fun j => outEquiv k e (ρX j)

omit [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] in
variable (P t) in
/-- **The ordered pairs of challenges** number at most `t.size n choose 2`. -/
theorem sum_card_earlier_le :
    ∑ c' : ChIdx P t, ((Finset.univ.filter fun c : ChIdx P t => gIdx c < gIdx c').card : ℝ) ≤
      (t.size n).choose 2 := by
  calc ∑ c' : ChIdx P t, ((Finset.univ.filter fun c : ChIdx P t => gIdx c < gIdx c').card : ℝ)
      ≤ ∑ c' : ChIdx P t, (gIdx c' : ℝ) := Finset.sum_le_sum fun c' _ => by
        have : (Finset.univ.filter fun c : ChIdx P t => gIdx c < gIdx c').card ≤ gIdx c' := by
          calc (Finset.univ.filter fun c : ChIdx P t => gIdx c < gIdx c').card
              ≤ (Finset.range (gIdx c')).card := Finset.card_le_card_of_injOn gIdx
                (fun c hc => by simpa using hc) (fun c _ c' _ he => gIdx_injective he)
            _ = gIdx c' := Finset.card_range _
        exact_mod_cast this
    _ = ∑ r ∈ Finset.univ.map ⟨fun c : ChIdx P t => (⟨gIdx c, gIdx_lt_size c⟩ : Fin (t.size n)),
          fun c c' he => gIdx_injective (congrArg Fin.val he)⟩, (r : ℝ) := by
        rw [Finset.sum_map]
        rfl
    _ ≤ ∑ r : Fin (t.size n), (r : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => by positivity
    _ = (t.size n).choose 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun r => (r : ℝ)) (t.size n), ← Nat.cast_sum,
          Finset.sum_range_id, Nat.choose_two_right]

end Lazy

/-- The honest column of position `q` at the challenges read from the streams of `d`. -/
def honestCol (prv₀ : CausalProver P t X) (d : StreamDraw k kN kS L e P t)
    (q : M.Pos) : Bytes L :=
  (E q.leaf.label).cols q.pos.msg (prv₀.run x (M.chOfStreams d.streams) q.leaf q.pos.msg.1)
    q.pos.tree q.pos.leaf

/-- The per-position law of `innerL` from a uniform Merkle salt. -/
def lazyLeafLaw (prv₀ : CausalProver P t X) (d : StreamDraw k kN kS L e P t)
    (q : M.Pos) (ν : MerkleSalt kN) : MerkleSalt kN × Digest k :=
  if q ∈ VE.posC x (M.chOfStreams d.streams) then
    (ν, MerkleTree.leafDigest (chainOracle H) ⟨ν, honestCol (E := E) x prv₀ d q⟩)
  else (fun _ => 0, MerkleTree.leafDigest (chainOracle H) ⟨ν, honestCol (E := E) x prv₀ d q⟩)

/-- The per-position law of `innerD` from a uniform Merkle salt and digest. -/
def mixLeaf (prv₀ : CausalProver P t X) (d : StreamDraw k kN kS L e P t)
    (q : M.Pos) (a : MerkleSalt kN × Digest k) : MerkleSalt kN × Digest k :=
  if q ∈ VE.posC x (M.chOfStreams d.streams) then
    (a.1, MerkleTree.leafDigest (chainOracle H) ⟨a.1, honestCol (E := E) x prv₀ d q⟩)
  else (fun _ => 0, a.2)

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **One position**: the per-position laws of `innerL` and `innerD` are within one leaf
distance. -/
theorem tvDist_lazyLeafLaw_mixLeaf_le (prv₀ : CausalProver P t X) (d : StreamDraw k kN kS L e P t)
    (q : M.Pos) :
    PMF.tvDist ((PMF.uniformOfFintype (MerkleSalt kN)).map (lazyLeafLaw VE H x prv₀ d q))
      ((PMF.uniformOfFintype (MerkleSalt kN × Digest k)).map (mixLeaf VE H x prv₀ d q)) ≤
        SPBCS.leafMax (fun b => outEquiv k e (H b)) := by
  by_cases hq : q ∈ VE.posC x (M.chOfStreams d.streams)
  · have : (PMF.uniformOfFintype (MerkleSalt kN × Digest k)).map (mixLeaf VE H x prv₀ d q) =
        (PMF.uniformOfFintype (MerkleSalt kN)).map (lazyLeafLaw VE H x prv₀ d q) := by
      have h1 : (PMF.uniformOfFintype (MerkleSalt kN × Digest k)).map (mixLeaf VE H x prv₀ d q) =
          ((PMF.uniformOfFintype (MerkleSalt kN × Digest k)).map Prod.fst).map
            (lazyLeafLaw VE H x prv₀ d q) := by
        rw [PMF.map_comp]
        congr 1
        funext a
        simp [mixLeaf, lazyLeafLaw, hq]
      rw [h1, PMF.map_fst_uniformOfFintype]
    rw [this, PMF.tvDist_self]
    exact SPBCS.leafMax_nonneg H
  · have hR : (PMF.uniformOfFintype (MerkleSalt kN)).map (lazyLeafLaw VE H x prv₀ d q) =
        (digestLaw (Out.digest ∘ fun b => outEquiv k e (H b))
          fun ν : MerkleSalt kN => Query.toBits (.leaf ν (honestCol (E := E) x prv₀ d q))).map
            (Prod.mk fun _ => 0) := by
      rw [digestLaw, PMF.map_comp]
      congr 1
      funext ν
      simp [lazyLeafLaw, hq, MerkleTree.leafDigest, chainOracle]
    have hI : (PMF.uniformOfFintype (MerkleSalt kN × Digest k)).map (mixLeaf VE H x prv₀ d q) =
        (PMF.uniformOfFintype (Digest k)).map (Prod.mk fun _ => 0) := by
      have h1 : (PMF.uniformOfFintype (MerkleSalt kN × Digest k)).map (mixLeaf VE H x prv₀ d q) =
          ((PMF.uniformOfFintype (MerkleSalt kN × Digest k)).map Prod.snd).map
            (Prod.mk fun _ => 0) := by
        rw [PMF.map_comp]
        congr 1
        funext a
        simp [mixLeaf, hq]
      rw [h1, PMF.map_snd_uniformOfFintype]
    rw [hR, hI]
    exact (PMF.tvDist_map_le _ _ _).trans (SPBCS.tvDist_digestLaw_le_leafMax H _)

end OneProof

variable {MV : CausalViews P t} (VR : M.ViewRead MV) (B : ℕ)
  [∀ j i, Fintype ((M.comp j).MessageWrite i)]

/-- **The leaf digests of the simulated proof**: at an opened position, the leaf hash of its
Merkle salt and the column read off the view; the drawn digest elsewhere. -/
def jointLeaf (h : Query k kN kS L → Out k e) (x : X) (ch : Chs P t) (ν : M.Pos → MerkleSalt kN)
    (d : M.Pos → Digest k) (o : CausalView MV) (q : M.Pos) : Digest k :=
  if q ∈ VR.posC x ch then MerkleTree.leafDigest h ⟨ν q, VR.colOf x ch o q⟩ else d q

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
theorem jointLeaf_eq (h : Query k kN kS L → Out k e) (x : X) (ch : Chs P t)
    (ν : M.Pos → MerkleSalt kN) (d : M.Pos → Digest k) (o : CausalView MV) :
    M.jointLeaf VR h x ch ν d o = fun q =>
      if q ∈ VR.posC x ch then MerkleTree.leafDigest h ⟨ν q, VR.colOf x ch o q⟩ else d q :=
  rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- The leaf digests read the oracle only at `leaf` queries. -/
theorem jointLeaf_congr {h₁ h₂ : Query k kN kS L → Out k e}
    (hleaf : ∀ a b, h₁ (.leaf a b) = h₂ (.leaf a b)) (x : X) (ch : Chs P t)
    (ν : M.Pos → MerkleSalt kN) (d : M.Pos → Digest k) (o : CausalView MV) :
    M.jointLeaf VR h₁ x ch ν d o = M.jointLeaf VR h₂ x ch ν d o := by
  funext q
  simp only [jointLeaf, MerkleTree.leafDigest, hleaf]

end


/-! ## The honest prover with grinding

The pieces that read the honest prover's messages, on the compiled model with grinding at the roles
`γ` (`withGrindingP`): every message is the honest message (`honestMsg`), `prv`'s run with the nonce
of the counter of the challenge right after it set (`GrindRound.setNonce`). The writes
(`honestWrite'`), the leaf digests (`honestDigest`) and the opened leaves (`honestOpened`) read the
counters `J` of the search (`BasicTranscript::grind`, `lib/random/transcript.h:400-440`). -/

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {γ : GrindRoles n} {t : SPTerm ι} {Mg : Merges t}
  {X : Type} (M : SPBCS Mg (withGrindingP P γ) X k kN kS L e)

/-! ### The honest proof as a built proof -/

section Honest

variable {M}
variable (E : (j : ι) → (M.comp j).Encoder) (prv : CausalProver (withGrindingP P γ) t X) (x : X)
  (ν : M.Pos → MerkleSalt kN) (h : Query k kN kS L → Out k e)

/-- The honest writes at the challenges read from the streams `ρ` and the counters `J`: the write
of the honest message (`honestMsg`: the nonce of the counter of the challenge after it). -/
def honestWrite' (ρ : ChIdx (withGrindingP P γ) t → Out k e)
    (J : ChIdx (withGrindingP P γ) t → ℕ) : M.RootWriteFn := fun p i rts =>
  (E p.label).write i (M.honestMsg prv x (M.chOfStreams ρ) J p i) rts

/-- The honest opened leaves at the positions `ps`, at the challenges read from `ρ` and the
counters `J`: the Merkle salt and the column of the honest message. -/
def honestOpened (ρ : ChIdx (withGrindingP P γ) t → Out k e) (J : ChIdx (withGrindingP P γ) t → ℕ)
    (ps : List M.Pos) : List (MerkleLeaf kN L) :=
  ps.map fun q => ⟨ν q, (E q.leaf.label).cols q.pos.msg
    (M.honestMsg prv x (M.chOfStreams ρ) J q.leaf q.pos.msg) q.pos.tree q.pos.leaf⟩

/-- The honest leaf digests at the challenges read from the streams `ρ` and the counters `J`. -/
def honestDigest (ρ : ChIdx (withGrindingP P γ) t → Out k e) (J : ChIdx (withGrindingP P γ) t → ℕ)
    (q : M.Pos) : Digest k :=
  MerkleTree.leafDigest h ⟨ν q, (E q.leaf.label).cols q.pos.msg
    (M.honestMsg prv x (M.chOfStreams ρ) J q.leaf q.pos.msg) q.pos.tree q.pos.leaf⟩

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- The honest heap of a tree is the heap of the honest leaf digests. -/
theorem root_leafFn (ρ : ChIdx (withGrindingP P γ) t → Out k e)
    (J : ChIdx (withGrindingP P γ) t → ℕ) (p : t.Leaf) (i : (withGrindingP P γ p.label).MessageIdx)
    (τ : Fin ((M.comp p.label).nTrees i)) :
    (fun j => MerkleTree.leafDigest h
        (leafFn E ν p i (M.honestMsg prv x (M.chOfStreams ρ) J p i) τ j)) =
      M.leafDigestsOf h (honestDigest E prv x ν h ρ J) p i τ := by
  funext j
  by_cases hj : j < (M.comp p.label).nLeaves i τ
  · simp [leafDigestsOf, honestDigest, hj, leafFn]
  · simp [leafDigestsOf, defaultLeafDigest, hj, leafFn]

/-- The honest write is the built write at the honest leaf digests. -/
theorem honestWrite_eq (ρ : ChIdx (withGrindingP P γ) t → Out k e)
    (J : ChIdx (withGrindingP P γ) t → ℕ) (p : t.Leaf)
    (i : (withGrindingP P γ p.label).MessageIdx) :
    honestWrite E ν h p i (M.honestMsg prv x (M.chOfStreams ρ) J p i) =
      honestWrite' E prv x ρ J p i (M.rootsOf h (honestDigest E prv x ν h ρ J) p i) := by
  have h1 : (fun τ => MerkleTree.root h ((M.comp p.label).nLeaves i τ)
      (leafFn E ν p i (M.honestMsg prv x (M.chOfStreams ρ) J p i) τ)) =
      M.rootsOf h (honestDigest E prv x ν h ρ J) p i := by
    funext τ
    simp only [MerkleTree.root, MerkleTree.treeDigest, rootsOf]
    rw [root_leafFn]
  simp only [honestWrite, honestWrite', h1]

/-- **The honest built chain of a leaf is causal in the streams and the counters**: its first `r`
items read only the streams of the challenges before global round `p.off + r` and the counters of
the challenges up to it (the counter of the challenge right after a message, `honestMsg_congr`). -/
theorem buildLeaf_honest_congr {ρ ρ' : ChIdx (withGrindingP P γ) t → Out k e}
    {J J' : ChIdx (withGrindingP P γ) t → ℕ} (p : t.Leaf) : ∀ r,
      (∀ j : ChIdx (withGrindingP P γ) t, gIdx j < p.off n + r → ρ j = ρ' j) →
      (∀ j : ChIdx (withGrindingP P γ) t, gIdx j ≤ p.off n + r → J j = J' j) →
      M.buildLeaf h ρ (honestWrite' E prv x ρ J) (honestDigest E prv x ν h ρ J) p r =
        M.buildLeaf h ρ' (honestWrite' E prv x ρ' J') (honestDigest E prv x ν h ρ' J') p r
  | 0, _, _ => rfl
  | r + 1, hρ, hJ => by
    rw [buildLeaf, buildLeaf, buildLeaf_honest_congr p r (fun j hj => hρ j (by omega))
      fun j hj => hJ j (by omega)]
    congr 2
    have hmsg : ∀ i : (withGrindingP P γ p.label).MessageIdx, i.1.1 ≤ r →
        M.honestMsg prv x (M.chOfStreams ρ) J p i = M.honestMsg prv x (M.chOfStreams ρ') J' p i :=
      fun i hi => M.honestMsg_congr prv x p i
        (chOfStreams_congr_before fun j hj => hρ j (by omega)) (fun j hj => by
          simp only [chOfStreams]
          rw [hρ ⟨p, j⟩ (by
            have : j.1.1 < i.1.1 := hj
            show p.off n + j.1.1 < p.off n + (r + 1)
            omega)])
        fun j hj => hJ _ (by
          have hj' : j.1.1 = i.1.1 + 1 := hj
          show p.off n + j.1.1 ≤ p.off n + (r + 1)
          omega)
    unfold buildItem
    by_cases hr : r < n p.label
    · rw [dite_eq_left hr, dite_eq_left hr]
      by_cases hd : (withGrindingP P γ p.label).dir ⟨r, hr⟩ = .P_to_V
      · rw [dite_eq_left hd, dite_eq_left hd]
        have hm := hmsg ⟨⟨r, hr⟩, hd⟩ le_rfl
        have hroots := rootsOf_congr_ld h (ld := honestDigest E prv x ν h ρ J)
          (ld' := honestDigest E prv x ν h ρ' J') p ⟨⟨r, hr⟩, hd⟩ fun τ j => by
            simp only [honestDigest]
            rw [hm]
        simp only [honestWrite', hroots]
        rw [hm]
      · rw [dite_eq_right hd, dite_eq_right hd,
          hρ ⟨p, (withGrindingP P γ p.label).chIdx ⟨r, hr⟩ hd⟩
            (by unfold gIdx; simp [ProtocolSpec.chIdx])]
    · rw [dite_eq_right hr, dite_eq_right hr]

end Honest

/-! ### The encoders' columns and the nonce -/

omit [∀ j i, Nonempty ((P j).Challenge i)] in
variable {M} in
/-- **Where the columns ignore the nonce, the leaves of an honest message are those of the
causal prover's message.** -/
theorem leafFn_honestMsg {E : (j : ι) → (M.comp j).Encoder} (hc : ColsIgnoreNonce E)
    (ν : M.Pos → MerkleSalt kN) (prv : CausalProver (withGrindingP P γ) t X) (x : X)
        (ch : Chs (withGrindingP P γ) t)
    (J : ChIdx (withGrindingP P γ) t → ℕ) (p : t.Leaf) (i : (withGrindingP P γ p.label).MessageIdx)
    (τ : Fin ((M.comp p.label).nTrees i)) :
    leafFn E ν p i (M.honestMsg prv x ch J p i) τ = leafFn E ν p i (prv.run x ch p i.1) τ := by
  funext j
  unfold leafFn honestMsg
  split
  · rw [hc]
  · rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] in
variable {M} in
/-- **Where the columns ignore the nonce, the columns of an honest message are those of the causal
prover's message.** -/
theorem cols_honestMsg {E : (j : ι) → (M.comp j).Encoder} (hc : ColsIgnoreNonce E)
    (prv : CausalProver (withGrindingP P γ) t X) (x : X) (ch : Chs (withGrindingP P γ) t)
    (J : ChIdx (withGrindingP P γ) t → ℕ) (p : t.Leaf) (i : (withGrindingP P γ p.label).MessageIdx)
    (τ : Fin ((M.comp p.label).nTrees i)) (ℓ : Fin ((M.comp p.label).nLeaves i τ)) :
    (E p.label).cols i (M.honestMsg prv x ch J p i) τ ℓ =
      (E p.label).cols i (prv.run x ch p i.1) τ ℓ := by
  unfold honestMsg
  rw [hc]

variable {M} in
/-- **Where the columns ignore the nonce, the honest leaf digests read no counter.** -/
theorem honestDigest_congr_counters {E : (j : ι) → (M.comp j).Encoder} (hc : ColsIgnoreNonce E)
    (prv : CausalProver (withGrindingP P γ) t X) (x : X) (ν : M.Pos → MerkleSalt kN)
    (h : Query k kN kS L → Out k e)
    (ρ : ChIdx (withGrindingP P γ) t → Out k e) (J J' : ChIdx (withGrindingP P γ) t → ℕ) :
    honestDigest E prv x ν h ρ J = honestDigest E prv x ν h ρ J' := by
  funext q
  simp only [honestDigest, honestMsg]
  rw [hc, hc]

/-- **The one-proof bound** `η H` of the composite: key collision over every attempt of the search
(`keyCollisionBound`), overrun, the HVZK error `δ`, and one leaf distance per position. -/
noncomputable def oneProofBound (δ : ℝ≥0) (H : Bits (queryBits k kN kS L) → XOut k e) : ℝ :=
  M.keyCollisionBound.toReal + M.overrun.toReal + δ +
    Fintype.card M.Pos * SPBCS.leafMax (fun b => outEquiv k e (H b))

/-- **The zero-knowledge error of the composite** at the HVZK error `δ`, `t` queries and `Q`
proof queries: `4Qt/2^(4kS) + Q(Q - 1)/2^(8kS) + Q · (keyCollisionBound + overrun + δ +
|Pos| · SPBCS.leafBound k kN L)`. -/
noncomputable def zkError (δ : ℝ≥0) (tq Q : ℕ) : ℝ :=
  4 * Q * tq / 2 ^ (4 * kS) + Q * (Q - 1) / 2 ^ (8 * kS) +
    Q * (M.keyCollisionBound.toReal + M.overrun.toReal + δ +
      Fintype.card M.Pos * SPBCS.leafBound k kN L)

section OneProof

variable {M} {E : (j : ι) → (M.comp j).Encoder} {V : X → FullTr (withGrindingP P γ) t → Bool}
  {Qs : ∀ x, M.IOPQueries V x} {MV : CausalViews (withGrindingP P γ) t} (VE : M.ViewEncoder E Qs MV)
  (H : Bits (queryBits k kN kS L) → XOut k e) (x : X)

/-- The leaf digests of `innerD`: honest at the opened positions (at the counters `J`), the drawn
digest elsewhere. -/
def mixDigest (prv₀ : CausalProver (withGrindingP P γ) t X) (ν : M.Pos → MerkleSalt kN)
    (d : M.Pos → Digest k) (ρ : ChIdx (withGrindingP P γ) t → Out k e)
    (J : ChIdx (withGrindingP P γ) t → ℕ) (q : M.Pos) : Digest k :=
  if q ∈ VE.posC x (M.chOfStreams ρ) then honestDigest E prv₀ x ν (chainOracle H) ρ J q else d q

end OneProof

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The average one-proof bound**: at most
`keyCollisionBound + overrun + δ + |Pos| · leafBound k kN L`. -/
theorem expect_oneProofBound_le (δ : ℝ≥0) :
    𝔼 H : Bits (queryBits k kN kS L) → XOut k e, M.oneProofBound δ H ≤
      M.keyCollisionBound.toReal + M.overrun.toReal + δ +
        Fintype.card M.Pos * SPBCS.leafBound k kN L := by
  have hleaf : 𝔼 H : Bits (queryBits k kN kS L) → XOut k e,
      SPBCS.leafMax (fun b => outEquiv k e (H b)) ≤ SPBCS.leafBound k kN L := by
    rw [show (𝔼 H : Bits (queryBits k kN kS L) → XOut k e,
          SPBCS.leafMax (fun b => outEquiv k e (H b))) =
        𝔼 h : Bits (queryBits k kN kS L) → Digest k × (Fin e → Byte),
          Finset.univ.sup' Finset.univ_nonempty fun col : Bytes L =>
            PMF.tvDist (digestLaw (Prod.fst ∘ h) fun ν : MerkleSalt kN => Query.toBits (.leaf ν col))
              (PMF.uniformOfFintype (Digest k)) from
      Fintype.expect_equiv (Equiv.arrowCongr (Equiv.refl _) ((outEquiv k e).trans Out.equivProd))
        (fun H => SPBCS.leafMax (fun b => outEquiv k e (H b))) _ fun H => rfl]
    have hN : (Fintype.card (MerkleSalt kN) : ℝ) = 2 ^ (8 * kN) := by
      rw [show Fintype.card (MerkleSalt kN) = 2 ^ (8 * kN) from Out.card_digest]
      push_cast
      ring
    have hY : (Fintype.card (Digest k) : ℝ) = 2 ^ (8 * k) := by
      rw [Out.card_digest]
      push_cast
      ring
    have h := expect_sup'_tvDist_digestLaw_fst_le (X := Bits (queryBits k kN kS L)) (Y := Digest k)
      (Z := Fin e → Byte) (N := MerkleSalt kN) (C := Bytes L)
      (e := fun (col : Bytes L) (ν : MerkleSalt kN) => Query.toBits (Query.leaf ν col : Query k kN kS L))
      (fun c => fun a b hab => by simpa using Query.toBits.injective hab)
    rw [hN, hY] at h
    exact h
  simp only [oneProofBound, Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
    ← Finset.mul_expect]
  gcongr

end

end GordieHowe.SPBCS

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM
open scoped ENNReal NNReal BigOperators

/-! ### Iterates of a causal map -/

section Iterate

variable {C β : Type*} (F : (C → β) → C → β) (rk : C → ℕ)

/-- **A map of functions on `C` is causal for the rank `rk`**: its value at `c` reads its argument
only at points of smaller rank. -/
def RankCausal : Prop :=
  ∀ ρ ρ' c, (∀ j, rk j < rk c → ρ j = ρ' j) → F ρ c = F ρ' c

variable {F rk}

/-- **The iterates of a causal map agree at a point after more steps than its rank.** -/
theorem RankCausal.iterate_apply_eq (hF : RankCausal F rk) (ρ₀ : C → β) (c : C) :
    ∀ m m', rk c < m → rk c < m' → F^[m] ρ₀ c = F^[m'] ρ₀ c := by
  induction hc : rk c using Nat.strong_induction_on generalizing c with
  | _ r ih =>
    intro m m' hm hm'
    obtain ⟨a, rfl⟩ : ∃ a, m = a + 1 := ⟨m - 1, by omega⟩
    obtain ⟨a', rfl⟩ : ∃ a', m' = a' + 1 := ⟨m' - 1, by omega⟩
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact hF _ _ c fun j hj => ih (rk j) (by omega) j rfl a a' (by omega) (by omega)

/-- **A causal map's iterate past every rank is a fixed point.** -/
theorem RankCausal.iterate_fixed (hF : RankCausal F rk) (ρ₀ : C → β) {N : ℕ}
    (hN : ∀ c, rk c < N) : F^[N] ρ₀ = F (F^[N] ρ₀) := by
  funext c
  rw [← Function.iterate_succ_apply' F N ρ₀]
  exact hF.iterate_apply_eq ρ₀ c N (N + 1) (hN c) (by have := hN c; omega)

/-- **A causal map has only one fixed point**: its iterate past every rank. -/
theorem RankCausal.eq_iterate (hF : RankCausal F rk) (ρ₀ : C → β) {N : ℕ} (hN : ∀ c, rk c < N)
    {ρ : C → β} (hρ : ∀ c, ρ c = F ρ c) : ρ = F^[N] ρ₀ := by
  funext c
  induction hc : rk c using Nat.strong_induction_on generalizing c with
  | _ r ih =>
    rw [hρ c, congrFun (hF.iterate_fixed ρ₀ hN) c]
    exact hF _ _ c fun j hj => ih (rk j) (by omega) j rfl

end Iterate

variable {ι : Type} {k kN kS L e : ℕ} {t : SPTerm ι}

section

variable {Mg : Merges t} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {X : Type}
  (M : SPBCS Mg P X k kN kS L e)

/-! ### Well-formed chain inputs -/

section WF

variable {M}

/-- **The chain input of a round on full well-formed chains is well formed.** -/
theorem wf_roundContent_of {ss : SaltedStatement kS X} {chs : M.Chains} (fs : Mg.Site → Digest k)
    (hwf : ∀ q, chainWF (P q.label) (chs q)) (hlen : ∀ q, (chs q).length = n q.label)
    {p : t.Leaf} {l : M.Items p} (hl : chainWF (P p.label) l) (hll : l.length < n p.label) :
    (roundContent ss chs fs p l).WF n fun j => chainWF (P j) :=
  .round (Content.viewWF_view _ (fun q _ => hwf q) (fun q _ => hlen q) fs) hl hll

/-- **The final input of a branch on full well-formed chains is well formed.** -/
theorem wf_finalContent_of {ss : SaltedStatement kS X} {chs : M.Chains} (fs : Mg.Site → Digest k)
    (hwf : ∀ q, chainWF (P q.label) (chs q)) (hlen : ∀ q, (chs q).length = n q.label)
    (s : Mg.Site) : (finalContent ss chs fs s).WF n fun j => chainWF (P j) :=
  .final (Content.viewWF_view _ (fun q _ => hwf q) (fun q _ => hlen q) fs)

end WF

/-! ### The keys of the built chains -/

section Build

variable (h : Query k kN kS L → Out k e) (ss : SaltedStatement kS X)
  (ρ : ChIdx P t → Out k e) (wr : M.RootWriteFn) (ld : M.Pos → Digest k)

/-- **The built chains** of all leaves (`SPBCS.buildLeaf`, full length). -/
def buildChains : M.Chains := fun q => M.buildLeaf h ρ wr ld q (n q.label)

/-- **The final digests of the built chains**: the solution of their equation. -/
def buildFinals : Mg.Site → Digest k := M.finalsWith h ss (M.buildChains h ρ wr ld)

/-- **The key of challenge `c` on the built chains**: the digest of its chain input, with the
built chains and the built final digests. -/
def buildKey (c : ChIdx P t) : Digest k :=
  M.key h ss (M.buildChains h ρ wr ld) (M.buildFinals h ss ρ wr ld) c.leaf
    (M.buildLeaf h ρ wr ld c.leaf c.idx.1)

/-- **The built assignment list**: each challenge's stream at the `xof` input of its key on the
built chains and the salt, in global round order. -/
def buildAssign : List (Assignment (Query k kN kS L) (Out k e)) :=
  (SPBCS.chList P t).map fun c => ⟨.xof (M.buildKey h ss ρ wr ld c) ss.salt, ρ c⟩

theorem chainWF_buildChains (q : t.Leaf) : chainWF (P q.label) (M.buildChains h ρ wr ld q) :=
  M.chainWF_buildLeaf h ρ wr ld q le_rfl

theorem length_buildChains (q : t.Leaf) : (M.buildChains h ρ wr ld q).length = n q.label :=
  M.length_buildLeaf h ρ wr ld q _

/-- **The built chains have a write at every prover round.** -/
theorem writesAll_buildChains : M.WritesAll (M.buildChains h ρ wr ld) := by
  intro p i
  rw [buildChains, M.buildLeaf_getElem? h ρ wr ld p _ i.1.1 i.1.2]
  unfold SPBCS.buildItem
  rw [dite_eq_left i.1.2, dite_eq_left i.2]
  exact ⟨_, rfl⟩

/-- **The chain input of a challenge on the built chains is well formed.** -/
theorem wf_buildRound (fs : Mg.Site → Digest k) (c : ChIdx P t) :
    (roundContent ss (M.buildChains h ρ wr ld) fs c.leaf (M.buildLeaf h ρ wr ld c.leaf c.idx.1)).WF n
      fun j => chainWF (P j) :=
  wf_roundContent_of fs (M.chainWF_buildChains h ρ wr ld) (M.length_buildChains h ρ wr ld)
    (M.chainWF_buildLeaf h ρ wr ld _ c.idx.1.2.le) (by rw [SPBCS.length_buildLeaf]; exact c.idx.1.2)

/-- **A final input on the built chains is well formed.** -/
theorem wf_buildFinal (fs : Mg.Site → Digest k) (s : Mg.Site) :
    (finalContent ss (M.buildChains h ρ wr ld) fs s).WF n fun j => chainWF (P j) :=
  wf_finalContent_of fs (M.chainWF_buildChains h ρ wr ld) (M.length_buildChains h ρ wr ld) s

variable {h₁ h₂ : Query k kN kS L → Out k e}

/-- The built chains read the oracle only at `leaf` and `node` queries. -/
theorem buildChains_congr (hleaf : ∀ a b, h₁ (.leaf a b) = h₂ (.leaf a b))
    (hnode : ∀ l r, h₁ (.node l r) = h₂ (.node l r)) :
    M.buildChains h₁ ρ wr ld = M.buildChains h₂ ρ wr ld :=
  funext fun q => M.buildLeaf_congr hleaf hnode ρ wr ld q _

/-- **A built key reads the oracle only at `leaf` and `node` queries and at `transcript` queries
of its salt.** -/
theorem buildKey_congr (hleaf : ∀ a b, h₁ (.leaf a b) = h₂ (.leaf a b))
    (hnode : ∀ l r, h₁ (.node l r) = h₂ (.node l r))
    (htr : ∀ b, M.querySalt (.transcript b) = some ss.salt → h₁ (.transcript b) = h₂ (.transcript b))
    (c : ChIdx P t) :
    M.buildKey h₁ ss ρ wr ld c = M.buildKey h₂ ss ρ wr ld c := by
  have hch := M.buildChains_congr ρ wr ld hleaf hnode
  have hfin : M.buildFinals h₁ ss ρ wr ld = M.buildFinals h₂ ss ρ wr ld := by
    unfold buildFinals
    rw [hch]
    exact finalsWith_congr_oracle fun fs s => htr _ (by
      rw [M.querySalt_transcript_encode (M.wf_buildFinal h₂ ss ρ wr ld fs s)]
      rfl)
  unfold buildKey key
  rw [hch, hfin, M.buildLeaf_congr hleaf hnode, htr _ (by
    rw [M.querySalt_transcript_encode (M.wf_buildRound h₂ ss ρ wr ld _ c)]
    rfl)]

end Build

/-! ### Bounded built proofs -/

variable {M} in
/-- A built proof whose opened leaves number at most `B` is bounded by `B` when every tree has at
most `B` leaves. -/
theorem bounded_buildProof (h : Query k kN kS L → Out k e) (σ : FiatShamirSalt kS) (wr : M.RootWriteFn)
    (ld : M.Pos → Digest k) (ops : List (MerkleLeaf kN L)) (ps : List M.Pos) {B : ℕ}
    (hops : ops.length ≤ B) (hleaves : ∀ (p : t.Leaf) i τ, (M.comp p.label).nLeaves i τ ≤ B) :
    M.Bounded B (M.buildProof h σ wr ld ops ps) := by
  refine ⟨hops, fun τ => ?_⟩
  simp only [SPBCS.buildProof, List.length_map]
  refine M.opening.length_sibs_le (fun j hj => ?_) ?_ (hleaves _ _ _)
  · obtain ⟨⟨j', a⟩, hm, rfl⟩ := List.mem_map.1 hj
    exact M.lt_of_mem_openedIn hm
  · rw [List.length_map]
    exact (M.length_openedIn_le τ ps ops).trans hops

end

/-! ## The honest prover with grinding -/

section

variable {Mg : Merges t} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {γ : GrindRoles n}
  {X : Type} (M : SPBCS Mg (withGrindingP P γ) X k kN kS L e)

/-! ### The honest proof -/

section Honest

variable [∀ j i, Nonempty ((P j).Challenge i)]
variable {M} (G : Internal.GrindSearch M) (E : (j : ι) → (M.comp j).Encoder)
  (prv : CausalProver (withGrindingP P γ) t X) (x : X) (ν : M.Pos → MerkleSalt kN)
  (σ : FiatShamirSalt kS) (h : Query k kN kS L → Out k e)

/-- **A built key of the honest prover is causal in the streams and the counters**: the key of
challenge `c` reads only the streams of the challenges before it in global round order and the
counters of the challenges up to it. -/
theorem buildKey_honest_congr (ss : SaltedStatement kS X)
    {ρ ρ' : ChIdx (withGrindingP P γ) t → Out k e} {J J' : ChIdx (withGrindingP P γ) t → ℕ}
    (c : ChIdx (withGrindingP P γ) t)
    (hρ : ∀ j : ChIdx (withGrindingP P γ) t, SPBCS.gIdx j < SPBCS.gIdx c → ρ j = ρ' j)
    (hJ : ∀ j : ChIdx (withGrindingP P γ) t, SPBCS.gIdx j ≤ SPBCS.gIdx c → J j = J' j) :
    M.buildKey h ss ρ (SPBCS.honestWrite' E prv x ρ J)
        (SPBCS.honestDigest E prv x ν h ρ J) c =
      M.buildKey h ss ρ' (SPBCS.honestWrite' E prv x ρ' J')
        (SPBCS.honestDigest E prv x ν h ρ' J') c := by
  have hbefore : ∀ q : t.Leaf, q.Before c.leaf →
      M.buildChains h ρ (SPBCS.honestWrite' E prv x ρ J)
          (SPBCS.honestDigest E prv x ν h ρ J) q =
        M.buildChains h ρ' (SPBCS.honestWrite' E prv x ρ' J')
          (SPBCS.honestDigest E prv x ν h ρ' J') q := fun q hq => by
    have := Leaf.Before.off_add_le n hq
    have := c.idx.1.2
    exact SPBCS.buildLeaf_honest_congr E prv x ν h q _
      (fun j hj => hρ j (by unfold SPBCS.gIdx at hj ⊢; omega))
      fun j hj => hJ j (by unfold SPBCS.gIdx at hj ⊢; omega)
  unfold buildKey
  rw [SPBCS.buildLeaf_honest_congr E prv x ν h c.leaf c.idx.1 (fun j hj => hρ j hj)
    fun j hj => hJ j hj]
  refine congrFun (key_congr (fun q hq => hbefore q hq.1) fun s hs => ?_) _
  exact finalsWith_congr_of_hides hbefore hs

/-- **Attempt `j` at challenge `c`**: the oracle at the `xof` input of the built key of `c` at the
streams `ρ`, the counters `J` with `c`'s set to `j` (for the writes and the leaf digests), and the
salt. -/
def attemptOut (ρ : ChIdx (withGrindingP P γ) t → Out k e) (J : ChIdx (withGrindingP P γ) t → ℕ)
    (c : ChIdx (withGrindingP P γ) t) (j : ℕ) : Out k e :=
  h (.xof (M.buildKey h ⟨σ, x⟩ ρ (SPBCS.honestWrite' E prv x ρ (Function.update J c j))
    (SPBCS.honestDigest E prv x ν h ρ (Function.update J c j)) c) σ)

/-- **The key of attempt `j` at challenge `c`**: the built key of `c` at the streams `ρ` and the
counters `J` with `c`'s set to `j`, the input of the attempt's `xof` query (`attemptOut_eq`). -/
def attemptKey (ρ : ChIdx (withGrindingP P γ) t → Out k e) (J : ChIdx (withGrindingP P γ) t → ℕ)
    (c : ChIdx (withGrindingP P γ) t) (j : ℕ) : Digest k :=
  M.buildKey h ⟨σ, x⟩ ρ (SPBCS.honestWrite' E prv x ρ (Function.update J c j))
    (SPBCS.honestDigest E prv x ν h ρ (Function.update J c j)) c

/-- **An attempt is the oracle at the `xof` input of its key.** -/
theorem attemptOut_eq (ρ : ChIdx (withGrindingP P γ) t → Out k e)
    (J : ChIdx (withGrindingP P γ) t → ℕ) (c : ChIdx (withGrindingP P γ) t) (j : ℕ) :
    attemptOut E prv x ν σ h ρ J c j = h (.xof (attemptKey E prv x ν σ h ρ J c j) σ) :=
  rfl

/-- **An attempt is causal**: it reads the streams and the counters of the challenges before
its own. -/
theorem attemptOut_congr {ρ ρ' : ChIdx (withGrindingP P γ) t → Out k e}
    {J J' : ChIdx (withGrindingP P γ) t → ℕ} (c : ChIdx (withGrindingP P γ) t)
    (hρ : ∀ j : ChIdx (withGrindingP P γ) t, SPBCS.gIdx j < SPBCS.gIdx c → ρ j = ρ' j)
    (hJ : ∀ j : ChIdx (withGrindingP P γ) t, SPBCS.gIdx j < SPBCS.gIdx c → J j = J' j) (j : ℕ) :
    attemptOut E prv x ν σ h ρ J c j = attemptOut E prv x ν σ h ρ' J' c j := by
  have hJ' : ∀ d : ChIdx (withGrindingP P γ) t, SPBCS.gIdx d ≤ SPBCS.gIdx c →
      Function.update J c j d = Function.update J' c j d := fun d hd => by
    by_cases hdc : d = c
    · subst hdc
      simp
    · rw [Function.update_of_ne hdc, Function.update_of_ne hdc]
      exact hJ d (lt_of_le_of_ne hd fun he => hdc (gIdx_injective he))
  unfold attemptOut
  rw [buildKey_honest_congr E prv x ν h _ c hρ hJ']

/-- **The attempt the honest search takes at challenge `c`** among the answers `att`: the first
attempt `j < attempts c` whose answer passes `okAt c`, else the last (`searchIndex`;
`BasicTranscript::grind`, `lib/random/transcript.h:400-440`), with its counter. -/
def searchAttempt (c : ChIdx (withGrindingP P γ) t) (att : ℕ → Out k e) : Attempt k e :=
  ⟨att (searchIndex (M.attempts c) fun j => G.okAt c (att j)),
    searchIndex (M.attempts c) fun j => G.okAt c (att j)⟩

/-- **The key equation of the honest streams and counters**: at challenge `c`, the attempt the
honest search takes (`searchAttempt`) among the attempts `j < attempts c` (`attemptOut`). -/
def keyStep (a : ChIdx (withGrindingP P γ) t → Attempt k e) (c : ChIdx (withGrindingP P γ) t) :
    Attempt k e :=
  searchAttempt G c (attemptOut E prv x ν σ h (fun d => (a d).stream) (fun d => (a d).counter) c)

theorem rankCausal_keyStep : RankCausal (keyStep G E prv x ν σ h) SPBCS.gIdx :=
  fun a a' c ha => congrArg (searchAttempt G c) (funext fun j =>
    attemptOut_congr E prv x ν σ h c (fun d hd => by rw [ha d hd]) (fun d hd => by rw [ha d hd]) j)

/-- **The honest attempts**: the solution of the key equation, the equation iterated once per
round. -/
def honestState : ChIdx (withGrindingP P γ) t → Attempt k e :=
  (keyStep G E prv x ν σ h)^[t.size n] fun _ => ⟨SPBCS.defaultOut, 0⟩

/-- **The honest streams**: the stream of the attempt the honest search takes at each challenge. -/
def honestStreams (c : ChIdx (withGrindingP P γ) t) : Out k e :=
  (honestState G E prv x ν σ h c).stream

/-- **The honest counters**: the counter of the attempt the honest search takes at each
challenge (`0` at a challenge with one attempt). -/
def honestCounters (c : ChIdx (withGrindingP P γ) t) : ℕ := (honestState G E prv x ν σ h c).counter

/-- **The honest attempts solve the key equation.** -/
theorem honestState_eq (c : ChIdx (withGrindingP P γ) t) :
    honestState G E prv x ν σ h c = keyStep G E prv x ν σ h (honestState G E prv x ν σ h) c :=
  congrFun ((rankCausal_keyStep G E prv x ν σ h).iterate_fixed _ SPBCS.gIdx_lt_size) c

/-- **The honest counter of challenge `c` is the counter the honest search takes** among the
attempts at the honest streams and counters. -/
theorem honestCounters_eq (c : ChIdx (withGrindingP P γ) t) :
    honestCounters G E prv x ν σ h c = searchIndex (M.attempts c) fun j =>
      G.okAt c (attemptOut E prv x ν σ h (honestStreams G E prv x ν σ h)
        (honestCounters G E prv x ν σ h) c j) :=
  congrArg Attempt.counter (honestState_eq G E prv x ν σ h c)

/-- **The honest stream of challenge `c` is the attempt at its honest counter.** -/
theorem honestStreams_eq (c : ChIdx (withGrindingP P γ) t) :
    honestStreams G E prv x ν σ h c = attemptOut E prv x ν σ h (honestStreams G E prv x ν σ h)
      (honestCounters G E prv x ν σ h) c (honestCounters G E prv x ν σ h c) := by
  have hs := congrArg Attempt.stream (honestState_eq G E prv x ν σ h c)
  rw [honestCounters_eq]
  exact hs

/-- **The honest attempts are the only solution of the key equation.** -/
theorem eq_honestState {a : ChIdx (withGrindingP P γ) t → Attempt k e}
    (ha : ∀ c, a c = keyStep G E prv x ν σ h a c) : a = honestState G E prv x ν σ h :=
  (rankCausal_keyStep G E prv x ν σ h).eq_iterate _ SPBCS.gIdx_lt_size ha

/-- **The honest chains**: the built chains at the honest streams, writes and leaf digests. -/
def honestBuiltChains : M.Chains :=
  M.buildChains h (honestStreams G E prv x ν σ h)
    (SPBCS.honestWrite' E prv x (honestStreams G E prv x ν σ h) (honestCounters G E prv x ν σ h))
    (SPBCS.honestDigest E prv x ν h (honestStreams G E prv x ν σ h)
      (honestCounters G E prv x ν σ h))

/-- The honest queried positions: the query phase's positions on the honest chains at the
challenges read from the honest streams. -/
def honestBuiltPos {V : X → FullTr (withGrindingP P γ) t → Bool} (Q : M.IOPQueries V x) :
    List M.Pos :=
  Q.pos (honestBuiltChains G E prv x ν σ h) (M.chOfStreams (honestStreams G E prv x ν σ h))

/-- **The honest proof of the spBCS compiler** (paper `prot:generalized-bcs`): the built
proof at the honest streams, counters, writes and leaf digests, with the honest leaves opened at
the queried positions. -/
def honestProof {V : X → FullTr (withGrindingP P γ) t → Bool} (Q : M.IOPQueries V x) :
    M.NIProof :=
  M.buildProof h σ
    (SPBCS.honestWrite' E prv x (honestStreams G E prv x ν σ h) (honestCounters G E prv x ν σ h))
    (SPBCS.honestDigest E prv x ν h (honestStreams G E prv x ν σ h)
      (honestCounters G E prv x ν σ h))
    (SPBCS.honestOpened E prv x ν (honestStreams G E prv x ν σ h) (honestCounters G E prv x ν σ h)
      (honestBuiltPos G E prv x ν σ h Q))
    (honestBuiltPos G E prv x ν σ h Q)

variable {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x}

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The honest proof at the positions of the view law.** -/
theorem honestProof_eq_buildProof {MV : CausalViews (withGrindingP P γ) t} (VE : M.ViewEncoder E Qs MV) :
    honestProof G E prv x ν σ h (Qs x) =
      M.buildProof h σ
        (SPBCS.honestWrite' E prv x (honestStreams G E prv x ν σ h)
          (honestCounters G E prv x ν σ h))
        (SPBCS.honestDigest E prv x ν h (honestStreams G E prv x ν σ h)
          (honestCounters G E prv x ν σ h))
        (SPBCS.honestOpened E prv x ν (honestStreams G E prv x ν σ h)
          (honestCounters G E prv x ν σ h)
          (VE.posC x (M.chOfStreams (honestStreams G E prv x ν σ h))))
        (VE.posC x (M.chOfStreams (honestStreams G E prv x ν σ h))) := by
  rw [honestProof, honestBuiltPos, honestBuiltChains,
    VE.pos_eq x _ _ (M.writesAll_buildChains _ _ _ _)]

/-! #### Locality in the salt -/

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- The honest leaf digests read the oracle only at `leaf` queries. -/
theorem honestDigest_congr_leaf {h' : Query k kN kS L → Out k e}
    (hleaf : ∀ a b, h (.leaf a b) = h' (.leaf a b)) :
    SPBCS.honestDigest E prv x ν h = SPBCS.honestDigest E prv x ν h' := by
  funext ρ J q
  simp only [SPBCS.honestDigest, MerkleTree.leafDigest, hleaf]

variable {h} in
omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The key equation reads the oracle only on the salt's slice and on salt-free queries.** -/
theorem keyStep_congr_slice {h' : Query k kN kS L → Out k e}
    (hh : AgreeOnSlice M.querySalt σ h h') :
    keyStep G E prv x ν σ h = keyStep G E prv x ν σ h' := by
  have hleaf : ∀ a b, h (.leaf a b) = h' (.leaf a b) := fun a b => hh _ (Or.inl rfl)
  have hnode : ∀ l r, h (.node l r) = h' (.node l r) := fun l r => hh _ (Or.inl rfl)
  have hd := honestDigest_congr_leaf E prv x ν h hleaf
  funext a c
  simp only [keyStep]
  congr 1
  funext j
  unfold attemptOut
  rw [hd, M.buildKey_congr _ _ _ _ hleaf hnode (fun b hb => hh _ (Or.inr hb)) c]
  exact hh _ (Or.inr rfl)

variable {h} in
omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The honest state reads the oracle only on the salt's slice and on salt-free queries.** -/
theorem honestState_congr_slice {h' : Query k kN kS L → Out k e}
    (hh : AgreeOnSlice M.querySalt σ h h') :
    honestState G E prv x ν σ h = honestState G E prv x ν σ h' := by
  unfold honestState
  rw [keyStep_congr_slice G E prv x ν σ hh]

variable {h} in
omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The honest proof reads the oracle only on its salt's slice and on salt-free queries.** -/
theorem honestProof_congr_salt {h' : Query k kN kS L → Out k e} (Q : M.IOPQueries V x)
    (hh : AgreeOnSlice M.querySalt σ h h') :
    honestProof G E prv x ν σ h Q = honestProof G E prv x ν σ h' Q := by
  have hleaf : ∀ a b, h (.leaf a b) = h' (.leaf a b) := fun a b => hh _ (Or.inl rfl)
  have hnode : ∀ l r, h (.node l r) = h' (.node l r) := fun l r => hh _ (Or.inl rfl)
  have hd := honestDigest_congr_leaf E prv x ν h hleaf
  have hst := honestState_congr_slice G E prv x ν σ hh
  have hs : honestStreams G E prv x ν σ h = honestStreams G E prv x ν σ h' := by
    funext c
    simp only [honestStreams, hst]
  have hJ : honestCounters G E prv x ν σ h = honestCounters G E prv x ν σ h' := by
    funext c
    simp only [honestCounters, hst]
  have hch : ∀ ρ wr ld, M.buildChains h ρ wr ld = M.buildChains h' ρ wr ld := fun ρ wr ld =>
    M.buildChains_congr ρ wr ld hleaf hnode
  simp only [honestProof, honestBuiltPos, honestBuiltChains, hs, hJ, hd, hch,
    M.buildProof_congr hleaf hnode]

end Honest

/-! ### The honest spBCS prover is the built proof

The honest prover `Internal.prove` (`GordieHowe/SPBCS/Complete.lean`), whose oracle queries form one adaptive
strategy over the query slots, is the built honest proof `honestProof`: its chains at any counters
are the built chains at the streams of its run (`chainW_honest_eq`), so the streams and counters
the search takes on its answers solve the key equation (`runState_eq`) and are the honest
attempts (`runState_eq_honestState`). -/

section Bridge

variable [∀ j i, Nonempty ((P j).Challenge i)] {M} (G : Internal.GrindSearch M)
  (E : (j : ι) → (M.comp j).Encoder) (prv : CausalProver (withGrindingP P γ) t X) (x : X)
  (ν : M.Pos → MerkleSalt kN) (σ : FiatShamirSalt kS) (h : Query k kN kS L → Out k e)

/-- **The attempts of the honest prover's run**: at each challenge, the stream and the counter
the search takes on the honest answers (`streamW`, `cntW`). -/
noncomputable def runState (c : ChIdx (withGrindingP P γ) t) : Attempt k e :=
  ⟨streamW G (answers G prv x σ E ν h) c, cntW G (answers G prv x σ E ν h) c⟩

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The honest challenges are read from the streams of the run.** -/
theorem chOfW_answers :
    chOfW G (answers G prv x σ E ν h) = M.chOfStreams (streamW G (answers G prv x σ E ν h)) := rfl

/-- **The honest prover's chains at the counters `J` are the built chains** at the streams of its
run and the counters `J`. -/
theorem chainW_honest_eq (J : ChIdx (withGrindingP P γ) t → ℕ) (p : t.Leaf) : ∀ r,
    chainW G prv x (SPBCS.honestWrite E ν h) (answers G prv x σ E ν h) J p r =
      M.buildLeaf h (streamW G (answers G prv x σ E ν h))
        (SPBCS.honestWrite' E prv x (streamW G (answers G prv x σ E ν h)) J)
        (SPBCS.honestDigest E prv x ν h (streamW G (answers G prv x σ E ν h)) J) p r
  | 0 => rfl
  | r + 1 => by
    rw [chainW, SPBCS.buildLeaf, chainW_honest_eq J p r]
    congr 2
    unfold itemW SPBCS.buildItem
    split_ifs with hr hd
    · rw [chOfW_answers]
      exact congrArg (fun w => (Item.write ⟨⟨⟨r, hr⟩, hd⟩, w⟩ : Item k (M.comp p.label).W))
        (SPBCS.honestWrite_eq E prv x ν h _ J p ⟨⟨r, hr⟩, hd⟩)
    · rfl
    · rfl

theorem chsW_honest_eq :
    chsW G prv x (SPBCS.honestWrite E ν h) (answers G prv x σ E ν h) =
      M.buildChains h (streamW G (answers G prv x σ E ν h))
        (SPBCS.honestWrite' E prv x (streamW G (answers G prv x σ E ν h))
          (cntW G (answers G prv x σ E ν h)))
        (SPBCS.honestDigest E prv x ν h (streamW G (answers G prv x σ E ν h))
          (cntW G (answers G prv x σ E ν h))) :=
  funext fun p => chainW_honest_eq G E prv x ν σ h _ p _

/-- **Attempt `j` of the honest prover's run is the built attempt** (`attemptOut`) at the streams
and counters of its run: the chain inputs of the attempt read the chains of the leaves before
`c`'s, which no counter of `c` reaches, and `c`'s own chain at `c`'s counter set to `j`. -/
theorem attemptOut_runState (c : ChIdx (withGrindingP P γ) t) {j : ℕ} (hj : j < M.attempts c) :
    attemptOut E prv x ν σ h (streamW G (answers G prv x σ E ν h))
        (cntW G (answers G prv x σ E ν h)) c j =
      attemptSeq (M.attW (answers G prv x σ E ν h) c) j := by
  set ws := answers G prv x σ E ν h
  set ρ := streamW G ws
  set Jj := Function.update (cntW G ws) c j
  -- the full chains of the leaves before `c`'s do not read `c`'s counter
  have hbefore : ∀ q : t.Leaf, q.Before c.leaf →
      chsW G prv x (SPBCS.honestWrite E ν h) ws q =
        M.buildChains h ρ (SPBCS.honestWrite' E prv x ρ Jj)
          (SPBCS.honestDigest E prv x ν h ρ Jj) q :=
    fun q hq => by
      have hne : q ≠ c.leaf := fun he => by
        have := Leaf.Before.off_add_le n hq
        have := c.idx.1.2
        subst he
        omega
      rw [buildChains, ← chainW_honest_eq G E prv x ν σ h Jj q]
      exact chainW_congr G prv x _ q (fun _ _ => rfl) _ (fun _ _ => rfl) fun d _ =>
        (Function.update_of_ne (fun he => hne (congrArg ChIdx.leaf he)) _ _).symm
  have hatt : M.attW ws c ⟨j, hj⟩ = h (.xof (M.key h ⟨σ, x⟩
      (chsW G prv x (SPBCS.honestWrite E ν h) ws) (M.fsW ws) c.leaf
      (chainW G prv x (SPBCS.honestWrite E ν h) ws (slotCounters G ws c.leaf c.idx.1 j) c.leaf
        c.idx.1)) σ) :=
    attW_answersW G prv x σ (SPBCS.honestWrite E ν) h c ⟨j, hj⟩
  have hfs : M.fsW ws = M.finalsWith h ⟨σ, x⟩ (chsW G prv x (SPBCS.honestWrite E ν h) ws) :=
    (finalsWith_chsW G prv x σ (SPBCS.honestWrite E ν) h).symm
  rw [attemptSeq_of_lt _ hj, hatt, attemptOut, buildKey, slotCounters_eq_update G,
    chainW_honest_eq G E prv x ν σ h Jj]
  refine congrArg (fun d => h (.xof d σ)) (congrFun (key_congr (fun q hq => (hbefore q hq.1).symm)
    fun s hs => ?_) _)
  rw [hfs]
  exact (finalsWith_congr_of_hides hbefore hs).symm

/-- **The attempts of the honest prover's run solve the key equation.** -/
theorem runState_eq (c : ChIdx (withGrindingP P γ) t) :
    runState G E prv x ν σ h c = keyStep G E prv x ν σ h (runState G E prv x ν σ h) c := by
  set ws := answers G prv x σ E ν h
  have hatt : ∀ j < M.attempts c, attemptOut E prv x ν σ h
      (fun d => (runState G E prv x ν σ h d).stream)
      (fun d => (runState G E prv x ν σ h d).counter) c j = attemptSeq (M.attW ws c) j :=
    fun j hj => attemptOut_runState G E prv x ν σ h c hj
  have hidx : (searchIndex (M.attempts c) fun j => G.okAt c (attemptOut E prv x ν σ h
      (fun d => (runState G E prv x ν σ h d).stream)
      (fun d => (runState G E prv x ν σ h d).counter) c j)) = cntW G ws c :=
    searchIndex_congr fun j hj => by rw [hatt j hj]
  rw [keyStep, searchAttempt, hidx, hatt _ (cntW_lt G ws c)]
  rfl

/-- **The attempts of the honest prover's run are the honest attempts.** -/
theorem runState_eq_honestState : runState G E prv x ν σ h = honestState G E prv x ν σ h :=
  eq_honestState G E prv x ν σ h (runState_eq G E prv x ν σ h)

/-- **The honest spBCS prover is the built honest proof** (`honestProof`). -/
theorem prove_eq_honestProof {V : X → FullTr (withGrindingP P γ) t → Bool}
    (Q : M.IOPQueries V x) :
    Internal.prove G prv x σ E ν h Q = honestProof G E prv x ν σ h Q := by
  have hst := runState_eq_honestState G E prv x ν σ h
  have hρ : streamW G (answers G prv x σ E ν h) = honestStreams G E prv x ν σ h :=
    funext fun c => congrArg Attempt.stream (congrFun hst c)
  have hJ : cntW G (answers G prv x σ E ν h) = honestCounters G E prv x ν σ h :=
    funext fun c => congrArg Attempt.counter (congrFun hst c)
  have hch : honestCh G prv x σ E ν h = M.chOfStreams (honestStreams G E prv x ν σ h) := by
    rw [← hρ]
    rfl
  have hmsg : ∀ p i, honestMessage G prv x σ E ν h p i = M.honestMsg prv x
      (M.chOfStreams (honestStreams G E prv x ν σ h)) (honestCounters G E prv x ν σ h) p i :=
    fun p i => by
      unfold honestMessage
      rw [hch, show honestCnt G prv x σ E ν h = _ from hJ]
  have hchains : honestChains G prv x σ E ν h = honestBuiltChains G E prv x ν σ h := by
    unfold honestChains honestBuiltChains
    rw [chsW_honest_eq, hρ, hJ]
  have hpos : honestPos G prv x σ E ν h Q = honestBuiltPos G E prv x ν σ h Q := by
    unfold honestPos honestBuiltPos
    rw [hchains, hch]
  have hleaves : honestLeaves G prv x σ E ν h Q =
      SPBCS.honestOpened E prv x ν (honestStreams G E prv x ν σ h)
        (honestCounters G E prv x ν σ h) (honestBuiltPos G E prv x ν σ h Q) := by
    rw [honestLeaves, hpos, SPBCS.honestOpened]
    exact List.map_congr_left fun q _ => by
      rw [hmsg]
      exact SPBCS.leafFn_val E ν _ _ _ _ _
  simp only [Internal.prove, honestProof, SPBCS.buildProof, hleaves, hpos]
  congr 1
  · funext p i
    rw [hmsg, SPBCS.honestWrite_eq E prv x ν h]
  · funext τ
    simp only [MerkleFormat.path, MerkleTree.treeDigest, hmsg]
    rw [SPBCS.root_leafFn E prv x ν h]

end Bridge

/-! ### The prover of the game -/

section Prover

variable [∀ j i, Nonempty ((P j).Challenge i)] {M}

omit [∀ j i, Nonempty ((P j).Challenge i)] in
theorem bounded_honestProof (G : Internal.GrindSearch M) (E : (j : ι) → (M.comp j).Encoder)
    (prv : CausalProver (withGrindingP P γ) t X) (x : X)
    (ν : M.Pos → MerkleSalt kN) (σ : FiatShamirSalt kS)
        {V : X → FullTr (withGrindingP P γ) t → Bool}
    (Q : M.IOPQueries V x) (h : Query k kN kS L → Out k e) {B : ℕ}
    (hpos : ∀ chs ch, (Q.pos chs ch).length ≤ B)
    (hleaves : ∀ (p : t.Leaf) i τ, (M.comp p.label).nLeaves i τ ≤ B) :
    M.Bounded B (honestProof G E prv x ν σ h Q) :=
  bounded_buildProof _ _ _ _ _ _ (by rw [SPBCS.honestOpened, List.length_map]; exact hpos _ _)
    hleaves

variable (B : ℕ) [∀ j i, Fintype ((M.comp j).MessageWrite i)] {Wit R : Type} [Fintype R]
  [Nonempty R] (honest : Wit → R → CausalProver (withGrindingP P γ) t X)

variable (M) in
/-- **The prover of the zero-knowledge games, as a function of the quantum oracle**: `Internal.prove` at the
causal prover `honest w ρ`, the Merkle salts `ν` and the salt `σ`, against the oracle seen through
`H`, serialized into the response register. Its coins are uniform: the game lemmas of this file
draw them from `PMF.uniformOfFintype _`. It is the classical semantics of
the honest prover `niProver` serialized and run through `queryEncoding` (`toFn_encode_niProver`);
the game lemmas of this file are stated for it. -/
noncomputable def niProverZKM (G : Internal.GrindSearch M) (E : (j : ι) → (M.comp j).Encoder)
    {V : X → FullTr (withGrindingP P γ) t → Bool} (Qs : ∀ x, M.IOPQueries V x) :
    GordieHowe.NARG.ProverFn (Bits (queryBits k kN kS L)) (XOut k e) X Wit (M.Response B)
      (SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R)) where
  prove H x w a :=
    SPBCS.Internal.encodeTotal M B
      (Internal.prove G (honest w a.coins.iop) x a.salt E a.coins.merkleSalts (chainOracle H) (Qs x))

end Prover

/-! ### The attempts of the honest search

Zero knowledge reprograms the oracle at the `xof` input of every attempt of the honest search
(`BasicTranscript::grind`, `lib/random/transcript.h:400-440`: one `xof` query per nonce tried), so
the lazily sampled reply draws one stream per attempt (`AttIdx` at `M.attempts`) and reads the
streams and counters the search takes off them (`attStreams`, `attCounters`). -/

section Attempts

/-- **The attempts of the honest search of `M`**: `AttIdx` at the attempt counts `M.attempts`. -/
abbrev Att : Type := AttIdx (withGrindingP P γ) t M.attempts

/-- **There are at most `keyCount` attempts**: `∑ c, attempts c`, one per challenge and one per
further attempt, and the challenges number at most the rounds. -/
theorem card_att_le_keyCount : Fintype.card M.Att ≤ M.keyCount := by
  rw [card_attIdx, keyCount]
  have hch : Fintype.card (ChIdx (withGrindingP P γ) t) ≤ t.size n := by
    rw [Fintype.card_congr ChIdx.equivSigma, Fintype.card_sigma, size_eq_sum]
    exact Finset.sum_le_sum fun p _ =>
      (Fintype.card_subtype_le _).trans_eq (Fintype.card_fin _)
  have hsum : ∑ c : ChIdx (withGrindingP P γ) t, M.attempts c =
      ∑ c : ChIdx (withGrindingP P γ) t, (M.attempts c - 1) +
        Fintype.card (ChIdx (withGrindingP P γ) t) := by
    rw [Finset.card_univ.symm, Finset.card_eq_sum_ones, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun c _ => by have := M.attempts_pos c; omega
  omega

/-- **The key-collision term over the attempts is at most the key-collision bound.** -/
theorem keyCollision_card_att_le :
    SPBCS.keyCollision (Fintype.card M.Att) k ≤ M.keyCollisionBound :=
  keyCollision_mono M.card_att_le_keyCount k

variable [∀ j i, Nonempty ((P j).Challenge i)] {M} (G : Internal.GrindSearch M)

/-- **The stream of attempt `j` at challenge `c`** among the attempt streams `s`: the stream of
the attempt `⟨c, j⟩`, the default answer past the last attempt. -/
def attStream (s : M.Att → Out k e) (c : ChIdx (withGrindingP P γ) t) (j : ℕ) : Out k e :=
  if hj : j < M.attempts c then s ⟨c, ⟨j, hj⟩⟩ else SPBCS.defaultOut

/-- **The attempt the honest search takes at challenge `c`** among the attempt streams `s`
(`searchAttempt`; `BasicTranscript::grind`, `lib/random/transcript.h:400-440`). -/
def attState (s : M.Att → Out k e) (c : ChIdx (withGrindingP P γ) t) : Attempt k e :=
  searchAttempt G c (attStream s c)

/-- **The taken streams**: at each challenge, the stream of the attempt the search takes. -/
def attStreams (s : M.Att → Out k e) (c : ChIdx (withGrindingP P γ) t) : Out k e :=
  (attState G s c).stream

/-- **The taken counters**: at each challenge, the counter of the attempt the search takes. -/
def attCounters (s : M.Att → Out k e) (c : ChIdx (withGrindingP P γ) t) : ℕ :=
  (attState G s c).counter

omit [∀ j i, Nonempty ((P j).Challenge i)] in
theorem attCounters_lt (s : M.Att → Out k e) (c : ChIdx (withGrindingP P γ) t) :
    attCounters G s c < M.attempts c :=
  searchIndex_lt (M.attempts_pos c) _

/-- **The taken attempt** of challenge `c`. -/
def attTaken (s : M.Att → Out k e) (c : ChIdx (withGrindingP P γ) t) : M.Att :=
  ⟨c, ⟨attCounters G s c, attCounters_lt G s c⟩⟩

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The taken stream is the stream of the taken attempt.** -/
theorem attStreams_eq (s : M.Att → Out k e) (c : ChIdx (withGrindingP P γ) t) :
    attStreams G s c = s (attTaken G s c) := by
  change attStream s c (attCounters G s c) = _
  rw [attStream, dif_pos (attCounters_lt G s c)]
  rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The attempt the search takes at `c` reads only the attempts of `c`.** -/
theorem attState_congr {s s' : M.Att → Out k e} {c : ChIdx (withGrindingP P γ) t}
    (h : ∀ j, s ⟨c, j⟩ = s' ⟨c, j⟩) : attState G s c = attState G s' c := by
  have : attStream s c = attStream s' c := funext fun j => by
    unfold attStream
    split
    · exact h _
    · rfl
  rw [attState, attState, this]

end Attempts

/-! ### One proof on a fresh slice

The hybrid at one salt `σ` and fixed prover coins: the real reply `innerR`; the lazily sampled
reply `innerL`, one uniform stream per attempt of the search and the oracle reprogrammed at the
`xof` input of every attempt's key (`tvDist_innerR_innerL_le`, within `keyCollisionBound`); and
`innerD`, the digests of the unopened leaves uniform (`tvDist_innerL_innerD_le`, within one leaf
distance per position). -/

section OneProof

variable [∀ j i, Nonempty ((P j).Challenge i)]
variable {M} {E : (j : ι) → (M.comp j).Encoder} {V : X → FullTr (withGrindingP P γ) t → Bool}
  {Qs : ∀ x, M.IOPQueries V x} {MV : CausalViews (withGrindingP P γ) t} (VE : M.ViewEncoder E Qs MV) (G : Internal.GrindSearch M) (B : ℕ)
  [∀ j i, Fintype ((M.comp j).MessageWrite i)]
  (H : Bits (queryBits k kN kS L) → XOut k e) (x : X)

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
variable (M) in
/-- **The assignment list of the attempts**: at the `xof` input of the key of each attempt, its
stream `s a`, the attempts in order (`attList`). The key of attempt `⟨c, j⟩` is the built key of
`c` at the writes `wr` of the counters `J` with `c`'s set to `j`
(`BasicTranscript::grind`, `lib/random/transcript.h:400-440`). -/
def buildAssignAtt (h : Query k kN kS L → Out k e) (ss : SaltedStatement kS X)
    (s : M.Att → Out k e) (ρ : ChIdx (withGrindingP P γ) t → Out k e)
    (wr : (ChIdx (withGrindingP P γ) t → ℕ) → M.RootWriteFn) (ld : M.Pos → Digest k)
    (J : ChIdx (withGrindingP P γ) t → ℕ) : List (Assignment (Query k kN kS L) (Out k e)) :=
  (attList (withGrindingP P γ) t M.attempts).map fun a =>
    ⟨.xof (M.buildKey h ss ρ (wr (Function.update J a.1 a.2.1)) ld a.1) ss.salt, s a⟩

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
variable (M) in
/-- **The key of attempt `a` read at the counters `J`**: the chains and final digests at the
writes `wr J`, and the items of `a`'s leaf before `a`'s challenge at the writes of the counters
`J` with that challenge's set to `a`'s index. The simulator queries it once per attempt; at the
writes of the honest prover it is the built key of the attempt (`simKey_honestWrite`). The C++
hashes the transcript once per nonce (`BasicTranscript::grind`,
`lib/random/transcript.h:400-440`). -/
def simKey (h : Query k kN kS L → Out k e) (ss : SaltedStatement kS X)
    (ρ : ChIdx (withGrindingP P γ) t → Out k e)
    (wr : (ChIdx (withGrindingP P γ) t → ℕ) → M.RootWriteFn) (ld : M.Pos → Digest k)
    (J : ChIdx (withGrindingP P γ) t → ℕ) (a : M.Att) : Digest k :=
  M.key h ss (M.buildChains h ρ (wr J) ld) (M.buildFinals h ss ρ (wr J) ld) a.1.leaf
    (M.buildLeaf h ρ (wr (Function.update J a.1 a.2.1)) ld a.1.leaf a.1.idx.1)

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
variable (M) in
/-- **The simulator's assignment list of the attempts**: at the `xof` input of each attempt's key
read at the counters `J` (`simKey`), its stream `s a`, the attempts in order (`attList`). -/
def simAssignAtt (h : Query k kN kS L → Out k e) (ss : SaltedStatement kS X)
    (s : M.Att → Out k e) (ρ : ChIdx (withGrindingP P γ) t → Out k e)
    (wr : (ChIdx (withGrindingP P γ) t → ℕ) → M.RootWriteFn) (ld : M.Pos → Digest k)
    (J : ChIdx (withGrindingP P γ) t → ℕ) : List (Assignment (Query k kN kS L) (Out k e)) :=
  (attList (withGrindingP P γ) t M.attempts).map fun a =>
    ⟨.xof (M.simKey h ss ρ wr ld J a) ss.salt, s a⟩

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **At the honest writes the key of an attempt read at the counters is its built key**: the
chains of the leaves before the attempt's leaf and the final digests they hide do not read the
attempt's counter (`honestMsg_congr`). -/
theorem simKey_honestWrite (h : Query k kN kS L → Out k e) (ss : SaltedStatement kS X)
    (prv : CausalProver (withGrindingP P γ) t X) (ρ : ChIdx (withGrindingP P γ) t → Out k e)
    (ld : M.Pos → Digest k) (J : ChIdx (withGrindingP P γ) t → ℕ) (a : M.Att) :
    M.simKey h ss ρ (SPBCS.honestWrite' E prv x ρ) ld J a =
      M.buildKey h ss ρ (SPBCS.honestWrite' E prv x ρ (Function.update J a.1 a.2.1)) ld a.1 := by
  have hbefore : ∀ q : t.Leaf, q.Before a.1.leaf →
      M.buildChains h ρ (SPBCS.honestWrite' E prv x ρ J) ld q =
        M.buildChains h ρ (SPBCS.honestWrite' E prv x ρ (Function.update J a.1 a.2.1)) ld q :=
    fun q hq => M.buildLeaf_congr_wr h ρ ld q _ fun i _ => funext fun rts => by
      simp only [SPBCS.honestWrite']
      rw [M.honestMsg_congr prv x q i (fun _ _ => rfl) (fun _ _ => rfl) fun j _ => ?_]
      rw [Function.update_of_ne]
      intro he
      have hl : q = a.1.leaf := congrArg ChIdx.leaf he
      subst hl
      have := Leaf.Before.off_add_le n hq
      have := a.1.idx.1.2
      omega
  unfold simKey buildKey
  refine congrFun (key_congr (fun q hq => hbefore q hq.1) fun s hs => ?_) _
  exact finalsWith_congr_of_hides hbefore hs

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **At the honest writes the simulator's assignment list is the built one.** -/
theorem simAssignAtt_honestWrite (h : Query k kN kS L → Out k e) (ss : SaltedStatement kS X)
    (prv : CausalProver (withGrindingP P γ) t X) (s : M.Att → Out k e)
    (ρ : ChIdx (withGrindingP P γ) t → Out k e) (ld : M.Pos → Digest k)
    (J : ChIdx (withGrindingP P γ) t → ℕ) :
    M.simAssignAtt h ss s ρ (SPBCS.honestWrite' E prv x ρ) ld J =
      M.buildAssignAtt h ss s ρ (SPBCS.honestWrite' E prv x ρ) ld J :=
  List.map_congr_left fun a _ => by rw [simKey_honestWrite]

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The key of an attempt reads the oracle only at `leaf` and `node` queries and at
`transcript` queries of its salt.** -/
theorem simKey_congr {h₁ h₂ : Query k kN kS L → Out k e} (ss : SaltedStatement kS X)
    (hleaf : ∀ a b, h₁ (.leaf a b) = h₂ (.leaf a b))
    (hnode : ∀ l r, h₁ (.node l r) = h₂ (.node l r))
    (htr : ∀ b, M.querySalt (.transcript b) = some ss.salt →
      h₁ (.transcript b) = h₂ (.transcript b))
    (ρ : ChIdx (withGrindingP P γ) t → Out k e)
    (wr : (ChIdx (withGrindingP P γ) t → ℕ) → M.RootWriteFn) (ld : M.Pos → Digest k)
    (J : ChIdx (withGrindingP P γ) t → ℕ) (a : M.Att) :
    M.simKey h₁ ss ρ wr ld J a = M.simKey h₂ ss ρ wr ld J a := by
  have hch := M.buildChains_congr ρ (wr J) ld hleaf hnode
  have hfin : M.buildFinals h₁ ss ρ (wr J) ld = M.buildFinals h₂ ss ρ (wr J) ld := by
    unfold buildFinals
    rw [hch]
    exact finalsWith_congr_oracle fun fs s => htr _ (by
      rw [M.querySalt_transcript_encode (M.wf_buildFinal h₂ ss ρ (wr J) ld fs s)]
      rfl)
  have hwf := wf_roundContent_of (ss := ss) (M.buildFinals h₂ ss ρ (wr J) ld)
    (M.chainWF_buildChains h₂ ρ (wr J) ld) (M.length_buildChains h₂ ρ (wr J) ld)
    (M.chainWF_buildLeaf h₂ ρ (wr (Function.update J a.1 a.2.1)) ld _ a.1.idx.1.2.le)
    (by rw [SPBCS.length_buildLeaf]; exact a.1.idx.1.2)
  unfold simKey key
  rw [hch, hfin, M.buildLeaf_congr hleaf hnode, htr _ (by
    rw [M.querySalt_transcript_encode hwf]
    rfl)]

/-- **The reply for a built proof on `H` with the slice of `σ` answered by `F`**: the built proof
at the writes `wr J` (bounded), and that oracle reprogrammed at every attempt by its stream in `s`
(`buildAssignAtt`). -/
noncomputable def outBA (σ : FiatShamirSalt kS) (F : Bits (queryBits k kN kS L) → XOut k e)
    (s : M.Att → Out k e) (ρ : ChIdx (withGrindingP P γ) t → Out k e)
    (J : ChIdx (withGrindingP P γ) t → ℕ)
    (wr : (ChIdx (withGrindingP P γ) t → ℕ) → M.RootWriteFn) (ld : M.Pos → Digest k)
    (ops : List (MerkleLeaf kN L)) (ps : List M.Pos) :
    EnvReply (M.Response B) (Bits (queryBits k kN kS L) → XOut k e) :=
  let H' := replaceSlice M.saltOfBits σ H F
  ⟨some (SPBCS.Internal.encodeTotal M B (M.buildProof (chainOracle H') σ (wr J) ld ops ps)),
    H'.reprogram ((M.buildAssignAtt (chainOracle H') ⟨σ, x⟩ s ρ wr ld J).map fun qa =>
      ⟨Query.toBits qa.input, (outEquiv k e).symm qa.output⟩)⟩

/-- The honest reply on the slice `F` of `σ`. -/
noncomputable def realOut (σ : FiatShamirSalt kS) (prv₀ : CausalProver (withGrindingP P γ) t X)
    (ν : M.Pos → MerkleSalt kN) (F : Bits (queryBits k kN kS L) → XOut k e) :
    EnvReply (M.Response B) (Bits (queryBits k kN kS L) → XOut k e) :=
  let H' := replaceSlice M.saltOfBits σ H F
  ⟨some (SPBCS.Internal.encodeTotal M B (Internal.prove G prv₀ x σ E ν (chainOracle H') (Qs x))), H'⟩

variable (M) in
/-- **The draw of the lazily sampled reply**: a fresh slice and one stream per attempt of the
search. -/
@[ext]
structure AttDraw where
  /-- The fresh answers on the slice of the salt. -/
  slice : Bits (queryBits k kN kS L) → XOut k e
  /-- The stream of each attempt. -/
  atts : M.Att → Out k e

variable (M) in
/-- An attempt draw as its slice and its attempt streams. -/
def AttDraw.equivProd :
    M.AttDraw ≃ (Bits (queryBits k kN kS L) → XOut k e) × (M.Att → Out k e) where
  toFun d := (d.slice, d.atts)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] in
instance : Fintype M.AttDraw := Fintype.ofEquiv _ (AttDraw.equivProd M).symm

omit [∀ j i, Nonempty ((P j).Challenge i)] in
instance : Nonempty M.AttDraw :=
  ⟨⟨fun _ => Classical.arbitrary _, fun _ => Classical.arbitrary _⟩⟩

/-- **The taken streams of an attempt draw**: its slice and, at each challenge, the stream of the
attempt the search takes (`attStreams`). -/
def AttDraw.taken (d : M.AttDraw) : SPBCS.StreamDraw k kN kS L e (withGrindingP P γ) t :=
  ⟨d.slice, attStreams G d.atts⟩

/-- **The lazily sampled reply**: the honest proof built from the streams and counters the search
takes on the attempt streams of the draw `d`, and the slice of `d` reprogrammed at the key of
every attempt with its stream. -/
noncomputable def lazyOutA (σ : FiatShamirSalt kS) (prv₀ : CausalProver (withGrindingP P γ) t X)
    (ν : M.Pos → MerkleSalt kN) (d : M.AttDraw) :
    EnvReply (M.Response B) (Bits (queryBits k kN kS L) → XOut k e) :=
  outBA B H x σ d.slice d.atts (attStreams G d.atts) (attCounters G d.atts)
    (SPBCS.honestWrite' E prv₀ x (attStreams G d.atts))
    (SPBCS.honestDigest E prv₀ x ν (chainOracle H) (attStreams G d.atts) (attCounters G d.atts))
    (SPBCS.honestOpened E prv₀ x ν (attStreams G d.atts) (attCounters G d.atts)
      (VE.posC x (M.chOfStreams (attStreams G d.atts))))
    (VE.posC x (M.chOfStreams (attStreams G d.atts)))

variable {R : Type} [Fintype R] [Nonempty R] (prv : R → CausalProver (withGrindingP P γ) t X)

/-- `innerR`: the honest proof on `H` with the slice of `σ` answered by a uniform `F`. -/
noncomputable def innerR (σ : FiatShamirSalt kS) :
    PMF (EnvReply (M.Response B) (Bits (queryBits k kN kS L) → XOut k e)) :=
  (PMF.uniformOfFintype (FreshSlice (Bits (queryBits k kN kS L)) (XOut k e) (M.ProverCoins R))).map
    fun a => realOut (E := E) (Qs := Qs) G B H x σ (prv a.coins.iop) a.coins.merkleSalts a.slice

/-- `innerL`: the honest proof built from fresh uniform attempt streams. -/
noncomputable def innerL (σ : FiatShamirSalt kS) :
    PMF (EnvReply (M.Response B) (Bits (queryBits k kN kS L) → XOut k e)) :=
  (PMF.uniformOfFintype (M.ProverCoins R × M.AttDraw)).map
    fun a => lazyOutA VE G B H x σ (prv a.1.iop) a.1.merkleSalts a.2

variable (M) in
/-- **The draw of `innerD`**: the causal prover's coins, the attempt draw, and a Merkle salt and a
digest per position. -/
@[ext]
structure LeafDraw (R : Type) where
  /-- The causal prover's coins. -/
  iop : R
  /-- The attempt draw. -/
  draw : M.AttDraw
  /-- The Merkle salt and the digest of each position. -/
  leaves : M.Pos → MerkleSalt kN × Digest k

variable (M) in
/-- The draw of `innerD` as its three parts. -/
def LeafDraw.equivProd (R : Type) : M.LeafDraw R ≃
    R × M.AttDraw × (M.Pos → MerkleSalt kN × Digest k) where
  toFun d := (d.iop, d.draw, d.leaves)
  invFun q := ⟨q.1, q.2.1, q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] in
instance (R : Type) [Fintype R] : Fintype (M.LeafDraw R) :=
  Fintype.ofEquiv _ (LeafDraw.equivProd M R).symm

omit [∀ j i, Nonempty ((P j).Challenge i)] in
instance (R : Type) [Nonempty R] : Nonempty (M.LeafDraw R) :=
  ⟨⟨Classical.arbitrary _, Classical.arbitrary _, fun _ => Classical.arbitrary _⟩⟩

/-- The reply of `innerD` at a draw: as `lazyOutA`, with the digests of the unopened leaves read
from `z`. -/
noncomputable def mixOutA (σ : FiatShamirSalt kS) (prv₀ : CausalProver (withGrindingP P γ) t X)
    (d : M.AttDraw) (z : M.Pos → MerkleSalt kN × Digest k) :
    EnvReply (M.Response B) (Bits (queryBits k kN kS L) → XOut k e) :=
  outBA B H x σ d.slice d.atts (attStreams G d.atts) (attCounters G d.atts)
    (SPBCS.honestWrite' E prv₀ x (attStreams G d.atts))
    (SPBCS.mixDigest VE H x prv₀ (fun q => (z q).1) (fun q => (z q).2) (attStreams G d.atts)
      (attCounters G d.atts))
    (SPBCS.honestOpened E prv₀ x (fun q => (z q).1) (attStreams G d.atts) (attCounters G d.atts)
      (VE.posC x (M.chOfStreams (attStreams G d.atts))))
    (VE.posC x (M.chOfStreams (attStreams G d.atts)))

/-- `innerD`: as `innerL`, with the digests of the unopened leaves uniform. -/
noncomputable def innerD (σ : FiatShamirSalt kS) :
    PMF (EnvReply (M.Response B) (Bits (queryBits k kN kS L) → XOut k e)) :=
  (PMF.uniformOfFintype (M.LeafDraw R)).map fun a =>
    mixOutA VE G B H x σ (prv a.iop) a.draw a.leaves

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
open Classical in
/-- The real slice law is the average over the salt of `innerR`. -/
theorem realSlice_eq_bind {Wit : Type} (honest : Wit → R → CausalProver (withGrindingP P γ) t X)
    (w : Wit) :
    realSlice M.saltOfBits (M.niProverZKM B honest G E Qs) H x w =
      (PMF.uniformOfFintype (FiatShamirSalt kS)).bind fun σ =>
        innerR (E := E) (Qs := Qs) G B H x (honest w) σ := by
  rw [realSlice, FreshSlice.map_uniformOfFintype_salted]
  rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
theorem leafDigest_replaceSlice (σ : FiatShamirSalt kS) (F : Bits (queryBits k kN kS L) → XOut k e)
    (a : MerkleLeaf kN L) :
    MerkleTree.leafDigest (chainOracle (replaceSlice M.saltOfBits σ H F)) a =
      MerkleTree.leafDigest (chainOracle H) a := by
  simp only [MerkleTree.leafDigest, chainOracle, replaceSlice, M.saltOfBits_toBits]
  rfl

/-- The slice oracle glued from its part off the `xof` inputs of `σ` and its `xof` part. -/
noncomputable def sliceGlue (σ : FiatShamirSalt kS)
    (Fo : {b // b ∉ Set.range (SPBCS.xofEmb (k := k) (kN := kN) (L := L) σ)} → XOut k e)
    (FX : Digest k → XOut k e) : Bits (queryBits k kN kS L) → XOut k e :=
  replaceSlice M.saltOfBits σ H ((splitAlong (SPBCS.xofEmb σ)).symm (Fo, FX))

section Lazy

variable (σ : FiatShamirSalt kS)
  (Fo : {b // b ∉ Set.range (SPBCS.xofEmb (k := k) (kN := kN) (L := L) σ)} → XOut k e)

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
theorem sliceGlue_leaf (FX : Digest k → XOut k e) (a : MerkleSalt kN) (c : Bytes L) :
    chainOracle (sliceGlue (M := M) H σ Fo FX) (.leaf a c) = chainOracle H (.leaf a c) := by
  simp only [chainOracle, sliceGlue, replaceSlice, M.saltOfBits_toBits]
  rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
theorem sliceGlue_node (FX : Digest k → XOut k e) (l r : Digest k) :
    chainOracle (sliceGlue (M := M) H σ Fo FX) (.node l r) = chainOracle H (.node l r) := by
  simp only [chainOracle, sliceGlue, replaceSlice, M.saltOfBits_toBits]
  rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
theorem sliceGlue_xof (FX : Digest k → XOut k e) (κ : Digest k) :
    chainOracle (sliceGlue (M := M) H σ Fo FX) (.xof κ σ) = outEquiv k e (FX κ) := by
  have hs : M.saltOfBits (Query.toBits (.xof κ σ : Query k kN kS L)) = some σ := by
    rw [M.saltOfBits_toBits]
    rfl
  simp only [chainOracle, sliceGlue, replaceSlice, hs, ite_true]
  exact congrArg _ (splitAlong_symm_apply_embed (SPBCS.xofEmb σ) Fo FX κ)

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
theorem transcript_notMem_xofEmb (b : Bytes L) :
    Query.toBits (.transcript b : Query k kN kS L) ∉
      Set.range (SPBCS.xofEmb (k := k) (kN := kN) (L := L) σ) := by
  rintro ⟨κ, hκ⟩
  have := Query.toBits.injective
    (show Query.toBits (.xof κ σ : Query k kN kS L) = Query.toBits (.transcript b) from hκ)
  cases this

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The glued slice answers a `transcript` query of the salt from its part off the `xof`
inputs.** -/
theorem sliceGlue_transcript_eq (FX : Digest k → XOut k e) {b : Bytes L}
    (hb : M.querySalt (.transcript b) = some σ) :
    chainOracle (sliceGlue (M := M) H σ Fo FX) (.transcript b) =
      outEquiv k e (Fo ⟨_, transcript_notMem_xofEmb σ b⟩) := by
  have hs : M.saltOfBits (Query.toBits (.transcript b : Query k kN kS L)) = some σ := by
    rw [M.saltOfBits_toBits, hb]
  simp only [chainOracle, sliceGlue, replaceSlice, hs, ite_true,
    splitAlong_symm_apply_of_notMem (SPBCS.xofEmb σ) _ _ (transcript_notMem_xofEmb σ b)]

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- Reprogramming the glued slice at `xof` inputs of `σ` is reprogramming its `xof` part. -/
theorem reprogram_sliceGlue (FX : Digest k → XOut k e)
    (ass : List (Assignment (Digest k) (XOut k e))) :
    (sliceGlue (M := M) H σ Fo FX).reprogram (ass.map (Assignment.mapInput (SPBCS.xofEmb σ))) =
      sliceGlue (M := M) H σ Fo (FX.reprogram ass) := by
  funext b
  by_cases hb : b ∈ Set.range (SPBCS.xofEmb (k := k) (kN := kN) (L := L) σ)
  · obtain ⟨κ, rfl⟩ := hb
    have hX : ∀ FX' : Digest k → XOut k e,
        (sliceGlue (M := M) H σ Fo FX') ∘ SPBCS.xofEmb σ = FX' := fun FX' => by
      funext κ'
      have hs : M.saltOfBits (Query.toBits (.xof κ' σ : Query k kN kS L)) = some σ := by
        rw [M.saltOfBits_toBits]
        rfl
      simp only [Function.comp_apply, sliceGlue, replaceSlice]
      rw [show (SPBCS.xofEmb σ) κ' = Query.toBits (.xof κ' σ : Query k kN kS L) from rfl, hs,
        ite_eq_left rfl]
      exact splitAlong_symm_apply_embed (SPBCS.xofEmb σ) Fo FX' κ'
    rw [reprogram_map_apply (SPBCS.xofEmb σ).injective, hX]
    exact (congrFun (hX (FX.reprogram ass)) κ).symm
  · rw [reprogram_map_apply_of_notMem _ _ hb]
    simp only [sliceGlue, replaceSlice,
      splitAlong_symm_apply_of_notMem (SPBCS.xofEmb σ) _ _ hb]

variable (prv₀ : CausalProver (withGrindingP P γ) t X) (ν : M.Pos → MerkleSalt kN)

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
theorem honestDigest_sliceGlue (FX : Digest k → XOut k e)
    (ρ : ChIdx (withGrindingP P γ) t → Out k e)
    (J : ChIdx (withGrindingP P γ) t → ℕ) :
    SPBCS.honestDigest E prv₀ x ν (chainOracle (sliceGlue (M := M) H σ Fo FX)) ρ J =
      SPBCS.honestDigest E prv₀ x ν (chainOracle H) ρ J := by
  funext q
  simp only [SPBCS.honestDigest, MerkleTree.leafDigest, sliceGlue_leaf]


omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The glued slice answers `transcript` queries independently of its `xof` part.** -/
theorem sliceGlue_transcript (FX FX' : Digest k → XOut k e) (b : Bytes L) :
    chainOracle (sliceGlue (M := M) H σ Fo FX) (.transcript b) =
      chainOracle (sliceGlue (M := M) H σ Fo FX') (.transcript b) := by
  simp only [chainOracle, sliceGlue, replaceSlice,
    splitAlong_symm_apply_of_notMem (SPBCS.xofEmb σ) _ _ (transcript_notMem_xofEmb σ b)]


omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
variable (M) in
/-- **A point off the `xof` inputs is a final input**: the `transcript` input of a well-formed
final content. -/
def IsFinalPt (b : {b // b ∉ Set.range (SPBCS.xofEmb (k := k) (kN := kN) (L := L) σ)}) : Prop :=
  ∃ c : M.MContent, c.WF n (fun j => chainWF (withGrindingP P γ j)) ∧ (∃ s, c.obs = .sink s) ∧
    b.1 = Query.toBits (.transcript (M.senc.encode c))


/-- The attempt streams `sX` (quantum-oracle answers) as byte answers. -/
abbrev attOuts (sX : M.Att → XOut k e) : M.Att → Out k e := fun a => outEquiv k e (sX a)

/-- The built chains at the streams `ρ` and the counters `J`, with the honest writes and leaf
digests. -/
def lazyChains (ρ : ChIdx (withGrindingP P γ) t → Out k e) (J : ChIdx (withGrindingP P γ) t → ℕ) :
    M.Chains :=
  M.buildChains (chainOracle H) ρ (SPBCS.honestWrite' E prv₀ x ρ J)
    (SPBCS.honestDigest E prv₀ x ν (chainOracle H) ρ J)

/-- The built chain of leaf `p` at the streams `ρ` and the counters `J`. -/
def lazyLeaf (ρ : ChIdx (withGrindingP P γ) t → Out k e) (J : ChIdx (withGrindingP P γ) t → ℕ)
    (p : t.Leaf) (r : ℕ) : M.Items p :=
  M.buildLeaf (chainOracle H) ρ (SPBCS.honestWrite' E prv₀ x ρ J)
    (SPBCS.honestDigest E prv₀ x ν (chainOracle H) ρ J) p r

/-- **The final digests** at the streams `ρ` and the counters `J`: those of the built chains, with
the final inputs answered by the slice part `Fo`. -/
noncomputable def lazyFinals (ρ : ChIdx (withGrindingP P γ) t → Out k e)
    (J : ChIdx (withGrindingP P γ) t → ℕ) : Mg.Site → Digest k :=
  M.finalsWith (chainOracle (sliceGlue (M := M) H σ Fo 0)) ⟨σ, x⟩
    (lazyChains (E := E) H x prv₀ ν ρ J)

/-- **The chain input of challenge `c`** at the streams `ρ` and the counters `J`, with the final
digests read from `Fo`, as a point off the `xof` inputs. -/
noncomputable def lazyInput (ρ : ChIdx (withGrindingP P γ) t → Out k e)
    (J : ChIdx (withGrindingP P γ) t → ℕ) (c : ChIdx (withGrindingP P γ) t) :
    {b // b ∉ Set.range (SPBCS.xofEmb (k := k) (kN := kN) (L := L) σ)} :=
  ⟨_, transcript_notMem_xofEmb σ (M.senc.encode (roundContent ⟨σ, x⟩
    (lazyChains (E := E) H x prv₀ ν ρ J) (lazyFinals (E := E) H x σ Fo prv₀ ν ρ J) c.leaf
    (lazyLeaf (E := E) H x prv₀ ν ρ J c.leaf c.idx.1)))⟩

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The built key on the glued slice is the digest of `Fo` at the chain input.** -/
theorem buildKey_sliceGlue (FX : Digest k → XOut k e) (ρ : ChIdx (withGrindingP P γ) t → Out k e)
    (J : ChIdx (withGrindingP P γ) t → ℕ) (c : ChIdx (withGrindingP P γ) t) :
    M.buildKey (chainOracle (sliceGlue (M := M) H σ Fo FX)) ⟨σ, x⟩ ρ
        (SPBCS.honestWrite' E prv₀ x ρ J) (SPBCS.honestDigest E prv₀ x ν (chainOracle H) ρ J) c =
      (outEquiv k e (Fo (lazyInput (E := E) H x σ Fo prv₀ ν ρ J c))).digest := by
  have hleaf := sliceGlue_leaf (M := M) H σ Fo FX
  have hnode := sliceGlue_node (M := M) H σ Fo FX
  unfold buildKey buildFinals lazyInput lazyFinals lazyChains lazyLeaf key
  rw [M.buildChains_congr _ _ _ hleaf hnode, M.buildLeaf_congr hleaf hnode,
    finalsWith_congr_oracle (h₂ := chainOracle (sliceGlue (M := M) H σ Fo 0))
      fun fs s => sliceGlue_transcript H σ Fo FX 0 _,
    sliceGlue_transcript_eq H σ Fo FX (by
      rw [M.querySalt_transcript_encode (M.wf_buildRound _ _ _ _ _ _ c)]
      rfl)]

/-- **The chain input of attempt `⟨c, j⟩`** at the attempt streams `s`: the chain input of `c` at
the taken streams and the taken counters with `c`'s set to `j`. -/
noncomputable def attInput (s : M.Att → Out k e) (a : M.Att) :
    {b // b ∉ Set.range (SPBCS.xofEmb (k := k) (kN := kN) (L := L) σ)} :=
  lazyInput (E := E) H x σ Fo prv₀ ν (attStreams G s)
    (Function.update (attCounters G s) a.1 a.2.1) a.1

/-- **The key of attempt `a`** at the attempt streams `sX` (quantum-oracle answers): the digest of
the slice part `Fo` at its chain input. -/
noncomputable def attLazyKey (a : M.Att) (sX : M.Att → XOut k e) : Digest k :=
  (outEquiv k e (Fo (attInput (E := E) G H x σ Fo prv₀ ν (attOuts sX) a))).digest

/-- **The attempts of the honest search on the glued slice**, as quantum-oracle answers. -/
noncomputable def lazySol (FX : Digest k → XOut k e) (a : M.Att) : XOut k e :=
  (outEquiv k e).symm (attemptOut E prv₀ x ν σ (chainOracle (sliceGlue (M := M) H σ Fo FX))
    (honestStreams G E prv₀ x ν σ (chainOracle (sliceGlue (M := M) H σ Fo FX)))
    (honestCounters G E prv₀ x ν σ (chainOracle (sliceGlue (M := M) H σ Fo FX))) a.1 a.2.1)

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
theorem attStream_lazySol (FX : Digest k → XOut k e) (c : ChIdx (withGrindingP P γ) t) {j : ℕ}
    (hj : j < M.attempts c) :
    attStream (attOuts (lazySol (E := E) G H x σ Fo prv₀ ν FX)) c j =
      attemptOut E prv₀ x ν σ (chainOracle (sliceGlue (M := M) H σ Fo FX))
        (honestStreams G E prv₀ x ν σ (chainOracle (sliceGlue (M := M) H σ Fo FX)))
        (honestCounters G E prv₀ x ν σ (chainOracle (sliceGlue (M := M) H σ Fo FX))) c j := by
  rw [attStream, dif_pos hj]
  simp only [attOuts, lazySol, Equiv.apply_symm_apply]

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The search on the attempts of the glued slice takes the honest counters.** -/
theorem attCounters_lazySol (FX : Digest k → XOut k e) :
    attCounters G (attOuts (lazySol (E := E) G H x σ Fo prv₀ ν FX)) =
      honestCounters G E prv₀ x ν σ (chainOracle (sliceGlue (M := M) H σ Fo FX)) := by
  funext c
  rw [honestCounters_eq]
  exact searchIndex_congr fun j hj => by rw [attStream_lazySol G H x σ Fo prv₀ ν FX c hj]

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The search on the attempts of the glued slice takes the honest streams.** -/
theorem attStreams_lazySol (FX : Digest k → XOut k e) :
    attStreams G (attOuts (lazySol (E := E) G H x σ Fo prv₀ ν FX)) =
      honestStreams G E prv₀ x ν σ (chainOracle (sliceGlue (M := M) H σ Fo FX)) := by
  funext c
  change attStream _ c (attCounters G _ c) = _
  rw [attStream_lazySol G H x σ Fo prv₀ ν FX c (attCounters_lt G _ c),
    attCounters_lazySol G H x σ Fo prv₀ ν FX, ← honestStreams_eq]

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The attempts on the glued slice solve the key equation of the attempts.** -/
theorem lazySol_eq (FX : Digest k → XOut k e) (a : M.Att) :
    lazySol (E := E) G H x σ Fo prv₀ ν FX a =
      FX (attLazyKey (E := E) G H x σ Fo prv₀ ν a (lazySol (E := E) G H x σ Fo prv₀ ν FX)) := by
  rw [lazySol, attemptOut_eq, sliceGlue_xof, Equiv.symm_apply_apply]
  congr 1
  rw [attLazyKey, attInput, attStreams_lazySol G H x σ Fo prv₀ ν FX,
    attCounters_lazySol G H x σ Fo prv₀ ν FX, ← buildKey_sliceGlue H x σ Fo prv₀ ν FX,
    ← honestDigest_sliceGlue H x σ Fo prv₀ ν FX]
  rfl

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The key of an attempt is causal**: it reads only the attempts before it (`attOrder`), all
of whose challenges come before its own. -/
theorem attLazyKey_causal (a : M.Att) (sX sX' : M.Att → XOut k e)
    (h : ∀ b, (attOrder (withGrindingP P γ) t M.attempts).lt b a → sX b = sX' b) :
    attLazyKey (E := E) G H x σ Fo prv₀ ν a sX = attLazyKey (E := E) G H x σ Fo prv₀ ν a sX' := by
  have hst : ∀ d : ChIdx (withGrindingP P γ) t, SPBCS.gIdx d < SPBCS.gIdx a.1 →
      attState G (attOuts sX) d = attState G (attOuts sX') d := fun d hd =>
    attState_congr G fun j => by
      simp only [attOuts, h ⟨d, j⟩ (attOrder_lt_of_lt hd)]
  have hρ : ∀ d : ChIdx (withGrindingP P γ) t, SPBCS.gIdx d < SPBCS.gIdx a.1 →
      attStreams G (attOuts sX) d = attStreams G (attOuts sX') d := fun d hd => by
    rw [attStreams, attStreams, hst d hd]
  have hJ : ∀ d : ChIdx (withGrindingP P γ) t, SPBCS.gIdx d ≤ SPBCS.gIdx a.1 →
      Function.update (attCounters G (attOuts sX)) a.1 a.2.1 d =
        Function.update (attCounters G (attOuts sX')) a.1 a.2.1 d := fun d hd => by
    by_cases hda : d = a.1
    · subst hda
      simp
    · rw [Function.update_of_ne hda, Function.update_of_ne hda, attCounters, attCounters,
        hst d (lt_of_le_of_ne hd fun he => hda (gIdx_injective he))]
  unfold attLazyKey attInput
  rw [← buildKey_sliceGlue H x σ Fo prv₀ ν 0 (attStreams G (attOuts sX)),
    ← buildKey_sliceGlue H x σ Fo prv₀ ν 0 (attStreams G (attOuts sX')),
    ← honestDigest_sliceGlue H x σ Fo prv₀ ν 0 (attStreams G (attOuts sX)),
    ← honestDigest_sliceGlue H x σ Fo prv₀ ν 0 (attStreams G (attOuts sX'))]
  rw [buildKey_honest_congr E prv₀ x ν _ _ a.1 hρ hJ]

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **A chain input of a challenge is not a final input**: it is a round content. -/
theorem not_isFinalPt_lazyInput (ρ : ChIdx (withGrindingP P γ) t → Out k e)
    (J : ChIdx (withGrindingP P γ) t → ℕ) (c : ChIdx (withGrindingP P γ) t) :
    ¬ M.IsFinalPt σ (lazyInput (E := E) H x σ Fo prv₀ ν ρ J c) := by
  rintro ⟨d, hd, hs, he⟩
  have hc := M.senc.encode_injective (M.wf_buildRound _ _ _ _ _ _ c) hd
    (Query.transcript.inj (Query.toBits.injective he))
  rw [← hc] at hs
  obtain ⟨s, hs⟩ := hs
  simp [roundContent] at hs

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
include G in
/-- **Distinct attempts of a challenge have distinct own chains**: a challenge with more than one
attempt follows a prover round with a `nonce nb` role (`attempts_eq`), whose honest messages at
the two attempts carry the nonces of their counters (`honestMsg`, `nonceCounter_of_succ`), and
the honest write keeps them apart (`honestWrite_writesNonce`,
`GrindRound.eq_of_sameNonce_setNonce`). -/
theorem eq_of_lazyLeaf_eq (ρ : ChIdx (withGrindingP P γ) t → Out k e)
    (J : ChIdx (withGrindingP P γ) t → ℕ) (c : ChIdx (withGrindingP P γ) t)
    {j j' : Fin (M.attempts c)}
    (he : lazyLeaf (E := E) H x prv₀ ν ρ (Function.update J c j) c.leaf c.idx.1 =
      lazyLeaf (E := E) H x prv₀ ν ρ (Function.update J c j') c.leaf c.idx.1) : j = j' := by
  rcases M.attempts_eq c with h1 | ⟨i, nb, hir, hrole, hA⟩
  · exact Fin.ext (by have := j.2; have := j'.2; omega)
  · have hget := congrArg (fun l => l[i.1.1]?) he
    simp only [lazyLeaf] at hget
    rw [M.buildLeaf_getElem? _ _ _ _ _ _ i.1.1 (by omega),
      M.buildLeaf_getElem? _ _ _ _ _ _ i.1.1 (by omega)] at hget
    unfold buildItem at hget
    rw [dite_eq_left i.1.2, dite_eq_left i.2, dite_eq_left i.1.2, dite_eq_left i.2] at hget
    have hw : SPBCS.honestWrite' E prv₀ x ρ (Function.update J c j) c.leaf i
          (M.rootsOf (chainOracle H) (SPBCS.honestDigest E prv₀ x ν (chainOracle H) ρ
            (Function.update J c j)) c.leaf i) =
        SPBCS.honestWrite' E prv₀ x ρ (Function.update J c j') c.leaf i
          (M.rootsOf (chainOracle H) (SPBCS.honestDigest E prv₀ x ν (chainOracle H) ρ
            (Function.update J c j')) c.leaf i) :=
      eq_of_heq (Sigma.mk.inj (Item.write.inj (Option.some_inj.1 hget))).2
    rw [← SPBCS.honestWrite_eq E prv₀ x ν (chainOracle H) ρ _ c.leaf i,
      ← SPBCS.honestWrite_eq E prv₀ x ν (chainOracle H) ρ _ c.leaf i] at hw
    have hm := honestWrite_writesNonce G E ν (chainOracle H) c.leaf i _ _ hw
    simp only [honestMsg, M.nonceCounter_of_succ _ c i hir, Function.update_self] at hm
    have hj : j.1 < 256 ^ nb := hA ▸ j.2
    have hj' : j'.1 < 256 ^ nb := hA ▸ j'.2
    exact Fin.ext (GrindRound.eq_of_sameNonce_setNonce hrole hj hj' hm)

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **Distinct attempts read distinct chain inputs**: the contents of distinct challenges differ
in the leaf or in the number of own items, and two attempts of one challenge differ in the nonce
before it (`eq_of_lazyLeaf_eq`). -/
theorem attInput_injective (s : M.Att → Out k e) :
    Function.Injective (attInput (E := E) G H x σ Fo prv₀ ν s) := by
  rintro ⟨c, j⟩ ⟨c', j'⟩ hcc
  have h2 := Query.transcript.inj (Query.toBits.injective (congrArg Subtype.val hcc))
  have hc := M.senc.encode_injective (M.wf_buildRound _ _ _ _ _ _ c)
    (M.wf_buildRound _ _ _ _ _ _ c') h2
  obtain ⟨p, i⟩ := c
  obtain ⟨p', i'⟩ := c'
  unfold roundContent at hc
  obtain ⟨-, rfl, -, -, hown⟩ := Content.round.inj hc
  have hown := eq_of_heq hown
  have hl := congrArg List.length hown
  simp only [SPBCS.length_buildLeaf] at hl
  obtain rfl : i = i' := Subtype.ext (Fin.ext hl)
  have hj := eq_of_lazyLeaf_eq G H x prv₀ ν (attStreams G s) (attCounters G s) ⟨p, i⟩ hown
  exact Sigma.ext rfl (heq_of_eq hj)

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The chain inputs read the slice part only at the final inputs.** -/
theorem lazyInput_congr {Fo' : {b // b ∉ Set.range (SPBCS.xofEmb (k := k) (kN := kN) (L := L) σ)} →
    XOut k e} (ρ : ChIdx (withGrindingP P γ) t → Out k e) (J : ChIdx (withGrindingP P γ) t → ℕ)
    (hF : ∀ b, M.IsFinalPt σ b → Fo b = Fo' b) (c : ChIdx (withGrindingP P γ) t) :
    lazyInput (E := E) H x σ Fo prv₀ ν ρ J c = lazyInput (E := E) H x σ Fo' prv₀ ν ρ J c := by
  have hw := M.wf_finalContent_of (ss := ⟨σ, x⟩) (chs := lazyChains (E := E) H x prv₀ ν ρ J)
  have : lazyFinals (E := E) H x σ Fo prv₀ ν ρ J = lazyFinals (E := E) H x σ Fo' prv₀ ν ρ J :=
    finalsWith_congr_oracle fun fs s => by
      have hwf := hw fs (M.chainWF_buildChains _ _ _ _) (M.length_buildChains _ _ _ _) s
      have hq : M.querySalt (.transcript (M.senc.encode (finalContent ⟨σ, x⟩
          (lazyChains (E := E) H x prv₀ ν ρ J) fs s))) = some σ := by
        rw [M.querySalt_transcript_encode hwf]
        rfl
      rw [sliceGlue_transcript_eq H σ Fo 0 hq, sliceGlue_transcript_eq H σ Fo' 0 hq,
        hF _ ⟨_, hwf, ⟨s, rfl⟩, rfl⟩]
  simp only [lazyInput, this]

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The key collision of the attempts**: for fixed attempt streams, over a uniform slice part,
two attempts have equal keys with probability at most `keyCollision (card Att) k`
(`prob_not_injective_le_keyCollision`). The final digests are read from the slice part at the
final inputs, which are not chain inputs of an attempt. -/
theorem prob_attLazyKey_not_injective_le (sX : M.Att → XOut k e) :
    ((PMF.uniformOfFintype ({b // b ∉ Set.range (SPBCS.xofEmb (k := k) (kN := kN) (L := L) σ)} →
      XOut k e)).toOuterMeasure
      {Fo | ¬ Function.Injective fun a => attLazyKey (E := E) G H x σ Fo prv₀ ν a sX}).toReal ≤
        (SPBCS.keyCollision (Fintype.card M.Att) k).toReal := by
  classical
  let _ : LinearOrder M.Att := attOrder (withGrindingP P γ) t M.attempts
  have hg : (PMF.uniformOfFintype (XOut k e)).map (fun y => (outEquiv k e y).digest) =
      PMF.uniformOfFintype (Digest k) := by
    rw [show (fun y => (outEquiv k e y).digest) = Prod.fst ∘ Out.equivProd ∘ outEquiv k e from rfl,
      ← PMF.map_comp, ← PMF.map_comp, PMF.map_uniformOfFintype_equiv,
      PMF.map_uniformOfFintype_equiv, PMF.map_fst_uniformOfFintype]
  exact prob_not_injective_le_keyCollision (fun y => (outEquiv k e y).digest) hg (M.IsFinalPt σ)
    (fun Fo => attInput (E := E) G H x σ Fo prv₀ ν (attOuts sX))
    (fun Fo Fo' hF => funext fun a => lazyInput_congr H x σ Fo prv₀ ν _ _ hF a.1)
    (fun Fo a => not_isFinalPt_lazyInput H x σ Fo prv₀ ν _ _ a.1)
    (fun Fo => attInput_injective G H x σ Fo prv₀ ν (attOuts sX))

end Lazy

/-- The reply on the glued slice: the built proof of `prv₀` at the streams and counters the
search takes on the attempts `q.2`, bounded, and the glued slice with `xof` part `q.1`. -/
noncomputable def glueOut (σ : FiatShamirSalt kS)
    (Fo : {b // b ∉ Set.range (SPBCS.xofEmb (k := k) (kN := kN) (L := L) σ)} → XOut k e)
    (prv₀ : CausalProver (withGrindingP P γ) t X) (ν : M.Pos → MerkleSalt kN)
    (q : (Digest k → XOut k e) × (M.Att → XOut k e)) :
    EnvReply (M.Response B) (Bits (queryBits k kN kS L) → XOut k e) :=
  ⟨some (SPBCS.Internal.encodeTotal M B (M.buildProof (chainOracle H) σ
      (SPBCS.honestWrite' E prv₀ x (attStreams G (attOuts q.2)) (attCounters G (attOuts q.2)))
      (SPBCS.honestDigest E prv₀ x ν (chainOracle H) (attStreams G (attOuts q.2))
        (attCounters G (attOuts q.2)))
      (SPBCS.honestOpened E prv₀ x ν (attStreams G (attOuts q.2)) (attCounters G (attOuts q.2))
        (VE.posC x (M.chOfStreams (attStreams G (attOuts q.2)))))
      (VE.posC x (M.chOfStreams (attStreams G (attOuts q.2)))))),
    sliceGlue (M := M) H σ Fo q.1⟩

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The real reply on the glued slice** is `glueOut` at the attempts of the honest search, a
function of the `xof` part (`lazySol`). -/
theorem map_realOut_eq_glue (σ : FiatShamirSalt kS) (prv₀ : CausalProver (withGrindingP P γ) t X)
    (ν : M.Pos → MerkleSalt kN) :
    (PMF.uniformOfFintype (Bits (queryBits k kN kS L) → XOut k e)).map
        (realOut (E := E) (Qs := Qs) G B H x σ prv₀ ν) =
      (PMF.uniformOfFintype ({b // b ∉ Set.range (SPBCS.xofEmb (k := k) (kN := kN) (L := L) σ)} →
        XOut k e)).bind fun Fo =>
        ((PMF.uniformOfFintype (Digest k → XOut k e)).map fun FX =>
          (FX, lazySol (E := E) G H x σ Fo prv₀ ν FX)).map (glueOut VE G B H x σ Fo prv₀ ν) := by
  rw [← PMF.map_uniformOfFintype_equiv (splitAlong (Y' := XOut k e) (SPBCS.xofEmb σ)).symm,
    PMF.map_comp, PMF.uniformOfFintype_prod_eq_bind, PMF.map_bind]
  refine congrArg _ (funext fun Fo => ?_)
  rw [PMF.map_comp, PMF.map_comp]
  refine congrArg (fun f => PMF.map f _) (funext fun FX => ?_)
  simp only [Function.comp_apply, realOut, glueOut]
  have hH : replaceSlice M.saltOfBits σ H ((splitAlong (SPBCS.xofEmb σ)).symm (Fo, FX)) =
      sliceGlue (M := M) H σ Fo FX := rfl
  rw [hH, prove_eq_honestProof, honestProof_eq_buildProof G E prv₀ x ν σ _ VE,
    M.buildProof_congr (sliceGlue_leaf H σ Fo FX) (sliceGlue_node H σ Fo FX),
    honestDigest_sliceGlue (E := E) H x σ Fo prv₀ ν FX,
    ← attStreams_lazySol G H x σ Fo prv₀ ν FX, ← attCounters_lazySol G H x σ Fo prv₀ ν FX]

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The lazily sampled reply on the glued slice** is `glueOut` with the `xof` part
reprogrammed at the keys of the attempts. The leaf digests read no counter (`hc`). -/
theorem map_lazyOutA_eq_glue (hc : ColsIgnoreNonce E) (σ : FiatShamirSalt kS)
    (prv₀ : CausalProver (withGrindingP P γ) t X) (ν : M.Pos → MerkleSalt kN) :
    (PMF.uniformOfFintype M.AttDraw).map (lazyOutA VE G B H x σ prv₀ ν) =
      (PMF.uniformOfFintype ({b // b ∉ Set.range (SPBCS.xofEmb (k := k) (kN := kN) (L := L) σ)} →
        XOut k e)).bind fun Fo =>
        ((PMF.uniformOfFintype ((Digest k → XOut k e) × (M.Att → XOut k e))).map fun q =>
          (q.1.reprogram ((attList (withGrindingP P γ) t M.attempts).map fun a =>
            ⟨attLazyKey (E := E) G H x σ Fo prv₀ ν a q.2, q.2 a⟩), q.2)).map
          (glueOut VE G B H x σ Fo prv₀ ν) := by
  set es := splitAlong (Y' := XOut k e) (SPBCS.xofEmb (k := k) (kN := kN) (L := L) σ)
  let eI : ({b // b ∉ Set.range (SPBCS.xofEmb (k := k) (kN := kN) (L := L) σ)} → XOut k e) ×
      ((Digest k → XOut k e) × (M.Att → XOut k e)) ≃ M.AttDraw :=
    { toFun := fun a => ⟨es.symm (a.1, a.2.1), attOuts a.2.2⟩
      invFun := fun b => ((es b.slice).1, ((es b.slice).2,
        fun j => (outEquiv k e).symm (b.atts j)))
      left_inv := fun a => by simp
      right_inv := fun b => AttDraw.ext (by simp) (funext fun _ => Equiv.apply_symm_apply _ _) }
  rw [← PMF.map_uniformOfFintype_equiv eI, PMF.map_comp, PMF.uniformOfFintype_prod_eq_bind,
    PMF.map_bind]
  refine congrArg _ (funext fun Fo => ?_)
  rw [PMF.map_comp, PMF.map_comp]
  refine congrArg (fun f => PMF.map f _) (funext fun q => ?_)
  obtain ⟨FX, sX⟩ := q
  simp only [Function.comp_apply, glueOut, eI, Equiv.coe_fn_mk, lazyOutA, outBA]
  have hH : replaceSlice M.saltOfBits σ H (es.symm (Fo, FX)) = sliceGlue (M := M) H σ Fo FX := rfl
  rw [hH, M.buildProof_congr (sliceGlue_leaf H σ Fo FX) (sliceGlue_node H σ Fo FX)]
  congr 2
  rw [buildAssignAtt, List.map_map, ← reprogram_sliceGlue H σ Fo FX, List.map_map]
  refine congrArg (Function.reprogram _) (List.map_congr_left fun a _ => ?_)
  simp only [Function.comp_apply, Equiv.symm_apply_apply, attOuts]
  rw [honestDigest_congr_counters hc prv₀ x ν (chainOracle H) _ _
      (Function.update (attCounters G (attOuts sX)) a.1 a.2.1),
    buildKey_sliceGlue]
  rfl

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The average key collision of the attempts** over a uniform slice part and uniform attempt
streams. -/
theorem expect_prob_attLazyKey_le (σ : FiatShamirSalt kS)
    (prv₀ : CausalProver (withGrindingP P γ) t X) (ν : M.Pos → MerkleSalt kN) :
    𝔼 Fo : {b // b ∉ Set.range (SPBCS.xofEmb (k := k) (kN := kN) (L := L) σ)} → XOut k e,
      ((PMF.uniformOfFintype (M.Att → XOut k e)).toOuterMeasure
        {sX | ¬ Function.Injective fun a => attLazyKey (E := E) G H x σ Fo prv₀ ν a sX}).toReal ≤
      (SPBCS.keyCollision (Fintype.card M.Att) k).toReal := by
  classical
  have hswap : (𝔼 Fo : {b // b ∉ Set.range (SPBCS.xofEmb (k := k) (kN := kN) (L := L) σ)} →
      XOut k e, ((PMF.uniformOfFintype (M.Att → XOut k e)).toOuterMeasure
        {sX | ¬ Function.Injective fun a => attLazyKey (E := E) G H x σ Fo prv₀ ν a sX}).toReal) =
      𝔼 sX : M.Att → XOut k e,
        ((PMF.uniformOfFintype ({b // b ∉ Set.range (SPBCS.xofEmb (k := k) (kN := kN) (L := L) σ)} →
          XOut k e)).toOuterMeasure
          {Fo | ¬ Function.Injective fun a =>
            attLazyKey (E := E) G H x σ Fo prv₀ ν a sX}).toReal := by
    simp only [PMF.toReal_toOuterMeasure_apply, PMF.toReal_uniformOfFintype_apply,
      Finset.expect_eq_sum_div_card, Set.mem_ofPred_eq]
    rw [Finset.sum_comm]
    simp only [Finset.sum_div]
    refine Finset.sum_congr rfl fun sX _ => Finset.sum_congr rfl fun Fo _ => ?_
    split_ifs <;> simp only [Finset.card_univ] <;> ring
  rw [hswap]
  refine (Finset.expect_le_expect fun sX _ =>
    prob_attLazyKey_not_injective_le (E := E) G H x σ prv₀ ν sX).trans ?_
  rw [Finset.expect_const Finset.univ_nonempty]

/-- **Lazy sampling over the attempts at fixed prover coins**: within the key collision over the
attempts, at most `keyCollisionBound`. -/
theorem tvDist_realOut_lazyOutA_le (hc : ColsIgnoreNonce E) (σ : FiatShamirSalt kS)
    (prv₀ : CausalProver (withGrindingP P γ) t X) (ν : M.Pos → MerkleSalt kN) :
    (PMF.uniformOfFintype (Bits (queryBits k kN kS L) → XOut k e)).map
        (realOut (E := E) (Qs := Qs) G B H x σ prv₀ ν)
      ≈[M.keyCollisionBound.toReal]
      (PMF.uniformOfFintype M.AttDraw).map (lazyOutA VE G B H x σ prv₀ ν) := by
  let _ : LinearOrder M.Att := attOrder (withGrindingP P γ) t M.attempts
  rw [map_realOut_eq_glue VE G B H x σ prv₀ ν, map_lazyOutA_eq_glue VE G B H x hc σ prv₀ ν]
  refine (PMF.tvDist_uniformOfFintype_bind_le _ _).trans ?_
  refine (Finset.expect_le_expect fun Fo _ => (PMF.tvDist_map_le _ _ _).trans
    (tvDist_lazy_le (attList (withGrindingP P γ) t M.attempts) nodup_attList mem_attList
      (fun a sX => attLazyKey (E := E) G H x σ Fo prv₀ ν a sX)
      (fun a sX sX' h => attLazyKey_causal (E := E) G H x σ Fo prv₀ ν a sX sX' h)
      (lazySol (E := E) G H x σ Fo prv₀ ν) (lazySol_eq (E := E) G H x σ Fo prv₀ ν))).trans ?_
  refine (expect_prob_attLazyKey_le (E := E) G H x σ prv₀ ν).trans ?_
  exact ENNReal.toReal_mono (SPBCS.keyCollision_ne_top _ _) (keyCollision_card_att_le M)

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- `innerR` averages over the prover's coins. -/
theorem innerR_eq_bind (σ : FiatShamirSalt kS) :
    innerR (E := E) (Qs := Qs) G B H x prv σ = (PMF.uniformOfFintype (M.ProverCoins R)).bind
      fun c =>
      (PMF.uniformOfFintype (Bits (queryBits k kN kS L) → XOut k e)).map
        (realOut (E := E) (Qs := Qs) G B H x σ (prv c.iop) c.merkleSalts) := by
  rw [innerR, ← PMF.map_uniformOfFintype_equiv (FreshSlice.equivProd _ _ (M.ProverCoins R)).symm,
    PMF.map_comp, PMF.uniformOfFintype_prod_eq_bind, PMF.map_bind]
  congr 1
  funext c
  rw [PMF.map_comp]
  rfl

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- `innerL` averages over the prover's coins. -/
theorem innerL_eq_bind (σ : FiatShamirSalt kS) :
    innerL VE G B H x prv σ = (PMF.uniformOfFintype (M.ProverCoins R)).bind fun c =>
      (PMF.uniformOfFintype M.AttDraw).map (lazyOutA VE G B H x σ (prv c.iop) c.merkleSalts) := by
  rw [innerL, PMF.uniformOfFintype_prod_eq_bind, PMF.map_bind]
  congr 1
  funext c
  rw [PMF.map_comp]
  rfl

/-- **Lazy sampling on the `xof` slice of the salt**: within the key collision over every attempt
of the search (`keyCollisionBound`). -/
theorem tvDist_innerR_innerL_le (hc : ColsIgnoreNonce E) (σ : FiatShamirSalt kS) :
    innerR (E := E) (Qs := Qs) G B H x prv σ ≈[M.keyCollisionBound.toReal]
      innerL VE G B H x prv σ := by
  rw [innerR_eq_bind G B H x prv σ, innerL_eq_bind VE G B H x prv σ]
  refine (PMF.tvDist_uniformOfFintype_bind_le _ _).trans ?_
  refine (Finset.expect_le_expect fun c _ => ?_).trans
    (Finset.expect_const Finset.univ_nonempty _).le
  exact tvDist_realOut_lazyOutA_le VE G B H x hc σ (prv c.iop) c.merkleSalts

/-- The reply with the leaf digests and the Merkle salts of the opened positions given per
position by `z`, and the honest columns of the taken streams at the opened positions. -/
noncomputable def leafOut (σ : FiatShamirSalt kS) (prv₀ : CausalProver (withGrindingP P γ) t X)
    (d : M.AttDraw) (z : M.Pos → MerkleSalt kN × Digest k) :
    EnvReply (M.Response B) (Bits (queryBits k kN kS L) → XOut k e) :=
  outBA B H x σ d.slice d.atts (attStreams G d.atts) (attCounters G d.atts)
    (SPBCS.honestWrite' E prv₀ x (attStreams G d.atts)) (fun q => (z q).2)
    ((VE.posC x (M.chOfStreams (attStreams G d.atts))).map fun q =>
      MerkleLeaf.mk (z q).1 (SPBCS.honestCol (E := E) x prv₀ (d.taken G) q))
    (VE.posC x (M.chOfStreams (attStreams G d.atts)))

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- `innerL` as independent per-position laws given the prover's coins and the draw. The honest
columns read no nonce (`hc`). -/
theorem innerL_eq_pi (hc : ColsIgnoreNonce E) (σ : FiatShamirSalt kS) :
    innerL VE G B H x prv σ =
      (PMF.uniformOfFintype (R × M.AttDraw)).bind fun o =>
        (PMF.pi fun q => (PMF.uniformOfFintype (MerkleSalt kN)).map
          (SPBCS.lazyLeafLaw VE H x (prv o.1) (o.2.taken G) q)).map
            (leafOut VE G B H x σ (prv o.1) o.2) := by
  let eq : M.ProverCoins R × M.AttDraw ≃ (R × M.AttDraw) × (M.Pos → MerkleSalt kN) :=
    { toFun := fun a => ((a.1.iop, a.2), a.1.merkleSalts)
      invFun := fun b => (⟨b.1.1, b.2⟩, b.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [innerL, ← PMF.map_uniformOfFintype_equiv eq.symm, PMF.map_comp,
    PMF.uniformOfFintype_prod_eq_bind, PMF.map_bind]
  congr 1
  funext o
  rw [← PMF.pi_map, ← PMF.pi_uniformOfFintype, PMF.map_comp, PMF.map_comp]
  congr 1
  funext ν
  simp only [Function.comp_apply, eq, Equiv.coe_fn_symm_mk, lazyOutA, leafOut]
  congr 1
  · funext q
    by_cases hq : q ∈ VE.posC x (M.chOfStreams (attStreams G o.2.atts)) <;>
      simp [SPBCS.lazyLeafLaw, hq, SPBCS.honestDigest, SPBCS.honestCol, AttDraw.taken,
        cols_honestMsg hc]
  · exact List.map_congr_left fun q hq => by
      simp [SPBCS.lazyLeafLaw, hq, SPBCS.honestCol, AttDraw.taken, cols_honestMsg hc]

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- `innerD` as independent per-position laws given the prover's coins and the draw. The honest
columns read no nonce (`hc`). -/
theorem innerD_eq_pi (hc : ColsIgnoreNonce E) (σ : FiatShamirSalt kS) :
    innerD VE G B H x prv σ =
      (PMF.uniformOfFintype (R × M.AttDraw)).bind fun o =>
        (PMF.pi fun q => (PMF.uniformOfFintype (MerkleSalt kN × Digest k)).map
          (SPBCS.mixLeaf VE H x (prv o.1) (o.2.taken G) q)).map
            (leafOut VE G B H x σ (prv o.1) o.2) := by
  let eq : M.LeafDraw R ≃ (R × M.AttDraw) × (M.Pos → MerkleSalt kN × Digest k) :=
    { toFun := fun a => ((a.iop, a.draw), a.leaves)
      invFun := fun b => ⟨b.1.1, b.1.2, b.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [innerD, ← PMF.map_uniformOfFintype_equiv eq.symm, PMF.map_comp,
    PMF.uniformOfFintype_prod_eq_bind, PMF.map_bind]
  congr 1
  funext o
  rw [← PMF.pi_map, ← PMF.pi_uniformOfFintype, PMF.map_comp, PMF.map_comp]
  congr 1
  funext z
  simp only [Function.comp_apply, eq, Equiv.coe_fn_symm_mk, mixOutA, leafOut]
  congr 1
  · funext q
    by_cases hq : q ∈ VE.posC x (M.chOfStreams (attStreams G o.2.atts)) <;>
      simp [SPBCS.mixLeaf, hq, SPBCS.mixDigest, SPBCS.honestDigest, SPBCS.honestCol,
        AttDraw.taken, cols_honestMsg hc]
  · exact List.map_congr_left fun q hq => by
      simp [SPBCS.mixLeaf, hq, SPBCS.honestCol, AttDraw.taken, cols_honestMsg hc]

/-- **The unopened leaves**: one leaf distance per position. -/
theorem tvDist_innerL_innerD_le (hc : ColsIgnoreNonce E) (σ : FiatShamirSalt kS) :
    innerL VE G B H x prv σ ≈[Fintype.card M.Pos * SPBCS.leafMax (fun b => outEquiv k e (H b))]
      (innerD VE G B H x prv σ) := by
  classical
  rw [innerL_eq_pi VE G B H x prv hc σ, innerD_eq_pi VE G B H x prv hc σ]
  refine (PMF.tvDist_uniformOfFintype_bind_le _ _).trans ?_
  have hpos : ∀ o : R × M.AttDraw, PMF.tvDist
      (PMF.pi fun q => (PMF.uniformOfFintype (MerkleSalt kN)).map
        (SPBCS.lazyLeafLaw VE H x (prv o.1) (o.2.taken G) q))
      (PMF.pi fun q => (PMF.uniformOfFintype (MerkleSalt kN × Digest k)).map
        (SPBCS.mixLeaf VE H x (prv o.1) (o.2.taken G) q)) ≤
        Fintype.card M.Pos * SPBCS.leafMax (fun b => outEquiv k e (H b)) := fun o => by
    refine (PMF.tvDist_pi_le _ _).trans ?_
    calc ∑ q, PMF.tvDist ((PMF.uniformOfFintype (MerkleSalt kN)).map
            (SPBCS.lazyLeafLaw VE H x (prv o.1) (o.2.taken G) q))
          ((PMF.uniformOfFintype (MerkleSalt kN × Digest k)).map
            (SPBCS.mixLeaf VE H x (prv o.1) (o.2.taken G) q))
        ≤ ∑ _q : M.Pos, SPBCS.leafMax (fun b => outEquiv k e (H b)) :=
          Finset.sum_le_sum fun q _ =>
            SPBCS.tvDist_lazyLeafLaw_mixLeaf_le VE H x (prv o.1) (o.2.taken G) q
      _ = Fintype.card M.Pos * SPBCS.leafMax (fun b => outEquiv k e (H b)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc 𝔼 o : R × M.AttDraw, PMF.tvDist _ _ ≤
        𝔼 _o : R × M.AttDraw,
          (Fintype.card M.Pos * SPBCS.leafMax (fun b => outEquiv k e (H b))) :=
        Finset.expect_le_expect fun o _ => (PMF.tvDist_map_le _ _ _).trans (hpos o)
    _ = _ := Finset.expect_const Finset.univ_nonempty _

end OneProof

/-! ### The simulator's draws

The simulator draws one stream per attempt, as `innerD` does, and replaces the rest of each taken
stream by a preimage of the rest of its challenge (`GrindRound.WordSplit.restPreimage`), the
rest read off the base challenge of the joint simulator's view and an extra draw
(`GrindRound.RestC.equiv`). The search tests the head alone (`GrindRound.WordSplit.test`), so
the taken attempts do not move (`attTaken_spliceAtts`). -/

section Draws

variable [∀ j i, Nonempty ((P j).Challenge i)] {M} (G : Internal.GrindSearch M)

/-- The challenge type of a compiled challenge, as the word split reads it, is finite. -/
local instance instFintypeChType (c : ChIdx (withGrindingP P γ) t) :
    Fintype ((P c.leaf.label).Type c.idx.1) :=
  inferInstanceAs (Fintype c.dropGrinding.Challenge)

/-- The challenge type of a compiled challenge, as the word split reads it, has decidable
equality. -/
local instance instDecEqChType (c : ChIdx (withGrindingP P γ) t) :
    DecidableEq ((P c.leaf.label).Type c.idx.1) :=
  inferInstanceAs (DecidableEq c.dropGrinding.Challenge)

omit [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] in
variable (γ) in
/-- **The rest of compiled challenge `c`** after the head the search tests
(`GrindRound.RestC`): the base challenge, with the nonce at a `nonce` role. -/
abbrev RestAt (c : ChIdx (withGrindingP P γ) t) : Type :=
  (c.dropGrinding.role γ).RestC c.dropGrinding.Challenge

/-- **The word split of challenge `c`** of the honest search (`Internal.GrindSearch.split`). -/
abbrev splitAt (c : ChIdx (withGrindingP P γ) t) :=
  G.split c.leaf.label c.idx

/-- **The sampler of the rest of challenge `c`** (`GrindRound.WordSplit.restSampler`). -/
def restSamplerAt (c : ChIdx (withGrindingP P γ) t) : Sampler k e (RestAt γ c) :=
  (splitAt G c).restSampler

/-- **The preimage sampler of the rest of challenge `c`**, from the preimage sampler of `c`
(`GrindRound.WordSplit.restPreimage`). -/
def restPreAt (T : M.Preimages) (c : ChIdx (withGrindingP P γ) t) :
    (restSamplerAt G c).Preimage :=
  (splitAt G c).restPreimage (T c)

/-- **A stream as its head and its rest** at challenge `c` (`GrindRound.WordSplit.head`). -/
def spAt (c : ChIdx (withGrindingP P γ) t) :
    Out k e ≃ (Fin (splitAt G c).headLen → Byte) × (Fin (k + e - (splitAt G c).headLen) → Byte) :=
  Out.streamEquiv.trans (streamSplit (splitAt G c).headLen_le)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The head of a stream at its split** is the head the word split reads. -/
theorem spAt_fst (c : ChIdx (withGrindingP P γ) t) (y : Out k e) :
    (spAt G c y).1 = (splitAt G c).head y.stream :=
  rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The search test reads the head alone.** -/
theorem okAt_congr_head {c : ChIdx (withGrindingP P γ) t} {y y' : Out k e}
    (h : (spAt G c y).1 = (spAt G c y').1) : G.okAt c y = G.okAt c y' :=
  (splitAt G c).test_congr_head h

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The sampler of a rest rejects exactly where the sampler rejects.** -/
theorem restSamplerAt_sample_eq_none_iff (c : ChIdx (withGrindingP P γ) t)
    (s : Fin (k + e) → Byte) :
    (restSamplerAt G c).sample s = none ↔ ((M.comp c.leaf.label).sampler c.idx).sample s = none :=
  (splitAt G c).restSampler_sample_eq_none_iff s

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The taken attempts read the heads alone**, one taken attempt per challenge. -/
theorem headSelect_attTaken : HeadSelect Sigma.fst (spAt G) (attTaken G) where
  owner_sel _ _ := rfl
  sel_congr s s' h := funext fun c => by
    have hJ : attCounters G s c = attCounters G s' c :=
      searchIndex_congr fun j hj => by
        simp only [attStream, dif_pos hj]
        exact okAt_congr_head G (h ⟨c, ⟨j, hj⟩⟩)
    exact Sigma.ext rfl (heq_of_eq (Fin.ext hJ))

/-- **The attempts with the rests of the taken ones from `f`** (`spliceSwapFun`): every attempt
keeps its stream, except the taken attempt of each challenge `c`, which keeps its head and takes
the rest of `f c`. -/
def spliceAtts (s : M.Att → Out k e) (f : ChIdx (withGrindingP P γ) t → Out k e) :
    M.Att → Out k e :=
  (spliceSwapFun Sigma.fst (spAt G) (attTaken G) (s, f)).1

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **Splicing moves no taken attempt.** -/
theorem attTaken_spliceAtts (s : M.Att → Out k e) (f : ChIdx (withGrindingP P γ) t → Out k e) :
    attTaken G (spliceAtts G s f) = attTaken G s :=
  sel_spliceSwapFun (headSelect_attTaken G) (s, f)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **Splicing keeps the taken counters.** -/
theorem attCounters_spliceAtts (s : M.Att → Out k e) (f : ChIdx (withGrindingP P γ) t → Out k e) :
    attCounters G (spliceAtts G s f) = attCounters G s :=
  funext fun c => congrArg (fun a : M.Att => a.2.1) (congrFun (attTaken_spliceAtts G s f) c)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The taken streams after splicing**: the head of the taken attempt with the rest of `f`. -/
theorem attStreams_spliceAtts (s : M.Att → Out k e) (f : ChIdx (withGrindingP P γ) t → Out k e)
    (c : ChIdx (withGrindingP P γ) t) :
    attStreams G (spliceAtts G s f) c = mixRest (spAt G) c (s (attTaken G s c)) (f c) := by
  rw [attStreams_eq, attTaken_spliceAtts]
  have hc : (attTaken G s c).1 = c := rfl
  simp only [spliceAtts, spliceSwapFun, hc, if_true]

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **Uniform attempts spliced with uniform fresh streams are uniform** (`map_splice_uniform`). -/
theorem map_spliceAtts_uniform :
    (PMF.uniformOfFintype ((M.Att → Out k e) × (ChIdx (withGrindingP P γ) t → Out k e))).map
        (fun p => spliceAtts G p.1 p.2) =
      PMF.uniformOfFintype (M.Att → Out k e) :=
  map_splice_uniform (headSelect_attTaken G)

variable (γ) in
/-- **The rest of every challenge** from base challenges `xb` and what the rests add `ex`
(`GrindRound.RestC.equiv`). -/
def restOf (xb : Chs P t)
    (ex : (c : ChIdx (withGrindingP P γ) t) → (c.dropGrinding.role γ).RestExtra)
    (c : ChIdx (withGrindingP P γ) t) : RestAt γ c :=
  GrindRound.RestC.equiv _ _ (xb c.dropGrinding, ex c)

/-- **The rests as base challenges and what they add.** -/
def restEquiv :
    ((c : ChIdx (withGrindingP P γ) t) → RestAt γ c) ≃
      Chs P t × ((c : ChIdx (withGrindingP P γ) t) → (c.dropGrinding.role γ).RestExtra) where
  toFun y := (fun c₀ => ((GrindRound.RestC.equiv _ _).symm (y (c₀.withGrinding γ))).1,
    fun c => ((GrindRound.RestC.equiv _ _).symm (y c)).2)
  invFun q := restOf γ q.1 q.2
  left_inv y := funext fun c => by
    simp only [restOf]
    exact (GrindRound.RestC.equiv _ _).apply_symm_apply (y c)
  right_inv q := by
    refine Prod.ext (funext fun c₀ => ?_) (funext fun c => ?_)
    · simp only [restOf, Equiv.symm_apply_apply]
      rfl
    · simp only [restOf, Equiv.symm_apply_apply]

variable (T : M.Preimages)

/-- **The fresh streams of the rests** `restOf γ xb ex`, drawn by preimage
(`Sampler.preStreams` at `restPreAt`). -/
def freshStreams (xb : Chs P t)
    (ex : (c : ChIdx (withGrindingP P γ) t) → (c.dropGrinding.role γ).RestExtra)
    (pre : ∀ c, (restPreAt G T c).Coins) : ChIdx (withGrindingP P γ) t → Out k e :=
  Sampler.preStreams (restPreAt G T) (restOf γ xb ex) pre

/-- **What grinding adds to the challenges** read from the taken streams `ρ` with the rests `y`
(`GrindRound.WordSplit.extraOf`): the word of each head at a `check`, the nonce of the rest at a
`nonce` role. -/
def extrasOf (ρ : ChIdx (withGrindingP P γ) t → Out k e)
    (y : (c : ChIdx (withGrindingP P γ) t) → RestAt γ c) : GrindExtras P γ t := fun c₀ =>
  (splitAt G (c₀.withGrinding γ)).extraOf ((splitAt G (c₀.withGrinding γ)).head
    (ρ (c₀.withGrinding γ)).stream) (y (c₀.withGrinding γ))

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The stream of a taken attempt after splicing with the fresh streams** is the head of the
taken attempt with the preimage of the rest. -/
theorem stream_attStreams_spliceAtts (s : M.Att → Out k e) (xb : Chs P t)
    (ex : (c : ChIdx (withGrindingP P γ) t) → (c.dropGrinding.role γ).RestExtra)
    (pre : ∀ c, (restPreAt G T c).Coins) (c : ChIdx (withGrindingP P γ) t) :
    (attStreams G (spliceAtts G s (freshStreams G T xb ex pre)) c).stream =
      (splitAt G c).withHead ((splitAt G c).head (s (attTaken G s c)).stream)
        ((restPreAt G T c).pre (restOf γ xb ex c) (pre c)) := by
  rw [attStreams_spliceAtts, ← Out.streamEquiv_apply]
  simp only [mixRest, spAt, Equiv.symm_trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply,
    freshStreams, Sampler.preStreams]
  rfl

/-- **The challenges read from the spliced taken streams** are the base challenges `xb` with
what grinding adds (`extrasOf`), when every sampler accepts some stream
(`GrindRound.WordSplit.sample_withHead_restPreimage`, `combine_eq_attach`). -/
theorem chOfStreams_spliceAtts
    (hne : ∀ c : ChIdx (withGrindingP P γ) t,
      ∃ s, (((M.comp c.leaf.label).sampler c.idx).sample s).isSome)
    (s : M.Att → Out k e) (xb : Chs P t)
    (ex : (c : ChIdx (withGrindingP P γ) t) → (c.dropGrinding.role γ).RestExtra)
    (pre : ∀ c, (restPreAt G T c).Coins) :
    M.chOfStreams (attStreams G (spliceAtts G s (freshStreams G T xb ex pre))) =
      Chs.attach xb (extrasOf G (attStreams G (spliceAtts G s (freshStreams G T xb ex pre)))
        (restOf γ xb ex)) := by
  funext c
  have hs : ((M.comp c.leaf.label).sampler c.idx).sample ((splitAt G c).withHead
        ((splitAt G c).head (s (attTaken G s c)).stream)
        ((restPreAt G T c).pre (restOf γ xb ex c) (pre c))) =
      some ((splitAt G c).combine ((splitAt G c).head (s (attTaken G s c)).stream)
        (restOf γ xb ex c)) :=
    (splitAt G c).sample_withHead_restPreimage (T c) (hne c)
      ((splitAt G c).head (s (attTaken G s c)).stream) (restOf γ xb ex c) (pre c)
  have hh := (splitAt G c).head_withHead ((splitAt G c).head (s (attTaken G s c)).stream)
    ((restPreAt G T c).pre (restOf γ xb ex c) (pre c))
  have hst := stream_attStreams_spliceAtts G T s xb ex pre c
  unfold chOfStreams
  rw [hst]
  change (Option.getD _ _) = (c.dropGrinding.role γ).attach (xb c.dropGrinding)
    ((splitAt G c).extraOf ((splitAt G c).head
      (attStreams G (spliceAtts G s (freshStreams G T xb ex pre)) c).stream)
      (restOf γ xb ex c))
  rw [hst, hh]
  rw [hs]
  have hb : GrindRound.RestC.base _ (restOf γ xb ex c) = xb c.dropGrinding := by
    simp only [GrindRound.RestC.base, restOf, Equiv.symm_apply_apply]
  exact ((splitAt G c).combine_eq_attach _ _).trans
    (congrArg (fun b => GrindRound.attach (γ c.leaf.label c.idx.1) b
      ((splitAt G c).extraOf ((splitAt G c).head (s (attTaken G s c)).stream)
        (restOf γ xb ex c))) hb)

end Draws

/-! ### The simulator at the compiled model with grinding -/

section SimCoins

variable [∀ j i, Nonempty ((P j).Challenge i)] {M} (G : Internal.GrindSearch M) (T : M.Preimages)

/-- **The simulator's draw after the joint simulator's coins**: one stream per attempt of the
search, what the rest of each challenge adds to its base challenge
(`GrindRound.RestExtra`), the coins of the preimage sampler of each challenge's rest
(`restPreAt`), and a Merkle salt and a digest per position. -/
@[ext]
structure GrindDraw where
  /-- The stream of each attempt. -/
  atts : M.Att → Out k e
  /-- What the rest of each challenge adds to its base challenge. -/
  extras : (c : ChIdx (withGrindingP P γ) t) → (c.dropGrinding.role γ).RestExtra
  /-- The coins of the preimage sampler of each challenge's rest. -/
  pre : ∀ c, (restPreAt G T c).Coins
  /-- The Merkle salt and the digest of each position. -/
  leaves : M.Pos → MerkleSalt kN × Digest k

/-- The simulator's draw as its four parts. -/
def GrindDraw.equivProd : GrindDraw G T ≃ (M.Att → Out k e) ×
    ((c : ChIdx (withGrindingP P γ) t) → (c.dropGrinding.role γ).RestExtra) ×
      (∀ c, (restPreAt G T c).Coins) × (M.Pos → MerkleSalt kN × Digest k) where
  toFun u := (u.atts, u.extras, u.pre, u.leaves)
  invFun q := ⟨q.1, q.2.1, q.2.2.1, q.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (GrindDraw G T) := Fintype.ofEquiv _ (GrindDraw.equivProd G T).symm

instance : Nonempty (GrindDraw G T) :=
  ⟨⟨fun _ => Classical.arbitrary _, fun _ => Classical.arbitrary _,
    fun _ => Classical.arbitrary _, fun _ => Classical.arbitrary _⟩⟩

/-- **The coins of the simulator after the salt**: the joint simulator's coins and the draw. -/
@[ext]
structure GrindSimCoins {Pub : Type} {MV₀ : CausalViews P t}
    (Sim : CausalJointSimulator MV₀ Pub) where
  /-- The joint simulator's coins. -/
  sim : Sim.Coins
  /-- The draw after them. -/
  draw : GrindDraw G T

/-- The simulator's coins as their two parts. -/
def GrindSimCoins.equivProd {Pub : Type} {MV₀ : CausalViews P t}
    (Sim : CausalJointSimulator MV₀ Pub) : GrindSimCoins G T Sim ≃ Sim.Coins × GrindDraw G T where
  toFun c := (c.sim, c.draw)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance {Pub : Type} {MV₀ : CausalViews P t} (Sim : CausalJointSimulator MV₀ Pub) :
    Fintype (GrindSimCoins G T Sim) :=
  Fintype.ofEquiv _ (GrindSimCoins.equivProd G T Sim).symm

instance {Pub : Type} {MV₀ : CausalViews P t} (Sim : CausalJointSimulator MV₀ Pub) :
    Nonempty (GrindSimCoins G T Sim) :=
  ⟨⟨Classical.arbitrary _, Classical.arbitrary _⟩⟩

/-- The simulator's coins have decidable equality (classically: the joint simulator's and the
preimage samplers' coins carry no decision). -/
noncomputable instance instDecidableEqGrindSimCoins {Pub : Type} {MV₀ : CausalViews P t}
    (Sim : CausalJointSimulator MV₀ Pub) : DecidableEq (GrindSimCoins G T Sim) :=
  Classical.decEq _

/-- **The attempt streams of the simulator** at the base challenges `xb`: the drawn attempt
streams, with the rest of each taken attempt replaced by the preimage of its rest
(`spliceAtts`, `freshStreams`). -/
def simAtts (xb : Chs P t) (u : GrindDraw G T) : M.Att → Out k e :=
  spliceAtts G u.atts (freshStreams G T xb u.extras u.pre)

/-- **The counters the simulated search takes.** -/
def simCounters (xb : Chs P t) (u : GrindDraw G T) : ChIdx (withGrindingP P γ) t → ℕ :=
  attCounters G (simAtts G T xb u)

/-- **What grinding adds in the simulator** (`extrasOf` at its taken streams). -/
def simExtras (xb : Chs P t) (u : GrindDraw G T) : GrindExtras P γ t :=
  extrasOf G (attStreams G (simAtts G T xb u)) (restOf γ xb u.extras)

/-- **The compiled challenges of the simulator**: the base challenges `xb` with what grinding
adds. -/
def simChs (xb : Chs P t) (u : GrindDraw G T) : Chs (withGrindingP P γ) t :=
  Chs.attach xb (simExtras G T xb u)

end SimCoins

section SimDefs

variable [∀ j i, Nonempty ((P j).Challenge i)] {M} {MV₀ : CausalViews P t}
  (VR : M.ViewRead (MV₀.withGrinding γ)) {Pub : Type} (B : ℕ)
  [∀ j i, Fintype ((M.comp j).MessageWrite i)] (G : Internal.GrindSearch M) (pub : X → Pub)
  (Sim : CausalJointSimulator MV₀ Pub) (T : M.Preimages)

/-- **The compiled view at the counters `J`** read off the base view `v`: `v` with what grinding
adds (`CausalView.withGrinding`), the nonces of the counters set (`CausalView.setNonces`). -/
def simView (v : CausalView MV₀) (u : GrindDraw G T) (J : ChIdx (withGrindingP P γ) t → ℕ) :
    CausalView (MV₀.withGrinding γ) :=
  (v.withGrinding (simExtras G T v.challenges u)).setNonces (M.nonceCounter J)

/-- **The leaf digests of the simulated proof**: at an opened position, the leaf hash of its
Merkle salt and the column read off the view at the taken counters; the drawn digest
elsewhere. -/
def simLeaf (h : Query k kN kS L → Out k e) (x : X) (v : CausalView MV₀) (u : GrindDraw G T)
    (q : M.Pos) : Digest k :=
  if q ∈ VR.posC x (simChs G T v.challenges u) then
    MerkleTree.leafDigest h ⟨(u.leaves q).1, VR.colOf x (simChs G T v.challenges u)
      (simView G T v u (simCounters G T v.challenges u)) q⟩
  else (u.leaves q).2

/-- **The simulated reply at a base view and a draw**: the writes read off the view at the taken
counters, the opened positions with their Merkle salts and the columns read off the view, the
drawn digests elsewhere, the proof built with the oracle seen through `H` (bounded), and the
oracle programmed at the key of every attempt (`simAssignAtt`): the taken attempt of each
challenge with its spliced stream, the others with their drawn streams, each key at the writes
of its counters; the empty response if no writes can be read off the view. -/
def grindRun (H : Bits (queryBits k kN kS L) → XOut k e) (x : X) (σ : FiatShamirSalt kS)
    (v : CausalView MV₀) (u : GrindDraw G T) :
    NARG.SimOutput (Bits (queryBits k kN kS L)) (XOut k e) (M.Response B) :=
  (VR.writesOf x (simChs G T v.challenges u)
      (simView G T v u (simCounters G T v.challenges u))).elim ⟨none, []⟩ fun w0 =>
    ⟨SPBCS.Internal.encodeTotal M B
        (M.buildProof (chainOracle H) σ w0 (simLeaf VR G T (chainOracle H) x v u)
          ((VR.posC x (simChs G T v.challenges u)).map fun q =>
            ⟨(u.leaves q).1, VR.colOf x (simChs G T v.challenges u)
              (simView G T v u (simCounters G T v.challenges u)) q⟩)
          (VR.posC x (simChs G T v.challenges u))),
      (M.simAssignAtt (chainOracle H) ⟨σ, x⟩ (simAtts G T v.challenges u)
          (attStreams G (simAtts G T v.challenges u))
          (fun J => (VR.writesOf x (simChs G T v.challenges u) (simView G T v u J)).getD w0)
          (simLeaf VR G T (chainOracle H) x v u) (simCounters G T v.challenges u)).map
        fun qa => ⟨Query.toBits qa.input, (outEquiv k e).symm qa.output⟩⟩

/-- **The simulator of the spBCS compiler with grinding at a joint simulator of the base view**:
from the salt and its coins, the joint simulator's view `v` at the public statement `pub x`, the
base challenges `v.challenges`; one stream per attempt of the search, the counters the search
takes on their heads, and at each challenge the taken attempt's head with the preimage of the
rest of its challenge (`simAtts`); the compiled challenges, the base challenges with what grinding
adds (`simChs`); and the reply `grindRun` over the views read off `v` (`simView`).

Running time: polynomial in the proof size. One run of the joint simulator `Sim` (polynomial by
its own Running time paragraph); one run of the preimage sampler of each challenge's rest
(`GrindRound.WordSplit.restPreimage`, polynomial by its own cost statement); one test of the head
of each attempt (`Internal.GrindSearch.okAt`); reading the writes and opened columns off the views with the
read-off functions of the view laws, once per attempt. Oracle points: one `leaf` query per opened
position, at most `nLeaves - 1` `node` queries per tree, one `transcript` query per site, and one
`transcript` query per attempt (its key, holding the chains its leaf reads in full, at most `nJ`
final digests and its leaf's items at the writes of its counters); the assignment list programs
one point per attempt, at most `keyCount` points (`card_att_le_keyCount`). This running time is
argued here, not proved in Lean. -/
def niGrindSimulator :
    NARG.SimulatorFn (Bits (queryBits k kN kS L)) (XOut k e) X (M.Response B)
      (SaltedCoins (FiatShamirSalt kS) (GrindSimCoins G T Sim)) where
  run H x a := grindRun VR B G T H x a.salt (Sim.sim (pub x) a.coins.sim) a.coins.draw
  coins_nonempty := inferInstance

end SimDefs

/-! ### Uniform draws as one draw -/

section UniformPairs

variable {A A' B C : Type} [Fintype A] [Nonempty A] [Fintype A'] [Nonempty A'] [Fintype B]
  [Nonempty B]

omit [Fintype A'] [Nonempty A'] in
/-- **A uniform draw then a uniform draw is one uniform draw of the pair.** -/
theorem uniform_bind_map_eq (g : A → B → C) :
    (PMF.uniformOfFintype A).bind (fun a => (PMF.uniformOfFintype B).map (g a)) =
      (PMF.uniformOfFintype (A × B)).map fun p => g p.1 p.2 := by
  rw [PMF.uniformOfFintype_prod_eq_bind, PMF.map_bind]
  congr 1
  funext a
  rw [PMF.map_comp]
  rfl

/-- **A uniform-preserving map on the first component of a uniform pair** keeps it uniform. -/
theorem map_fst_uniform_eq {φ : A → A'}
    (hφ : (PMF.uniformOfFintype A).map φ = PMF.uniformOfFintype A') :
    (PMF.uniformOfFintype (A × B)).map (fun p => (φ p.1, p.2)) = PMF.uniformOfFintype (A' × B) := by
  rw [PMF.uniformOfFintype_prod_eq_bind, PMF.map_bind, PMF.uniformOfFintype_prod_eq_bind, ← hφ,
    PMF.bind_map]
  congr 1
  funext a
  rw [PMF.map_comp]
  rfl

end UniformPairs

/-! ### The simulator's proofs -/

section SimProofs

variable [∀ j i, Nonempty ((P j).Challenge i)] {Pub : Type}
  [∀ j i, Fintype ((M.comp j).MessageWrite i)]
variable {M} (B : ℕ) (G : Internal.GrindSearch M) {E : (j : ι) → (M.comp j).Encoder}
  {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x}
  {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) {Wit R : Type}
  [Fintype R] [Nonempty R] (honest : Wit → R → CausalProver P t X) (pub : X → Pub)
  (Sim : CausalJointSimulator MV₀ Pub) (T : M.Preimages)

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
open Classical in
/-- **The spBCS compiler is local in its salt at the simulator with grinding.** -/
theorem saltedLocal :
    SaltedLocal M.saltOfBits (M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs)
      (PMF.uniformOfFintype _) (niGrindSimulator VE.toViewRead B G pub Sim T) where
  prove_congr H H' x w c hH := by
    simp only [niProverZKM]
    rw [prove_eq_honestProof, prove_eq_honestProof,
      honestProof_congr_salt G E ((honest w c.coins.iop).withGrinding γ) x c.coins.merkleSalts
        c.salt (Qs x) fun q hq => by
      simp only [chainOracle]
      rw [hH _ (by rw [M.saltOfBits_toBits]; exact hq)]]
    rfl
  run_congr H H' x s hH := by
    have hh : ∀ q, M.querySalt q = none ∨ M.querySalt q = some s.salt →
        chainOracle H q = chainOracle H' q := fun q hq => by
      simp only [chainOracle]
      rw [hH _ (by rw [M.saltOfBits_toBits]; exact hq)]
    have hleaf : ∀ a b, chainOracle H (.leaf a b) = chainOracle H' (.leaf a b) := fun a b =>
      hh _ (Or.inl rfl)
    have hnode : ∀ l r, chainOracle H (.node l r) = chainOracle H' (.node l r) := fun l r =>
      hh _ (Or.inl rfl)
    have hld : simLeaf VE.toViewRead G T (chainOracle H) x (Sim.sim (pub x) s.coins.sim)
        s.coins.draw = simLeaf VE.toViewRead G T (chainOracle H') x
          (Sim.sim (pub x) s.coins.sim) s.coins.draw := by
      funext q
      simp only [simLeaf, MerkleTree.leafDigest, hleaf]
    simp only [niGrindSimulator, grindRun, hld]
    rcases VE.writesOf x _ _ with _ | w0
    · rfl
    simp only [Option.elim_some, simAssignAtt, M.buildProof_congr hleaf hnode]
    congr 3
    funext a
    rw [simKey_congr _ hleaf hnode (fun b hb => hh _ (Or.inr hb))]
  run_salt H x s a ha := by
    simp only [niGrindSimulator, grindRun] at ha
    cases hs : VE.writesOf x (simChs G T (Sim.sim (pub x) s.coins.sim).challenges s.coins.draw)
        (simView G T (Sim.sim (pub x) s.coins.sim) s.coins.draw
          (simCounters G T (Sim.sim (pub x) s.coins.sim).challenges s.coins.draw)) with
    | none =>
      simp only [ViewEncoder.toViewRead, hs, Option.elim_none] at ha
      exact absurd ha List.not_mem_nil
    | some w0 =>
      simp only [ViewEncoder.toViewRead, hs, Option.elim_some, List.mem_map] at ha
      obtain ⟨qa, hqa, rfl⟩ := ha
      simp only [simAssignAtt, List.mem_map] at hqa
      obtain ⟨c, -, rfl⟩ := hqa
      rw [M.saltOfBits_toBits]
      rfl
  coins_eq := rfl

variable (H : Bits (queryBits k kN kS L) → XOut k e) (x : X)

/-- The simulated reply on the slice `F` of `σ` at the base view `v` and the draw `u`. -/
noncomputable def simOutG (σ : FiatShamirSalt kS) (v : CausalView MV₀) (u : GrindDraw G T)
    (F : Bits (queryBits k kN kS L) → XOut k e) :
    EnvReply (M.Response B) (Bits (queryBits k kN kS L) → XOut k e) :=
  let H' := replaceSlice M.saltOfBits σ H F
  let r := grindRun VE.toViewRead B G T H' x σ v u
  ⟨some r.proof, H'.reprogram r.assignments⟩

/-- `innerSG`: the slice of the simulator at the salt `σ`. -/
noncomputable def innerSG (σ : FiatShamirSalt kS) :
    PMF (EnvReply (M.Response B) (Bits (queryBits k kN kS L) → XOut k e)) :=
  (PMF.uniformOfFintype
    (FreshSlice (Bits (queryBits k kN kS L)) (XOut k e) (GrindSimCoins G T Sim))).map
    fun a => simOutG B G VE T H x σ (Sim.sim (pub x) a.coins.sim) a.coins.draw a.slice

omit [∀ j i, Nonempty ((P j).Challenge i)] [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
open Classical in
theorem simSlice_grind_eq_bind :
    simSlice M.saltOfBits (niGrindSimulator VE.toViewRead B G pub Sim T) H x =
      (PMF.uniformOfFintype (FiatShamirSalt kS)).bind fun σ =>
        innerSG B G VE pub Sim T H x σ := by
  rw [simSlice, FreshSlice.map_uniformOfFintype_salted]
  rfl

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- `innerSG` as the joint simulator's view, then the draw and the slice. -/
theorem innerSG_eq_bind (σ : FiatShamirSalt kS) :
    innerSG B G VE pub Sim T H x σ =
      (Sim.law (pub x)).bind fun v =>
        (PMF.uniformOfFintype (GrindDraw G T × (Bits (queryBits k kN kS L) → XOut k e))).map
          fun q => simOutG B G VE T H x σ v q.1 q.2 := by
  let eq : Sim.Coins × (GrindDraw G T × (Bits (queryBits k kN kS L) → XOut k e)) ≃
      FreshSlice (Bits (queryBits k kN kS L)) (XOut k e) (GrindSimCoins G T Sim) :=
    { toFun := fun a => ⟨⟨a.1, a.2.1⟩, a.2.2⟩
      invFun := fun b => (b.coins.sim, b.coins.draw, b.slice)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [innerSG, ← PMF.map_uniformOfFintype_equiv eq, PMF.map_comp,
    PMF.uniformOfFintype_prod_eq_bind, PMF.map_bind, CausalJointSimulator.law, PMF.bind_map]
  congr 1
  funext c
  rw [PMF.map_comp]
  rfl

/-! #### The hybrid at the simulator's draws -/

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The simulated reply at the base view of a run** is the reply of `innerD` at the spliced
attempt streams of the draw, when every sampler accepts some stream: the writes and the opened
columns read off the view are those of the run with grinding at the compiled challenges
(`view_searchRun`, `view_withGrinding_run`). -/
theorem simOutG_view
    (hne : ∀ c : ChIdx (withGrindingP P γ) t,
      ∃ s, (((M.comp c.leaf.label).sampler c.idx).sample s).isSome)
    (σ : FiatShamirSalt kS) (prv₀ : CausalProver P t X) (xb : Chs P t) (u : GrindDraw G T)
    (F : Bits (queryBits k kN kS L) → XOut k e) :
    simOutG B G VE T H x σ (MV₀.view (prv₀.run x xb)) u F =
      mixOutA VE G B H x σ (prv₀.withGrinding γ) ⟨F, simAtts G T xb u⟩ u.leaves := by
  have hv : (MV₀.view (prv₀.run x xb)).challenges = xb := CausalProver.challenges_run prv₀ x xb
  have hch : M.chOfStreams (attStreams G (simAtts G T xb u)) = simChs G T xb u :=
    chOfStreams_spliceAtts G T hne u.atts xb u.extras u.pre
  -- the views read off the base view are the views of the search runs with grinding
  have hview : ∀ J, simView G T (MV₀.view (prv₀.run x xb)) u J =
      (MV₀.withGrinding γ).view (M.searchRun (prv₀.withGrinding γ) x (simChs G T xb u) J) := fun J => by
    rw [M.view_searchRun, simChs, CausalViews.view_withGrinding_run, simView, hv]
  have hw : ∀ J, VE.writesOf x (simChs G T xb u)
      ((MV₀.withGrinding γ).view (M.searchRun (prv₀.withGrinding γ) x (simChs G T xb u) J)) =
        some (honestWrite' E (prv₀.withGrinding γ) x (attStreams G (simAtts G T xb u)) J) :=
    fun J => by
      rw [VE.writesOf_obs]
      congr 1
      funext p i rts
      simp only [honestWrite', hch]
      rw [M.searchRun_message]
  have hcol : ∀ J, ∀ q ∈ VE.posC x (simChs G T xb u), VE.colOf x (simChs G T xb u)
      ((MV₀.withGrinding γ).view (M.searchRun (prv₀.withGrinding γ) x (simChs G T xb u) J)) q =
        (E q.leaf.label).cols q.pos.msg
          (M.honestMsg (prv₀.withGrinding γ) x (simChs G T xb u) J q.leaf q.pos.msg)
          q.pos.tree q.pos.leaf := fun J q hq => by
    have hl := VE.pos_eq x (M.buildChains (chainOracle H) (attStreams G (simAtts G T xb u))
      (honestWrite' E (prv₀.withGrinding γ) x (attStreams G (simAtts G T xb u)) J)
      (fun q => (u.leaves q).2)) (simChs G T xb u) (M.writesAll_buildChains _ _ _ _)
    rw [VE.colOf_obs x _ (simChs G T xb u) _ (M.challengesAre_searchRun _ x _ J) q (hl ▸ hq),
      M.searchRun_message]
  have hld : simLeaf VE.toViewRead G T (chainOracle (replaceSlice M.saltOfBits σ H F)) x
      (MV₀.view (prv₀.run x xb)) u = mixDigest VE H x (prv₀.withGrinding γ)
        (fun q => (u.leaves q).1) (fun q => (u.leaves q).2) (attStreams G (simAtts G T xb u))
        (attCounters G (simAtts G T xb u)) := by
    funext q
    simp only [simLeaf, hv, hview, simCounters, mixDigest, hch, honestDigest]
    split_ifs with hq
    · rw [leafDigest_replaceSlice, hcol _ q hq]
    · rfl
  have hops : (VE.posC x (simChs G T xb u)).map (fun q => MerkleLeaf.mk (u.leaves q).1
      (VE.colOf x (simChs G T xb u) ((MV₀.withGrinding γ).view (M.searchRun (prv₀.withGrinding γ) x
        (simChs G T xb u) (attCounters G (simAtts G T xb u)))) q)) =
      (VE.posC x (simChs G T xb u)).map (fun q => MerkleLeaf.mk (u.leaves q).1
        ((E q.leaf.label).cols q.pos.msg (M.honestMsg (prv₀.withGrinding γ) x (simChs G T xb u)
          (attCounters G (simAtts G T xb u)) q.leaf q.pos.msg) q.pos.tree q.pos.leaf)) :=
    List.map_congr_left fun q hq => by rw [hcol _ q hq]
  simp only [ViewEncoder.toViewRead] at hld
  simp only [simOutG, grindRun, ViewEncoder.toViewRead, hv, hview, hw, Option.elim_some,
    Option.getD_some, mixOutA, outBA, honestOpened, hch, simCounters]
  rw [hld, hops, simAssignAtt_honestWrite]

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The fresh streams drawn by preimage at uniform base challenges and extras** are the
preimages of uniform rests (`restEquiv`). -/
theorem map_freshStreams_eq_bind :
    (PMF.uniformOfFintype ((Chs P t × ((c : ChIdx (withGrindingP P γ) t) →
        (c.dropGrinding.role γ).RestExtra)) × ∀ c, (restPreAt G T c).Coins)).map
        (fun p => freshStreams G T p.1.1 p.1.2 p.2) =
      (PMF.uniformOfFintype ((c : ChIdx (withGrindingP P γ) t) → RestAt γ c)).bind
        (Sampler.preLaw (restPreAt G T)) := by
  rw [show Sampler.preLaw (restPreAt G T) = fun y =>
      (PMF.uniformOfFintype (∀ c, (restPreAt G T c).Coins)).map
        (Sampler.preStreams (restPreAt G T) y) from rfl]
  rw [uniform_bind_map_eq, ← PMF.map_uniformOfFintype_equiv
    (Equiv.prodCongr (restEquiv (γ := γ) (P := P) (t := t)).symm (Equiv.refl _)), PMF.map_comp]
  rfl

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The fresh streams are uniform up to the overrun**: a uniform stream per challenge and the
preimage streams of uniform rests are within the probability that some sampler rejects
(`Sampler.tvDist_preLaw_le` at the samplers of the rests, which reject where the samplers
reject). -/
theorem tvDist_freshStreams_le :
    PMF.tvDist (PMF.uniformOfFintype (ChIdx (withGrindingP P γ) t → Out k e))
      ((PMF.uniformOfFintype ((Chs P t × ((c : ChIdx (withGrindingP P γ) t) →
        (c.dropGrinding.role γ).RestExtra)) × ∀ c, (restPreAt G T c).Coins)).map
        (fun p => freshStreams G T p.1.1 p.1.2 p.2)) ≤ M.overrun.toReal := by
  classical
  rw [map_freshStreams_eq_bind]
  refine (Sampler.tvDist_preLaw_le (restPreAt G T)).trans ?_
  have hev : ∀ g : ChIdx (withGrindingP P γ) t → Out k e,
      (∃ c, (restSamplerAt G c).sample (g c).stream = none) ↔
        ∃ c, ((M.comp c.leaf.label).sampler c.idx).sample (g c).stream = none :=
    fun g => exists_congr fun c => restSamplerAt_sample_eq_none_iff G c _
  simp only [hev]
  exact ENNReal.toReal_mono M.overrun_ne_top M.prob_reject_le

variable (prv : R → CausalProver (withGrindingP P γ) t X)

/-- The attempt streams and the leaves of `innerD`. -/
abbrev AttLeaves : Type := (M.Att → Out k e) × (M.Pos → MerkleSalt kN × Digest k)

/-- **`innerD` on the slice `F`**: the reply of `innerD` with the slice answered by `F`, at
uniform causal prover's coins, attempt streams and leaves. -/
noncomputable def innerDF (σ : FiatShamirSalt kS) (F : Bits (queryBits k kN kS L) → XOut k e) :
    PMF (EnvReply (M.Response B) (Bits (queryBits k kN kS L) → XOut k e)) :=
  (PMF.uniformOfFintype (R × M.AttLeaves)).map fun o =>
    mixOutA VE G B H x σ (prv o.1) ⟨F, o.2.1⟩ o.2.2

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **`innerD` is the average of `innerDF` over the slice.** -/
theorem innerD_eq_bind_slice (σ : FiatShamirSalt kS) :
    innerD VE G B H x prv σ =
      (PMF.uniformOfFintype (Bits (queryBits k kN kS L) → XOut k e)).bind
        (innerDF B G VE H x prv σ) := by
  let eq : (Bits (queryBits k kN kS L) → XOut k e) × (R × M.AttLeaves) ≃ M.LeafDraw R :=
    { toFun := fun a => ⟨a.2.1, ⟨a.1, a.2.2.1⟩, a.2.2.2⟩
      invFun := fun d => (d.draw.slice, (d.iop, (d.draw.atts, d.leaves)))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [innerD, ← PMF.map_uniformOfFintype_equiv eq, PMF.map_comp,
    PMF.uniformOfFintype_prod_eq_bind, PMF.map_bind]
  congr 1
  funext F
  rw [innerDF, PMF.map_comp]
  rfl

/-- **The kernel of `innerDF` at its attempt streams and leaves**: uniform causal prover's
coins. -/
noncomputable def attKernel (σ : FiatShamirSalt kS) (F : Bits (queryBits k kN kS L) → XOut k e)
    (a : M.AttLeaves) : PMF (EnvReply (M.Response B) (Bits (queryBits k kN kS L) → XOut k e)) :=
  (PMF.uniformOfFintype R).map fun r => mixOutA VE G B H x σ (prv r) ⟨F, a.1⟩ a.2

/-- **Splicing fresh streams `f` into uniform attempt streams.** -/
noncomputable def spliceKernel (f : ChIdx (withGrindingP P γ) t → Out k e) : PMF M.AttLeaves :=
  (PMF.uniformOfFintype M.AttLeaves).map fun a => (spliceAtts G a.1 f, a.2)

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **`innerDF` at spliced uniform fresh streams** (`map_spliceAtts_uniform`). -/
theorem innerDF_eq_splice (σ : FiatShamirSalt kS) (F : Bits (queryBits k kN kS L) → XOut k e) :
    innerDF B G VE H x prv σ F =
      ((PMF.uniformOfFintype (ChIdx (withGrindingP P γ) t → Out k e)).bind
        (spliceKernel G)).bind (attKernel B G VE H x prv σ F) := by
  have hQ : (PMF.uniformOfFintype (ChIdx (withGrindingP P γ) t → Out k e)).bind
      (spliceKernel G) = PMF.uniformOfFintype M.AttLeaves := by
    rw [show spliceKernel G = fun f => (PMF.uniformOfFintype M.AttLeaves).map
        fun a => (spliceAtts G a.1 f, a.2) from rfl]
    rw [uniform_bind_map_eq]
    let eq : ((M.Att → Out k e) × (ChIdx (withGrindingP P γ) t → Out k e)) ×
        (M.Pos → MerkleSalt kN × Digest k) ≃
          (ChIdx (withGrindingP P γ) t → Out k e) × M.AttLeaves :=
      { toFun := fun p => (p.1.2, (p.1.1, p.2))
        invFun := fun q => ((q.2.1, q.1), q.2.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    rw [← PMF.map_uniformOfFintype_equiv eq, PMF.map_comp]
    exact map_fst_uniform_eq (map_spliceAtts_uniform G)
  rw [hQ]
  unfold attKernel
  rw [uniform_bind_map_eq]
  let eq : M.AttLeaves × R ≃ R × M.AttLeaves := Equiv.prodComm _ _
  rw [innerDF, ← PMF.map_uniformOfFintype_equiv eq, PMF.map_comp]
  rfl

variable (w : Wit)

/-- **The honest view at the simulator's draws, on the slice `F`**: the base view of the honest
run, then the simulated reply at a uniform draw. -/
noncomputable def innerVF (σ : FiatShamirSalt kS) (F : Bits (queryBits k kN kS L) → XOut k e) :
    PMF (EnvReply (M.Response B) (Bits (queryBits k kN kS L) → XOut k e)) :=
  (MV₀.honestView honest x w).bind fun v =>
    (PMF.uniformOfFintype (GrindDraw G T)).map fun u => simOutG B G VE T H x σ v u F

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The honest view at the simulator's draws is `innerDF` at the preimage fresh streams**,
when every sampler accepts some stream (`simOutG_view`). -/
theorem innerVF_eq_splice
    (hne : ∀ c : ChIdx (withGrindingP P γ) t,
      ∃ s, (((M.comp c.leaf.label).sampler c.idx).sample s).isSome)
    (σ : FiatShamirSalt kS) (F : Bits (queryBits k kN kS L) → XOut k e) :
    innerVF B G VE honest T H x w σ F =
      (((PMF.uniformOfFintype ((Chs P t × ((c : ChIdx (withGrindingP P γ) t) →
        (c.dropGrinding.role γ).RestExtra)) × ∀ c, (restPreAt G T c).Coins)).map
        (fun p => freshStreams G T p.1.1 p.1.2 p.2)).bind (spliceKernel G)).bind
        (attKernel B G VE H x (fun r => (honest w r).withGrinding γ) σ F) := by
  rw [innerVF, CausalViews.honestView_eq_map, PMF.bind_map, PMF.bind_bind, PMF.bind_map]
  simp only [Function.comp_def, spliceKernel, PMF.bind_map, attKernel, uniform_bind_map_eq]
  simp only [simOutG_view B G VE T H x hne]
  let eq : (Chs P t × R) × GrindDraw G T ≃
      ((Chs P t × ((c : ChIdx (withGrindingP P γ) t) → (c.dropGrinding.role γ).RestExtra)) ×
        ∀ c, (restPreAt G T c).Coins) × (M.AttLeaves × R) :=
    { toFun := fun a => (((a.1.1, a.2.extras), a.2.pre), ((a.2.atts, a.2.leaves), a.1.2))
      invFun := fun b => ((b.1.1.1, b.2.2), ⟨b.2.1.1, b.1.1.2, b.1.2, b.2.1.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← PMF.map_uniformOfFintype_equiv eq, PMF.map_comp]
  rfl

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The fresh rests**: on every slice, `innerDF` and the honest view at the simulator's draws
are within the overrun. -/
theorem tvDist_innerDF_innerVF_le (σ : FiatShamirSalt kS)
    (F : Bits (queryBits k kN kS L) → XOut k e) :
    innerDF B G VE H x (fun r => (honest w r).withGrinding γ) σ F ≈[M.overrun.toReal]
      innerVF B G VE honest T H x w σ F := by
  classical
  by_cases hne : ∀ c : ChIdx (withGrindingP P γ) t,
      ∃ s, (((M.comp c.leaf.label).sampler c.idx).sample s).isSome
  · rw [innerDF_eq_splice, innerVF_eq_splice B G VE honest T H x w hne]
    exact (PMF.tvDist_bind_right_le _ _ _).trans
      ((PMF.tvDist_bind_right_le _ _ _).trans (tvDist_freshStreams_le G T))
  · obtain ⟨c, hc⟩ := not_forall.1 hne
    have hone : Pr[ρ ← (ChIdx (withGrindingP P γ) t → Out k e) :
        ∃ c : ChIdx (withGrindingP P γ) t,
          ((M.comp c.leaf.label).sampler c.idx).sample (ρ c).stream = none] = 1 := by
      rw [probUniform_eq_card_div, Finset.filter_true_of_mem fun ρ _ =>
        ⟨c, Option.not_isSome_iff_eq_none.1 fun h => hc ⟨_, h⟩⟩, Finset.card_univ]
      exact ENNReal.div_self (by simp) (ENNReal.natCast_ne_top _)
    have hov : 1 ≤ M.overrun.toReal := by
      have := ENNReal.toReal_mono M.overrun_ne_top (hone ▸ M.prob_reject_le)
      simpa using this
    exact (PMF.tvDist_le_one _ _).trans hov

/-- **The simulator on the slice `F`**: the joint simulator's view, then the simulated reply at a
uniform draw. -/
noncomputable def innerSF (σ : FiatShamirSalt kS) (F : Bits (queryBits k kN kS L) → XOut k e) :
    PMF (EnvReply (M.Response B) (Bits (queryBits k kN kS L) → XOut k e)) :=
  (Sim.law (pub x)).bind fun v =>
    (PMF.uniformOfFintype (GrindDraw G T)).map fun u => simOutG B G VE T H x σ v u F

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **`innerSG` is the average of `innerSF` over the slice.** -/
theorem innerSG_eq_bind_slice (σ : FiatShamirSalt kS) :
    innerSG B G VE pub Sim T H x σ =
      (PMF.uniformOfFintype (Bits (queryBits k kN kS L) → XOut k e)).bind
        (innerSF B G VE pub Sim T H x σ) := by
  rw [innerSG_eq_bind]
  have hsw : ∀ v : CausalView MV₀,
      (PMF.uniformOfFintype (GrindDraw G T × (Bits (queryBits k kN kS L) → XOut k e))).map
        (fun q => simOutG B G VE T H x σ v q.1 q.2) =
      (PMF.uniformOfFintype (Bits (queryBits k kN kS L) → XOut k e)).bind fun F =>
        (PMF.uniformOfFintype (GrindDraw G T)).map fun u => simOutG B G VE T H x σ v u F := by
    intro v
    rw [uniform_bind_map_eq, ← PMF.map_uniformOfFintype_equiv (Equiv.prodComm _ _),
      PMF.map_comp]
    rfl
  simp only [hsw]
  exact PMF.bind_comm _ _ _

variable {rel : Set (X × Wit)} {δ : ℝ≥0}

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The view**: on every slice, the honest view at the simulator's draws and the simulator are
within the HVZK error. -/
theorem tvDist_innerVF_innerSF_le (hvzk : CausalHVZK MV₀ rel honest pub Sim δ)
    (hw : (x, w) ∈ rel) (σ : FiatShamirSalt kS) (F : Bits (queryBits k kN kS L) → XOut k e) :
    innerVF B G VE honest T H x w σ F ≈[δ] innerSF B G VE pub Sim T H x σ F :=
  (PMF.tvDist_bind_right_le _ _ _).trans (hvzk x w hw)

omit [∀ j i, Fintype ((M.comp j).MessageWrite i)] in
/-- **The simulator step on one slice**: `innerDF` and the simulator are within
`overrun + δ`. -/
theorem tvDist_innerDF_innerSF_le (hvzk : CausalHVZK MV₀ rel honest pub Sim δ)
    (hw : (x, w) ∈ rel) (σ : FiatShamirSalt kS) (F : Bits (queryBits k kN kS L) → XOut k e) :
    innerDF B G VE H x (fun r => (honest w r).withGrinding γ) σ F
      ≈[M.overrun.toReal + δ] innerSF B G VE pub Sim T H x σ F :=
  (PMF.tvDist_triangle _ (innerVF B G VE honest T H x w σ F) _).trans
    (add_le_add (tvDist_innerDF_innerVF_le B G VE honest T H x w σ F)
      (tvDist_innerVF_innerSF_le B G VE honest pub Sim T H x w hvzk hw σ F))

/-- **The simulator step**: `innerD` and the simulator are within `overrun + δ`. -/
theorem tvDist_innerD_innerSG_le (hvzk : CausalHVZK MV₀ rel honest pub Sim δ)
    (hw : (x, w) ∈ rel) (σ : FiatShamirSalt kS) :
    innerD VE G B H x (fun r => (honest w r).withGrinding γ) σ
      ≈[M.overrun.toReal + δ] innerSG B G VE pub Sim T H x σ := by
  rw [innerD_eq_bind_slice, innerSG_eq_bind_slice]
  refine (PMF.tvDist_uniformOfFintype_bind_le _ _).trans ?_
  exact (Finset.expect_le_expect fun F _ =>
    tvDist_innerDF_innerSF_le B G VE honest pub Sim T H x w hvzk hw σ F).trans_eq
      (Finset.expect_const Finset.univ_nonempty _)

/-- **One merge proof on a fresh slice, at one salt**: the honest reply and the simulated
reply are within `oneProofBound δ H`. -/
theorem tvDist_innerR_innerSG_le (hc : ColsIgnoreNonce E)
    (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) (hw : (x, w) ∈ rel) (σ : FiatShamirSalt kS) :
    (innerR (E := E) (Qs := Qs) G B H x (fun r => (honest w r).withGrinding γ) σ)
      ≈[M.oneProofBound δ H]
      (innerSG B G VE pub Sim T H x σ) := by
  have h1 := tvDist_innerR_innerL_le VE G B H x (fun r => (honest w r).withGrinding γ) hc σ
  have h2 := tvDist_innerL_innerD_le VE G B H x (fun r => (honest w r).withGrinding γ) hc σ
  have h3 := tvDist_innerD_innerSG_le B G VE honest pub Sim T H x w hvzk hw σ
  have t1 := PMF.tvDist_triangle
    (innerR (E := E) (Qs := Qs) G B H x (fun r => (honest w r).withGrinding γ) σ)
    (innerL VE G B H x (fun r => (honest w r).withGrinding γ) σ)
    (innerSG B G VE pub Sim T H x σ)
  have t2 := PMF.tvDist_triangle (innerL VE G B H x (fun r => (honest w r).withGrinding γ) σ)
    (innerD VE G B H x (fun r => (honest w r).withGrinding γ) σ)
    (innerSG B G VE pub Sim T H x σ)
  simp only [SPBCS.oneProofBound]
  linarith

end SimProofs

section SliceClose

variable [∀ j i, Nonempty ((P j).Challenge i)] {Pub : Type}
  [∀ j i, Fintype ((M.comp j).MessageWrite i)]
variable {M} (B : ℕ) (G : Internal.GrindSearch M) {E : (j : ι) → (M.comp j).Encoder}
  {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x}
  {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) {Wit R : Type}
  [Fintype R] [Nonempty R] (honest : Wit → R → CausalProver P t X) (pub : X → Pub)
  (Sim : CausalJointSimulator MV₀ Pub) (T : M.Preimages)
  {rel : Set (X × Wit)} {δ : ℝ≥0}

open Classical in
/-- **One merge proof is simulated on a fresh slice** at the bound `oneProofBound δ`.

Hypotheses: `hc`, the encoders' columns ignore the nonce (`ColsIgnoreNonce`); `hvzk`,
honest-verifier zero knowledge of the base composite (`CausalHVZK`, CY24 Definition 23.1.8) at
the joint simulator `Sim`. -/
theorem sliceClose (hc : ColsIgnoreNonce E) (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    SliceClose M.saltOfBits (fun x w => (x, w) ∈ rel)
      (M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs)
      (niGrindSimulator VE.toViewRead B G pub Sim T) (M.oneProofBound δ) where
  close H x w hw := by
    rw [realSlice_eq_bind G B H x (fun w r => (honest w r).withGrinding γ) w,
      simSlice_grind_eq_bind B G VE pub Sim T H x]
    refine (PMF.tvDist_uniformOfFintype_bind_le _ _).trans ?_
    calc 𝔼 σ, PMF.tvDist
          (innerR (E := E) (Qs := Qs) G B H x (fun r => (honest w r).withGrinding γ) σ)
          (innerSG B G VE pub Sim T H x σ)
        ≤ 𝔼 _σ : FiatShamirSalt kS, M.oneProofBound δ H := Finset.expect_le_expect fun σ _ =>
          tvDist_innerR_innerSG_le B G VE honest pub Sim T H x w hc hvzk hw σ
      _ = M.oneProofBound δ H := Finset.expect_const Finset.univ_nonempty _
  nonneg H := by
    have h1 := SPBCS.leafMax_nonneg (kN := kN) (L := L) H
    simp only [SPBCS.oneProofBound]
    positivity
  congr H H' hH := by
    have hcomp : ∀ col : Bytes L, (Out.digest ∘ fun b => outEquiv k e (H b)) ∘
        (fun ν : MerkleSalt kN => Query.toBits (.leaf ν col)) =
        (Out.digest ∘ fun b => outEquiv k e (H' b)) ∘
          (fun ν : MerkleSalt kN => Query.toBits (.leaf ν col)) :=
      fun col => funext fun ν => by
        simp only [Function.comp_apply]
        rw [hH _ (by rw [M.saltOfBits_toBits]; rfl)]
    have : SPBCS.leafMax (fun b => outEquiv k e (H b)) =
        SPBCS.leafMax (fun b => outEquiv k e (H' b)) := by
      simp only [SPBCS.leafMax, digestLaw, hcomp]
    simp only [SPBCS.oneProofBound, this]

end SliceClose

/-! ### Zero knowledge -/

variable {M} in
open Classical in
/-- **Everlasting zero knowledge of the spBCS compiler** (QROM). For every spBCS compiler datum
`M` of a composite with grinding at the roles `γ`, with view laws `VE` and honest search `G`, whose
encoders' columns ignore the nonce (`hc`); every causal honest prover `honest` of the base
composite with honest-verifier zero knowledge (`CausalHVZK`, CY24 Definition 23.1.8) on its views
`MV₀` at the joint simulator `Sim` on public statements `pub x` with error `δ`, the compiled views
the views with grinding; preimage samplers `T`, every bound `B` on the proof
format, and all finite statement and witness types read in through `fx` and `fw`: every
distinguisher with a request budget of `tq` queries (`EverlastingZeroKnowledgePure`; unbounded
after its last proof query), against environments answering `Q` proof queries, distinguishes the
honest prover `niProverZKM` with grinding, on uniform coins, from the simulator `niGrindSimulator`
with advantage at most `zkError δ tq Q`, the error of the compiler over the term:
`4Qt/2^(4kS) + Q(Q - 1)/2^(8kS) + Q · (keyCollisionBound + overrun + δ +
|Pos| · leafBound k kN L)`. -/
theorem everlastingZeroKnowledge [∀ j i, Nonempty ((P j).Challenge i)]
    [∀ j i, Fintype ((M.comp j).MessageWrite i)] {E : (j : ι) → (M.comp j).Encoder}
    {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x}
    {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ))
    (B : ℕ) (G : Internal.GrindSearch M) {Wit R : Type} [Fintype R] [Nonempty R]
    {honest : Wit → R → CausalProver P t X}
    {Pub : Type} {pub : X → Pub}
    {Sim : CausalJointSimulator MV₀ Pub} (T : M.Preimages)
    {rel : Set (X × Wit)} {δ : ℝ≥0} {X' W' : Type} [Fintype X'] [DecidableEq X'] [Fintype W']
    [DecidableEq W'] (fx : X' → X) (fw : W' → Wit) (hc : ColsIgnoreNonce E)
    (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    EverlastingZeroKnowledgePure (fun x w => (fx x, fw w) ∈ rel)
      ((M.niProverZKM B (fun w r => (honest w r).withGrinding γ) G E Qs).comap fx fw)
      (PMF.uniformOfFintype _)
      ((niGrindSimulator VE.toViewRead B G pub Sim T).comap fx) (M.zkError δ) := by
  have hzk := everlastingZeroKnowledgePure_of_sliceClose _ _ _ _ _
    ((saltedLocal B G VE honest pub Sim T).comap fx fw)
    ((sliceClose B G VE honest pub Sim T hc hvzk).comap fx fw)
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

end

/-- **The zero-knowledge error of a grinding**: `zkError` of its compiled model `S.model`. -/
noncomputable abbrev Grinding.zkError {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
    [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
    [∀ j i, Nonempty ((P j).Challenge i)]
    {t : SPTerm ι} {Mg : Merges t} {X : Type} {M : SPBCS Mg P X k kN kS L e} {ρ : GrindRoles n}
    (S : M.Grinding ρ) (δ : ℝ≥0) (tq Q : ℕ) : ℝ :=
  S.model.zkError δ tq Q

end GordieHowe.SPBCS
