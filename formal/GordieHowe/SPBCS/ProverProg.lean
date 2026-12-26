-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.SimProg
public import GordieHowe.Model.NARG.OracleSearch
public import GordieHowe.Headline
public import GordieHowe.SPBCS.Extractor
public import GordieHowe.SPBCS.Extraction.KnowledgeError
public import GordieHowe.Model.QROM.QueryBits
public import GordieHowe.Model.QROM.QueryCount
public import GordieHowe.SPBCS.Extraction.OnlineExtract
public import GordieHowe.SPBCS.Extraction.OnlineExtractROM
public import GordieHowe.Model.ROM.Model
public import GordieHowe.Model.Quantum.Interactive.QueryBoundedLastProofQuery

@[expose] public section

/-!
# The honest prover of the spBCS compiler

The honest prover `niProver`: the generic prover program (`niProverProgOf`, below) at the key
program with merges `mergeKeyProg`, which, for a challenge, queries the final inputs of all sites in
the order `siteOrder` (`finalsProg`) and then its chain input (`keyProg`). The key law holds at the
honest streams and counters (`keyLaw_mergeKeyProg`, from `honestStreams_eq` and
`honestCounters_eq`), so the program's
classical semantics is the compiled proof `Internal.prove` (`toFn_niProver`), in the format `B` of the
format bounds of the query phases. Run through `queryEncoding` it is the prover of the
zero-knowledge games `niProverZKM` (`toFn_encode_niProver`, the bridge from the hybrid argument).
At most `2 |Pos| + (|sites| + 2) · keyCount` queries.
-/

/-!
## The honest prover of the composite as a counted oracle program

The honest prover (built from the pieces of `GordieHowe/SPBCS/ZeroKnowledge.lean`) written as a
counted classical oracle program
(`GordieHowe.NARG.Prover`), over the global rounds in term order (`SPTerm.slots`). The program is
generic in how a challenge's key is queried (`KeyProg`); the spBCS compiler queries its chain input
after the merged branches' final inputs (`mergeKeyProg`, below). The program's classical semantics
is the built honest proof (`run_proverProg`) whenever the key program reads only the chains of the
challenge's causal past and its own earlier items, and the honest streams are the oracle at the keys
it computes on the built chains (`KeyLaw`).

- `proverStep`, `proverProg`: round `g` at its slot. At a prover round, the default leaf if a tree
  of the round is empty, then each tree's `leaf` queries and heap (`MerkleTree.treeHeapProg`); at a
  challenge round, the key program on the chains so far and the `xof` query at the key and the
  salt. Then, without queries, the proof from the writes, the opened leaves and the heaps.
- `length_trace_proverProg_le`: at most `2 |Pos| + (K + 1) · keyCount` queries for a key program
  of at most `K` queries (one key program and one `xof` query per attempt of the honest search).
- `ProverInv`, `run_proverProg`: the invariant over the rounds and the run.
- `niProverProgOf`, `toFn_niProverProgOf`: the counted program at a key program, whose classical
  semantics is the built honest proof; the spBCS compiler's prover `GordieHowe.SPBCS.Grinding.niProver` is its
  instance at the key program with merges.
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM
open scoped BigOperators

variable {k kN kS L e : ℕ}

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t}
  {X : Type} (M : SPBCS Mg P X k kN kS L e)

/-! ### The trees of a global round -/

/-- The trees of global round `g`, in order (computable): those of the prover round at offset
`g`. -/
def treesAt (g : ℕ) : List M.Tree :=
  M.treeList.filter fun τ => τ.leaf.off n + τ.tree.msg.1.1 = g

theorem mem_treesAt {g : ℕ} {τ : M.Tree} : τ ∈ M.treesAt g ↔ τ.leaf.off n + τ.tree.msg.1.1 = g := by
  simp [treesAt, M.mem_treeList]

theorem sum_map_treesAt {A : Type*} [AddCommMonoid A] (g : ℕ) (f : M.Tree → A) :
    ((M.treesAt g).map f).sum =
      ∑ τ ∈ Finset.univ.filter (fun τ : M.Tree => τ.leaf.off n + τ.tree.msg.1.1 = g), f τ := by
  classical
  rw [treesAt, ← List.sum_toFinset _ (M.nodup_treeList.filter _)]
  congr 1
  ext τ
  simp [M.mem_treeList]

/-- The default-leaf program of global round `g`: if a tree of the round has no leaves, the `leaf`
query of the default leaf, returning its digest; otherwise no query. -/
def defaultAt (g : ℕ) : OracleProg (Query k kN kS L) (Out k e) (Digest k) :=
  if ∃ τ : M.Tree, τ.leaf.off n + τ.tree.msg.1.1 = g ∧
      (M.comp τ.leaf.label).nLeaves τ.tree.msg τ.tree.tree = 0 then
    MerkleTree.leafProg (⟨fun _ => 0, ⟨0, Fin.elim0⟩⟩ : MerkleLeaf kN L)
  else .pure fun _ => 0

theorem length_trace_defaultAt_le (h : Query k kN kS L → Out k e) (g : ℕ) :
    ((M.defaultAt g).trace h).length ≤ 1 := by
  unfold defaultAt
  split_ifs <;> simp [MerkleTree.length_trace_leafProg]

/-! ### The program -/

/-- **A key program**: on the chains of all leaves and a challenge, an oracle program returning the
challenge's key. -/
abbrev KeyProg : Type :=
  ((q : t.Leaf) → M.Items q) → ChIdx P t → OracleProg (Query k kN kS L) (Out k e) (Digest k)

end

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {γ : GrindRoles n}
  {t : SPTerm ι} {Mg : Merges t} {X : Type} (M : SPBCS Mg (withGrindingP P γ) X k kN kS L e)

section ProverProg

variable [∀ j i, Nonempty ((P j).Challenge i)] (G : Internal.GrindSearch M)
  (E : (j : ι) → (M.comp j).Encoder) (prv : CausalProver (withGrindingP P γ) t X) (x : X)
  (ν : M.Pos → MerkleSalt kN) (σ : FiatShamirSalt kS)

/-- **The prover's state between global rounds**: the streams and the counters of the challenges
so far, and the heaps of the trees committed so far. -/
structure PState where
  /-- The stream of each challenge so far. -/
  streams : ChIdx (withGrindingP P γ) t → Out k e
  /-- The counter of the attempt taken at each challenge so far (`0` off the ground points). -/
  counters : ChIdx (withGrindingP P γ) t → ℕ
  /-- The heap of each tree committed so far. -/
  heaps : M.Tree → ℕ → Digest k

/-- The initial state: no streams (the default answer), counters `0` and no heaps (all-zero
digests). -/
def proverInitState : M.PState := ⟨fun _ => SPBCS.defaultOut, fun _ => 0, fun _ _ _ => 0⟩

/-- The writes at a state: the honest write (`honestWrite'`) at the challenges read from the
streams and at the counters of the state, at the roots of the heaps. -/
def stateWrites (st : M.PState) : M.WriteAll :=
  fun p i => honestWrite' E prv x st.streams st.counters p i fun τ => st.heaps ⟨p, ⟨i, τ⟩⟩ 1

/-- The chains at a state: every leaf's chain with the writes and the streams of the state. -/
def stateChains (st : M.PState) : (q : t.Leaf) → M.Items q :=
  fun q => M.writeLeaf st.streams (M.stateWrites E prv x st) q (n q.label)

/-- **Attempt `j` at challenge `c`** from the state `st` (`lib/random/transcript.h` at v2-grind
f34e391a7, `BasicTranscript::grind`, the attempt at line 443): the key program on the chains with
`c`'s counter set to `j` (so the nonce round before `c` writes `nonceOf nb j`), the `xof` query at
the key and the salt, and the test of the search at `c` on the answer. -/
def attemptProg (kp : M.KeyProg) (st : M.PState) (c : ChIdx (withGrindingP P γ) t) (j : ℕ) :
    OracleProg (Query k kN kS L) (Out k e) (Bool × Out k e) :=
  (kp (M.stateChains E prv x { st with counters := Function.update st.counters c j }) c).bind
    fun key => .query (.xof key σ) fun y => .pure (G.okAt c y, y)

/-- **Global round `g` of the prover program** from the state `st` (module docstring). At a
challenge, the honest search over its attempts (`OracleProg.search`, `BasicTranscript::grind`):
the least counter whose attempt passes the test, else the last; one attempt off the ground
points. -/
def proverStep (kp : M.KeyProg) (g : ℕ) (st : M.PState) :
    OracleProg (Query k kN kS L) (Out k e) M.PState :=
  match (t.slots n)[g]? with
  | none => .pure st
  | some s =>
    if hd : (withGrindingP P γ s.leaf.label).dir s.round = .P_to_V then
      (M.defaultAt g).bind fun dflt =>
      (OracleProg.tabulate st.heaps (M.treesAt g) fun τ =>
        MerkleTree.treeHeapProg ((M.comp τ.leaf.label).nLeaves τ.tree.msg τ.tree.tree)
          (leafFn E ν τ.leaf τ.tree.msg (prv.run x (M.chOfStreams st.streams) τ.leaf τ.tree.msg.1)
            τ.tree.tree) dflt).bind fun hp =>
      .pure { st with heaps := hp }
    else
      (OracleProg.search (M.attempts ⟨s.leaf, (withGrindingP P γ s.leaf.label).chIdx s.round hd⟩)
        (M.attemptProg G E prv x σ kp st
            ⟨s.leaf, (withGrindingP P γ s.leaf.label).chIdx s.round hd⟩)).bind
        fun r => .pure { st with
          streams := Function.update st.streams
              ⟨s.leaf, (withGrindingP P γ s.leaf.label).chIdx s.round hd⟩ r.1
          counters := Function.update st.counters
              ⟨s.leaf, (withGrindingP P γ s.leaf.label).chIdx s.round hd⟩ r.2 }

/-- **The proof at the end of the prover program**: from the state after the global rounds, the
proof from the writes, the opened leaves at the query phase's positions and the heaps, in the
format `B` by the format bounds `hb`. -/
def proverOut {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x} {B : ℕ}
    (hb : M.FormatBounds Qs B B) (st : M.PState) : M.BProof B :=
  ⟨M.proofOfHeaps σ (honestWrite' E prv x st.streams st.counters) st.heaps
    (honestOpened E prv x ν st.streams st.counters
      ((Qs x).pos (M.stateChains E prv x st) (M.chOfStreams st.streams)))
    ((Qs x).pos (M.stateChains E prv x st) (M.chOfStreams st.streams)),
    M.bounded_proofOfHeaps _ _ _ _ _ (by rw [honestOpened, List.length_map]; exact hb.pos_le x _ _)
      hb.nLeaves_le⟩

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- The proof at the end of the prover program, unfolded. -/
theorem proverOut_val {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x}
    {B : ℕ}
    (hb : M.FormatBounds Qs B B) (st : M.PState) :
    (M.proverOut E prv x ν σ hb st).val =
      M.proofOfHeaps σ (honestWrite' E prv x st.streams st.counters) st.heaps
        (honestOpened E prv x ν st.streams st.counters
          ((Qs x).pos (M.stateChains E prv x st) (M.chOfStreams st.streams)))
        ((Qs x).pos (M.stateChains E prv x st) (M.chOfStreams st.streams)) :=
  rfl

/-- **The prover program** over the compiler's oracle: the global rounds from the initial state,
then the proof `proverOut`. -/
def proverProg (kp : M.KeyProg) {V : X → FullTr (withGrindingP P γ) t → Bool}
    {Qs : ∀ x, M.IOPQueries V x} {B : ℕ} (hb : M.FormatBounds Qs B B) :
    OracleProg (Query k kN kS L) (Out k e) (M.BProof B) :=
  (OracleProg.iterate (M.proverStep G E prv x ν σ kp) (t.size n) M.proverInitState).bind fun st =>
  .pure (M.proverOut E prv x ν σ hb st)

/-! #### The count -/

/-- **The chain inputs of global round `g`**: one, and one more per further attempt at the
challenge of the round. -/
def roundKeys (g : ℕ) : ℕ :=
  1 + ∑ c ∈ Finset.univ.filter (fun c : ChIdx (withGrindingP P γ) t => gIdx c = g),
      (M.attempts c - 1)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- The chain inputs of the global rounds sum to `keyCount`. -/
theorem sum_roundKeys : ∑ g ∈ Finset.range (t.size n), M.roundKeys g = M.keyCount := by
  simp only [roundKeys, keyCount]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one,
    Finset.sum_fiberwise_of_maps_to (g := fun c : ChIdx (withGrindingP P γ) t => gIdx c)
      (fun c _ => Finset.mem_range.2 (gIdx_lt_size c))]

variable {M} in
omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **An attempt makes at most `K + 1` queries**, for a key program of at most `K` queries. -/
theorem length_trace_attemptProg_le {kp : M.KeyProg} {K : ℕ}
    (hK : ∀ chs c h, ((kp chs c).trace h).length ≤ K) (h : Query k kN kS L → Out k e)
    (st : M.PState) (c : ChIdx (withGrindingP P γ) t) (j : ℕ) :
    ((M.attemptProg G E prv x σ kp st c j).trace h).length ≤ K + 1 := by
  simp only [attemptProg, OracleProg.trace_bind, List.length_append, OracleProg.trace_query,
    OracleProg.trace_pure, List.length_cons, List.length_nil]
  have := hK (M.stateChains E prv x { st with counters := Function.update st.counters c j }) c h
  omega

variable {M} in
/-- Each global round makes at most `2 (number of leaves of its trees) + (K + 1) · roundKeys g`
queries, for a key program of at most `K` queries. -/
theorem length_trace_proverStep_le {kp : M.KeyProg} {K : ℕ}
    (hK : ∀ chs c h, ((kp chs c).trace h).length ≤ K) (h : Query k kN kS L → Out k e) (g : ℕ)
    (st : M.PState) :
    ((M.proverStep G E prv x ν σ kp g st).trace h).length ≤
      2 * ∑ τ ∈ Finset.univ.filter (fun τ : M.Tree => τ.leaf.off n + τ.tree.msg.1.1 = g),
        (M.comp τ.leaf.label).nLeaves τ.tree.msg τ.tree.tree + (K + 1) * M.roundKeys g := by
  have h1K : K + 1 ≤ (K + 1) * M.roundKeys g :=
    Nat.le_mul_of_pos_right _ (by simp only [roundKeys]; omega)
  unfold proverStep
  split
  · simp
  · rename_i s hs
    split_ifs with hd
    · simp only [OracleProg.trace_bind, List.length_append, OracleProg.trace_pure, List.length_nil,
        add_zero, OracleProg.length_trace_tabulate, MerkleTree.length_trace_treeHeapProg]
      have h1 := M.length_trace_defaultAt_le h g
      have h2 : ((M.treesAt g).map fun τ => (M.comp τ.leaf.label).nLeaves τ.tree.msg τ.tree.tree +
          ((M.comp τ.leaf.label).nLeaves τ.tree.msg τ.tree.tree - 1)).sum ≤
          2 * ∑ τ ∈ Finset.univ.filter (fun τ : M.Tree => τ.leaf.off n + τ.tree.msg.1.1 = g),
            (M.comp τ.leaf.label).nLeaves τ.tree.msg τ.tree.tree := by
        rw [sum_map_treesAt, Finset.mul_sum]
        exact Finset.sum_le_sum fun τ _ => by omega
      omega
    · simp only [OracleProg.trace_bind, List.length_append, OracleProg.trace_pure,
        List.length_nil, add_zero]
      set c : ChIdx (withGrindingP P γ) t :=
          ⟨s.leaf, (withGrindingP P γ s.leaf.label).chIdx s.round hd⟩
      have hs1 := OracleProg.length_trace_search_le h (M.attempts_pos c)
        (length_trace_attemptProg_le G E prv x σ hK h st c)
      have hgc : gIdx c = g := by
        rw [eq_off_of_slots_getElem n hs]
        rfl
      have hc : M.attempts c ≤ M.roundKeys g := by
        have : M.attempts c - 1 ≤
            ∑ d ∈ Finset.univ.filter (fun d : ChIdx (withGrindingP P γ) t => gIdx d = g),
                (M.attempts d - 1) :=
          Finset.single_le_sum (f := fun d => M.attempts d - 1) (fun _ _ => Nat.zero_le _)
            (Finset.mem_filter.2 ⟨Finset.mem_univ _, hgc⟩)
        have := M.attempts_pos c
        simp only [roundKeys]
        omega
      calc _ ≤ M.attempts c * (K + 1) := hs1
        _ ≤ M.roundKeys g * (K + 1) := Nat.mul_le_mul_right _ hc
        _ ≤ _ := by rw [mul_comm]; omega

variable {M} in
/-- **The prover program makes at most `2 |Pos| + (K + 1) · keyCount` queries**: one key program
and one `xof` query per attempt, one attempt per round off the ground points
(`keyCount = t.size n + ∑ c, (attempts c − 1)`). -/
theorem length_trace_proverProg_le {kp : M.KeyProg} {K : ℕ}
    (hK : ∀ chs c h, ((kp chs c).trace h).length ≤ K) {V : X → FullTr (withGrindingP P γ) t → Bool}
    {Qs : ∀ x, M.IOPQueries V x} {B : ℕ} (hb : M.FormatBounds Qs B B) (h : Query k kN kS L → Out k e) :
    ((M.proverProg G E prv x ν σ kp hb).trace h).length ≤
      2 * Fintype.card M.Pos + (K + 1) * M.keyCount := by
  unfold proverProg
  rw [OracleProg.trace_bind, List.length_append, OracleProg.trace_pure, List.length_nil, add_zero]
  refine (OracleProg.length_trace_iterate_le h _ _
    (length_trace_proverStep_le G E prv x ν σ hK h) _ _).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, M.sum_roundKeys,
    Finset.sum_fiberwise_of_maps_to (g := fun τ : M.Tree => τ.leaf.off n + τ.tree.msg.1.1)
      (fun τ _ => Finset.mem_range.2 (by
        have := Leaf.off_add_le n τ.leaf
        have := τ.tree.msg.1.2
        omega)), M.sum_nLeaves]

end ProverProg

/-! ### The counted program -/

section NIProverProg

variable [∀ j i, Nonempty ((P j).Challenge i)] {Wit R : Type} [Fintype R] [Nonempty R]
  (honest : Wit → R → CausalProver (withGrindingP P γ) t X)

/-- **The honest prover of the compiled composite as a counted oracle program**, for a key
program `kp x σ` at each statement and salt making at most `K` queries. On the statement `x`, the
witness `w` and the coins (the Fiat–Shamir salt `σ`, the causal prover's coins and a Merkle salt
per position, drawn uniformly by the probability semantics), the prover program `proverProg` of
`honest w` (module docstring).

Running time: polynomial in the proof size when `kp` is. Per prover round of a leaf, one run of
the causal prover's message function (polynomial by assumption on the IOP prover), the leaf
encodings `E` and the leaf and node queries of the round's trees; per challenge round, one run of
the key program and one `xof` query per attempt of the honest search (one attempt off the ground
points); then the query phase's positions, the opened leaves and one multiproof per tree read
from the heaps. Oracle queries: at most `2 |Pos| + (K + 1) · keyCount`.
This running time is argued here, not proved in Lean. -/
def niProverProgOf (G : Internal.GrindSearch M) (E : (j : ι) → (M.comp j).Encoder)
    (kp : X → FiatShamirSalt kS → M.KeyProg) {K : ℕ}
    (hK : ∀ x σ chs c h, ((kp x σ chs c).trace h).length ≤ K)
        {V : X → FullTr (withGrindingP P γ) t → Bool}
    {Qs : ∀ x, M.IOPQueries V x} {B : ℕ} (hb : M.FormatBounds Qs B B) :
    NARG.Prover (Query k kN kS L) (Out k e) X Wit (M.BProof B)
      (SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R)) where
  prog x w a := M.proverProg G E (honest w a.coins.iop) x a.coins.merkleSalts a.salt (kp x a.salt)
      hb
  q := 2 * Fintype.card M.Pos + (K + 1) * M.keyCount
  prog_queries x _ a h := length_trace_proverProg_le G E _ x _ _ (hK x a.salt) hb h

end NIProverProg

end

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t}
  {X : Type} (M : SPBCS Mg P X k kN kS L e)

theorem run_defaultAt (h : Query k kN kS L → Out k e) {τ : M.Tree}
    (hτ : (M.comp τ.leaf.label).nLeaves τ.tree.msg τ.tree.tree = 0) :
    (M.defaultAt (τ.leaf.off n + τ.tree.msg.1.1)).run h = defaultLeafDigest h := by
  rw [defaultAt, ite_eq_left ⟨τ, rfl, hτ⟩]
  rfl

/-- **A prefix of a built chain is the shorter built chain.** -/
theorem buildLeaf_take (h : Query k kN kS L → Out k e) (ρ : ChIdx P t → Out k e)
    (wr : M.RootWriteFn) (ld : M.Pos → Digest k) (p : t.Leaf) {r r' : ℕ} (hr : r ≤ r') :
    (M.buildLeaf h ρ wr ld p r').take r = M.buildLeaf h ρ wr ld p r := by
  rw [buildLeaf_eq_writeLeaf, buildLeaf_eq_writeLeaf, writeLeaf_take _ _ _ _ hr]

end

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {γ : GrindRoles n}
  {t : SPTerm ι} {Mg : Merges t} {X : Type} (M : SPBCS Mg (withGrindingP P γ) X k kN kS L e)

section ProverProg

variable [∀ j i, Nonempty ((P j).Challenge i)] (G : Internal.GrindSearch M)
  (E : (j : ι) → (M.comp j).Encoder) (prv : CausalProver (withGrindingP P γ) t X) (x : X)
      (ν : M.Pos → MerkleSalt kN) (σ : FiatShamirSalt kS)

/-! #### The run -/

variable (h : Query k kN kS L → Out k e) (ρH : ChIdx (withGrindingP P γ) t → Out k e)
    (JH : ChIdx (withGrindingP P γ) t → ℕ)

/-- **The honest chains at the streams `ρH` and the counters `J`**: every leaf's built chain at
the honest writes and leaf digests. -/
def honestChainsAt (J : ChIdx (withGrindingP P γ) t → ℕ) : (q : t.Leaf) → M.Items q :=
  fun q => M.buildLeaf h ρH (honestWrite' E prv x ρH J) (honestDigest E prv x ν h ρH J) q
      (n q.label)

/-- **Attempt `j` of the key program `kp` at challenge `c`**: the oracle at the `xof` input of the
key the program computes on the honest chains at the streams `ρH` and the counters `JH` with
`c`'s set to `j`. -/
def keyAttempt (kp : M.KeyProg) (c : ChIdx (withGrindingP P γ) t) (j : ℕ) : Out k e :=
  h (.xof ((kp (M.honestChainsAt E prv x ν h ρH (Function.update JH c j)) c).run h) σ)

/-- **The key program reads the causal past, and the honest streams and counters are the
attempts the honest search takes**: the key of a challenge reads only the chains of the leaves
before its leaf and its own items before it (`congr`); the counter `JH c` is the counter the
search takes among the attempts of the program at `c` (`keyAttempt`, `counter`), and the stream
`ρH c` is the attempt at that counter (`stream`); the columns ignore the nonce (`cols`). -/
structure KeyLaw (kp : M.KeyProg) : Prop where
  /-- The key reads only the causal past. -/
  congr : ∀ (chs chs' : (q : t.Leaf) → M.Items q) (c : ChIdx (withGrindingP P γ) t),
    (∀ q, q.Before c.leaf → chs q = chs' q) →
    (chs c.leaf).take c.idx.1.1 = (chs' c.leaf).take c.idx.1.1 →
    (kp chs c).run h = (kp chs' c).run h
  /-- The honest counters are the counters the search takes. -/
  counter : ∀ c, JH c = searchIndex (M.attempts c) fun j =>
    G.okAt c (M.keyAttempt E prv x ν σ h ρH JH kp c j)
  /-- The honest streams are the attempts at the honest counters. -/
  stream : ∀ c, ρH c = M.keyAttempt E prv x ν σ h ρH JH kp c (JH c)
  /-- The encoders' columns ignore the nonce, so a tree committed before the search is the tree of
  the honest message. -/
  cols : ColsIgnoreNonce E

/-- **The invariant of the prover program** after the global rounds before `g`: the streams and
the counters of the challenges before `g` are `ρH` and `JH`, and the heaps of the trees of the
prover rounds before `g` are the trees over the honest leaf digests at `ρH` (at the root and the
heap positions). -/
structure ProverInv (g : ℕ) (st : M.PState) : Prop where
  /-- The streams so far. -/
  streams : ∀ c : ChIdx (withGrindingP P γ) t, gIdx c < g → st.streams c = ρH c
  /-- The counters so far. -/
  counters : ∀ c : ChIdx (withGrindingP P γ) t, gIdx c < g → st.counters c = JH c
  /-- The heaps so far. -/
  heaps : ∀ τ : M.Tree, τ.leaf.off n + τ.tree.msg.1.1 < g → ∀ j,
    MerkleTree.InWindow ((M.comp τ.leaf.label).nLeaves τ.tree.msg τ.tree.tree) j →
    st.heaps τ j = MerkleTree.nodeDigest h ((M.comp τ.leaf.label).nLeaves τ.tree.msg τ.tree.tree)
      (M.leafDigestsOf h (honestDigest E prv x ν h ρH JH) τ.leaf τ.tree.msg τ.tree.tree) j

variable {M G E prv x ν σ h ρH JH}

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- Under the invariant, a causal prover's message of a round before `g` is its message at the
streams `ρH`. -/
theorem ProverInv.run_message {g : ℕ} {st : M.PState}
    (hi : M.ProverInv E prv x ν h ρH JH g st) (p : t.Leaf)
    (i : (withGrindingP P γ p.label).MessageIdx)
    (hpi : p.off n + i.1.1 ≤ g) :
    prv.run x (M.chOfStreams st.streams) p i.1 = prv.run x (M.chOfStreams ρH) p i.1 :=
  CausalProver.run_message_congr prv x p i
    (fun c hc => by
      have := Leaf.Before.off_add_le n hc
      have := c.idx.1.2
      simp only [chOfStreams]
      rw [hi.streams c (by unfold gIdx; omega)])
    fun j hj => by
      have hj' : j.1.1 < i.1.1 := hj
      simp only [chOfStreams]
      rw [hi.streams ⟨p, j⟩ (by unfold gIdx; dsimp only; omega)]

/-- **Under the invariant, the chain of the rounds up to `g` at the state is the honest built
chain** at the state's counters, for counters `J` that agree with the state's up to `g`. -/
theorem ProverInv.writeLeaf_eq {g : ℕ} {st : M.PState} (hc : ColsIgnoreNonce E)
    (hi : M.ProverInv E prv x ν h ρH JH g st)
    {J : ChIdx (withGrindingP P γ) t → ℕ}
        (hJ : ∀ c : ChIdx (withGrindingP P γ) t, gIdx c ≤ g → st.counters c = J c)
    (p : t.Leaf) (r : ℕ) (hr : p.off n + r ≤ g) :
    M.writeLeaf st.streams (M.stateWrites E prv x st) p r =
      M.buildLeaf h ρH (honestWrite' E prv x ρH J) (honestDigest E prv x ν h ρH J) p r := by
  rw [buildLeaf_eq_writeLeaf]
  refine M.writeLeaf_congr r (fun c hc => hi.streams ⟨p, c⟩ (by unfold gIdx; dsimp only; omega))
    fun i hir => ?_
  simp only [stateWrites, honestWrite']
  rw [M.honestMsg_congr prv x p i (ch' := M.chOfStreams ρH) (J' := J)
    (fun c hc => by
      have := Leaf.Before.off_add_le n hc
      have := c.idx.1.2
      simp only [chOfStreams]
      rw [hi.streams c (by unfold gIdx; omega)])
    (fun j hj => by
      have hj' : j.1.1 < i.1.1 := hj
      simp only [chOfStreams]
      rw [hi.streams ⟨p, j⟩ (by unfold gIdx; dsimp only; omega)])
    fun j hj => hJ _ (by
      have hj' : j.1.1 = i.1.1 + 1 := hj
      unfold gIdx; dsimp only; omega)]
  congr 1
  funext τ
  rw [honestDigest_congr_counters hc prv x ν h ρH J JH]
  exact hi.heaps ⟨p, ⟨i, τ⟩⟩ (by dsimp only; omega) 1 (Or.inr rfl)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- The invariant at `g` holds for the state with the counter of a challenge at `g` changed. -/
theorem ProverInv.update_counter {g : ℕ} {st : M.PState} (hi : M.ProverInv E prv x ν h ρH JH g st)
    {c : ChIdx (withGrindingP P γ) t} (hc : gIdx c = g) (j : ℕ) :
    M.ProverInv E prv x ν h ρH JH g { st with counters := Function.update st.counters c j } where
  streams := hi.streams
  counters d hd := by
    show Function.update st.counters c j d = JH d
    rw [Function.update_of_ne (fun he => by subst he; omega)]
    exact hi.counters d hd
  heaps := hi.heaps

/-- **A global round preserves the invariant.** -/
theorem ProverInv.step {kp : M.KeyProg} (hK : M.KeyLaw G E prv x ν σ h ρH JH kp) {g : ℕ}
    (hg : g < t.size n) {st : M.PState} (hi : M.ProverInv E prv x ν h ρH JH g st) :
    M.ProverInv E prv x ν h ρH JH (g + 1) ((M.proverStep G E prv x ν σ kp g st).run h) := by
  obtain ⟨s, hs⟩ := exists_slots_getElem n hg
  have hgs := eq_off_of_slots_getElem n hs
  -- the slot of a round at offset `g`
  have hslot : ∀ (q : t.Leaf) (r : Fin (n q.label)), q.off n + r = g →
      (⟨q, r⟩ : SPTerm.Slot n t) = s := fun q r hqr => by
    have := slots_getElem n q r
    rw [hqr, hs] at this
    exact (Option.some_inj.1 this).symm
  unfold proverStep
  simp only [hs]
  by_cases hd : (withGrindingP P γ s.leaf.label).dir s.round = .P_to_V
  · rw [dite_eq_left hd]
    simp only [OracleProg.run_bind, OracleProg.run_tabulate, OracleProg.run_pure,
      MerkleTree.run_treeHeapProg]
    have hnot : ∀ c : ChIdx (withGrindingP P γ) t, gIdx c < g + 1 → gIdx c < g := fun c hc => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc with h1 | h1
      · exact h1
      · exfalso
        have he := hslot c.leaf c.idx.1 h1
        subst he
        have := c.idx.2
        rw [this] at hd
        exact absurd hd (by decide)
    refine ⟨fun c hc => hi.streams c (hnot c hc), fun c hc => hi.counters c (hnot c hc),
      fun τ hτ j hj => ?_⟩
    by_cases hτg : τ.leaf.off n + τ.tree.msg.1.1 = g
    · have hmem : τ ∈ M.treesAt g := M.mem_treesAt.2 hτg
      simp only [hmem, ite_true]
      rw [hi.run_message τ.leaf τ.tree.msg hτg.le]
      refine MerkleTree.nodeDigest_congr_window h (fun j hj => ?_) (fun h0 => ?_) hj
      · rw [ite_eq_left hj,
          ← congrFun (root_leafFn E prv x ν h ρH JH τ.leaf τ.tree.msg τ.tree.tree) j,
          leafFn_honestMsg hK.cols]
      · rw [ite_eq_right (by omega), leafDigestsOf, dite_eq_right (by omega), ← hτg,
          M.run_defaultAt h h0]
    · have hmem : τ ∉ M.treesAt g := fun hm => hτg (M.mem_treesAt.1 hm)
      simp only [hmem, ite_false]
      exact hi.heaps τ (by omega) j hj
  · rw [dite_eq_right hd]
    simp only [OracleProg.run_bind, OracleProg.run_search, OracleProg.run_pure]
    set c0 : ChIdx (withGrindingP P γ) t :=
        ⟨s.leaf, (withGrindingP P γ s.leaf.label).chIdx s.round hd⟩ with hc0
    have hgc0 : gIdx c0 = g := by
      rw [hgs]
      rfl
    -- each attempt's key is the key on the honest chains at the counters with `c0`'s set
    have hkey : ∀ j,
        (kp (M.stateChains E prv x { st with counters := Function.update st.counters c0 j }) c0).run
        h =
        (kp (M.honestChainsAt E prv x ν h ρH (Function.update JH c0 j)) c0).run h := by
      intro j
      have hi' := hi.update_counter hgc0 j
      have hJ : ∀ d : ChIdx (withGrindingP P γ) t, gIdx d ≤ g →
          (Function.update st.counters c0 j) d = Function.update JH c0 j d := fun d hd => by
        by_cases hdc : d = c0
        · subst hdc
          simp
        · rw [Function.update_of_ne hdc, Function.update_of_ne hdc]
          exact hi.counters d (lt_of_le_of_ne hd fun he => hdc (gIdx_injective (he.trans
              hgc0.symm)))
      refine hK.congr _ _ c0 (fun q hq => ?_) ?_
      · have : q.off n + n q.label ≤ s.leaf.off n := Leaf.Before.off_add_le n hq
        exact hi'.writeLeaf_eq hK.cols hJ q _ (by omega)
      · show (M.writeLeaf _ (M.stateWrites E prv x _) s.leaf (n s.leaf.label)).take _ =
          (M.buildLeaf h ρH _ _ s.leaf (n s.leaf.label)).take _
        have hle : c0.idx.1.1 ≤ n s.leaf.label := c0.idx.1.2.le
        rw [M.writeLeaf_take _ _ _ hle, M.buildLeaf_take _ _ _ _ _ hle,
          hi'.writeLeaf_eq hK.cols hJ s.leaf _ (by show s.leaf.off n + s.round.1 ≤ g; omega)]
    have hsearch : Prod.map Prod.snd id (searchAt (M.attempts c0) Prod.fst fun j =>
        (M.attemptProg G E prv x σ kp st c0 j).run h) = (ρH c0, JH c0) := by
      have hc := hK.counter c0
      have hs := hK.stream c0
      simp only [keyAttempt] at hc hs
      simp only [searchAt, Prod.map, attemptProg, OracleProg.run_bind, OracleProg.run_query,
        OracleProg.run_pure, hkey, id]
      rw [← hc, ← hs]
    rw [hsearch]
    have hlt : ∀ d : ChIdx (withGrindingP P γ) t, gIdx d < g + 1 → d ≠ c0 → gIdx d < g := fun d hd
        hne => by
      rcases Nat.lt_succ_iff_lt_or_eq.1 hd with h1 | h1
      · exact h1
      · exact absurd (gIdx_injective (h1.trans hgc0.symm)) hne
    refine ⟨fun d hd => ?_, fun d hd => ?_, fun τ hτ j hj => hi.heaps τ ?_ j hj⟩
    · dsimp only
      by_cases he : d = c0
      · subst he
        rw [Function.update_self]
      · rw [Function.update_of_ne he]
        exact hi.streams d (hlt d hd he)
    · dsimp only
      by_cases he : d = c0
      · subst he
        rw [Function.update_self]
      · rw [Function.update_of_ne he]
        exact hi.counters d (hlt d hd he)
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hτ with h1 | h1
      · exact h1
      · exfalso
        have he := hslot τ.leaf τ.tree.msg.1 h1
        subst he
        exact hd τ.tree.msg.2

/-- The invariant after `m ≤ t.size n` global rounds. -/
theorem proverInv_iterate {kp : M.KeyProg} (hK : M.KeyLaw G E prv x ν σ h ρH JH kp) : ∀ m ≤ t.size
    n,
    M.ProverInv E prv x ν h ρH JH m
      ((OracleProg.iterate (M.proverStep G E prv x ν σ kp) m M.proverInitState).run h)
  | 0, _ => ⟨fun c hc => absurd hc (Nat.not_lt_zero _), fun c hc => absurd hc (Nat.not_lt_zero _),
      fun τ hτ => absurd hτ (Nat.not_lt_zero _)⟩
  | m + 1, hm => by
    rw [OracleProg.run_iterate_succ]
    exact (proverInv_iterate hK m (by omega)).step hK (by omega)

variable (G E prv x ν σ h ρH JH)

/-- **The prover program computes the built honest proof** at the streams `ρH` and the counters
`JH`, for a key program with its key law. -/
theorem run_proverProg {kp : M.KeyProg} (hK : M.KeyLaw G E prv x ν σ h ρH JH kp)
    {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x}
        {MV : CausalViews (withGrindingP P γ) t} (VE : M.ViewEncoder E Qs MV) {B : ℕ}
    (hb : M.FormatBounds Qs B B) :
    ((M.proverProg G E prv x ν σ kp hb).run h).val =
      M.buildProof h σ (honestWrite' E prv x ρH JH) (honestDigest E prv x ν h ρH JH)
        (honestOpened E prv x ν ρH JH (VE.posC x (M.chOfStreams ρH)))
            (VE.posC x (M.chOfStreams ρH)) := by
  have hi := proverInv_iterate hK (t.size n) le_rfl
  unfold proverProg
  rw [OracleProg.run_bind, OracleProg.run_pure, proverOut_val]
  generalize (OracleProg.iterate (M.proverStep G E prv x ν σ kp) (t.size n) M.proverInitState).run
      h = st at hi
  have hs : st.streams = ρH := funext fun c => hi.streams c (gIdx_lt_size c)
  have hJ : st.counters = JH := funext fun c => hi.counters c (gIdx_lt_size c)
  have hW : M.WritesAll (M.stateChains E prv x st) := fun p i =>
    ⟨_, M.writeLeaf_getElem?_write _ _ p i⟩
  have hpos : (Qs x).pos (M.stateChains E prv x st) (M.chOfStreams st.streams) =
      VE.posC x (M.chOfStreams ρH) := by
    rw [VE.pos_eq x _ _ hW, hs]
  have hheaps : M.HeapsOf h (honestDigest E prv x ν h ρH JH) st.heaps := fun τ j hj =>
    hi.heaps τ (by
      have := Leaf.off_add_le n τ.leaf
      have := τ.tree.msg.1.2
      omega) j hj
  rw [hpos, hs, hJ, ← hheaps.buildProof_eq]

end ProverProg

/-! ### The counted program -/

section NIProverProg

variable [∀ j i, Nonempty ((P j).Challenge i)] {Wit R : Type} [Fintype R] [Nonempty R]
  (honest : Wit → R → CausalProver (withGrindingP P γ) t X)

/-- **The counted program's classical semantics is the built honest proof**, when every key
program has its key law at the honest streams `ρH`. -/
theorem toFn_niProverProgOf (G : Internal.GrindSearch M) (E : (j : ι) → (M.comp j).Encoder)
    (kp : X → FiatShamirSalt kS → M.KeyProg) {K : ℕ}
    (hK : ∀ x σ chs c h, ((kp x σ chs c).trace h).length ≤ K)
        {V : X → FullTr (withGrindingP P γ) t → Bool}
    {Qs : ∀ x, M.IOPQueries V x} {MV : CausalViews (withGrindingP P γ) t} (VE : M.ViewEncoder E Qs MV) {B : ℕ} (hb : M.FormatBounds Qs B B)
    (ρH : Wit → R → X → (M.Pos → MerkleSalt kN) → FiatShamirSalt kS →
      (Query k kN kS L → Out k e) → ChIdx (withGrindingP P γ) t → Out k e)
    (JH : Wit → R → X → (M.Pos → MerkleSalt kN) → FiatShamirSalt kS →
      (Query k kN kS L → Out k e) → ChIdx (withGrindingP P γ) t → ℕ)
    (hlaw : ∀ w r x ν σ h,
      M.KeyLaw G E (honest w r) x ν σ h (ρH w r x ν σ h) (JH w r x ν σ h) (kp x σ))
    (h : Query k kN kS L → Out k e) (x : X) (w : Wit)
    (a : SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R)) :
    ((M.niProverProgOf honest G E kp hK hb).toFn.prove h x w a).val =
      M.buildProof h a.salt
        (honestWrite' E (honest w a.coins.iop) x (ρH w a.coins.iop x a.coins.merkleSalts a.salt h)
          (JH w a.coins.iop x a.coins.merkleSalts a.salt h))
        (honestDigest E (honest w a.coins.iop) x a.coins.merkleSalts h
          (ρH w a.coins.iop x a.coins.merkleSalts a.salt h)
          (JH w a.coins.iop x a.coins.merkleSalts a.salt h))
        (honestOpened E (honest w a.coins.iop) x a.coins.merkleSalts
          (ρH w a.coins.iop x a.coins.merkleSalts a.salt h)
          (JH w a.coins.iop x a.coins.merkleSalts a.salt h)
          (VE.posC x (M.chOfStreams (ρH w a.coins.iop x a.coins.merkleSalts a.salt h))))
        (VE.posC x (M.chOfStreams (ρH w a.coins.iop x a.coins.merkleSalts a.salt h))) :=
  run_proverProg G E _ x _ _ _ _ _ (hlaw _ _ _ _ _ _) VE hb

end NIProverProg

end

end GordieHowe.SPBCS

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm Quantum GordieHowe.QROM
open scoped BigOperators

variable {ι : Type} {k kN kS L e : ℕ} {t : SPTerm ι}

section

variable {Mg : Merges t} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {X : Type}
  (M : SPBCS Mg P X k kN kS L e) (Λ : SiteLayout Mg)

/-- **The key program of the spBCS compiler** at the statement `x` and the salt `σ`: the
final inputs of all sites on the chains so far (`finalsProg`), then the challenge's chain input
with those final digests and its own items before it. -/
def mergeKeyProg (x : X) (σ : FiatShamirSalt kS) : M.KeyProg := fun chs c =>
  (M.finalsProg ⟨σ, x⟩ chs Λ).bind fun fs =>
  M.keyProg ⟨σ, x⟩ chs fs c.leaf ((chs c.leaf).take c.idx.1.1)

theorem length_trace_mergeKeyProg (x : X) (σ : FiatShamirSalt kS) chs c
    (h : Query k kN kS L → Out k e) :
    ((M.mergeKeyProg Λ x σ chs c).trace h).length ≤ Fintype.card Mg.Site + 1 := by
  simp only [mergeKeyProg, OracleProg.trace_bind, List.length_append, M.length_trace_keyProg]
  exact Nat.add_le_add_right (M.length_trace_finalsProg_le _ _ h Λ) _

theorem run_mergeKeyProg (x : X) (σ : FiatShamirSalt kS) chs c (h : Query k kN kS L → Out k e) :
    (M.mergeKeyProg Λ x σ chs c).run h =
      M.key h ⟨σ, x⟩ chs (M.finalsWith h ⟨σ, x⟩ chs) c.leaf ((chs c.leaf).take c.idx.1.1) := by
  simp only [mergeKeyProg, OracleProg.run_bind, run_finalsProg, run_keyProg]

end

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {γ : GrindRoles n}
  {t : SPTerm ι} {Mg : Merges t} {X : Type} (M : SPBCS Mg (withGrindingP P γ) X k kN kS L e)

variable (Λ : SiteLayout Mg)

variable [∀ j i, Nonempty ((P j).Challenge i)]

variable {M} in
omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **An attempt of the honest key equation is the attempt of the key program with merges.** -/
theorem attemptOut_eq_keyAttempt (G : Internal.GrindSearch M) (E : (j : ι) → (M.comp j).Encoder)
    (prv : CausalProver (withGrindingP P γ) t X) (x : X) (ν : M.Pos → MerkleSalt kN)
        (σ : FiatShamirSalt kS) (h : Query k kN kS L → Out k e)
    (c : ChIdx (withGrindingP P γ) t) (j : ℕ) :
    attemptOut E prv x ν σ h (honestStreams G E prv x ν σ h) (honestCounters G E prv x ν σ h) c j =
      M.keyAttempt E prv x ν σ h (honestStreams G E prv x ν σ h) (honestCounters G E prv x ν σ h)
        (M.mergeKeyProg Λ x σ) c j := by
  rw [attemptOut, keyAttempt, run_mergeKeyProg, buildKey, buildFinals]
  simp only [honestChainsAt]
  rw [M.buildLeaf_take h _ _ _ c.leaf c.idx.1.2.le]
  rfl

variable {M} in
/-- **The key program with merges has its key law at the honest streams and counters**
(`honestCounters_eq`, `honestStreams_eq`). -/
theorem keyLaw_mergeKeyProg (G : Internal.GrindSearch M) (E : (j : ι) → (M.comp j).Encoder)
    (hc : ColsIgnoreNonce E) (prv : CausalProver (withGrindingP P γ) t X)
    (x : X) (ν : M.Pos → MerkleSalt kN) (σ : FiatShamirSalt kS) (h : Query k kN kS L → Out k e) :
    M.KeyLaw G E prv x ν σ h (honestStreams G E prv x ν σ h) (honestCounters G E prv x ν σ h)
      (M.mergeKeyProg Λ x σ) where
  congr chs chs' c hb ho := by
    rw [run_mergeKeyProg, run_mergeKeyProg, ho]
    refine congrFun (key_congr (fun q hq => hb q hq.1) fun s hs => ?_) _
    exact finalsWith_congr_of_hides hb hs
  counter c := by
    rw [honestCounters_eq]
    simp only [attemptOut_eq_keyAttempt Λ G E prv x ν σ h c]
  stream c := by
    rw [honestStreams_eq, attemptOut_eq_keyAttempt Λ G E prv x ν σ h c]
  cols := hc

variable {Wit R : Type} [Fintype R] [Nonempty R]
    (honest : Wit → R → CausalProver (withGrindingP P γ) t X)

/-- **The honest prover of the spBCS compiler** (paper `prot:generalized-bcs`): the generic prover
program (`niProverProgOf`) at the key program with merges,
against the compiler's oracle `Query → Out`, with coins the Fiat–Shamir salt, the causal prover's
coins and a Merkle salt per position, whose law is an argument of each statement
(`NARG.Prover.uniformLaw` is the uniform one). Its proofs are in the format `B` by the format
bounds `hb` of the query phases. At most `2 |Pos| + (|sites| + 2) · keyCount` queries.
Zero knowledge, witness indistinguishability and adaptive completeness (`complete_rom`,
`complete_qrom`) are stated for this one object; in the quantum random-oracle model it runs
through `queryEncoding`. Completeness at a fixed statement (`CompletenessGuarantees`) is stated for
the compiled proof `Internal.prove`, which is this prover's classical semantics (`toFn_niProver`).

Running time: that of `SPBCS.niProverProgOf`, with, per challenge, the final inputs of all
sites (`|sites|` `transcript` queries, each one encoding, after sorting the sites of `Λ` by rank)
and its chain input. This running time is argued here, not proved in Lean. -/
def Internal.niProverOf (G : Internal.GrindSearch M) (E : (j : ι) → (M.comp j).Encoder)
    {V : X → FullTr (withGrindingP P γ) t → Bool}
    {Qs : ∀ x, M.IOPQueries V x} {B : ℕ} (hb : M.FormatBounds Qs B B) :
    NARG.Prover (Query k kN kS L) (Out k e) X Wit (M.BProof B)
      (SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R)) :=
  M.niProverProgOf honest G E (M.mergeKeyProg Λ)
    (fun x σ chs c h => M.length_trace_mergeKeyProg Λ x σ chs c h) hb

/-- **The prover's classical semantics is the compiled proof** `Internal.prove` of the causal prover at
the coins, for a query phase with view laws `VE`. -/
theorem toFn_niProver (G : Internal.GrindSearch M) (E : (j : ι) → (M.comp j).Encoder)
    (hc : ColsIgnoreNonce E) {V : X → FullTr (withGrindingP P γ) t → Bool}
    {Qs : ∀ x, M.IOPQueries V x} {MV : CausalViews (withGrindingP P γ) t} (VE : M.ViewEncoder E Qs MV) {B : ℕ} (hb : M.FormatBounds Qs B B)
    (h : Query k kN kS L → Out k e) (x : X) (w : Wit)
    (a : SaltedCoins (FiatShamirSalt kS) (M.ProverCoins R)) :
    ((Internal.niProverOf M Λ honest G E hb).toFn.prove h x w a).val =
      Internal.prove G (honest w a.coins.iop) x a.salt E a.coins.merkleSalts h (Qs x) := by
  rw [Internal.niProverOf, M.toFn_niProverProgOf honest G E (M.mergeKeyProg Λ)
    (fun x σ chs c h => M.length_trace_mergeKeyProg Λ x σ chs c h) VE hb
    (fun w r x ν σ h => honestStreams G E (honest w r) x ν σ h)
    (fun w r x ν σ h => honestCounters G E (honest w r) x ν σ h)
    (fun w r x ν σ h => keyLaw_mergeKeyProg Λ G E hc (honest w r) x ν σ h) h x w a,
    ← honestProof_eq_buildProof G E _ x _ _ _ VE, ← prove_eq_honestProof]

variable [∀ j i, Fintype ((M.comp j).MessageWrite i)]

/-- **Bridge to the hybrid argument**: the prover run through `queryEncoding` is the prover of the
zero-knowledge games, whose proofs are encoded by the proof device `SPBCS.Internal.encodeTotal`;
within the format bounds the device is the constructor of a bounded proof. -/
theorem toFn_encode_niProver (G : Internal.GrindSearch M) (E : (j : ι) → (M.comp j).Encoder)
    (hc : ColsIgnoreNonce E) {V : X → FullTr (withGrindingP P γ) t → Bool}
    {Qs : ∀ x, M.IOPQueries V x} {MV : CausalViews (withGrindingP P γ) t} (VE : M.ViewEncoder E Qs MV) {B : ℕ} (hb : M.FormatBounds Qs B B) :
    (((Internal.niProverOf M Λ honest G E hb).mapOutput some).encode queryEncoding).toFn =
      M.niProverZKM B honest G E Qs := by
  have hp : ∀ H x w a,
      (((Internal.niProverOf M Λ honest G E hb).mapOutput some).encode queryEncoding).toFn.prove H x w a =
        (M.niProverZKM B honest G E Qs).prove H x w a := by
    intro H x w a
    rw [NARG.Prover.toFn_encode_prove, NARG.Prover.toFn_mapOutput_prove, decode_queryEncoding]
    show _ = SPBCS.Internal.encodeTotal M B _
    rw [SPBCS.Internal.encodeTotal_of_bounded _ (prove_eq_honestProof G E _ x _ _ _ (Qs x) ▸
      bounded_honestProof G E _ x _ _ (Qs x) _ (hb.pos_le x) hb.nLeaves_le)]
    exact congrArg some (Subtype.ext (M.toFn_niProver Λ honest G E hc VE hb _ x w a))
  unfold NARG.Prover.toFn niProverZKM
  congr 1
  funext H x w a
  exact hp H x w a

open Classical in
/-- **Everlasting zero knowledge against query-bounded adversaries at a model with an honest
search**: the proof device that the headline `everlastingZeroKnowledge_qrom` instantiates at the
compiled model of a grinding, its honest search (`grindSearch`) and its encoders. -/
theorem Internal.everlastingZeroKnowledge_qrom [DecidableEq R] {honest : Wit → R → CausalProver P t X}
    (G : Internal.GrindSearch M) (E : (j : ι) → (M.comp j).Encoder) (hc : ColsIgnoreNonce E)
    {V : X → FullTr (withGrindingP P γ) t → Bool} {Qs : ∀ x, M.IOPQueries V x}
        {MV₀ : CausalViews P t} (VE : M.ViewEncoder E Qs (MV₀.withGrinding γ)) {B : ℕ}
    (hb : M.FormatBounds Qs B B) {Pub : Type} {pub : X → Pub} {Sim : CausalJointSimulator MV₀ Pub}
    (T : M.Preimages) {rel : Set (X × Wit)} {δ : NNReal} {X' W' : Type} [Fintype X'] [DecidableEq X']
    [Fintype W'] [DecidableEq W'] (fx : X' → X) (fw : W' → Wit)
    (hvzk : CausalHVZK MV₀ rel honest pub Sim δ) :
    GordieHowe.NARG.QROM.EverlastingZeroKnowledge (fun x w => (fx x, fw w) ∈ rel) queryEncoding
      ((Internal.niProverOf M Λ (fun w r => (honest w r).withGrinding γ) G E hb).comap fx fw)
      (PMF.uniformOfFintype _)
      ((Internal.niSimulatorOf VE Λ hb G pub Sim T).comap fx)
      (M.zkError δ) := by
  apply EverlastingZeroKnowledgePure.everlastingZeroKnowledge
  rw [NARG.Prover.mapOutput_comap, NARG.Prover.encode_comap, NARG.Simulator.encode_comap,
    NARG.Prover.toFn_comap, NARG.Simulator.toFn_comap,
    M.toFn_encode_niProver Λ (fun w r => (honest w r).withGrinding γ) G E hc VE hb,
    M.encode_niGrindSimulatorBounded Λ E VE hb G pub Sim T, toFn_niGrindSimulatorProg]
  exact everlastingZeroKnowledge VE B G T fx fw hc hvzk
end


/-! ## The compiled argument of a grinding -/

section Grinding

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t} {X : Type}
  {M : SPBCS Mg P X k kN kS L e} [∀ j i, Fintype ((M.comp j).MessageWrite i)] {ρ : GrindRoles n}
  (S : M.Grinding ρ) (Λ : SiteLayout Mg) {Wit R : Type} [Fintype R] [Nonempty R]

/-- **The encoders of the compiled model of a grinding**: the encoders `E` of the model with
grinding (`encodersWithGrinding`). -/
abbrev Grinding.encoders (E : (j : ι) → (M.comp j).Encoder) :
    (j : ι) → (S.model.comp j).Encoder :=
  M.encodersWithGrinding ρ S E

/-- **The format bounds of the compiled model of a grinding**: the format bounds `hb` of the
model with grinding, at the query phases with grinding (`FormatBounds.withGrinding`). -/
abbrev Grinding.bounds {V : X → FullTr P t → Bool} {Qs : ∀ x, M.IOPQueries V x} {B : ℕ}
    (hb : M.FormatBounds Qs B B) :
    S.model.FormatBounds (fun x => (Qs x).withGrinding ρ S) B B :=
  hb.withGrinding ρ S

/-- **The honest prover of the spBCS compiler at a grinding** (paper `prot:generalized-bcs`;
ethSTARK v1.2 §6.3; ArkLib PR #1807, `Prover.withGrinding`): the compiled grinding prover of the
compiled model `S.model`, at the causal prover `honest` with grinding
(`CausalProver.withGrinding`), the honest search of `S` (`grindSearch`) and the encoders `E` with
grinding (`encodersWithGrinding`), with proofs in the format `B` of the format bounds `hb`
(`FormatBounds.withGrinding`). The proof device `Internal.niProverOf` is generic in the search.

Running time: that of `Internal.niProverOf`, which it is. This running time is argued here, not
proved in Lean. -/
abbrev Grinding.niProver (honest : Wit → R → CausalProver P t X)
    (E : (j : ι) → (M.comp j).Encoder) {V : X → FullTr P t → Bool}
    {Qs : ∀ x, M.IOPQueries V x} {B : ℕ} (hb : M.FormatBounds Qs B B) :=
  Internal.niProverOf S.model Λ (fun w r => (honest w r).withGrinding ρ) (M.grindSearch ρ S)
    (S.encoders E) (S.bounds hb)

open Classical in
/-- **Everlasting zero knowledge of the spBCS compiler against query-bounded
adversaries** (QROM; Unruh 2017 Definition 6, p. 14, over the paper's `(t, Q)`-adversaries,
`def:adversary`, with the query bound of `def:narg-zk-post`; paper `thm:bcs-zk`(1)): the prover
`S.niProver` and the simulator `S.niSimulator`, the compiled grinding prover and simulator of
`S.model = M.withGrinding ρ S` (ethSTARK v1.2 §6.3; ArkLib PR #1807, `withGrinding`), with proofs
in the format `B` of the format bounds `hb`, run through `queryEncoding`: every query-bounded
adversary making at most `tq` queries on every branch before its last proof query and answered on
`Q` proof queries has advantage at most `S.zkError δ tq Q`. Hypothesis: `hvzk`, honest-verifier
zero knowledge of the base IOP on its views `MV` (`CausalHVZK`, CY24 Definition 23.1.8) at the
joint simulator `Sim`.

The statements `X` and witnesses `Wit` are arbitrary types. The adversary writes its proof queries
in a register with finite alphabets `X'` and `W'`, read as statements and witnesses through
arbitrary maps `fx` and `fw` (`comap`). This is no restriction on the adversaries of
`def:adversary`: their registers are those of Watrous (TQI, Definition 2.1, p. 59), whose
alphabets are finite (p. 1), so the proof queries of one adversary range over a finite set of
statements and witnesses, which `X'`, `W'` with the inclusions `fx`, `fw` cover. -/
@[headline]
theorem everlastingZeroKnowledge_qrom [DecidableEq R] {honest : Wit → R → CausalProver P t X}
    (E : (j : ι) → (M.comp j).Encoder) {V : X → FullTr P t → Bool} {Qs : ∀ x, M.IOPQueries V x}
    {MV : CausalViews P t} (VE : M.ViewEncoder E Qs MV) {B : ℕ} (hb : M.FormatBounds Qs B B)
    {Pub : Type} {pub : X → Pub} {Sim : CausalJointSimulator MV Pub} (T : S.Preimages)
    {rel : Set (X × Wit)} {δ : NNReal} {X' W' : Type} [Fintype X'] [DecidableEq X'] [Fintype W']
    [DecidableEq W'] (fx : X' → X) (fw : W' → Wit) (hvzk : CausalHVZK MV rel honest pub Sim δ) :
    GordieHowe.NARG.QROM.EverlastingZeroKnowledge (fun x w => (fx x, fw w) ∈ rel) queryEncoding
      ((S.niProver Λ honest E hb).comap fx fw) (PMF.uniformOfFintype _)
      ((S.niSimulator Λ VE hb pub Sim T).comap fx) (S.zkError δ) :=
  Internal.everlastingZeroKnowledge_qrom S.model Λ (M.grindSearch ρ S)
    (M.encodersWithGrinding ρ S E) (M.colsIgnoreNonce_withGrinding ρ S E) (VE.withGrinding ρ S)
    (hb.withGrinding ρ S) T fx fw hvzk

end Grinding

end GordieHowe.SPBCS
