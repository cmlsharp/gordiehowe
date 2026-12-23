-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.KnowledgeROM

@[expose] public section

/-!
# The sealed spBCS argument

The sealed sibling of the spBCS argument. A designated *seal leaf* `z` is a leaf of the term
after every other leaf; its first chain input (`slotInput z 0`) reads every other leaf, each
in full or through the final digest of a branch hidden from it. The seal of a proof is the
digest of that input (`sealOf`), a deterministic function of the oracle and the proof. A sealed
proof is a proof with a digest (`SealedProof`), and the sealed verifier accepts it when the
verifier accepts the proof and the digest is the seal (`AcceptsSealed`). The verifier already
queries the seal's input, so the sealed verifier makes the same queries as the verifier.

* `SealedProof`, `sealOf`, `sealProof`, `AcceptsSealed`: the sealed proof, the seal, the honest
  sealing of a proof and the sealed verifier; `AcceptsSealed.accepts`, `acceptsSealed_seal_iff`.
* `SealNode`, `SealReaches`: the verifier's chain inputs, stream points and final inputs, and
  the structural relation "the digest of the answer at this node is carried by a later node, up
  to the seal input". `SealLeaf z`: the seal leaf has only prover rounds and the stream point of
  every challenge round reaches the seal. `SealEdge`, `SealPath`: one step of that relation, and
  a path of `m` steps to the seal input.
* `nodeSlot`, `nodeSlot_of_edge`: where the query at the head of an edge holds the digest of the
  answer at its tail.
* `sealTarget`: the target of a node, the digest that the adversary's table and the seal fix for
  its answer. It walks the table back from the seal along the node's shortest path (`sealNext`),
  taking at each node the recorded preimage of the digest so far (`digestPreimage`) and the slot of
  the earlier node in it. It reads no oracle, so it is fixed before the verifier runs.
* `sealTarget_or_unrecorded`: on an accepting sealed run and a table without a digest collision,
  a node with a path to the seal hits its target, or some node with a path to the seal is
  unrecorded and hits its target. No probability.
* `sealNodes`, `trace_roundsProg_eq_map`, `nodeQuery_injOn`: the verifier's nodes in query order,
  and, without a digest collision, one query per node.
* `prob_sealed_unrecorded_le`: the probability that a stream point of a challenge round of an
  accepted sealed proof is not in the adversary's log while the run has no digest collision: one
  guess per verifier step, `kq/2^(8k)`.
* `expansionSealed`: the verifier's queries on a sealed claim, padded with a query `pad`: a
  Merkle-node query for the knowledge bound (no stream point, so a fresh padding answer costs
  collision terms only), the extractor table's `xof` padding for simulation extraction, charged
  when the log hits it (`PadHit`, `prob_log_padHit_le`).
* `SealedEscape`, `sealedEscape_of_accepts`, `prob_sealedEscape_le`: an accepted sealed claim whose
  log has no digest collision and does not extract escapes, with probability at most
  `t κ + max 2 T C(t + kq, 2)/2^(8k) + kq/2^(8k)` plus the probability that the log hits the
  padding: the collision bound of each step at the answers before it (`prob_log_sealed_bad_le`)
  and one guess per verifier step (`prob_sealed_unrecorded_le`).
* `knowledge_of_causalRBR_rom_joint_sealed`: the sealed ROM knowledge bound
  `knowledgeErrorROMSealed`, `t κ + (max 2 T + 1) C(t + kq, 2)/2^(8k) + kq/2^(8k)`, adding the
  digest collisions of the run (`prob_log_collision_le`).
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm
open scoped ENNReal NNReal BigOperators

variable {ι : Type} {t : SPTerm ι} {Mg : Merges t} {k kN kS L e : ℕ} {n : ι → ℕ}
  {P : (j : ι) → ProtocolSpec (n j)} [∀ j i, Fintype ((P j).Challenge i)]
  [∀ j i, DecidableEq ((P j).Challenge i)] {X : Type}

/-! ### The seal and the sealed verifier -/

section Seal

variable (M : SPBCS Mg P X k kN kS L e)

/-- **A sealed proof**: a proof and a `k`-byte digest, the seal. -/
structure SealedProof where
  /-- The proof. -/
  proof : M.NIProof
  /-- The seal. -/
  sealDigest : Digest k

variable (z : t.Leaf) (h : Query k kN kS L → Out k e) (x : X)

/-- **The seal of a proof** at the seal leaf `z`: the digest of the answer at the first chain
input of `z`. -/
def sealOf (π : M.NIProof) : Digest k :=
  (h (M.slotInput x π h z 0 (Nat.zero_le _))).digest

/-- **The honest sealing of a proof**: the proof with its seal. -/
def sealProof (π : M.NIProof) : M.SealedProof := ⟨π, M.sealOf z h x π⟩

/-- **The sealed verifier accepts**: the verifier accepts the proof and the digest is its seal. -/
def AcceptsSealed [∀ j i, Nonempty ((P j).Challenge i)] {V : X → FullTr P t → Bool}
    (σ : M.SealedProof) (Q : M.IOPQueries V x) : Prop :=
  M.Accepts h x σ.proof Q ∧ σ.sealDigest = M.sealOf z h x σ.proof

variable {M z h x}

/-- **A sealed proof the sealed verifier accepts is a proof the verifier accepts.** -/
theorem AcceptsSealed.accepts [∀ j i, Nonempty ((P j).Challenge i)] {V : X → FullTr P t → Bool}
    {σ : M.SealedProof} {Q : M.IOPQueries V x} (hv : M.AcceptsSealed z h x σ Q) :
    M.Accepts h x σ.proof Q :=
  hv.1

variable (M z h x) in
/-- **The sealed verifier accepts the honest sealing of a proof exactly when the verifier accepts
the proof.** -/
theorem acceptsSealed_seal_iff [∀ j i, Nonempty ((P j).Challenge i)] {V : X → FullTr P t → Bool}
    (π : M.NIProof) (Q : M.IOPQueries V x) :
    M.AcceptsSealed z h x (M.sealProof z h x π) Q ↔ M.Accepts h x π Q :=
  ⟨fun hv => hv.1, fun hv => ⟨hv, rfl⟩⟩

end Seal

/-! ### The nodes of the verifier and the seal relation -/

section Nodes

variable (Mg) in
/-- **A node of the verifier's chains**: the chain input of round `r` of leaf `p`, the stream
point of round `r` of leaf `p`, or the final input of the branch of site `s`. -/
inductive SealNode where
  /-- The chain input of round `r` of leaf `p`. -/
  | input (p : t.Leaf) (r : ℕ)
  /-- The stream point of round `r` of leaf `p`. -/
  | point (p : t.Leaf) (r : ℕ)
  /-- The final input of the branch of site `s`. -/
  | final (s : Mg.Site)

variable (P) in
/-- **Round `r` of leaf `p` is a challenge round.** -/
def IsChallengeRound (p : t.Leaf) (r : ℕ) : Prop :=
  ∃ hr : r < n p.label, (P p.label).dir ⟨r, hr⟩ = .V_to_P

variable (P Mg) in
/-- **The digest of the answer at a node is carried, through recorded-looking inputs, to the seal
input** (module docstring). Each constructor is one edge "the digest of the answer at this node
is part of the input of that node":
* `sealInput`: the seal input, the first chain input of the seal leaf `z`;
* `point_input`: the stream answer of a challenge round is absorbed into the chain, so a later
  chain input of the same leaf holds it among its own items;
* `point_leaf`, `point_sink`: an observer that reads the leaf in full holds it;
* `input_point`: the digest of a chain input is the key of its stream point;
* `final_leaf`, `final_sink`: a final digest is held by every observer its branch is hidden
  from. -/
inductive SealReaches (z : t.Leaf) : SealNode Mg → Prop
  | sealInput : SealReaches z (.input z 0)
  | point_input {p : t.Leaf} {r r' : ℕ} (hc : IsChallengeRound P p r) (hlt : r < r')
      (hr' : r' < n p.label) : SealReaches z (.input p r') → SealReaches z (.point p r)
  | point_leaf {p q : t.Leaf} {r r' : ℕ} (hc : IsChallengeRound P p r)
      (hv : (Merges.Obs.leaf q : Mg.Obs).Visible p) (hr' : r' < n q.label) :
      SealReaches z (.input q r') → SealReaches z (.point p r)
  | point_sink {p : t.Leaf} {r : ℕ} {s : Mg.Site} (hc : IsChallengeRound P p r)
      (hv : (Merges.Obs.sink s : Mg.Obs).Visible p) :
      SealReaches z (.final s) → SealReaches z (.point p r)
  | input_point {p : t.Leaf} {r : ℕ} (hc : IsChallengeRound P p r) :
      SealReaches z (.point p r) → SealReaches z (.input p r)
  | final_leaf {s : Mg.Site} {q : t.Leaf} {r : ℕ} (hs : Mg.part s q) (hr : r < n q.label) :
      SealReaches z (.input q r) → SealReaches z (.final s)
  | final_sink {s s' : Mg.Site} (hs : Mg.Hides s (.sink s')) :
      SealReaches z (.final s') → SealReaches z (.final s)

variable (P Mg) in
/-- **A seal leaf**: a leaf with at least one round, all of them prover rounds, such that the
stream point of every challenge round of the composite reaches the seal input. -/
structure SealLeaf (z : t.Leaf) : Prop where
  /-- The seal leaf has a round, so it has a first chain input. -/
  pos : 0 < n z.label
  /-- The seal leaf has only prover rounds: its stream points complete no challenge. -/
  prover : ∀ r : Fin (n z.label), (P z.label).dir r = .P_to_V
  /-- The stream point of every challenge round reaches the seal input. -/
  reaches : ∀ c : ChIdx P t, SealReaches Mg P z (.point c.leaf c.idx.1.1)

variable (P Mg) in
/-- **One edge of the seal relation**: the digest of the answer at `u` is part of the query at
`v`. The constructors are the steps of `SealReaches`. -/
inductive SealEdge : SealNode Mg → SealNode Mg → Prop
  /-- A later chain input of the leaf holds the absorbed stream digest. -/
  | point_input {p : t.Leaf} {r r' : ℕ} (hc : IsChallengeRound P p r) (hlt : r < r')
      (hr' : r' < n p.label) : SealEdge (.point p r) (.input p r')
  /-- A chain input of an observer reading the leaf in full holds the absorbed stream digest. -/
  | point_leaf {p q : t.Leaf} {r r' : ℕ} (hc : IsChallengeRound P p r)
      (hv : (Merges.Obs.leaf q : Mg.Obs).Visible p) (hr' : r' < n q.label) :
      SealEdge (.point p r) (.input q r')
  /-- The final input of a branch reading the leaf in full holds the absorbed stream digest. -/
  | point_sink {p : t.Leaf} {r : ℕ} {s : Mg.Site} (hc : IsChallengeRound P p r)
      (hv : (Merges.Obs.sink s : Mg.Obs).Visible p) : SealEdge (.point p r) (.final s)
  /-- The digest of a chain input is the key of its stream point. -/
  | input_point {p : t.Leaf} {r : ℕ} (hc : IsChallengeRound P p r) :
      SealEdge (.input p r) (.point p r)
  /-- A chain input of a leaf in the part of a site holds its final digest. -/
  | final_leaf {s : Mg.Site} {q : t.Leaf} {r : ℕ} (hs : Mg.part s q) (hr : r < n q.label) :
      SealEdge (.final s) (.input q r)
  /-- The final input of a branch hiding another site's branch holds its final digest. -/
  | final_sink {s s' : Mg.Site} (hs : Mg.Hides s (.sink s')) : SealEdge (.final s) (.final s')

variable (P Mg) in
/-- **A path of `m` edges from a node to the seal input** of the seal leaf `z`. -/
inductive SealPath (z : t.Leaf) : ℕ → SealNode Mg → Prop
  /-- The seal input. -/
  | atSeal : SealPath z 0 (.input z 0)
  /-- One edge, then a path. -/
  | step {u v : SealNode Mg} {m : ℕ} : SealEdge Mg P u v → SealPath z m v → SealPath z (m + 1) u

omit [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] in
/-- **A node that reaches the seal has a path to the seal input.** -/
theorem SealReaches.exists_sealPath {z : t.Leaf} {nd : SealNode Mg}
    (h : SealReaches Mg P z nd) : ∃ m, SealPath Mg P z m nd := by
  induction h with
  | sealInput => exact ⟨0, .atSeal⟩
  | point_input hc hlt hr' _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, .step (.point_input hc hlt hr') hm⟩
  | point_leaf hc hv hr' _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, .step (.point_leaf hc hv hr') hm⟩
  | point_sink hc hv _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, .step (.point_sink hc hv) hm⟩
  | input_point hc _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, .step (.input_point hc) hm⟩
  | final_leaf hs hr _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, .step (.final_leaf hs hr) hm⟩
  | final_sink hs _ ih =>
    obtain ⟨m, hm⟩ := ih
    exact ⟨m + 1, .step (.final_sink hs) hm⟩

/-! ### The target of a node: walking the adversary's table back from the seal -/

variable (P Mg) in
/-- **The fewest edges from a node to the seal input** (`0` for a node without a path). -/
noncomputable def sealDist (z : t.Leaf) (nd : SealNode Mg) : ℕ :=
  open Classical in if hd : ∃ m, SealPath Mg P z m nd then Nat.find hd else 0

variable (P Mg) in
/-- **The next node on a shortest path to the seal input**, chosen once per node. -/
noncomputable def sealNext (z : t.Leaf) (nd : SealNode Mg) : Option (SealNode Mg) :=
  open Classical in
  if hd : ∃ v, SealEdge Mg P nd v ∧ SealPath Mg P z (sealDist Mg P z nd - 1) v then
    some hd.choose
  else none

/-- **The recorded query whose answer has the digest `d`**, if one exists: on a table without a
digest collision, the only one. -/
noncomputable def digestPreimage (D : ODB k kN kS L e) (d : Digest k) :
    Option (Query k kN kS L) :=
  open Classical in
  if hd : ∃ q ∈ D, (D.lookup q).map Out.digest = some d then some hd.choose else none

/-- **The recorded query of a digest** on a table without a digest collision. -/
theorem digestPreimage_eq {D : ODB k kN kS L e} (hD : D ∉ digestCollision)
    {q : Query k kN kS L} {y : Out k e} (hq : D.lookup q = some y) :
    digestPreimage D y.digest = some q := by
  have hex : ∃ q ∈ D, (D.lookup q).map Out.digest = some y.digest :=
    ⟨q, Finmap.mem_of_lookup_eq_some hq, by rw [hq]; rfl⟩
  rw [digestPreimage, dite_eq_left_of_eq_true (eq_true hex), Option.some_inj]
  have hl := hex.choose_spec.2
  cases hy : D.lookup hex.choose with
  | none => rw [hy] at hl; simp at hl
  | some y' =>
    rw [hy, Option.map_some, Option.some_inj] at hl
    exact eq_of_lookup_digest_eq hD hy hq hl

variable (M : SPBCS Mg P X k kN kS L e) (h : Query k kN kS L → Out k e) (x : X)
  (π : M.NIProof)

/-- **The query of the verifier at a node** on the proof `π`; a Merkle-node query of zero
digests past the rounds of a leaf. -/
def nodeQuery : SealNode Mg → Query k kN kS L
  | .input p r => if hr : r ≤ n p.label then M.slotInput x π h p r hr else .node 0 0
  | .point p r => if hr : r ≤ n p.label then M.slotPoint x π h p r hr else .node 0 0
  | .final s => .transcript (M.senc.encode (finalContent (M.ssOf x π)
      (M.chains h (M.ssOf x π) π.writes) (M.finals h (M.ssOf x π) π.writes) s))

/-- **The absorbed digest at index `r` of leaf `p`'s chain in a content**: among the own items
when `p` is the content's leaf, in the view's chain of `p` otherwise. -/
def chainSlot (c : M.MContent) (p : t.Leaf) (r : ℕ) : Option (Digest k) :=
  match c with
  | .round _ p' chs _ own =>
    if p' = p then own[r]?.bind Item.getAbsorb else (chs p)[r]?.bind Item.getAbsorb
  | .final _ _ chs _ => (chs p)[r]?.bind Item.getAbsorb

/-- **The digest a query holds at the slot of a node**: the key of a stream point for a chain
input; the absorbed item of the leaf's chain at the round for a stream point; the final digest of
the site for a final input. -/
def nodeSlot : SealNode Mg → Query k kN kS L → Option (Digest k)
  | .input _ _, .xof κ _ => some κ
  | .point p r, .transcript b => (M.senc.decode b).bind fun c => M.chainSlot c p r
  | .final s, .transcript b => (M.senc.decode b).map fun c => c.ds s
  | _, _ => none

/-- **The target of a node at fuel `m`**: the seal at fuel `0`; otherwise the slot of the node in
the recorded preimage of the target of the next node. -/
noncomputable def sealTargetAux (z : t.Leaf) (D : ODB k kN kS L e) (sd : Digest k) :
    ℕ → SealNode Mg → Option (Digest k)
  | 0, _ => some sd
  | m + 1, nd => (sealNext Mg P z nd).bind fun v =>
      (sealTargetAux z D sd m v).bind fun d => (digestPreimage D d).bind (M.nodeSlot nd)

/-- **The target of a node** (module docstring): the digest the table `D` and the seal `sd` fix
for the answer at the node, by walking `D` back from the seal along the node's shortest path.
It reads no oracle. -/
noncomputable def sealTarget (z : t.Leaf) (D : ODB k kN kS L e) (sd : Digest k)
    (nd : SealNode Mg) : Option (Digest k) :=
  M.sealTargetAux z D sd (sealDist Mg P z nd) nd

variable (Mg n) in
/-- **The verifier's nodes at an observer**, in its query order: the chain input and the stream
point of each round of a leaf; the final input of a branch. -/
def obsNodes : Mg.Obs → List (SealNode Mg)
  | .leaf p => (List.range (n p.label)).flatMap fun r => [.input p r, .point p r]
  | .sink s => [.final s]

variable (Mg n) in
/-- **The verifier's nodes**, in its query order (`trace_roundsProg_eq_map`). -/
def sealNodes : List (SealNode Mg) := (obsOrder Mg).flatMap (obsNodes Mg n)

/-! ### The slots of the edges -/

section Edges

variable {M h x π}

theorem nodeQuery_input {p : t.Leaf} {r : ℕ} (hr : r ≤ n p.label) :
    M.nodeQuery h x π (.input p r) = M.slotInput x π h p r hr := by
  simp only [nodeQuery, hr, ↓reduceDIte]

theorem nodeQuery_point {p : t.Leaf} {r : ℕ} (hr : r ≤ n p.label) :
    M.nodeQuery h x π (.point p r) = M.slotPoint x π h p r hr := by
  simp only [nodeQuery, hr, ↓reduceDIte]

/-- **The digest of a final input is the final digest.** -/
theorem digest_nodeQuery_final (s : Mg.Site) :
    (h (M.nodeQuery h x π (.final s))).digest = M.finals h (M.ssOf x π) π.writes s :=
  (finals_eq π.writes s).symm

/-- **The item at a challenge round of every longer prefix of a leaf's chain** is its absorbed
stream digest. -/
theorem chainWith_getElem?_absorb {p : t.Leaf} {r r' : ℕ} (hc : IsChallengeRound P p r)
    (hlt : r < r') (hr' : r' ≤ n p.label) :
    ((M.comp p.label).chainWith (π.writes p)
        (M.key h (M.ssOf x π) (M.chains h (M.ssOf x π) π.writes)
          (M.finals h (M.ssOf x π) π.writes) p) π.salt h r' hr')[r]? =
      some (Item.absorb (h (M.slotPoint x π h p r hc.1.le)).digest) := by
  refine ((M.comp p.label).chainWith_getElem? (π.writes p)
    (M.key h (M.ssOf x π) (M.chains h (M.ssOf x π) π.writes) (M.finals h (M.ssOf x π) π.writes)
      p) π.salt h r' hr' r hlt).trans ?_
  obtain ⟨hr, hd⟩ := hc
  have hnd : ¬ (P p.label).dir ⟨r, hr⟩ = .P_to_V := by rw [hd]; exact fun e => nomatch e
  unfold ComponentModel.itemWith
  simp only [hnd, ↓reduceDIte]
  rfl

/-- **The item at a challenge round of a leaf's chain** is its absorbed stream digest. -/
theorem chains_getElem?_absorb {p : t.Leaf} {r : ℕ} (hc : IsChallengeRound P p r) :
    (M.chains h (M.ssOf x π) π.writes p)[r]? =
      some (Item.absorb (h (M.slotPoint x π h p r hc.1.le)).digest) := by
  rw [chains_eq_chainWith]
  exact chainWith_getElem?_absorb hc hc.1 le_rfl

/-- **The query at the head of an edge holds the digest of the answer at its tail**, at the
tail's slot. -/
theorem nodeSlot_of_edge {u v : SealNode Mg} (he : SealEdge Mg P u v) :
    M.nodeSlot u (M.nodeQuery h x π v) = some (h (M.nodeQuery h x π u)).digest := by
  cases he with
  | input_point hc =>
    rw [nodeQuery_input hc.1.le, nodeQuery_point hc.1.le]
    rfl
  | @point_input p r r' hc hlt hr' =>
    rw [nodeQuery_input hr'.le, nodeQuery_point hc.1.le, slotInput]
    have hl : ((M.comp p.label).chainWith (π.writes p)
        (M.key h (M.ssOf x π) (M.chains h (M.ssOf x π) π.writes)
          (M.finals h (M.ssOf x π) π.writes) p) π.salt h _ hr'.le).length < n p.label := by
      rw [ComponentModel.length_chainWith]
      exact hr'
    simp only [nodeSlot]
    rw [M.senc.decode_encode _ (wf_roundContent_chains (M := M) (h := h)
      (ss := M.ssOf x π) (wr := π.writes) p (ComponentModel.chainWF_chainWith _ _ _ _ _ _ _) hl),
      Option.bind_some]
    simp only [roundContent, chainSlot, ↓reduceIte]
    rw [chainWith_getElem?_absorb hc hlt hr'.le]
    rfl
  | @point_leaf p q r r' hc hv hr' =>
    rw [nodeQuery_input hr'.le, nodeQuery_point hc.1.le, slotInput]
    have hl : ((M.comp q.label).chainWith (π.writes q)
        (M.key h (M.ssOf x π) (M.chains h (M.ssOf x π) π.writes)
          (M.finals h (M.ssOf x π) π.writes) q) π.salt h _ hr'.le).length < n q.label := by
      rw [ComponentModel.length_chainWith]
      exact hr'
    have hqp : q ≠ p := by
      rintro rfl
      exact lt_irrefl _ (Merges.Obs.rank_lt_of_reads (Merges.Obs.reads_leaf.2 hv.1))
    simp only [nodeSlot]
    rw [M.senc.decode_encode _ (wf_roundContent_chains (M := M) (h := h)
      (ss := M.ssOf x π) (wr := π.writes) q (ComponentModel.chainWF_chainWith _ _ _ _ _ _ _) hl),
      Option.bind_some]
    simp only [roundContent, chainSlot, hqp, ↓reduceIte]
    rw [Merges.Obs.viewChains_of_visible _ _ hv, chains_getElem?_absorb hc]
    rfl
  | @point_sink p r s hc hv =>
    rw [nodeQuery_point hc.1.le]
    change M.nodeSlot _ (.transcript (M.senc.encode (finalContent (M.ssOf x π)
      (M.chains h (M.ssOf x π) π.writes) (M.finals h (M.ssOf x π) π.writes) s))) = _
    simp only [nodeSlot]
    rw [M.senc.decode_encode _ (wf_finalContent_chains (M := M) (h := h)
      (ss := M.ssOf x π) (wr := π.writes) s), Option.bind_some]
    simp only [finalContent, chainSlot]
    rw [Merges.Obs.viewChains_of_visible _ _ hv, chains_getElem?_absorb hc]
    rfl
  | @final_leaf s q r hs hr =>
    rw [digest_nodeQuery_final, nodeQuery_input hr.le, slotInput]
    have hl : ((M.comp q.label).chainWith (π.writes q)
        (M.key h (M.ssOf x π) (M.chains h (M.ssOf x π) π.writes)
          (M.finals h (M.ssOf x π) π.writes) q) π.salt h _ hr.le).length < n q.label := by
      rw [ComponentModel.length_chainWith]
      exact hr
    simp only [nodeSlot]
    rw [M.senc.decode_encode _ (wf_roundContent_chains (M := M) (h := h)
      (ss := M.ssOf x π) (wr := π.writes) q (ComponentModel.chainWF_chainWith _ _ _ _ _ _ _) hl),
      Option.map_some]
    simp only [roundContent, Content.ds]
    rw [Merges.Obs.viewDs_of_hides (.leaf q) _ hs]
  | @final_sink s s' hs =>
    rw [digest_nodeQuery_final]
    change M.nodeSlot _ (.transcript (M.senc.encode (finalContent (M.ssOf x π)
      (M.chains h (M.ssOf x π) π.writes) (M.finals h (M.ssOf x π) π.writes) s'))) = _
    simp only [nodeSlot]
    rw [M.senc.decode_encode _ (wf_finalContent_chains (M := M) (h := h)
      (ss := M.ssOf x π) (wr := π.writes) s'), Option.map_some]
    simp only [finalContent, Content.ds]
    rw [Merges.Obs.viewDs_of_hides _ _ hs]

end Edges

/-! ### The walk to the seal -/

section Walk

variable {z : t.Leaf}

omit [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] in
/-- **The shortest path**: a node with a path of `m` edges has one of `sealDist` edges, and
`sealDist ≤ m`. -/
theorem SealPath.dist_spec {m : ℕ} {nd : SealNode Mg} (hp : SealPath Mg P z m nd) :
    SealPath Mg P z (sealDist Mg P z nd) nd ∧ sealDist Mg P z nd ≤ m := by
  have hd : ∃ m, SealPath Mg P z m nd := ⟨m, hp⟩
  rw [sealDist, dite_eq_left_of_eq_true (eq_true hd)]
  classical
  exact ⟨Nat.find_spec (p := fun m => SealPath Mg P z m nd) _,
    Nat.find_min' (p := fun m => SealPath Mg P z m nd) _ hp⟩

omit [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] in
/-- **The next node is one edge closer to the seal input.** -/
theorem sealNext_spec {d : ℕ} {nd : SealNode Mg} (hp : SealPath Mg P z (d + 1) nd)
    (hdist : sealDist Mg P z nd = d + 1) :
    ∃ v, sealNext Mg P z nd = some v ∧ SealEdge Mg P nd v ∧ SealPath Mg P z d v ∧
      sealDist Mg P z v = d := by
  have hex : ∃ v, SealEdge Mg P nd v ∧ SealPath Mg P z (sealDist Mg P z nd - 1) v := by
    cases hp with
    | step he hv => exact ⟨_, he, by rw [hdist, Nat.add_sub_cancel]; exact hv⟩
  have hs := hex.choose_spec
  have hpath : SealPath Mg P z d hex.choose :=
    Eq.mp (congrArg (fun m => SealPath Mg P z m hex.choose) (by omega)) hs.2
  refine ⟨hex.choose, by rw [sealNext, dite_eq_left_of_eq_true (eq_true hex)], hs.1, hpath, ?_⟩
  obtain ⟨hpv, hle⟩ := hpath.dist_spec
  have := (SealPath.step hs.1 hpv).dist_spec.2
  omega

/-- **The target of a node one edge from the next one.** -/
theorem sealTarget_step {D : ODB k kN kS L e} {sd : Digest k} {d : ℕ} {nd v : SealNode Mg}
    (hnext : sealNext Mg P z nd = some v) (hdist : sealDist Mg P z nd = d + 1)
    (hdv : sealDist Mg P z v = d) :
    M.sealTarget z D sd nd =
      (M.sealTarget z D sd v).bind fun d' => (digestPreimage D d').bind (M.nodeSlot nd) := by
  simp only [sealTarget, hdist, hdv, sealTargetAux, hnext, Option.bind_some]

variable [∀ j i, Nonempty ((P j).Challenge i)] {V : X → FullTr P t → Bool} {M h x}

/-- **A node on a path to the seal hits its target, or an unrecorded node does** (module
docstring): on an accepting sealed run and a table `D` without a digest collision that records
answers of `h`, the target of a node with a path to the seal is the digest of its answer, or some
node with a path to the seal is not in `D` and the digest of its answer is its target. No
probability: the last node of the path outside `D` is the witness. -/
theorem sealTarget_or_unrecorded {σ : M.SealedProof} {Q : M.IOPQueries V x}
    (hv : M.AcceptsSealed z h x σ Q) {D : ODB k kN kS L e} (hD : D ∉ digestCollision)
    (hDh : ∀ q ∈ D, D.lookup q = some (h q)) :
    ∀ d (nd : SealNode Mg), sealDist Mg P z nd = d → (∃ m, SealPath Mg P z m nd) →
      M.sealTarget z D σ.sealDigest nd = some (h (M.nodeQuery h x σ.proof nd)).digest ∨
      ∃ w, (∃ m, SealPath Mg P z m w) ∧ M.nodeQuery h x σ.proof w ∉ D ∧
        M.sealTarget z D σ.sealDigest w = some (h (M.nodeQuery h x σ.proof w)).digest
  | 0, nd, hd, ⟨_, hp⟩ => by
    have hp0 := hp.dist_spec.1
    rw [hd] at hp0
    cases hp0
    left
    simp only [sealTarget, hd, sealTargetAux]
    rw [nodeQuery_input (Nat.zero_le _), hv.2]
    rfl
  | d + 1, nd, hd, ⟨_, hp⟩ => by
    have hpd := hp.dist_spec.1
    rw [hd] at hpd
    obtain ⟨v, hn, he, hpv, hdv⟩ := sealNext_spec hpd hd
    rcases sealTarget_or_unrecorded hv hD hDh d v hdv ⟨d, hpv⟩ with ht | hw
    · by_cases hvD : M.nodeQuery h x σ.proof v ∈ D
      · left
        rw [sealTarget_step M hn hd hdv, ht, Option.bind_some,
          digestPreimage_eq hD (hDh _ hvD), Option.bind_some]
        exact nodeSlot_of_edge he
      · exact Or.inr ⟨v, ⟨d, hpv⟩, hvD, ht⟩
    · exact Or.inr hw

end Walk

end Nodes

/-! ### The probability that a stream point is unrecorded -/

section Unrecorded

variable [∀ j i, Nonempty ((P j).Challenge i)] (M : SPBCS Mg P X k kN kS L e)
  {V : X → FullTr P t → Bool}

/-- **The verifier's queries on a sealed claim**, padded with the query `pad`: the knowledge
bound pads with a Merkle-node query of zero digests, which is no stream point, so a fresh padding
answer costs collision terms only; the simulation-extraction bound pads as the extractor's query
table does. -/
def expansionSealed (Qs : ∀ x, M.IOPQueries V x) (pad : Query k kN kS L) :
    Expansion (Query k kN kS L) (Out k e) (Claim X M.SealedProof) :=
  GordieHowe.OracleProg.toExpansion (fun c => M.queryProg c.stmt c.proof.proof (Qs c.stmt)) pad

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The queries of the sealed expansion**: the verifier's queries on the unsealed claim, padded
with `pad`. -/
theorem queries_expansionSealed (Qs : ∀ x, M.IOPQueries V x) (pad : Query k kN kS L)
    (h : Query k kN kS L → Out k e) (c : Claim X M.SealedProof) {kq : ℕ} (i : Fin kq) :
    (M.expansionSealed Qs pad).queries h c i =
      ((M.queries c.stmt c.proof.proof h (Qs c.stmt))[i.1]?).getD pad := by
  rw [expansionSealed, GordieHowe.OracleProg.queries_toExpansion]
  rfl

/-- **The claim without its seal.** -/
def unsealClaim (c : Claim X M.SealedProof) : Claim X M.NIProof := ⟨c.stmt, c.proof.proof⟩

section Append

variable {Qs : ∀ x, M.IOPQueries V x} {pad : Query k kN kS L} {kq tq : ℕ}
  (𝒜 : ROM.Alg (Query k kN kS L) (Out k e) (Claim X M.SealedProof) tq)
  (h : Query k kN kS L → Out k e)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The queries of the algorithm followed by the sealed verifier**: after `tq + i` steps,
`𝒜`'s queries and the first `i` verifier queries, padded with `pad`. -/
theorem queries_appendSealed (i : ℕ) :
    (𝒜.append (M.expansionSealed Qs pad) kq).queries h (tq + i) = 𝒜.queries h tq ++
      (List.range i).map fun j => ((M.queries (𝒜.output h).stmt (𝒜.output h).proof.proof h
        (Qs (𝒜.output h).stmt))[j]?).getD pad := by
  have hrun : (M.expansionSealed Qs pad).run h (𝒜.output h) i =
      (List.range i).map fun j => ((M.queries (𝒜.output h).stmt (𝒜.output h).proof.proof h
        (Qs (𝒜.output h).stmt))[j]?).getD pad :=
    Expansion.run_eq_of_next (M.expansionSealed Qs pad) h (𝒜.output h)
      ((M.queryProg (𝒜.output h).stmt (𝒜.output h).proof.proof
        (Qs (𝒜.output h).stmt)).paddedTrace_eq_next h pad) i
  rw [← hrun]
  exact 𝒜.queries_append_add _ kq h i

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **Step `tq + i` of the algorithm followed by the sealed verifier** is verifier query `i`, or
the padding `pad` past the verifier's queries. -/
theorem queryAt_appendSealed (i : ℕ) :
    (𝒜.append (M.expansionSealed Qs pad) kq).queryAt h (tq + i) =
      ((M.queries (𝒜.output h).stmt (𝒜.output h).proof.proof h
        (Qs (𝒜.output h).stmt))[i]?).getD pad := by
  have h1 := M.queries_appendSealed (Qs := Qs) (pad := pad) (kq := kq) 𝒜 h (i + 1)
  rw [← Nat.add_assoc, ROM.Alg.queries_succ, M.queries_appendSealed 𝒜 h i, List.range_succ,
    List.map_append, ← List.append_assoc] at h1
  exact List.singleton_inj.1 (List.append_cancel_left h1)

end Append

omit [∀ j i, Nonempty ((P j).Challenge i)] in
variable {M} in
/-- **The position a verifier chain input fixes** is its leaf and round. -/
theorem keyPos_slotInput {x : X} {π : M.NIProof} {h : Query k kN kS L → Out k e} {p : t.Leaf}
    {r : ℕ} (hr : r < n p.label) : M.keyPos (M.slotInput x π h p r hr.le) = some (p, r) := by
  have hl : ((M.comp p.label).chainWith (π.writes p)
      (M.key h (M.ssOf x π) (M.chains h (M.ssOf x π) π.writes)
        (M.finals h (M.ssOf x π) π.writes) p) π.salt h r hr.le).length < n p.label := by
    rw [ComponentModel.length_chainWith]
    exact hr
  have hd := M.senc.decode_encode _ (wf_roundContent_chains (M := M) (h := h) (ss := M.ssOf x π)
    (wr := π.writes) p (ComponentModel.chainWF_chainWith _ _ _ _ _ _ _) hl)
  simp only [slotInput, keyPos, hd, Option.bind_some]
  simp [roundContent, ComponentModel.length_chainWith]

variable {M} in
/-- **A node that reaches the seal is a verifier query**: a chain input or stream point of a round
of a leaf, or a final input. -/
theorem SealReaches.mem_queries {z : t.Leaf} (hz : SealLeaf Mg P z) {x : X} {π : M.NIProof}
    {h : Query k kN kS L → Out k e} (Q : M.IOPQueries V x) {nd : SealNode Mg}
    (hr : SealReaches Mg P z nd) : M.nodeQuery h x π nd ∈ M.queries x π h Q := by
  rw [queries_eq]
  refine List.mem_append_left _ ?_
  have hin : ∀ {p : t.Leaf} {r : ℕ} (hr : r < n p.label),
      M.nodeQuery h x π (.input p r) ∈ (M.roundsProg x π).trace h := fun {p r} hr => by
    rw [nodeQuery_input hr.le]
    exact (M.mem_roundsProg_input x π h p r hr).1
  have hpt : ∀ {p : t.Leaf} {r : ℕ} (hc : IsChallengeRound P p r),
      M.nodeQuery h x π (.point p r) ∈ (M.roundsProg x π).trace h := fun {p r} hc => by
    rw [nodeQuery_point hc.1.le]
    exact (M.mem_roundsProg_input x π h p r hc.1).2
  cases hr with
  | sealInput => exact hin hz.pos
  | point_input hc _ _ _ => exact hpt hc
  | point_leaf hc _ _ _ => exact hpt hc
  | point_sink hc _ _ => exact hpt hc
  | input_point hc _ => exact hin hc.1
  | final_leaf _ _ _ => exact M.mem_roundsProg_final x π h _
  | final_sink _ _ => exact M.mem_roundsProg_final x π h _

/-! ### The verifier's nodes in query order -/

section NodeOrder

omit [∀ j i, Nonempty ((P j).Challenge i)] in
variable {M} in
/-- **The queries of a leaf's chain program are those of its nodes.** -/
theorem trace_chainProg_eq_map (x : X) (π : M.NIProof) (h : Query k kN kS L → Out k e)
    (p : t.Leaf) : ∀ r (hr : r ≤ n p.label),
    ((M.comp p.label).chainProg (π.writes p) π.salt
      (fun l => M.senc.encode (roundContent (M.ssOf x π) (M.chains h (M.ssOf x π) π.writes)
        (M.finals h (M.ssOf x π) π.writes) p l)) r hr).trace h =
      ((List.range r).flatMap fun j => [SealNode.input p j, .point p j]).map
        (M.nodeQuery h x π)
  | 0, _ => rfl
  | r + 1, hr => by
    rw [ComponentModel.chainProg, GordieHowe.OracleProg.trace_bind, ComponentModel.run_chainProg,
      trace_chainProg_eq_map x π h p r (by omega), List.range_succ, List.flatMap_append,
      List.map_append]
    simp only [GordieHowe.OracleProg.trace_query, GordieHowe.OracleProg.trace_pure,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_cons, List.map_nil,
      nodeQuery_input (show r ≤ n p.label by omega), nodeQuery_point (show r ≤ n p.label by omega)]
    rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] in
variable {M} in
/-- **The queries of the rounds program are those of the verifier's nodes**, in order. -/
theorem trace_roundsProg_eq_map (x : X) (π : M.NIProof) (h : Query k kN kS L → Out k e) :
    (M.roundsProg x π).trace h = (sealNodes Mg n).map (M.nodeQuery h x π) := by
  rw [trace_roundsProg, sealNodes, List.map_flatMap]
  congr 1
  funext o
  cases o with
  | leaf p => exact trace_chainProg_eq_map x π h p _ le_rfl
  | sink s => rfl

omit [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] in
/-- **The verifier's nodes** are the chain inputs and stream points of the rounds of the leaves
and the final inputs. -/
theorem mem_sealNodes {nd : SealNode Mg} :
    nd ∈ sealNodes Mg n ↔ (∃ p r, r < n p.label ∧ (nd = .input p r ∨ nd = .point p r)) ∨
      ∃ s, nd = .final s := by
  simp only [sealNodes, List.mem_flatMap]
  constructor
  · rintro ⟨o, -, ho⟩
    cases o with
    | leaf p =>
      simp only [obsNodes, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.mem_nil_iff, or_false] at ho
      obtain ⟨r, hr, hnd⟩ := ho
      exact Or.inl ⟨p, r, hr, hnd⟩
    | sink s =>
      simp only [obsNodes, List.mem_singleton] at ho
      exact Or.inr ⟨s, ho⟩
  · rintro (⟨p, r, hr, hnd⟩ | ⟨s, rfl⟩)
    · refine ⟨.leaf p, mem_obsOrder _, ?_⟩
      simp only [obsNodes, List.mem_flatMap, List.mem_range, List.mem_cons,
        List.mem_nil_iff, or_false]
      exact ⟨r, hr, hnd⟩
    · exact ⟨.sink s, mem_obsOrder _, List.mem_singleton_self _⟩

omit [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **A node with a path to the seal is a verifier node.** -/
theorem SealPath.mem_sealNodes {z : t.Leaf} (hz : 0 < n z.label) {m : ℕ} {nd : SealNode Mg}
    (hp : SealPath Mg P z m nd) : nd ∈ sealNodes Mg n := by
  rw [_root_.GordieHowe.SPBCS.mem_sealNodes]
  cases hp with
  | atSeal => exact Or.inl ⟨z, 0, hz, Or.inl rfl⟩
  | step he _ =>
    cases he with
    | point_input hc _ _ => exact Or.inl ⟨_, _, hc.1, Or.inr rfl⟩
    | point_leaf hc _ _ => exact Or.inl ⟨_, _, hc.1, Or.inr rfl⟩
    | point_sink hc _ => exact Or.inl ⟨_, _, hc.1, Or.inr rfl⟩
    | input_point hc => exact Or.inl ⟨_, _, hc.1, Or.inl rfl⟩
    | final_leaf _ _ => exact Or.inr ⟨_, rfl⟩
    | final_sink _ => exact Or.inr ⟨_, rfl⟩

omit [∀ j i, Nonempty ((P j).Challenge i)] in
variable {M} in
/-- **Distinct verifier nodes make distinct queries** when the rounds program's answers have
distinct digests: chain inputs differ in their position, final inputs in their site, and two
stream points share a query only if their chain inputs share a digest. -/
theorem nodeQuery_injOn {x : X} {π : M.NIProof} {h : Query k kN kS L → Out k e}
    (hinj : ∀ q₁ ∈ (M.roundsProg x π).trace h, ∀ q₂ ∈ (M.roundsProg x π).trace h,
      (h q₁).digest = (h q₂).digest → q₁ = q₂)
    {a b : SealNode Mg} (ha : a ∈ sealNodes Mg n) (hb : b ∈ sealNodes Mg n)
    (he : M.nodeQuery h x π a = M.nodeQuery h x π b) : a = b := by
  have hfin : ∀ s, M.keyPos (M.nodeQuery h x π (.final s)) = none := fun s => by
    have hd := M.senc.decode_encode _ (wf_finalContent_chains (M := M) (h := h)
      (ss := M.ssOf x π) (wr := π.writes) s)
    show M.keyPos (Query.transcript _) = none
    simp only [keyPos]
    rw [hd]
    rfl
  have hfinal : ∀ s s', M.nodeQuery h x π (.final s) = M.nodeQuery h x π (.final s') → s = s' :=
    fun s s' hss => by
      have hc := M.senc.encode_injective (wf_finalContent_chains (M := M) (h := h)
        (ss := M.ssOf x π) (wr := π.writes) s) (wf_finalContent_chains (M := M) (h := h)
        (ss := M.ssOf x π) (wr := π.writes) s') (Query.transcript.inj hss)
      have ho := congrArg Content.obs hc
      simp only [finalContent, Content.obs_final] at ho
      exact Merges.Obs.sink.inj ho
  have hin : ∀ {p r}, r < n p.label →
      M.keyPos (M.nodeQuery h x π (.input p r)) = some (p, r) := fun hr => by
    rw [nodeQuery_input hr.le]; exact keyPos_slotInput hr
  have hinput : ∀ {p r q r'} (hr : r < n p.label) (hr' : r' < n q.label),
      M.slotInput x π h p r hr.le = M.slotInput x π h q r' hr'.le →
        SealNode.input (Mg := Mg) p r = .input q r' := fun hr hr' hpq => by
    have h1 := keyPos_slotInput (M := M) (x := x) (π := π) (h := h) hr
    rw [hpq, keyPos_slotInput hr', Option.some_inj, Prod.mk.injEq] at h1
    rw [h1.1, h1.2]
  rcases mem_sealNodes.1 ha with ⟨p, r, hr, rfl | rfl⟩ | ⟨s, rfl⟩ <;>
    rcases mem_sealNodes.1 hb with ⟨q, r', hr', rfl | rfl⟩ | ⟨s', rfl⟩
  · have := (hin hr).symm.trans ((congrArg M.keyPos he).trans (hin hr'))
    rw [Option.some_inj, Prod.mk.injEq] at this
    rw [this.1, this.2]
  · rw [nodeQuery_input hr.le, nodeQuery_point hr'.le] at he
    simp [slotInput, slotPoint] at he
  · have := (hin hr).symm.trans ((congrArg M.keyPos he).trans (hfin s'))
    simp at this
  · rw [nodeQuery_input hr'.le, nodeQuery_point hr.le] at he
    simp [slotInput, slotPoint] at he
  · rw [nodeQuery_point hr.le, nodeQuery_point hr'.le] at he
    have hd := (Query.xof.inj he).1
    have hm := fun {p r} (hr : r < n p.label) => (M.mem_roundsProg_input x π h p r hr).1
    have hpq := hinj _ (hm hr) _ (hm hr') hd
    have := hinput hr hr' hpq
    simp only [SealNode.input.injEq] at this
    rw [this.1, this.2]
  · rw [nodeQuery_point hr.le] at he
    simp [nodeQuery, slotPoint] at he
  · have := (hin hr').symm.trans ((congrArg M.keyPos he).symm.trans (hfin s))
    simp at this
  · rw [nodeQuery_point hr'.le] at he
    simp [nodeQuery, slotPoint] at he
  · rw [hfinal s s' he]

end NodeOrder

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The log of a list without a digest collision**: its answers have distinct digests. -/
theorem logOf_notMem_digestCollision {h : Query k kN kS L → Out k e} {l : List (Query k kN kS L)}
    (hinj : ∀ q₁ ∈ l, ∀ q₂ ∈ l, (h q₁).digest = (h q₂).digest → q₁ = q₂) :
    ROM.logOf h l ∉ digestCollision := by
  rintro ⟨a, ha, b, hb, hne, heq⟩
  rw [ROM.mem_logOf] at ha hb
  rw [ROM.lookup_logOf_of_mem ha, ROM.lookup_logOf_of_mem hb, Option.map_some, Option.map_some,
    Option.some_inj] at heq
  exact hne (hinj a ha b hb heq)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The answers of a log without a digest collision have distinct digests.** -/
theorem digest_injOn_of_logOf {h : Query k kN kS L → Out k e} {l : List (Query k kN kS L)}
    (hl : ROM.logOf h l ∉ digestCollision) :
    ∀ q₁ ∈ l, ∀ q₂ ∈ l, (h q₁).digest = (h q₂).digest → q₁ = q₂ :=
  fun _ h₁ _ h₂ hd => eq_of_lookup_digest_eq hl (ROM.lookup_logOf_of_mem h₁)
    (ROM.lookup_logOf_of_mem h₂) hd

/-- **A stream point of a challenge round of an accepted sealed proof is unrecorded by the
adversary, with no digest collision in the run,** with probability at most `kq/2^(8k)`: one
digest guess per verifier step. By `sealTarget_or_unrecorded` at the adversary's log, some
verifier node with a path to the seal is outside the log and the digest of its answer is its
target, which the log and the seal fix. Without a digest collision, the verifier's nodes make
distinct queries (`nodeQuery_injOn`), so that node's query is fresh at its own step, whose node
is fixed by the step's index (`trace_roundsProg_eq_map`); its fresh answer hits the one target
with probability at most `1/2^(8k)`. The union is over the verifier's `kq` steps. -/
theorem prob_sealed_unrecorded_le {z : t.Leaf} (hz : SealLeaf Mg P z) (Qs : ∀ x, M.IOPQueries V x)
    (pad : Query k kN kS L) {kq : ℕ} (hkq : M.QueriesAtMost Qs kq) {tq : ℕ}
    (𝒜 : ROM.Alg (Query k kN kS L) (Out k e) (Claim X M.SealedProof) tq) :
    Pr[h ← (Query k kN kS L → Out k e) :
        M.AcceptsSealed z h (𝒜.output h).stmt (𝒜.output h).proof (Qs (𝒜.output h).stmt) ∧
        (∃ c : ChIdx P t, M.slotPoint (𝒜.output h).stmt (𝒜.output h).proof.proof h c.leaf
          c.idx.1.1 c.idx.1.2.le ∉ 𝒜.log h tq) ∧
        (𝒜.append (M.expansionSealed Qs pad) kq).log h (tq + kq) ∉ digestCollision] ≤
      (kq : ℝ≥0∞) / 2 ^ (8 * k) := by
  classical
  let Xp := M.expansionSealed Qs pad
  let 𝒜' := 𝒜.append Xp kq
  let Q : (Query k kN kS L → Out k e) → List (Query k kN kS L) := fun h =>
    M.queries (𝒜.output h).stmt (𝒜.output h).proof.proof h (Qs (𝒜.output h).stmt)
  let Ts : ℕ → (Query k kN kS L → Out k e) → Finset (Digest k) := fun i h =>
    (((sealNodes Mg n)[i]?).bind
      (M.sealTarget z (𝒜.log h tq) (𝒜.output h).proof.sealDigest)).toFinset
  have hqs : ∀ h i, 𝒜'.queries h (tq + i) =
      𝒜.queries h tq ++ (List.range i).map fun j => ((Q h)[j]?).getD pad := fun h i =>
    M.queries_appendSealed 𝒜 h i
  have hqa : ∀ h i, 𝒜'.queryAt h (tq + i) = ((Q h)[i]?).getD pad := fun h i =>
    M.queryAt_appendSealed 𝒜 h i
  -- the event lies in the union over the verifier's steps of a fresh answer hitting its target
  have hsub : ∀ h, M.AcceptsSealed z h (𝒜.output h).stmt (𝒜.output h).proof
        (Qs (𝒜.output h).stmt) ∧
      (∃ c : ChIdx P t, M.slotPoint (𝒜.output h).stmt (𝒜.output h).proof.proof h c.leaf
        c.idx.1.1 c.idx.1.2.le ∉ 𝒜.log h tq) ∧ 𝒜'.log h (tq + kq) ∉ digestCollision →
      ∃ i : Fin kq, 𝒜'.queryAt h (tq + i) ∉ 𝒜'.queries h (tq + i) ∧
        (h (𝒜'.queryAt h (tq + i))).digest ∈ Ts i h := by
    rintro h ⟨hv, ⟨c, hc⟩, hcol⟩
    have hfull := digest_injOn_of_logOf hcol
    have hlen : (Q h).length ≤ kq := hkq _ h _ hv.accepts
    obtain ⟨rest, hQ⟩ : ∃ rest, Q h = (sealNodes Mg n).map (M.nodeQuery h (𝒜.output h).stmt
        (𝒜.output h).proof.proof) ++ rest :=
      ⟨_, by change M.queries _ _ _ _ = _; rw [queries_eq, trace_roundsProg_eq_map]⟩
    have hQmem : ∀ q ∈ Q h, q ∈ 𝒜'.queries h (tq + kq) := by
      intro q hq
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      rw [hqs]
      exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 (hi.trans_le hlen),
        by rw [List.getElem?_eq_getElem hi, Option.getD_some]⟩)
    have hadv : ∀ q ∈ 𝒜.queries h tq, q ∈ 𝒜'.queries h (tq + kq) := fun q hq => by
      rw [hqs]; exact List.mem_append_left _ hq
    have hrounds : ∀ q ∈ (M.roundsProg (𝒜.output h).stmt (𝒜.output h).proof.proof).trace h,
        q ∈ 𝒜'.queries h (tq + kq) := fun q hq =>
      hQmem q (by change q ∈ M.queries _ _ _ _; rw [queries_eq]; exact List.mem_append_left _ hq)
    have hD : 𝒜.log h tq ∉ digestCollision :=
      logOf_notMem_digestCollision fun q₁ h₁ q₂ h₂ => hfull q₁ (hadv _ h₁) q₂ (hadv _ h₂)
    have hDh : ∀ q ∈ 𝒜.log h tq, (𝒜.log h tq).lookup q = some (h q) := fun q hq =>
      ROM.lookup_logOf_of_mem (ROM.mem_logOf.1 hq)
    have hc' : M.nodeQuery h (𝒜.output h).stmt (𝒜.output h).proof.proof
        (.point c.leaf c.idx.1.1) ∉ 𝒜.log h tq := by
      rw [nodeQuery_point c.idx.1.2.le]; exact hc
    obtain ⟨m, hm⟩ := (hz.reaches c).exists_sealPath
    obtain ⟨w, ⟨_, hw⟩, hwD, hwt⟩ : ∃ w, (∃ m, SealPath Mg P z m w) ∧
        M.nodeQuery h (𝒜.output h).stmt (𝒜.output h).proof.proof w ∉ 𝒜.log h tq ∧
        M.sealTarget z (𝒜.log h tq) (𝒜.output h).proof.sealDigest w =
          some (h (M.nodeQuery h (𝒜.output h).stmt (𝒜.output h).proof.proof w)).digest := by
      rcases sealTarget_or_unrecorded hv hD hDh _ _ rfl ⟨m, hm⟩ with ht | hw
      · exact ⟨_, ⟨m, hm⟩, hc', ht⟩
      · exact hw
    have hwmem : w ∈ sealNodes Mg n := hw.mem_sealNodes hz.pos
    have hex : ∃ i, (sealNodes Mg n)[i]? = some w := List.mem_iff_getElem?.1 hwmem
    have hspec : (sealNodes Mg n)[Nat.find hex]? = some w := Nat.find_spec hex
    have hi0 : Nat.find hex < (sealNodes Mg n).length := (List.getElem?_eq_some_iff.1 hspec).1
    have hw0 : (sealNodes Mg n)[Nat.find hex] = w := (List.getElem?_eq_some_iff.1 hspec).2
    have hQi : ∀ i (hi : i < (sealNodes Mg n).length), (Q h)[i]? =
        some (M.nodeQuery h (𝒜.output h).stmt (𝒜.output h).proof.proof (sealNodes Mg n)[i]) :=
      fun i hi => by
        rw [hQ, List.getElem?_append_left (by simpa using hi), List.getElem?_map,
          List.getElem?_eq_getElem hi]
        rfl
    have hQlen : (sealNodes Mg n).length ≤ (Q h).length := by rw [hQ]; simp
    refine ⟨⟨Nat.find hex, (hi0.trans_le hQlen).trans_le hlen⟩, ?_, ?_⟩
    · rw [hqa, hQi _ hi0, Option.getD_some, hw0, hqs]
      intro hm'
      rcases List.mem_append.1 hm' with hm' | hm'
      · exact hwD (by change _ ∈ ROM.logOf h _; rw [ROM.mem_logOf]; exact hm')
      · obtain ⟨j, hj, hje⟩ := List.mem_map.1 hm'
        have hj' : j < Nat.find hex := List.mem_range.1 hj
        have hjl : j < (sealNodes Mg n).length := hj'.trans hi0
        rw [hQi j hjl, Option.getD_some] at hje
        refine Nat.find_min hex hj' ?_
        rw [List.getElem?_eq_getElem hjl, nodeQuery_injOn
          (fun q₁ h₁ q₂ h₂ => hfull q₁ (hrounds _ h₁) q₂ (hrounds _ h₂)) (List.getElem_mem _)
          hwmem hje]
    · rw [hqa, hQi _ hi0, Option.getD_some, hw0]
      simp only [Ts, hspec, Option.bind_some, hwt, Option.mem_toFinset,
        Option.mem_def]
  refine (QROM.probUniform_mono fun h hh => hsub h hh).trans
    (((probUniform_exists_le _).trans (Finset.sum_le_sum (g := fun _ =>
      (1 : ℝ≥0∞) / 2 ^ (8 * k)) fun i _ => ?_)).trans_eq (by simp [div_eq_mul_inv]))
  refine 𝒜'.prob_fresh_le (tq + i) (fun h y => y.digest ∈ Ts i h) ?_ ?_
  · -- the target reads the oracle only at the adversary's queries
    intro h y hq
    have hv : 𝒜'.queryAt h (tq + i) ∉ 𝒜.queries h tq := fun hm =>
      hq (by rw [hqs]; exact List.mem_append_left _ hm)
    have hqu := ROM.Alg.queries_update (𝒜 := 𝒜) (h := h) y hv
    have hout : 𝒜.output (Function.update h (𝒜'.queryAt h (tq + i)) y) = 𝒜.output h := by
      unfold ROM.Alg.output
      rw [hqu]
      congr 1
      exact List.map_congr_left fun a ha =>
        Function.update_of_ne (fun e => hv (by rw [← e]; exact ha)) _ _
    have hlog : 𝒜.log (Function.update h (𝒜'.queryAt h (tq + i)) y) tq = 𝒜.log h tq := by
      unfold ROM.Alg.log
      rw [hqu, ROM.logOf_update hv]
    funext y'
    simp only [Ts, hout, hlog]
  · -- a uniform digest hits the one target with probability at most `1/2^(8k)`
    intro h _
    rw [Out.probUniform_digest_mem]
    gcongr
    exact_mod_cast Finset.card_le_one.2 fun a ha b hb => by
      rw [Option.mem_toFinset, Option.mem_def] at ha hb
      exact Option.some_inj.1 (ha.symm.trans hb)

end Unrecorded

/-! ### The sealed knowledge bound -/

/-- **The weights `c j / 2^(8k)` of the steps `j < N` sum to `c C(N, 2) / 2^(8k)`.** -/
private theorem sum_mul_div_eq_choose (c N k : ℕ) :
    ∑ j : Fin N, ((c * j : ℕ) : ℝ≥0∞) / 2 ^ (8 * k) =
      ((c * N.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k) := by
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Nat.cast_sum, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun j => j) N, Finset.sum_range_id, Nat.choose_two_right]

section Knowledge

variable [∀ j i, Nonempty ((P j).Challenge i)] {Wit : Type} (M : SPBCS Mg P X k kN kS L e)
  {V : X → FullTr P t → Bool} (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit)
  (St : CausalStateFn P t X) {ε : ChIdx P t → ℝ≥0}

/-- **The log hits the padding `pad`**: `pad` is the stream point, at some salt, of a recorded
`transcript` answer, so a fresh answer at `pad` can complete a challenge. A Merkle-node padding
never hits (`not_padHit_node`). -/
def PadHit (pad : Query k kN kS L) (D : ODB k kN kS L e) : Prop :=
  ∃ (b : Bytes L) (σ : FiatShamirSalt kS) (a : Out k e),
    D.lookup (.transcript b) = some a ∧ pad = .xof a.digest σ

/-- **A larger log hits the padding the log hits.** -/
theorem PadHit.mono {pad : Query k kN kS L} {D D' : ODB k kN kS L e} (hP : PadHit pad D)
    (hD : ∀ q a, D.lookup q = some a → D'.lookup q = some a) : PadHit pad D' := by
  obtain ⟨b, σ, a, ha, he⟩ := hP
  exact ⟨b, σ, a, hD _ _ ha, he⟩

/-- **A Merkle-node padding never hits.** -/
theorem not_padHit_node (D : ODB k kN kS L e) : ¬ PadHit (.node 0 0) D := by
  rintro ⟨b, σ, a, -, he⟩
  cases he

/-- **The guard of the sealed union bound** at step `j` of the algorithm followed by the sealed
verifier, read from the answers `ans` before the step: the step is the verifier's, its query is not
the padding `pad`, the queries before it have distinct digests, and its query is the stream point,
at the claim's salt, of an earlier verifier chain input of a challenge round. -/
def sealGuard (Qs : ∀ x, M.IOPQueries V x) (pad : Query k kN kS L) (kq : ℕ) {tq : ℕ}
    (𝒜 : ROM.Alg (Query k kN kS L) (Out k e) (Claim X M.SealedProof) tq) (j : ℕ)
    (ans : List (Out k e)) : Prop :=
  tq ≤ j ∧ (𝒜.append (M.expansionSealed Qs pad) kq).next ans ≠ pad ∧
    (∀ i₁ < j, ∀ i₂ < j, ∀ a₁ a₂, ans[i₁]? = some a₁ → ans[i₂]? = some a₂ →
      a₁.digest = a₂.digest → (𝒜.append (M.expansionSealed Qs pad) kq).next (ans.take i₁) =
        (𝒜.append (M.expansionSealed Qs pad) kq).next (ans.take i₂)) ∧
    ∃ i' < j, tq ≤ i' ∧ ∃ b p r a, (𝒜.append (M.expansionSealed Qs pad) kq).next (ans.take i') =
      .transcript b ∧ M.keyPos (.transcript b) = some (p, r) ∧ IsChallengeRound P p r ∧
      ans[i']? = some a ∧ (𝒜.append (M.expansionSealed Qs pad) kq).next ans =
        .xof a.digest (𝒜.out (ans.take tq)).proof.proof.salt

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The guard at the answers of a run**: the step is the verifier's, its query is not the padding,
the queries before it have distinct digests, and its query is the stream point of an earlier
verifier chain input of a challenge round. -/
theorem sealGuard_iff (Qs : ∀ x, M.IOPQueries V x) (pad : Query k kN kS L) (kq : ℕ) {tq : ℕ}
    (𝒜 : ROM.Alg (Query k kN kS L) (Out k e) (Claim X M.SealedProof) tq)
    (h : Query k kN kS L → Out k e) (j : ℕ) :
    M.sealGuard Qs pad kq 𝒜 j (((𝒜.append (M.expansionSealed Qs pad) kq).queries h j).map h) ↔
      tq ≤ j ∧ (𝒜.append (M.expansionSealed Qs pad) kq).queryAt h j ≠ pad ∧
      (∀ i₁ < j, ∀ i₂ < j, (h ((𝒜.append (M.expansionSealed Qs pad) kq).queryAt h i₁)).digest =
        (h ((𝒜.append (M.expansionSealed Qs pad) kq).queryAt h i₂)).digest →
        (𝒜.append (M.expansionSealed Qs pad) kq).queryAt h i₁ =
          (𝒜.append (M.expansionSealed Qs pad) kq).queryAt h i₂) ∧
      ∃ i' < j, tq ≤ i' ∧ ∃ b p r,
        (𝒜.append (M.expansionSealed Qs pad) kq).queryAt h i' = .transcript b ∧
        M.keyPos (.transcript b) = some (p, r) ∧ IsChallengeRound P p r ∧
        (𝒜.append (M.expansionSealed Qs pad) kq).queryAt h j =
          .xof (h ((𝒜.append (M.expansionSealed Qs pad) kq).queryAt h i')).digest
            (𝒜.output h).proof.proof.salt := by
  set 𝒜' := 𝒜.append (M.expansionSealed Qs pad) kq
  have hnext : ∀ i ≤ j, 𝒜'.next ((((𝒜'.queries h j).map h)).take i) = 𝒜'.queryAt h i :=
    fun i hi => by rw [𝒜'.take_map_queries h hi]; rfl
  have hget : ∀ i < j, (((𝒜'.queries h j).map h))[i]? = some (h (𝒜'.queryAt h i)) :=
    fun i hi => 𝒜'.getElem?_map_queries h hi
  constructor
  · rintro ⟨hj, hp, hcol, i', hi', htq, b, p, r, a, hb, hk, hc, ha, hx⟩
    refine ⟨hj, hp, fun i₁ h₁ i₂ h₂ hd => ?_, i', hi', htq, b, p, r, (hnext i' hi'.le) ▸ hb, hk,
      hc, ?_⟩
    · have := hcol i₁ h₁ i₂ h₂ _ _ (hget i₁ h₁) (hget i₂ h₂) hd
      rwa [hnext i₁ h₁.le, hnext i₂ h₂.le] at this
    · rw [hget i' hi', Option.some_inj] at ha
      subst ha
      have hout : 𝒜.out ((((𝒜'.queries h j).map h)).take tq) = 𝒜.output h := by
        rw [𝒜'.take_map_queries h hj, 𝒜.queries_append_of_le _ kq h le_rfl]
        rfl
      rw [hout] at hx
      exact hx
  · rintro ⟨hj, hp, hcol, i', hi', htq, b, p, r, hb, hk, hc, hx⟩
    refine ⟨hj, hp, fun i₁ h₁ i₂ h₂ a₁ a₂ ha₁ ha₂ hd => ?_, i', hi', htq, b, p, r, _, ?_, hk, hc,
      hget i' hi', ?_⟩
    · rw [hget i₁ h₁, Option.some_inj] at ha₁
      rw [hget i₂ h₂, Option.some_inj] at ha₂
      rw [hnext i₁ h₁.le, hnext i₂ h₂.le]
      exact hcol i₁ h₁ i₂ h₂ (by rw [ha₁, ha₂]; exact hd)
    · rw [hnext i' hi'.le]; exact hb
    · have hout : 𝒜.out ((((𝒜'.queries h j).map h)).take tq) = 𝒜.output h := by
        rw [𝒜'.take_map_queries h hj, 𝒜.queries_append_of_le _ kq h le_rfl]
        rfl
      rw [hout]
      exact hx

/-- **The log of the algorithm followed by the sealed verifier lies in `bad` without a digest
collision while no fresh guarded step is made** with probability at most
`t κ + max 2 T C(t + kq, 2)/2^(8k)` plus the probability that the final log holds a `transcript`
answer whose stream point is the padding (`PadHit`): step `j` is charged the collision bound of its
class at the at most `j` entries before it (`flip_bad_le_slot_of_size_le`), each of the
algorithm's steps the largest round error, and a verifier step nothing more: an unguarded fresh
stream point of the verifier follows a chain input of a prover round (`inputsBefore_queries`,
`prob_nextBad_recorded_le` at `slotError` `0`), a fresh padding step is no stream point of a
recorded `transcript` answer unless the log hits the padding, which is charged `1` at the one fresh
padding step (`sum_freshPad_le`), and every other fresh verifier query is no stream point
(`prob_nextBad_eq_zero`). A step from a log with a digest collision keeps it, so it never enters
the event. The weights are averaged over the oracle (`prob_log_mem_unguarded_le_avg`). -/
theorem prob_log_sealed_bad_le (Qs : ∀ x, M.IOPQueries V x) (pad : Query k kN kS L)
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) {tq kq : ℕ}
    (𝒜 : ROM.Alg (Query k kN kS L) (Out k e) (Claim X M.SealedProof) tq) :
    Pr[h ← (Query k kN kS L → Out k e) :
        (𝒜.append (M.expansionSealed Qs pad) kq).log h (tq + kq) ∈
          M.bad rel E St ∩ digestCollisionᶜ ∧
        ∀ j < tq + kq, (𝒜.append (M.expansionSealed Qs pad) kq).queryAt h j ∉
          (𝒜.append (M.expansionSealed Qs pad) kq).queries h j →
          ¬ M.sealGuard Qs pad kq 𝒜 j
            (((𝒜.append (M.expansionSealed Qs pad) kq).queries h j).map h)] ≤
      tq * (maxError ε : ℝ≥0∞) +
        ((max 2 (Fintype.card M.TreeSig) * (tq + kq).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k) +
        Pr[h ← (Query k kN kS L → Out k e) :
          PadHit pad ((𝒜.append (M.expansionSealed Qs pad) kq).log h (tq + kq))] := by
  classical
  have h0 : (∅ : ODB k kN kS L e) ∉ M.bad rel E St ∩ digestCollisionᶜ := fun h =>
    M.empty_notMem_bad rel E St h.1
  let 𝒜' := 𝒜.append (M.expansionSealed Qs pad) kq
  let T := tq + kq
  let κ : ℝ≥0∞ := (maxError ε : ℝ≥0∞)
  let Q : (Query k kN kS L → Out k e) → List (Query k kN kS L) := fun h =>
    M.queries (𝒜.output h).stmt (𝒜.output h).proof.proof h (Qs (𝒜.output h).stmt)
  let w₀ : ℕ → ℝ≥0∞ := fun j => M.slotCollisionBound j + if j < tq then κ else 0
  let w : ℕ → (Query k kN kS L → Out k e) → ℝ≥0∞ := fun j h =>
    w₀ j + if 𝒜'.queryAt h j = pad ∧ 𝒜'.queryAt h j ∉ 𝒜'.queries h j ∧
      PadHit pad (𝒜'.log h j) then 1 else 0
  have hqs : ∀ h i, 𝒜'.queries h (tq + i) =
      𝒜.queries h tq ++ (List.range i).map fun j => ((Q h)[j]?).getD pad := fun h i =>
    M.queries_appendSealed 𝒜 h i
  have hqa : ∀ h i, 𝒜'.queryAt h (tq + i) = ((Q h)[i]?).getD pad := fun h i =>
    M.queryAt_appendSealed 𝒜 h i
  refine (𝒜'.prob_log_mem_unguarded_le_avg h0 (M.sealGuard Qs pad kq 𝒜) w ?_).trans ?_
  · -- the flip of each unguarded fresh step
    intro j hj h hq hG hD
    set D := 𝒜'.log h j
    have hqD : 𝒜'.queryAt h j ∉ D := by
      change _ ∉ ROM.logOf h _; rw [ROM.mem_logOf]; exact hq
    by_cases hpad : 𝒜'.queryAt h j = pad ∧ PadHit pad D
    · -- a fresh padding step whose stream point is recorded is charged `1`
      calc _ ≤ 1 := probUniform_le_one _
        _ = if 𝒜'.queryAt h j = pad ∧ 𝒜'.queryAt h j ∉ 𝒜'.queries h j ∧
              PadHit pad (𝒜'.log h j) then 1 else 0 :=
                (ite_eq_left_of_eq_true _ _ (eq_true ⟨hpad.1, hq, hpad.2⟩)).symm
        _ ≤ w j h := le_add_self
    refine le_trans ?_ (le_self_add : w₀ j ≤ w j h)
    by_cases hDc : D ∈ digestCollision
    · -- a log with a digest collision keeps it
      rw [probUniform_eq_zero fun y hy => hy.2 (extend_mem_collisionOn hDc hqD y)]
      exact zero_le
    have hDb : D ∉ M.bad rel E St := fun hb => hD ⟨hb, hDc⟩
    have hs : D.size ≤ j := 𝒜'.size_log_le h j
    by_cases hqp : 𝒜'.queryAt h j = pad
    · -- a fresh padding step that does not hit completes no challenge
      refine (flip_bad_le_slot_of_size_le hDb hDc hs hqD (β := 0) (prob_nextBad_eq_zero
        fun b σ a ha he => hpad ⟨hqp, b, σ, a, ha, by rw [← hqp]; exact he⟩).le).trans ?_
      rw [zero_add]
      exact le_self_add
    refine le_of_le_of_eq (b := (if j < tq then κ else 0) + M.slotCollisionBound j) ?_
      (add_comm _ _)
    by_cases hjt : j < tq
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hjt)]
      exact flip_bad_le_slot_of_size_le hDb hDc hs hqD (prob_nextBad_le hDc hrbr)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hjt), zero_add]
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hjt)
      have hq' := hqa h i
      refine le_of_le_of_eq (flip_bad_le_slot_of_size_le hDb hDc hs hqD (β := 0) ?_) (zero_add _)
      cases hQi : (Q h)[i]? with
      | none =>
        rw [hQi, Option.getD_none] at hq'
        exact absurd hq' hqp
      | some q₀ =>
        rw [hQi, Option.getD_some] at hq'
        rw [hq']
        have hi : i < (Q h).length := (List.getElem?_eq_some_iff.1 hQi).1
        have hq₀ : (Q h)[i] = q₀ := (List.getElem?_eq_some_iff.1 hQi).2
        by_cases hx : q₀.IsXof
        · obtain ⟨a, ha, p, r, hr, rfl, hb⟩ := M.inputsBefore_queries (𝒜.output h).stmt
            (𝒜.output h).proof.proof h (Qs (𝒜.output h).stmt) i hi (hq₀ ▸ hx)
          rw [hq₀] at hb
          obtain ⟨j', hj', hja⟩ := List.getElem_of_mem ha
          rw [List.getElem_take] at hja
          have hj'i : j' < i := by simp at hj'; omega
          have hj'l : j' < (Q h).length := hj'i.trans hi
          have hqj' : 𝒜'.queryAt h (tq + j') = M.slotInput (𝒜.output h).stmt
              (𝒜.output h).proof.proof h p r hr.le := by
            rw [hqa, List.getElem?_eq_getElem hj'l, Option.getD_some, hja]
          have hmemq : ∀ i₁ < tq + i, 𝒜'.queryAt h i₁ ∈ 𝒜'.queries h (tq + i) :=
            fun i₁ h₁ => (𝒜'.queries_prefix h (Nat.succ_le_of_lt h₁)).subset (by
              rw [ROM.Alg.queries_succ]
              exact List.mem_append_right _ (List.mem_singleton_self _))
          have hrec : D.lookup (M.slotInput (𝒜.output h).stmt (𝒜.output h).proof.proof h p r
              hr.le) = some (h (M.slotInput (𝒜.output h).stmt (𝒜.output h).proof.proof h p r
                hr.le)) := by
            rw [← hqj']
            exact ROM.lookup_logOf_of_mem (hmemq _ (by omega))
          rw [hb]
          have hnb := prob_nextBad_recorded_le hDc hrbr
            (hwf := fun q _ => ⟨chainWF_chains _ q, length_chains _ q⟩)
            (hl := ComponentModel.chainWF_chainWith _ _ _ _ _ _ _)
            (hlen := by rw [ComponentModel.length_chainWith]; exact hr) hrec
            (𝒜.output h).proof.proof.salt
          rw [ComponentModel.length_chainWith] at hnb
          have hz : slotError ε p r = 0 := by
            by_contra hne
            have hc : IsChallengeRound P p r := by
              by_contra hnc
              exact hne (by unfold slotError; exact dite_eq_right_of_eq_false (eq_false hnc))
            refine hG ((M.sealGuard_iff Qs pad kq 𝒜 h (tq + i)).2 ⟨Nat.le_add_right _ _, hqp,
              fun i₁ h₁ i₂ h₂ hd => ?_, tq + j', by omega, Nat.le_add_right _ _, _, p, r, hqj',
              keyPos_slotInput hr, hc, ?_⟩)
            · exact eq_of_lookup_digest_eq hDc (ROM.lookup_logOf_of_mem (hmemq i₁ h₁))
                (ROM.lookup_logOf_of_mem (hmemq i₂ h₂)) hd
            · rw [hq', hb, hqj']
              rfl
          exact hnb.trans (by rw [hz]; simp)
        · exact (prob_nextBad_eq_zero fun _ _ _ _ he => hx ⟨_, _, he⟩).le
  · -- the weights averaged over the oracle
    have hw₀ : ∑ j : Fin T, w₀ j =
        ((max 2 (Fintype.card M.TreeSig) * T.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k) + tq * κ := by
      have hadv : ∑ j : Fin T, (if (j : ℕ) < tq then κ else 0) = tq * κ := by
        rw [Fin.sum_univ_eq_sum_range (fun j => if j < tq then κ else 0), Finset.sum_range_add]
        have h1 : ∑ x ∈ Finset.range tq, (if x < tq then κ else 0) = tq * κ := by
          rw [Finset.sum_congr rfl fun x hx =>
            ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_range.1 hx))]
          simp
        have h2 : ∑ x ∈ Finset.range kq, (if tq + x < tq then κ else 0) = 0 :=
          Finset.sum_eq_zero fun x _ => ite_eq_right_of_eq_false _ _ (eq_false (by omega))
        rw [h1, h2, add_zero]
      simp only [w₀, Finset.sum_add_distrib, slotCollisionBound]
      rw [hadv, sum_mul_div_eq_choose]
    have hpt : ∀ h, ∑ j : Fin T, w j h ≤
        (((max 2 (Fintype.card M.TreeSig) * T.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k) + tq * κ) +
          if PadHit pad (𝒜'.log h T) then 1 else 0 := fun h => by
      simp only [w, Finset.sum_add_distrib, hw₀]
      gcongr
      exact 𝒜'.sum_freshPad_le h pad (PadHit pad) fun j hj hP =>
        hP.mono fun _ _ => 𝒜'.lookup_log_of_le h hj
    calc (∑ h, ∑ j : Fin T, w j h) / Fintype.card (Query k kN kS L → Out k e)
        ≤ (∑ h, ((((max 2 (Fintype.card M.TreeSig) * T.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k) +
            tq * κ) + if PadHit pad (𝒜'.log h T) then 1 else 0)) /
              Fintype.card (Query k kN kS L → Out k e) :=
          ENNReal.div_le_div_right (Finset.sum_le_sum fun h _ => hpt h) _
      _ = _ := by
          rw [Finset.sum_add_distrib, ENNReal.add_div, QROM.sum_const_div_card, Finset.sum_boole,
            probUniform_eq_card_div, add_comm (((max 2 _ * _ : ℕ) : ℝ≥0∞) / _)]

/-- **The log of a `T`-query algorithm has a digest collision** with probability at most
`C(T, 2)/2^(8k)`: the fresh answer of step `j` hits one of the at most `j` digests before it
(`instab_digestCollision_le'`). -/
theorem prob_log_collision_le {C : Type} {T : ℕ} (𝒜' : ROM.Alg (Query k kN kS L) (Out k e) C T) :
    Pr[h ← (Query k kN kS L → Out k e) : 𝒜'.log h T ∈ digestCollision] ≤
      ((T.choose 2 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k) :=
  𝒜'.prob_log_mem_le_of_weight empty_notMem_collisionOn
    (fun j _ => ((1 * j : ℕ) : ℝ≥0∞) / 2 ^ (8 * k))
    (fun j _ h hq hD => (le_flipProb hD
      ((𝒜'.size_log_le h j).trans_lt (Nat.lt_succ_self j))
      (by change _ ∉ ROM.logOf h _; rw [ROM.mem_logOf]; exact hq)).trans
        (flipProb_compl_le_instab.trans (instab_digestCollision_le'.trans_eq
          (by rw [Nat.succ_sub_one, one_mul]))))
    (fun _ => (sum_mul_div_eq_choose 1 T k).le.trans_eq (by rw [one_mul]))

/-- **The log of a `T`-query algorithm hits an `xof` padding** with probability at most
`T/2^(8k)`: a fresh answer has the padding's digest with probability `1/2^(8k)`
(`Out.probUniform_digest_mem`). -/
theorem prob_log_padHit_le {C : Type} {T : ℕ} (𝒜' : ROM.Alg (Query k kN kS L) (Out k e) C T)
    (d : Digest k) (σ : FiatShamirSalt kS) :
    Pr[h ← (Query k kN kS L → Out k e) : PadHit (.xof d σ) (𝒜'.log h T)] ≤
      (T : ℝ≥0∞) / 2 ^ (8 * k) := by
  classical
  refine (𝒜'.prob_log_mem_le_of_weight (R := {D | PadHit (.xof d σ) D}) ?_
    (fun _ _ => (1 : ℝ≥0∞) / 2 ^ (8 * k)) ?_ (β := (T : ℝ≥0∞) / 2 ^ (8 * k)) ?_)
  · rintro ⟨b, σ', a, ha, -⟩
    simp [Finmap.lookup_empty] at ha
  · intro j _ h _ hD
    refine (QROM.probUniform_mono fun y hy => ?_).trans
      ((Out.probUniform_digest_mem {d}).le.trans_eq (by rw [Finset.card_singleton, Nat.cast_one]))
    obtain ⟨b, σ', a, ha, he⟩ := hy
    by_cases hb : (Query.transcript b : Query k kN kS L) = 𝒜'.queryAt h j
    · rw [hb, DB.lookup_extend_self, Option.some_inj] at ha
      subst ha
      rw [Finset.mem_singleton]
      exact (Query.xof.inj he).1.symm
    · rw [DB.lookup_extend_of_ne hb] at ha
      exact absurd ⟨b, σ', a, ha, he⟩ hD
  · intro _
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]

/-- **The sealed run escapes extraction**: its log lies in `bad` without a digest collision while
no fresh guarded step is made (`prob_log_sealed_bad_le`), or the sealed verifier accepts the
claim, a stream point of a challenge round is unrecorded by the algorithm and the log has no
digest collision (`prob_sealed_unrecorded_le`). -/
def SealedEscape (z : t.Leaf) (Qs : ∀ x, M.IOPQueries V x) (pad : Query k kN kS L) (kq : ℕ)
    {tq : ℕ} (𝒜 : ROM.Alg (Query k kN kS L) (Out k e) (Claim X M.SealedProof) tq)
    (h : Query k kN kS L → Out k e) : Prop :=
  ((𝒜.append (M.expansionSealed Qs pad) kq).log h (tq + kq) ∈ M.bad rel E St ∩ digestCollisionᶜ ∧
    ∀ j < tq + kq, (𝒜.append (M.expansionSealed Qs pad) kq).queryAt h j ∉
      (𝒜.append (M.expansionSealed Qs pad) kq).queries h j →
      ¬ M.sealGuard Qs pad kq 𝒜 j (((𝒜.append (M.expansionSealed Qs pad) kq).queries h j).map h)) ∨
  (M.AcceptsSealed z h (𝒜.output h).stmt (𝒜.output h).proof (Qs (𝒜.output h).stmt) ∧
    (∃ c : ChIdx P t, M.slotPoint (𝒜.output h).stmt (𝒜.output h).proof.proof h c.leaf
      c.idx.1.1 c.idx.1.2.le ∉ 𝒜.log h tq) ∧
    (𝒜.append (M.expansionSealed Qs pad) kq).log h (tq + kq) ∉ digestCollision)

/-- **An accepted sealed claim whose log has no digest collision and from which the database
extractor returns no witness escapes extraction**: a stream point of a challenge round is
unrecorded by the algorithm, or every verifier query is recorded, so the log is in `bad`
(`mem_of_verify`), and a guarded step is a challenge round's stream point, recorded by the
algorithm, so it is not fresh. -/
theorem sealedEscape_of_accepts [DecidableEq X] {z : t.Leaf} {Qs : ∀ x, M.IOPQueries V x}
    {pad : Query k kN kS L} (hrbr : CausalRBRKnowledgeSound rel V E St ε) {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {tq : ℕ}
    {𝒜 : ROM.Alg (Query k kN kS L) (Out k e) (Claim X M.SealedProof) tq}
    {h : Query k kN kS L → Out k e}
    (hv : M.AcceptsSealed z h (𝒜.output h).stmt (𝒜.output h).proof (Qs (𝒜.output h).stmt))
    (hcol : (𝒜.append (M.expansionSealed Qs pad) kq).log h (tq + kq) ∉ digestCollision)
    (hn : (𝒜.append (M.expansionSealed Qs pad) kq).log h (tq + kq) ∉
      M.extracts rel E (𝒜.output h).stmt) :
    M.SealedEscape rel E St z Qs pad kq 𝒜 h := by
  classical
  let 𝒜' := 𝒜.append (M.expansionSealed Qs pad) kq
  let Q : (Query k kN kS L → Out k e) → List (Query k kN kS L) := fun h =>
    M.queries (𝒜.output h).stmt (𝒜.output h).proof.proof h (Qs (𝒜.output h).stmt)
  have hqs : ∀ h i, 𝒜'.queries h (tq + i) =
      𝒜.queries h tq ++ (List.range i).map fun j => ((Q h)[j]?).getD pad := fun h i =>
    M.queries_appendSealed 𝒜 h i
  have hqa : ∀ h i, 𝒜'.queryAt h (tq + i) = ((Q h)[i]?).getD pad := fun h i =>
    M.queryAt_appendSealed 𝒜 h i
  by_cases hU : ∃ c : ChIdx P t, M.slotPoint (𝒜.output h).stmt (𝒜.output h).proof.proof h
      c.leaf c.idx.1.1 c.idx.1.2.le ∉ 𝒜.log h tq
  · exact Or.inr ⟨hv, hU, hcol⟩
  simp only [not_exists, not_not] at hU
  refine Or.inl ⟨⟨?_, hcol⟩, fun j hj hq hG => ?_⟩
  · -- every verifier query is recorded, so the log is in `bad`
    have hrec : RecordsQueries (𝒜'.log h (tq + kq)) h (𝒜.output h).stmt
        (𝒜.output h).proof.proof (Qs (𝒜.output h).stmt) := fun q hq => by
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
      have hik : i < kq := hi.trans_le (hkq _ h _ hv.accepts)
      refine ROM.lookup_logOf_of_mem ?_
      rw [hqs]
      exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hik,
        by rw [List.getElem?_eq_getElem hi, Option.getD_some]⟩)
    rcases M.mem_of_verify rel E St hrbr hv.accepts hrec with hc | he | hb
    · exact absurd hc hcol
    · exact absurd he hn
    · exact hb
  · -- a guarded step is a challenge round's stream point, recorded by the adversary
    obtain ⟨hj', hp', hcol', i', hi', htq, b, p, r, hb, hk, hc, hx⟩ :=
      (M.sealGuard_iff Qs pad kq 𝒜 h j).1 hG
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj'
    have hq' := hqa h i
    cases hQi : (Q h)[i]? with
    | none =>
      rw [hQi, Option.getD_none] at hq'
      exact absurd hq' hp'
    | some q₀ =>
      rw [hQi, Option.getD_some] at hq'
      have hi : i < (Q h).length := (List.getElem?_eq_some_iff.1 hQi).1
      have hq₀ : (Q h)[i] = q₀ := (List.getElem?_eq_some_iff.1 hQi).2
      have hxof : q₀.IsXof := ⟨_, _, hq' ▸ hx⟩
      obtain ⟨a, ha, p', r', hr', rfl, hb'⟩ := M.inputsBefore_queries (𝒜.output h).stmt
        (𝒜.output h).proof.proof h (Qs (𝒜.output h).stmt) i hi (hq₀ ▸ hxof)
      rw [hq₀] at hb'
      obtain ⟨j', hj'l, hja⟩ := List.getElem_of_mem ha
      rw [List.getElem_take] at hja
      have hj'i : j' < i := by simp at hj'l; omega
      have hqj' : 𝒜'.queryAt h (tq + j') = M.slotInput (𝒜.output h).stmt
          (𝒜.output h).proof.proof h p' r' hr'.le := by
        rw [hqa, List.getElem?_eq_getElem (hj'i.trans hi), Option.getD_some, hja]
      have hdig : (h (𝒜'.queryAt h (tq + j'))).digest = (h (𝒜'.queryAt h i')).digest := by
        rw [hq', hb'] at hx
        unfold slotPoint at hx
        rw [hqj']
        exact (Query.xof.inj hx).1
      have heq := hcol' _ (by omega) _ hi' hdig
      rw [hqj', hb] at heq
      have hkp := keyPos_slotInput (M := M) (x := (𝒜.output h).stmt)
        (π := (𝒜.output h).proof.proof) (h := h) hr'
      rw [heq, hk, Option.some_inj, Prod.mk.injEq] at hkp
      obtain ⟨rfl, rfl⟩ := hkp
      have hmem := hU ⟨p, ⟨⟨r, hc.1⟩, hc.2⟩⟩
      refine hq ?_
      rw [hq', hb', hqs]
      refine List.mem_append_left _ ?_
      change _ ∈ ROM.logOf h _ at hmem
      rw [ROM.mem_logOf] at hmem
      exact hmem

/-- **The sealed run escapes extraction** with probability at most
`t κ + max 2 T C(t + kq, 2)/2^(8k) + kq/2^(8k)` plus the probability that the log hits the
padding (`prob_log_sealed_bad_le`, `prob_sealed_unrecorded_le`). -/
theorem prob_sealedEscape_le {z : t.Leaf} (hz : SealLeaf Mg P z) (Qs : ∀ x, M.IOPQueries V x)
    (pad : Query k kN kS L) (hrbr : CausalRBRKnowledgeSound rel V E St ε) {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {tq : ℕ}
    (𝒜 : ROM.Alg (Query k kN kS L) (Out k e) (Claim X M.SealedProof) tq) :
    Pr[h ← (Query k kN kS L → Out k e) : M.SealedEscape rel E St z Qs pad kq 𝒜 h] ≤
      tq * (maxError ε : ℝ≥0∞) +
        ((max 2 (Fintype.card M.TreeSig) * (tq + kq).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k) +
        Pr[h ← (Query k kN kS L → Out k e) :
          PadHit pad ((𝒜.append (M.expansionSealed Qs pad) kq).log h (tq + kq))] +
        (kq : ℝ≥0∞) / 2 ^ (8 * k) :=
  (probUniform_or_le _ _).trans (add_le_add (M.prob_log_sealed_bad_le rel E St Qs pad hrbr 𝒜)
    (M.prob_sealed_unrecorded_le hz Qs pad hkq 𝒜))

/-- **Knowledge soundness of the sealed spBCS argument in the ROM, joint form**: the probability
that the sealed verifier accepts the claim of `𝒜` and the database extractor at `E` returns no
witness from the log of `𝒜` followed by the verifier's `kq` queries, padded with a Merkle-node
query, is at most `knowledgeErrorROMSealed k t kq T κ`,
`t κ + (max 2 T + 1) C(t + kq, 2)/2^(8k) + kq/2^(8k)`. The run has a digest collision
(`prob_log_collision_le`) or escapes extraction (`sealedEscape_of_accepts`,
`prob_sealedEscape_le`), and a Merkle-node padding never hits (`not_padHit_node`). -/
theorem knowledge_of_causalRBR_rom_joint_sealed [DecidableEq X] {z : t.Leaf}
    (hz : SealLeaf Mg P z) (Qs : ∀ x, M.IOPQueries V x)
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) {κ : ℝ≥0} (hκ : ∀ c, ε c ≤ κ) {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {tq : ℕ}
    (𝒜 : ROM.Alg (Query k kN kS L) (Out k e) (Claim X M.SealedProof) tq) :
    Pr[h ← (Query k kN kS L → Out k e) :
        M.AcceptsSealed z h (𝒜.output h).stmt (𝒜.output h).proof (Qs (𝒜.output h).stmt) ∧
        (𝒜.append (M.expansionSealed Qs (.node 0 0)) kq).log h (tq + kq) ∉
          M.extracts rel E (𝒜.output h).stmt] ≤
      knowledgeErrorROMSealed k tq kq (Fintype.card M.TreeSig) κ := by
  classical
  have hpad : Pr[h ← (Query k kN kS L → Out k e) : PadHit (.node 0 0)
      ((𝒜.append (M.expansionSealed Qs (.node 0 0)) kq).log h (tq + kq))] = 0 :=
    probUniform_eq_zero fun _ hh => not_padHit_node _ hh
  calc _ ≤ Pr[h ← (Query k kN kS L → Out k e) :
          (𝒜.append (M.expansionSealed Qs (.node 0 0)) kq).log h (tq + kq) ∈ digestCollision ∨
            M.SealedEscape rel E St z Qs (.node 0 0) kq 𝒜 h] :=
        QROM.probUniform_mono fun h ⟨hv, hn⟩ => by
          by_cases hcol : (𝒜.append (M.expansionSealed Qs (.node 0 0)) kq).log h (tq + kq) ∈
            digestCollision
          · exact Or.inl hcol
          · exact Or.inr (M.sealedEscape_of_accepts rel E St hrbr hkq hv hcol hn)
    _ ≤ (((tq + kq).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k) +
          ((tq * (maxError ε : ℝ≥0∞) +
            ((max 2 (Fintype.card M.TreeSig) * (tq + kq).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k) +
            0) + (kq : ℝ≥0∞) / 2 ^ (8 * k)) :=
        (probUniform_or_le _ _).trans (add_le_add (prob_log_collision_le _)
          ((M.prob_sealedEscape_le rel E St hz Qs (.node 0 0) hrbr hkq 𝒜).trans_eq
            (by rw [hpad])))
    _ ≤ _ := by
        have hsplit : (((max 2 (Fintype.card M.TreeSig) + 1) * (tq + kq).choose 2 : ℕ) : ℝ≥0∞) /
            2 ^ (8 * k) =
              ((max 2 (Fintype.card M.TreeSig) * (tq + kq).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k) +
                (((tq + kq).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k) := by
          rw [ENNReal.div_add_div_same, ← Nat.cast_add, add_mul, one_mul]
        rw [knowledgeErrorROMSealed, hsplit]
        have hκ' : (maxError ε : ℝ≥0∞) ≤ κ := by exact_mod_cast maxError_le_iff.2 hκ
        calc _ = tq * (maxError ε : ℝ≥0∞) +
              (((max 2 (Fintype.card M.TreeSig) * (tq + kq).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k) +
                (((tq + kq).choose 2 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k)) +
              (kq : ℝ≥0∞) / 2 ^ (8 * k) := by ring
          _ ≤ _ := by gcongr

end Knowledge

end GordieHowe.SPBCS
