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
  every challenge round reaches the seal.
* `carriedOf`: the digests a recorded query carries (the key of a stream point; the digests and
  final digests of a chain input).
* `SealReaches.recorded_or_carried`: on an accepting sealed run, a node that reaches the seal is
  recorded in a database, or some node that reaches the seal is unrecorded and the digest of its
  answer is the seal or a digest carried by a recorded query. No probability.
* `prob_sealed_unrecorded_le`: the probability that a stream point of a challenge round of an
  accepted sealed proof is not in the adversary's log.
* `expansionSealed`: the verifier's queries on a sealed claim, padded with a Merkle-node query
  (not a stream point, so a fresh padding answer costs collision terms only).
* `knowledgeErrorROMSealed`, `knowledge_of_causalRBR_rom_joint_sealed`: the sealed ROM knowledge
  bound, `t κ + (t + kq)(max 2 T + 1)(t + kq)/2^(8k) + kq ((max 2 c + nJ) t + 1)/2^(8k)`.
* `knowledge_of_causalRBR_rom_joint_typed_sealed`: the unsealed typed bound for the sealed
  verifier, through `AcceptsSealed.accepts`.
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

variable (M : SPBCS Mg P X k kN kS L e) (h : Query k kN kS L → Out k e) (x : X)
  (π : M.NIProof)

/-- **The query of the verifier at a node** on the proof `π`; a Merkle-node query of zero
digests past the rounds of a leaf. -/
def nodeQuery : SealNode Mg → Query k kN kS L
  | .input p r => if hr : r ≤ n p.label then M.slotInput x π h p r hr else .node 0 0
  | .point p r => if hr : r ≤ n p.label then M.slotPoint x π h p r hr else .node 0 0
  | .final s => .transcript (M.senc.encode (finalContent (M.ssOf x π)
      (M.chains h (M.ssOf x π) π.writes) (M.finals h (M.ssOf x π) π.writes) s))

/-- **The digests a recorded query carries**: the key of a stream point; the digests and the final
digests of a chain input. -/
def carriedOf : Query k kN kS L → Finset (Digest k)
  | .xof κ _ => {κ}
  | .transcript b => M.senc.digestsOf b ∪ M.finalDsOf (.transcript b)
  | _ => ∅

/-- **A recorded query carries at most `max 2 c + nJ` digests**, `c = digestsPerInput`. -/
theorem card_carriedOf_le (q : Query k kN kS L) :
    (M.carriedOf q).card ≤ max 2 M.senc.digestsPerInput + Mg.nJ := by
  have h2 : 2 ≤ max 2 M.senc.digestsPerInput := le_max_left _ _
  have hc : M.senc.digestsPerInput ≤ max 2 M.senc.digestsPerInput := le_max_right _ _
  cases q with
  | xof κ σ => simp only [carriedOf, Finset.card_singleton]; omega
  | transcript b =>
    simp only [carriedOf]
    refine (Finset.card_union_le _ _).trans
      (Nat.add_le_add ((M.senc.card_digestsOf_le b).trans hc) ?_)
    simp only [finalDsOf]
    cases M.senc.decode b with
    | none => simp
    | some c => exact Content.card_finalDs_le c
  | _ => simp [carriedOf]

/-! ### The edges: the digest of a node's answer is carried by its successor -/

section Edges

variable {M h x π}

/-- **A digest of the items or a final digest of a well-formed content is carried by its
input.** -/
theorem mem_carriedOf_encode {c : M.MContent} (hc : c.WF n fun j => chainWF (P j)) {d : Digest k}
    (hd : d ∈ c.itemDigests (fun j => (M.comp j).roots) ∨ d ∈ c.finalDs) :
    d ∈ M.carriedOf (.transcript (M.senc.encode c)) := by
  rcases hd with hd | hd
  · exact Finset.mem_union_left _ (M.senc.digest_mem c hc hd)
  · refine Finset.mem_union_right _ ?_
    simp only [finalDsOf, M.senc.decode_encode c hc, Option.map_some, Option.getD_some]
    exact hd

/-- **The absorbed stream digest of a challenge round is an item of every longer prefix of the
leaf's chain.** -/
theorem absorb_mem_chainWith {p : t.Leaf} {r r' : ℕ} (hc : IsChallengeRound P p r)
    (hlt : r < r') (hr' : r' ≤ n p.label) :
    Item.absorb (h (M.slotPoint x π h p r hc.1.le)).digest ∈
      (M.comp p.label).chainWith (π.writes p)
        (M.key h (M.ssOf x π) (M.chains h (M.ssOf x π) π.writes)
          (M.finals h (M.ssOf x π) π.writes) p) π.salt h r' hr' := by
  have hget := (M.comp p.label).chainWith_getElem? (π.writes p)
    (M.key h (M.ssOf x π) (M.chains h (M.ssOf x π) π.writes) (M.finals h (M.ssOf x π) π.writes)
      p) π.salt h r' hr' r hlt
  refine List.mem_of_getElem? (hget.trans ?_)
  obtain ⟨hr, hd⟩ := hc
  have hnd : ¬ (P p.label).dir ⟨r, hr⟩ = .P_to_V := by rw [hd]; exact fun e => nomatch e
  unfold ComponentModel.itemWith
  simp only [hnd, ↓reduceDIte]
  rfl

/-- **The absorbed stream digest of a challenge round is an item of the leaf's chain.** -/
theorem absorb_mem_chains {p : t.Leaf} {r : ℕ} (hc : IsChallengeRound P p r) :
    Item.absorb (h (M.slotPoint x π h p r hc.1.le)).digest ∈
      M.chains h (M.ssOf x π) π.writes p := by
  rw [chains_eq_chainWith]
  exact absorb_mem_chainWith hc hc.1 le_rfl

omit [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] in
theorem absorb_mem_chainDigests {W : Type} {dg : W → Finset (Digest k)} {l : List (Item k W)}
    {d : Digest k} (hd : Item.absorb d ∈ l) : d ∈ chainDigests dg l :=
  mem_chainDigests.2 ⟨_, hd, Finset.mem_singleton_self d⟩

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

/-- `input_point`: the digest of a chain input is the key of its stream point. -/
theorem carried_input_point {p : t.Leaf} {r : ℕ} (hc : IsChallengeRound P p r) :
    (h (M.nodeQuery h x π (.input p r))).digest ∈ M.carriedOf (M.nodeQuery h x π (.point p r)) := by
  rw [nodeQuery_input hc.1.le, nodeQuery_point hc.1.le]
  exact Finset.mem_singleton_self _

/-- `point_input`: a later chain input of the leaf holds the absorbed stream digest. -/
theorem carried_point_input {p : t.Leaf} {r r' : ℕ} (hc : IsChallengeRound P p r) (hlt : r < r')
    (hr' : r' < n p.label) :
    (h (M.nodeQuery h x π (.point p r))).digest ∈
      M.carriedOf (M.nodeQuery h x π (.input p r')) := by
  rw [nodeQuery_input hr'.le, nodeQuery_point hc.1.le]
  have hl : ((M.comp p.label).chainWith (π.writes p)
      (M.key h (M.ssOf x π) (M.chains h (M.ssOf x π) π.writes)
        (M.finals h (M.ssOf x π) π.writes) p) π.salt h _ hr'.le).length < n p.label := by
    rw [ComponentModel.length_chainWith]
    exact hr'
  refine mem_carriedOf_encode (wf_roundContent_chains (M := M) (h := h) (ss := M.ssOf x π)
    (wr := π.writes) p (ComponentModel.chainWF_chainWith _ _ _ _ _ _ _) hl) (Or.inl ?_)
  simp only [roundContent, Content.itemDigests]
  exact Finset.mem_union_right _ (absorb_mem_chainDigests (absorb_mem_chainWith hc hlt hr'.le))

/-- `point_leaf`: a chain input of an observer reading the leaf in full holds its absorbed stream
digest. -/
theorem carried_point_leaf {p q : t.Leaf} {r r' : ℕ} (hc : IsChallengeRound P p r)
    (hv : (Merges.Obs.leaf q : Mg.Obs).Visible p) (hr' : r' < n q.label) :
    (h (M.nodeQuery h x π (.point p r))).digest ∈
      M.carriedOf (M.nodeQuery h x π (.input q r')) := by
  rw [nodeQuery_input hr'.le, nodeQuery_point hc.1.le]
  have hl : ((M.comp q.label).chainWith (π.writes q)
      (M.key h (M.ssOf x π) (M.chains h (M.ssOf x π) π.writes)
        (M.finals h (M.ssOf x π) π.writes) q) π.salt h _ hr'.le).length < n q.label := by
    rw [ComponentModel.length_chainWith]
    exact hr'
  refine mem_carriedOf_encode (wf_roundContent_chains (M := M) (h := h) (ss := M.ssOf x π)
    (wr := π.writes) q (ComponentModel.chainWF_chainWith _ _ _ _ _ _ _) hl) (Or.inl ?_)
  simp only [roundContent, Content.itemDigests]
  refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, ?_⟩)
  rw [Merges.Obs.viewChains_of_visible _ _ hv]
  exact absorb_mem_chainDigests (absorb_mem_chains hc)

/-- `point_sink`: the final input of a branch reading the leaf in full holds its absorbed stream
digest. -/
theorem carried_point_sink {p : t.Leaf} {r : ℕ} {s : Mg.Site} (hc : IsChallengeRound P p r)
    (hv : (Merges.Obs.sink s : Mg.Obs).Visible p) :
    (h (M.nodeQuery h x π (.point p r))).digest ∈ M.carriedOf (M.nodeQuery h x π (.final s)) := by
  rw [nodeQuery_point hc.1.le]
  refine mem_carriedOf_encode (wf_finalContent_chains (M := M) (h := h) (ss := M.ssOf x π)
    (wr := π.writes) s)
    (Or.inl ?_)
  simp only [finalContent, Content.itemDigests]
  refine Finset.mem_biUnion.2 ⟨p, Finset.mem_univ _, ?_⟩
  rw [Merges.Obs.viewChains_of_visible _ _ hv]
  exact absorb_mem_chainDigests (absorb_mem_chains hc)

/-- `final_leaf`: a chain input of a leaf in the part of a site holds its final digest. -/
theorem carried_final_leaf {s : Mg.Site} {q : t.Leaf} {r : ℕ} (hs : Mg.part s q)
    (hr : r < n q.label) :
    (h (M.nodeQuery h x π (.final s))).digest ∈ M.carriedOf (M.nodeQuery h x π (.input q r)) := by
  rw [digest_nodeQuery_final, nodeQuery_input hr.le]
  have hl : ((M.comp q.label).chainWith (π.writes q)
      (M.key h (M.ssOf x π) (M.chains h (M.ssOf x π) π.writes)
        (M.finals h (M.ssOf x π) π.writes) q) π.salt h _ hr.le).length < n q.label := by
    rw [ComponentModel.length_chainWith]
    exact hr
  refine mem_carriedOf_encode (wf_roundContent_chains (M := M) (h := h) (ss := M.ssOf x π)
    (wr := π.writes) q (ComponentModel.chainWF_chainWith _ _ _ _ _ _ _) hl) (Or.inr ?_)
  refine Finset.mem_image.2 ⟨s, Merges.mem_hiders.2 hs, ?_⟩
  exact Merges.Obs.viewDs_of_hides _ _ hs

/-- `final_sink`: the final input of a branch hidden behind another site's branch holds its
final digest. -/
theorem carried_final_sink {s s' : Mg.Site} (hs : Mg.Hides s (.sink s')) :
    (h (M.nodeQuery h x π (.final s))).digest ∈ M.carriedOf (M.nodeQuery h x π (.final s')) := by
  rw [digest_nodeQuery_final]
  refine mem_carriedOf_encode (wf_finalContent_chains (M := M) (h := h) (ss := M.ssOf x π)
    (wr := π.writes) s')
    (Or.inr ?_)
  refine Finset.mem_image.2 ⟨s, Merges.mem_hiders.2 hs, ?_⟩
  exact Merges.Obs.viewDs_of_hides _ _ hs

end Edges

variable [∀ j i, Nonempty ((P j).Challenge i)] {V : X → FullTr P t → Bool}

variable {M h x} in
/-- **A node that reaches the seal is recorded, or the seal was guessed** (module docstring): on
an accepting sealed run, a node that reaches the seal input has its query in the database `D`,
or some node that reaches the seal input has its query outside `D` while the digest of its answer
is the seal or a digest carried by a query of `D`. A statement about one table, with no steps. -/
theorem SealReaches.recorded_or_carried {z : t.Leaf} {σ : M.SealedProof} {Q : M.IOPQueries V x}
    (hv : M.AcceptsSealed z h x σ Q) (D : ODB k kN kS L e) {nd : SealNode Mg}
    (hr : SealReaches Mg P z nd) :
    M.nodeQuery h x σ.proof nd ∈ D ∨
      ∃ nd', SealReaches Mg P z nd' ∧ M.nodeQuery h x σ.proof nd' ∉ D ∧
        (h (M.nodeQuery h x σ.proof nd')).digest ∈
          insert σ.sealDigest (D.keys.biUnion M.carriedOf) := by
  set Good : SealNode Mg → Prop := fun nd => M.nodeQuery h x σ.proof nd ∈ D ∨
    ∃ nd', SealReaches Mg P z nd' ∧ M.nodeQuery h x σ.proof nd' ∉ D ∧
      (h (M.nodeQuery h x σ.proof nd')).digest ∈
        insert σ.sealDigest (D.keys.biUnion M.carriedOf) with hGood
  have step : ∀ {u v : SealNode Mg}, SealReaches Mg P z u →
      (h (M.nodeQuery h x σ.proof u)).digest ∈ M.carriedOf (M.nodeQuery h x σ.proof v) →
      Good v → Good u := by
    intro u v hu hd hgv
    rcases hgv with hvD | hw
    · by_cases huD : M.nodeQuery h x σ.proof u ∈ D
      · exact Or.inl huD
      · exact Or.inr ⟨u, hu, huD, Finset.mem_insert_of_mem
          (Finset.mem_biUnion.2 ⟨_, Finmap.mem_keys.2 hvD, hd⟩)⟩
    · exact Or.inr hw
  change Good nd
  induction hr with
  | sealInput =>
    by_cases hm : M.nodeQuery h x σ.proof (.input z 0) ∈ D
    · exact Or.inl hm
    · refine Or.inr ⟨_, .sealInput, hm, Finset.mem_insert.2 (Or.inl ?_)⟩
      rw [nodeQuery_input (Nat.zero_le _), hv.2]
      rfl
  | point_input hc hlt hr' a ih =>
    exact step (.point_input hc hlt hr' a) (carried_point_input hc hlt hr') ih
  | point_leaf hc hvis hr' a ih =>
    exact step (.point_leaf hc hvis hr' a) (carried_point_leaf hc hvis hr') ih
  | point_sink hc hvis a ih => exact step (.point_sink hc hvis a) (carried_point_sink hc hvis) ih
  | input_point hc a ih => exact step (.input_point hc a) (carried_input_point hc) ih
  | final_leaf hs hr a ih => exact step (.final_leaf hs hr a) (carried_final_leaf hs hr) ih
  | final_sink hs a ih => exact step (.final_sink hs a) (carried_final_sink hs) ih

end Nodes

/-! ### The probability that a stream point is unrecorded -/

section Unrecorded

variable [∀ j i, Nonempty ((P j).Challenge i)] (M : SPBCS Mg P X k kN kS L e)
  {V : X → FullTr P t → Bool}

/-- **The verifier's queries on a sealed claim**, padded with a Merkle-node query of zero digests:
not a stream point, so a fresh padding answer costs collision terms only. -/
def expansionSealed (Qs : ∀ x, M.IOPQueries V x) :
    Expansion (Query k kN kS L) (Out k e) (Claim X M.SealedProof) :=
  GordieHowe.OracleProg.toExpansion (fun c => M.queryProg c.stmt c.proof.proof (Qs c.stmt))
    (.node 0 0)

/-- **The claim without its seal.** -/
def unsealClaim (c : Claim X M.SealedProof) : Claim X M.NIProof := ⟨c.stmt, c.proof.proof⟩

/-- **An algorithm with sealed claims, read without the seals.**

Running time: that of `𝒜`, the same `tq` queries, then dropping the seal digest from its claim;
no further oracle queries. This running time is argued here, not proved in Lean. -/
def unsealAlg {tq : ℕ} (𝒜 : ROM.Alg (Query k kN kS L) (Out k e) (Claim X M.SealedProof) tq) :
    ROM.Alg (Query k kN kS L) (Out k e) (Claim X M.NIProof) tq where
  next := 𝒜.next
  out ans := M.unsealClaim (𝒜.out ans)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The unsealed algorithm outputs the unsealed claim.** -/
theorem unsealAlg_output {tq : ℕ}
    (𝒜 : ROM.Alg (Query k kN kS L) (Out k e) (Claim X M.SealedProof) tq)
    (h : Query k kN kS L → Out k e) : (M.unsealAlg 𝒜).output h = M.unsealClaim (𝒜.output h) := by
  have hq : ∀ i, (M.unsealAlg 𝒜).queries h i = 𝒜.queries h i := fun i => by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [ROM.Alg.queries_succ, ROM.Alg.queries_succ, ih]
      unfold ROM.Alg.queryAt
      rw [ih]
      rfl
  change M.unsealClaim (𝒜.out (((M.unsealAlg 𝒜).queries h tq).map h)) = _
  rw [hq]
  rfl

section Append

variable {Qs : ∀ x, M.IOPQueries V x} {kq tq : ℕ}
  (𝒜 : ROM.Alg (Query k kN kS L) (Out k e) (Claim X M.SealedProof) tq)
  (h : Query k kN kS L → Out k e)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The queries of the algorithm followed by the sealed verifier**: after `tq + i` steps,
`𝒜`'s queries and the first `i` verifier queries, padded with the Merkle-node query. -/
theorem queries_appendSealed (i : ℕ) :
    (𝒜.append (M.expansionSealed Qs) kq).queries h (tq + i) = 𝒜.queries h tq ++
      (List.range i).map fun j => ((M.queries (𝒜.output h).stmt (𝒜.output h).proof.proof h
        (Qs (𝒜.output h).stmt))[j]?).getD (.node 0 0) := by
  have hrun : (M.expansionSealed Qs).run h (𝒜.output h) i =
      (List.range i).map fun j => ((M.queries (𝒜.output h).stmt (𝒜.output h).proof.proof h
        (Qs (𝒜.output h).stmt))[j]?).getD (.node 0 0) :=
    Expansion.run_eq_of_next (M.expansionSealed Qs) h (𝒜.output h)
      ((M.queryProg (𝒜.output h).stmt (𝒜.output h).proof.proof
        (Qs (𝒜.output h).stmt)).paddedTrace_eq_next h (.node 0 0)) i
  rw [← hrun]
  exact 𝒜.queries_append_add _ kq h i

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **Step `tq + i` of the algorithm followed by the sealed verifier** is verifier query `i`, or
the Merkle-node padding past the verifier's queries. -/
theorem queryAt_appendSealed (i : ℕ) :
    (𝒜.append (M.expansionSealed Qs) kq).queryAt h (tq + i) =
      ((M.queries (𝒜.output h).stmt (𝒜.output h).proof.proof h
        (Qs (𝒜.output h).stmt))[i]?).getD (.node 0 0) := by
  have h1 := M.queries_appendSealed (Qs := Qs) (kq := kq) 𝒜 h (i + 1)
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

/-- **A stream point of a challenge round of an accepted sealed proof is unrecorded by the
adversary** with probability at most `kq ((max 2 c + nJ) t + 1)/2^(8k)`: by
`SealReaches.recorded_or_carried` at the adversary's log, some verifier query outside the log
has the seal or a digest carried by the log as its digest; at the verifier's step that first
makes it, the answer is fresh and the log and the seal are fixed, so its digest hits one of at
most `(max 2 c + nJ) t + 1` digests with probability at most that over `2^(8k)`; the union is
over the verifier's `kq` steps. -/
theorem prob_sealed_unrecorded_le {z : t.Leaf} (hz : SealLeaf Mg P z) (Qs : ∀ x, M.IOPQueries V x)
    {kq : ℕ} (hkq : M.QueriesAtMost Qs kq) {tq : ℕ}
    (𝒜 : ROM.Alg (Query k kN kS L) (Out k e) (Claim X M.SealedProof) tq) :
    Pr[h ← (Query k kN kS L → Out k e) :
        M.AcceptsSealed z h (𝒜.output h).stmt (𝒜.output h).proof (Qs (𝒜.output h).stmt) ∧
        ∃ c : ChIdx P t, M.slotPoint (𝒜.output h).stmt (𝒜.output h).proof.proof h c.leaf
          c.idx.1.1 c.idx.1.2.le ∉ 𝒜.log h tq] ≤
      kq * ((((max 2 M.senc.digestsPerInput + Mg.nJ) * tq + 1 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k)) := by
  classical
  let Xp := M.expansionSealed Qs
  let 𝒜' := 𝒜.append Xp kq
  let pad : Query k kN kS L := .node 0 0
  let Q : (Query k kN kS L → Out k e) → List (Query k kN kS L) := fun h =>
    M.queries (𝒜.output h).stmt (𝒜.output h).proof.proof h (Qs (𝒜.output h).stmt)
  let Ts : (Query k kN kS L → Out k e) → Finset (Digest k) := fun h =>
    insert (𝒜.output h).proof.sealDigest ((𝒜.log h tq).keys.biUnion M.carriedOf)
  have hqs : ∀ h i, 𝒜'.queries h (tq + i) =
      𝒜.queries h tq ++ (List.range i).map fun j => ((Q h)[j]?).getD pad := fun h i =>
    M.queries_appendSealed 𝒜 h i
  have hqa : ∀ h i, 𝒜'.queryAt h (tq + i) = ((Q h)[i]?).getD pad := fun h i =>
    M.queryAt_appendSealed 𝒜 h i
  -- the event lies in the union over the verifier's steps of a fresh answer hitting `Ts`
  have hsub : ∀ h, M.AcceptsSealed z h (𝒜.output h).stmt (𝒜.output h).proof
        (Qs (𝒜.output h).stmt) ∧
      (∃ c : ChIdx P t, M.slotPoint (𝒜.output h).stmt (𝒜.output h).proof.proof h c.leaf
        c.idx.1.1 c.idx.1.2.le ∉ 𝒜.log h tq) →
      ∃ i : Fin kq, 𝒜'.queryAt h (tq + i) ∉ 𝒜'.queries h (tq + i) ∧
        (h (𝒜'.queryAt h (tq + i))).digest ∈ Ts h := by
    rintro h ⟨hv, c, hc⟩
    have hc' : M.nodeQuery h (𝒜.output h).stmt (𝒜.output h).proof.proof
        (.point c.leaf c.idx.1.1) ∉ 𝒜.log h tq := by
      rw [nodeQuery_point c.idx.1.2.le]; exact hc
    obtain ⟨nd, hnd, hu, hd⟩ := (SealReaches.recorded_or_carried hv (𝒜.log h tq)
      (hz.reaches c)).resolve_left hc'
    set u := M.nodeQuery h (𝒜.output h).stmt (𝒜.output h).proof.proof nd
    have hmem : u ∈ Q h := hnd.mem_queries hz _
    have hlen : (Q h).length ≤ kq := hkq _ h _ hv.accepts
    have hex : ∃ i, (Q h)[i]? = some u := List.mem_iff_getElem?.1 hmem
    set i0 := Nat.find hex
    have hspec : (Q h)[i0]? = some u := Nat.find_spec hex
    have hi0 : i0 < (Q h).length := (List.getElem?_eq_some_iff.1 hspec).1
    have hget : (Q h)[i0] = u := (List.getElem?_eq_some_iff.1 hspec).2
    refine ⟨⟨i0, hi0.trans_le hlen⟩, ?_, ?_⟩
    · rw [hqa, List.getElem?_eq_getElem hi0, Option.getD_some, hget, hqs]
      intro hm
      rcases List.mem_append.1 hm with hm | hm
      · exact hu (by change u ∈ ROM.logOf h _; rw [ROM.mem_logOf]; exact hm)
      · obtain ⟨j, hj, hje⟩ := List.mem_map.1 hm
        have hj' : j < i0 := List.mem_range.1 hj
        have hjl : j < (Q h).length := hj'.trans hi0
        rw [List.getElem?_eq_getElem hjl, Option.getD_some] at hje
        exact Nat.find_min hex hj' (by rw [List.getElem?_eq_getElem hjl, hje])
    · rw [hqa, List.getElem?_eq_getElem hi0, Option.getD_some, hget]
      exact hd
  refine (QROM.probUniform_mono fun h hh => hsub h hh).trans
    (((probUniform_exists_le _).trans (Finset.sum_le_sum (g := fun _ =>
      ((((max 2 M.senc.digestsPerInput + Mg.nJ) * tq + 1 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k)))
      fun i _ => ?_)).trans_eq (by simp))
  refine 𝒜'.prob_fresh_le (tq + i) (fun h y => y.digest ∈ Ts h) ?_ ?_
  · -- `Ts` reads the oracle only at the adversary's queries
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
  · -- a uniform digest hits `Ts` with probability at most its size over `2^(8k)`
    intro h _
    rw [Out.probUniform_digest_mem]
    gcongr
    refine (Finset.card_insert_le _ _).trans ?_
    have hsz : (𝒜.log h tq).keys.card ≤ tq := 𝒜.size_log_le h tq
    have := (Finset.card_biUnion_le (s := (𝒜.log h tq).keys) (t := M.carriedOf)).trans
      (Finset.sum_le_card_nsmul _ _ _ fun q _ => M.card_carriedOf_le q)
    rw [smul_eq_mul] at this
    have h2 : (Finmap.keys (𝒜.log h tq)).card * (max 2 M.senc.digestsPerInput + Mg.nJ) ≤
        (max 2 M.senc.digestsPerInput + Mg.nJ) * tq := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ hsz
    exact_mod_cast Nat.add_le_add_right (this.trans h2) 1

end Unrecorded

/-! ### The sealed knowledge bound -/

/-- **The sealed classical knowledge error** against `t`-query adversaries, with `kq` verifier
queries, `T` Merkle trees, `c` digests per input and `nJ` hidden branches per leaf: each of the
adversary's steps the largest round error `κ`, every step the collision bound of its class and one
answer collision, and the verifier's steps the guessing of a digest on the way to the seal:
`t κ + (t + kq)(max 2 T + 1)(t + kq)/2^(8k) + kq ((max 2 c + nJ) t + 1)/2^(8k)`. The guessing
term is not the tightest count: it is linear in `t`, so the other two terms dominate it, and it
keeps `digestsPerInput` in this one coefficient. -/
noncomputable def knowledgeErrorROMSealed (k t kq T c nJ : ℕ) (κ : ℝ≥0) : ℝ≥0∞ :=
  t * (κ : ℝ≥0∞) + (t + kq : ℕ) * ((((max 2 T + 1) * (t + kq) : ℕ) : ℝ≥0∞) / 2 ^ (8 * k)) +
    kq * ((((max 2 c + nJ) * t + 1 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k))

section Knowledge

variable [∀ j i, Nonempty ((P j).Challenge i)] {Wit : Type} (M : SPBCS Mg P X k kN kS L e)
  {V : X → FullTr P t → Bool} (rel : Set (X × Wit)) (E : CausalExtractor P t X Wit)
  (St : CausalStateFn P t X) {ε : ChIdx P t → ℝ≥0}

/-- **The guard of the sealed union bound** at step `j` of the algorithm followed by the sealed
verifier, read from the answers `ans` before the step: the step is the verifier's, the queries
before it have distinct digests, and its query is the stream point, at the claim's salt, of an
earlier verifier chain input of a challenge round. -/
def sealGuard (Qs : ∀ x, M.IOPQueries V x) (kq : ℕ) {tq : ℕ}
    (𝒜 : ROM.Alg (Query k kN kS L) (Out k e) (Claim X M.SealedProof) tq) (j : ℕ)
    (ans : List (Out k e)) : Prop :=
  tq ≤ j ∧
    (∀ i₁ < j, ∀ i₂ < j, ∀ a₁ a₂, ans[i₁]? = some a₁ → ans[i₂]? = some a₂ →
      a₁.digest = a₂.digest → (𝒜.append (M.expansionSealed Qs) kq).next (ans.take i₁) =
        (𝒜.append (M.expansionSealed Qs) kq).next (ans.take i₂)) ∧
    ∃ i' < j, tq ≤ i' ∧ ∃ b p r a, (𝒜.append (M.expansionSealed Qs) kq).next (ans.take i') =
      .transcript b ∧ M.keyPos (.transcript b) = some (p, r) ∧ IsChallengeRound P p r ∧
      ans[i']? = some a ∧ (𝒜.append (M.expansionSealed Qs) kq).next ans =
        .xof a.digest (𝒜.out (ans.take tq)).proof.proof.salt

omit [∀ j i, Nonempty ((P j).Challenge i)] in
/-- **The guard at the answers of a run**: the step is the verifier's, the queries before it have
distinct digests, and its query is the stream point of an earlier verifier chain input of a
challenge round. -/
theorem sealGuard_iff (Qs : ∀ x, M.IOPQueries V x) (kq : ℕ) {tq : ℕ}
    (𝒜 : ROM.Alg (Query k kN kS L) (Out k e) (Claim X M.SealedProof) tq)
    (h : Query k kN kS L → Out k e) (j : ℕ) :
    M.sealGuard Qs kq 𝒜 j (((𝒜.append (M.expansionSealed Qs) kq).queries h j).map h) ↔
      tq ≤ j ∧
      (∀ i₁ < j, ∀ i₂ < j, (h ((𝒜.append (M.expansionSealed Qs) kq).queryAt h i₁)).digest =
        (h ((𝒜.append (M.expansionSealed Qs) kq).queryAt h i₂)).digest →
        (𝒜.append (M.expansionSealed Qs) kq).queryAt h i₁ =
          (𝒜.append (M.expansionSealed Qs) kq).queryAt h i₂) ∧
      ∃ i' < j, tq ≤ i' ∧ ∃ b p r,
        (𝒜.append (M.expansionSealed Qs) kq).queryAt h i' = .transcript b ∧
        M.keyPos (.transcript b) = some (p, r) ∧ IsChallengeRound P p r ∧
        (𝒜.append (M.expansionSealed Qs) kq).queryAt h j =
          .xof (h ((𝒜.append (M.expansionSealed Qs) kq).queryAt h i')).digest
            (𝒜.output h).proof.proof.salt := by
  set 𝒜' := 𝒜.append (M.expansionSealed Qs) kq
  have hnext : ∀ i ≤ j, 𝒜'.next ((((𝒜'.queries h j).map h)).take i) = 𝒜'.queryAt h i :=
    fun i hi => by rw [𝒜'.take_map_queries h hi]; rfl
  have hget : ∀ i < j, (((𝒜'.queries h j).map h))[i]? = some (h (𝒜'.queryAt h i)) :=
    fun i hi => 𝒜'.getElem?_map_queries h hi
  constructor
  · rintro ⟨hj, hcol, i', hi', htq, b, p, r, a, hb, hk, hc, ha, hx⟩
    refine ⟨hj, fun i₁ h₁ i₂ h₂ hd => ?_, i', hi', htq, b, p, r, (hnext i' hi'.le) ▸ hb, hk, hc, ?_⟩
    · have := hcol i₁ h₁ i₂ h₂ _ _ (hget i₁ h₁) (hget i₂ h₂) hd
      rwa [hnext i₁ h₁.le, hnext i₂ h₂.le] at this
    · rw [hget i' hi', Option.some_inj] at ha
      subst ha
      have hout : 𝒜.out ((((𝒜'.queries h j).map h)).take tq) = 𝒜.output h := by
        rw [𝒜'.take_map_queries h hj, 𝒜.queries_append_of_le _ kq h le_rfl]
        rfl
      rw [hout] at hx
      exact hx
  · rintro ⟨hj, hcol, i', hi', htq, b, p, r, hb, hk, hc, hx⟩
    refine ⟨hj, fun i₁ h₁ i₂ h₂ a₁ a₂ ha₁ ha₂ hd => ?_, i', hi', htq, b, p, r, _, ?_, hk, hc,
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

/-- **The log of the algorithm followed by the sealed verifier lies in `bad ∪ P_col` while no
fresh guarded step is made** with probability at most
`t κ + (t + kq)(max 2 T + 1)(t + kq)/2^(8k)`: each step is charged the collision bound of its
class and one answer collision, each of the algorithm's steps the largest round error, and a
verifier step nothing more: an unguarded fresh stream point of the verifier follows a chain input
of a prover round (`inputsBefore_queries`, `prob_nextBad_recorded_le` at `slotError` `0`), and
every other fresh verifier query is no stream point (`prob_nextBad_eq_zero`). -/
theorem prob_log_sealed_bad_le (Qs : ∀ x, M.IOPQueries V x)
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) {tq kq : ℕ}
    (𝒜 : ROM.Alg (Query k kN kS L) (Out k e) (Claim X M.SealedProof) tq) :
    Pr[h ← (Query k kN kS L → Out k e) :
        (𝒜.append (M.expansionSealed Qs) kq).log h (tq + kq) ∈ M.bad rel E St ∪ digestCollision ∧
        ∀ j < tq + kq, (𝒜.append (M.expansionSealed Qs) kq).queryAt h j ∉
          (𝒜.append (M.expansionSealed Qs) kq).queries h j →
          ¬ M.sealGuard Qs kq 𝒜 j
            (((𝒜.append (M.expansionSealed Qs) kq).queries h j).map h)] ≤
      tq * (maxError ε : ℝ≥0∞) +
        (tq + kq : ℕ) * ((((max 2 (Fintype.card M.TreeSig) + 1) * (tq + kq) : ℕ) : ℝ≥0∞) /
          2 ^ (8 * k)) := by
  classical
  have h0 : (∅ : ODB k kN kS L e) ∉ M.bad rel E St ∪ digestCollision := fun h =>
    h.elim (M.empty_notMem_bad rel E St) empty_notMem_collisionOn
  let 𝒜' := 𝒜.append (M.expansionSealed Qs) kq
  let T := tq + kq
  let pad : Query k kN kS L := .node 0 0
  let κ : ℝ≥0∞ := (maxError ε : ℝ≥0∞)
  let Q : (Query k kN kS L → Out k e) → List (Query k kN kS L) := fun h =>
    M.queries (𝒜.output h).stmt (𝒜.output h).proof.proof h (Qs (𝒜.output h).stmt)
  let base : ℝ≥0∞ := M.slotCollisionBound T + (T : ℝ≥0∞) / 2 ^ (8 * k)
  let w : ℕ → (Query k kN kS L → Out k e) → ℝ≥0∞ := fun j _ => base + if j < tq then κ else 0
  have hqs : ∀ h i, 𝒜'.queries h (tq + i) =
      𝒜.queries h tq ++ (List.range i).map fun j => ((Q h)[j]?).getD pad := fun h i =>
    M.queries_appendSealed 𝒜 h i
  have hqa : ∀ h i, 𝒜'.queryAt h (tq + i) = ((Q h)[i]?).getD pad := fun h i =>
    M.queryAt_appendSealed 𝒜 h i
  refine (𝒜'.prob_log_mem_unguarded_le h0 (M.sealGuard Qs kq 𝒜) w ?_
    (β := T * base + tq * κ) ?_).trans ?_
  · -- the flip of each unguarded fresh step
    intro j hj h hq hG hD
    set D := 𝒜'.log h j
    have hDb : D ∉ M.bad rel E St := fun hb => hD (Or.inl hb)
    have hDc : D ∉ digestCollision := fun hc => hD (Or.inr hc)
    have hs : D.size < T := (𝒜'.size_log_le h j).trans_lt hj
    have hqD : 𝒜'.queryAt h j ∉ D := by
      change _ ∉ ROM.logOf h _; rw [ROM.mem_logOf]; exact hq
    have hcol : Pr[y ← Out k e : D.extend (𝒜'.queryAt h j) y ∈ digestCollision] ≤
        (T : ℝ≥0∞) / 2 ^ (8 * k) :=
      (le_flipProb hDc hs hqD).trans (flipProb_compl_le_instab.trans instab_digestCollision_le)
    suffices hbad : Pr[y ← Out k e : D.extend (𝒜'.queryAt h j) y ∈
        M.bad rel E St ∩ digestCollisionᶜ] ≤ (if j < tq then κ else 0) + M.slotCollisionBound T by
      calc Pr[y ← Out k e : D.extend (𝒜'.queryAt h j) y ∈ M.bad rel E St ∪ digestCollision]
          ≤ Pr[y ← Out k e : D.extend (𝒜'.queryAt h j) y ∈ M.bad rel E St ∩ digestCollisionᶜ ∨
              D.extend (𝒜'.queryAt h j) y ∈ digestCollision] :=
            QROM.probUniform_mono fun y hy => by
              by_cases hc : D.extend (𝒜'.queryAt h j) y ∈ digestCollision
              · exact Or.inr hc
              · exact Or.inl ⟨hy.resolve_right hc, hc⟩
        _ ≤ _ := probUniform_or_le _ _
        _ ≤ _ := add_le_add hbad hcol
        _ = w j h := by simp only [w, base]; ring
    by_cases hjt : j < tq
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hjt)]
      exact flip_bad_le_slot hDb hDc hs hqD (prob_nextBad_le hDc hrbr)
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hjt), zero_add]
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 hjt)
      have hq' := hqa h i
      refine le_of_le_of_eq (flip_bad_le_slot hDb hDc hs hqD (β := 0) ?_) (zero_add _)
      cases hQi : (Q h)[i]? with
      | none =>
        rw [hQi, Option.getD_none] at hq'
        rw [hq']
        exact (prob_nextBad_eq_zero fun _ _ _ _ he => by simp [pad] at he).le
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
            refine hG ((M.sealGuard_iff Qs kq 𝒜 h (tq + i)).2 ⟨Nat.le_add_right _ _,
              fun i₁ h₁ i₂ h₂ hd => ?_, tq + j', by omega, Nat.le_add_right _ _, _, p, r, hqj',
              keyPos_slotInput hr, hc, ?_⟩)
            · exact eq_of_lookup_digest_eq hDc (ROM.lookup_logOf_of_mem (hmemq i₁ h₁))
                (ROM.lookup_logOf_of_mem (hmemq i₂ h₂)) hd
            · rw [hq', hb, hqj']
              rfl
          exact hnb.trans (by rw [hz]; simp)
        · exact (prob_nextBad_eq_zero fun _ _ _ _ he => hx ⟨_, _, he⟩).le
  · -- the weights of one oracle
    intro h
    have hadv : ∑ j : Fin T, (if (j : ℕ) < tq then κ else 0) = tq * κ := by
      rw [Fin.sum_univ_eq_sum_range (fun j => if j < tq then κ else 0), Finset.sum_range_add]
      have h1 : ∑ x ∈ Finset.range tq, (if x < tq then κ else 0) = tq * κ := by
        rw [Finset.sum_congr rfl fun x hx =>
          ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_range.1 hx))]
        simp
      have h2 : ∑ x ∈ Finset.range kq, (if tq + x < tq then κ else 0) = 0 :=
        Finset.sum_eq_zero fun x _ => ite_eq_right_of_eq_false _ _ (eq_false (by omega))
      rw [h1, h2, add_zero]
    simp only [w, Finset.sum_add_distrib]
    rw [hadv]
    simp [T]
  · -- the total
    simp only [base, slotCollisionBound, κ, T]
    rw [ENNReal.div_add_div_same, ← Nat.cast_add, add_mul _ 1, one_mul]
    apply le_of_eq
    push_cast
    ring

/-- **Knowledge soundness of the sealed spBCS argument in the ROM, joint form**: the probability
that the sealed verifier accepts the claim of `𝒜` and the database extractor at `E` returns no
witness from the log of `𝒜` followed by the verifier's `kq` queries is at most
`knowledgeErrorROMSealed k t kq T c nJ κ`. Off the event of `prob_sealed_unrecorded_le`, every
stream point of a challenge round the verifier makes is in the adversary's log, so a verifier step
completes no challenge (`flip_bad_le_slot` with `slotError` at a prover round of the seal leaf and
no fresh challenge stream point); the guarded weighted union bound
(`ROM.Alg.prob_log_mem_unguarded_le`) charges the adversary's steps `κ` and every step the
collision bound of its class. -/
theorem knowledge_of_causalRBR_rom_joint_sealed [DecidableEq X] {z : t.Leaf}
    (hz : SealLeaf Mg P z) (Qs : ∀ x, M.IOPQueries V x)
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) {κ : ℝ≥0} (hκ : ∀ c, ε c ≤ κ) {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {tq : ℕ}
    (𝒜 : ROM.Alg (Query k kN kS L) (Out k e) (Claim X M.SealedProof) tq) :
    Pr[h ← (Query k kN kS L → Out k e) :
        M.AcceptsSealed z h (𝒜.output h).stmt (𝒜.output h).proof (Qs (𝒜.output h).stmt) ∧
        (𝒜.append (M.expansionSealed Qs) kq).log h (tq + kq) ∉
          M.extracts rel E (𝒜.output h).stmt] ≤
      knowledgeErrorROMSealed k tq kq (Fintype.card M.TreeSig) M.senc.digestsPerInput Mg.nJ κ := by
  classical
  let 𝒜' := 𝒜.append (M.expansionSealed Qs) kq
  let pad : Query k kN kS L := .node 0 0
  let Q : (Query k kN kS L → Out k e) → List (Query k kN kS L) := fun h =>
    M.queries (𝒜.output h).stmt (𝒜.output h).proof.proof h (Qs (𝒜.output h).stmt)
  have hqs : ∀ h i, 𝒜'.queries h (tq + i) =
      𝒜.queries h tq ++ (List.range i).map fun j => ((Q h)[j]?).getD pad := fun h i =>
    M.queries_appendSealed 𝒜 h i
  have hqa : ∀ h i, 𝒜'.queryAt h (tq + i) = ((Q h)[i]?).getD pad := fun h i =>
    M.queryAt_appendSealed 𝒜 h i
  calc Pr[h ← (Query k kN kS L → Out k e) :
        M.AcceptsSealed z h (𝒜.output h).stmt (𝒜.output h).proof (Qs (𝒜.output h).stmt) ∧
        𝒜'.log h (tq + kq) ∉ M.extracts rel E (𝒜.output h).stmt]
      ≤ Pr[h ← (Query k kN kS L → Out k e) :
          (M.AcceptsSealed z h (𝒜.output h).stmt (𝒜.output h).proof (Qs (𝒜.output h).stmt) ∧
            ∃ c : ChIdx P t, M.slotPoint (𝒜.output h).stmt (𝒜.output h).proof.proof h c.leaf
              c.idx.1.1 c.idx.1.2.le ∉ 𝒜.log h tq) ∨
          (𝒜'.log h (tq + kq) ∈ M.bad rel E St ∪ digestCollision ∧
            ∀ j < tq + kq, 𝒜'.queryAt h j ∉ 𝒜'.queries h j →
              ¬ M.sealGuard Qs kq 𝒜 j ((𝒜'.queries h j).map h))] := by
        refine QROM.probUniform_mono fun h ⟨hv, hn⟩ => ?_
        by_cases hU : ∃ c : ChIdx P t, M.slotPoint (𝒜.output h).stmt (𝒜.output h).proof.proof h
            c.leaf c.idx.1.1 c.idx.1.2.le ∉ 𝒜.log h tq
        · exact Or.inl ⟨hv, hU⟩
        simp only [not_exists, not_not] at hU
        refine Or.inr ⟨?_, fun j hj hq hG => ?_⟩
        · -- every verifier query is recorded, so the log is in `bad ∪ P_col`
          have hrec : RecordsQueries (𝒜'.log h (tq + kq)) h (𝒜.output h).stmt
              (𝒜.output h).proof.proof (Qs (𝒜.output h).stmt) := fun q hq => by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hq
            have hik : i < kq := hi.trans_le (hkq _ h _ hv.accepts)
            refine ROM.lookup_logOf_of_mem ?_
            rw [hqs]
            exact List.mem_append_right _ (List.mem_map.2 ⟨i, List.mem_range.2 hik,
              by rw [List.getElem?_eq_getElem hi, Option.getD_some]⟩)
          rcases M.mem_of_verify rel E St hrbr hv.accepts hrec with hc | he | hb
          · exact Or.inr hc
          · exact absurd he hn
          · exact Or.inl hb
        · -- a guarded step is a challenge round's stream point, recorded by the adversary
          obtain ⟨hj', hcol, i', hi', htq, b, p, r, hb, hk, hc, hx⟩ :=
            (M.sealGuard_iff Qs kq 𝒜 h j).1 hG
          obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj'
          have hq' := hqa h i
          cases hQi : (Q h)[i]? with
          | none =>
            rw [hQi, Option.getD_none] at hq'
            rw [hq'] at hx
            simp [pad] at hx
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
            have heq := hcol _ (by omega) _ hi' hdig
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
    _ ≤ _ := probUniform_or_le _ _
    _ ≤ kq * ((((max 2 M.senc.digestsPerInput + Mg.nJ) * tq + 1 : ℕ) : ℝ≥0∞) / 2 ^ (8 * k)) +
          (tq * (maxError ε : ℝ≥0∞) +
            (tq + kq : ℕ) * ((((max 2 (Fintype.card M.TreeSig) + 1) * (tq + kq) : ℕ) : ℝ≥0∞) /
              2 ^ (8 * k))) :=
        add_le_add (M.prob_sealed_unrecorded_le hz Qs hkq 𝒜)
          (M.prob_log_sealed_bad_le rel E St Qs hrbr 𝒜)
    _ ≤ _ := by
        rw [knowledgeErrorROMSealed, add_comm]
        gcongr
        exact_mod_cast maxError_le_iff.2 hκ

/-- **The typed knowledge bound for the sealed verifier**: the sealed verifier accepts less
(`AcceptsSealed.accepts`), and the log of the unsealed algorithm followed by the verifier's
queries is the same, so `knowledge_of_causalRBR_rom_joint_typed` applies. -/
theorem knowledge_of_causalRBR_rom_joint_typed_sealed [DecidableEq X] {z : t.Leaf}
    (Qs : ∀ x, M.IOPQueries V x)
    (hrbr : CausalRBRKnowledgeSound rel V E St ε) {κ : ℝ≥0} (hκ : ∀ c, ε c ≤ κ) {kq : ℕ}
    (hkq : M.QueriesAtMost Qs kq) {tq : ℕ}
    (𝒜 : ROM.Alg (Query k kN kS L) (Out k e) (Claim X M.SealedProof) tq) :
    Pr[h ← (Query k kN kS L → Out k e) :
        M.AcceptsSealed z h (𝒜.output h).stmt (𝒜.output h).proof (Qs (𝒜.output h).stmt) ∧
        ((M.unsealAlg 𝒜).append (M.expansion Qs) kq).log h (tq + kq) ∉
          M.extracts rel E (𝒜.output h).stmt] ≤
      knowledgeErrorROMTyped k tq kq (Fintype.card M.TreeSig) κ (∑ c, ε c) :=
  (QROM.probUniform_mono fun h hh => by
    rw [unsealAlg_output]
    exact ⟨hh.1.accepts, hh.2⟩).trans
    (M.knowledge_of_causalRBR_rom_joint_typed rel E St Qs hrbr hκ hkq (M.unsealAlg 𝒜))

end Knowledge

end GordieHowe.SPBCS
