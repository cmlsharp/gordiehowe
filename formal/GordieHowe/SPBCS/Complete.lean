-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.SPBCS.Basic
public import GordieHowe.SPBCS.WithGrinding
public import GordieHowe.Headline
public import GordieHowe.Model.IOP.Append
public import GordieHowe.Model.IOP.Completeness
public import GordieHowe.Model.IOP.CausalRun
public import GordieHowe.Model.IOP.GrindSearch
public import GordieHowe.Model.IOP.GrindPoints
public import GordieHowe.SPBCS.GrindSampler
public import GordieHowe.Foundations.Probability.PackingCollision

@[expose] public section

/-!
# Completeness of the spBCS compiler

The honest prover of the spBCS compiler on a series–parallel term with merges
(`GordieHowe/SPBCS/Basic.lean`) and its completeness for a fixed statement (paper `thm:bcs-complete`
(1)), for every causal prover, every query phase and every composite verifier.

The prover's oracle queries form one adaptive strategy over *query slots* (`QSlot`): the chain
input of each attempt of a round (`key p r a`), the stream point at its key (`xof p r a`) and the
final input of a branch (`fin s`). A prover round has one attempt, a challenge round one per
attempt of the honest search (`roundAttempts`: `2^(8 nb)` at a `check` role after a prover round
with a `nonce nb` role, `BasicTranscript::grind`, `lib/random/transcript.h:400-440`). The slots are
listed by their *key* (`QSlot.rank`): the step of their observer in the prover's order
(`Merges.Obs.rank`), then the round, the attempt and the kind. A query reads only the answers at
slots of smaller key (`queryW_congr`), since a step reads only steps of smaller rank
(`Merges.Obs.rank_lt_of_reads`). So the attempts of each challenge (`attW`), the counter and
stream the search takes (`cntW`, `streamW`), the prover's chains (`chsW`), final digests (`fsW`)
and challenges (`chOfW`) are functions of the answer list, read at the slots' positions (`pos`).
At a nonce round the prover writes the nonce of the counter the search takes (`honestMsg`).

The verifier recomputes the prover's chains (`chains_eq_chsW`, by induction on the causal
order) and final digests (`finals_eq_fsW`, the unique solution of their equation,
`GordieHowe.SPBCS.eq_finalsWith`), so the honest proof is accepted when every sampler accepts and the
composite verifier accepts the search run, the causal run with the searched nonces
(`accepts_prove`). The verifier with grinding reads no nonce (`verdict_searchRun`).

`prob_not_accepts_prove_le`: over a uniform oracle the honest proof is rejected with probability
at most `completenessError ε = ε + overrun + keyCollisionBound + searchFailure`, when the verifier
with grinding rejects the causal run with probability at most `ε` at the search law
(`searchLaw`, the uniform law conditioned on the gates). The transcript queries are distinct (their contents are well formed and distinct,
two attempts of a round differing in the nonce before it, `eq_of_queryW_eq`), so a repeated query
is a stream query at the key of an earlier chain input, of which there are `keyCount`
(`prob_not_nodup_le`). With distinct queries the attempts are uniform (`prob_attOf_eq`), so the
search fails at a challenge with probability `searchFailureAt` (`prob_search_fail_le`) and
otherwise yields challenges dominated by the search law (`prob_sample_none_or_chOfW_mem_le`).
-/

/-!
## The honest writes

The pieces of the honest prover of the spBCS compiler, for every causal prover (`CausalProver`),
with which completeness is stated below (`prob_not_accepts_prove_le`).

* `ComponentModel.Encoder`: the honest encoding of a component's messages (the column bytes of
  each leaf and the write carrying given roots).
* `WriteFn`, `honestWrite`, `leafFn`: the honest writes of every leaf as functions of the
  challenges and the oracle, and the honest leaves of every position;
  `honestWrite_congr_oracle`: the honest writes depend on the oracle only through its answers.
* `overrun`: the samplers' rejection probabilities summed over all challenges of all leaves.
-/

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm
open scoped ENNReal NNReal

variable {k kN kS L e : ℕ}

/-! ### Encoders of components -/

namespace ComponentModel

variable {m : ℕ} {P : ProtocolSpec m} [∀ i, Fintype (P.Challenge i)]
  [∀ i, DecidableEq (P.Challenge i)] (C : ComponentModel P k kN L e)

/-- **The honest encoding of a component's messages**: the column bytes of
each leaf of each tree of a prover round, and the write carrying given roots, with the laws that
the write carries the roots and that the message read back from views holding the columns is the
message. -/
structure Encoder where
  /-- The column bytes of each leaf. -/
  cols : (i : P.MessageIdx) → P.Type i.1 → (τ : Fin (C.nTrees i)) → Fin (C.nLeaves i τ) → Bytes L
  /-- The write carrying the roots. -/
  write : (i : P.MessageIdx) → P.Type i.1 → (Fin (C.nTrees i) → Digest k) → C.MessageWrite i
  rootOf_write : ∀ i msg rts τ, C.rootOf i (write i msg rts) τ = rts τ
  msg_write : ∀ i msg rts (vw : (τ : Fin (C.nTrees i)) → MerkleView k kN L (C.nLeaves i τ)),
    (∀ τ j, ∃ ν, (vw τ).leaves j = some ⟨ν, cols i msg τ j⟩) → C.msg i (write i msg rts) vw = msg

end ComponentModel

/-- **An attempt of the honest search at a challenge**: its answer (the challenge's stream) and its
counter. -/
structure Attempt (k e : ℕ) where
  /-- The answer of the attempt, the challenge's stream. -/
  stream : Out k e
  /-- The counter of the attempt (`0` at a challenge with one attempt). -/
  counter : ℕ

section

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t}
  {X : Type} (M : SPBCS Mg P X k kN kS L e)

/-- **The overrun term** of the composite: the samplers' rejection probabilities summed over all
challenges of all leaves. -/
noncomputable def overrun : ℝ≥0∞ :=
  ∑ c : ChIdx P t, ((M.comp c.leaf.label).sampler c.idx).rejectionProb

/-- The overrun is finite. -/
theorem overrun_ne_top : M.overrun ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun _ _ =>
    ne_top_of_le_ne_top ENNReal.one_ne_top (Sampler.rejectionProb_le_one _)

/-- A write function: the write of each prover round of each leaf as a function of its message. -/
abbrev WriteFn : Type := (p : t.Leaf) → (i : (P p.label).MessageIdx) → (P p.label).Type i.1 →
  (M.comp p.label).MessageWrite i

variable {M} (E : (j : ι) → (M.comp j).Encoder) (ν : M.Pos → MerkleSalt kN)

/-- Leaf `j` of tree `τ` of round `i` of leaf `p` with message `msg`: the Merkle salt of the
position and the column bytes; past the last leaf, a fixed value. -/
def leafFn (p : t.Leaf) (i : (P p.label).MessageIdx) (msg : (P p.label).Type i.1)
    (τ : Fin ((M.comp p.label).nTrees i)) (j : ℕ) : MerkleLeaf kN L :=
  if hj : j < (M.comp p.label).nLeaves i τ then
    ⟨ν ⟨p, ⟨i, τ, ⟨j, hj⟩⟩⟩, (E p.label).cols i msg τ ⟨j, hj⟩⟩
  else ⟨fun _ => 0, ⟨0, Fin.elim0⟩⟩

theorem leafFn_val (p : t.Leaf) (i : (P p.label).MessageIdx) (msg : (P p.label).Type i.1)
    (τ : Fin ((M.comp p.label).nTrees i)) (j : Fin ((M.comp p.label).nLeaves i τ)) :
    leafFn E ν p i msg τ j = ⟨ν ⟨p, ⟨i, τ, j⟩⟩, (E p.label).cols i msg τ j⟩ := by
  simp [leafFn]

/-- The honest write of round `i` of leaf `p` with message `msg`: the encoder's write at the
honest roots of its trees. -/
def honestWrite (h : Query k kN kS L → Out k e) : M.WriteFn := fun p i msg =>
  (E p.label).write i msg fun τ => MerkleTree.root h ((M.comp p.label).nLeaves i τ)
    (leafFn E ν p i msg τ)

/-- The honest write function reads the oracle only at `leaf` and `node` queries. -/
theorem honestWrite_congr_oracle {h₁ h₂ : Query k kN kS L → Out k e}
    (hq : ∀ a, ¬ SPBCS.IsChainQuery a → h₁ a = h₂ a) :
    honestWrite (M := M) E ν h₁ = honestWrite E ν h₂ := by
  funext p i msg
  unfold honestWrite
  congr 1
  funext τ
  exact MerkleTree.root_congr (fun a b => hq _ id) (fun l r => hq _ id) _ _

/-- **The views holding the honest columns of a message**: no node, and at every leaf the Merkle
salt and the column bytes (`leafFn`). -/
def honestViews (p : t.Leaf) (i : (P p.label).MessageIdx) (msg : (P p.label).Type i.1) :
    (τ : Fin ((M.comp p.label).nTrees i)) → MerkleView k kN L ((M.comp p.label).nLeaves i τ) :=
  fun τ => ⟨fun _ => none, fun j => some (leafFn E ν p i msg τ j)⟩

/-- **The message read back from its honest write and its honest views is the message**
(`ComponentModel.Encoder.msg_write`). -/
theorem msg_honestWrite (h : Query k kN kS L → Out k e) (p : t.Leaf)
    (i : (P p.label).MessageIdx) (msg : (P p.label).Type i.1) :
    (M.comp p.label).msg i (honestWrite E ν h p i msg) (honestViews E ν p i msg) = msg :=
  (E p.label).msg_write _ _ _ _ fun τ j => ⟨ν ⟨p, ⟨i, τ, j⟩⟩, by simp [honestViews, leafFn_val]⟩

end

/-! ### The search of the honest prover -/

section Search

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [hF : ∀ j i, Fintype ((P j).Challenge i)] [hD : ∀ j i, DecidableEq ((P j).Challenge i)]
  {r : GrindRoles n}
  {t : SPTerm ι} {Mg : Merges t} {X : Type} (M : SPBCS Mg (withGrindingP P r) X k kN kS L e)

/-- The gate of a challenge with grinding is decided (`GrindRound.decPasses`, at the challenge
type). -/
instance withGrindingP.decPasses (j : ι) (i : (withGrindingP P r j).ChallengeIdx) :
    @DecidablePred ((withGrindingP P r j).Challenge i) ((r j i.1).Passes (X := (P j).Type i.1)) :=
  GrindRound.decPasses _

/-- **The nonce search, a proof-internal abstraction** (statements name the search of a grinding,
`grindSearch`, through `S : M.Grinding ρ`): what the honest search reads of the compiled model at
the roles `r`. Every challenge's
sampler reads its gate's word off the stream's first bytes and the rest of the challenge off the
rest (`GrindRound.WordSplit`; the C++ tests the first bytes of the point's stream, then draws the
challenges after them, `lib/random/transcript.h:157-184`, `:400-408`); and at every prover round, the message read back
takes its nonce from the write alone (`GrindRound.SameNonce`; the nonce is a transcript write,
`lib/random/transcript.h:423`). -/
structure Internal.GrindSearch where
  /-- Each challenge's sampler reads its gate's word first. -/
  split : ∀ j (i : (withGrindingP P r j).ChallengeIdx),
    @GrindRound.WordSplit k e ((P j).Type i.1)
      (hF j ⟨i.1, i.2⟩) (hD j ⟨i.1, i.2⟩) (r j i.1) ((M.comp j).sampler i)
  /-- The message read back takes its nonce from the write. -/
  nonce_msg : ∀ j (i : (withGrindingP P r j).MessageIdx) (w : (M.comp j).MessageWrite i)
    (vw vw' : (τ : Fin ((M.comp j).nTrees i)) → MerkleView k kN L ((M.comp j).nLeaves i τ)),
    (r j i.1).SameNonce (X := (P j).Type i.1) ((M.comp j).msg i w vw) ((M.comp j).msg i w vw')

variable {M} in
/-- **The test of the honest search at challenge `c`** on an `xof` answer: the test of `c`'s
sampler on its stream (`GrindRound.WordSplit.test`). -/
def Internal.GrindSearch.okAt (G : Internal.GrindSearch M) (c : ChIdx (withGrindingP P r) t) (y : Out k e) : Bool :=
  @GrindRound.WordSplit.test k e _ (hF _ ⟨c.idx.1, c.idx.2⟩) (hD _ ⟨c.idx.1, c.idx.2⟩) _ _
    (G.split c.leaf.label c.idx) y.stream

variable {M} in
/-- **The search test is the gate on the sampled challenge**: a stream the sampler reads as `ch`
passes `okAt c` exactly when `ch` passes its gate (`GrindRound.WordSplit.test_iff`). -/
theorem Internal.GrindSearch.okAt_iff (G : Internal.GrindSearch M) (c : ChIdx (withGrindingP P r) t) (y : Out k e)
    (ch : c.Challenge) (hs : ((M.comp c.leaf.label).sampler c.idx).sample y.stream = some ch) :
    G.okAt c y = true ↔ (c.role r).Passes (X := (P c.leaf.label).Type c.idx.1) ch :=
  @GrindRound.WordSplit.test_iff k e _ (hF _ ⟨c.idx.1, c.idx.2⟩) (hD _ ⟨c.idx.1, c.idx.2⟩) _ _
    (G.split c.leaf.label c.idx) _ _ hs

variable {M} in
/-- **The search test is independent of rejection**, counted over answers
(`GrindRound.WordSplit.card_reject_le`). -/
theorem Internal.GrindSearch.card_okAt_reject_le (G : Internal.GrindSearch M) (c : ChIdx (withGrindingP P r) t) :
    (Finset.univ.filter fun y : Out k e => G.okAt c y = true ∧
        ((M.comp c.leaf.label).sampler c.idx).sample y.stream = none).card *
        Fintype.card (Out k e) ≤
      (Finset.univ.filter fun y : Out k e =>
          ((M.comp c.leaf.label).sampler c.idx).sample y.stream = none).card *
        (Finset.univ.filter fun y : Out k e => G.okAt c y = true).card :=
  @GrindRound.WordSplit.card_reject_le k e _ (hF _ ⟨c.idx.1, c.idx.2⟩) (hD _ ⟨c.idx.1, c.idx.2⟩)
    _ _ (G.split c.leaf.label c.idx)

variable {M} in
/-- **A uniform answer fails the search test with probability `1 − passProb`**
(`GrindRound.WordSplit.prob_test_false`, `GrindRound.prob_passes`). -/
theorem Internal.GrindSearch.prob_okAt_false [hN : ∀ j i, Nonempty ((P j).Challenge i)] (G : Internal.GrindSearch M)
    (c : ChIdx (withGrindingP P r) t) :
    Pr[y ← Out k e : G.okAt c y = false] = 1 - ((c.role r).passProb : ℝ≥0∞) := by
  have h := @GrindRound.WordSplit.prob_test_false k e _ (hF _ ⟨c.idx.1, c.idx.2⟩)
    (hD _ ⟨c.idx.1, c.idx.2⟩) (hN _ ⟨c.idx.1, c.idx.2⟩) _ _ (G.split c.leaf.label c.idx)
  have h2 := @GrindRound.prob_passes (c.role r) ((P c.leaf.label).Type c.idx.1)
    (hF _ ⟨c.idx.1, c.idx.2⟩) (hN _ ⟨c.idx.1, c.idx.2⟩)
  rw [h2] at h
  exact h

/-- **The nonce bytes the search at challenge round `i` of component `j` varies**: those of the
round right before it when that is a prover round (`GrindRound.nonceBytes`), `0` otherwise. -/
def nonceBytesAt (j : ι) (i : (withGrindingP P r j).ChallengeIdx) : ℕ :=
  if h : 0 < i.1.1 then
    if (P j).dir ⟨i.1.1 - 1, by omega⟩ = .P_to_V then (r j ⟨i.1.1 - 1, by omega⟩).nonceBytes
    else 0
  else 0

/-- **The nonce bytes the search at challenge `c` varies** (`nonceBytesAt` at its component and
round). -/
def nonceBytesBefore (c : ChIdx (withGrindingP P r) t) : ℕ := nonceBytesAt c.leaf.label c.idx

/-- **The attempts of the honest search at challenge `c`** (`GrindRound.searchAttempts`):
`2^(8 nb)` at a `check` after a prover round with a nonce of `nb` bytes
(`BasicTranscript::grind`, `lib/random/transcript.h:412-423`), `1` elsewhere. -/
def attempts (_ : SPBCS Mg (withGrindingP P r) X k kN kS L e) (c : ChIdx (withGrindingP P r) t) :
    ℕ :=
  (c.role r).searchAttempts (nonceBytesBefore c)

theorem attempts_pos (c : ChIdx (withGrindingP P r) t) : 0 < M.attempts c :=
  GrindRound.searchAttempts_pos _ _

/-- **A challenge with more than one attempt follows a nonce round**: the attempts are `1`, or
the round before is a prover round with a `nonce nb` role and the attempts are `256^nb`. -/
theorem attempts_eq (c : ChIdx (withGrindingP P r) t) :
    M.attempts c = 1 ∨ ∃ (i : (withGrindingP P r c.leaf.label).MessageIdx) (nb : ℕ),
      i.1.1 + 1 = c.idx.1.1 ∧ r c.leaf.label i.1 = .nonce nb ∧ M.attempts c = 256 ^ nb := by
  unfold attempts nonceBytesBefore nonceBytesAt
  cases hg : c.role r with
  | off => exact .inl rfl
  | nonce _ => exact .inl rfl
  | check _ =>
    simp only [GrindRound.searchAttempts]
    by_cases h0 : 0 < c.idx.1.1
    · rw [dite_eq_left h0]
      by_cases hd : (P c.leaf.label).dir ⟨c.idx.1.1 - 1, by omega⟩ = .P_to_V
      · rw [ite_eq_left hd]
        cases hr : r c.leaf.label ⟨c.idx.1.1 - 1, by omega⟩ with
        | off => exact .inl rfl
        | check _ => exact .inl rfl
        | nonce nb =>
          refine .inr ⟨⟨⟨c.idx.1.1 - 1, by omega⟩, hd⟩, nb, by simp only; omega, hr, ?_⟩
          simp only [GrindRound.nonceBytes, pow_mul]
          norm_num
      · rw [ite_eq_right hd]
        exact .inl rfl
    · rw [dite_eq_right h0]
      exact .inl rfl

/-- **The chain inputs of the honest prover**: one per round of every leaf, and one more per
further attempt of the search, `t.size n + ∑ c, (attempts c − 1)`. -/
def keyCount : ℕ := t.size n + ∑ c : ChIdx (withGrindingP P r) t, (M.attempts c - 1)

/-- **The search failure at challenge `c`** (`GrindRound.searchFailure`): the probability that
all attempts of the honest search fail its gate, `0` without a check. -/
noncomputable def searchFailureAt (_ : SPBCS Mg (withGrindingP P r) X k kN kS L e)
    (c : ChIdx (withGrindingP P r) t) : ℝ≥0∞ :=
  (c.role r).searchFailure (nonceBytesBefore c)

/-- **The search failure of the composite**: `searchFailureAt` summed over the challenges, a bound
on the probability that the honest search fails at some challenge. -/
noncomputable def searchFailure : ℝ≥0∞ := ∑ c : ChIdx (withGrindingP P r) t, M.searchFailureAt c

/-- **The attempts of round `i` of leaf `p`**: those of its challenge (`attempts`) at a challenge
round, `1` at a prover round. -/
def roundAttempts (p : t.Leaf) (i : Fin (n p.label)) : ℕ :=
  if hd : (withGrindingP P r p.label).dir i = .P_to_V then 1
  else M.attempts ⟨p, (withGrindingP P r p.label).chIdx i hd⟩

theorem roundAttempts_pos (p : t.Leaf) (i : Fin (n p.label)) : 0 < M.roundAttempts p i := by
  unfold roundAttempts
  split
  · exact Nat.one_pos
  · exact M.attempts_pos _

/-- **The attempts of the round of a challenge are the challenge's.** -/
theorem roundAttempts_chIdx (c : ChIdx (withGrindingP P r) t) :
    M.roundAttempts c.leaf c.idx.1 = M.attempts c := by
  have hd : ¬ (withGrindingP P r c.leaf.label).dir c.idx.1 = .P_to_V := by
    rw [c.idx.2]
    simp
  rw [roundAttempts, dite_eq_right hd]
  rfl

end Search

/-- **A sum over the challenge rounds of a protocol** as a sum over its rounds, `0` at the prover
rounds. -/
theorem sum_dite_chIdx {m : ℕ} (Q : ProtocolSpec m) (g : Q.ChallengeIdx → ℕ) :
    ∑ r : Fin m, (if hd : Q.dir r = .P_to_V then 0 else g (Q.chIdx r hd)) =
      ∑ i : Q.ChallengeIdx, g i := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r => Q.dir r = .V_to_P),
    Finset.sum_eq_zero (s := Finset.univ.filter fun r => ¬ Q.dir r = .V_to_P) fun r hr => by
      have hr' : Q.dir r = .P_to_V := by
        have := (Finset.mem_filter.1 hr).2
        cases h : Q.dir r <;> simp_all
      rw [dite_eq_left hr'],
    add_zero, Finset.sum_subtype (p := fun r => Q.dir r = .V_to_P) _ (by simp)]
  refine Fintype.sum_equiv (Equiv.refl _) _ _ fun i => ?_
  have hd : ¬ Q.dir i.1 = .P_to_V := by
    rw [i.2]
    simp
  rw [dite_eq_right hd]
  rfl

/-- **A sum over the challenge rounds of a protocol is at most the sum over its rounds.** -/
theorem sum_chIdx_le {m : ℕ} (Q : ProtocolSpec m) {M : Type*} [AddCommMonoid M] [PartialOrder M]
    [IsOrderedAddMonoid M] [CanonicallyOrderedAdd M] (F : Fin m → M) :
    ∑ i : Q.ChallengeIdx, F i.1 ≤ ∑ i : Fin m, F i := by
  classical
  calc ∑ i : Q.ChallengeIdx, F i.1 = ∑ i : {r // Q.dir r = .V_to_P}, F i.1 :=
        Fintype.sum_equiv (Equiv.refl _) _ _ fun _ => rfl
    _ = ∑ r ∈ Finset.univ.filter fun r => Q.dir r = .V_to_P, F r :=
        (Finset.sum_subtype _ (by simp) _).symm
    _ ≤ ∑ r, F r := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

section Points

variable {ι : Type} [DecidableEq ι] {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [hF : ∀ j i, Fintype ((P j).Challenge i)] [hD : ∀ j i, DecidableEq ((P j).Challenge i)]
  {pts : List (ι × GrindPoint)} {t : SPTerm ι} {Mg : Merges t} {X : Type}
  (M : SPBCS Mg (withGrindingP P (GrindRoles.ofPoints P pts)) X k kN kS L e)

omit hF hD in
/-- **The search at a ground point varies the point's nonce** (`ProtocolSpec.pointAt_spec`,
`ProtocolSpec.pointRoles_pred_of_pointAt`). -/
theorem nonceBytesBefore_of_pointAt {c : ChIdx (withGrindingP P (GrindRoles.ofPoints P pts)) t}
    {g : GrindPoint}
    (h : (P c.leaf.label).pointAt (GrindRoles.pointsOf pts c.leaf.label) c.idx.1 = some g) :
    nonceBytesBefore c = g.nonceBytes := by
  obtain ⟨-, -, hpos, hprev⟩ := ProtocolSpec.pointAt_spec h
  unfold nonceBytesBefore nonceBytesAt
  rw [dite_eq_left hpos, ite_eq_left hprev]
  exact congrArg GrindRound.nonceBytes (ProtocolSpec.pointRoles_pred_of_pointAt h)

omit hF hD in
/-- **The role of a challenge at points** is a check exactly at a ground point
(`ProtocolSpec.pointRoles`). -/
theorem role_ofPoints_of_pointAt_none {c : ChIdx (withGrindingP P (GrindRoles.ofPoints P pts)) t}
    (h : (P c.leaf.label).pointAt (GrindRoles.pointsOf pts c.leaf.label) c.idx.1 = none) :
    c.role (GrindRoles.ofPoints P pts) = .off ∨
      ∃ nb, c.role (GrindRoles.ofPoints P pts) = .nonce nb := by
  change (P c.leaf.label).pointRoles _ c.idx.1 = _ ∨ ∃ nb, (P c.leaf.label).pointRoles _ c.idx.1 = _
  cases hq : (P c.leaf.label).nextPoint (GrindRoles.pointsOf pts c.leaf.label) c.idx.1 with
  | none => exact .inl (by simp [ProtocolSpec.pointRoles, h, hq])
  | some g => exact .inr ⟨g.nonceBytes, by simp [ProtocolSpec.pointRoles, h, hq]⟩

/-- **The further attempts of the search at a challenge at points**: `256^nb − 1` at a ground
point with a nonce of `nb` bytes, `0` elsewhere. -/
theorem attempts_sub_one_ofPoints (c : ChIdx (withGrindingP P (GrindRoles.ofPoints P pts)) t) :
    M.attempts c - 1 =
      (((P c.leaf.label).pointAt (GrindRoles.pointsOf pts c.leaf.label) c.idx.1).map
        fun g => 256 ^ g.nonceBytes - 1).getD 0 := by
  unfold attempts
  cases hp : (P c.leaf.label).pointAt (GrindRoles.pointsOf pts c.leaf.label) c.idx.1 with
  | some g =>
    have hr : c.role (GrindRoles.ofPoints P pts) = .check (GrindingCheck.powBytes g.bits) :=
      ProtocolSpec.pointRoles_of_pointAt hp
    rw [hr, nonceBytesBefore_of_pointAt hp]
    simp [GrindRound.searchAttempts, pow_mul]
  | none =>
    rcases role_ofPoints_of_pointAt_none hp with hr | ⟨nb, hr⟩ <;>
      simp [hr, GrindRound.searchAttempts]

/-- **The search failure at a challenge at points**: `grindFailure bits nb` at a ground point of
`bits` bits with a nonce of `nb` bytes (`GrindingCheck.searchFailure_powBytes`), `0` elsewhere. -/
theorem searchFailureAt_ofPoints (c : ChIdx (withGrindingP P (GrindRoles.ofPoints P pts)) t) :
    M.searchFailureAt c =
      (((P c.leaf.label).pointAt (GrindRoles.pointsOf pts c.leaf.label) c.idx.1).map
        fun g => grindFailure g.bits g.nonceBytes).getD 0 := by
  unfold searchFailureAt
  cases hp : (P c.leaf.label).pointAt (GrindRoles.pointsOf pts c.leaf.label) c.idx.1 with
  | some g =>
    have hr : c.role (GrindRoles.ofPoints P pts) = .check (GrindingCheck.powBytes g.bits) :=
      ProtocolSpec.pointRoles_of_pointAt hp
    rw [hr, nonceBytesBefore_of_pointAt hp]
    exact GrindingCheck.searchFailure_powBytes g.bits g.nonceBytes
  | none =>
    rcases role_ofPoints_of_pointAt_none hp with hr | ⟨nb, hr⟩ <;>
      simp [hr, GrindRound.searchFailure]

omit hF hD in
/-- **A value of the ground point at each challenge, summed over the challenges**, is at most the
value summed over the points, when no two leaves share a label (`hinj`;
`ProtocolSpec.sum_pointAt_le`, `GrindRoles.sum_pointsOf`). -/
theorem sum_chIdx_pointAt_le [Fintype ι] {N : Type*} [AddCommMonoid N] [PartialOrder N]
    [IsOrderedAddMonoid N] [CanonicallyOrderedAdd N] (v : GrindPoint → N)
    (hinj : Function.Injective fun p : t.Leaf => p.label) :
    ∑ c : ChIdx (withGrindingP P (GrindRoles.ofPoints P pts)) t,
        (((P c.leaf.label).pointAt (GrindRoles.pointsOf pts c.leaf.label) c.idx.1).map v).getD 0 ≤
      (pts.map fun p => v p.2).sum := by
  classical
  let F : (j : ι) → Fin (n j) → N := fun j i =>
    (((P j).pointAt (GrindRoles.pointsOf pts j) i).map v).getD 0
  calc _ = ∑ p : t.Leaf, ∑ i : (withGrindingP P (GrindRoles.ofPoints P pts) p.label).ChallengeIdx,
          F p.label i.1 := by
        rw [← (ChIdx.equivSigma (P := withGrindingP P (GrindRoles.ofPoints P pts))
          (t := t)).symm.sum_comp, Fintype.sum_sigma]
        rfl
    _ ≤ ∑ p : t.Leaf, ∑ i : Fin (n p.label), F p.label i :=
        Finset.sum_le_sum fun p _ => sum_chIdx_le _ (F p.label)
    _ ≤ ∑ p : t.Leaf, ((GrindRoles.pointsOf pts p.label).map v).sum :=
        Finset.sum_le_sum fun p _ => ProtocolSpec.sum_pointAt_le v
    _ = ∑ j ∈ Finset.univ.image fun p : t.Leaf => p.label,
          ((GrindRoles.pointsOf pts j).map v).sum :=
        (Finset.sum_image (f := fun j => ((GrindRoles.pointsOf pts j).map v).sum)
          (s := (Finset.univ : Finset t.Leaf)) fun _ _ _ _ h => hinj h).symm
    _ ≤ ∑ j, ((GrindRoles.pointsOf pts j).map v).sum :=
        Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := GrindRoles.sum_pointsOf v pts

/-- **The chain inputs of the honest prover at points**: at most one per round and `256^nb − 1`
more per point with a nonce of `nb` bytes, when no two leaves share a label (`hinj`). -/
theorem keyCount_le_ofPoints [Fintype ι] (hinj : Function.Injective fun p : t.Leaf => p.label) :
    M.keyCount ≤ t.size n + (pts.map fun p => 256 ^ p.2.nonceBytes - 1).sum := by
  unfold keyCount
  refine Nat.add_le_add_left ?_ _
  rw [Fintype.sum_congr _ _ (M.attempts_sub_one_ofPoints)]
  exact sum_chIdx_pointAt_le (fun g => 256 ^ g.nonceBytes - 1) hinj

/-- **The search failure of the composite at points**: at most `grindFailure bits nb` summed over
the points, when no two leaves share a label (`hinj`). The C++ picks each point's nonce bytes `nb`
so that this failure is at most `2^-(8k)` (`grind_nonce_bytes`, `lib/random/transcript.h:192-216`). -/
theorem searchFailure_le_ofPoints [Fintype ι]
    (hinj : Function.Injective fun p : t.Leaf => p.label) :
    M.searchFailure ≤ (pts.map fun p => grindFailure p.2.bits p.2.nonceBytes).sum := by
  unfold searchFailure
  rw [Fintype.sum_congr _ _ (M.searchFailureAt_ofPoints)]
  exact sum_chIdx_pointAt_le (fun g => grindFailure g.bits g.nonceBytes) hinj

end Points

section Search

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {r : GrindRoles n}
  {t : SPTerm ι} {Mg : Merges t} {X : Type} (M : SPBCS Mg (withGrindingP P r) X k kN kS L e)

/-- **The chain inputs of the honest prover are its attempts of all rounds**:
`∑ p, ∑ r, roundAttempts p r = keyCount`. -/
theorem sum_roundAttempts :
    ∑ p : t.Leaf, ∑ i : Fin (n p.label), M.roundAttempts p i = M.keyCount := by
  have hr : ∀ p : t.Leaf, ∑ i : Fin (n p.label), M.roundAttempts p i =
      n p.label + ∑ j : (withGrindingP P r p.label).ChallengeIdx, (M.attempts ⟨p, j⟩ - 1) :=
    fun p => by
    have h1 : ∀ i, M.roundAttempts p i = 1 + (if hd : (withGrindingP P r p.label).dir i = .P_to_V
        then 0 else M.attempts ⟨p, (withGrindingP P r p.label).chIdx i hd⟩ - 1) := fun i => by
      unfold roundAttempts
      split
      · rfl
      · rename_i hd
        have := M.attempts_pos ⟨p, (withGrindingP P r p.label).chIdx i hd⟩
        omega
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib,
      sum_dite_chIdx (withGrindingP P r p.label) fun j => M.attempts ⟨p, j⟩ - 1]
    simp
  rw [Finset.sum_congr rfl fun p _ => hr p, Finset.sum_add_distrib, ← size_eq_sum, keyCount]
  congr 1
  rw [← Fintype.sum_equiv ChIdx.equivSigma.symm _ _ fun _ => rfl, Fintype.sum_sigma]
  rfl

/-- There is at least one chain input per round. -/
theorem size_le_keyCount : t.size n ≤ M.keyCount := Nat.le_add_right _ _

/-- **The key-collision bound of the composite**, the paper's `errkey` (`def:bcs-quantities`):
`keyCollision keyCount k`, a bound on the probability that two of the `keyCount` chain inputs of
the honest prover (one per round of every leaf and one per further attempt of the search) derive
the same key; the final inputs of the branches add no key. -/
noncomputable def keyCollisionBound : ℝ≥0∞ :=
  SPBCS.keyCollision M.keyCount k

/-- **The completeness error of the compiled argument** at the completeness error `εc` of the
IOP, the paper's `errcpl(0)` (`thm:bcs-main`(1)): `εc + overrun + keyCollisionBound +
searchFailure`. -/
noncomputable def completenessError (εc : ℝ≥0∞) : ℝ≥0∞ :=
  εc + M.overrun + M.keyCollisionBound + M.searchFailure

/-- **The completeness error of the compiled argument against a prover with `q` queries** at the
completeness error `εc` of the IOP: `completenessError εc` plus the salt-collision term
`q / 2^(8 kS)`, the adaptive completeness error of the spBCS argument
(`SPBCS.completeFor_toArgument`). -/
noncomputable def ringCompletenessError (εc : ℝ≥0∞) (q : ℕ) : ℝ≥0∞ :=
  M.completenessError εc + (q : ℝ≥0∞) / 2 ^ (8 * kS)

end Search

/-! ### Without grinding -/

section Off

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  {t : SPTerm ι} {Mg : Merges t} {X : Type}
  (M : SPBCS Mg (withGrindingP P fun _ _ => .off) X k kN kS L e)

/-- **Without grinding there is one chain input per round.** -/
theorem keyCount_off : M.keyCount = t.size n := by
  simp [keyCount, attempts, GrindRound.searchAttempts]

/-- **Without grinding the search failure is `0`.** -/
theorem searchFailure_off : M.searchFailure = 0 := by
  simp [searchFailure, searchFailureAt, GrindRound.searchFailure]

/-- **Without grinding the key-collision bound counts one key per round**, the published
`keyCollision (t.size n) k`. -/
theorem keyCollisionBound_off : M.keyCollisionBound = SPBCS.keyCollision (t.size n) k := by
  rw [keyCollisionBound, M.keyCount_off]

/-- **Without grinding the completeness error is the published one**,
`εc + overrun + keyCollision (t.size n) k`. -/
theorem completenessError_off (εc : ℝ≥0∞) :
    M.completenessError εc = εc + M.overrun + SPBCS.keyCollision (t.size n) k := by
  rw [completenessError, M.searchFailure_off, add_zero, M.keyCollisionBound_off]

end Off

/-! ### The honest messages -/

section HonestMsg

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {r : GrindRoles n}
  {t : SPTerm ι} {Mg : Merges t} {X : Type} (M : SPBCS Mg (withGrindingP P r) X k kN kS L e)

variable {M} in
/-- **A write function carries the nonce**: equal writes of a prover round carry messages with the
same nonce (`GrindRound.SameNonce`). -/
def WritesNonce (wr : M.WriteFn) : Prop :=
  ∀ (p : t.Leaf) (i : (withGrindingP P r p.label).MessageIdx) (m m' : _),
    wr p i m = wr p i m' → (r p.label i.1).SameNonce (X := (P p.label).Type i.1) m m'

variable {M} in
/-- **The columns of the encoders ignore the nonce**: setting the nonce of a message
(`GrindRound.setNonce`) keeps its column bytes. The nonce enters the transcript through the write
alone; the C++ commits the columns before the search and keeps the nonce out of the Merkle
leaves (`lib/ligero/ligero_prover.h:587-598`, `lib/random/transcript.h:400-440`). A named
hypothesis until the encoders carry it as a law. -/
def ColsIgnoreNonce (E : (j : ι) → (M.comp j).Encoder) : Prop :=
  ∀ j (i : (withGrindingP P r j).MessageIdx) (c : ℕ) (m : (withGrindingP P r j).Type i.1) τ ℓ,
    (E j).cols i ((r j i.1).setNonce (X := (P j).Type i.1) c m) τ ℓ = (E j).cols i m τ ℓ

variable {M} in
/-- **The honest write carries the nonce**: the message read back from a write and any views
takes its nonce from the write (`Internal.GrindSearch.nonce_msg`), and it is the message on its honest
views (`msg_honestWrite`). -/
theorem honestWrite_writesNonce (G : Internal.GrindSearch M) (E : (j : ι) → (M.comp j).Encoder)
    (ν : M.Pos → MerkleSalt kN) (h : Query k kN kS L → Out k e) :
    WritesNonce (honestWrite (M := M) E ν h) := by
  intro p i m m' he
  have h1 := msg_honestWrite E ν h p i m
  have h2 := msg_honestWrite E ν h p i m'
  rw [he] at h1
  have hs := G.nonce_msg p.label i (honestWrite E ν h p i m') (honestViews E ν p i m)
    (honestViews E ν p i m')
  rwa [h1, h2] at hs

variable (prv : CausalProver (withGrindingP P r) t X) (x : X)

/-- **The counter of the nonce of prover round `i` of leaf `p`**: the counter `J` of the challenge
right after it, `0` when there is none. -/
def nonceCounter (_ : SPBCS Mg (withGrindingP P r) X k kN kS L e)
    (J : ChIdx (withGrindingP P r) t → ℕ) (p : t.Leaf)
    (i : (withGrindingP P r p.label).MessageIdx) : ℕ :=
  if h : i.1.1 + 1 < n p.label then
    if hd : (withGrindingP P r p.label).dir ⟨i.1.1 + 1, h⟩ = .P_to_V then 0
    else J ⟨p, (withGrindingP P r p.label).chIdx ⟨i.1.1 + 1, h⟩ hd⟩
  else 0

/-- **The counter of the nonce before a challenge is the challenge's counter.** -/
theorem nonceCounter_of_succ (J : ChIdx (withGrindingP P r) t → ℕ) (c : ChIdx (withGrindingP P r) t)
    (i : (withGrindingP P r c.leaf.label).MessageIdx) (hi : i.1.1 + 1 = c.idx.1.1) :
    M.nonceCounter J c.leaf i = J c := by
  have h : i.1.1 + 1 < n c.leaf.label := hi ▸ c.idx.1.2
  have hd : ¬ (withGrindingP P r c.leaf.label).dir ⟨i.1.1 + 1, h⟩ = .P_to_V := by
    rw [show (⟨i.1.1 + 1, h⟩ : Fin _) = c.idx.1 from Fin.ext hi, c.idx.2]
    simp
  rw [nonceCounter, dite_eq_left h, dite_eq_right hd]
  congr 1
  obtain ⟨p, j⟩ := c
  congr 1
  exact Subtype.ext (Fin.ext hi)

/-- **Message `i` of leaf `p` of the honest proof** at the challenges `ch` and the counters `J`:
the message of `prv`'s run with the nonce of the counter of the challenge after it
(`GrindRound.setNonce`; the message itself off the `nonce` roles). -/
def honestMsg (ch : Chs (withGrindingP P r) t) (J : ChIdx (withGrindingP P r) t → ℕ)
    (p : t.Leaf) (i : (withGrindingP P r p.label).MessageIdx) :
    (withGrindingP P r p.label).Type i.1 :=
  (r p.label i.1).setNonce (X := (P p.label).Type i.1) (M.nonceCounter J p i) (prv.run x ch p i.1)

/-- **The honest messages are causal**: message `i` of leaf `p` reads the challenges of the leaves
before `p`, its own challenges before `i`, and the counter of the challenge right after `i`. -/
theorem honestMsg_congr {ch ch' : Chs (withGrindingP P r) t} {J J' : ChIdx (withGrindingP P r) t → ℕ}
    (p : t.Leaf) (i : (withGrindingP P r p.label).MessageIdx)
    (hb : ∀ c : ChIdx (withGrindingP P r) t, c.leaf.Before p → ch c = ch' c)
    (ho : ∀ j : (withGrindingP P r p.label).ChallengeIdx, j.1 < i.1 → ch ⟨p, j⟩ = ch' ⟨p, j⟩)
    (hJ : ∀ j : (withGrindingP P r p.label).ChallengeIdx, j.1.1 = i.1.1 + 1 →
      J ⟨p, j⟩ = J' ⟨p, j⟩) :
    M.honestMsg prv x ch J p i = M.honestMsg prv x ch' J' p i := by
  unfold honestMsg
  rw [CausalProver.run_message_congr prv x p i hb ho]
  congr 1
  unfold nonceCounter
  split
  · split
    · rfl
    · exact hJ _ rfl
  · rfl

/-- **The transcript the compiled verifier checks at the challenges `ch` and the counters `J`**:
the honest message (`honestMsg`: the nonce of the counter) at every prover round, `prv`'s run
elsewhere. -/
def searchRun (ch : Chs (withGrindingP P r) t) (J : ChIdx (withGrindingP P r) t → ℕ) :
    FullTr (withGrindingP P r) t := fun p i =>
  if hd : (withGrindingP P r p.label).dir i = .P_to_V then M.honestMsg prv x ch J p ⟨i, hd⟩
  else prv.run x ch p i

/-- **At a prover round the search run is the honest message.** -/
theorem searchRun_message (ch : Chs (withGrindingP P r) t) (J : ChIdx (withGrindingP P r) t → ℕ)
    (p : t.Leaf) (i : (withGrindingP P r p.label).MessageIdx) :
    M.searchRun prv x ch J p i.1 = M.honestMsg prv x ch J p i := by
  unfold searchRun
  rw [dite_eq_left i.2]
  rfl

/-- **The challenges of the search run are `ch`**: it agrees with `prv`'s run at the challenge
rounds. -/
theorem challengesAre_searchRun (ch : Chs (withGrindingP P r) t)
    (J : ChIdx (withGrindingP P r) t → ℕ) :
    ChallengesAre (M.searchRun prv x ch J) ch := by
  show (M.searchRun prv x ch J).challenges = ch
  funext c
  have hd : ¬ (withGrindingP P r c.leaf.label).dir c.idx.1 = .P_to_V := by
    rw [c.idx.2]
    simp
  show M.searchRun prv x ch J c.leaf c.idx.1 = ch c
  rw [searchRun, dite_eq_right hd]
  exact congrFun (CausalProver.challenges_run prv x ch) c

/-- **The view of the search run** is the view of `prv`'s run with the nonces of the counters set
(`CausalViews.view_setNonces`). -/
theorem view_searchRun (MV : CausalViews P t) (ch : Chs (withGrindingP P r) t)
    (J : ChIdx (withGrindingP P r) t → ℕ) :
    (MV.withGrinding r).view (M.searchRun prv x ch J) =
      ((MV.withGrinding r).view (prv.run x ch)).setNonces (M.nonceCounter J) :=
  MV.view_setNonces _ ((M.challengesAre_searchRun prv x ch J).trans
      (CausalProver.challenges_run prv x ch).symm)
    fun p i => M.searchRun_message prv x ch J p i

/-- **The compiled verifier with grinding gives the search run the verdict of `prv`'s run**: it
reads the gates and the transcript without grinding, which no nonce changes
(`GrindRound.passes_setNonce`, `GrindRound.drop_setNonce`). -/
theorem verdict_searchRun (V : X → FullTr P t → Bool) (ch : Chs (withGrindingP P r) t)
    (J : ChIdx (withGrindingP P r) t → ℕ) :
    withGrindingV V r x (M.searchRun prv x ch J) = withGrindingV V r x (prv.run x ch) := by
  have hpass : (M.searchRun prv x ch J).GrindPasses ↔ (prv.run x ch).GrindPasses := by
    refine forall_congr' fun p => forall_congr' fun i => imp_congr_right fun _ => ?_
    unfold searchRun
    split
    · exact GrindRound.passes_setNonce _ _ _
    · exact Iff.rfl
  have hdrop : (M.searchRun prv x ch J).dropGrinding = (prv.run x ch).dropGrinding := by
    funext p i
    unfold FullTr.dropGrinding ProtocolSpec.Transcript.dropGrinding searchRun
    split
    · exact GrindRound.drop_setNonce _ _ _
    · rfl
  unfold withGrindingV
  rw [hdrop]
  congr 1
  exact decide_eq_decide.2 hpass

end HonestMsg

/-! ### The laws of the write functions -/

section WriteLaws

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {r : GrindRoles n}
  {t : SPTerm ι} {Mg : Merges t} {X : Type} {M : SPBCS Mg (withGrindingP P r) X k kN kS L e}

/-- **The laws of a family of write functions that the probability bound reads**
(`prob_sample_none_or_chOfW_mem_le`): the writes read the oracle only off the chain queries, and
each write function carries the nonce (`WritesNonce`). -/
structure WriteLaws (wrOf : (Query k kN kS L → Out k e) → M.WriteFn) : Prop where
  /-- The writes read the oracle only off the chain queries. -/
  congr_oracle : ∀ h₁ h₂ : Query k kN kS L → Out k e,
    (∀ a, ¬ SPBCS.IsChainQuery a → h₁ a = h₂ a) → wrOf h₁ = wrOf h₂
  /-- Each write function carries the nonce. -/
  writesNonce : ∀ h, WritesNonce (wrOf h)

/-- **The honest writes satisfy the laws of the probability bound.** -/
theorem honestWrite_writeLaws (G : Internal.GrindSearch M) (E : (j : ι) → (M.comp j).Encoder)
    (ν : M.Pos → MerkleSalt kN) : WriteLaws (SPBCS.honestWrite (M := M) E ν) where
  congr_oracle _ _ hq := honestWrite_congr_oracle E ν hq
  writesNonce h := honestWrite_writesNonce G E ν h

/-- **A fixed write function satisfies the laws of the probability bound** when it carries the
nonce. -/
theorem writeLaws_const {wr : M.WriteFn} (hwr : WritesNonce wr) :
    WriteLaws fun _ : Query k kN kS L → Out k e => wr where
  congr_oracle _ _ _ := rfl
  writesNonce _ := hwr

end WriteLaws

end GordieHowe.SPBCS

namespace GordieHowe.SPBCS

open GordieHowe.QROM GordieHowe.IOP IOP.SPTerm
open scoped ENNReal NNReal

variable {ι : Type} {k kN kS L e : ℕ} {t : SPTerm ι}

/-! ### Query slots -/

variable (n : ι → ℕ) (A : (p : t.Leaf) → Fin (n p.label) → ℕ) in
/-- **An attempt of a round**: a leaf, a round of its component and one of the round's `A p r`
attempts; the chain inputs of the honest prover (`QSlot.key`). -/
structure RoundAttempt where
  /-- The leaf. -/
  leaf : t.Leaf
  /-- The round of the leaf's component. -/
  round : Fin (n leaf.label)
  /-- The attempt. -/
  attempt : Fin (A leaf round)

namespace RoundAttempt

variable {n : ι → ℕ} {A : (p : t.Leaf) → Fin (n p.label) → ℕ}

/-- **The attempts of the rounds as a sigma type.** -/
def equivSigma : RoundAttempt n A ≃ Σ p : t.Leaf, Σ r : Fin (n p.label), Fin (A p r) where
  toFun a := ⟨a.leaf, a.round, a.attempt⟩
  invFun s := ⟨s.1, s.2.1, s.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (RoundAttempt n A) := Fintype.ofEquiv _ equivSigma.symm

instance : DecidableEq (RoundAttempt n A) := equivSigma.decidableEq

/-- **There are `∑ p, ∑ r, A p r` attempts.** -/
theorem card_eq : Fintype.card (RoundAttempt n A) = ∑ p : t.Leaf, ∑ r : Fin (n p.label), A p r := by
  rw [Fintype.card_congr equivSigma, Fintype.card_sigma]
  simp [Fintype.card_sigma]

end RoundAttempt

variable (Mg : Merges t) (n : ι → ℕ) (A : (p : t.Leaf) → Fin (n p.label) → ℕ) in
/-- **A query slot of the honest prover** with `A p r` attempts at round `r` of leaf `p`: the chain
input of attempt `a` of round `r` of leaf `p` (`key`), the stream point at its key (`xof`), the
final input of the branch of site `s` (`fin`). -/
inductive QSlot where
  /-- The chain input of attempt `a` of round `r` of leaf `p`. -/
  | key (p : t.Leaf) (r : Fin (n p.label)) (a : Fin (A p r))
  /-- The stream point at the key of attempt `a` of round `r` of leaf `p`. -/
  | xof (p : t.Leaf) (r : Fin (n p.label)) (a : Fin (A p r))
  /-- The final input of the branch of site `s`. -/
  | fin (s : Mg.Site)

namespace QSlot

variable {Mg : Merges t} {n : ι → ℕ} {A : (p : t.Leaf) → Fin (n p.label) → ℕ}

/-- **The query slots as a sum type**: chain inputs, stream points, final inputs. -/
def equivSum : QSlot Mg n A ≃ (RoundAttempt n A ⊕ RoundAttempt n A) ⊕ Mg.Site where
  toFun
    | key p r a => .inl (.inl ⟨p, r, a⟩)
    | xof p r a => .inl (.inr ⟨p, r, a⟩)
    | fin s => .inr s
  invFun
    | .inl (.inl a) => key a.leaf a.round a.attempt
    | .inl (.inr a) => xof a.leaf a.round a.attempt
    | .inr s => fin s
  left_inv u := by cases u <;> rfl
  right_inv a := by rcases a with (_ | _) | _ <;> rfl

instance : DecidableEq (QSlot Mg n A) := equivSum.decidableEq

instance : Fintype (QSlot Mg n A) := Fintype.ofEquiv _ equivSum.symm

/-- The observer of a slot: its leaf, or the sink of its site. -/
def obs : QSlot Mg n A → Mg.Obs
  | key p _ _ => .leaf p
  | xof p _ _ => .leaf p
  | fin s => .sink s

/-- **The order of a slot within its observer's step**: lexicographic in the round, the attempt
and the kind (a chain input before its stream point). -/
def sub : QSlot Mg n A → ℕ ×ₗ ℕ ×ₗ ℕ
  | key _ r a => toLex (r.1, toLex (a.1, 0))
  | xof _ r a => toLex (r.1, toLex (a.1, 1))
  | fin _ => toLex (0, toLex (0, 0))

/-- **A slot with a transcript query**: a chain input or a final input. -/
def IsTranscript : QSlot Mg n A → Prop
  | xof _ _ _ => False
  | _ => True

/-- **The key of a slot**: the step of its observer, then its order within the step. -/
def rank (u : QSlot Mg n A) : ℕ ×ₗ (ℕ ×ₗ ℕ ×ₗ ℕ) := toLex (u.obs.rank, u.sub)

/-- A slot whose observer is read by the observer of another has smaller key. -/
theorem rank_lt_of_reads {u v : QSlot Mg n A} (h : u.obs.Reads v.obs) : v.rank < u.rank :=
  Prod.Lex.toLex_lt_toLex.2 (.inl (Merges.Obs.rank_lt_of_reads h))

/-- Within one observer, a slot of smaller order has smaller key. -/
theorem rank_lt_of_sub_lt {u v : QSlot Mg n A} (ho : v.obs = u.obs) (h : v.sub < u.sub) :
    v.rank < u.rank :=
  Prod.Lex.toLex_lt_toLex.2 (.inr ⟨by rw [ho], h⟩)

/-- **A chain input comes before its stream point.** -/
theorem sub_key_lt_xof (p : t.Leaf) (r : Fin (n p.label)) (a : Fin (A p r)) :
    (key p r a : QSlot Mg n A).sub < (xof p r a : QSlot Mg n A).sub :=
  Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, Prod.Lex.toLex_lt_toLex.2 (.inr ⟨rfl, Nat.zero_lt_one⟩)⟩)

/-- **The stream points of an earlier round come before a chain input.** -/
theorem sub_xof_lt_key {p : t.Leaf} {r r' : Fin (n p.label)} (a : Fin (A p r)) (a' : Fin (A p r'))
    (h : r'.1 < r.1) : (xof p r' a' : QSlot Mg n A).sub < (key p r a : QSlot Mg n A).sub :=
  Prod.Lex.toLex_lt_toLex.2 (.inl h)

end QSlot

variable (Mg : Merges t) (n : ι → ℕ) (A : (p : t.Leaf) → Fin (n p.label) → ℕ)

/-- **The query slots in the prover's order**: sorted by key. -/
noncomputable def slots : List (QSlot Mg n A) :=
  (Finset.univ : Finset (QSlot Mg n A)).toList.mergeSort fun u v => decide (u.rank ≤ v.rank)

/-- The number of queries of the honest prover. -/
noncomputable def totalQ : ℕ := (slots Mg n A).length

variable {Mg n A}

/-- The position of a slot among the queries. -/
noncomputable def pos (u : QSlot Mg n A) : ℕ := (slots Mg n A).idxOf u

theorem mem_slots (u : QSlot Mg n A) : u ∈ slots Mg n A :=
  (List.mergeSort_perm _ _).mem_iff.2 (Finset.mem_toList.2 (Finset.mem_univ u))

theorem nodup_slots : (slots Mg n A).Nodup :=
  (List.mergeSort_perm _ _).nodup_iff.2 (Finset.nodup_toList _)

theorem sorted_slots : (slots Mg n A).Pairwise fun u v => decide (u.rank ≤ v.rank) = true :=
  List.pairwise_mergeSort (fun a b c hab hbc => by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact hab.trans hbc)
    (fun a b => by
      rcases le_total a.rank b.rank with h | h <;> simp [h]) _

theorem pos_lt (u : QSlot Mg n A) : pos u < totalQ Mg n A :=
  List.idxOf_lt_length_of_mem (mem_slots u)

theorem getElem_pos (u : QSlot Mg n A) : (slots Mg n A)[pos u]'(pos_lt u) = u :=
  List.getElem_idxOf (xs := slots Mg n A) (pos_lt u)

theorem getElem?_pos (u : QSlot Mg n A) : (slots Mg n A)[pos u]? = some u := by
  rw [List.getElem?_eq_getElem (pos_lt u), getElem_pos]

theorem pos_getElem {j : ℕ} (hj : j < totalQ Mg n A) : pos ((slots Mg n A)[j]'hj) = j :=
  List.Nodup.idxOf_getElem nodup_slots j hj

theorem pos_injective : Function.Injective (pos (Mg := Mg) (n := n) (A := A)) := fun u v h => by
  rw [← getElem_pos u, ← getElem_pos v]
  exact getElem_congr_idx h

/-- **A slot of smaller key comes earlier.** -/
theorem pos_lt_pos {u v : QSlot Mg n A} (h : u.rank < v.rank) : pos u < pos v := by
  rcases lt_trichotomy (pos u) (pos v) with hlt | heq | hgt
  · exact hlt
  · exact absurd (pos_injective heq ▸ h) (lt_irrefl _)
  · have := List.pairwise_iff_getElem.1 sorted_slots (pos v) (pos u) (pos_lt v) (pos_lt u) hgt
    rw [getElem_pos, getElem_pos, decide_eq_true_eq] at this
    exact absurd (lt_of_lt_of_le h this) (lt_irrefl _)

/-- The answer at position `j` of an answer list, a default where it is missing. -/
def ansAt (ws : List (Out k e)) (j : ℕ) : Out k e := (ws[j]?).getD SPBCS.defaultOut

/-- The first `m ≤ m'` queries of a strategy are distinct when the first `m'` are. -/
theorem nodup_qryList_of_le {A B : Type*} {q : ℕ → List B → (A → B) → A} {h : A → B} {m m' : ℕ}
    (hm : m ≤ m') (hnd : (qryList q h m').Nodup) : (qryList q h m).Nodup := by
  have : qryList q h m = (qryList q h m').take m := by
    simp only [qryList, ← List.map_take, List.take_range, Nat.min_eq_left hm]
  rw [this]
  exact hnd.sublist (List.take_sublist _ _)

theorem ansAt_ansList_of_le {q : ℕ → List (Out k e) → (Query k kN kS L → Out k e) → Query k kN kS L}
    {h : Query k kN kS L → Out k e} {m m' j : ℕ} (hm : m ≤ m') (hj : j < m) :
    ansAt (ansList q h m) j = ansAt (ansList q h m') j := by
  unfold ansAt
  rw [← take_ansList q h hm, List.getElem?_take, ite_eq_left hj]

section

variable {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] {ρ : GrindRoles n}
  {X : Type} (M : SPBCS Mg (withGrindingP P ρ) X k kN kS L e)

/-- **The query slots of the compiler's honest prover**: `roundAttempts p r` attempts at round `r`
of leaf `p`. -/
abbrev Slot : Type := QSlot Mg n M.roundAttempts

/-! ### The attempts from an answer list -/

/-- **The position of attempt `j` of challenge `c`**: the position of its stream point
(`QSlot.xof`), past the last query when `j` is no attempt. -/
noncomputable def posXA (c : ChIdx (withGrindingP P ρ) t) (j : ℕ) : ℕ :=
  if hj : j < M.attempts c then
    pos (QSlot.xof c.leaf c.idx.1 ⟨j, by rw [M.roundAttempts_chIdx]; exact hj⟩ : M.Slot)
  else totalQ Mg n M.roundAttempts

/-- **The position of an attempt is the position of its stream point.** -/
theorem posXA_of_lt (c : ChIdx (withGrindingP P ρ) t) {j : ℕ} (hj : j < M.attempts c) :
    M.posXA c j = pos (QSlot.xof c.leaf c.idx.1 ⟨j, by rw [M.roundAttempts_chIdx]; exact hj⟩ : M.Slot) :=
  dite_eq_left hj

theorem posXA_lt (c : ChIdx (withGrindingP P ρ) t) (j : Fin (M.attempts c)) :
    M.posXA c j < totalQ Mg n M.roundAttempts := by
  rw [M.posXA_of_lt c j.2]
  exact pos_lt _

/-- **Distinct attempts have distinct positions.** -/
theorem posXA_injective :
    Function.Injective fun s : (Σ c : ChIdx (withGrindingP P ρ) t, Fin (M.attempts c)) => M.posXA s.1 s.2 := by
  rintro ⟨⟨p, i⟩, j⟩ ⟨⟨p', i'⟩, j'⟩ he
  dsimp only at he
  rw [M.posXA_of_lt _ j.2, M.posXA_of_lt _ j'.2] at he
  obtain ⟨rfl, hi, hj⟩ := QSlot.xof.inj (pos_injective he)
  obtain rfl : i = i' := Subtype.ext (eq_of_heq hi)
  have hv := congrArg Fin.val (eq_of_heq hj)
  obtain rfl : j = j' := Fin.ext hv
  rfl

/-- **The attempts of challenge `c` read from the answers `ws`**: the answers at their stream
points (`posXA`). -/
noncomputable def attW (ws : List (Out k e)) (c : ChIdx (withGrindingP P ρ) t) (j : Fin (M.attempts c)) : Out k e :=
  ansAt ws (M.posXA c j)

/-- **The attempts of a challenge read the answers only at their stream points.** -/
theorem attW_congr {ws ws' : List (Out k e)} (c : ChIdx (withGrindingP P ρ) t)
    (h : ∀ a, ansAt ws (pos (QSlot.xof c.leaf c.idx.1 a : M.Slot)) =
      ansAt ws' (pos (QSlot.xof c.leaf c.idx.1 a : M.Slot))) :
    M.attW ws c = M.attW ws' c := funext fun j => by
  unfold attW
  rw [M.posXA_of_lt c j.2]
  exact h _

variable {M} (G : Internal.GrindSearch M)

/-- **The counter the honest search takes at challenge `c`** among the attempts read from the
answers `ws`: the first passing one (`okAt`), else the last (`searchIndex`;
`BasicTranscript::grind`, `lib/random/transcript.h:400-440`). -/
noncomputable def cntW (ws : List (Out k e)) (c : ChIdx (withGrindingP P ρ) t) : ℕ :=
  searchIndex (M.attempts c) fun j => G.okAt c (attemptSeq (M.attW ws c) j)

/-- **The stream of challenge `c` from the answers `ws`**: the attempt the honest search takes
(`searchOut`; `BasicTranscript::grind`, `lib/random/transcript.h:400-440`). -/
noncomputable def streamW (ws : List (Out k e)) (c : ChIdx (withGrindingP P ρ) t) : Out k e :=
  searchOut (G.okAt c) (M.attW ws c)

theorem cntW_lt (ws : List (Out k e)) (c : ChIdx (withGrindingP P ρ) t) : cntW G ws c < M.attempts c :=
  searchIndex_lt (M.attempts_pos c) _

/-- **The stream is the attempt at the counter.** -/
theorem streamW_eq_attW (ws : List (Out k e)) (c : ChIdx (withGrindingP P ρ) t) :
    streamW G ws c = M.attW ws c ⟨cntW G ws c, cntW_lt G ws c⟩ :=
  attemptSeq_of_lt _ (cntW_lt G ws c)

/-- **The search reads only the attempts.** -/
theorem streamW_congr {ws ws' : List (Out k e)} {c : ChIdx (withGrindingP P ρ) t} (h : M.attW ws c = M.attW ws' c) :
    streamW G ws c = streamW G ws' c := by
  unfold streamW
  rw [h]

theorem cntW_congr {ws ws' : List (Out k e)} {c : ChIdx (withGrindingP P ρ) t} (h : M.attW ws c = M.attW ws' c) :
    cntW G ws c = cntW G ws' c := by
  unfold cntW
  rw [h]

/-- **The counters of the chain input of attempt `a` of round `r` of leaf `p`**: those the search
takes (`cntW`), with the counter of round `r` of leaf `p` set to `a`. -/
noncomputable def slotCounters (ws : List (Out k e)) (p : t.Leaf) (r : Fin (n p.label)) (a : ℕ) :
    ChIdx (withGrindingP P ρ) t → ℕ := fun c =>
  if c.leaf = p ∧ c.idx.1.1 = r.1 then a else cntW G ws c

omit [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] in
/-- **Two challenges of the same leaf and round are equal.** -/
theorem chIdx_eq_of_round_eq {c d : ChIdx (withGrindingP P ρ) t} (hl : d.leaf = c.leaf) (hr : d.idx.1.1 = c.idx.1.1) :
    d = c := by
  obtain ⟨p, i⟩ := c
  obtain ⟨q, j⟩ := d
  dsimp only at hl hr
  subst hl
  obtain rfl : j = i := Subtype.ext (Fin.ext hr)
  rfl

/-- **The counters of attempt `j` at challenge `c`** are the counters the search takes with
`c`'s set to `j`. -/
theorem slotCounters_eq_update (ws : List (Out k e)) (c : ChIdx (withGrindingP P ρ) t) (j : ℕ) :
    slotCounters G ws c.leaf c.idx.1 j = Function.update (cntW G ws) c j := by
  funext d
  unfold slotCounters
  by_cases hd : d.leaf = c.leaf ∧ d.idx.1.1 = c.idx.1.1
  · rw [ite_eq_left hd, chIdx_eq_of_round_eq hd.1 hd.2, Function.update_self]
  · rw [ite_eq_right hd, Function.update_of_ne fun he => hd (by subst he; exact ⟨rfl, rfl⟩)]

/-- **The counters of the attempt the search takes** are the counters the search takes. -/
theorem slotCounters_cntW (ws : List (Out k e)) (c : ChIdx (withGrindingP P ρ) t) :
    slotCounters G ws c.leaf c.idx.1 (cntW G ws c) = cntW G ws := by
  rw [slotCounters_eq_update, Function.update_eq_self]

/-- **The challenges from the answers `ws`**: challenge `c` samples its stream (`streamW`; an
arbitrary value where the sampler rejects). -/
noncomputable def chOfW (ws : List (Out k e)) : Chs (withGrindingP P ρ) t := fun c =>
  (((M.comp c.leaf.label).sampler c.idx).sample (streamW G ws c).stream).getD
    ((M.comp c.leaf.label).sampler c.idx).default

/-! ### The prover's chains from an answer list -/

variable (prv : CausalProver (withGrindingP P ρ) t X) (x : X) (σ : FiatShamirSalt kS)

/-- **Round `r` of leaf `p`'s chain from the answers `ws` at the counters `J`**: the write of the
honest message (`honestMsg`) at the challenges from `ws`, or the digest of the stream of the
round's challenge. -/
noncomputable def itemW (wr : M.WriteFn) (ws : List (Out k e)) (J : ChIdx (withGrindingP P ρ) t → ℕ) (p : t.Leaf) (r : ℕ) :
    Item k (M.comp p.label).W :=
  if hr : r < n p.label then
    if hd : (withGrindingP P ρ p.label).dir ⟨r, hr⟩ = .P_to_V then
      .write ⟨⟨⟨r, hr⟩, hd⟩, wr p ⟨⟨r, hr⟩, hd⟩ (M.honestMsg prv x (chOfW G ws) J p ⟨⟨r, hr⟩, hd⟩)⟩
    else .absorb (streamW G ws ⟨p, (withGrindingP P ρ p.label).chIdx ⟨r, hr⟩ hd⟩).digest
  else .absorb fun _ => 0

/-- The first `r` items of leaf `p`'s chain from the answers `ws` at the counters `J`. -/
noncomputable def chainW (wr : M.WriteFn) (ws : List (Out k e)) (J : ChIdx (withGrindingP P ρ) t → ℕ) (p : t.Leaf) : ℕ → M.Items p
  | 0 => []
  | r + 1 => chainW wr ws J p r ++ [itemW G prv x wr ws J p r]

/-- **The full chains from the answers `ws`**, at the counters the search takes (`cntW`). -/
noncomputable def chsW (wr : M.WriteFn) (ws : List (Out k e)) : M.Chains := fun p =>
  chainW G prv x wr ws (cntW G ws) p (n p.label)

/-- The final digests from the answers `ws`: the digest of the answer at each final input. -/
noncomputable def fsW (ws : List (Out k e)) (s : Mg.Site) : Digest k :=
  (ansAt ws (pos (QSlot.fin s : M.Slot))).digest

/-- **The query at a slot** from the answers `ws` of the slots before it: the chain input of an
attempt encodes the round's content with the chains from `ws` and its own chain at the counters
of the attempt (`slotCounters`). -/
noncomputable def queryW (wr : M.WriteFn) (ws : List (Out k e)) : M.Slot → Query k kN kS L
  | .key p r a => .transcript (M.senc.encode (roundContent ⟨σ, x⟩ (chsW G prv x wr ws) (M.fsW ws) p
      (chainW G prv x wr ws (slotCounters G ws p r a) p r)))
  | .xof p r a => .xof (ansAt ws (pos (QSlot.key p r a : M.Slot))).digest σ
  | .fin s => .transcript (M.senc.encode (finalContent ⟨σ, x⟩ (chsW G prv x wr ws) (M.fsW ws) s))

/-- **The queries of a prover with write function `wrOf h`** as an adaptive strategy: query `j`
is the query at slot `j`. -/
noncomputable def strategy (wrOf : (Query k kN kS L → Out k e) → M.WriteFn) (j : ℕ)
    (ws : List (Out k e)) (h : Query k kN kS L → Out k e) : Query k kN kS L :=
  match (slots Mg n M.roundAttempts)[j]? with
  | some u => queryW G prv x σ (wrOf h) ws u
  | none => .xof (SPBCS.defaultOut (k := k) (e := e)).digest σ

/-! ### What the queries read -/

section Congr

variable (wr : M.WriteFn)

theorem length_chainW (ws : List (Out k e)) (J : ChIdx (withGrindingP P ρ) t → ℕ) (p : t.Leaf) :
    ∀ r, (chainW G prv x wr ws J p r).length = r
  | 0 => rfl
  | r + 1 => by simp [chainW, length_chainW ws J p r]

theorem chainW_getElem? (ws : List (Out k e)) (J : ChIdx (withGrindingP P ρ) t → ℕ) (p : t.Leaf) :
    ∀ r j, j < r → (chainW G prv x wr ws J p r)[j]? = some (itemW G prv x wr ws J p j)
  | 0, _, hj => absurd hj (Nat.not_lt_zero _)
  | r + 1, j, hj => by
    rw [chainW]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
    · rw [List.getElem?_append_left (by rw [length_chainW]; exact hj'),
        chainW_getElem? ws J p r j hj']
    · rw [List.getElem?_append_right (by rw [length_chainW]), length_chainW]
      simp

/-- **The item of a prover round is the write of the honest message.** -/
theorem itemW_message (ws : List (Out k e)) (J : ChIdx (withGrindingP P ρ) t → ℕ) (p : t.Leaf)
    (i : (withGrindingP P ρ p.label).MessageIdx) :
    itemW G prv x wr ws J p i.1.1 = .write ⟨i, wr p i (M.honestMsg prv x (chOfW G ws) J p i)⟩ := by
  unfold itemW
  rw [dite_eq_left i.1.2, dite_eq_left (show (withGrindingP P ρ p.label).dir ⟨i.1.1, i.1.2⟩ = .P_to_V from i.2)]
  rfl

/-- Chains from answers are well formed. -/
theorem chainWF_chainW (ws : List (Out k e)) (J : ChIdx (withGrindingP P ρ) t → ℕ) (p : t.Leaf) {r : ℕ}
    (hr : r ≤ n p.label) : chainWF (withGrindingP P ρ p.label) (chainW G prv x wr ws J p r) := by
  intro j hj
  rw [length_chainW] at hj
  have hget := chainW_getElem? G prv x wr ws J p r j hj
  rw [List.getElem?_eq_getElem (by rw [length_chainW]; exact hj)] at hget
  rw [Option.some_inj.1 hget]
  unfold itemW
  have hjn : j < n p.label := by omega
  rw [dite_eq_left hjn]
  by_cases hd : (withGrindingP P ρ p.label).dir ⟨j, hjn⟩ = .P_to_V
  · rw [dite_eq_left hd]
    rfl
  · rw [dite_eq_right hd]
    exact ⟨hjn, by cases h' : (withGrindingP P ρ p.label).dir ⟨j, hjn⟩ <;> simp_all⟩

/-- **The challenges from the answers read each challenge's attempts only.** -/
theorem chOfW_congr {ws ws' : List (Out k e)} {c : ChIdx (withGrindingP P ρ) t} (h : M.attW ws c = M.attW ws' c) :
    chOfW G ws c = chOfW G ws' c := by
  unfold chOfW
  rw [streamW_congr G h]

/-- **Leaf `p`'s first `r` items read the answers only at the attempts of the challenges of the
leaves before `p` and of `p`'s challenges before round `r`, and the counters only at `p`'s
challenges up to round `r`.** -/
theorem chainW_congr {ws ws' : List (Out k e)} {J J' : ChIdx (withGrindingP P ρ) t → ℕ} (p : t.Leaf)
    (hb : ∀ c : ChIdx (withGrindingP P ρ) t, c.leaf.Before p → M.attW ws c = M.attW ws' c) :
    ∀ r, (∀ j : (withGrindingP P ρ p.label).ChallengeIdx, j.1.1 < r → M.attW ws ⟨p, j⟩ = M.attW ws' ⟨p, j⟩) →
      (∀ j : (withGrindingP P ρ p.label).ChallengeIdx, j.1.1 ≤ r → J ⟨p, j⟩ = J' ⟨p, j⟩) →
      chainW G prv x wr ws J p r = chainW G prv x wr ws' J' p r
  | 0, _, _ => rfl
  | r + 1, ho, hJ => by
    rw [chainW, chainW, chainW_congr p hb r (fun j hj => ho j (by omega)) fun j hj => hJ j (by omega)]
    congr 2
    unfold itemW
    by_cases hr : r < n p.label
    · rw [dite_eq_left hr, dite_eq_left hr]
      by_cases hd : (withGrindingP P ρ p.label).dir ⟨r, hr⟩ = .P_to_V
      · rw [dite_eq_left hd, dite_eq_left hd]
        refine congrArg (fun m => (Item.write ⟨⟨⟨r, hr⟩, hd⟩, wr p ⟨⟨r, hr⟩, hd⟩ m⟩ :
          Item k (M.comp p.label).W)) (M.honestMsg_congr prv x p ⟨⟨r, hr⟩, hd⟩
            (fun c hc => chOfW_congr G (hb c hc)) (fun j hj => chOfW_congr G (ho j (by
              have : j.1.1 < r := hj
              omega))) fun j hj => hJ j ?_)
        have hj' : j.1.1 = r + 1 := hj
        omega
      · rw [dite_eq_right hd, dite_eq_right hd, streamW_congr G (ho _ (Nat.lt_succ_self r))]
    · rw [dite_eq_right hr, dite_eq_right hr]

/-- **The attempts of a challenge whose stream points come before `u` are read at answers before
`u`.** -/
theorem attW_congr_of_rank {ws ws' : List (Out k e)} {u : M.Slot}
    (hag : ∀ v : M.Slot, v.rank < u.rank → ansAt ws (pos v) = ansAt ws' (pos v)) (c : ChIdx (withGrindingP P ρ) t)
    (hc : ∀ a, (QSlot.xof c.leaf c.idx.1 a : M.Slot).rank < u.rank) :
    M.attW ws c = M.attW ws' c :=
  M.attW_congr c fun a => hag _ (hc a)

/-- **The query at a slot reads the answers only at the slots of smaller key.** -/
theorem queryW_congr {ws ws' : List (Out k e)} (u : M.Slot)
    (hag : ∀ v : M.Slot, v.rank < u.rank → ansAt ws (pos v) = ansAt ws' (pos v)) :
    queryW G prv x σ wr ws u = queryW G prv x σ wr ws' u := by
  -- the attempts of the challenges of the leaves the observer of `u` reads
  have hseen : ∀ c : ChIdx (withGrindingP P ρ) t, u.obs.Sees c.leaf → M.attW ws c = M.attW ws' c := fun c hc =>
    attW_congr_of_rank hag c fun _ => QSlot.rank_lt_of_reads hc
  -- the full chains of the leaves the observer of `u` reads
  have hchs : ∀ q : t.Leaf, u.obs.Sees q → chsW G prv x wr ws q = chsW G prv x wr ws' q := by
    intro q hq
    refine chainW_congr G prv x wr q (fun c hc => hseen c ?_) _ (fun j _ => hseen _ hq)
      fun j _ => cntW_congr G (hseen _ hq)
    show u.obs.Sees c.leaf
    cases hu : u.obs with
    | leaf p =>
      rw [hu] at hq
      exact hc.trans hq
    | sink s =>
      rw [hu] at hq
      exact Merges.sees_sink_of_before hq hc
  have hfs : ∀ s, Mg.Hides s u.obs → M.fsW ws s = M.fsW ws' s := fun s hs => by
    unfold fsW
    rw [hag _ (QSlot.rank_lt_of_reads (v := .fin s) hs)]
  cases u with
  | key p r a =>
    simp only [queryW, roundContent]
    rw [Merges.Obs.viewChains_congr (Merges.Obs.leaf p) fun q hq => hchs q hq.1,
      Merges.Obs.viewDs_congr (Merges.Obs.leaf p) hfs]
    -- the own chain: the attempts before round `r` and the counters up to it
    have hown : ∀ j : (withGrindingP P ρ p.label).ChallengeIdx, j.1.1 < r.1 →
        M.attW ws ⟨p, j⟩ = M.attW ws' ⟨p, j⟩ := fun j hj =>
      attW_congr_of_rank hag _ fun a' => QSlot.rank_lt_of_sub_lt rfl (QSlot.sub_xof_lt_key a a' hj)
    rw [chainW_congr G prv x wr p (fun c hc => hseen c hc) r hown fun j hj => ?_]
    unfold slotCounters
    by_cases hjr : j.1.1 = r.1
    · rw [ite_eq_left ⟨rfl, hjr⟩, ite_eq_left ⟨rfl, hjr⟩]
    · rw [ite_eq_right fun h => hjr h.2, ite_eq_right fun h => hjr h.2]
      exact cntW_congr G (hown j (by omega))
  | xof p r a =>
    simp only [queryW]
    rw [hag (.key p r a) (QSlot.rank_lt_of_sub_lt rfl (QSlot.sub_key_lt_xof p r a))]
  | fin s =>
    simp only [queryW, finalContent]
    rw [Merges.Obs.viewChains_congr (Merges.Obs.sink s) fun q hq => hchs q hq.1,
      Merges.Obs.viewDs_congr (Merges.Obs.sink s) hfs]

end Congr

/-! ### The answers -/

section Answers

variable (wrOf : (Query k kN kS L → Out k e) → M.WriteFn) (h : Query k kN kS L → Out k e)

/-- **The answers of a prover with write function `wrOf h`** to its queries against `h`. -/
noncomputable def answersW : List (Out k e) :=
  ansList (strategy G prv x σ wrOf) h (totalQ Mg n M.roundAttempts)

theorem strategy_pos (u : M.Slot) (ws : List (Out k e)) :
    strategy G prv x σ wrOf (pos u) ws h = queryW G prv x σ (wrOf h) ws u := by
  simp only [strategy, getElem?_pos]

/-- **The answer at a slot is the oracle at the slot's query**, computed from all answers. -/
theorem ansAt_answersW (u : M.Slot) :
    ansAt (answersW G prv x σ wrOf h) (pos u) =
      h (queryW G prv x σ (wrOf h) (answersW G prv x σ wrOf h) u) := by
  have hlt := pos_lt u
  have h1 : ansAt (answersW G prv x σ wrOf h) (pos u) =
      h (strategy G prv x σ wrOf (pos u) (ansList (strategy G prv x σ wrOf) h (pos u)) h) := by
    unfold ansAt answersW
    rw [List.getElem?_eq_getElem (by simp; exact hlt), getElem_ansList _ _ hlt]
    rfl
  rw [h1, strategy_pos]
  congr 1
  exact queryW_congr G prv x σ (wrOf h) u fun v hv => ansAt_ansList_of_le hlt.le (pos_lt_pos hv)

/-- **Attempt `j` of challenge `c` is the stream at the key of its chain input**: the oracle at
the stream point of the key of `c`'s leaf's chain before `c`, at the counters of the attempt
(`slotCounters`). -/
theorem attW_answersW (c : ChIdx (withGrindingP P ρ) t) (j : Fin (M.attempts c)) :
    M.attW (answersW G prv x σ wrOf h) c j =
      h (.xof (M.key h ⟨σ, x⟩ (chsW G prv x (wrOf h) (answersW G prv x σ wrOf h))
        (M.fsW (answersW G prv x σ wrOf h)) c.leaf
        (chainW G prv x (wrOf h) (answersW G prv x σ wrOf h)
          (slotCounters G (answersW G prv x σ wrOf h) c.leaf c.idx.1 j) c.leaf c.idx.1)) σ) := by
  unfold attW
  rw [M.posXA_of_lt c j.2, ansAt_answersW G prv x σ wrOf h (.xof _ _ _)]
  simp only [queryW]
  rw [ansAt_answersW G prv x σ wrOf h (.key _ _ _)]
  rfl

/-- **The stream of challenge `c` is the stream at the key of its chain input** at the counters
the search takes. -/
theorem streamW_answersW (c : ChIdx (withGrindingP P ρ) t) :
    streamW G (answersW G prv x σ wrOf h) c =
      h (.xof (M.key h ⟨σ, x⟩ (chsW G prv x (wrOf h) (answersW G prv x σ wrOf h))
        (M.fsW (answersW G prv x σ wrOf h)) c.leaf
        (chainW G prv x (wrOf h) (answersW G prv x σ wrOf h) (cntW G (answersW G prv x σ wrOf h))
          c.leaf c.idx.1)) σ) := by
  rw [streamW_eq_attW, attW_answersW, slotCounters_cntW G]

end Answers

/-! ### The verifier's chains -/

section Verifier

variable (wrOf : (Query k kN kS L → Out k e) → M.WriteFn) (h : Query k kN kS L → Out k e)
  (wr : M.Writes)
  (hw : ∀ p i, wr p i = wrOf h p i (M.honestMsg prv x (chOfW G (answersW G prv x σ wrOf h))
    (cntW G (answersW G prv x σ wrOf h)) p i))

/-- **The final digests from the answers solve their equation**, so they are the final digests
at the chains from the answers. -/
theorem finalsWith_chsW :
    M.finalsWith h ⟨σ, x⟩ (chsW G prv x (wrOf h) (answersW G prv x σ wrOf h)) =
      M.fsW (answersW G prv x σ wrOf h) :=
  (eq_finalsWith (M := M) (h := h) (ss := ⟨σ, x⟩) fun s => by
    unfold fsW finalStep
    rw [ansAt_answersW G prv x σ wrOf h (.fin s)]
    rfl).symm

include hw

/-- **The verifier's chain of a leaf at the chains and final digests from the answers** is the
prover's. -/
theorem chainWith_eq_chainW (p : t.Leaf) : ∀ r (hr : r ≤ n p.label),
    (M.comp p.label).chainWith (wr p) (M.key h ⟨σ, x⟩
      (chsW G prv x (wrOf h) (answersW G prv x σ wrOf h)) (M.fsW (answersW G prv x σ wrOf h)) p) σ h r hr =
      chainW G prv x (wrOf h) (answersW G prv x σ wrOf h) (cntW G (answersW G prv x σ wrOf h)) p r
  | 0, _ => rfl
  | r + 1, hr => by
    rw [ComponentModel.chainWith, chainW, chainWith_eq_chainW p r (by omega)]
    congr 2
    unfold ComponentModel.itemWith itemW
    rw [dite_eq_left (show r < n p.label by omega)]
    by_cases hd : (withGrindingP P ρ p.label).dir ⟨r, by omega⟩ = .P_to_V
    · rw [dite_eq_left hd, dite_eq_left hd]
      exact congrArg (fun w => (Item.write ⟨⟨⟨r, by omega⟩, hd⟩, w⟩ : Item k (M.comp p.label).W))
        (hw p _)
    · rw [dite_eq_right hd, dite_eq_right hd, streamW_answersW G prv x σ wrOf h ⟨p, (withGrindingP P ρ p.label).chIdx _ hd⟩]
      rfl

/-- **The verifier's chains on a proof carrying the writes of a prover** are the prover's, leaf by
leaf in causal order. -/
theorem chains_eq_chsW (p : t.Leaf) :
    M.chains h ⟨σ, x⟩ wr p = chsW G prv x (wrOf h) (answersW G prv x σ wrOf h) p := by
  induction p using (wellFounded_before t).induction with
  | _ p ih =>
    rw [chains_eq, leafChain_congr wr (chs' := chsW G prv x (wrOf h) (answersW G prv x σ wrOf h)) ih]
    unfold leafChain
    rw [finalsWith_chsW]
    exact chainWith_eq_chainW G prv x σ wrOf h wr hw p _ le_rfl

theorem chains_eq_chsW' :
    M.chains h ⟨σ, x⟩ wr = chsW G prv x (wrOf h) (answersW G prv x σ wrOf h) :=
  funext (chains_eq_chsW G prv x σ wrOf h wr hw)

/-- The verifier's final digests on such a proof are the prover's. -/
theorem finals_eq_fsW : M.finals h ⟨σ, x⟩ wr = M.fsW (answersW G prv x σ wrOf h) := by
  unfold finals
  rw [chains_eq_chsW' G prv x σ wrOf h wr hw, finalsWith_chsW]

/-- **The verifier's challenges on such a proof** are sampled from the streams the search
takes. -/
theorem chal_eq (c : ChIdx (withGrindingP P ρ) t) : M.chal h ⟨σ, x⟩ wr c =
    ((M.comp c.leaf.label).sampler c.idx).sample (streamW G (answersW G prv x σ wrOf h) c).stream := by
  unfold chal ComponentModel.chalWith
  rw [chains_eq_chsW' G prv x σ wrOf h wr hw, finals_eq_fsW G prv x σ wrOf h wr hw,
    chainWith_eq_chainW G prv x σ wrOf h wr hw, streamW_answersW]

theorem chV_eq : M.chV h ⟨σ, x⟩ wr = chOfW G (answersW G prv x σ wrOf h) := by
  funext c
  rw [chV, chal_eq G prv x σ wrOf h wr hw c]
  rfl

end Verifier

/-! ### The honest proof -/

section HonestProof

variable [∀ j i, Nonempty ((P j).Challenge i)]
variable (E : (j : ι) → (M.comp j).Encoder) (ν : M.Pos → MerkleSalt kN)
  (h : Query k kN kS L → Out k e)

/-- The answers to the honest prover's queries. -/
noncomputable def answers : List (Out k e) :=
  answersW G prv x σ (SPBCS.honestWrite (M := M) E ν) h

/-- The honest prover's chains. -/
noncomputable def honestChains : M.Chains :=
  chsW G prv x (SPBCS.honestWrite E ν h) (answers G prv x σ E ν h)

/-- The honest prover's challenges. -/
noncomputable def honestCh : Chs (withGrindingP P ρ) t := chOfW G (answers G prv x σ E ν h)

/-- **The honest prover's counters**: the counter the search takes at each challenge (`cntW`). -/
noncomputable def honestCnt : ChIdx (withGrindingP P ρ) t → ℕ := cntW G (answers G prv x σ E ν h)

/-- **The honest prover's message** of round `i` of leaf `p`: the honest message (`honestMsg`) at
the honest challenges and counters. Its write, its trees and its opened leaves are those of this
message. -/
noncomputable def honestMessage (p : t.Leaf) (i : (withGrindingP P ρ p.label).MessageIdx) :
    (withGrindingP P ρ p.label).Type i.1 :=
  M.honestMsg prv x (honestCh G prv x σ E ν h) (honestCnt G prv x σ E ν h) p i

variable {V : X → FullTr (withGrindingP P ρ) t → Bool} (Q : M.IOPQueries V x)

/-- The positions the honest prover opens. -/
noncomputable def honestPos : List M.Pos :=
  Q.pos (honestChains G prv x σ E ν h) (honestCh G prv x σ E ν h)

/-- The opened leaves of the honest prover, in the order of the positions. -/
noncomputable def honestLeaves : List (MerkleLeaf kN L) :=
  (honestPos G prv x σ E ν h Q).map fun q =>
    SPBCS.leafFn E ν q.leaf q.pos.msg (honestMessage G prv x σ E ν h q.leaf q.pos.msg)
      q.pos.tree q.pos.leaf

/-- **The honest non-interactive spBCS prover** for the query phase `Q`: the causal prover
`prv` compiled against `h` with the Merkle salts `ν` and the Fiat–Shamir salt `σ`: the salt, the
honest write of the honest message (`honestMessage`: the nonce of the counter the search takes at
a `nonce` role) of every prover round of every leaf at the challenges from the honest answers, the
opened leaves of the honest messages and the honest opening of every tree
(`MerkleFormat.path`). -/
noncomputable def Internal.prove : M.NIProof where
  salt := σ
  writes p i := SPBCS.honestWrite E ν h p i (honestMessage G prv x σ E ν h p i)
  leaves := honestLeaves G prv x σ E ν h Q
  paths τ := M.opening.path h ((M.comp τ.leaf.label).nLeaves τ.tree.msg τ.tree.tree)
    ((M.openedIn τ (honestPos G prv x σ E ν h Q) (honestLeaves G prv x σ E ν h Q)).map Prod.fst)
    (SPBCS.leafFn E ν τ.leaf τ.tree.msg
      (honestMessage G prv x σ E ν h τ.leaf τ.tree.msg) τ.tree.tree)

omit [∀ j i, Nonempty ((P j).Challenge i)] in
theorem chains_prove :
    M.chains h ⟨σ, x⟩ (Internal.prove G prv x σ E ν h Q).writes = honestChains G prv x σ E ν h :=
  chains_eq_chsW' G prv x σ _ h _ fun _ _ => rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] in
theorem chV_prove :
    M.chV h ⟨σ, x⟩ (Internal.prove G prv x σ E ν h Q).writes = honestCh G prv x σ E ν h :=
  chV_eq G prv x σ _ h _ fun _ _ => rfl

omit [∀ j i, Nonempty ((P j).Challenge i)] in
theorem chal_prove (c : ChIdx (withGrindingP P ρ) t) :
    M.chal h ⟨σ, x⟩ (Internal.prove G prv x σ E ν h Q).writes c =
      ((M.comp c.leaf.label).sampler c.idx).sample (streamW G (answers G prv x σ E ν h) c).stream :=
  chal_eq G prv x σ (SPBCS.honestWrite E ν) h _ (fun _ _ => rfl) c

/-- **The honest proof is accepted** when every challenge's sampler accepts its stream and the
composite verifier accepts the search run (`searchRun`: `prv`'s run with the searched nonces) at
the challenges and counters from the honest answers. -/
theorem accepts_prove
    (hs : ∀ c : ChIdx (withGrindingP P ρ) t, (((M.comp c.leaf.label).sampler c.idx).sample
      (streamW G (answers G prv x σ E ν h) c).stream).isSome)
    (hV : V x (M.searchRun prv x (honestCh G prv x σ E ν h) (honestCnt G prv x σ E ν h)) = true) :
    M.Accepts h x (Internal.prove G prv x σ E ν h Q) Q := by
  classical
  set π := Internal.prove G prv x σ E ν h Q with hπ
  have hl : M.chains h ⟨π.salt, x⟩ π.writes = honestChains G prv x σ E ν h :=
    chains_prove G prv x σ E ν h Q
  have hc : M.chV h ⟨π.salt, x⟩ π.writes = honestCh G prv x σ E ν h := chV_prove G prv x σ E ν h Q
  have hpos : Q.pos (M.chains h ⟨π.salt, x⟩ π.writes) (M.chV h ⟨π.salt, x⟩ π.writes) =
      honestPos G prv x σ E ν h Q := by
    rw [hl, hc]
    rfl
  let f : M.Pos → MerkleLeaf kN L := fun q =>
    SPBCS.leafFn E ν q.leaf q.pos.msg (honestMessage G prv x σ E ν h q.leaf q.pos.msg)
      q.pos.tree q.pos.leaf
  have hleaves : π.leaves = (honestPos G prv x σ E ν h Q).map f := rfl
  refine ⟨fun c => by
    rw [show M.chal h ⟨π.salt, x⟩ π.writes c = _ from chal_prove G prv x σ E ν h Q c]
    exact hs c, ?_, ?_, ?_⟩
  · rw [hpos, hleaves, List.length_map]
  · intro τ hτ
    rw [hpos] at hτ ⊢
    obtain ⟨p, ⟨i, τ₀⟩⟩ := τ
    set ps := honestPos G prv x σ E ν h Q
    have hop := M.openedIn_map f ⟨p, ⟨i, τ₀⟩⟩ ps
    have hsel : ∀ q ∈ ps.filter (fun q => decide (q.treeOf = (⟨p, ⟨i, τ₀⟩⟩ : M.Tree))),
        q.treeOf = ⟨p, ⟨i, τ₀⟩⟩ := fun q hq => by simpa using (List.mem_filter.1 hq).2
    have hroot : (M.comp p.label).rootOf i (π.writes p i) τ₀ =
        MerkleTree.root h ((M.comp p.label).nLeaves i τ₀)
          (SPBCS.leafFn E ν p i (honestMessage G prv x σ E ν h p i) τ₀) := by
      exact (E p.label).rootOf_write _ _ _ _
    have hpath : π.paths ⟨p, ⟨i, τ₀⟩⟩ = M.opening.path h ((M.comp p.label).nLeaves i τ₀)
        ((M.openedIn ⟨p, ⟨i, τ₀⟩⟩ ps (ps.map f)).map Prod.fst)
        (SPBCS.leafFn E ν p i (honestMessage G prv x σ E ν h p i) τ₀) := rfl
    unfold SPBCS.checkTree
    rw [hroot, hpath, hleaves, hop]
    simp only [List.map_map]
    refine M.opening.check_path h ?_ ?_ ?_ ?_
    · refine List.Nodup.map_on (fun q hq q' hq' he =>
        SPBCS.Pos.eq_of_treeOf_eq M (hsel q hq) (hsel q' hq') he)
        ((Q.pos_nodup _ _).filter _)
    · intro j hj
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hj
      obtain ⟨p', ⟨i', τ', j'⟩⟩ := q
      obtain ⟨rfl, he⟩ := SPBCS.Tree.mk.inj (hsel _ hq)
      obtain ⟨rfl, he⟩ := TreeIdx.mk.inj (eq_of_heq he)
      obtain rfl := eq_of_heq he
      exact j'.2
    · obtain ⟨q, hq, hqτ⟩ := List.mem_map.1 (List.mem_dedup.1 hτ)
      exact List.ne_nil_of_mem (List.mem_map.2 ⟨q, List.mem_filter.2 ⟨hq, by simpa using hqτ⟩, rfl⟩)
    · refine List.forall₂_map_left_iff.2 (List.forall₂_map_right_iff.2 (List.forall₂_same.2 ?_))
      intro q hq
      obtain ⟨p', ⟨i', τ', j'⟩⟩ := q
      obtain ⟨rfl, he⟩ := SPBCS.Tree.mk.inj (hsel _ hq)
      obtain ⟨rfl, he⟩ := TreeIdx.mk.inj (eq_of_heq he)
      obtain rfl := eq_of_heq he
      rfl
  · let vw : M.Views := fun p i τ₀ =>
      ⟨fun _ => none, fun j =>
        some (SPBCS.leafFn E ν p i (honestMessage G prv x σ E ν h p i) τ₀ j)⟩
    rw [hleaves, ← hpos]
    refine Q.verdict_of_accept _ _ vw
      (M.searchRun prv x (M.chV h ⟨π.salt, x⟩ π.writes) (honestCnt G prv x σ E ν h)) _
      (fun p i => ⟨_, chains_getElem?_message (M := M) (h := h) (ss := ⟨π.salt, x⟩) π.writes p i⟩) ?_
      (M.challengesAre_searchRun prv x _ _) ?_
      (by rw [hc]; exact hV)
    · intro p i w hw
      have h2 := chains_getElem?_message (M := M) (h := h) (ss := ⟨π.salt, x⟩) π.writes p i
      rw [hw] at h2
      have hw' : w = π.writes p i :=
        eq_of_heq (Sigma.mk.inj (Item.write.inj (Option.some_inj.1 h2))).2
      subst hw'
      rw [hc]
      rw [searchRun_message]
      exact ((E p.label).msg_write _ _ _ _ fun τ₀ j =>
        ⟨ν ⟨p, ⟨i, τ₀, j⟩⟩, by simp [vw, SPBCS.leafFn_val, honestMessage]⟩).symm
    · rw [hpos]
      exact List.forall₂_map_right_iff.2 (List.forall₂_same.2 fun q _ => rfl)

end HonestProof

/-! ### Distinct transcript queries -/

section Distinct

variable (wr : M.WriteFn)

/-- **The content of a chain input from answers is well formed.** -/
theorem wf_roundContent (ws : List (Out k e)) (J : ChIdx (withGrindingP P ρ) t → ℕ) (p : t.Leaf)
    (r : Fin (n p.label)) :
    (roundContent (M := M) ⟨σ, x⟩ (chsW G prv x wr ws) (M.fsW ws) p
      (chainW G prv x wr ws J p r)).WF n fun j => chainWF (withGrindingP P ρ j) := by
  unfold roundContent
  exact .round (Content.viewWF_view _ (fun q _ => chainWF_chainW G prv x wr ws _ q le_rfl)
    (fun q _ => length_chainW G prv x wr ws _ q _) _) (chainWF_chainW G prv x wr ws J p r.2.le)
    (by rw [length_chainW]; exact r.2)

/-- **The content of a final input from answers is well formed.** -/
theorem wf_finalContent (ws : List (Out k e)) (s : Mg.Site) :
    (finalContent (M := M) ⟨σ, x⟩ (chsW G prv x wr ws) (M.fsW ws) s).WF n
      fun j => chainWF (withGrindingP P ρ j) := by
  unfold finalContent
  exact .final (Content.viewWF_view _ (fun q _ => chainWF_chainW G prv x wr ws _ q le_rfl)
    (fun q _ => length_chainW G prv x wr ws _ q _) _)

/-- **Distinct attempts of a round have distinct chains**: a challenge with more than one attempt
follows a prover round with a `nonce nb` role (`attempts_eq`), whose messages at the two attempts
carry the nonces of their counters (`honestMsg`, `nonceCounter_of_succ`); a write function that
carries the nonce (`hwr`) keeps them apart (`GrindRound.eq_of_sameNonce_setNonce`). -/
theorem eq_of_chainW_slotCounters_eq (hwr : WritesNonce wr) {ws ws' : List (Out k e)}
    {p : t.Leaf} {r : Fin (n p.label)} {a a' : Fin (M.roundAttempts p r)}
    (he : chainW G prv x wr ws (slotCounters G ws p r a) p r =
      chainW G prv x wr ws' (slotCounters G ws' p r a') p r) : a = a' := by
  by_cases hd : (withGrindingP P ρ p.label).dir r = .P_to_V
  · have h1 : M.roundAttempts p r = 1 := dite_eq_left hd
    exact Fin.ext (by have := a.2; have := a'.2; omega)
  set c : ChIdx (withGrindingP P ρ) t := ⟨p, (withGrindingP P ρ p.label).chIdx r hd⟩ with hc
  have hrc : M.roundAttempts p r = M.attempts c := dite_eq_right hd
  rcases M.attempts_eq c with h1 | ⟨i, nb, hir, hrole, hA⟩
  · exact Fin.ext (by have := a.2; have := a'.2; omega)
  · have hir' : i.1.1 + 1 = r.1 := hir
    -- the items of the nonce round
    have hget : (chainW G prv x wr ws (slotCounters G ws p r a) p r)[i.1.1]? =
        (chainW G prv x wr ws' (slotCounters G ws' p r a') p r)[i.1.1]? := by rw [he]
    rw [chainW_getElem? G prv x wr ws _ p r i.1.1 (by omega),
      chainW_getElem? G prv x wr ws' _ p r i.1.1 (by omega), itemW_message, itemW_message] at hget
    have hw := eq_of_heq (Sigma.mk.inj (Item.write.inj (Option.some_inj.1 hget))).2
    have hm := hwr p i _ _ hw
    have hcnt : ∀ (ws₀ : List (Out k e)) (a₀ : ℕ),
        M.nonceCounter (slotCounters G ws₀ p r a₀) p i = a₀ := fun ws₀ a₀ => by
      rw [M.nonceCounter_of_succ _ c i hir]
      exact ite_eq_left ⟨rfl, rfl⟩
    simp only [honestMsg, hcnt] at hm
    have ha : a.1 < 256 ^ nb := hA ▸ hrc ▸ a.2
    have ha' : a'.1 < 256 ^ nb := hA ▸ hrc ▸ a'.2
    exact Fin.ext (GrindRound.eq_of_sameNonce_setNonce hrole ha ha' hm)

/-- **Distinct transcript slots have distinct queries**, whatever answers they read: their
contents are well formed and differ in their kind, leaf, site or number of own items, and two
attempts of one round differ in the nonce before it (`eq_of_chainW_slotCounters_eq`). -/
theorem eq_of_queryW_eq (hwr : WritesNonce wr) {ws ws' : List (Out k e)} {u v : M.Slot}
    (hu : u.IsTranscript) (hv : v.IsTranscript)
    (he : queryW G prv x σ wr ws u = queryW G prv x σ wr ws' v) : u = v := by
  cases u with
  | xof => exact hu.elim
  | key p r a =>
    cases v with
    | xof => exact hv.elim
    | key p' r' a' =>
      have hc := M.senc.encode_injective (wf_roundContent G prv x σ wr ws _ p r)
        (wf_roundContent G prv x σ wr ws' _ p' r') (Query.transcript.inj he)
      unfold roundContent at hc
      obtain ⟨-, rfl, -, -, hown⟩ := Content.round.inj hc
      have hown := eq_of_heq hown
      have hl := congrArg List.length hown
      rw [length_chainW, length_chainW] at hl
      obtain rfl : r = r' := Fin.ext hl
      rw [eq_of_chainW_slotCounters_eq G prv x wr hwr hown]
    | fin s' =>
      have hc := M.senc.encode_injective (wf_roundContent G prv x σ wr ws _ p r)
        (wf_finalContent G prv x σ wr ws' s') (Query.transcript.inj he)
      unfold roundContent finalContent at hc
      cases hc
  | fin s =>
    cases v with
    | xof => exact hv.elim
    | key p' r' a' =>
      have hc := M.senc.encode_injective (wf_finalContent G prv x σ wr ws s)
        (wf_roundContent G prv x σ wr ws' _ p' r') (Query.transcript.inj he)
      unfold roundContent finalContent at hc
      cases hc
    | fin s' =>
      have hc := M.senc.encode_injective (wf_finalContent G prv x σ wr ws s)
        (wf_finalContent G prv x σ wr ws' s') (Query.transcript.inj he)
      unfold finalContent at hc
      obtain ⟨-, rfl, -, -⟩ := Content.final.inj hc
      rfl

end Distinct

/-! ### The probability bound -/

section Bound

variable (wrOf : (Query k kN kS L → Out k e) → M.WriteFn)

theorem isChainQuery_strategy (j : ℕ) (ws : List (Out k e)) (h : Query k kN kS L → Out k e) :
    SPBCS.IsChainQuery (strategy G prv x σ wrOf j ws h) := by
  unfold strategy
  split
  · rename_i u _
    cases u <;> trivial
  · trivial

theorem strategy_congr_oracle (hwr : WriteLaws wrOf)
    (j : ℕ) (ws : List (Out k e)) (h₁ h₂ : Query k kN kS L → Out k e)
    (hq : ∀ a, ¬ SPBCS.IsChainQuery a → h₁ a = h₂ a) :
    strategy G prv x σ wrOf j ws h₁ = strategy G prv x σ wrOf j ws h₂ := by
  simp only [strategy]
  rw [hwr.congr_oracle _ _ hq]

variable (M) in
/-- The position of a chain input. -/
noncomputable def posK (a : RoundAttempt n M.roundAttempts) : ℕ :=
  pos (QSlot.key a.leaf a.round a.attempt : M.Slot)

/-- Distinct chain inputs have distinct positions. -/
theorem posK_injective : Function.Injective M.posK := fun a b he => by
  obtain ⟨p, r, a⟩ := a
  obtain ⟨p', r', a'⟩ := b
  obtain ⟨rfl, hr, ha⟩ := QSlot.key.inj (pos_injective he)
  obtain rfl := eq_of_heq hr
  obtain rfl := eq_of_heq ha
  rfl

/-- **A key collision between the chain inputs `a` and `b`**: `a` comes first, the queries
through `b` are distinct, and the answers to the two chain inputs have the same digest. -/
def KeyColl (h : Query k kN kS L → Out k e) (a b : RoundAttempt n M.roundAttempts) : Prop :=
  M.posK a < M.posK b ∧
    (qryList (strategy G prv x σ wrOf) h (M.posK b + 1)).Nodup ∧
    (ansAt (ansList (strategy G prv x σ wrOf) h (M.posK b + 1)) (M.posK b)).digest =
      (ansAt (ansList (strategy G prv x σ wrOf) h (M.posK b + 1)) (M.posK a)).digest

/-- **If a prover's queries repeat, two chain inputs collide**: transcript queries never repeat
(`eq_of_queryW_eq`), so the first repeat is a stream query at the digest of an earlier chain
input's answer. -/
theorem exists_keyColl_of (hwr : WriteLaws wrOf) (h : Query k kN kS L → Out k e)
    (hnd : ¬ (qryList (strategy G prv x σ wrOf) h (totalQ Mg n M.roundAttempts)).Nodup) :
    ∃ a b, KeyColl G prv x σ wrOf h a b := by
  set q := strategy G prv x σ wrOf
  obtain ⟨j, hj, hnd', hmem⟩ := exists_first_dup h (totalQ Mg n M.roundAttempts) hnd
  obtain ⟨i, hi, hqi⟩ := List.mem_map.1 hmem
  rw [List.mem_range] at hi
  obtain ⟨u, rfl⟩ : ∃ u : M.Slot, pos u = j := ⟨_, pos_getElem hj⟩
  obtain ⟨v, rfl⟩ : ∃ v : M.Slot, pos v = i := ⟨_, pos_getElem (lt_trans hi hj)⟩
  change q (pos v) _ h = q (pos u) _ h at hqi
  simp only [q, strategy_pos] at hqi
  have hne : v ≠ u := fun he => by
    rw [he] at hi
    exact lt_irrefl _ hi
  have hinj := hwr.writesNonce h
  cases u with
  | key p r a =>
    cases v with
    | xof => cases hqi
    | _ => exact absurd (eq_of_queryW_eq G prv x σ _ hinj (by trivial) (by trivial) hqi) hne
  | fin s =>
    cases v with
    | xof => cases hqi
    | _ => exact absurd (eq_of_queryW_eq G prv x σ _ hinj (by trivial) (by trivial) hqi) hne
  | xof p r a =>
    cases v with
    | key => cases hqi
    | fin => cases hqi
    | xof p' r' a' =>
      obtain ⟨hd, -⟩ := Query.xof.inj hqi
      have hku : pos (QSlot.key p r a : M.Slot) < pos (QSlot.xof p r a : M.Slot) :=
        pos_lt_pos (QSlot.rank_lt_of_sub_lt rfl (QSlot.sub_key_lt_xof p r a))
      have hkv : pos (QSlot.key p' r' a' : M.Slot) < pos (QSlot.xof p' r' a' : M.Slot) :=
        pos_lt_pos (QSlot.rank_lt_of_sub_lt rfl (QSlot.sub_key_lt_xof p' r' a'))
      rw [ansAt_ansList_of_le hi.le hkv] at hd
      have hab : (⟨p, r, a⟩ : RoundAttempt n M.roundAttempts) ≠ ⟨p', r', a'⟩ := fun he => by
        obtain ⟨rfl, hr, ha⟩ := RoundAttempt.mk.inj he
        obtain rfl := eq_of_heq hr
        obtain rfl := eq_of_heq ha
        exact hne rfl
      have hpk : M.posK ⟨p, r, a⟩ ≠ M.posK ⟨p', r', a'⟩ := fun he => hab (posK_injective he)
      rcases lt_or_gt_of_ne hpk with hlt | hlt
      · refine ⟨⟨p, r, a⟩, ⟨p', r', a'⟩, hlt, ?_⟩
        simp only [posK] at hlt ⊢
        refine ⟨nodup_qryList_of_le (by omega) hnd', ?_⟩
        rw [ansAt_ansList_of_le (j := pos (QSlot.key p' r' a' : M.Slot))
            (m' := pos (QSlot.xof p r a : M.Slot)) (by omega) (Nat.lt_succ_self _),
          ansAt_ansList_of_le (j := pos (QSlot.key p r a : M.Slot))
            (m' := pos (QSlot.xof p r a : M.Slot)) (by omega) (by omega)]
        exact hd
      · refine ⟨⟨p', r', a'⟩, ⟨p, r, a⟩, hlt, ?_⟩
        simp only [posK] at hlt ⊢
        refine ⟨nodup_qryList_of_le (by omega) hnd', ?_⟩
        rw [ansAt_ansList_of_le (j := pos (QSlot.key p r a : M.Slot))
            (m' := pos (QSlot.xof p r a : M.Slot)) (by omega) (Nat.lt_succ_self _),
          ansAt_ansList_of_le (j := pos (QSlot.key p' r' a' : M.Slot))
            (m' := pos (QSlot.xof p r a : M.Slot)) (by omega) (by omega)]
        exact hd.symm

/-- A key collision of two given chain inputs has probability at most `2^(-8k)`. -/
theorem prob_keyColl_le (hwr : WriteLaws wrOf) (a b : RoundAttempt n M.roundAttempts) :
    Pr[h ← (Query k kN kS L → Out k e) : KeyColl G prv x σ wrOf h a b] ≤ 1 / 2 ^ (8 * k) := by
  classical
  by_cases hlt : M.posK a < M.posK b
  · let ev : (Fin (M.posK b + 1) → Out k e) → Prop := fun v =>
      (v ⟨M.posK b, by omega⟩).digest = (v ⟨M.posK a, by omega⟩).digest
    calc _ ≤ Pr[h ← (Query k kN kS L → Out k e) :
          (qryList (strategy G prv x σ wrOf) h (M.posK b + 1)).Nodup ∧
          ev fun j => (ansList (strategy G prv x σ wrOf) h
            (M.posK b + 1))[j.1]'(by rw [length_ansList]; exact j.2)] :=
          QROM.probUniform_mono fun h ⟨_, hnd, he⟩ => by
            refine ⟨hnd, ?_⟩
            unfold ansAt at he
            rw [List.getElem?_eq_getElem (by simp), List.getElem?_eq_getElem (by simp; omega)] at he
            simpa [ev] using he
      _ ≤ Pr[v ← (Fin (M.posK b + 1) → Out k e) : ev v] :=
          prob_nodup_ansList_le (fun j ws h => isChainQuery_strategy G prv x σ wrOf j ws h)
            (strategy_congr_oracle G prv x σ wrOf hwr) _ ev
      _ ≤ _ := SPBCS.prob_digest_eq_le (by simp [Fin.ext_iff]; omega)
  · rw [probUniform_eq_zero fun h hk => hlt hk.1]
    simp

/-- **A prover's queries repeat with probability at most the key-collision bound**
(`keyCollisionBound`, over the `keyCount` chain inputs, `sum_roundAttempts`), for write functions
with the laws of the bound (`WriteLaws`): a repeat is a key collision of two chain inputs
(`exists_keyColl_of`). -/
theorem prob_not_nodup_le (hwr : WriteLaws wrOf) :
    Pr[h ← (Query k kN kS L → Out k e) :
        ¬ (qryList (strategy G prv x σ wrOf) h (totalQ Mg n M.roundAttempts)).Nodup] ≤
      M.keyCollisionBound := by
  classical
  set T : Finset (RoundAttempt n M.roundAttempts) := Finset.univ
  have hT : T.card = M.keyCount := by
    rw [Finset.card_univ, RoundAttempt.card_eq, M.sum_roundAttempts]
  calc _ ≤ Pr[h ← (Query k kN kS L → Out k e) : ∃ s : ↥(T.powersetCard 2), ∃ a ∈ s.1, ∃ b ∈ s.1,
        KeyColl G prv x σ wrOf h a b] :=
        QROM.probUniform_mono fun h hh => by
          obtain ⟨a, b, hk⟩ := exists_keyColl_of G prv x σ wrOf hwr h hh
          have hab : a ≠ b := fun he => by
            subst he
            exact lt_irrefl _ hk.1
          exact ⟨⟨{a, b}, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, Finset.card_pair hab⟩⟩,
            a, by simp, b, by simp, hk⟩
    _ ≤ ∑ s : ↥(T.powersetCard 2), Pr[h ← (Query k kN kS L → Out k e) : ∃ a ∈ s.1, ∃ b ∈ s.1,
        KeyColl G prv x σ wrOf h a b] := probUniform_exists_le _
    _ ≤ ∑ s : ↥(T.powersetCard 2), (1 : ℝ≥0∞) / 2 ^ (8 * k) := Finset.sum_le_sum fun s _ => by
        obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 s.2).2
        rw [hs]
        by_cases hlt : M.posK a < M.posK b
        · refine (QROM.probUniform_mono fun h hh => ?_).trans (prob_keyColl_le G prv x σ wrOf hwr a b)
          obtain ⟨c, hc, d, hd, hk⟩ := hh
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
          rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
          · exact absurd hk.1 (lt_irrefl _)
          · exact hk
          · exact absurd hk.1 (lt_asymm hlt)
          · exact absurd hk.1 (lt_irrefl _)
        · refine (QROM.probUniform_mono fun h hh => ?_).trans (prob_keyColl_le G prv x σ wrOf hwr b a)
          obtain ⟨c, hc, d, hd, hk⟩ := hh
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc hd
          rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
          · exact absurd hk.1 (lt_irrefl _)
          · exact absurd hk.1 hlt
          · exact hk
          · exact absurd hk.1 (lt_irrefl _)
    _ = M.keyCollisionBound := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, Finset.card_powersetCard, hT,
          keyCollisionBound, SPBCS.keyCollision, nsmul_eq_mul, ENNReal.div_eq_inv_mul,
          ENNReal.div_eq_inv_mul, mul_one, mul_comm]

/-! #### The attempts are uniform -/

variable (M) in
/-- **The attempts read from an answer vector**: attempt `j` of challenge `c` is the answer at
its stream point (`posXA`). -/
noncomputable def attOf (a : Fin (totalQ Mg n M.roundAttempts) → Out k e) (c : ChIdx (withGrindingP P ρ) t)
    (j : Fin (M.attempts c)) : Out k e :=
  a ⟨M.posXA c j, M.posXA_lt c j⟩

/-- **The attempts of a uniform answer vector are uniform**: their stream points are distinct
(`posXA_injective`). -/
theorem prob_attOf_eq (ev : ((c : ChIdx (withGrindingP P ρ) t) → Fin (M.attempts c) → Out k e) → Prop) :
    Pr[a ← (Fin (totalQ Mg n M.roundAttempts) → Out k e) : ev (M.attOf a)] =
      Pr[v ← ((c : ChIdx (withGrindingP P ρ) t) → Fin (M.attempts c) → Out k e) : ev v] := by
  classical
  let φ : (Σ c : ChIdx (withGrindingP P ρ) t, Fin (M.attempts c)) ↪ Fin (totalQ Mg n M.roundAttempts) :=
    ⟨fun s => ⟨M.posXA s.1 s.2, M.posXA_lt s.1 s.2⟩, fun s s' he =>
      M.posXA_injective (congrArg Fin.val he)⟩
  calc _ = Pr[g ← ((Σ c : ChIdx (withGrindingP P ρ) t, Fin (M.attempts c)) → Out k e) : ev (Sigma.curry g)] :=
        probUniform_comp_embedding φ fun g => ev (Sigma.curry g)
    _ = _ := QROM.probUniform_equiv (Equiv.piCurry fun _ _ => Out k e) ev

/-- **A passing attempt of the honest search is rejected by the sampler at most as often as a
uniform stream** (`prob_searchOut_pass_none_le`, `GrindRound.WordSplit.card_reject_le`). -/
theorem prob_search_reject_le (c : ChIdx (withGrindingP P ρ) t) :
    Pr[w ← (Fin (M.attempts c) → Out k e) : G.okAt c (searchOut (G.okAt c) w) = true ∧
        ((M.comp c.leaf.label).sampler c.idx).sample (searchOut (G.okAt c) w).stream = none] ≤
      ((M.comp c.leaf.label).sampler c.idx).rejectionProb :=
  (prob_searchOut_pass_none_le (M.attempts_pos c) (G.okAt c) _
    (G.card_okAt_reject_le c)).trans_eq
    (QROM.probUniform_equiv Out.streamEquiv
      fun s => ((M.comp c.leaf.label).sampler c.idx).sample s = none)

/-- **The search test is the gate on the sampled challenge**: a stream the sampler reads as `ch`
passes `okAt c` exactly when `ch` passes its gate (`GrindRound.WordSplit.test_iff`). -/
theorem okAt_eq_passes (c : ChIdx (withGrindingP P ρ) t) (y : Out k e) (ch : c.Challenge)
    (hs : ((M.comp c.leaf.label).sampler c.idx).sample y.stream = some ch) :
    G.okAt c y = decide ((c.role ρ).Passes (X := (P c.leaf.label).Type c.idx.1) ch) :=
  Bool.eq_iff_iff.2 ((G.okAt_iff c y ch hs).trans decide_eq_true_iff.symm)

omit [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)] in
/-- **Every challenge passes its gate exactly when every gate of the composite challenges
passes.** -/
theorem forall_passes_iff (ch : Chs (withGrindingP P ρ) t) :
    (∀ c : ChIdx (withGrindingP P ρ) t,
      decide ((c.role ρ).Passes (X := (P c.leaf.label).Type c.idx.1) (ch c)) = true) ↔
      ch.GrindPasses :=
  ⟨fun h c => @of_decide_eq_true _ (withGrindingP.decPasses _ _ _) (h (c.withGrinding ρ)),
    fun h c => decide_eq_true (h c.dropGrinding)⟩

variable [∀ j i, Nonempty ((P j).Challenge i)]

/-- **The honest search fails at challenge `c` with probability at most `searchFailureAt c`**: it
fails exactly when all attempts fail the test (`prob_searchOut_fail`), each with the probability
`1 − passProb` that a uniform challenge fails its gate (`GrindRound.WordSplit.prob_test_false`,
`GrindRound.prob_passes`). -/
theorem prob_search_fail_le (c : ChIdx (withGrindingP P ρ) t) :
    Pr[w ← (Fin (M.attempts c) → Out k e) : G.okAt c (searchOut (G.okAt c) w) = false] ≤
      M.searchFailureAt c := by
  refine le_of_eq ?_
  rw [prob_searchOut_fail (M.attempts_pos c), G.prob_okAt_false]
  exact (c.role ρ).one_sub_passProb_pow_searchAttempts _

open Classical in
/-- **The honest search dominates the search law**: for write functions with the laws of the
bound (`WriteLaws`), over a uniform oracle the probability that the honest search fails at some
challenge, that some sampler rejects the stream the search takes, or that the challenges from the
answers lie in `B`, is at most `completenessError ε = ε + overrun + keyCollisionBound +
searchFailure`, when `B` has probability at most `ε` at the search law (`hε`). The four terms:
distinct queries make the attempts uniform (`prob_not_nodup_le`, `prob_attOf_eq`); the search
fails at a challenge with probability `searchFailureAt` (`prob_search_fail_le`); a passing stream
is rejected at most as often as a uniform one (`prob_search_reject_le`); passing streams give
challenges dominated by uniform challenges conditioned on the gates (`prob_search_sample_le`),
which is the search law (`prob_grindPasses_and`). -/
theorem prob_sample_none_or_chOfW_mem_le (hwr : WriteLaws wrOf) (B : Chs (withGrindingP P ρ) t → Prop) {ε : ℝ≥0∞}
    (hε : (searchLaw ρ t).toOuterMeasure {ch | B ch} ≤ ε) :
    Pr[h ← (Query k kN kS L → Out k e) :
        (∃ c : ChIdx (withGrindingP P ρ) t, G.okAt c (streamW G (answersW G prv x σ wrOf h) c) = false) ∨
        (∃ c : ChIdx (withGrindingP P ρ) t, ((M.comp c.leaf.label).sampler c.idx).sample
          (streamW G (answersW G prv x σ wrOf h) c).stream = none) ∨
        B (chOfW G (answersW G prv x σ wrOf h))] ≤
      M.completenessError ε := by
  classical
  set N := totalQ Mg n M.roundAttempts
  set q := strategy G prv x σ wrOf
  have hdom : ∀ j ws h, SPBCS.IsChainQuery (q j ws h) := fun j ws h =>
    isChainQuery_strategy G prv x σ wrOf j ws h
  have hloc : ∀ j ws (h₁ h₂ : Query k kN kS L → Out k e),
      (∀ a, ¬ SPBCS.IsChainQuery a → h₁ a = h₂ a) → q j ws h₁ = q j ws h₂ :=
    strategy_congr_oracle G prv x σ wrOf hwr
  let vec : (Query k kN kS L → Out k e) → Fin N → Out k e := fun h j =>
    (ansList q h N)[j.1]'(by simp)
  -- the streams the search takes among the attempts `v`
  let so : ((c : ChIdx (withGrindingP P ρ) t) → Fin (M.attempts c) → Out k e) → ChIdx (withGrindingP P ρ) t → Out k e :=
    fun v c => searchOut (G.okAt c) (v c)
  have hso : ∀ h c, streamW G (answersW G prv x σ wrOf h) c = so (M.attOf (vec h)) c := by
    intro h c
    show searchOut (G.okAt c) (M.attW _ c) = searchOut (G.okAt c) (M.attOf (vec h) c)
    congr 1
    funext j
    simp only [attW, attOf, vec, ansAt, answersW]
    rw [List.getElem?_eq_getElem (by simp; exact M.posXA_lt c j)]
    rfl
  let G1 : ((c : ChIdx (withGrindingP P ρ) t) → Fin (M.attempts c) → Out k e) → Prop := fun v =>
    ∃ c, G.okAt c (so v c) = false
  let G2 : ((c : ChIdx (withGrindingP P ρ) t) → Fin (M.attempts c) → Out k e) → Prop := fun v =>
    ∃ c, G.okAt c (so v c) = true ∧
      ((M.comp c.leaf.label).sampler c.idx).sample (so v c).stream = none
  let G3 : ((c : ChIdx (withGrindingP P ρ) t) → Fin (M.attempts c) → Out k e) → Prop := fun v =>
    (∀ c, G.okAt c (so v c) = true ∧
      (((M.comp c.leaf.label).sampler c.idx).sample (so v c).stream).isSome) ∧
    B fun c => (((M.comp c.leaf.label).sampler c.idx).sample (so v c).stream).getD
      ((M.comp c.leaf.label).sampler c.idx).default
  have hcover : ∀ h, ((∃ c : ChIdx (withGrindingP P ρ) t, G.okAt c (streamW G (answersW G prv x σ wrOf h) c) = false) ∨
        (∃ c : ChIdx (withGrindingP P ρ) t, ((M.comp c.leaf.label).sampler c.idx).sample
          (streamW G (answersW G prv x σ wrOf h) c).stream = none) ∨
        B (chOfW G (answersW G prv x σ wrOf h))) →
      ¬ (qryList q h N).Nodup ∨ ((qryList q h N).Nodup ∧ G1 (M.attOf (vec h))) ∨
        ((qryList q h N).Nodup ∧ G2 (M.attOf (vec h))) ∨
        ((qryList q h N).Nodup ∧ G3 (M.attOf (vec h))) := by
    intro h hv
    simp only [hso] at hv
    by_cases hnd : (qryList q h N).Nodup
    · right
      by_cases hok : ∀ c, G.okAt c (so (M.attOf (vec h)) c) = true
      · right
        by_cases hs : ∀ c, (((M.comp c.leaf.label).sampler c.idx).sample
            (so (M.attOf (vec h)) c).stream).isSome
        · right
          refine ⟨hnd, fun c => ⟨hok c, hs c⟩, ?_⟩
          rcases hv with ⟨c, hc⟩ | ⟨c, hc⟩ | hB
          · exact absurd (hok c) (by rw [hc]; exact Bool.false_ne_true)
          · exact absurd (hs c) (by rw [hc]; exact Bool.false_ne_true)
          · convert hB using 1
            funext c
            simp only [chOfW, hso]
        · left
          push Not at hs
          obtain ⟨c, hc⟩ := hs
          exact ⟨hnd, c, hok c, Option.not_isSome_iff_eq_none.1 hc⟩
      · left
        push Not at hok
        obtain ⟨c, hc⟩ := hok
        exact ⟨hnd, c, Bool.eq_false_iff.2 hc⟩
    · exact Or.inl hnd
  have hnodup : ∀ ev : ((c : ChIdx (withGrindingP P ρ) t) → Fin (M.attempts c) → Out k e) → Prop,
      Pr[h ← (Query k kN kS L → Out k e) : (qryList q h N).Nodup ∧ ev (M.attOf (vec h))] ≤
        Pr[v ← ((c : ChIdx (withGrindingP P ρ) t) → Fin (M.attempts c) → Out k e) : ev v] :=
    fun ev => (prob_nodup_ansList_le hdom hloc N fun a => ev (M.attOf a)).trans_eq (M.prob_attOf_eq ev)
  have h1 : Pr[v ← ((c : ChIdx (withGrindingP P ρ) t) → Fin (M.attempts c) → Out k e) : G1 v] ≤
      M.searchFailure :=
    (probUniform_exists_le _).trans (Finset.sum_le_sum fun c _ => by
      refine (probUniform_pi_apply (β := fun c => Fin (M.attempts c) → Out k e) c
        fun w => G.okAt c (searchOut (G.okAt c) w) = false).trans_le ?_
      exact prob_search_fail_le G c)
  have h2 : Pr[v ← ((c : ChIdx (withGrindingP P ρ) t) → Fin (M.attempts c) → Out k e) : G2 v] ≤ M.overrun :=
    (probUniform_exists_le _).trans (Finset.sum_le_sum fun c _ => by
      refine (probUniform_pi_apply (β := fun c => Fin (M.attempts c) → Out k e) c
        fun w => G.okAt c (searchOut (G.okAt c) w) = true ∧
          ((M.comp c.leaf.label).sampler c.idx).sample (searchOut (G.okAt c) w).stream = none).trans_le ?_
      exact prob_search_reject_le G c)
  have h3 : Pr[v ← ((c : ChIdx (withGrindingP P ρ) t) → Fin (M.attempts c) → Out k e) : G3 v] ≤ ε :=
    prob_search_sample_le M.attempts M.attempts_pos G.okAt
      (fun c => (M.comp c.leaf.label).sampler c.idx)
      (fun c ch => decide ((c.role ρ).Passes (X := (P c.leaf.label).Type c.idx.1) ch))
      (okAt_eq_passes G) B (by
        simp only [forall_passes_iff]
        rw [prob_grindPasses_and]
        gcongr)
  calc _ ≤ Pr[h ← (Query k kN kS L → Out k e) : ¬ (qryList q h N).Nodup ∨
        ((qryList q h N).Nodup ∧ G1 (M.attOf (vec h))) ∨
        ((qryList q h N).Nodup ∧ G2 (M.attOf (vec h))) ∨
        ((qryList q h N).Nodup ∧ G3 (M.attOf (vec h)))] := QROM.probUniform_mono hcover
    _ ≤ M.keyCollisionBound + (M.searchFailure + (M.overrun + ε)) :=
        (probUniform_or_le _ _).trans (add_le_add (prob_not_nodup_le G prv x σ wrOf hwr)
          ((probUniform_or_le _ _).trans (add_le_add ((hnodup G1).trans h1)
            ((probUniform_or_le _ _).trans (add_le_add ((hnodup G2).trans h2)
              ((hnodup G3).trans h3))))))
    _ = M.completenessError ε := by
        rw [completenessError]
        ring

end Bound

variable [∀ j i, Nonempty ((P j).Challenge i)]

open Classical in
/-- **The fixed-statement bound at the search law** (the step of
`prob_not_accepts_prove_le`): over a uniform oracle, the honest proof of a causal prover `prv` of
the protocol with grinding is rejected with probability at most `completenessError ε` when the
verifier with grinding rejects the run of `prv` with probability at most `ε` at the search law. -/
theorem prob_not_accepts_prove_searchLaw_le (E : (j : ι) → (M.comp j).Encoder)
    (ν : M.Pos → MerkleSalt kN) {V : X → FullTr P t → Bool}
    (Q : M.IOPQueries (withGrindingV V ρ) x) {ε : ℝ≥0∞}
    (hε : (searchLaw ρ t).toOuterMeasure {ch | withGrindingV V ρ x (prv.run x ch) ≠ true} ≤ ε) :
    Pr[h ← (Query k kN kS L → Out k e) : ¬ M.Accepts h x (Internal.prove G prv x σ E ν h Q) Q] ≤
      M.completenessError ε := by
  refine le_trans (QROM.probUniform_mono fun h hv => ?_)
    (prob_sample_none_or_chOfW_mem_le G prv x σ (SPBCS.honestWrite E ν)
      (honestWrite_writeLaws G E ν) (fun ch => withGrindingV V ρ x (prv.run x ch) ≠ true) hε)
  right
  by_contra hc
  push Not at hc
  obtain ⟨hs, hV⟩ := hc
  refine hv (accepts_prove G prv x σ E ν h Q (fun c => Option.isSome_iff_ne_none.2 (hs c)) ?_)
  rw [verdict_searchRun]
  exact hV

/-- **Completeness of the spBCS compiler for a fixed statement** (paper `thm:bcs-complete`
(1)): over a uniform oracle, the honest proof of the causal prover `prv` with grinding, with any
Merkle salts `ν` and Fiat–Shamir salt `σ`, is rejected with probability at most
`completenessError ε = ε + overrun + keyCollisionBound + searchFailure`, when the composite
verifier rejects the run of `prv` with probability at most `ε` at uniform challenges (`hε`; at the
search law the verifier with grinding rejects no more often, `CausalProver.searchLaw_reject_le`).

The proof device that the headline `prob_not_accepts_prove_le` at a grinding instantiates. -/
theorem Internal.prob_not_accepts_prove_le (prv : CausalProver P t X) (E : (j : ι) → (M.comp j).Encoder)
    (ν : M.Pos → MerkleSalt kN) {V : X → FullTr P t → Bool}
    (Q : M.IOPQueries (withGrindingV V ρ) x) {ε : ℝ≥0∞}
    (hε : Pr[ch ← Chs P t : V x (prv.run x ch) ≠ true] ≤ ε) :
    Pr[h ← (Query k kN kS L → Out k e) :
        ¬ M.Accepts h x (Internal.prove G (prv.withGrinding ρ) x σ E ν h Q) Q] ≤
      M.completenessError ε :=
  prob_not_accepts_prove_searchLaw_le G (prv.withGrinding ρ) x σ E ν Q
    ((prv.searchLaw_reject_le V ρ x).trans hε)

end


/-! ### The model with grinding: its encoders and its search -/

namespace ComponentModel

variable {m : ℕ} {P : ProtocolSpec m} [∀ i, Fintype (P.Challenge i)]
  [∀ i, DecidableEq (P.Challenge i)] {C : ComponentModel P k kN L e} {r : Fin m → GrindRound}

/-- **The encoder of the component with grinding**: the base columns of the message without
grinding, and the base write of the message without grinding with the message's nonce
(`GrindRound.map`). The C++ commits the columns before the search and writes the nonce to the
transcript (`lib/ligero/ligero_prover.h:587-598`, `lib/random/transcript.h:400-440`). -/
def Encoder.withGrinding (E : C.Encoder) (r : Fin m → GrindRound) (S : C.GrindSplits r) :
    (C.withGrinding r S).Encoder where
  cols i msg τ ℓ := E.cols ⟨i.1, i.2⟩ ((r i.1).drop (X := P.Type i.1) msg) τ ℓ
  write i msg rts := (r i.1).map (fun x => E.write ⟨i.1, i.2⟩ x rts) msg
  rootOf_write i msg rts τ :=
    (congrArg (fun w => C.rootOf ⟨i.1, i.2⟩ w τ) (GrindRound.drop_map (r i.1) _ msg)).trans
      (E.rootOf_write ⟨i.1, i.2⟩ _ rts τ)
  msg_write i msg rts vw h :=
    (GrindRound.map_map (r i.1) _ _ msg).trans
      (GrindRound.map_eq_self (r i.1) _ msg (E.msg_write ⟨i.1, i.2⟩ _ rts vw h))

end ComponentModel

section Inhabited

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  {t : SPTerm ι} {Mg : Merges t} {X : Type} {M : SPBCS Mg P X k kN kS L e}

/-- **The non-interactive proofs of a model with encoders are inhabited** once its IOP has a full
transcript: the transcript's writes at the all-zero roots and salt, with no opening. -/
theorem nonempty_niProof (E : (j : ι) → (M.comp j).Encoder) [Nonempty (FullTr P t)] :
    Nonempty M.NIProof :=
  have tr : FullTr P t := Classical.arbitrary _
  ⟨⟨fun _ => 0, fun p i => (E p.label).write i (tr p i.1) fun _ => 0, [], fun _ => []⟩⟩

end Inhabited

section WithGrinding

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [hF : ∀ j i, Fintype ((P j).Challenge i)] [hD : ∀ j i, DecidableEq ((P j).Challenge i)]
  {t : SPTerm ι} {Mg : Merges t} {X : Type} (M : SPBCS Mg P X k kN kS L e) (ρ : GrindRoles n)
  (S : M.Grinding ρ)

/-- **The search of the model with grinding**: each challenge read with its word first
(`GrindRound.wordSplit_sampler`), each message read back with the write's nonce
(`ComponentModel.withGrinding_nonce_msg`). -/
def grindSearch : Internal.GrindSearch (M.withGrinding ρ S) where
  split j i := @GrindRound.wordSplit_sampler k e (ρ j i.1) ((P j).Challenge ⟨i.1, i.2⟩)
    (hF j ⟨i.1, i.2⟩) (hD j ⟨i.1, i.2⟩) (S.split j ⟨i.1, i.2⟩) ((M.comp j).sampler ⟨i.1, i.2⟩)
  nonce_msg j i w vw vw' := (M.comp j).withGrinding_nonce_msg (ρ j) (S.split j) i w vw vw'

/-- **The encoders of the model with grinding** (`ComponentModel.Encoder.withGrinding`). -/
def encodersWithGrinding (E : (j : ι) → (M.comp j).Encoder) :
    (j : ι) → ((M.withGrinding ρ S).comp j).Encoder :=
  fun j => (E j).withGrinding (ρ j) (S.split j)

/-- **The columns of the encoders with grinding ignore the nonce**: they are the base columns of
the message without grinding (`GrindRound.drop_setNonce`). -/
theorem colsIgnoreNonce_withGrinding (E : (j : ι) → (M.comp j).Encoder) :
    ColsIgnoreNonce (M := M.withGrinding ρ S) (M.encodersWithGrinding ρ S E) := by
  intro j i c msg τ ℓ
  exact congrArg (fun m => (E j).cols ⟨i.1, i.2⟩ m τ ℓ)
    (GrindRound.drop_setNonce (ρ j i.1) (X := (P j).Type i.1) c msg)

variable {M ρ} in
/-- **The compiled proof at a grinding** (paper `prot:generalized-bcs`; ethSTARK v1.2 §6.3): the
compiled proof `Internal.prove` of the compiled model `S.model` at its honest search (`grindSearch`), the
causal prover `prv` with grinding (`CausalProver.withGrinding`), the encoders `E` with grinding
(`encodersWithGrinding`), the Merkle salts `ν` at the positions without grinding
(`Pos.dropGrinding`) and the query phase `Q` with grinding (`IOPQueries.withGrinding`). -/
noncomputable abbrev Grinding.prove (prv : CausalProver P t X) (x : X) (σ : FiatShamirSalt kS)
    (E : (j : ι) → (M.comp j).Encoder) (ν : M.Pos → MerkleSalt kN)
    (h : Query k kN kS L → Out k e) {V : X → FullTr P t → Bool} (Q : M.IOPQueries V x) :
    S.model.NIProof :=
  SPBCS.Internal.prove (M.grindSearch ρ S) (prv.withGrinding ρ) x σ (M.encodersWithGrinding ρ S E)
    (ν ∘ Pos.dropGrinding) h (Q.withGrinding ρ S)

end WithGrinding

/-- **The completeness error of a grinding**: `completenessError` of its compiled model `S.model` at the completeness error `εc` of the IOP. -/
noncomputable abbrev Grinding.completenessError {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
    [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
    {t : SPTerm ι} {Mg : Merges t} {X : Type} {M : SPBCS Mg P X k kN kS L e} {ρ : GrindRoles n}
    (S : M.Grinding ρ) (εc : ℝ≥0∞) : ℝ≥0∞ :=
  S.model.completenessError εc

section GrindingCompleteness

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)}
  [∀ j i, Fintype ((P j).Challenge i)] [∀ j i, DecidableEq ((P j).Challenge i)]
  [∀ j i, Nonempty ((P j).Challenge i)] {t : SPTerm ι} {Mg : Merges t} {X : Type}
  {M : SPBCS Mg P X k kN kS L e} {ρ : GrindRoles n} (S : M.Grinding ρ)

open Classical in
/-- **Completeness of the spBCS compiler for a fixed statement** (paper `thm:bcs-complete`(1)):
over a uniform oracle, the compiled proof `S.prove` of the causal prover `prv`, the compiled
grinding prover of `S.model = M.withGrinding ρ S` (ethSTARK v1.2 §6.3; ArkLib PR #1807,
`withGrinding`), with any Merkle salts `ν` and Fiat–Shamir salt `σ`, is rejected by the query
phase with grinding with probability at most `S.completenessError ε`, when the composite verifier
rejects the run of `prv` with probability at most `ε` at uniform challenges (`hε`). -/
@[headline]
theorem prob_not_accepts_prove_le (prv : CausalProver P t X) (x : X) (σ : FiatShamirSalt kS)
    (E : (j : ι) → (M.comp j).Encoder) (ν : M.Pos → MerkleSalt kN) {V : X → FullTr P t → Bool}
    (Q : M.IOPQueries V x) {ε : ℝ≥0∞} (hε : Pr[ch ← Chs P t : V x (prv.run x ch) ≠ true] ≤ ε) :
    Pr[h ← (Query k kN kS L → Out k e) :
        ¬ S.model.Accepts h x (S.prove prv x σ E ν h Q) (Q.withGrinding ρ S)] ≤
      S.completenessError ε :=
  Internal.prob_not_accepts_prove_le (M.grindSearch ρ S) x σ prv (M.encodersWithGrinding ρ S E)
    (ν ∘ Pos.dropGrinding) (Q.withGrinding ρ S) hε

end GrindingCompleteness

end GordieHowe.SPBCS
