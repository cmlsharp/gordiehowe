-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.CausalGrind

/-!
# The honest search of a ground point

The honest prover of a ground point (`lib/random/transcript.h` at v2-grind f34e391a7,
`BasicTranscript::grind`, line 423) tries the counters `j = 0, 1, …, N − 1` (`N = 2^(8 nb)`,
line 456) and takes the least one whose attempt passes the test. When none passes the C++ search
returns none; the model's prover then keeps the last attempt, whose test fails, so the verifier
rejects.

* `searchIndex N ok`: the least `j < N` with `ok j`, else the last attempt `N − 1` (`0` at
  `N ≤ 1`). `searchIndex_one`: a single attempt is attempt `0`.
* `searchAt N ok f`: the value `f j` of the attempt `j = searchIndex N (ok ∘ f)` and `j`.
* `nonceOf_injective`: counters below `256^nb` have distinct nonces.
-/

@[expose] public section

namespace GordieHowe.IOP

/-! ## The counter the search takes -/

/-- **The counter the honest search takes** among the attempts `0, …, N − 1` with outcomes `ok`:
the least `j < N` with `ok j` (`BasicTranscript::grind`, `lib/random/transcript.h` at v2-grind
f34e391a7, line 423), else the last attempt `N − 1` (`0` at `N ≤ 1`). -/
def searchIndex : ℕ → (ℕ → Bool) → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | N + 2, ok => if ok 0 then 0 else searchIndex (N + 1) (fun j => ok (j + 1)) + 1

@[simp] theorem searchIndex_zero (ok : ℕ → Bool) : searchIndex 0 ok = 0 := rfl

/-- **A single attempt is attempt `0`.** -/
@[simp] theorem searchIndex_one (ok : ℕ → Bool) : searchIndex 1 ok = 0 := rfl

theorem searchIndex_add_two (N : ℕ) (ok : ℕ → Bool) :
    searchIndex (N + 2) ok = if ok 0 then 0 else searchIndex (N + 1) (fun j => ok (j + 1)) + 1 :=
  rfl

/-- **The counter is an attempt**: at most `N − 1`. -/
theorem searchIndex_le : ∀ (N : ℕ) (ok : ℕ → Bool), searchIndex N ok ≤ N - 1
  | 0, _ => le_rfl
  | 1, _ => le_rfl
  | N + 2, ok => by
    rw [searchIndex_add_two]
    split_ifs
    · exact Nat.zero_le _
    · have := searchIndex_le (N + 1) (fun j => ok (j + 1))
      omega

/-- The counter is below `N` when there is an attempt. -/
theorem searchIndex_lt {N : ℕ} (hN : 0 < N) (ok : ℕ → Bool) : searchIndex N ok < N := by
  have := searchIndex_le N ok
  omega

/-- **The attempts before the counter fail.** -/
theorem searchIndex_min : ∀ (N : ℕ) (ok : ℕ → Bool) (j : ℕ), j < searchIndex N ok → ok j = false
  | 0, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | 1, _, j, hj => absurd hj (Nat.not_lt_zero _)
  | N + 2, ok, j, hj => by
    rw [searchIndex_add_two] at hj
    split_ifs at hj with h0
    · exact absurd hj (Nat.not_lt_zero _)
    · rcases j with _ | j
      · simpa using h0
      · exact searchIndex_min (N + 1) (fun j => ok (j + 1)) j (by omega)

/-- **The counter passes, or it is the last attempt.** -/
theorem searchIndex_ok_or : ∀ (N : ℕ) (ok : ℕ → Bool),
    ok (searchIndex N ok) = true ∨ searchIndex N ok = N - 1
  | 0, _ => .inr rfl
  | 1, _ => .inr rfl
  | N + 2, ok => by
    rw [searchIndex_add_two]
    split_ifs with h0
    · exact .inl h0
    · rcases searchIndex_ok_or (N + 1) (fun j => ok (j + 1)) with h | h
      · exact .inl h
      · exact .inr (by omega)

/-- **The search reads only the outcomes of the attempts.** -/
theorem searchIndex_congr : ∀ {N : ℕ} {ok ok' : ℕ → Bool}, (∀ j < N, ok j = ok' j) →
    searchIndex N ok = searchIndex N ok'
  | 0, _, _, _ => rfl
  | 1, _, _, _ => rfl
  | N + 2, ok, ok', h => by
    rw [searchIndex_add_two, searchIndex_add_two, h 0 (by omega),
      searchIndex_congr (N := N + 1) fun j hj => h (j + 1) (by omega)]

/-- **The counter is the least passing attempt, or the last one**: `j` is the counter iff it is
an attempt, every attempt before it fails, and it passes or is the last. -/
theorem searchIndex_eq_iff {N : ℕ} (hN : 0 < N) (ok : ℕ → Bool) (j : ℕ) :
    searchIndex N ok = j ↔ j < N ∧ (∀ i < j, ok i = false) ∧ (ok j = true ∨ j = N - 1) := by
  constructor
  · rintro rfl
    exact ⟨searchIndex_lt hN ok, searchIndex_min N ok, searchIndex_ok_or N ok⟩
  · rintro ⟨hjN, hlt, hok⟩
    have hle := searchIndex_le N ok
    rcases lt_trichotomy (searchIndex N ok) j with h | h | h
    · rcases searchIndex_ok_or N ok with h' | h'
      · rw [hlt _ h] at h'
        exact absurd h' (by simp)
      · omega
    · exact h
    · rcases hok with h' | h'
      · rw [searchIndex_min N ok j h] at h'
        exact absurd h' (by simp)
      · omega

/-! ## The attempt the search takes -/

/-- **The attempt the honest search takes**: the value `f j` of the attempt
`j = searchIndex N (ok ∘ f)` and the counter `j` (the attempt of `BasicTranscript::grind`,
`lib/random/transcript.h` at v2-grind f34e391a7, line 443). -/
def searchAt {β : Type*} (N : ℕ) (ok : β → Bool) (f : ℕ → β) : β × ℕ :=
  (f (searchIndex N fun j => ok (f j)), searchIndex N fun j => ok (f j))

/-- **A single attempt is attempt `0`.** -/
@[simp] theorem searchAt_one {β : Type*} (ok : β → Bool) (f : ℕ → β) :
    searchAt 1 ok f = (f 0, 0) := rfl

/-- The search reads only the attempts. -/
theorem searchAt_congr {β : Type*} {N : ℕ} (ok : β → Bool) {f f' : ℕ → β}
    (h : ∀ j < N, f j = f' j) (hN : 0 < N) : searchAt N ok f = searchAt N ok f' := by
  have hi : (searchIndex N fun j => ok (f j)) = searchIndex N fun j => ok (f' j) :=
    searchIndex_congr fun j hj => by rw [h j hj]
  simp only [searchAt, hi, h _ (searchIndex_lt hN _)]

/-! ## The nonces of the counters -/

/-- **Counters below `256^nb` have distinct nonces** (`nonceOf`, the C++ `nonce_of`,
`lib/random/transcript.h` at v2-grind f34e391a7, line 440). -/
theorem nonceOf_injective : ∀ {nb j j' : ℕ}, j < 256 ^ nb → j' < 256 ^ nb →
    nonceOf nb j = nonceOf nb j' → j = j'
  | 0, j, j', hj, hj', _ => by simp at hj hj'; omega
  | nb + 1, j, j', hj, hj', he => by
    have h0 : j % 256 = j' % 256 := by
      have := congrArg (fun f => ((f 0 : Fin 256) : ℕ)) he
      simpa [nonceOf] using this
    have hs : nonceOf nb (j / 256) = nonceOf nb (j' / 256) := by
      funext i
      have := congrArg (fun f => f i.succ) he
      simp only [nonceOf, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul] at this
      exact Fin.ext (by simpa [nonceOf] using congrArg Fin.val this)
    have hq := nonceOf_injective (nb := nb) (j := j / 256) (j' := j' / 256)
      (Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact hj))
      (Nat.div_lt_of_lt_mul (by rw [← pow_succ']; exact hj')) hs
    rw [← Nat.div_add_mod j 256, ← Nat.div_add_mod j' 256, hq, h0]

/-! ## The search at a round with grinding -/

namespace GrindRound

open scoped ENNReal

/-- **The nonce bytes of a round**: `nb` at a `nonce nb` role, `0` elsewhere. -/
def nonceBytes : GrindRound → ℕ
  | .off => 0
  | .nonce nb => nb
  | .check _ => 0

/-- **The message with the nonce of counter `j`** (`BasicTranscript::grind`,
`lib/random/transcript.h:423-443`: attempt `j` writes `nonce_of(j)`): the nonce replaced by
`nonceOf nb j` at a `nonce nb` role, the message itself elsewhere. -/
def setNonce : (g : GrindRound) → {X : Type} → ℕ → g.widen X → g.widen X
  | .off, _, _, x => x
  | .nonce nb, _, j, x => (x.1, nonceOf nb j)
  | .check _, _, _, x => x

/-- Setting the nonce keeps the message without grinding. -/
@[simp] theorem drop_setNonce (g : GrindRound) {X : Type} (j : ℕ) (x : g.widen X) :
    g.drop (g.setNonce j x) = g.drop x := by
  cases g <;> rfl

/-- Setting the nonce twice keeps the second. -/
@[simp] theorem setNonce_setNonce (g : GrindRound) {X : Type} (j j' : ℕ) (x : g.widen X) :
    g.setNonce j (g.setNonce j' x) = g.setNonce j x := by
  cases g <;> rfl

/-- **The prover's message with grinding has the nonce of counter `0`.** -/
@[simp] theorem setNonce_zero_lift (g : GrindRound) {X : Type} (x : X) :
    g.setNonce 0 (g.lift x) = g.lift x := by
  cases g <;> rfl

/-- **Counters below `256^nb` give distinct messages** at a `nonce nb` role
(`nonceOf_injective`). -/
theorem setNonce_injective {nb : ℕ} {X : Type} (x : (GrindRound.nonce nb).widen X) {j j' : ℕ}
    (hj : j < 256 ^ nb) (hj' : j' < 256 ^ nb)
    (he : (GrindRound.nonce nb).setNonce j x = (GrindRound.nonce nb).setNonce j' x) : j = j' :=
  nonceOf_injective hj hj' (congrArg Prod.snd he)

/-- **Two messages of a round carry the same nonce**: their nonces agree at a `nonce` role; always
at the other roles. The verifier reads the nonce from the write alone (`lib/random/transcript.h:423`:
the nonce is a transcript write). -/
def SameNonce : (g : GrindRound) → {X : Type} → g.widen X → g.widen X → Prop
  | .off, _, _, _ => True
  | .nonce _, _, x, y => x.2 = y.2
  | .check _, _, _, _ => True

/-- **Two maps of one message carry the same nonce** (`GrindRound.map` keeps it). -/
theorem sameNonce_map : (g : GrindRound) → {X Y : Type} → (f f' : X → Y) → (x : g.widen X) →
    g.SameNonce (g.map f x) (g.map f' x)
  | .off, _, _, _, _, _ => trivial
  | .nonce _, _, _, _, _, _ => rfl
  | .check _, _, _, _, _, _ => trivial

/-- **Messages with the nonces of two counters below `256^nb` carry the same nonce only at the
same counter**, at a round with a `nonce nb` role. -/
theorem eq_of_sameNonce_setNonce {g : GrindRound} {nb : ℕ} (hg : g = .nonce nb) {X : Type}
    {x y : g.widen X} {j j' : ℕ} (hj : j < 256 ^ nb) (hj' : j' < 256 ^ nb)
    (he : g.SameNonce (g.setNonce j x) (g.setNonce j' y)) : j = j' := by
  subst hg
  exact nonceOf_injective hj hj' he

/-- Setting the nonce keeps the gate. -/
@[simp] theorem passes_setNonce (g : GrindRound) {X : Type} (j : ℕ) (x : g.widen X) :
    g.Passes (g.setNonce j x) ↔ g.Passes x := by
  cases g <;> rfl

/-- **A uniform challenge passes its gate with the round's pass probability**
(`GrindingCheck.prob_pass` at a `check`). -/
theorem prob_passes (g : GrindRound) (X : Type) [Fintype X] [Nonempty X] :
    Pr[y ← g.widen X : g.Passes y] = g.passProb := by
  have h1 : ∀ (Y : Type) [Fintype Y] [Nonempty Y], Pr[_y ← Y : True] = 1 := fun Y _ _ =>
    (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 fun _ _ => trivial
  cases g with
  | off => exact (h1 X).trans ENNReal.coe_one.symm
  | nonce nb => exact (h1 (X × Nonce nb)).trans ENNReal.coe_one.symm
  | check c =>
    change Pr[y ← (c.Word × X) : c.pass y.1] = c.passProb
    have h := probUniform_prod_and (fun w => c.pass w) fun _ : X => True
    simp only [and_true] at h
    rw [h, c.prob_pass, h1, mul_one]

/-- **The attempts of the honest search at a challenge** with role `g`, after a nonce of `nb`
bytes: `2^(8 nb)` at a `check` (`BasicTranscript::grind`, `lib/random/transcript.h:412-423`),
one elsewhere. -/
def searchAttempts : GrindRound → ℕ → ℕ
  | .off, _ => 1
  | .nonce _, _ => 1
  | .check _, nb => 2 ^ (8 * nb)

theorem searchAttempts_pos (g : GrindRound) (nb : ℕ) : 0 < g.searchAttempts nb := by
  cases g <;> simp [searchAttempts]

/-- **The search failure at a challenge** with role `g`, after a nonce of `nb` bytes: the
probability that every attempt of the search fails its check `c` (`GrindingCheck.searchFailure`),
`0` without a check. -/
noncomputable def searchFailure : GrindRound → ℕ → ℝ≥0∞
  | .off, _ => 0
  | .nonce _, _ => 0
  | .check c, nb => c.searchFailure nb

/-- **A challenge passes its gate exactly when it is a challenge with what the honest search
adds** (`GrindRound.attach`, `GrindRound.ofSearch`). -/
theorem passes_iff_exists_attach_ofSearch : (g : GrindRound) → {X : Type} → (y : g.widen X) →
    (g.Passes y ↔ ∃ (x : X) (s : g.SearchExtra), g.attach x (g.ofSearch s) = y)
  | .off, _, y => ⟨fun _ => ⟨y, (), rfl⟩, fun _ => trivial⟩
  | .nonce _, _, y => ⟨fun _ => ⟨y.1, y.2, rfl⟩, fun _ => trivial⟩
  | .check _, _, y => ⟨fun h => ⟨y.2, ⟨y.1, h⟩, rfl⟩, fun ⟨_, s, hs⟩ => hs ▸ s.2⟩

/-- A challenge with what the honest search adds determines both. -/
theorem attach_ofSearch_injective : (g : GrindRound) → {X : Type} → {x x' : X} →
    {s s' : g.SearchExtra} → g.attach x (g.ofSearch s) = g.attach x' (g.ofSearch s') →
    x = x' ∧ s = s'
  | .off, _, _, _, (), (), h => ⟨h, rfl⟩
  | .nonce _, _, _, _, _, _, h => Prod.mk.inj h
  | .check _, _, _, _, _, _, h => ⟨(Prod.mk.inj h).2, Subtype.ext (Prod.mk.inj h).1⟩

/-- **The search failure is the probability that every attempt fails its gate**:
`(1 − passProb)^attempts`. -/
theorem one_sub_passProb_pow_searchAttempts (g : GrindRound) (nb : ℕ) :
    (1 - (g.passProb : ℝ≥0∞)) ^ g.searchAttempts nb = g.searchFailure nb := by
  cases g <;> simp [searchAttempts, searchFailure, GrindingCheck.searchFailure]

/-- **Setting the nonce in what the verifier sees**: the nonce `nonceOf nb j` at the extra position
of a `nonce` role; nothing elsewhere. -/
def setNonceSee {ι A : Type} : (g : GrindRound) → ℕ →
    (g.widenIdx ι → Option (g.widenAns A)) → g.widenIdx ι → Option (g.widenAns A)
  | .off, _, v => v
  | .nonce nb, j, v => Sum.elim (fun i => v (.inl i)) fun _ => some (.inr (nonceOf nb j))
  | .check _, _, v => v

/-- **What the verifier sees of a message with its nonce set** is what it sees of the message,
with the nonce set. -/
theorem see_widenView_setNonce {M Ch ι A : Type} (g : GrindRound) (O : MessageView M Ch ι A)
    (ch : Ch) (j : ℕ) (x : g.widen M) :
    (g.widenView O).see ch (g.setNonce j x) = g.setNonceSee j ((g.widenView O).see ch x) := by
  cases g with
  | off => rfl
  | check c => rfl
  | nonce nb =>
    have e1 := MessageView.see_withEntry O Prod.fst Prod.snd (fun _ _ h => h) ch
      ((x.1, nonceOf nb j) : M × Nonce nb)
    have e2 := MessageView.see_withEntry O Prod.fst Prod.snd (fun _ _ h => h) ch
      (x : M × Nonce nb)
    refine e1.trans ?_
    change _ = setNonceSee (.nonce nb) j
      ((O.withEntry Prod.fst Prod.snd fun _ _ h => h).see ch (x : M × Nonce nb))
    rw [e2]
    funext i
    cases i <;> rfl

end GrindRound

/-! ## The gates of composite challenges -/

open scoped ENNReal

/-- **Uniform elements in the range of an embedding**: for `a` uniform in `A`, the probability that
`a` lies in the range of `f` and `Q a` holds is the probability of `Q (f b)` for `b` uniform in
`B`, times the probability of the range. -/
theorem probUniform_range_and {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (f : B ↪ A) (Q : A → Prop) :
    Pr[a ← A : (∃ b, f b = a) ∧ Q a] = Pr[b ← B : Q (f b)] * Pr[a ← A : ∃ b, f b = a] := by
  classical
  rw [probUniform_eq_card_div, probUniform_eq_card_div, probUniform_eq_card_div]
  have h1 : (Finset.univ.filter fun a => (∃ b, f b = a) ∧ Q a) =
      (Finset.univ.filter fun b => Q (f b)).map f := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
    exact ⟨fun ⟨⟨b, hb⟩, hq⟩ => ⟨b, hb ▸ hq, hb⟩, fun ⟨b, hq, hb⟩ => ⟨⟨b, hb⟩, hb ▸ hq⟩⟩
  have h2 : (Finset.univ.filter fun a => ∃ b, f b = a) = Finset.univ.map f := by
    ext a
    simp
  rw [h1, h2, Finset.card_map, Finset.card_map, Finset.card_univ, div_eq_mul_inv, div_eq_mul_inv,
    div_eq_mul_inv, mul_assoc, ← mul_assoc (Fintype.card B : ℝ≥0∞)⁻¹,
    ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)} {r : GrindRoles n}
  {t : SPTerm ι}

/-- **Every gate of the composite challenges passes** (`GrindRound.Passes` at each challenge's
role). -/
def Chs.GrindPasses (ch : Chs (withGrindingP P r) t) : Prop :=
  ∀ c : ChIdx P t, (c.role r).Passes (X := c.Challenge) (ch (c.withGrinding r))

instance (ch : Chs (withGrindingP P r) t) : Decidable ch.GrindPasses :=
  @Fintype.decidableForallFintype _ _ (fun c => GrindRound.decPasses (c.role r)
    (X := c.Challenge) (ch (c.withGrinding r))) _

/-- **A transcript passes exactly when its challenges do**: only challenges pass gates
(`ProtocolSpec.Transcript.GrindPasses`). -/
theorem FullTr.grindPasses_iff (f : FullTr (withGrindingP P r) t) :
    f.GrindPasses ↔ f.challenges.GrindPasses :=
  ⟨fun hf c => hf c.leaf c.idx.1 c.idx.2, fun hc p i hd => hc ⟨p, ⟨i, hd⟩⟩⟩

/-- **Composite challenges with what the honest search adds**, as an embedding. -/
def Chs.attachSearch : Chs P t × SearchExtras P r t ↪ Chs (withGrindingP P r) t where
  toFun b := Chs.attach b.1 (SearchExtras.toExtras b.2)
  inj' b b' h := by
    have hc : ∀ c : ChIdx P t, b.1 c = b'.1 c ∧ b.2 c = b'.2 c := fun c =>
      GrindRound.attach_ofSearch_injective (c.role r) (congrFun h (c.withGrinding r))
    exact Prod.ext (funext fun c => (hc c).1) (funext fun c => (hc c).2)

/-- **The gates pass exactly on challenges with what the honest search adds.** -/
theorem Chs.grindPasses_iff (ch : Chs (withGrindingP P r) t) :
    ch.GrindPasses ↔ ∃ b, Chs.attachSearch b = ch := by
  constructor
  · intro h
    choose x s hxs using fun c : ChIdx P t =>
      (GrindRound.passes_iff_exists_attach_ofSearch (c.role r) _).1 (h c)
    exact ⟨(x, s), funext fun c => hxs c.dropGrinding⟩
  · rintro ⟨b, rfl⟩ c
    exact GrindRound.passes_attach_ofSearch (c.role r) (b.1 c) (b.2 c)

section Laws

variable [∀ j (i : (P j).ChallengeIdx), Fintype ((P j).Challenge i)]
  [∀ j (i : (P j).ChallengeIdx), Nonempty ((P j).Challenge i)]

/-- **Without grinding the search law is uniform**: every role is `off`, whose search law is
uniform (`GrindRound.searchLaw`). -/
theorem searchLaw_off : searchLaw (P := P) (fun _ _ => .off) t = PMF.uniformOfFintype (Chs P t) :=
  PMF.pi_uniformOfFintype

/-- **A uniform challenge with grinding passes its gate with its role's pass probability**
(`GrindRound.prob_passes` at the challenge type). -/
theorem ChIdx.prob_passes_withGrinding (c : ChIdx (withGrindingP P r) t) :
    Pr[y ← (withGrindingP P r c.leaf.label).Challenge c.idx :
        (c.role r).Passes (X := (P c.leaf.label).Type c.idx.1) y] = (c.role r).passProb := by
  -- the instances at the base challenge type, passed explicitly (instance search does not see
  -- through `⟨c.idx.1, c.idx.2⟩`)
  have h := @GrindRound.prob_passes (c.role r) ((P c.leaf.label).Type c.idx.1)
    (‹∀ j i, Fintype ((P j).Challenge i)› c.leaf.label ⟨c.idx.1, c.idx.2⟩)
    (‹∀ j i, Nonempty ((P j).Challenge i)› c.leaf.label ⟨c.idx.1, c.idx.2⟩)
  exact h

/-- **The search law is the uniform law conditioned on the gates**: for uniform composite
challenges, the probability that every gate passes and `B` holds is the search-law probability of
`B` times the probability that every gate passes (`searchLaw_eq_grindLaw`). -/
theorem prob_grindPasses_and (B : Chs (withGrindingP P r) t → Prop) :
    Pr[ch ← Chs (withGrindingP P r) t : ch.GrindPasses ∧ B ch] =
      (searchLaw r t).toOuterMeasure {ch | B ch} *
        Pr[ch ← Chs (withGrindingP P r) t : ch.GrindPasses] := by
  have hB : (searchLaw r t).toOuterMeasure {ch | B ch} =
      Pr[b ← (Chs P t × SearchExtras P r t) : B (Chs.attachSearch b)] := by
    rw [searchLaw_eq_grindLaw, grindLaw, PMF.toOuterMeasure_map_apply]
    rfl
  simp only [Chs.grindPasses_iff]
  rw [hB]
  exact probUniform_range_and Chs.attachSearch B

end Laws

/-! ## Views with the nonces set -/

section Views

variable {ι : Type} {n : ι → ℕ} {P : (j : ι) → ProtocolSpec (n j)} {r : GrindRoles n}
  {t : SPTerm ι}

/-- **A view with grinding with the nonces `J` set** (`GrindRound.setNonceSee` at every prover
round). -/
def CausalView.setNonces {M : CausalViews P t} (v : CausalView (M.withGrinding r))
    (J : ∀ p : t.Leaf, (withGrindingP P r p.label).MessageIdx → ℕ) :
    CausalView (M.withGrinding r) :=
  ⟨v.challenges, fun p i => (r p.label i.1).setNonceSee (J p i) (v.entries p i)⟩

/-- **The view of a transcript with the nonces `J` set** is the view of the transcript with the
nonces set (`GrindRound.see_widenView_setNonce`). -/
theorem CausalViews.view_setNonces (M : CausalViews P t) {tr tr' : FullTr (withGrindingP P r) t}
    (J : ∀ p : t.Leaf, (withGrindingP P r p.label).MessageIdx → ℕ)
    (hch : tr'.challenges = tr.challenges)
    (hm : ∀ (p : t.Leaf) (i : (withGrindingP P r p.label).MessageIdx),
      tr' p i.1 = (r p.label i.1).setNonce (X := (P p.label).Type i.1) (J p i) (tr p i.1)) :
    (M.withGrinding r).view tr' = ((M.withGrinding r).view tr).setNonces J := by
  ext1
  · exact hch
  · funext p i
    change ((r p.label i.1).widenView (M.msg p ⟨i.1, i.2⟩)).see tr'.challenges.dropGrinding
        (tr' p i.1) = (r p.label i.1).setNonceSee (J p i)
        (((r p.label i.1).widenView (M.msg p ⟨i.1, i.2⟩)).see tr.challenges.dropGrinding (tr p i.1))
    rw [hch, hm]
    exact GrindRound.see_widenView_setNonce _ _ _ _ _

end Views

end GordieHowe.IOP
