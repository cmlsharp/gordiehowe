-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Foundations.ToMathlib.PMFTVJoint
public import GordieHowe.Foundations.Probability.Advantage
public import GordieHowe.Foundations.Probability.Convexity
public import GordieHowe.Foundations.ToMathlib.PMFUniform

@[expose] public section

/-!
# Adaptive multi-theorem witness indistinguishability over any oracle

The witness-indistinguishability experiment of CY24 Definition 33.1.1 (p. 426, at unbounded
queries, for many proofs) for proof laws over a finite oracle type `Ω` drawn uniformly: in each of
`Q` rounds the adversary chooses, from the whole oracle and the earlier proofs, a statement and two
witnesses from a finite choice set, and the round is answered with a proof of the first or of the
second witness.

- `WIChoice`: a statement and two witnesses. `WIAdversaryOf Ω Proof rel Q`: the adversary.
- `wiStep`, `wiRun`, `wiGameWith`, `wiAdvantageWith`: the experiment and the advantage of a
  distinguisher of the oracle and the proofs. `close_wiGameWith`: the hybrid argument over the
  rounds.
- `postHist`, `WIAdversaryOf.unpost`, `wiAdvantageWith_post`: proofs post-processed by a function
  of the oracle and the statement.
- `WitnessIndistinguishable law rel wi`: the choice-count form, advantage at most `Q · wi C`
  against every adversary with `Q` rounds and at most `C` choices.
  `WitnessIndistinguishable.map`: it survives post-processing of the proofs.
  `WitnessIndistinguishable.of_split`: it survives an independent part of the oracle that the
  proofs do not read; `WitnessIndistinguishable.split_iff`: such a part can also be dropped
  (`WIAdversaryOf.ofSnd`, `WIAdversaryOf.fix_ofSnd`: the adversary reading only the other part).
-/

namespace GordieHowe.NARG

open scoped ENNReal NNReal BigOperators

/-- **A choice of a witness-indistinguishability adversary**: a statement and two witnesses for
it. -/
structure WIChoice (X W : Type) where
  /-- The statement. -/
  stmt : X
  /-- The witness answered in the experiment `D_0`. -/
  wit₀ : W
  /-- The witness answered in the experiment `D_1`. -/
  wit₁ : W
deriving DecidableEq

variable {Ω X W : Type} [Fintype Ω] [Nonempty Ω]

/-! ### The experiment -/

/-- **An adaptive multi-theorem witness-indistinguishability adversary** with proofs in `Proof`
and `Q` proof queries: in round `j` it chooses a statement and two witnesses from its finite
choice set, both valid, as a function of the whole oracle `Ω` and the earlier proofs. -/
structure WIAdversaryOf (Ω : Type) {X W : Type} (Proof : Type) (rel : Set (X × W)) (Q : ℕ) where
  /-- The finite choice set. -/
  choices : Finset (WIChoice X W)
  /-- Both witnesses of every choice are valid for its statement. -/
  admissible : ∀ c ∈ choices, (c.stmt, c.wit₀) ∈ rel ∧ (c.stmt, c.wit₁) ∈ rel
  /-- The choice of round `j` from the oracle and the earlier proofs. -/
  choose : (j : Fin Q) → Ω → (Fin j → Proof) → WIChoice X W
  /-- Every choice is in the choice set. -/
  choose_mem : ∀ j h πs, choose j h πs ∈ choices

section Game

variable {Proof : Type} (law : Ω → X → W → PMF Proof)
  {rel : Set (X × W)} {Q : ℕ}
  (A : WIAdversaryOf Ω Proof rel Q)

/-- Round `j` of the experiment with the proof laws `law` (the law of the proof at an oracle, a
statement and a witness) from the state `s` (the oracle and the earlier proofs), answering
with the witness `w_{j,1}` when `b`. -/
noncomputable def wiStep (b : Bool) (j : Fin Q)
    (s : Ω × (Fin j → Proof)) :
    PMF (Ω × (Fin (j + 1) → Proof)) :=
  let c := A.choose j s.1 s.2
  (law s.1 c.stmt (if b then c.wit₁ else c.wit₀)).map
    fun π => (s.1, Fin.snoc (α := fun _ => Proof) s.2 π)

/-- The experiment after `j` rounds, round `i` answering with the witness `w_{i,1}` when `bs i`. -/
noncomputable def wiRun (bs : ℕ → Bool) :
    (j : ℕ) → j ≤ Q → PMF (Ω × (Fin j → Proof))
  | 0, _ => (PMF.uniformOfFintype _).map fun h => (h, Fin.elim0)
  | j + 1, hj => (wiRun bs j (by omega)).bind (wiStep law A (bs j) ⟨j, by omega⟩)

/-- **The witness-indistinguishability experiment** `D_b` (CY24 Definition 33.1.1 at `t = ∞`, for
many proofs) with the proof laws `law`: the whole oracle and the `Q` proofs, every proof query
answered with the witness `w_{j,b}`. -/
noncomputable def wiGameWith (b : Bool) : PMF (Ω × (Fin Q → Proof)) :=
  wiRun law A (fun _ => b) Q le_rfl

/-- **The advantage of a distinguisher** `D` given the whole oracle and the proofs, with the proof
laws `law`: the `GordieHowe.gameAdvantage` of the event `D` between the two experiments. -/
noncomputable def wiAdvantageWith (D : Ω → (Fin Q → Proof) → Prop) : ℝ :=
  GordieHowe.gameAdvantage (wiGameWith law A false) (wiGameWith law A true) {s | D s.1 s.2}

/-- The oracle of every intermediate state is uniform: proofs are drawn given the oracle. -/
theorem map_fst_wiRun (bs : ℕ → Bool) : ∀ j (hj : j ≤ Q),
    (wiRun law A bs j hj).map Prod.fst = PMF.uniformOfFintype _
  | 0, _ => by rw [wiRun, PMF.map_comp]; exact PMF.map_id _
  | j + 1, hj => by
    rw [wiRun, PMF.map_bind]
    simp_rw [wiStep, PMF.map_comp]
    rw [← map_fst_wiRun bs j (by omega), ← PMF.bind_pure_comp]
    congr 1
    funext s
    exact PMF.map_const _ _

/-- Two runs whose answer bits agree before round `j` agree after `j` rounds. -/
theorem wiRun_congr {bs bs' : ℕ → Bool} : ∀ j (hj : j ≤ Q), (∀ i < j, bs i = bs' i) →
    wiRun law A bs j hj = wiRun law A bs' j hj
  | 0, _, _ => rfl
  | j + 1, hj, hb => by
    rw [wiRun, wiRun, wiRun_congr j (by omega) fun i hi => hb i (by omega), hb j (by omega)]

/-- The average of a function of the oracle under an intermediate state is its uniform average. -/
theorem tsum_wiRun_mul (bs : ℕ → Bool) (j : ℕ) (hj : j ≤ Q)
    {f : Ω → ℝ} (hf : ∀ h, 0 ≤ f h) :
    𝔼[s ~ wiRun law A bs j hj : f s.1] = 𝔼[h ← Ω : f h] :=
  PMF.tsum_toReal_mul_comp_eq_expect _ Prod.fst (map_fst_wiRun law A bs j hj) hf

/-- **One hybrid step**: two runs whose answer bits differ only at round `i`, where every choice
of the adversary gives proof laws within `ε h` at the oracle `h`, are within the uniform average
of `ε` after every later round. -/
theorem close_wiRun_step {bs bs' : ℕ → Bool} {i : ℕ} (hi : i < Q)
    (hb : ∀ j, j ≠ i → bs j = bs' j) {ε : Ω → ℝ} (hε0 : ∀ h, 0 ≤ ε h)
    (hε : ∀ s, wiStep law A (bs i) ⟨i, hi⟩ s ≈[ε s.1] wiStep law A (bs' i) ⟨i, hi⟩ s) :
    ∀ j (hj : j ≤ Q), i < j →
      wiRun law A bs j hj ≈[𝔼[h ← Ω : ε h]]
        wiRun law A bs' j hj
  | 0, _, h0 => absurd h0 (Nat.not_lt_zero _)
  | j + 1, hj, hij => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hij with hij | rfl
    · rw [wiRun, wiRun, hb j (by omega)]
      exact (PMF.tvDist_bind_right_le _ _ _).trans (close_wiRun_step hi hb hε0 hε j (by omega) hij)
    · rw [wiRun, wiRun, wiRun_congr law A i (by omega) fun j hj => hb j (by omega)]
      refine (PMF.tvDist_bind_left_le' _ _ _).trans ?_
      rw [← tsum_wiRun_mul law A bs' i (by omega) hε0]
      exact PMF.tsum_toReal_mul_le_tsum_toReal_mul _ (fun s => PMF.tvDist_nonneg _ _) hε
        (fun s => Finset.single_le_sum (fun h _ => hε0 h) (Finset.mem_univ s.1))

/-- **The hybrid argument**: if at every oracle `h` and every choice of the adversary the proof
laws of the two witnesses are within `ε h`, the experiments answering with the first and with the
second witnesses are within `Q · 𝔼[h ← Oracle : ε h]`. -/
theorem close_wiGameWith {ε : Ω → ℝ} (hε0 : ∀ h, 0 ≤ ε h)
    (hε : ∀ h c, c ∈ A.choices →
      law h c.stmt c.wit₀ ≈[ε h] law h c.stmt c.wit₁) :
    wiGameWith law A false ≈[Q * 𝔼[h ← Ω : ε h]]
      wiGameWith law A true := by
  let hyb : ℕ → PMF (Ω × (Fin Q → Proof)) := fun i =>
    wiRun law A (fun j => decide (j < i)) Q le_rfl
  have h0 : hyb 0 = wiGameWith law A false :=
    wiRun_congr law A Q le_rfl fun j _ => by simp
  have hQ : hyb Q = wiGameWith law A true :=
    wiRun_congr law A Q le_rfl fun j hj => by simp [hj]
  have hstep : ∀ i (hi : i < Q), hyb i ≈[𝔼[h ← Ω : ε h]] hyb (i + 1) := by
    intro i hi
    have hb : ∀ j, j ≠ i → decide (j < i) = decide (j < i + 1) := fun j hj => by
      rcases Nat.lt_or_ge j i with h | h
      · simp [h, Nat.lt_succ_of_lt h]
      · simp [not_lt.2 h, show ¬ j < i + 1 by omega]
    have hmem : ∀ s : Ω × (Fin i → Proof),
        A.choose ⟨i, hi⟩ s.1 s.2 ∈ A.choices := fun s => A.choose_mem _ _ _
    refine close_wiRun_step law A hi hb hε0 (fun s => ?_) Q le_rfl hi
    simp only [lt_irrefl, decide_false, Nat.lt_succ_self, decide_true]
    exact (PMF.tvDist_map_le _ _ _).trans (hε s.1 _ (hmem s))
  have hfwd : ∀ i ≤ Q, hyb 0 ≈[i * 𝔼[h ← Ω : ε h]] hyb i := by
    intro i
    induction i with
    | zero => exact fun _ => by simp
    | succ i ih =>
      intro hi
      refine (PMF.tvDist_triangle _ (hyb i) _).trans ?_
      have := ih (by omega)
      have := hstep i (by omega)
      push_cast
      linarith
  rw [← h0, ← hQ]
  exact hfwd Q le_rfl

end Game

section Post

variable {Proof Proof' : Type} (law : Ω → X → W → PMF Proof)
  (g : Ω → X → Proof → Proof') {rel : Set (X × W)} {Q : ℕ}
  (A : WIAdversaryOf Ω Proof' rel Q)

omit [Fintype Ω] [Nonempty Ω] in
/-- **One step of the post-processed history**: the post-processed proofs `prev` of the rounds
before `i` followed by the proof `π` of round `i` post-processed by `g` at the oracle and the
statement `A` chooses in round `i` from `prev`. It costs one choice of `A` and one application of
`g`. -/
def postHistStep (h : Ω) (i : ℕ) (hi : i < Q) (prev : Fin i → Proof')
    (π : Proof) : Fin (i + 1) → Proof' :=
  Fin.snoc (α := fun _ => Proof') prev (g h (A.choose ⟨i, hi⟩ h prev).stmt π)

omit [Fintype Ω] [Nonempty Ω] in
/-- **The post-processed proofs of a history**: the proof of round `i` post-processed by `g` at
the oracle and the statement `A` chooses in round `i` from the earlier post-processed proofs.
It costs one choice of `A` and one application of `g` per earlier round, by one recursive call
per level, whose result `postHistStep` takes as one argument. -/
def postHist (h : Ω) :
    (i : ℕ) → i ≤ Q → (Fin i → Proof) → (Fin i → Proof')
  | 0, _, _ => Fin.elim0
  | i + 1, hi, πs =>
      postHistStep g A h i hi (postHist h i (by omega) (Fin.init πs)) (πs (Fin.last i))

omit [Fintype Ω] [Nonempty Ω] in
/-- **The adversary of the proofs before post-processing**: it post-processes the earlier proofs
itself (`postHist`) and chooses as `A`.

Running time: the number of rounds `Q` is the type's. Round `j` recomputes `postHist` over the
`j` earlier proofs from scratch, `j` choices of `A` and `j` applications of `g` (each on one proof),
then makes one choice of `A`; over the `Q` rounds that is `Q (Q + 1) / 2` choices of `A` and
`Q (Q - 1) / 2` applications of `g`, quadratic in `Q`, so polynomial in `Q` when `A`'s choices and
`g` are. The local computation is argued here, not proved in Lean. -/
def WIAdversaryOf.unpost :
    WIAdversaryOf Ω Proof rel Q where
  choices := A.choices
  admissible := A.admissible
  choose j h πs := A.choose j h (postHist g A h j j.2.le πs)
  choose_mem j h _ := A.choose_mem j h _

/-- **The experiment with post-processed proofs** is the experiment of `unpost` with its proofs
post-processed. -/
theorem wiRun_post (bs : ℕ → Bool) : ∀ j (hj : j ≤ Q),
    wiRun (fun h x w => (law h x w).map (g h x)) A bs j hj =
      (wiRun law (A.unpost g) bs j hj).map fun s => (s.1, postHist g A s.1 j hj s.2)
  | 0, _ => by
    rw [wiRun, wiRun, PMF.map_comp]
    rfl
  | j + 1, hj => by
    rw [wiRun, wiRun, wiRun_post bs j (by omega), PMF.bind_map, PMF.map_bind]
    congr 1
    funext s
    simp only [Function.comp_apply, wiStep, PMF.map_comp, WIAdversaryOf.unpost]
    congr 1
    funext π
    simp only [Function.comp_apply, postHist, postHistStep, Fin.init_snoc, Fin.snoc_last]

/-- **The advantage with post-processed proofs** is the advantage of `unpost` against the
distinguisher of the post-processed proofs. -/
theorem wiAdvantageWith_post
    (D : Ω → (Fin Q → Proof') → Prop) :
    wiAdvantageWith (fun h x w => (law h x w).map (g h x)) A D =
      wiAdvantageWith law (A.unpost g) fun h πs => D h (postHist g A h Q le_rfl πs) := by
  unfold wiAdvantageWith wiGameWith GordieHowe.gameAdvantage
  rw [wiRun_post, wiRun_post, PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  rfl

end Post

/-! ### The choice-count form -/

section Count

variable {Proof : Type}

/-- **Adaptive multi-theorem witness indistinguishability in the choice-count form** (CY24
Definition 33.1.1, p. 426, at unbounded queries, for many proofs) of the proof law `law` (the law
of a proof at an oracle, a statement and a witness) for the relation `rel` at error `wi`: against
every adversary with `Q` rounds and at most `C` choices of a statement and two witnesses of `rel`,
each chosen from the whole oracle and the earlier proofs, every distinguisher of the oracle and the
proofs has advantage at most `Q · wi C`. -/
def WitnessIndistinguishable (law : Ω → X → W → PMF Proof) (rel : Set (X × W)) (wi : ℕ → ℝ) :
    Prop :=
  ∀ (Q C : ℕ) (A : WIAdversaryOf Ω Proof rel Q), A.choices.card ≤ C →
    ∀ D : Ω → (Fin Q → Proof) → Prop, wiAdvantageWith law A D ≤ Q * wi C

/-- **Witness indistinguishability survives post-processing of the proofs** by a function of the
oracle and the statement (`wiAdvantageWith_post`: the adversary post-processes the earlier proofs
itself). -/
theorem WitnessIndistinguishable.map {Proof' : Type} {law : Ω → X → W → PMF Proof}
    {rel : Set (X × W)} {wi : ℕ → ℝ} (h : WitnessIndistinguishable law rel wi)
    (g : Ω → X → Proof → Proof') :
    WitnessIndistinguishable (fun h x w => (law h x w).map (g h x)) rel wi := by
  intro Q C A hC D
  rw [wiAdvantageWith_post]
  exact h Q C (A.unpost g) hC _

section Split

variable {Ω₁ Ω₂ : Type} [Fintype Ω₁] [Nonempty Ω₁] [Fintype Ω₂] [Nonempty Ω₂]
  {rel : Set (X × W)} {Q : ℕ}

omit [Fintype Ω] [Nonempty Ω] [Fintype Ω₁] [Nonempty Ω₁] [Fintype Ω₂] [Nonempty Ω₂] in
/-- **The adversary at a fixed first part `ω₂`** of an oracle that splits as `e : Ω ≃ Ω₂ × Ω₁`: it
chooses as `A` at the oracle `e.symm (ω₂, h₁)`.

Running time: one application of `e.symm` and one choice of `A` per round. This running time is
argued here, not proved in Lean. -/
def WIAdversaryOf.fix (e : Ω ≃ Ω₂ × Ω₁) (A : WIAdversaryOf Ω Proof rel Q) (ω₂ : Ω₂) :
    WIAdversaryOf Ω₁ Proof rel Q where
  choices := A.choices
  admissible := A.admissible
  choose j h₁ πs := A.choose j (e.symm (ω₂, h₁)) πs
  choose_mem j _ πs := A.choose_mem j _ πs

omit [Fintype Ω] [Nonempty Ω] [Fintype Ω₁] [Nonempty Ω₁] [Fintype Ω₂] [Nonempty Ω₂] in
/-- **The adversary reading only the second part** of an oracle that splits as `e : Ω ≃ Ω₂ × Ω₁`:
it chooses as `A` at the second part `(e h).2`.

Running time: one application of `e` and one choice of `A` per round. This running time is
argued here, not proved in Lean. -/
def WIAdversaryOf.ofSnd (e : Ω ≃ Ω₂ × Ω₁) (A : WIAdversaryOf Ω₁ Proof rel Q) :
    WIAdversaryOf Ω Proof rel Q where
  choices := A.choices
  admissible := A.admissible
  choose j h πs := A.choose j (e h).2 πs
  choose_mem j h πs := A.choose_mem j (e h).2 πs

omit [Fintype Ω] [Nonempty Ω] [Fintype Ω₁] [Nonempty Ω₁] [Fintype Ω₂] [Nonempty Ω₂] in
/-- The adversary reading only the second part, fixed at a first part, is the adversary itself. -/
theorem WIAdversaryOf.fix_ofSnd (e : Ω ≃ Ω₂ × Ω₁) (A : WIAdversaryOf Ω₁ Proof rel Q) (ω₂ : Ω₂) :
    (A.ofSnd e).fix e ω₂ = A := by
  cases A
  simp only [WIAdversaryOf.fix, WIAdversaryOf.ofSnd, Equiv.apply_symm_apply]

/-- **The experiment at an oracle that splits as a product**, the proofs reading only the second
part: the first part drawn uniformly, then the experiment at the second part against the adversary
fixed at the first. -/
theorem wiRun_split (e : Ω ≃ Ω₂ × Ω₁) (law : Ω → X → W → PMF Proof)
    (law₁ : Ω₁ → X → W → PMF Proof) (hlaw : ∀ ω₂ h₁, law (e.symm (ω₂, h₁)) = law₁ h₁)
    (A : WIAdversaryOf Ω Proof rel Q) (bs : ℕ → Bool) :
    ∀ j (hj : j ≤ Q), wiRun law A bs j hj =
      (PMF.uniformOfFintype Ω₂).bind fun ω₂ =>
        (wiRun law₁ (A.fix e ω₂) bs j hj).map fun s => (e.symm (ω₂, s.1), s.2)
  | 0, _ => by
    simp only [wiRun]
    rw [← PMF.map_uniformOfFintype_equiv e.symm, PMF.uniformOfFintype_prod_eq_bind, PMF.map_bind,
      PMF.map_bind]
    congr 1
    funext ω₂
    simp only [PMF.map_comp]
    rfl
  | j + 1, hj => by
    rw [wiRun, wiRun_split e law law₁ hlaw A bs j (by omega), PMF.bind_bind]
    congr 1
    funext ω₂
    simp only [wiRun]
    rw [PMF.bind_map, PMF.map_bind]
    congr 1
    funext s
    simp only [Function.comp_apply, wiStep, PMF.map_comp, hlaw]
    rfl

/-- **Witness indistinguishability survives an independent part of the oracle**: if the proofs
read only the second part of an oracle that splits as a product, witness indistinguishability at
the second part gives it at the whole oracle (the first part is independent randomness of the
adversary, fixed at its best value, `gameAdvantage_bind_le`). -/
theorem WitnessIndistinguishable.of_split (e : Ω ≃ Ω₂ × Ω₁) {law : Ω → X → W → PMF Proof}
    {law₁ : Ω₁ → X → W → PMF Proof} (hlaw : ∀ ω₂ h₁, law (e.symm (ω₂, h₁)) = law₁ h₁)
    {wi : ℕ → ℝ} (hwi : WitnessIndistinguishable law₁ rel wi) :
    WitnessIndistinguishable law rel wi := by
  intro Q C A hC D
  unfold wiAdvantageWith wiGameWith
  rw [wiRun_split e law law₁ hlaw, wiRun_split e law law₁ hlaw]
  refine gameAdvantage_bind_le _ _ _ _ fun ω₂ _ => ?_
  simp only [gameAdvantage, PMF.toOuterMeasure_map_apply]
  exact hwi Q C (A.fix e ω₂) hC fun h₁ πs => D (e.symm (ω₂, h₁)) πs

/-- **Witness indistinguishability ignores an independent part of the oracle that the proofs do
not read**: if the proofs read only the second part of an oracle that splits as a product, it holds
at the whole oracle exactly when it holds at the second part. From the whole oracle to the second
part: the adversary and the distinguisher of the second part read the second part of the whole
oracle (`WIAdversaryOf.ofSnd`), and the first part drawn by `wiRun_split` does not change the
experiment's law at the second part. -/
theorem WitnessIndistinguishable.split_iff (e : Ω ≃ Ω₂ × Ω₁) {law : Ω → X → W → PMF Proof}
    {law₁ : Ω₁ → X → W → PMF Proof} (hlaw : ∀ ω₂ h₁, law (e.symm (ω₂, h₁)) = law₁ h₁)
    {wi : ℕ → ℝ} :
    WitnessIndistinguishable law rel wi ↔ WitnessIndistinguishable law₁ rel wi := by
  refine ⟨fun hwi Q C A hC D => ?_, of_split e hlaw⟩
  have hadv := hwi Q C (A.ofSnd e) hC fun h πs => D (e h).2 πs
  have hev : ∀ b : Bool, (wiGameWith law (A.ofSnd e) b).toOuterMeasure {s | D (e s.1).2 s.2} =
      (wiGameWith law₁ A b).toOuterMeasure {s | D s.1 s.2} := fun b => by
    have hmap : (wiGameWith law (A.ofSnd e) b).map (fun s => ((e s.1).2, s.2)) =
        wiGameWith law₁ A b := by
      rw [wiGameWith, wiRun_split e law law₁ hlaw, PMF.map_bind]
      have hid : ∀ q : PMF (Ω₁ × (Fin Q → Proof)), q.map (fun s => s) = q := PMF.map_id
      simp only [WIAdversaryOf.fix_ofSnd, PMF.map_comp, Function.comp_def, Equiv.apply_symm_apply,
        Prod.mk.eta, hid]
      exact PMF.bind_const _ _
    rw [← hmap, PMF.toOuterMeasure_map_apply]
    rfl
  unfold wiAdvantageWith GordieHowe.gameAdvantage at hadv ⊢
  simp only [Set.mem_ofPred_eq] at hadv ⊢
  rwa [hev, hev] at hadv

end Split

end Count

end GordieHowe.NARG
