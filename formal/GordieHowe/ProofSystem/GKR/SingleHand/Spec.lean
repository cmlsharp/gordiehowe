-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.GKR.ScheduleFintype
public import GordieHowe.Model.IOP.Rounds
public import GordieHowe.ProofSystem.GKR.SourceCircuit

@[expose] public section

/-!
# The single-hand GKR schedule

The protocol of `lib/sumcheck/single_hand.h` on a layered circuit, layer by layer from the
outputs. A layer of input dimension `b` is the phase `layerPhase` of `layerLength b = 2 b + 4`
moves:

* the weights point (`V`): at the first layer the output weights and the layer's assertion
  weights (`FirstWeights`), at a later layer the previous layer's `alpha` and the layer's
  assertion weights (`PointWeights`), one assertion weight per assertion term (`assertCount`);
* `b` rounds (`IOP.rounds`): the prover's pair, then the challenge `z` in the field;
* the cross message `d` (`P`), the terminal challenge in `Ch` (`V`; embedded in the field
  without zero), the terminal pair `(m_A, m_B)` (`P`).

After the last layer the verifier draws the last `alpha` (`tailSpec` at the input). The whole
protocol is `spec`, of length `length`. Per-challenge errors (`error`): `1/|F|` at the first
weights point, `2/|F|` at the later weights points and the rounds, `2/|Ch|` at the terminals,
`1/|F|` at the last `alpha` (`lib/gordiehowe/compiler/compiled_domain.h`, `OwnRounds`).
-/

namespace GordieHowe.GKR.SingleHand

open IOP IOP.ProtocolSpec GKR.Schedule
open scoped NNReal

/-! ### Shapes -/

/-- **The number of assertion terms** of a layer: its terms with coefficient zero. -/
def assertCount {F : Type} [Field F] [DecidableEq F] {G W T : ℕ} (Q : GKR.Layer F G W T) : ℕ :=
  (Finset.univ.filter fun i : Fin T => (Q i).coefficient = 0).card

/-- **The weights point of a later layer**: the previous layer's `alpha` and one weight per
assertion term.

The assertion weights are independent uniform field elements, one per assertion term of the
layer; they are attached to the terms in the layer's term order (`assertRank`), as are those of
`FirstWeights`. -/
structure PointWeights (F : Type) (n : ℕ) where
  /-- The previous layer's combination challenge. -/
  alpha : F
  /-- The assertion weights. -/
  rho : Fin n → F
deriving DecidableEq

/-- **The weights point of the first layer**: one weight per output index in `Out` and one per
assertion term. -/
structure FirstWeights (F Out : Type) (n : ℕ) where
  /-- The output weights. -/
  out : Out → F
  /-- The assertion weights. -/
  rho : Fin n → F

/-- The later weights point as a pair. -/
def PointWeights.equiv (F : Type) (n : ℕ) : PointWeights F n ≃ F × (Fin n → F) where
  toFun w := (w.alpha, w.rho)
  invFun w := ⟨w.1, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The first weights point as a pair. -/
def FirstWeights.equiv (F Out : Type) (n : ℕ) : FirstWeights F Out n ≃ (Out → F) × (Fin n → F) where
  toFun w := (w.out, w.rho)
  invFun w := ⟨w.1, w.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The later weights points are finite over a finite field. -/
instance (F : Type) [Fintype F] [DecidableEq F] (n : ℕ) : Fintype (PointWeights F n) :=
  Fintype.ofEquiv _ (PointWeights.equiv F n).symm

/-- The later weights points are nonempty. -/
instance (F : Type) [Nonempty F] (n : ℕ) : Nonempty (PointWeights F n) :=
  (PointWeights.equiv F n).nonempty

/-- The default later weights point: `0` everywhere. -/
instance (F : Type) [Zero F] (n : ℕ) : Inhabited (PointWeights F n) :=
  ⟨(PointWeights.equiv F n).symm 0⟩

/-- The first weights points are finite over a finite field and finitely many outputs. -/
instance (F Out : Type) [Fintype F] [DecidableEq F] [Fintype Out] [DecidableEq Out] (n : ℕ) :
    Fintype (FirstWeights F Out n) :=
  Fintype.ofEquiv _ (FirstWeights.equiv F Out n).symm

/-- The first weights points are nonempty. -/
instance (F Out : Type) [Nonempty F] (n : ℕ) : Nonempty (FirstWeights F Out n) :=
  (FirstWeights.equiv F Out n).nonempty

/-- The default first weights point: `0` everywhere. -/
instance (F Out : Type) [Zero F] (n : ℕ) : Inhabited (FirstWeights F Out n) :=
  ⟨(FirstWeights.equiv F Out n).symm 0⟩

/-- The first weights points have decidable equality. -/
instance (F Out : Type) [DecidableEq F] [Fintype Out] [DecidableEq Out] (n : ℕ) :
    DecidableEq (FirstWeights F Out n) :=
  (FirstWeights.equiv F Out n).decidableEq

/-! ### One layer -/

variable (F : Type) [Field F]

/-- **The moves of one layer** of input dimension `b`: the weights point, `b` rounds of two moves,
the cross message, the terminal challenge and the terminal pair. -/
def layerLength (b : ℕ) : ℕ := 1 + (roundLength b + (1 + (1 + 1)))

/-- One layer has `2 b + 4` moves. -/
@[simp] theorem layerLength_eq (b : ℕ) : layerLength b = 2 * b + 4 := by
  simp only [layerLength, roundLength_eq]
  omega

/-- **One layer's phase**, with weights point `Wt` and terminal challenge type `Ch`. -/
def layerPhase (Ch Wt : Type) (b : ℕ) : ProtocolSpec (layerLength b) :=
  one .V_to_P Wt ++ (rounds F b ++ (one .P_to_V F ++ (one .V_to_P Ch ++ one .P_to_V (F × F))))

/-! ### The circuit -/

/-- **The moves of the layers of a circuit** after the first, and the last `alpha`. -/
def tailLength {d : ℕ} : GKR.Circuit F d → ℕ
  | .input _ => 1
  | .layer (inDim := b) _ tail => layerLength b + tailLength tail

variable [DecidableEq F] (Ch : Type)

/-- **The layers of a circuit** as phases, then the last `alpha` (at the input). -/
def tailSpec : {d : ℕ} → (C : GKR.Circuit F d) → ProtocolSpec (tailLength F C)
  | _, .input _ => one .V_to_P F
  | _, .layer (inDim := b) Q tail =>
    layerPhase F Ch (PointWeights F (assertCount Q)) b ++ tailSpec tail

/-- **The moves of the single-hand protocol** of a layered circuit. -/
def length {d : ℕ} (S : LayeredCircuit F d) : ℕ := layerLength S.inDim + tailLength F S.tail

/-- **The single-hand protocol** of a layered circuit, with output weights indexed by `Out` and
terminal challenges in `Ch`. -/
def spec (Out : Type) {d : ℕ} (S : LayeredCircuit F d) : ProtocolSpec (length F S) :=
  layerPhase F Ch (FirstWeights F Out (assertCount S.layer)) S.inDim ++ tailSpec F Ch S.tail

omit [Field F] [DecidableEq F] in
/-- The layers after the first and the last `alpha` have `2 · dims + 4 · depth + 1` moves. -/
theorem tailLength_eq {d : ℕ} (C : GKR.Circuit F d) :
    tailLength F C = 2 * CircuitBudget.dimensions C + 4 * C.depth + 1 := by
  induction C with
  | input => rfl
  | layer Q tail ih =>
    simp only [tailLength, layerLength_eq, ih, CircuitBudget.dimensions, Circuit.depth]
    ring

/-! ### Finite, nonempty, decidable challenge and message types -/

variable {F Ch}

/-- The challenge types of a layer's phase are finite. -/
instance layerPhase_fintype [Fintype F] [Fintype Ch] {Wt : Type} [Fintype Wt] (b : ℕ) :
    ∀ i : (layerPhase F Ch Wt b).ChallengeIdx, Fintype ((layerPhase F Ch Wt b).Challenge i) :=
  appendFintype one_fintype (appendFintype (rounds_fintype F b)
    (appendFintype one_fintype (appendFintype one_fintype one_fintype)))

/-- The challenge types of a layer's phase have decidable equality. -/
instance layerPhase_decidableEq [DecidableEq Ch] {Wt : Type} [DecidableEq Wt] (b : ℕ) :
    ∀ i : (layerPhase F Ch Wt b).ChallengeIdx, DecidableEq ((layerPhase F Ch Wt b).Challenge i) :=
  @append_challenge_decidableEq _ _ _ _ one_decidableEq
    (@append_challenge_decidableEq _ _ _ _ (rounds_decidableEq F b)
      (@append_challenge_decidableEq _ _ _ _ one_decidableEq
        (@append_challenge_decidableEq _ _ _ _ one_decidableEq one_decidableEq)))

/-- The challenge types of a layer's phase are nonempty. -/
instance layerPhase_nonempty [Nonempty Ch] {Wt : Type} [Nonempty Wt] (b : ℕ) :
    ∀ i : (layerPhase F Ch Wt b).ChallengeIdx, Nonempty ((layerPhase F Ch Wt b).Challenge i) :=
  haveI : Nonempty F := ⟨0⟩
  inferInstanceAs (∀ i : (one .V_to_P Wt ++ (rounds F b ++ (one .P_to_V F ++
      (one .V_to_P Ch ++ one .P_to_V (F × F))))).ChallengeIdx,
    Nonempty ((one .V_to_P Wt ++ (rounds F b ++ (one .P_to_V F ++
      (one .V_to_P Ch ++ one .P_to_V (F × F))))).Challenge i))

/-- The default challenges of a layer's phase. -/
instance layerPhase_inhabited [Inhabited Ch] {Wt : Type} [Inhabited Wt] (b : ℕ) :
    ∀ i : (layerPhase F Ch Wt b).ChallengeIdx, Inhabited ((layerPhase F Ch Wt b).Challenge i) :=
  inferInstanceAs (∀ i : (one .V_to_P Wt ++ (rounds F b ++ (one .P_to_V F ++
      (one .V_to_P Ch ++ one .P_to_V (F × F))))).ChallengeIdx,
    Inhabited ((one .V_to_P Wt ++ (rounds F b ++ (one .P_to_V F ++
      (one .V_to_P Ch ++ one .P_to_V (F × F))))).Challenge i))

/-- The message types of a layer's phase are finite. -/
instance layerPhase_typeFintype [Fintype F] [Fintype Ch] {Wt : Type} [Fintype Wt] (b : ℕ) :
    ∀ i, Fintype ((layerPhase F Ch Wt b).Type i) :=
  @ProtocolSpec.appendTypeFintype _ _ _ _ one_typeFintype
    (@ProtocolSpec.appendTypeFintype _ _ _ _ (rounds_typeFintype b)
      (@ProtocolSpec.appendTypeFintype _ _ _ _ one_typeFintype
        (@ProtocolSpec.appendTypeFintype _ _ _ _ one_typeFintype one_typeFintype)))

/-- The message types of a layer's phase are nonempty. -/
instance layerPhase_typeNonempty [Nonempty Ch] {Wt : Type} [Nonempty Wt] (b : ℕ) :
    ∀ i, Nonempty ((layerPhase F Ch Wt b).Type i) :=
  haveI : Nonempty F := ⟨0⟩
  @ProtocolSpec.appendTypeNonempty _ _ _ _ one_typeNonempty
    (@ProtocolSpec.appendTypeNonempty _ _ _ _ (rounds_typeNonempty b)
      (@ProtocolSpec.appendTypeNonempty _ _ _ _ one_typeNonempty
        (@ProtocolSpec.appendTypeNonempty _ _ _ _ one_typeNonempty one_typeNonempty)))

/-- The challenge types of the later layers' phases are finite. -/
instance tailSpec_fintype [Fintype F] [Fintype Ch] : {d : ℕ} → (C : GKR.Circuit F d) →
    ∀ i : (tailSpec F Ch C).ChallengeIdx, Fintype ((tailSpec F Ch C).Challenge i)
  | _, .input _ => one_fintype
  | _, .layer (inDim := b) _ tail => appendFintype (layerPhase_fintype b) (tailSpec_fintype tail)

/-- The challenge types of the later layers' phases have decidable equality. -/
instance tailSpec_decidableEq [DecidableEq Ch] : {d : ℕ} → (C : GKR.Circuit F d) →
    ∀ i : (tailSpec F Ch C).ChallengeIdx, DecidableEq ((tailSpec F Ch C).Challenge i)
  | _, .input _ => one_decidableEq
  | _, .layer (inDim := b) _ tail =>
    @append_challenge_decidableEq _ _ _ _ (layerPhase_decidableEq b) (tailSpec_decidableEq tail)

/-- The challenge types of the later layers' phases are nonempty. -/
instance tailSpec_nonempty [Nonempty Ch] : {d : ℕ} → (C : GKR.Circuit F d) →
    ∀ i : (tailSpec F Ch C).ChallengeIdx, Nonempty ((tailSpec F Ch C).Challenge i)
  | _, .input _ => haveI : Nonempty F := ⟨0⟩; one_nonempty
  | _, .layer (inDim := b) _ tail =>
    haveI : Nonempty F := ⟨0⟩
    @append_challenge_nonempty _ _ _ _ (layerPhase_nonempty b) (tailSpec_nonempty tail)

/-- The default challenges of the later layers' phases. -/
instance tailSpec_inhabited [Inhabited Ch] : {d : ℕ} → (C : GKR.Circuit F d) →
    ∀ i : (tailSpec F Ch C).ChallengeIdx, Inhabited ((tailSpec F Ch C).Challenge i)
  | _, .input _ => one_challenge_inhabitedOfZero
  | _, .layer (inDim := b) _ tail =>
    @append_challenge_inhabited _ _ _ _ (layerPhase_inhabited b) (tailSpec_inhabited tail)

/-- The message types of the later layers' phases are finite. -/
instance tailSpec_typeFintype [Fintype F] [Fintype Ch] : {d : ℕ} → (C : GKR.Circuit F d) →
    ∀ i, Fintype ((tailSpec F Ch C).Type i)
  | _, .input _ => one_typeFintype
  | _, .layer (inDim := b) Q tail =>
    letI := tailSpec_typeFintype tail
    inferInstanceAs (∀ i, Fintype ((layerPhase F Ch (PointWeights F (assertCount Q)) b ++
      tailSpec F Ch tail).Type i))

/-- The message types of the later layers' phases are nonempty. -/
instance tailSpec_typeNonempty [Nonempty Ch] : {d : ℕ} → (C : GKR.Circuit F d) →
    ∀ i, Nonempty ((tailSpec F Ch C).Type i)
  | _, .input _ => haveI : Nonempty F := ⟨0⟩; one_typeNonempty
  | _, .layer (inDim := b) Q tail =>
    haveI := tailSpec_typeNonempty tail
    haveI : Nonempty F := ⟨0⟩
    inferInstanceAs (∀ i, Nonempty ((layerPhase F Ch (PointWeights F (assertCount Q)) b ++
      tailSpec F Ch tail).Type i))

variable {Out : Type} {d : ℕ}

/-- The challenge types of the single-hand protocol are finite. -/
instance spec_fintype [Fintype F] [Fintype Ch] [Fintype Out] [DecidableEq Out]
    (S : LayeredCircuit F d) :
    ∀ i : (spec F Ch Out S).ChallengeIdx, Fintype ((spec F Ch Out S).Challenge i) :=
  appendFintype (layerPhase_fintype S.inDim) (tailSpec_fintype S.tail)

/-- The challenge types of the single-hand protocol have decidable equality. -/
instance spec_decidableEq [DecidableEq Ch] [Fintype Out] [DecidableEq Out]
    (S : LayeredCircuit F d) :
    ∀ i : (spec F Ch Out S).ChallengeIdx, DecidableEq ((spec F Ch Out S).Challenge i) :=
  @append_challenge_decidableEq _ _ _ _ (layerPhase_decidableEq S.inDim)
    (tailSpec_decidableEq S.tail)

/-- The challenge types of the single-hand protocol are nonempty. -/
instance spec_nonempty [Nonempty Ch] (S : LayeredCircuit F d) :
    ∀ i : (spec F Ch Out S).ChallengeIdx, Nonempty ((spec F Ch Out S).Challenge i) :=
  haveI : Nonempty F := ⟨0⟩
  @append_challenge_nonempty _ _ _ _ (layerPhase_nonempty S.inDim) (tailSpec_nonempty S.tail)

/-- The default challenges of the single-hand protocol. -/
instance spec_inhabited [Inhabited Ch] (S : LayeredCircuit F d) :
    ∀ i : (spec F Ch Out S).ChallengeIdx, Inhabited ((spec F Ch Out S).Challenge i) :=
  @append_challenge_inhabited _ _ _ _ (layerPhase_inhabited S.inDim) (tailSpec_inhabited S.tail)

/-- The message types of the single-hand protocol are finite. -/
instance spec_typeFintype [Fintype F] [Fintype Ch] [Fintype Out] [DecidableEq Out]
    (S : LayeredCircuit F d) : ∀ i, Fintype ((spec F Ch Out S).Type i) :=
  inferInstanceAs (∀ i, Fintype ((layerPhase F Ch (FirstWeights F Out (assertCount S.layer))
    S.inDim ++ tailSpec F Ch S.tail).Type i))

/-- The message types of the single-hand protocol are nonempty. -/
instance spec_typeNonempty [Nonempty Ch] (S : LayeredCircuit F d) :
    ∀ i, Nonempty ((spec F Ch Out S).Type i) :=
  haveI : Nonempty F := ⟨0⟩
  inferInstanceAs (∀ i, Nonempty ((layerPhase F Ch (FirstWeights F Out (assertCount S.layer))
    S.inDim ++ tailSpec F Ch S.tail).Type i))

/-! ### Errors -/

variable [Fintype F] [Fintype Ch]

/-- **The errors of one layer**: `w` at the weights point, `2/|F|` at each round, `2/|Ch|` at the
terminal challenge (`0` at the prover moves, which have no challenge). -/
noncomputable def layerError {Wt : Type} (w : ℝ≥0) (b : ℕ) :
    (layerPhase F Ch Wt b).ChallengeIdx → ℝ≥0 :=
  appendError (fun _ => w) (appendError (fun _ => 2 / Fintype.card F)
    (appendError (fun _ => 0) (appendError (fun _ => 2 / Fintype.card Ch) fun _ => 0)))

/-- **The errors of the later layers and the last `alpha`**: `2/|F|` at each weights point,
`1/|F|` at the last `alpha`. -/
noncomputable def tailError : {d : ℕ} → (C : GKR.Circuit F d) →
    (tailSpec F Ch C).ChallengeIdx → ℝ≥0
  | _, .input _ => fun _ => 1 / Fintype.card F
  | _, .layer (inDim := b) _ tail =>
    appendError (layerError (2 / Fintype.card F) b) (tailError tail)

/-- **The errors of the single-hand protocol** (`compiled_domain.h`, `OwnRounds::rounds`):
`1/|F|` at the first weights point, then the later layers' and the last `alpha`'s. -/
noncomputable def error (S : LayeredCircuit F d) : (spec F Ch Out S).ChallengeIdx → ℝ≥0 :=
  appendError (layerError (1 / Fintype.card F) S.inDim) (tailError S.tail)

end GordieHowe.GKR.SingleHand
