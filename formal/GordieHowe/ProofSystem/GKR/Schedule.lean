-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.GKR.CircuitProtocol
public import GordieHowe.Model.IOP.OneMove

@[expose] public section

/-!
# Typed no-copy Longfellow GKR schedule

The verifier first samples the initial point of `F^d`, for the circuit's output dimension `d`
(the paper's `ρ^(0) ← K^{m_0}`, prot:gkr). Each layer samples
alpha and beta, then interleaves a two-coordinate masked polynomial message
with its scalar challenge, in bit-first/hand-second order, and ends with two
masked wire claims. The terminal input-binding alpha is sampled last.
This describes transcript chronology rather than the serialization order of
`zk_proof.h`. Commitment and the packed terminal M message are separate phases.
-/
namespace GordieHowe.GKR.Schedule
open IOP

variable (F : Type) [Field F]

/-- Recursion follows the source circuit from output toward input. -/
def circuitLength {d : ℕ} : GKR.Circuit F d → ℕ
  | .input _ => 1
  | .layer (inDim := b) _ tail => 1 + (roundLength (2 * b) + (1 + circuitLength tail))

def circuit {d : ℕ} : (C : GKR.Circuit F d) → ProtocolSpec (circuitLength F C)
  | .input _ => one .V_to_P F
  | .layer (inDim := b) _ tail =>
    one .V_to_P (F × F) ++
      (rounds F (2 * b) ++ (one .P_to_V (F × F) ++ circuit tail))

/-- The initial verifier move: a point of `F^d`, for the output dimension `d`. -/
def initial (d : ℕ) : ProtocolSpec 1 := one .V_to_P (Fin d → F)

def spec {d : ℕ} (C : GKR.Circuit F d) : ProtocolSpec (1 + circuitLength F C) :=
  initial F d ++ circuit F C

/-- Completed initial verifier randomness and remaining circuit transcript. -/
def initialValues {d : ℕ} (C : GKR.Circuit F d)
    (tr : (spec F C).Transcript (Fin.last (1 + circuitLength F C))) :
    Fin d → F := oneValue tr.left

def circuitTranscript {d : ℕ} (C : GKR.Circuit F d)
    (tr : (spec F C).Transcript (Fin.last (1 + circuitLength F C))) :
    (circuit F C).Transcript (Fin.last (circuitLength F C)) := tr.right

/-- Decode the alternating prover pair and verifier scalar into round messages. -/
def roundMessages : (k : ℕ) →
    (rounds F k).Transcript (Fin.last (roundLength k)) →
    Fin k → LayerProtocol.Message F
  | 0, _ => Fin.elim0
  | k + 1, tr =>
    let pair := oneValue tr.left
    let rest := tr.right
    Fin.cases ⟨pair.1, pair.2, oneValue rest.left⟩ (roundMessages k rest.right)

/-- Exact recursive trace extraction from the typed circuit transcript. -/
def circuitTrace {d : ℕ} : (C : GKR.Circuit F d) →
    (circuit F C).Transcript (Fin.last (circuitLength F C)) → CircuitProtocol.Trace C
  | .input _, tr => oneValue tr
  | .layer (inDim := b) _ tail, tr =>
    let ab := oneValue tr.left
    let rest := tr.right
    let wc := oneValue rest.right.left
    { alpha := ab.1
      beta := ab.2
      rounds := fun i => roundMessages F (2*b) rest.left
        ⟨i.val, by simpa only [LayerSumcheck.schedule_length] using i.isLt⟩
      wc := ![wc.1, wc.2]
      tail := circuitTrace tail rest.right.right }

def trace {d : ℕ} (C : GKR.Circuit F d)
    (tr : (spec F C).Transcript (Fin.last (1 + circuitLength F C))) :
    CircuitProtocol.Trace C := circuitTrace F C (circuitTranscript F C tr)

@[simp] theorem roundMessages_zero (k : ℕ)
    (tr : (rounds F (k+1)).Transcript (Fin.last (roundLength (k+1)))) :
    roundMessages F (k+1) tr 0 =
      ⟨(oneValue tr.left).1, (oneValue tr.left).2,
        oneValue tr.right.left⟩ := rfl

@[simp] theorem roundMessages_succ (k : ℕ)
    (tr : (rounds F (k+1)).Transcript (Fin.last (roundLength (k+1)))) (i : Fin k) :
    roundMessages F (k+1) tr i.succ = roundMessages F k tr.right.right i := rfl

instance circuit_inhabited : {d : ℕ} → (C : GKR.Circuit F d) →
    ∀ i, Inhabited ((circuit F C).Type i)
  | _, .input _ =>
    letI : Inhabited F := ⟨0⟩
    one_inhabited
  | _, .layer (inDim := b) _ tail =>
    letI : Inhabited F := ⟨0⟩
    appendInhabited one_inhabited (appendInhabited (rounds_inhabited F (2 * b))
      (appendInhabited one_inhabited (circuit_inhabited tail)))

instance spec_inhabited {d : ℕ} (C : GKR.Circuit F d) (i) :
    Inhabited ((spec F C).Type i) := by
  letI : Inhabited F := ⟨0⟩
  exact appendInhabited one_inhabited (circuit_inhabited F C) i

instance circuit_fintype [Fintype F] : {d : ℕ} → (C : GKR.Circuit F d) →
    ∀ i : (circuit F C).ChallengeIdx, Fintype ((circuit F C).Challenge i)
  | _, .input _ => one_fintype
  | _, .layer (inDim := b) _ tail =>
    appendFintype one_fintype (appendFintype (rounds_fintype F (2 * b))
      (appendFintype one_fintype (circuit_fintype tail)))

instance spec_fintype [Fintype F] {d : ℕ} (C : GKR.Circuit F d)
    (i : (spec F C).ChallengeIdx) : Fintype ((spec F C).Challenge i) :=
  appendFintype one_fintype (circuit_fintype F C) i

instance circuit_decidableEq [DecidableEq F] : {d : ℕ} → (C : GKR.Circuit F d) →
    ∀ i : (circuit F C).ChallengeIdx, DecidableEq ((circuit F C).Challenge i)
  | _, .input _ => one_decidableEq
  | _, .layer (inDim := b) _ tail =>
    @ProtocolSpec.append_challenge_decidableEq _ _ (one .V_to_P (F × F)) _ one_decidableEq
      (@ProtocolSpec.append_challenge_decidableEq _ _ (rounds F (2 * b)) _
        (rounds_decidableEq F (2 * b))
        (@ProtocolSpec.append_challenge_decidableEq _ _ (one .P_to_V (F × F)) (circuit F tail)
          one_decidableEq (circuit_decidableEq tail)))

instance spec_decidableEq [DecidableEq F] {d : ℕ} (C : GKR.Circuit F d)
    (i : (spec F C).ChallengeIdx) : DecidableEq ((spec F C).Challenge i) :=
  @ProtocolSpec.append_challenge_decidableEq _ _ (initial F d) (circuit F C) one_decidableEq
    (circuit_decidableEq F C) i

/-- A decoded round depends only on the raw messages through its challenge. -/
theorem roundMessages_congr_at (k : ℕ) (j : Fin k)
    (tr tr' : (rounds F k).Transcript (Fin.last (roundLength k)))
    (h : ∀ i, i.val ≤ 2*j.val+1 → tr i = tr' i) :
    roundMessages F k tr j = roundMessages F k tr' j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    revert h
    refine Fin.cases ?_ (fun j => ?_) j
    · intro h
      have hpair : tr.left = tr'.left := by
        funext i
        apply left_agrees tr tr' 1 (fun i hi => h i hi) i
        have hi : i.val < 1 := i.isLt
        omega
      have hscalar : tr.right.left = tr'.right.left := by
        funext i
        apply left_agrees tr.right tr'.right 0
          (right_agrees tr tr' 0 (fun i hi => h i hi)) i
        have hi : i.val < 1 := i.isLt
        omega
      simp only [roundMessages_zero, hpair, hscalar]
    · intro h
      rw [roundMessages_succ, roundMessages_succ]
      apply ih j tr.right.right tr'.right.right
      intro i hi
      apply right_agrees tr.right tr'.right (2*j.val+1)
        (right_agrees tr tr' (1+(2*j.val+1)) ?_) i hi
      intro i hi
      apply h i
      change i.val ≤ 2*(j.val+1)+1
      omega

/-- The scalar challenge accessor is the corresponding typed raw coordinate. -/
theorem roundMessages_challenge (k : ℕ)
    (tr : (rounds F k).Transcript (Fin.last (roundLength k))) (j : Fin k) :
    (roundMessages F k tr j).challenge =
      cast (roundChallenge_type F k j) (tr (roundChallenge F k j).1) := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun j => ?_) j
    · simp only [roundMessages, roundChallenge, Fin.cases_zero, oneValue,
        ProtocolSpec.Transcript.left, ProtocolSpec.Transcript.right, ProtocolSpec.Transcript.fst,
        ProtocolSpec.Transcript.snd, cast_cast]
      rfl
    · refine (ih tr.right.right j).trans ?_
      dsimp only [ProtocolSpec.Transcript.left, ProtocolSpec.Transcript.right, ProtocolSpec.Transcript.snd]
      exact (cast_cast _ _ _).trans (cast_cast _ _ _)

end GordieHowe.GKR.Schedule
