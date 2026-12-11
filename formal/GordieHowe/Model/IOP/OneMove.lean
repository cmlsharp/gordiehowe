-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import Mathlib.Algebra.Field.Basic
public import GordieHowe.Model.IOP.Append
public import GordieHowe.Model.IOP.UniformTranscript

@[expose] public section

/-!
# One-move protocols and alternating rounds

The building blocks of typed protocol specifications: a single typed message with its fixed
sender (`one`), the empty protocol (`empty`), and the alternating rounds of a pair message and a
scalar challenge (`rounds`, `roundLength k = 2 k` moves), with the reading of a completed
one-move phase (`oneValue`, `head`), the agreement and update lemmas of appended transcripts,
the finite, nonempty and decidable challenge and message types of these protocols, and the
indices of the rounds' challenges (`roundIndex`, `roundChallenge`, `roundUpdate`).
-/

namespace GordieHowe.IOP

variable (F : Type) [Field F]

/-- A single typed message with its fixed sender. -/
def one (dir : Direction) (Msg : Type) : ProtocolSpec 1 where
  dir _ := dir
  «Type» _ := Msg

def empty : ProtocolSpec 0 where
  dir := Fin.elim0
  «Type» := Fin.elim0

/-- Two moves per omitted-p(1) sumcheck round. -/
def roundLength : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + (1 + roundLength k)

@[simp] theorem roundLength_eq (k : ℕ) : roundLength k = 2 * k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [roundLength, ih]; omega

def rounds : (k : ℕ) → ProtocolSpec (roundLength k)
  | 0 => empty
  | k + 1 => one .P_to_V (F × F) ++ (one .V_to_P F ++ rounds k)

/-- Read the completed one-message phase without imposing message semantics. -/
def oneValue {dir : Direction} {Msg : Type}
    (tr : (one dir Msg).Transcript (Fin.last 1)) : Msg := tr ⟨0, by decide⟩

/-- The first message of a phase is available as soon as one message exists. -/
def head {dir : Direction} {Msg : Type} {n : ℕ} {Q : ProtocolSpec n}
    {m : Fin (1 + n + 1)} (tr : (one dir Msg ++ Q).Transcript m)
    (hm : 1 ≤ m.val) : Msg := oneValue (tr.fst (Fin.last 1) hm)

/-- Reading the first message is invariant under later transcript extension. -/
theorem head_concat {dir : Direction} {Msg : Type} {n : ℕ} {Q : ProtocolSpec n}
    {m : Fin (1 + n)} (tr : (one dir Msg ++ Q).Transcript m.castSucc)
    (msg : (one dir Msg ++ Q).Type m) (hm : 1 ≤ m.val) :
    head ((one dir Msg ++ Q).concat tr msg) (by simp) = head tr hm := by
  unfold head
  rw [ProtocolSpec.Transcript.fst_concat_of_le _ _ _ hm]

/-- Agreement through a global position restricts to the first appended phase. -/
theorem left_agrees {a b : ℕ} {A : ProtocolSpec a} {B : ProtocolSpec b}
    (tr tr' : (A ++ B).Transcript (Fin.last (a+b))) (k : ℕ)
    (h : ∀ j, j.val ≤ k → tr j = tr' j) :
    ∀ j, j.val ≤ k → tr.left j = tr'.left j := by
  intro j hj
  simp only [ProtocolSpec.Transcript.left, ProtocolSpec.Transcript.right, ProtocolSpec.Transcript.fst, Prod.fst]
  congr 1
  exact h ⟨j.val, by simpa using Nat.lt_add_right b j.isLt⟩ hj

/-- Agreement in a later phase uses its global offset. -/
theorem right_agrees {a b : ℕ} {A : ProtocolSpec a} {B : ProtocolSpec b}
    (tr tr' : (A ++ B).Transcript (Fin.last (a+b))) (k : ℕ)
    (h : ∀ j, j.val ≤ a+k → tr j = tr' j) :
    ∀ j, j.val ≤ k → tr.right j = tr'.right j := by
  intro j hj
  simp only [ProtocolSpec.Transcript.left, ProtocolSpec.Transcript.right, ProtocolSpec.Transcript.snd, Prod.snd]
  congr 1
  exact h ⟨a+j.val, by simpa using Nat.add_lt_add_left j.isLt a⟩ (Nat.add_le_add_left hj a)

/-- Replacing a message in the second phase leaves the entire first phase fixed. -/
theorem left_update_right {a b : ℕ} {A : ProtocolSpec a} {B : ProtocolSpec b}
    (tr : (A ++ B).Transcript (Fin.last (a+b))) (i : Fin b)
    (msg : (A ++ B).Type (i.natAdd a)) :
    (ProtocolSpec.Transcript.left (P₁ := A) (P₂ := B) (Function.update tr (i.natAdd a) msg)) = tr.left := by
  classical
  funext j
  simp only [ProtocolSpec.Transcript.left, ProtocolSpec.Transcript.right, ProtocolSpec.Transcript.fst, Prod.fst]
  congr 1
  apply Function.update_of_ne
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_natAdd] at this
  have hj : j.val < a := j.isLt
  omega

/-- Replacing an earlier message leaves the entire second phase fixed. -/
theorem right_update_left {a b : ℕ} {A : ProtocolSpec a} {B : ProtocolSpec b}
    (tr : (A ++ B).Transcript (Fin.last (a+b))) (i : Fin a)
    (msg : (A ++ B).Type (i.castAdd b)) :
    (ProtocolSpec.Transcript.right (P₁ := A) (P₂ := B) (Function.update tr (i.castAdd b) msg)) = tr.right := by
  classical
  funext j
  simp only [ProtocolSpec.Transcript.left, ProtocolSpec.Transcript.right, ProtocolSpec.Transcript.snd, Prod.snd]
  congr 1
  apply Function.update_of_ne
  intro h
  have := congrArg Fin.val h
  simp only [Fin.val_castAdd] at this
  have hi : i.val < a := i.isLt
  omega

/-- Updating a first-phase message projects to precisely that local update. -/
theorem left_update_left {a b : ℕ} {A : ProtocolSpec a} {B : ProtocolSpec b}
    (tr : (A ++ B).Transcript (Fin.last (a+b))) (i : Fin a)
    (msg : (A ++ B).Type (i.castAdd b)) :
    (ProtocolSpec.Transcript.left (P₁ := A) (P₂ := B)
      (Function.update tr (i.castAdd b) msg)) =
    Function.update tr.left i (cast (ProtocolSpec.append_Type_castAdd i) msg) := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    exact (congrArg (cast (ProtocolSpec.append_Type_castAdd i))
      (Function.update_self (i.castAdd b) msg tr)).trans
      (Function.update_self i (cast (ProtocolSpec.append_Type_castAdd i) msg) tr.left).symm
  · have hn : (⟨j.val, by have := j.isLt; simp_all; omega⟩ : Fin (a+b)) ≠ i.castAdd b := by
      intro he
      exact h (Fin.ext (congrArg (fun z : Fin (a+b) => z.val) he))
    simp only [ProtocolSpec.Transcript.left, ProtocolSpec.Transcript.right, ProtocolSpec.Transcript.fst, Prod.fst]
    exact (congrArg (cast (ProtocolSpec.append_Type_castAdd j))
      (Function.update_of_ne hn msg tr)).trans
      (Function.update_of_ne h (cast (ProtocolSpec.append_Type_castAdd i) msg) tr.left).symm

/-- Updating a second-phase message projects to precisely that local update. -/
theorem right_update_right {a b : ℕ} {A : ProtocolSpec a} {B : ProtocolSpec b}
    (tr : (A ++ B).Transcript (Fin.last (a+b))) (i : Fin b)
    (msg : (A ++ B).Type (i.natAdd a)) :
    (ProtocolSpec.Transcript.right (P₁ := A) (P₂ := B)
      (Function.update tr (i.natAdd a) msg)) =
    Function.update tr.right i (cast (ProtocolSpec.append_Type_natAdd i) msg) := by
  classical
  funext j
  by_cases h : j = i
  · subst j
    exact (congrArg (cast (ProtocolSpec.append_Type_natAdd i))
      (Function.update_self (i.natAdd a) msg tr)).trans
      (Function.update_self i (cast (ProtocolSpec.append_Type_natAdd i) msg) tr.right).symm
  · have hn : (⟨a+j.val, by simpa using Nat.add_lt_add_left j.isLt a⟩ : Fin (a+b)) ≠ i.natAdd a := by
      intro he
      apply h
      apply Fin.ext
      have := congrArg Fin.val he
      simpa using this
    simp only [ProtocolSpec.Transcript.left, ProtocolSpec.Transcript.right, ProtocolSpec.Transcript.snd, Prod.snd]
    exact (congrArg (cast (ProtocolSpec.append_Type_natAdd j))
      (Function.update_of_ne hn msg tr)).trans
      (Function.update_of_ne h (cast (ProtocolSpec.append_Type_natAdd i) msg) tr.right).symm

instance one_inhabited {dir : Direction} {Msg : Type} [Inhabited Msg]
    (i : Fin 1) : Inhabited ((one dir Msg).Type i) := inferInstanceAs (Inhabited Msg)

def appendInhabited {a b : ℕ} {A : ProtocolSpec a} {B : ProtocolSpec b}
    (fa : ∀ i, Inhabited (A.Type i)) (fb : ∀ i, Inhabited (B.Type i)) :
    ∀ i, Inhabited ((A ++ B).Type i) := by
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [ProtocolSpec.append_Type_castAdd]
    exact fa j
  · rw [ProtocolSpec.append_Type_natAdd]
    exact fb j

instance rounds_inhabited (k : ℕ) : ∀ i, Inhabited ((rounds F k).Type i) := by
  letI : Inhabited F := ⟨0⟩
  induction k with
  | zero => exact fun i => i.elim0
  | succ k ih => exact appendInhabited one_inhabited (appendInhabited one_inhabited ih)

instance one_fintype {dir : Direction} {Msg : Type} [Fintype Msg]
    : ∀ i : (one dir Msg).ChallengeIdx, Fintype ((one dir Msg).Challenge i) :=
  fun _ => inferInstanceAs (Fintype Msg)

instance empty_fintype (i : empty.ChallengeIdx) : Fintype (empty.Challenge i) := i.1.elim0

instance one_nonempty {dir : Direction} {Msg : Type} [Nonempty Msg] :
    ∀ i : (one dir Msg).ChallengeIdx, Nonempty ((one dir Msg).Challenge i) :=
  fun _ => inferInstanceAs (Nonempty Msg)

/-- A prover message round has no challenge, so its challenge types are nonempty
vacuously. -/
instance one_P_to_V_nonempty {Msg : Type} :
    ∀ i : (one .P_to_V Msg).ChallengeIdx, Nonempty ((one .P_to_V Msg).Challenge i) :=
  fun i => absurd i.2 (by simp [one])

instance empty_nonempty (i : empty.ChallengeIdx) : Nonempty (empty.Challenge i) := i.1.elim0

instance one_challenge_inhabited {dir : Direction} {Msg : Type} [Inhabited Msg] :
    ∀ i : (one dir Msg).ChallengeIdx, Inhabited ((one dir Msg).Challenge i) :=
  fun _ => inferInstanceAs (Inhabited Msg)

/-- A challenge of a type with a zero (a field, its tuples and products) defaults to `0`. -/
instance (priority := low) one_challenge_inhabitedOfZero {dir : Direction} {Msg : Type}
    [Zero Msg] : ∀ i : (one dir Msg).ChallengeIdx, Inhabited ((one dir Msg).Challenge i) :=
  fun _ => ⟨(0 : Msg)⟩

/-- A prover message round has no challenge, so its challenge types are inhabited
vacuously. -/
instance one_P_to_V_inhabited {Msg : Type} :
    ∀ i : (one .P_to_V Msg).ChallengeIdx, Inhabited ((one .P_to_V Msg).Challenge i) :=
  fun i => absurd i.2 (by simp [one])

instance empty_inhabited (i : empty.ChallengeIdx) : Inhabited (empty.Challenge i) := i.1.elim0

def appendFintype {a b : ℕ} {A : ProtocolSpec a} {B : ProtocolSpec b}
    (fa : ∀ i, Fintype (A.Challenge i)) (fb : ∀ i, Fintype (B.Challenge i)) :
    ∀ i : (A ++ B).ChallengeIdx, Fintype ((A ++ B).Challenge i) := by
  letI := fa
  letI := fb
  intro i
  infer_instance

instance rounds_fintype [Fintype F] (k : ℕ) :
    ∀ i : (rounds F k).ChallengeIdx, Fintype ((rounds F k).Challenge i) := by
  induction k with
  | zero => exact empty_fintype
  | succ k ih => exact appendFintype one_fintype (appendFintype one_fintype ih)

instance one_decidableEq {dir : Direction} {Msg : Type} [DecidableEq Msg] :
    ∀ i : (one dir Msg).ChallengeIdx, DecidableEq ((one dir Msg).Challenge i) :=
  fun _ => inferInstanceAs (DecidableEq Msg)

instance empty_decidableEq (i : empty.ChallengeIdx) : DecidableEq (empty.Challenge i) := i.1.elim0

instance rounds_decidableEq [DecidableEq F] :
    (k : ℕ) → ∀ i : (rounds F k).ChallengeIdx, DecidableEq ((rounds F k).Challenge i)
  | 0 => empty_decidableEq
  | k + 1 =>
    @ProtocolSpec.append_challenge_decidableEq _ _ (one .P_to_V (F × F))
      (one .V_to_P F ++ rounds F k) one_decidableEq
      (@ProtocolSpec.append_challenge_decidableEq _ _ (one .V_to_P F) (rounds F k) one_decidableEq
        (rounds_decidableEq k))

/-- The unique verifier message of a one-move phase. -/
def verifierIndex (Msg : Type) : (one .V_to_P Msg).ChallengeIdx ≃ Unit where
  toFun _ := ()
  invFun _ := ⟨0, rfl⟩
  left_inv i := by apply Subtype.ext; exact Fin.eq_zero i.1 |>.symm
  right_inv _ := rfl

/-- Prover-only phases contribute no challenge indices. -/
def skipProver {n : ℕ} (Msg : Type) (P : ProtocolSpec n) :
    (one .P_to_V Msg ++ P).ChallengeIdx ≃ P.ChallengeIdx :=
  ProtocolSpec.challengeIdxEquiv.trans
    { toFun := Sum.elim (fun i => nomatch i.2) id
      invFun := Sum.inr
      left_inv := by intro i; cases i with
        | inl i => cases i.2
        | inr i => rfl
      right_inv := fun _ => rfl }

@[simp] theorem skipProver_inr {n : ℕ} (Msg : Type) (P : ProtocolSpec n)
    (i : P.ChallengeIdx) : skipProver Msg P (ProtocolSpec.ChallengeIdx.inr i) = i :=
  (skipProver Msg P).apply_symm_apply i

/-- Zero is the current round; successors are the remaining rounds. -/
def unitFin (k : ℕ) : Unit ⊕ Fin k ≃ Fin (k+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) (fun i => .inr i)
  left_inv x := by cases x with | inl x => cases x; rfl | inr x => rfl
  right_inv x := by refine Fin.cases ?_ (fun _ => rfl) x; rfl

def roundIndex : (k : ℕ) → (rounds F k).ChallengeIdx ≃ Fin k
  | 0 => { toFun := fun i => i.1.elim0, invFun := Fin.elim0,
           left_inv := fun i => i.1.elim0, right_inv := fun i => i.elim0 }
  | k+1 => (skipProver (F×F) _).trans
      (ProtocolSpec.challengeIdxEquiv.trans
        ((Equiv.sumCongr (verifierIndex F) (roundIndex k)).trans (unitFin k)))

/-- Actual scalar challenge location of an interleaved round. -/
def roundChallenge : (k : ℕ) → Fin k → (rounds F k).ChallengeIdx
  | 0, j => j.elim0
  | k+1, j => Fin.cases
      (ProtocolSpec.ChallengeIdx.inr (ProtocolSpec.ChallengeIdx.inl ⟨0,rfl⟩))
      (fun i => ProtocolSpec.ChallengeIdx.inr (ProtocolSpec.ChallengeIdx.inr (roundChallenge k i))) j

@[simp] theorem roundIndex_roundChallenge (k : ℕ) (j : Fin k) :
    roundIndex F k (roundChallenge F k j) = j := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · change unitFin k ((Equiv.sumCongr (verifierIndex F) (roundIndex F k))
        (ProtocolSpec.challengeIdxEquiv (skipProver (F×F) _
          (ProtocolSpec.ChallengeIdx.inr (ProtocolSpec.ChallengeIdx.inr
            (roundChallenge F k i)))))) = i.succ
      rw [skipProver_inr, ProtocolSpec.challengeIdxEquiv_inr]
      exact congrArg Fin.succ (ih i)

@[simp] theorem roundIndex_symm (k : ℕ) (j : Fin k) :
    (roundIndex F k).symm j = roundChallenge F k j := by
  apply (roundIndex F k).injective
  simp only [Equiv.apply_symm_apply, roundIndex_roundChallenge]

theorem roundChallenge_val (k : ℕ) (j : Fin k) :
    (roundChallenge F k j).1.val = 2*j.val+1 := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · change 1+(1+(roundChallenge F k i).1.val) = 2*(i.val+1)+1
      rw [ih]
      omega

/-- All interleaved challenge coordinates have exactly the scalar field type. -/
theorem roundChallenge_type (k : ℕ) (j : Fin k) :
    (rounds F k).Challenge (roundChallenge F k j) = F := by
  induction k with
  | zero => exact j.elim0
  | succ k ih =>
    refine Fin.cases ?_ (fun i => ?_) j
    · rfl
    · change (one .P_to_V (F×F) ++ (one .V_to_P F ++ rounds F k)).Challenge
        (ProtocolSpec.ChallengeIdx.inr (ProtocolSpec.ChallengeIdx.inr (roundChallenge F k i))) = F
      rw [ProtocolSpec.append_Challenge_inr, ProtocolSpec.append_Challenge_inr]
      exact ih i

/-- Replace a scalar verifier challenge in the actual typed transcript. -/
def roundUpdate (k : ℕ) (tr : (rounds F k).Transcript (Fin.last (roundLength k)))
    (j : Fin k) (x : F) : (rounds F k).Transcript (Fin.last (roundLength k)) :=
  Function.update tr (roundChallenge F k j).1 (cast (roundChallenge_type F k j).symm x)

/-- The first prover message precedes every challenge and is unchanged. -/
theorem roundUpdate_first (k : ℕ)
    (tr : (rounds F (k+1)).Transcript (Fin.last (roundLength (k+1)))) (j : Fin (k+1)) (x : F) :
    (roundUpdate F (k+1) tr j x).left = tr.left := by
  refine Fin.cases ?_ (fun i => ?_) j
  · exact left_update_right tr _ _
  · exact left_update_right tr _ _

/-- Reading the selected scalar challenge returns its replacement exactly. -/
theorem roundUpdate_at (k : ℕ)
    (tr : (rounds F k).Transcript (Fin.last (roundLength k))) (j : Fin k) (x : F) :
    cast (roundChallenge_type F k j) (roundUpdate F k tr j x (roundChallenge F k j).1) = x := by
  unfold roundUpdate
  have h := Function.update_self (roundChallenge F k j).1
    (cast (roundChallenge_type F k j).symm x) tr
  exact (congrArg (cast (roundChallenge_type F k j)) h).trans (cast_cast _ _ _)

section Types

open ProtocolSpec

variable {F : Type} [Field F]

/-- The message type of a one-move protocol is finite when its message set is. -/
instance one_typeFintype {dir : Direction} {Msg : Type} [Fintype Msg] :
    ∀ i, Fintype ((one dir Msg).Type i) := fun _ => inferInstanceAs (Fintype Msg)

/-- The message type of a one-move protocol is nonempty when its message set is. -/
instance one_typeNonempty {dir : Direction} {Msg : Type} [Nonempty Msg] :
    ∀ i, Nonempty ((one dir Msg).Type i) := fun _ => inferInstanceAs (Nonempty Msg)

/-- The empty protocol has no message types. -/
instance empty_typeFintype : ∀ i, Fintype (empty.Type i) := fun i => i.elim0

/-- The empty protocol has no message types. -/
instance empty_typeNonempty : ∀ i, Nonempty (empty.Type i) := fun i => i.elim0

/-- The message types of the sumcheck phase are finite. -/
instance rounds_typeFintype [Fintype F] :
    (k : ℕ) → ∀ i, Fintype ((rounds F k).Type i)
  | 0 => fun i => i.elim0
  | k + 1 =>
    letI := rounds_typeFintype k
    inferInstanceAs (∀ i, Fintype ((one .P_to_V (F × F) ++ (one .V_to_P F ++ rounds F k)).Type i))

/-- The message types of the sumcheck phase are nonempty. -/
instance rounds_typeNonempty : (k : ℕ) → ∀ i, Nonempty ((rounds F k).Type i)
  | 0 => fun i => i.elim0
  | k + 1 =>
    haveI := rounds_typeNonempty k
    haveI : Nonempty F := ⟨0⟩
    inferInstanceAs (∀ i, Nonempty ((one .P_to_V (F × F) ++ (one .V_to_P F ++ rounds F k)).Type i))

end Types

end GordieHowe.IOP
