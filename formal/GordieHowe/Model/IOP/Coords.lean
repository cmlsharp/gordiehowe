-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.Rounds
public import GordieHowe.Model.IOP.ValueFamily

@[expose] public section

/-!
# Verifier challenges one per move

`coords F m`: `m` verifier moves of one element of `F` each, with no prover move between
(`coordLength m = m` moves). Their challenges in order (`coordsOf`), the finite, nonempty and
decidable challenge and message types, the indices of the challenges (`coordIndex`), and the
honest transcript, which is the challenges (`coordsT`), a value family with no value
(`valuesBijective_coordsT`).
-/

namespace GordieHowe.IOP

open ProtocolSpec

variable (F : Type)

/-- **The moves of `m` challenges, one per move.** -/
def coordLength : ℕ → ℕ
  | 0 => 0
  | m + 1 => 1 + coordLength m

@[simp] theorem coordLength_eq (m : ℕ) : coordLength m = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [coordLength, ih]
    omega

/-- **`m` verifier challenges in `F`, one per move**, with no prover move between. -/
def coords : (m : ℕ) → ProtocolSpec (coordLength m)
  | 0 => empty
  | m + 1 => one .V_to_P F ++ coords m

variable {F}

/-- **The challenges of `coords F m`**, the first move first. -/
def coordsOf : (m : ℕ) → (coords F m).Transcript (Fin.last (coordLength m)) → Fin m → F
  | 0, _ => Fin.elim0
  | m + 1, tr => Fin.cons (oneValue tr.left) (coordsOf m tr.right)

variable (F)

/-- The challenge types of `coords F m` are finite. -/
instance coords_fintype [Fintype F] :
    (m : ℕ) → ∀ i : (coords F m).ChallengeIdx, Fintype ((coords F m).Challenge i)
  | 0 => empty_fintype
  | m + 1 => appendFintype one_fintype (coords_fintype m)

/-- The challenge types of `coords F m` have decidable equality. -/
instance coords_decidableEq [DecidableEq F] :
    (m : ℕ) → ∀ i : (coords F m).ChallengeIdx, DecidableEq ((coords F m).Challenge i)
  | 0 => empty_decidableEq
  | m + 1 =>
    @ProtocolSpec.append_challenge_decidableEq _ _ (one .V_to_P F) (coords F m) one_decidableEq
      (coords_decidableEq m)

/-- The challenge types of `coords F m` are nonempty. -/
instance coords_challengeNonempty [Nonempty F] :
    (m : ℕ) → ∀ i : (coords F m).ChallengeIdx, Nonempty ((coords F m).Challenge i)
  | 0 => empty_nonempty
  | m + 1 =>
    @ProtocolSpec.append_challenge_nonempty _ _ (one .V_to_P F) (coords F m) one_nonempty
      (coords_challengeNonempty m)

/-- The default challenges of `coords F m`: `0` in every round. -/
instance coords_challengeInhabited [Zero F] :
    (m : ℕ) → ∀ i : (coords F m).ChallengeIdx, Inhabited ((coords F m).Challenge i)
  | 0 => empty_inhabited
  | m + 1 =>
    @ProtocolSpec.append_challenge_inhabited _ _ (one .V_to_P F) (coords F m)
      one_challenge_inhabitedOfZero (coords_challengeInhabited m)

/-- The message types of `coords F m` are finite. -/
instance coords_typeFintype [Fintype F] : (m : ℕ) → ∀ i, Fintype ((coords F m).Type i)
  | 0 => empty_typeFintype
  | m + 1 =>
    @ProtocolSpec.appendTypeFintype _ _ (one .V_to_P F) (coords F m) one_typeFintype
      (coords_typeFintype m)

/-- The message types of `coords F m` are nonempty. -/
instance coords_typeNonempty [Nonempty F] : (m : ℕ) → ∀ i, Nonempty ((coords F m).Type i)
  | 0 => empty_typeNonempty
  | m + 1 =>
    @ProtocolSpec.appendTypeNonempty _ _ (one .V_to_P F) (coords F m) one_typeNonempty
      (coords_typeNonempty m)

/-- **The challenges of `coords F m` are indexed by `Fin m`**, the first move first. -/
def coordIndex : (m : ℕ) → (coords F m).ChallengeIdx ≃ Fin m
  | 0 => { toFun := fun i => i.1.elim0, invFun := Fin.elim0,
           left_inv := fun i => i.1.elim0, right_inv := fun i => i.elim0 }
  | m + 1 => ProtocolSpec.challengeIdxEquiv.trans
      ((Equiv.sumCongr (verifierIndex F) (coordIndex m)).trans (unitFin m))

/-- **The honest transcript of `coords F m`**: the challenges. -/
def coordsT : (m : ℕ) → CausalTranscript (coords F m)
  | 0 => CausalTranscript.empty _
  | m + 1 => (CausalTranscript.chT F).append fun _ => coordsT m

/-- **The challenges are a value family with no value.** -/
theorem valuesBijective_coordsT : (m : ℕ) →
    CausalTranscript.ValuesBijective fun _ : Unit => coordsT F m
  | 0 => CausalTranscript.valuesBijective_empty _
  | m + 1 =>
    CausalTranscript.valuesBijective_oneChallenge_appendDep
      (fun _ (_ : Unit) => coordsT F m) fun _ => valuesBijective_coordsT m

end GordieHowe.IOP
