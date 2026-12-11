-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Model.IOP.MsgMap
public import GordieHowe.Model.IOP.ClaimReduction
public import GordieHowe.Model.IOP.Completeness
public import GordieHowe.Model.IOP.HVZK
public import GordieHowe.Model.IOP.OneMove
public import GordieHowe.Model.IOP.CompletenessAppend
public import GordieHowe.Model.IOP.AppendView

@[expose] public section

/-!
# Protocols with equivalent messages

Two protocols `Q` and `P` with the same rounds and directions, and an equivalence between the
messages of each round (`ProtocolSpec.MsgEquiv`), are the same protocol up to renaming the
messages. Their transcripts, verifier rounds and challenges correspond (`MsgEquiv.transcript`,
`MsgEquiv.chalIdx`, `MsgEquiv.challenges`), and every round-by-round object of `P` reads through
the renaming as one of `Q` with the same errors: a claim reduction
(`ClaimReduction.comapEquiv`), an honest transcript family (`CausalTranscript.comapEquiv`) and a
transcript simulator (`TranscriptSim.comapEquiv`).

A `MsgEquiv` is a `MsgMap` (`MsgEquiv.toMsgMap`) whose maps are bijections at every round, not
only at the challenge rounds. Equivalences of two protocols' messages append
(`MsgEquiv.append`), and appending commutes with the parts of a full transcript
(`MsgEquiv.transcript_left`, `MsgEquiv.transcript_right`) and with appended errors
(`MsgEquiv.appendError_comp_chalIdx`).
-/

namespace GordieHowe.IOP

open scoped NNReal

variable {n n₁ n₂ : ℕ}

/-- **An equivalence of the messages of the protocol `Q` with those of `P`** with the same rounds:
the rounds have the same directions and each round's messages of `Q` are equivalent to those of
the same round of `P`. -/
structure ProtocolSpec.MsgEquiv (Q P : ProtocolSpec n) where
  /-- The rounds have the same directions. -/
  dir_eq : ∀ i, Q.dir i = P.dir i
  /-- The messages of each round. -/
  equiv : ∀ i, Q.Type i ≃ P.Type i

namespace ProtocolSpec.MsgEquiv

/-- **A protocol's messages are equivalent to themselves.** -/
def refl (P : ProtocolSpec n) : P.MsgEquiv P where
  dir_eq _ := rfl
  equiv _ := Equiv.refl _

variable {Q P : ProtocolSpec n} (g : Q.MsgEquiv P)

/-- **The inverse equivalence**, from the messages of `P` to those of `Q`. -/
def symm : P.MsgEquiv Q where
  dir_eq i := (g.dir_eq i).symm
  equiv i := (g.equiv i).symm

/-- **The map of messages** of the equivalence (`ProtocolSpec.MsgMap`). -/
def toMsgMap : Q.MsgMap P where
  dir_eq := g.dir_eq
  map i := g.equiv i
  bijective i _ := (g.equiv i).bijective

/-- **The transcripts of `Q` and of `P` correspond** round by round. -/
def transcript {m : Fin (n + 1)} : Q.Transcript m ≃ P.Transcript m where
  toFun tr := g.toMsgMap.transcript tr
  invFun tr i := (g.equiv _).symm (tr i)
  left_inv tr := funext fun i => (g.equiv _).symm_apply_apply (tr i)
  right_inv tr := funext fun i => (g.equiv _).apply_symm_apply (tr i)

theorem transcript_apply {m : Fin (n + 1)} (tr : Q.Transcript m) (i : Fin m) :
    g.transcript tr i = g.equiv _ (tr i) :=
  rfl

@[simp] theorem refl_transcript {m : Fin (n + 1)} (tr : P.Transcript m) :
    (MsgEquiv.refl P).transcript tr = tr :=
  rfl

theorem transcript_symm_apply {m : Fin (n + 1)} (tr : P.Transcript m) (i : Fin m) :
    g.transcript.symm tr i = (g.equiv _).symm (tr i) :=
  rfl

/-- **Mapping commutes with appending a message.** -/
theorem transcript_concat {m : Fin n} (tr : Q.Transcript m.castSucc) (msg : Q.Type m) :
    g.transcript (Q.concat tr msg) = P.concat (g.transcript tr) (g.equiv m msg) :=
  g.toMsgMap.transcript_concat tr msg

/-- **The verifier rounds of `Q` are those of `P`**, the same rounds. -/
def chalIdx : Q.ChallengeIdx ≃ P.ChallengeIdx where
  toFun i := ⟨i.1, (g.dir_eq i.1).symm.trans i.2⟩
  invFun i := ⟨i.1, (g.dir_eq i.1).trans i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp] theorem val_chalIdx (i : Q.ChallengeIdx) : (g.chalIdx i).1 = i.1 := rfl

@[simp] theorem val_chalIdx_symm (i : P.ChallengeIdx) : (g.chalIdx.symm i).1 = i.1 := rfl

/-- **The prover rounds of `Q` are those of `P`**, the same rounds. -/
def msgIdx : Q.MessageIdx ≃ P.MessageIdx where
  toFun i := ⟨i.1, (g.dir_eq i.1).symm.trans i.2⟩
  invFun i := ⟨i.1, (g.dir_eq i.1).trans i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The challenges of `Q` and of `P` correspond**, round by round. -/
def challenges : Q.Challenges ≃ P.Challenges where
  toFun ch i := g.equiv i.1 (ch (g.chalIdx.symm i))
  invFun ch i := (g.equiv i.1).symm (ch (g.chalIdx i))
  left_inv ch := funext fun i => (g.equiv i.1).symm_apply_apply (ch i)
  right_inv ch := funext fun i => (g.equiv i.1).apply_symm_apply (ch i)

theorem challenges_apply (ch : Q.Challenges) (i : P.ChallengeIdx) :
    g.challenges ch i = g.equiv i.1 (ch (g.chalIdx.symm i)) :=
  rfl

/-- **The bijection of challenges at a challenge round preserves the uniform count**: the
challenges of round `i` of `Q` and of the same round of `P` are equally many. -/
theorem card_challenge (i : Q.ChallengeIdx) [Fintype (Q.Challenge i)]
    [Fintype (P.Challenge (g.chalIdx i))] :
    Fintype.card (Q.Challenge i) = Fintype.card (P.Challenge (g.chalIdx i)) :=
  Fintype.card_congr (g.equiv i.1)

/-! ### Appending -/

section Append

variable {Q₁ P₁ : ProtocolSpec n₁} {Q₂ P₂ : ProtocolSpec n₂}

/-- **Equivalences of two protocols' messages, appended.** -/
def append (g₁ : Q₁.MsgEquiv P₁) (g₂ : Q₂.MsgEquiv P₂) : (Q₁ ++ Q₂).MsgEquiv (P₁ ++ P₂) where
  dir_eq := Fin.addCases (motive := fun i => (Q₁ ++ Q₂).dir i = (P₁ ++ P₂).dir i)
    (fun j => by rw [append_dir_castAdd, append_dir_castAdd, g₁.dir_eq])
    (fun j => by rw [append_dir_natAdd, append_dir_natAdd, g₂.dir_eq])
  equiv := Fin.addCases (motive := fun i => (Q₁ ++ Q₂).Type i ≃ (P₁ ++ P₂).Type i)
    (fun j => (Equiv.cast (append_Type_castAdd (P₁ := Q₁) (P₂ := Q₂) j)).trans
      ((g₁.equiv j).trans (Equiv.cast (append_Type_castAdd (P₁ := P₁) (P₂ := P₂) j).symm)))
    (fun j => (Equiv.cast (append_Type_natAdd (P₁ := Q₁) (P₂ := Q₂) j)).trans
      ((g₂.equiv j).trans (Equiv.cast (append_Type_natAdd (P₁ := P₁) (P₂ := P₂) j).symm)))

variable (g₁ : Q₁.MsgEquiv P₁) (g₂ : Q₂.MsgEquiv P₂)

/-- At a part-1 round, the appended equivalence is the first's. -/
theorem append_equiv_castAdd (j : Fin n₁) (x : (Q₁ ++ Q₂).Type (Fin.castAdd n₂ j)) :
    cast (append_Type_castAdd (P₁ := P₁) (P₂ := P₂) j) ((g₁.append g₂).equiv _ x) =
      g₁.equiv j (cast (append_Type_castAdd (P₁ := Q₁) (P₂ := Q₂) j) x) := by
  simp only [append, Fin.addCases_left, Equiv.trans_apply, Equiv.cast_apply, cast_cast, cast_eq]

/-- At a part-2 round, the appended equivalence is the second's. -/
theorem append_equiv_natAdd (j : Fin n₂) (x : (Q₁ ++ Q₂).Type (Fin.natAdd n₁ j)) :
    cast (append_Type_natAdd (P₁ := P₁) (P₂ := P₂) j) ((g₁.append g₂).equiv _ x) =
      g₂.equiv j (cast (append_Type_natAdd (P₁ := Q₁) (P₂ := Q₂) j) x) := by
  simp only [append, Fin.addCases_right, Equiv.trans_apply, Equiv.cast_apply, cast_cast, cast_eq]

/-- **The first part of a mapped transcript is the mapped first part.** -/
theorem transcript_left (tr : (Q₁ ++ Q₂).Transcript (Fin.last (n₁ + n₂))) :
    ((g₁.append g₂).transcript tr).left = g₁.transcript tr.left :=
  funext fun i => g₁.append_equiv_castAdd g₂ (Fin.castLE (by simp) i) _

/-- **The second part of a mapped transcript is the mapped second part.** -/
theorem transcript_right (tr : (Q₁ ++ Q₂).Transcript (Fin.last (n₁ + n₂))) :
    ((g₁.append g₂).transcript tr).right = g₂.transcript tr.right :=
  funext fun i => g₁.append_equiv_natAdd g₂ (Fin.castLE (by simp) i) _

/-- **The first part of mapped challenges is the first part mapped.** -/
theorem challenges_left (ch : (Q₁ ++ Q₂).Challenges) :
    ((g₁.append g₂).challenges ch).left = g₁.challenges ch.left :=
  funext fun i => g₁.append_equiv_castAdd g₂ i.1 _

/-- **The second part of mapped challenges is the second part mapped.** -/
theorem challenges_right (ch : (Q₁ ++ Q₂).Challenges) :
    ((g₁.append g₂).challenges ch).right = g₂.challenges ch.right :=
  funext fun i => g₁.append_equiv_natAdd g₂ i.1 _

/-- **The verifier rounds of the parts, appended.** -/
@[simp] theorem chalIdx_inl (j : Q₁.ChallengeIdx) :
    (g₁.append g₂).chalIdx (ChallengeIdx.inl j) = ChallengeIdx.inl (g₁.chalIdx j) :=
  ChallengeIdx.ext rfl

@[simp] theorem chalIdx_inr (j : Q₂.ChallengeIdx) :
    (g₁.append g₂).chalIdx (ChallengeIdx.inr j) = ChallengeIdx.inr (g₂.chalIdx j) :=
  ChallengeIdx.ext rfl

/-- **Appended errors read through the appended rounds** are the parts' errors read through
each part's rounds. -/
theorem appendError_comp_chalIdx (ε₁ : P₁.ChallengeIdx → ℝ≥0) (ε₂ : P₂.ChallengeIdx → ℝ≥0) :
    appendError ε₁ ε₂ ∘ (g₁.append g₂).chalIdx =
      appendError (ε₁ ∘ g₁.chalIdx) (ε₂ ∘ g₂.chalIdx) := by
  funext i
  rcases ChallengeIdx.inl_or_inr i with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · simp only [Function.comp_apply, chalIdx_inl, appendError_inl]
  · simp only [Function.comp_apply, chalIdx_inr, appendError_inr]

end Append

/-- **One move with equivalent messages.** -/
def one (dir : Direction) {M M' : Type} (e : M ≃ M') : (GordieHowe.IOP.one dir M).MsgEquiv
    (GordieHowe.IOP.one dir M') where
  dir_eq _ := rfl
  equiv _ := e

end ProtocolSpec.MsgEquiv

open ProtocolSpec

variable {Q P : ProtocolSpec n}

/-! ### Objects read through an equivalence of messages -/

open Classical in
/-- **A claim reduction of `P` read through an equivalence of messages** is one of `Q`, with the
error of each challenge round of `Q` that of the same round of `P`: the claims and the state at the
mapped transcript. A uniform challenge of `Q` maps to a uniform challenge of `P`, and a prover
message of `Q` to a prover message of `P`. -/
def ClaimReduction.comapEquiv {Ctx : Type} [∀ i, Fintype (P.Challenge i)]
    [∀ i, Fintype (Q.Challenge i)] {ε : P.ChallengeIdx → ℝ≥0} (R : ClaimReduction P Ctx ε)
    (g : Q.MsgEquiv P) : ClaimReduction Q Ctx (ε ∘ g.chalIdx) where
  claim := R.claim
  claimOut c tr := R.claimOut c (g.transcript tr)
  S m c tr := R.S m c (g.transcript tr)
  start c _ h := R.start c _ h
  next m hm c tr msg h := by
    rw [g.transcript_concat]
    exact R.next m ((g.dir_eq m).symm.trans hm) c _ _ h
  full c _ h := R.full c _ h
  rbr c i tr := by
    have hc : (Finset.univ.filter fun ch : Q.Challenge i =>
        ¬ R.S i.1.castSucc c (g.transcript tr) ∧
          R.S i.1.succ c (g.transcript (Q.concat tr ch))).card =
        (Finset.univ.filter fun ch : P.Challenge (g.chalIdx i) =>
          ¬ R.S i.1.castSucc c (g.transcript tr) ∧
            R.S i.1.succ c (P.concat (g.transcript tr) ch)).card :=
      Finset.card_equiv (g.equiv i.1) fun ch => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, g.transcript_concat]
        rfl
    rw [hc, g.card_challenge i]
    exact R.rbr c (g.chalIdx i) (g.transcript tr)

/-- **An honest transcript family of `P` read through an equivalence of messages** is one of `Q`:
the transcript at the mapped challenges, mapped back. -/
def CausalTranscript.comapEquiv (H : CausalTranscript P) (g : Q.MsgEquiv P) :
    CausalTranscript Q where
  transcript ch := g.transcript.symm (H.transcript (g.challenges ch))
  challenge ch i := by
    rw [g.transcript_symm_apply]
    change (g.equiv i.1).symm (H.transcript (g.challenges ch) (g.chalIdx i).1) = ch i
    rw [H.challenge (g.challenges ch) (g.chalIdx i)]
    exact (g.equiv i.1).symm_apply_apply (ch i)
  causal i ch ch' h := by
    rw [g.transcript_symm_apply, g.transcript_symm_apply]
    refine congrArg (g.equiv _).symm (H.causal (g.msgIdx i) _ _ fun j hj => ?_)
    rw [g.challenges_apply, g.challenges_apply, h (g.chalIdx.symm j) hj]

/-- **Honest transcript families with the same transcripts are equal.** -/
theorem CausalTranscript.ext_transcript {H H' : CausalTranscript P}
    (h : ∀ ch, H.transcript ch = H'.transcript ch) : H = H' := by
  obtain ⟨t, _, _⟩ := H
  obtain ⟨t', _, _⟩ := H'
  obtain rfl : t = t' := funext h
  rfl

theorem CausalTranscript.comapEquiv_transcript (H : CausalTranscript P) (g : Q.MsgEquiv P)
    (ch : Q.Challenges) :
    (H.comapEquiv g).transcript ch = g.transcript.symm (H.transcript (g.challenges ch)) :=
  rfl

/-- **Reading through the identity changes nothing.** -/
@[simp] theorem CausalTranscript.comapEquiv_refl (H : CausalTranscript P) :
    H.comapEquiv (MsgEquiv.refl P) = H :=
  CausalTranscript.ext_transcript fun _ => rfl

/-- **Reading an appended family through appended equivalences** reads each part through its
own: the first part's transcript mapped, the second's family at the mapped first transcript. -/
theorem CausalTranscript.comapEquiv_append {Q₁ P₁ : ProtocolSpec n₁} {Q₂ P₂ : ProtocolSpec n₂}
    (H₁ : CausalTranscript P₁) (H₂ : P₁.Transcript (Fin.last n₁) → CausalTranscript P₂)
    (g₁ : Q₁.MsgEquiv P₁) (g₂ : Q₂.MsgEquiv P₂) :
    (H₁.append H₂).comapEquiv (g₁.append g₂) =
      (H₁.comapEquiv g₁).append fun t => (H₂ (g₁.transcript t)).comapEquiv g₂ := by
  refine CausalTranscript.ext_transcript fun ch => (g₁.append g₂).transcript.injective ?_
  rw [comapEquiv_transcript, Equiv.apply_symm_apply,
    ← Transcript.join_left_right ((g₁.append g₂).transcript _),
    ← Transcript.join_left_right ((H₁.append H₂).transcript _), MsgEquiv.transcript_left,
    MsgEquiv.transcript_right, append_left, append_right, append_left, append_right,
    MsgEquiv.challenges_left, MsgEquiv.challenges_right, comapEquiv_transcript,
    comapEquiv_transcript, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- **One prover message read through one equivalence** is the message mapped back. -/
@[simp] theorem CausalTranscript.comapEquiv_oneMessage {M M' : Type} (e : M' ≃ M) (x : M) :
    (oneMessage x).comapEquiv (MsgEquiv.one .P_to_V e) = oneMessage (e.symm x) :=
  CausalTranscript.ext_transcript fun _ => rfl

/-- **One challenge read through one equivalence** is one challenge. -/
@[simp] theorem CausalTranscript.comapEquiv_oneChallenge {M M' : Type} (e : M' ≃ M) :
    (oneChallenge M).comapEquiv (MsgEquiv.one .V_to_P e) = oneChallenge M' :=
  CausalTranscript.ext_transcript fun _ => funext fun _ => e.symm_apply_apply _

/-- **A transcript simulator of `P` read through an equivalence of messages** is one of `Q`: the
same coins, the transcript simulated at the mapped challenges, mapped back.

Running time: that of `S`, plus mapping the challenges and the transcript through `g` once per
round. This running time is argued here, not proved in Lean. -/
def TranscriptSim.comapEquiv {Pub : Type} (S : TranscriptSim Pub P) (g : Q.MsgEquiv P) :
    TranscriptSim Pub Q where
  SimCoins := S.SimCoins
  sim p ch c := g.transcript.symm (S.sim p (g.challenges ch) c)

/-! ### Protocols of equal lengths -/

namespace ProtocolSpec

variable {m : ℕ}

/-- **A protocol read at an equal length**: the same rounds, indexed by `m` with `n = m`. -/
def castLen (h : n = m) (P : ProtocolSpec n) : ProtocolSpec m := h ▸ P

@[simp] theorem castLen_rfl (P : ProtocolSpec n) : P.castLen rfl = P := rfl

/-- **An equivalence of the messages of `Q` with those of `P` at equal lengths**: the lengths are
equal (`len`) and `Q` read at `P`'s length has messages equivalent to `P`'s (`msg`). An
equivalence at the same length is one (`MsgEquiv.toLen`), with no cast. -/
structure MsgEquivLen (Q : ProtocolSpec n) (P : ProtocolSpec m) where
  /-- The lengths are equal. -/
  len : n = m
  /-- The messages, `Q` read at `P`'s length. -/
  msg : (Q.castLen len).MsgEquiv P

/-- **An equivalence at the same length** is one at equal lengths. -/
@[reducible] def MsgEquiv.toLen {Q P : ProtocolSpec n} (g : Q.MsgEquiv P) : Q.MsgEquivLen P :=
  ⟨rfl, g⟩

instance {Q P : ProtocolSpec n} : Coe (Q.MsgEquiv P) (Q.MsgEquivLen P) := ⟨MsgEquiv.toLen⟩

namespace MsgEquivLen

variable {Q : ProtocolSpec n} {P : ProtocolSpec m}

/-- **The full transcripts of `Q` and of `P` correspond.** -/
def transcript (g : Q.MsgEquivLen P) : Q.Transcript (Fin.last n) ≃ P.Transcript (Fin.last m) := by
  obtain ⟨h, g⟩ := g
  subst h
  exact g.transcript

/-- **The verifier rounds of `Q` are those of `P`.** -/
def chalIdx (g : Q.MsgEquivLen P) : Q.ChallengeIdx ≃ P.ChallengeIdx := by
  obtain ⟨h, g⟩ := g
  subst h
  exact g.chalIdx

/-- **The challenges of `Q` and of `P` correspond.** -/
def challenges (g : Q.MsgEquivLen P) : Q.Challenges ≃ P.Challenges := by
  obtain ⟨h, g⟩ := g
  subst h
  exact g.challenges

@[simp] theorem toLen_transcript {Q P : ProtocolSpec n} (g : Q.MsgEquiv P)
    (tr : Q.Transcript (Fin.last n)) : g.toLen.transcript tr = g.transcript tr := rfl

@[simp] theorem toLen_chalIdx {Q P : ProtocolSpec n} (g : Q.MsgEquiv P) :
    g.toLen.chalIdx = g.chalIdx := rfl

@[simp] theorem toLen_challenges {Q P : ProtocolSpec n} (g : Q.MsgEquiv P) :
    g.toLen.challenges = g.challenges := rfl

/-- **Each round's challenges are equally many**: the bijection of challenge rounds preserves the
uniform count. -/
theorem card_challenge (g : Q.MsgEquivLen P) (i : Q.ChallengeIdx) [Fintype (Q.Challenge i)]
    [Fintype (P.Challenge (g.chalIdx i))] :
    Fintype.card (Q.Challenge i) = Fintype.card (P.Challenge (g.chalIdx i)) := by
  obtain ⟨h, g⟩ := g
  subst h
  exact Fintype.card_congr (g.equiv i.1)

section Append

variable {n₁' n₂' : ℕ} {Q₁ : ProtocolSpec n₁} {P₁ : ProtocolSpec n₁'} {Q₂ : ProtocolSpec n₂}
  {P₂ : ProtocolSpec n₂'}

/-- **Equivalences at equal lengths, appended.** -/
def append (g₁ : Q₁.MsgEquivLen P₁) (g₂ : Q₂.MsgEquivLen P₂) :
    (Q₁ ++ Q₂).MsgEquivLen (P₁ ++ P₂) := by
  obtain ⟨h₁, g₁⟩ := g₁
  obtain ⟨h₂, g₂⟩ := g₂
  subst h₁ h₂
  exact (g₁.append g₂).toLen

@[simp] theorem toLen_append {Q₁ P₁ : ProtocolSpec n₁} {Q₂ P₂ : ProtocolSpec n₂}
    (g₁ : Q₁.MsgEquiv P₁) (g₂ : Q₂.MsgEquiv P₂) :
    g₁.toLen.append g₂.toLen = (g₁.append g₂).toLen := rfl

variable (g₁ : Q₁.MsgEquivLen P₁) (g₂ : Q₂.MsgEquivLen P₂)

theorem transcript_left (tr : (Q₁ ++ Q₂).Transcript (Fin.last (n₁ + n₂))) :
    ((g₁.append g₂).transcript tr).left = g₁.transcript tr.left := by
  obtain ⟨h₁, g₁⟩ := g₁
  subst h₁
  obtain ⟨h₂, g₂⟩ := g₂
  subst h₂
  exact MsgEquiv.transcript_left g₁ g₂ tr

theorem transcript_right (tr : (Q₁ ++ Q₂).Transcript (Fin.last (n₁ + n₂))) :
    ((g₁.append g₂).transcript tr).right = g₂.transcript tr.right := by
  obtain ⟨h₁, g₁⟩ := g₁
  subst h₁
  obtain ⟨h₂, g₂⟩ := g₂
  subst h₂
  exact MsgEquiv.transcript_right g₁ g₂ tr

theorem challenges_left (ch : (Q₁ ++ Q₂).Challenges) :
    ((g₁.append g₂).challenges ch).left = g₁.challenges ch.left := by
  obtain ⟨h₁, g₁⟩ := g₁
  subst h₁
  obtain ⟨h₂, g₂⟩ := g₂
  subst h₂
  exact MsgEquiv.challenges_left g₁ g₂ ch

theorem challenges_right (ch : (Q₁ ++ Q₂).Challenges) :
    ((g₁.append g₂).challenges ch).right = g₂.challenges ch.right := by
  obtain ⟨h₁, g₁⟩ := g₁
  subst h₁
  obtain ⟨h₂, g₂⟩ := g₂
  subst h₂
  exact MsgEquiv.challenges_right g₁ g₂ ch

/-- **Appended errors read through the appended rounds** are the parts' errors read through each
part's rounds. -/
theorem appendError_comp_chalIdx (ε₁ : P₁.ChallengeIdx → ℝ≥0) (ε₂ : P₂.ChallengeIdx → ℝ≥0) :
    appendError ε₁ ε₂ ∘ (g₁.append g₂).chalIdx =
      appendError (ε₁ ∘ g₁.chalIdx) (ε₂ ∘ g₂.chalIdx) := by
  obtain ⟨h₁, g₁⟩ := g₁
  subst h₁
  obtain ⟨h₂, g₂⟩ := g₂
  subst h₂
  exact MsgEquiv.appendError_comp_chalIdx g₁ g₂ ε₁ ε₂

end Append

end MsgEquivLen

end ProtocolSpec

/-! ### Objects read through an equivalence at equal lengths -/

section Len

variable {m : ℕ} {Q : ProtocolSpec n} {P : ProtocolSpec m}

/-- **A claim reduction of `P` read through an equivalence at equal lengths** is one of `Q`, with
the error of each challenge round that of the same round of `P` (`ClaimReduction.comapEquiv`). -/
def ClaimReduction.comapLen {Ctx : Type} [∀ i, Fintype (P.Challenge i)]
    [∀ i, Fintype (Q.Challenge i)] {ε : P.ChallengeIdx → ℝ≥0} (R : ClaimReduction P Ctx ε)
    (g : Q.MsgEquivLen P) : ClaimReduction Q Ctx (ε ∘ g.chalIdx) := by
  obtain ⟨h, g⟩ := g
  subst h
  exact R.comapEquiv (Q := Q) g

/-- The input claim is unchanged. -/
theorem ClaimReduction.comapLen_claim {Ctx : Type} [∀ i, Fintype (P.Challenge i)]
    [∀ i, Fintype (Q.Challenge i)] {ε : P.ChallengeIdx → ℝ≥0} (R : ClaimReduction P Ctx ε)
    (g : Q.MsgEquivLen P) (c : Ctx) : (R.comapLen g).claim c = R.claim c := by
  obtain ⟨h, g⟩ := g
  subst h
  rfl

/-- The output claim is `R`'s at the mapped transcript. -/
theorem ClaimReduction.comapLen_claimOut {Ctx : Type} [∀ i, Fintype (P.Challenge i)]
    [∀ i, Fintype (Q.Challenge i)] {ε : P.ChallengeIdx → ℝ≥0} (R : ClaimReduction P Ctx ε)
    (g : Q.MsgEquivLen P) (c : Ctx) (tr : Q.Transcript (Fin.last n)) :
    (R.comapLen g).claimOut c tr = R.claimOut c (g.transcript tr) := by
  obtain ⟨h, g⟩ := g
  subst h
  rfl

/-- **An honest transcript family of `P` read through an equivalence at equal lengths**
(`CausalTranscript.comapEquiv`). -/
def CausalTranscript.comapLen (H : CausalTranscript P) (g : Q.MsgEquivLen P) :
    CausalTranscript Q := by
  obtain ⟨h, g⟩ := g
  subst h
  exact H.comapEquiv g

theorem CausalTranscript.comapLen_transcript (H : CausalTranscript P) (g : Q.MsgEquivLen P)
    (ch : Q.Challenges) :
    (H.comapLen g).transcript ch = g.transcript.symm (H.transcript (g.challenges ch)) := by
  obtain ⟨h, g⟩ := g
  subst h
  rfl

@[simp] theorem CausalTranscript.comapLen_toLen {P : ProtocolSpec n} (H : CausalTranscript P)
    (g : Q.MsgEquiv P) : H.comapLen g.toLen = H.comapEquiv g := rfl

/-- **Reading an appended family through appended equivalences at equal lengths** reads each part
through its own. -/
theorem CausalTranscript.comapLen_append {n₁' n₂' : ℕ} {Q₁ : ProtocolSpec n₁}
    {P₁ : ProtocolSpec n₁'} {Q₂ : ProtocolSpec n₂} {P₂ : ProtocolSpec n₂'}
    (H₁ : CausalTranscript P₁) (H₂ : P₁.Transcript (Fin.last n₁') → CausalTranscript P₂)
    (g₁ : Q₁.MsgEquivLen P₁) (g₂ : Q₂.MsgEquivLen P₂) :
    (H₁.append H₂).comapLen (g₁.append g₂) =
      (H₁.comapLen g₁).append fun t => (H₂ (g₁.transcript t)).comapLen g₂ := by
  obtain ⟨h₁, g₁⟩ := g₁
  subst h₁
  obtain ⟨h₂, g₂⟩ := g₂
  subst h₂
  exact CausalTranscript.comapEquiv_append H₁ H₂ g₁ g₂

/-- **A transcript simulator of `P` read through an equivalence at equal lengths**: the same
coins, the transcript simulated at the mapped challenges, mapped back.

Running time: that of `S`, plus mapping the challenges and the transcript through `g` once per
round. This running time is argued here, not proved in Lean. -/
def TranscriptSim.comapLen {Pub : Type} (S : TranscriptSim Pub P) (g : Q.MsgEquivLen P) :
    TranscriptSim Pub Q where
  SimCoins := S.SimCoins
  sim p ch c := g.transcript.symm (S.sim p (g.challenges ch) c)

end Len

end GordieHowe.IOP
