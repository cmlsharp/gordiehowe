-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.QuarticFull
public import GordieHowe.Model.IOP.TranscriptEventReduction

@[expose] public section

/-!
# Event indices for the native quartic phase

The hash-folding V2 kernel uses the one-message zerocheck point. This module
locates each verifier challenge in the complete physical phase. The
coordinate-point variant requires a separate per-coordinate `ρ` reduction.
-/

namespace GordieHowe.BatchedZerocheck.Quartic

open IOP IOP.ProtocolSpec HashCircuit.Skip
open GordieHowe.RealizedProgram (BatchPoint)

variable (K : Type) [Field K] (w n k : ℕ)

abbrev onePhase := one .V_to_P (Fin n → K) ++
  (one .P_to_V (Fin (3*(w-1)) → K) ++
    (one .V_to_P K ++
      (HashCircuit.Skip.alt (Fin 4 → K) K n ++
        (one .P_to_V (Fin 3 → K) ++
          (one .V_to_P (FieldProof.NonzeroCh K) ++
            (one .P_to_V (Fin k → K) ++ one .V_to_P (Fin k → K)))))))

theorem onePhase_eq : onePhase K w n k = phaseQuartic K w n k .oneMessage := rfl

def index : (onePhase K w n k).ChallengeIdx ≃
    Unit ⊕ (Unit ⊕ (Fin n ⊕ (Unit ⊕ Unit))) :=
  ProtocolSpec.challengeIdxEquiv.trans
    (Equiv.sumCongr (verifierIndex (Fin n → K))
      ((skipProver _ _).trans (ProtocolSpec.challengeIdxEquiv.trans
        (Equiv.sumCongr (verifierIndex K)
          (ProtocolSpec.challengeIdxEquiv.trans
            (Equiv.sumCongr (altIndex (Fin 4 → K) K n)
              ((skipProver _ _).trans (ProtocolSpec.challengeIdxEquiv.trans
                (Equiv.sumCongr (verifierIndex (FieldProof.NonzeroCh K))
                  ((skipProver _ _).trans (verifierIndex (Fin k → K))))))))))))

def idxRho : (onePhase K w n k).ChallengeIdx :=
  (index K w n k).symm (.inl ())

def idxSkip : (onePhase K w n k).ChallengeIdx :=
  (index K w n k).symm (.inr (.inl ()))

def idxRound (j : Fin n) : (onePhase K w n k).ChallengeIdx :=
  (index K w n k).symm (.inr (.inr (.inl j)))

def idxTerminal : (onePhase K w n k).ChallengeIdx :=
  (index K w n k).symm (.inr (.inr (.inr (.inl ()))))

def idxOpening : (onePhase K w n k).ChallengeIdx :=
  (index K w n k).symm (.inr (.inr (.inr (.inr ()))))

@[simp] theorem index_rho : index K w n k (idxRho K w n k) = .inl () :=
  Equiv.apply_symm_apply _ _

@[simp] theorem index_skip : index K w n k (idxSkip K w n k) = .inr (.inl ()) :=
  Equiv.apply_symm_apply _ _

@[simp] theorem index_round (j : Fin n) :
    index K w n k (idxRound K w n k j) = .inr (.inr (.inl j)) :=
  Equiv.apply_symm_apply _ _

@[simp] theorem index_terminal :
    index K w n k (idxTerminal K w n k) = .inr (.inr (.inr (.inl ()))) :=
  Equiv.apply_symm_apply _ _

@[simp] theorem index_opening :
    index K w n k (idxOpening K w n k) = .inr (.inr (.inr (.inr ()))) :=
  Equiv.apply_symm_apply _ _

theorem challenge_cases (i : (onePhase K w n k).ChallengeIdx) :
    i = idxRho K w n k ∨ i = idxSkip K w n k ∨
      (∃ j, i = idxRound K w n k j) ∨
      i = idxTerminal K w n k ∨ i = idxOpening K w n k := by
  rcases h : index K w n k i with u | u | j | u | u
  · exact Or.inl ((index K w n k).injective (h.trans (index_rho K w n k).symm))
  · exact Or.inr (Or.inl ((index K w n k).injective (h.trans (index_skip K w n k).symm)))
  · exact Or.inr (Or.inr (Or.inl
      ⟨j, (index K w n k).injective (h.trans (index_round K w n k j).symm)⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl
      ((index K w n k).injective (h.trans (index_terminal K w n k).symm)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr
      ((index K w n k).injective (h.trans (index_opening K w n k).symm)))))

private theorem val_inr {m n : ℕ} {P : ProtocolSpec m} {Q : ProtocolSpec n}
    (j : Q.ChallengeIdx) :
    ((challengeIdxEquiv (P₁ := P) (P₂ := Q)).symm (.inr j)).1.val = m + j.1.val := rfl

private theorem val_inl {m n : ℕ} {P : ProtocolSpec m} {Q : ProtocolSpec n}
    (j : P.ChallengeIdx) :
    ((challengeIdxEquiv (P₁ := P) (P₂ := Q)).symm (.inl j)).1.val = j.1.val := rfl

private theorem val_skip {m : ℕ} {P : ProtocolSpec m} {Msg : Type}
    (j : P.ChallengeIdx) : ((skipProver Msg P).symm j).1.val = 1 + j.1.val := rfl

private theorem val_verifier {Msg : Type} : ((verifierIndex Msg).symm ()).1.val = 0 := rfl

private theorem altIndex_symm (j : Fin n) :
    (altIndex (Fin 4 → K) K n).symm j = altChallenge (Fin 4 → K) K n j := by
  apply (altIndex (Fin 4 → K) K n).injective
  simp [altIndex_altChallenge]

theorem idxRho_val : (idxRho K w n k).1.val = 0 := rfl
theorem idxSkip_val : (idxSkip K w n k).1.val = 2 := rfl
theorem idxRound_val (j : Fin n) :
    (idxRound K w n k j).1.val = 3 + (2*j.val+1) := by
  simp [idxRound, index, Equiv.symm_trans_apply, val_inr, val_skip,
    val_inl, altIndex_symm, altChallenge_val]
  omega
theorem idxTerminal_val : (idxTerminal K w n k).1.val =
    3 + IOP.roundLength n + 1 := by
  simp [idxTerminal, index, Equiv.symm_trans_apply, val_inr, val_skip,
    val_inl, val_verifier]
  rw [val_skip, val_inl, val_verifier]
  omega
theorem idxOpening_val : (idxOpening K w n k).1.val =
    3 + IOP.roundLength n + 3 := by
  simp [idxOpening, index, Equiv.symm_trans_apply, val_inr, val_skip,
    val_inl, val_verifier]
  rw [val_skip, val_inr, val_skip, val_verifier]
  omega

private def rawRho : (onePhase K w n k).ChallengeIdx := ChallengeIdx.inl ⟨0, rfl⟩
private def rawSkip : (onePhase K w n k).ChallengeIdx :=
  ChallengeIdx.inr (ChallengeIdx.inr (ChallengeIdx.inl ⟨0, rfl⟩))
private def rawRound (j : Fin n) : (onePhase K w n k).ChallengeIdx :=
  ChallengeIdx.inr (ChallengeIdx.inr (ChallengeIdx.inr
    (ChallengeIdx.inl (altChallenge (Fin 4 → K) K n j))))
private def rawTerminal : (onePhase K w n k).ChallengeIdx :=
  ChallengeIdx.inr (ChallengeIdx.inr (ChallengeIdx.inr (ChallengeIdx.inr
    (ChallengeIdx.inr (ChallengeIdx.inl ⟨0, rfl⟩)))))
private def rawOpening : (onePhase K w n k).ChallengeIdx :=
  ChallengeIdx.inr (ChallengeIdx.inr (ChallengeIdx.inr (ChallengeIdx.inr
    (ChallengeIdx.inr (ChallengeIdx.inr (ChallengeIdx.inr ⟨0, rfl⟩))))))

private theorem idxRho_raw : idxRho K w n k = rawRho K w n k :=
  ChallengeIdx.ext (Fin.ext (idxRho_val K w n k))
private theorem idxSkip_raw : idxSkip K w n k = rawSkip K w n k :=
  ChallengeIdx.ext (Fin.ext (idxSkip_val K w n k))
private theorem idxRound_raw (j : Fin n) :
    idxRound K w n k j = rawRound K w n k j := by
  apply ChallengeIdx.ext
  apply Fin.ext
  rw [idxRound_val]
  change 3 + (2*j.val+1) = 1 + (1 + (1 + (altChallenge (Fin 4 → K) K n j).1.val))
  rw [altChallenge_val]
  omega
private theorem idxTerminal_raw : idxTerminal K w n k = rawTerminal K w n k := by
  apply ChallengeIdx.ext
  apply Fin.ext
  rw [idxTerminal_val]
  change 3 + IOP.roundLength n + 1 = 1 + (1 + (1 + (IOP.roundLength n + (1 + 0))))
  omega
private theorem idxOpening_raw : idxOpening K w n k = rawOpening K w n k := by
  apply ChallengeIdx.ext
  apply Fin.ext
  rw [idxOpening_val]
  change 3 + IOP.roundLength n + 3 =
    1 + (1 + (1 + (IOP.roundLength n + (1 + (1 + (1 + 0))))) )
  omega

theorem idxRho_type : (onePhase K w n k).Challenge (idxRho K w n k) =
    (Fin n → K) := by rw [idxRho_raw]; rfl
theorem idxSkip_type : (onePhase K w n k).Challenge (idxSkip K w n k) = K := by
  rw [idxSkip_raw]; rfl
theorem idxRound_type (j : Fin n) :
    (onePhase K w n k).Challenge (idxRound K w n k j) = K := by
  rw [idxRound_raw]
  rw [rawRound, ProtocolSpec.append_Challenge_inr, ProtocolSpec.append_Challenge_inr,
    ProtocolSpec.append_Challenge_inr, ProtocolSpec.append_Challenge_inl,
    altChallenge_type]
theorem idxTerminal_type : (onePhase K w n k).Challenge (idxTerminal K w n k) =
    FieldProof.NonzeroCh K := by
  rw [idxTerminal_raw, rawTerminal, ProtocolSpec.append_Challenge_inr,
    ProtocolSpec.append_Challenge_inr, ProtocolSpec.append_Challenge_inr,
    ProtocolSpec.append_Challenge_inr, ProtocolSpec.append_Challenge_inr]
  rfl
theorem idxOpening_type : (onePhase K w n k).Challenge (idxOpening K w n k) =
    (Fin k → K) := by
  rw [idxOpening_raw, rawOpening, ProtocolSpec.append_Challenge_inr,
    ProtocolSpec.append_Challenge_inr, ProtocolSpec.append_Challenge_inr,
    ProtocolSpec.append_Challenge_inr, ProtocolSpec.append_Challenge_inr,
    ProtocolSpec.append_Challenge_inr]
  rfl

variable {K w n k}

def fullOf (tr : (onePhase K w n k).Transcript (Fin.last _)) :
    FullQuartic K w n k .oneMessage := tr

theorem rho_congr {tr tr' : (onePhase K w n k).Transcript (Fin.last _)}
    (h : ∀ j, j.val ≤ 0 → tr j = tr' j) :
    Quartic.rhoOf (fullOf tr) = Quartic.rhoOf (fullOf tr') := by
  change tr ⟨0, by simp⟩ = tr' ⟨0, by simp⟩
  exact h _ le_rfl

theorem skip_congr {tr tr' : (onePhase K w n k).Transcript (Fin.last _)}
    (h : ∀ j, j.val ≤ 1 → tr j = tr' j) :
    Quartic.skipOf (fullOf tr) = Quartic.skipOf (fullOf tr') := by
  change tr ⟨1, by simp⟩ = tr' ⟨1, by simp⟩
  exact h ⟨1, by simp⟩ (by simp)

theorem skipChallenge_congr {tr tr' : (onePhase K w n k).Transcript (Fin.last _)}
    (h : ∀ j, j.val ≤ 2 → tr j = tr' j) :
    Quartic.skipChallengeOf (fullOf tr) = Quartic.skipChallengeOf (fullOf tr') := by
  change tr ⟨2, by simp [IOP.roundLength_eq]; omega⟩ =
    tr' ⟨2, by simp [IOP.roundLength_eq]; omega⟩
  exact h ⟨2, by simp [IOP.roundLength_eq]; omega⟩ (by simp)

private theorem rawRho_update (tr : (onePhase K w n k).Transcript (Fin.last _))
    (ch : (onePhase K w n k).Challenge (rawRho K w n k)) :
    Quartic.rhoOf (fullOf (Function.update tr (rawRho K w n k).1 ch)) = ch := by
  change Function.update tr (rawRho K w n k).1 ch ⟨0, by simp⟩ = ch
  exact Function.update_self _ _ _

private theorem rest_agrees {tr tr' : (onePhase K w n k).Transcript (Fin.last _)}
    {m : ℕ} (h : ∀ j, j.val ≤ 3+m → tr j = tr' j) :
    ∀ j, j.val ≤ m → tr.right.right.right j = tr'.right.right.right j :=
  right_agrees _ _ m (right_agrees _ _ (1+m) (right_agrees tr tr' (1+(1+m))
    fun j hj => h j (by omega)))

theorem roundVals_fst_congr {tr tr' : (onePhase K w n k).Transcript (Fin.last _)}
    (j : Fin n) (h : ∀ z, z.val ≤ 3+2*j.val → tr z = tr' z) :
    (Quartic.roundValsOf (fullOf tr) j).1 =
      (Quartic.roundValsOf (fullOf tr') j).1 :=
  altValues_fst_congr _ _ n j _ _
    (left_agrees _ _ (2*j.val) (rest_agrees h))

theorem roundVals_snd_congr {tr tr' : (onePhase K w n k).Transcript (Fin.last _)}
    (j : Fin n) (h : ∀ z, z.val ≤ 3+(2*j.val+1) → tr z = tr' z) :
    (Quartic.roundValsOf (fullOf tr) j).2 =
      (Quartic.roundValsOf (fullOf tr') j).2 :=
  altValues_snd_congr _ _ n j _ _
    (left_agrees _ _ (2*j.val+1) (rest_agrees h))

theorem middle_congr {tr tr' : (onePhase K w n k).Transcript (Fin.last _)}
    (h : ∀ z, z.val ≤ 3+IOP.roundLength n → tr z = tr' z) :
    (Quartic.terminalOf (Quartic.terminalSuffix (fullOf tr))).middle =
      (Quartic.terminalOf (Quartic.terminalSuffix (fullOf tr'))).middle := by
  unfold Quartic.terminalOf Quartic.terminalSuffix
  exact left_agrees _ _ 0
    (right_agrees _ _ 0 (rest_agrees (m := IOP.roundLength n) h))
    ⟨0, by decide⟩ le_rfl

theorem terminalChallenge_congr {tr tr' : (onePhase K w n k).Transcript (Fin.last _)}
    (h : ∀ z, z.val ≤ 3+IOP.roundLength n+1 → tr z = tr' z) :
    (Quartic.terminalOf (Quartic.terminalSuffix (fullOf tr))).challenge =
      (Quartic.terminalOf (Quartic.terminalSuffix (fullOf tr'))).challenge := by
  unfold Quartic.terminalOf Quartic.terminalSuffix
  exact left_agrees _ _ 0
    (right_agrees _ _ 0 (right_agrees _ _ 1
      (rest_agrees (m := IOP.roundLength n + 1) (by simpa [Nat.add_assoc] using h))))
    ⟨0, by decide⟩ le_rfl

theorem terminalMsg_congr {tr tr' : (onePhase K w n k).Transcript (Fin.last _)}
    (h : ∀ z, z.val ≤ 3+IOP.roundLength n+2 → tr z = tr' z) :
    (Quartic.terminalOf (Quartic.terminalSuffix (fullOf tr))).terminal =
      (Quartic.terminalOf (Quartic.terminalSuffix (fullOf tr'))).terminal := by
  unfold Quartic.terminalOf Quartic.terminalSuffix
  exact left_agrees _ _ 0
    (right_agrees _ _ 0 (right_agrees _ _ 1 (right_agrees _ _ 2
      (rest_agrees (m := IOP.roundLength n + 2) (by simpa [Nat.add_assoc] using h)))))
    ⟨0, by decide⟩ le_rfl

theorem opening_congr {tr tr' : (onePhase K w n k).Transcript (Fin.last _)}
    (h : ∀ z, z.val ≤ 3+IOP.roundLength n+3 → tr z = tr' z) :
    (Quartic.terminalOf (Quartic.terminalSuffix (fullOf tr))).opening =
      (Quartic.terminalOf (Quartic.terminalSuffix (fullOf tr'))).opening := by
  unfold Quartic.terminalOf Quartic.terminalSuffix
  have h0 : ∀ j, j.val ≤ 3 →
      tr.right.right.right.right j = tr'.right.right.right.right j :=
    right_agrees _ _ 3
      (rest_agrees (m := IOP.roundLength n + 3) (by simpa [Nat.add_assoc] using h))
  have h1 : ∀ j, j.val ≤ 2 →
      tr.right.right.right.right.right j = tr'.right.right.right.right.right j :=
    right_agrees _ _ 2 h0
  have h2 : ∀ j, j.val ≤ 1 →
      tr.right.right.right.right.right.right j =
        tr'.right.right.right.right.right.right j :=
    right_agrees _ _ 1 h1
  have h3 : ∀ j, j.val ≤ 0 →
      tr.right.right.right.right.right.right.right j =
        tr'.right.right.right.right.right.right.right j :=
    right_agrees _ _ 0 h2
  exact h3 ⟨0, by decide⟩ le_rfl

/-- Public relation and committed cells fixed before any verifier challenge.
`pskip`, `pround`, and `p` are the field cells the C++ pad layout reads;
`b` and `top` are its product cells. The physical row binder below is the
remaining bridge from the C++ emitter to `OpenOut`. -/
structure Context (K : Type) [Field K] (w n k : ℕ) where
  relation : Sumcheck.FieldSkip.MonoRelation K k 4
  operands : Sumcheck.FieldSkip.Operands K w n k
  domain : Sumcheck.FieldSkip.SkipPoints K w 4
  pskip : Fin (3*(w-1)) → K
  pround : Fin n → Fin 4 → K
  pterm : Fin k → K
  b : Fin 3 → K
  top : K

def Context.accepts (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _)) : Prop :=
  let t := fullOf tr
  Quartic.OpenOut c.relation
    (Quartic.claims
      (c.domain.skipClaim (Quartic.skipOf t - c.pskip) (Quartic.skipChallengeOf t))
      (Quartic.rhoOf t) (fun i => (Quartic.roundValsOf t i).1 - c.pround i)
      (fun i => (Quartic.roundValsOf t i).2) (Fin.last n))
    (Sumcheck.FieldSkip.trueTerminal c.operands c.domain
      (fun i => (Quartic.roundValsOf t i).2) (Quartic.skipChallengeOf t))
    c.pterm (Quartic.terminalOf (Quartic.terminalSuffix t)).middle c.b c.top
    (Quartic.terminalOf (Quartic.terminalSuffix t)).challenge.val
    (Quartic.terminalOf (Quartic.terminalSuffix t)).terminal
    (Quartic.terminalOf (Quartic.terminalSuffix t)).opening

/-- The event carried by each of the five verifier-move kinds. -/
noncomputable def bad (i : (onePhase K w n k).ChallengeIdx)
    (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _)) : Prop :=
  let t := fullOf tr
  let ρ := Quartic.rhoOf t
  let rs := Quartic.skipChallengeOf t
  let s := fun j => (Quartic.roundValsOf t j).2
  let q := fun j => (Quartic.roundValsOf t j).1 - c.pround j
  let skip := Quartic.skipOf t - c.pskip
  let x := Sumcheck.FieldSkip.trueTerminal c.operands c.domain s rs
  let tt := Quartic.terminalOf (Quartic.terminalSuffix t)
  match index K w n k i with
  | .inl _ => (Sumcheck.FieldSkip.rhoEvent c.relation.toRelation c.operands).BadAt ρ
  | .inr (.inl _) =>
      (Sumcheck.FieldSkip.rEvent c.relation.toRelation c.operands c.domain ρ skip).BadAt rs
  | .inr (.inr (.inl j)) =>
      (Quartic.roundEvent
        (Sumcheck.FieldSkip.residualMle c.relation.toRelation c.operands c.domain rs)
        (Sumcheck.FieldSkip.residualMle_degreeOf_le
          c.relation.toRelation c.operands c.domain rs)
        (c.domain.skipClaim skip rs) ρ q s j).BadAt (s j)
  | .inr (.inr (.inr (.inl _))) =>
      Quartic.Bad c.relation
        (Quartic.claims (c.domain.skipClaim skip rs) ρ q s (Fin.last n))
        x c.pterm tt.middle c.b c.top tt.challenge.val
  | .inr (.inr (.inr (.inr _))) =>
      Linear.OpenBad
        (fun j => tt.terminal j - tt.challenge.val*c.pterm j - x j) tt.opening

/-- Deterministic soundness already carries the actual event index, even
before converting these causal events into a `ClaimReduction`. -/
theorem accepts_sound (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (h : c.accepts tr) :
    Sumcheck.FieldSkip.Holds c.relation.toRelation c.operands ∨
      ∃ i, bad i c tr := by
  rcases Quartic.full_sound_transcript c.relation c.operands c.domain
    (fullOf tr) c.pskip c.pround c.pterm c.b c.top h with
    hh | hρ | hrs | hround | ht | hu
  · exact Or.inl hh
  · exact Or.inr ⟨idxRho K w n k, by simpa [bad, index_rho] using hρ⟩
  · exact Or.inr ⟨idxSkip K w n k, by simpa [bad, index_skip] using hrs⟩
  · obtain ⟨j, hj⟩ := hround
    exact Or.inr ⟨idxRound K w n k j, by simpa [bad, index_round] using hj⟩
  · exact Or.inr ⟨idxTerminal K w n k, by simpa [bad, index_terminal] using ht⟩
  · exact Or.inr ⟨idxOpening K w n k, by simpa [bad, index_opening] using hu⟩

theorem bad_causal :
    TranscriptEventReduction.Causal (onePhase K w n k) (bad (K := K) (w := w) (n := n) (k := k)) := by
  intro i c tr tr' h
  rcases challenge_cases K w n k i with rfl | rfl | ⟨j, rfl⟩ | rfl | rfl
  · have hρ := rho_congr (K := K) (w := w) (n := n) (k := k)
      (fun z hz => h z (by rw [idxRho_val]; exact hz))
    simp only [bad, index_rho, hρ]
  · have hρ := rho_congr (K := K) (w := w) (n := n) (k := k)
      (fun z hz => h z (by rw [idxSkip_val]; omega))
    have hsk := skip_congr (K := K) (w := w) (n := n) (k := k)
      (fun z hz => h z (by rw [idxSkip_val]; omega))
    have hrs := skipChallenge_congr (K := K) (w := w) (n := n) (k := k)
      (fun z hz => h z (by rw [idxSkip_val]; exact hz))
    simp only [bad, index_skip, hρ, hsk, hrs]
  · have hρ := rho_congr (K := K) (w := w) (n := n) (k := k)
      (fun z hz => h z (by rw [idxRound_val]; omega))
    have hsk := skip_congr (K := K) (w := w) (n := n) (k := k)
      (fun z hz => h z (by rw [idxRound_val]; omega))
    have hrs := skipChallenge_congr (K := K) (w := w) (n := n) (k := k)
      (fun z hz => h z (by rw [idxRound_val]; omega))
    have hq : ∀ l, l ≤ j → (Quartic.roundValsOf (fullOf tr) l).1 =
        (Quartic.roundValsOf (fullOf tr') l).1 := by
      intro l hl
      exact roundVals_fst_congr l (fun z hz => h z (by
        rw [idxRound_val]; have := hl; omega))
    have hs : ∀ l, l < j → (Quartic.roundValsOf (fullOf tr) l).2 =
        (Quartic.roundValsOf (fullOf tr') l).2 := by
      intro l hl
      exact roundVals_snd_congr l (fun z hz => h z (by
        rw [idxRound_val]; have := hl; omega))
    have hsj := roundVals_snd_congr j (fun z hz => h z (by
      rw [idxRound_val]; exact hz))
    simp only [bad, index_round, hρ, hsk, hrs, hsj]
    have hp := roundEvent_poly_congr
      (q := fun l => (Quartic.roundValsOf (fullOf tr) l).1 - c.pround l)
      (q' := fun l => (Quartic.roundValsOf (fullOf tr') l).1 - c.pround l)
      (s := fun l => (Quartic.roundValsOf (fullOf tr) l).2)
      (s' := fun l => (Quartic.roundValsOf (fullOf tr') l).2)
      (Sumcheck.FieldSkip.residualMle c.relation.toRelation c.operands c.domain
        (Quartic.skipChallengeOf (fullOf tr')))
      (Sumcheck.FieldSkip.residualMle_degreeOf_le c.relation.toRelation c.operands
        c.domain (Quartic.skipChallengeOf (fullOf tr')))
      (c.domain.skipClaim (Quartic.skipOf (fullOf tr') - c.pskip)
        (Quartic.skipChallengeOf (fullOf tr')))
      (Quartic.rhoOf (fullOf tr')) j
      (fun l hl => by rw [hq l hl])
      (fun l hl => hs l hl)
    simp only [ChallengeEvent.BadAt, hp]
  · have hρ := rho_congr (K := K) (w := w) (n := n) (k := k)
      (fun z hz => h z (by rw [idxTerminal_val]; omega))
    have hsk := skip_congr (K := K) (w := w) (n := n) (k := k)
      (fun z hz => h z (by rw [idxTerminal_val]; omega))
    have hrs := skipChallenge_congr (K := K) (w := w) (n := n) (k := k)
      (fun z hz => h z (by rw [idxTerminal_val]; omega))
    have hq : (fun l => (Quartic.roundValsOf (fullOf tr) l).1) =
        (fun l => (Quartic.roundValsOf (fullOf tr') l).1) := by
      funext l
      exact roundVals_fst_congr l (fun z hz => h z (by
        have hb : z.val ≤ 3 + 2*n + 1 := by have := l.isLt; omega
        simpa only [idxTerminal_val, IOP.roundLength_eq] using hb))
    have hs : (fun l => (Quartic.roundValsOf (fullOf tr) l).2) =
        (fun l => (Quartic.roundValsOf (fullOf tr') l).2) := by
      funext l
      exact roundVals_snd_congr l (fun z hz => h z (by
        have hb : z.val ≤ 3 + 2*n + 1 := by have := l.isLt; omega
        simpa only [idxTerminal_val, IOP.roundLength_eq] using hb))
    have hd := middle_congr (K := K) (w := w) (n := n) (k := k)
      (fun z hz => h z (by rw [idxTerminal_val]; omega))
    have hr := terminalChallenge_congr (K := K) (w := w) (n := n) (k := k)
      (fun z hz => h z (by rw [idxTerminal_val]; exact hz))
    have hqEff : (fun l => (Quartic.roundValsOf (fullOf tr) l).1 - c.pround l) =
        (fun l => (Quartic.roundValsOf (fullOf tr') l).1 - c.pround l) := by
      funext l
      rw [congrFun hq l]
    simp only [bad, index_terminal, hρ, hsk, hrs, hqEff, hs, hd, hr]
  · have heq : tr = tr' := by
      funext z
      have hb : z.val ≤ 3 + 2*n + 3 := by
        have := z.isLt
        simp only [Fin.val_last, IOP.roundLength_eq] at this
        omega
      exact h z (by simpa only [idxOpening_val, IOP.roundLength_eq] using hb)
    rw [heq]

open scoped NNReal Classical in
private theorem count_rho [Fintype K] [DecidableEq K]
    (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _)) :
    ((Finset.univ.filter fun ch : (onePhase K w n k).Challenge (rawRho K w n k) =>
      bad (rawRho K w n k) c
        (Function.update tr (rawRho K w n k).1 ch)).card : ℝ≥0) ≤
      (n / Fintype.card K : ℝ≥0) *
        Fintype.card ((onePhase K w n k).Challenge (rawRho K w n k)) := by
  have hi : index K w n k (rawRho K w n k) = .inl () := by
    rw [← idxRho_raw]
    exact index_rho K w n k
  have he (ch : (onePhase K w n k).Challenge (rawRho K w n k)) :
      bad (rawRho K w n k) c
        (Function.update tr (rawRho K w n k).1 ch) ↔
      (Sumcheck.FieldSkip.rhoEvent c.relation.toRelation c.operands).BadAt ch := by
    simp only [bad, hi, rawRho_update]
  simp only [he]
  have hu : (Finset.univ : Finset ((onePhase K w n k).Challenge (rawRho K w n k))) =
      (Finset.univ : Finset (Fin n → K)) := by
    apply Finset.ext
    intro x
    constructor
    · intro _
      exact @Finset.mem_univ (Fin n → K) Pi.instFintype x
    · intro _
      exact Finset.mem_univ x
  have hc : Fintype.card ((onePhase K w n k).Challenge (rawRho K w n k)) =
      Fintype.card (Fin n → K) := Fintype.card_congr (Equiv.refl _)
  have hh := (Sumcheck.FieldSkip.rhoEvent c.relation.toRelation c.operands).card_badAt_le_nnreal
  rw [← hu, ← hc] at hh
  convert hh using 1
  · congr 1
  · simp only [Sumcheck.FieldSkip.rhoEvent_deg]

private theorem update_agrees
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (i : (onePhase K w n k).ChallengeIdx)
    (ch : (onePhase K w n k).Challenge i)
    {m : ℕ} (hm : m < i.1.val) :
    ∀ z : Fin _, z.val ≤ m →
      Function.update tr i.1 ch z = tr z := by
  intro z hz
  apply Function.update_of_ne
  intro he
  have he' := congrArg Fin.val he
  omega

private theorem rawSkip_update (tr : (onePhase K w n k).Transcript (Fin.last _))
    (ch : (onePhase K w n k).Challenge (rawSkip K w n k)) :
    Quartic.skipChallengeOf (fullOf (Function.update tr (rawSkip K w n k).1 ch)) = ch := by
  change Function.update tr (rawSkip K w n k).1 ch
    ⟨2, by simp [IOP.roundLength_eq]; omega⟩ = ch
  exact Function.update_self _ _ _

open scoped NNReal Classical in
private theorem count_skip [Fintype K] [DecidableEq K]
    (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _)) :
    ((Finset.univ.filter fun ch : (onePhase K w n k).Challenge (rawSkip K w n k) =>
      bad (rawSkip K w n k) c
        (Function.update tr (rawSkip K w n k).1 ch)).card : ℝ≥0) ≤
      ((4*(w-1) : ℕ) / Fintype.card K : ℝ≥0) *
        Fintype.card ((onePhase K w n k).Challenge (rawSkip K w n k)) := by
  have hi : index K w n k (rawSkip K w n k) = .inr (.inl ()) := by
    rw [← idxSkip_raw]
    exact index_skip K w n k
  have he (ch : (onePhase K w n k).Challenge (rawSkip K w n k)) :
      bad (rawSkip K w n k) c
        (Function.update tr (rawSkip K w n k).1 ch) ↔
      (Sumcheck.FieldSkip.rEvent c.relation.toRelation c.operands c.domain
        (Quartic.rhoOf (fullOf tr))
        (Quartic.skipOf (fullOf tr) - c.pskip)).BadAt ch := by
    have hρ := rho_congr (K := K) (w := w) (n := n) (k := k)
      (update_agrees tr (rawSkip K w n k) ch (by
        change 0 < 2
        omega))
    have hsk := skip_congr (K := K) (w := w) (n := n) (k := k)
      (update_agrees tr (rawSkip K w n k) ch (by
        change 1 < 2
        omega))
    simp only [bad, hi, hρ, hsk, rawSkip_update]
  simp only [he]
  have hu : (Finset.univ : Finset ((onePhase K w n k).Challenge (rawSkip K w n k))) =
      (Finset.univ : Finset K) := by
    apply Finset.ext
    intro x
    constructor
    · intro _
      exact @Finset.mem_univ K _ x
    · intro _
      exact Finset.mem_univ x
  have hc : Fintype.card ((onePhase K w n k).Challenge (rawSkip K w n k)) =
      Fintype.card K := Fintype.card_congr (Equiv.refl _)
  have hh := (Sumcheck.FieldSkip.rEvent c.relation.toRelation c.operands c.domain
    (Quartic.rhoOf (fullOf tr)) (Quartic.skipOf (fullOf tr) - c.pskip)).card_filter_badAt_le
  rw [← hu] at hh
  rw [hc]
  convert hh using 1
  · congr 1
  · simp only [Sumcheck.FieldSkip.rEvent_deg]

open scoped NNReal Classical in
theorem count_rho_at [Fintype K] [DecidableEq K]
    (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _)) :
    ((Finset.univ.filter fun ch : (onePhase K w n k).Challenge (idxRho K w n k) =>
      bad (idxRho K w n k) c
        (Function.update tr (idxRho K w n k).1 ch)).card : ℝ≥0) ≤
      (n / Fintype.card K : ℝ≥0) *
        Fintype.card ((onePhase K w n k).Challenge (idxRho K w n k)) := by
  rw [idxRho_raw]
  exact count_rho c tr

open scoped NNReal Classical in
theorem count_skip_at [Fintype K] [DecidableEq K]
    (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _)) :
    ((Finset.univ.filter fun ch : (onePhase K w n k).Challenge (idxSkip K w n k) =>
      bad (idxSkip K w n k) c
        (Function.update tr (idxSkip K w n k).1 ch)).card : ℝ≥0) ≤
      ((4*(w-1) : ℕ) / Fintype.card K : ℝ≥0) *
        Fintype.card ((onePhase K w n k).Challenge (idxSkip K w n k)) := by
  rw [idxSkip_raw]
  exact count_skip c tr


open scoped NNReal in
noncomputable def error [Fintype K] (i : (onePhase K w n k).ChallengeIdx) : ℝ≥0 :=
  match index K w n k i with
  | .inl _ => n / Fintype.card K
  | .inr (.inl _) => (4*(w-1) : ℕ) / Fintype.card K
  | .inr (.inr (.inl _)) => 4 / Fintype.card K
  | .inr (.inr (.inr (.inl _))) => 4 / (Fintype.card K - 1 : ℕ)
  | .inr (.inr (.inr (.inr _))) => 1 / Fintype.card K

open scoped NNReal Classical in
noncomputable def CountAt [Fintype K] (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _))
    (i : (onePhase K w n k).ChallengeIdx) : Prop :=
  ((Finset.univ.filter fun ch : (onePhase K w n k).Challenge i =>
      bad i c (Function.update tr i.1 ch)).card : ℝ≥0) ≤
    error i * Fintype.card ((onePhase K w n k).Challenge i)

/-- Remaining replacement counts at the exact physical round, terminal, and
opening positions. -/
def LateCounts [Fintype K] (c : Context K w n k) : Prop :=
  ∀ (tr : (onePhase K w n k).Transcript (Fin.last _)),
    (∀ j : Fin n, CountAt c tr (idxRound K w n k j)) ∧
    CountAt c tr (idxTerminal K w n k) ∧
    CountAt c tr (idxOpening K w n k)

open scoped NNReal Classical in
noncomputable def rbr [Fintype K] [DecidableEq K]
    [∀ i, Inhabited ((onePhase K w n k).Type i)]
    [∀ i, Fintype ((onePhase K w n k).Challenge i)]
    (hcount : ∀ (c : Context K w n k)
      (i : (onePhase K w n k).ChallengeIdx)
      (tr : (onePhase K w n k).Transcript (Fin.last _)),
      ((Finset.univ.filter fun ch : (onePhase K w n k).Challenge i =>
        bad i c (Function.update tr i.1 ch)).card : ℝ≥0) ≤
          error i * Fintype.card ((onePhase K w n k).Challenge i)) :
    ClaimReduction (onePhase K w n k) (Context K w n k) (error (K := K) (w := w) (n := n) (k := k)) :=
  TranscriptEventReduction.reduction (onePhase K w n k)
    (bad (K := K) (w := w) (n := n) (k := k)) bad_causal
    (fun c => Sumcheck.FieldSkip.Holds c.relation.toRelation c.operands)
    Context.accepts (error (K := K) (w := w) (n := n) (k := k))
    (fun c i tr => hcount c i tr)
    (fun c tr ht => accepts_sound c tr ht)

end GordieHowe.BatchedZerocheck.Quartic
