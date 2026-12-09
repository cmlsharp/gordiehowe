-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Zerocheck.LinearTerminal.QuarticRBR

@[expose] public section

namespace GordieHowe.BatchedZerocheck.Quartic

open IOP IOP.ProtocolSpec HashCircuit.Skip

variable {K : Type} [Field K] {w n k : ℕ}

noncomputable instance onePhase_inhabited :
    ∀ i, Inhabited ((onePhase K w n k).Type i) := by
  letI : Inhabited K := ⟨0⟩
  letI : Inhabited (FieldProof.NonzeroCh K) := ⟨Classical.choice inferInstance⟩
  exact @inhabitedAppend _ _ _ _ (fun i => one_inhabited i)
    (@inhabitedAppend _ _ _ _ (fun i => one_inhabited i)
      (@inhabitedAppend _ _ _ _ (fun i => one_inhabited i)
        (@inhabitedAppend _ _ _ _ (alt_inhabited _ _ n)
          (@inhabitedAppend _ _ _ _ (fun i => one_inhabited i)
            (@inhabitedAppend _ _ _ _ (fun i => one_inhabited i)
              (@inhabitedAppend _ _ _ _ (fun i => one_inhabited i)
                (fun i => one_inhabited i)))))))

private theorem round_snd_entry
    (tr : (onePhase K w n k).Transcript (Fin.last _)) (j : Fin n) :
    (roundValsOf (fullOf tr) j).2 =
      cast (idxRound_type K w n k j) (tr (idxRound K w n k j).1) := by
  rw [roundValsOf, altValues_snd]
  simp only [ProtocolSpec.Transcript.left, ProtocolSpec.Transcript.right,
    ProtocolSpec.Transcript.fst, ProtocolSpec.Transcript.snd, cast_cast]
  apply eq_of_heq
  refine HEq.trans ?_ (cast_heq _ _).symm
  refine (cast_heq _ _).trans ?_
  refine (cast_heq _ _).trans ?_
  apply congr_arg_heq tr
  apply Fin.ext
  change 1 + (1 + (1 + (altChallenge (Fin 4 → K) K n j).1.val)) =
    (idxRound K w n k j).1.val
  rw [idxRound_val, altChallenge_val]
  omega

open scoped NNReal Classical in
theorem count_round [Fintype K] [DecidableEq K]
    (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _)) (j : Fin n) :
    ((Finset.univ.filter fun ch : (onePhase K w n k).Challenge (idxRound K w n k j) =>
      bad (idxRound K w n k j) c
        (Function.update tr (idxRound K w n k j).1 ch)).card : ℝ≥0) ≤
      (4 / Fintype.card K : ℝ≥0) *
        Fintype.card ((onePhase K w n k).Challenge (idxRound K w n k j)) := by
  let ρ := rhoOf (fullOf tr)
  let rs := skipChallengeOf (fullOf tr)
  let q := fun l => (roundValsOf (fullOf tr) l).1 - c.pround l
  let s := fun l => (roundValsOf (fullOf tr) l).2
  let init := c.domain.skipClaim (skipOf (fullOf tr) - c.pskip) rs
  let f := Sumcheck.FieldSkip.residualMle c.relation.toRelation c.operands c.domain rs
  let hf := Sumcheck.FieldSkip.residualMle_degreeOf_le
    c.relation.toRelation c.operands c.domain rs
  have he (ch : (onePhase K w n k).Challenge (idxRound K w n k j)) :
      bad (idxRound K w n k j) c
        (Function.update tr (idxRound K w n k j).1 ch) ↔
        (roundEvent f hf init ρ q s j).BadAt (cast (idxRound_type K w n k j) ch) := by
    let tr' := Function.update tr (idxRound K w n k j).1 ch
    have hag {m : ℕ} (hm : m < (idxRound K w n k j).1.val) :
        ∀ z, z.val ≤ m → tr' z = tr z :=
      HashCircuit.Skip.update_agrees tr (idxRound K w n k j).1 ch hm
    have hρ : rhoOf (fullOf tr') = ρ :=
      rho_congr (hag (by rw [idxRound_val]; omega))
    have hsk : skipOf (fullOf tr') = skipOf (fullOf tr) :=
      skip_congr (hag (by rw [idxRound_val]; omega))
    have hrs : skipChallengeOf (fullOf tr') = rs :=
      skipChallenge_congr (hag (by rw [idxRound_val]; omega))
    have hq : ∀ l, l ≤ j → (roundValsOf (fullOf tr') l).1 - c.pround l = q l := by
      intro l hl
      rw [roundVals_fst_congr l (hag (by
        rw [idxRound_val]
        have := hl
        omega))]
    have hs : ∀ l, l < j → (roundValsOf (fullOf tr') l).2 = s l := by
      intro l hl
      exact roundVals_snd_congr l (hag (by
        rw [idxRound_val]
        have := hl
        omega))
    have hsj : (roundValsOf (fullOf tr') j).2 = cast (idxRound_type K w n k j) ch := by
      change (roundValsOf (fullOf (Function.update tr (idxRound K w n k j).1 ch)) j).2 =
        cast (idxRound_type K w n k j) ch
      exact (round_snd_entry (Function.update tr (idxRound K w n k j).1 ch) j).trans
        (congrArg _ (Function.update_self _ _ _))
    simp only [bad, index_round]
    change (roundEvent
      (Sumcheck.FieldSkip.residualMle c.relation.toRelation c.operands c.domain
        (skipChallengeOf (fullOf tr')))
      (Sumcheck.FieldSkip.residualMle_degreeOf_le c.relation.toRelation c.operands c.domain
        (skipChallengeOf (fullOf tr')))
      (c.domain.skipClaim (skipOf (fullOf tr') - c.pskip) (skipChallengeOf (fullOf tr')))
      (rhoOf (fullOf tr'))
      (fun l => (roundValsOf (fullOf tr') l).1 - c.pround l)
      (fun l => (roundValsOf (fullOf tr') l).2) j).BadAt
        ((roundValsOf (fullOf tr') j).2) ↔
      (roundEvent f hf init ρ q s j).BadAt (cast (idxRound_type K w n k j) ch)
    simp only [hrs, hsk, hρ, hsj]
    have hp := roundEvent_poly_congr f hf init ρ j hq hs
    change (roundEvent f hf init ρ
      (fun l => (roundValsOf (fullOf tr') l).1 - c.pround l)
      (fun l => (roundValsOf (fullOf tr') l).2) j).BadAt
        (cast (idxRound_type K w n k j) ch) ↔
      (roundEvent f hf init ρ q s j).BadAt (cast (idxRound_type K w n k j) ch)
    simp only [ChallengeEvent.BadAt, hp]
  rw [Finset.filter_congr fun ch _ => he ch]
  refine HashCircuit.Skip.card_filter_cast_le (idxRound_type K w n k j) _ ?_
  simpa only [roundEvent, Nat.cast_ofNat] using
    (roundEvent f hf init ρ q s j).card_filter_badAt_le

private theorem terminal_challenge_entry
    (tr : (onePhase K w n k).Transcript (Fin.last _)) :
    (terminalOf (terminalSuffix (fullOf tr))).challenge =
      cast (idxTerminal_type K w n k) (tr (idxTerminal K w n k).1) := by
  simp only [terminalOf, terminalSuffix, oneValue,
    ProtocolSpec.Transcript.left, ProtocolSpec.Transcript.right,
    ProtocolSpec.Transcript.fst, ProtocolSpec.Transcript.snd, cast_cast]
  apply eq_of_heq
  refine HEq.trans ?_ (cast_heq _ _).symm
  refine (cast_heq _ _).trans ?_
  refine (cast_heq _ _).trans ?_
  refine (cast_heq _ _).trans ?_
  refine (cast_heq _ _).trans ?_
  apply congr_arg_heq tr
  apply Fin.ext
  rw [idxTerminal_val]
  simp only [IOP.roundLength_eq, Linear.pointLength]
  omega

private theorem bad_terminal_iff
    (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _)) :
    bad (idxTerminal K w n k) c tr ↔
      Bad c.relation
        (Quartic.claims
          (c.domain.skipClaim (skipOf (fullOf tr) - c.pskip)
            (skipChallengeOf (fullOf tr)))
          (rhoOf (fullOf tr))
          (fun l => (roundValsOf (fullOf tr) l).1 - c.pround l)
          (fun l => (roundValsOf (fullOf tr) l).2) (Fin.last n))
        (Sumcheck.FieldSkip.trueTerminal c.operands c.domain
          (fun l => (roundValsOf (fullOf tr) l).2)
          (skipChallengeOf (fullOf tr)))
        c.pterm (terminalOf (terminalSuffix (fullOf tr))).middle c.b c.top
        (terminalOf (terminalSuffix (fullOf tr))).challenge.val := by
  simp only [bad, index_terminal]

open scoped NNReal Classical in
theorem count_terminal [Fintype K] [DecidableEq K]
    (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _)) :
    ((Finset.univ.filter fun ch : (onePhase K w n k).Challenge (idxTerminal K w n k) =>
      bad (idxTerminal K w n k) c
        (Function.update tr (idxTerminal K w n k).1 ch)).card : ℝ≥0) ≤
      (4 / (Fintype.card K - 1 : ℕ) : ℝ≥0) *
        Fintype.card ((onePhase K w n k).Challenge (idxTerminal K w n k)) := by
  let t := fullOf tr
  let ρ := rhoOf t
  let rs := skipChallengeOf t
  let skip := skipOf t - c.pskip
  let q := fun l => (roundValsOf t l).1 - c.pround l
  let s := fun l => (roundValsOf t l).2
  let init := c.domain.skipClaim skip rs
  let claim := Quartic.claims init ρ q s (Fin.last n)
  let x := Sumcheck.FieldSkip.trueTerminal c.operands c.domain s rs
  let d := (terminalOf (terminalSuffix t)).middle
  have he (ch : (onePhase K w n k).Challenge (idxTerminal K w n k)) :
      bad (idxTerminal K w n k) c
        (Function.update tr (idxTerminal K w n k).1 ch) ↔
      Bad c.relation claim x c.pterm d c.b c.top
        (FieldProof.nonzeroEmb K (cast (idxTerminal_type K w n k) ch)) := by
    let tr' := Function.update tr (idxTerminal K w n k).1 ch
    have hag {m : ℕ} (hm : m < (idxTerminal K w n k).1.val) :
        ∀ z, z.val ≤ m → tr' z = tr z :=
      HashCircuit.Skip.update_agrees tr (idxTerminal K w n k).1 ch hm
    have hρ : rhoOf (fullOf tr') = ρ :=
      rho_congr (hag (by rw [idxTerminal_val]; simp only [IOP.roundLength_eq]; omega))
    have hsk : skipOf (fullOf tr') = skipOf t :=
      skip_congr (hag (by rw [idxTerminal_val]; simp only [IOP.roundLength_eq]; omega))
    have hrs : skipChallengeOf (fullOf tr') = rs :=
      skipChallenge_congr (hag (by rw [idxTerminal_val]; simp only [IOP.roundLength_eq]; omega))
    have hq : (fun l => (roundValsOf (fullOf tr') l).1 - c.pround l) = q := by
      funext l
      rw [roundVals_fst_congr l (hag (by
        rw [idxTerminal_val]
        simp only [IOP.roundLength_eq]
        have := l.isLt
        omega))]
    have hs : (fun l => (roundValsOf (fullOf tr') l).2) = s := by
      funext l
      exact roundVals_snd_congr l (hag (by
        rw [idxTerminal_val]
        simp only [IOP.roundLength_eq]
        have := l.isLt
        omega))
    have hd : (terminalOf (terminalSuffix (fullOf tr'))).middle = d :=
      middle_congr (hag (by rw [idxTerminal_val]; omega))
    have hr : (terminalOf (terminalSuffix (fullOf tr'))).challenge =
        cast (idxTerminal_type K w n k) ch := by
      change (terminalOf (terminalSuffix
        (fullOf (Function.update tr (idxTerminal K w n k).1 ch)))).challenge = _
      exact (terminal_challenge_entry
        (Function.update tr (idxTerminal K w n k).1 ch)).trans
          (congrArg _ (Function.update_self _ _ _))
    refine (bad_terminal_iff c
      (Function.update tr (idxTerminal K w n k).1 ch)).trans ?_
    change Bad c.relation
      (Quartic.claims
        (c.domain.skipClaim (skipOf (fullOf tr') - c.pskip)
          (skipChallengeOf (fullOf tr')))
        (rhoOf (fullOf tr'))
        (fun l => (roundValsOf (fullOf tr') l).1 - c.pround l)
        (fun l => (roundValsOf (fullOf tr') l).2) (Fin.last n))
      (Sumcheck.FieldSkip.trueTerminal c.operands c.domain
        (fun l => (roundValsOf (fullOf tr') l).2)
        (skipChallengeOf (fullOf tr')))
      c.pterm (terminalOf (terminalSuffix (fullOf tr'))).middle c.b c.top
      (terminalOf (terminalSuffix (fullOf tr'))).challenge.val ↔ _
    rw [hρ, hsk, hrs, hq, hs, hd, hr]
    rfl
  rw [Finset.filter_congr fun ch _ => he ch]
  refine HashCircuit.Skip.card_filter_cast_le (idxTerminal_type K w n k)
    (fun z : FieldProof.NonzeroCh K =>
      Bad c.relation claim x c.pterm d c.b c.top (FieldProof.nonzeroEmb K z)) ?_
  have hc := card_bad_nonzero_le c.relation claim x c.pterm d c.b c.top
  have hcard : Fintype.card (FieldProof.NonzeroCh K) = Fintype.card K - 1 :=
    FieldProof.card_nonzeroCh K
  have hpos : (0 : ℝ≥0) < Fintype.card (FieldProof.NonzeroCh K) := by
    exact_mod_cast Fintype.card_pos (α := FieldProof.NonzeroCh K)
  have hmul : (4 / (Fintype.card K - 1 : ℕ) : ℝ≥0) *
      Fintype.card (FieldProof.NonzeroCh K) = 4 := by
    rw [← hcard]
    exact div_mul_cancel₀ 4 (ne_of_gt hpos)
  rw [hmul]
  exact_mod_cast hc

private theorem opening_entry
    (tr : (onePhase K w n k).Transcript (Fin.last _)) :
    (terminalOf (terminalSuffix (fullOf tr))).opening =
      cast (idxOpening_type K w n k) (tr (idxOpening K w n k).1) := by
  simp only [terminalOf, terminalSuffix, oneValue,
    ProtocolSpec.Transcript.left, ProtocolSpec.Transcript.right,
    ProtocolSpec.Transcript.fst, ProtocolSpec.Transcript.snd, cast_cast]
  apply eq_of_heq
  refine HEq.trans ?_ (cast_heq _ _).symm
  refine (cast_heq _ _).trans ?_
  refine (cast_heq _ _).trans ?_
  refine (cast_heq _ _).trans ?_
  refine (cast_heq _ _).trans ?_
  apply congr_arg_heq tr
  apply Fin.ext
  rw [idxOpening_val]
  simp only [IOP.roundLength_eq, Linear.pointLength]
  omega

private theorem bad_opening_iff
    (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _)) :
    bad (idxOpening K w n k) c tr ↔
      Linear.OpenBad
        (fun j => (terminalOf (terminalSuffix (fullOf tr))).terminal j -
          (terminalOf (terminalSuffix (fullOf tr))).challenge.val*c.pterm j -
          Sumcheck.FieldSkip.trueTerminal c.operands c.domain
            (fun l => (roundValsOf (fullOf tr) l).2)
            (skipChallengeOf (fullOf tr)) j)
        (terminalOf (terminalSuffix (fullOf tr))).opening := by
  simp only [bad, index_opening]

open scoped NNReal Classical in
theorem count_opening [Fintype K] [DecidableEq K]
    (c : Context K w n k)
    (tr : (onePhase K w n k).Transcript (Fin.last _)) :
    ((Finset.univ.filter fun ch : (onePhase K w n k).Challenge (idxOpening K w n k) =>
      bad (idxOpening K w n k) c
        (Function.update tr (idxOpening K w n k).1 ch)).card : ℝ≥0) ≤
      (1 / Fintype.card K : ℝ≥0) *
        Fintype.card ((onePhase K w n k).Challenge (idxOpening K w n k)) := by
  let t := fullOf tr
  let tt := terminalOf (terminalSuffix t)
  let v := fun j => tt.terminal j - tt.challenge.val*c.pterm j -
    Sumcheck.FieldSkip.trueTerminal c.operands c.domain
      (fun l => (roundValsOf t l).2) (skipChallengeOf t) j
  have he (ch : (onePhase K w n k).Challenge (idxOpening K w n k)) :
      bad (idxOpening K w n k) c
        (Function.update tr (idxOpening K w n k).1 ch) ↔
      Linear.OpenBad v (cast (idxOpening_type K w n k) ch) := by
    let tr' := Function.update tr (idxOpening K w n k).1 ch
    have hag {m : ℕ} (hm : m < (idxOpening K w n k).1.val) :
        ∀ z, z.val ≤ m → tr' z = tr z :=
      HashCircuit.Skip.update_agrees tr (idxOpening K w n k).1 ch hm
    have hrs : skipChallengeOf (fullOf tr') = skipChallengeOf t :=
      skipChallenge_congr (hag (by rw [idxOpening_val]; simp only [IOP.roundLength_eq]; omega))
    have hs : (fun l => (roundValsOf (fullOf tr') l).2) =
        (fun l => (roundValsOf t l).2) := by
      funext l
      exact roundVals_snd_congr l (hag (by
        rw [idxOpening_val]
        simp only [IOP.roundLength_eq]
        have := l.isLt
        omega))
    have hr : (terminalOf (terminalSuffix (fullOf tr'))).challenge = tt.challenge :=
      terminalChallenge_congr (hag (by rw [idxOpening_val]; omega))
    have hm : (terminalOf (terminalSuffix (fullOf tr'))).terminal = tt.terminal :=
      terminalMsg_congr (hag (by rw [idxOpening_val]; omega))
    have hu : (terminalOf (terminalSuffix (fullOf tr'))).opening =
        cast (idxOpening_type K w n k) ch := by
      change (terminalOf (terminalSuffix
        (fullOf (Function.update tr (idxOpening K w n k).1 ch)))).opening = _
      exact (opening_entry (Function.update tr (idxOpening K w n k).1 ch)).trans
        (congrArg _ (Function.update_self _ _ _))
    refine (bad_opening_iff c
      (Function.update tr (idxOpening K w n k).1 ch)).trans ?_
    change Linear.OpenBad
      (fun j => (terminalOf (terminalSuffix (fullOf tr'))).terminal j -
        (terminalOf (terminalSuffix (fullOf tr'))).challenge.val*c.pterm j -
        Sumcheck.FieldSkip.trueTerminal c.operands c.domain
          (fun l => (roundValsOf (fullOf tr') l).2)
          (skipChallengeOf (fullOf tr')) j)
      (terminalOf (terminalSuffix (fullOf tr'))).opening ↔ _
    rw [hrs, hs, hr, hm, hu]
  rw [Finset.filter_congr fun ch _ => he ch]
  refine HashCircuit.Skip.card_filter_cast_le (idxOpening_type K w n k)
    (Linear.OpenBad v) ?_
  exact Linear.card_openBad_le v

open scoped NNReal Classical in
theorem all_counts [Fintype K] [DecidableEq K]
    (c : Context K w n k)
    (i : (onePhase K w n k).ChallengeIdx)
    (tr : (onePhase K w n k).Transcript (Fin.last _)) :
    ((Finset.univ.filter fun ch : (onePhase K w n k).Challenge i =>
      bad i c (Function.update tr i.1 ch)).card : ℝ≥0) ≤
      error i * Fintype.card ((onePhase K w n k).Challenge i) := by
  rcases challenge_cases K w n k i with rfl | rfl | ⟨j, rfl⟩ | rfl | rfl
  · simpa only [error, index_rho] using count_rho_at c tr
  · simpa only [error, index_skip] using count_skip_at c tr
  · simpa only [error, index_round] using count_round c tr j
  · simpa only [error, index_terminal] using count_terminal c tr
  · simpa only [error, index_opening] using count_opening c tr

open scoped NNReal Classical in
noncomputable def fullRBR [Fintype K] [DecidableEq K]
    :
    ClaimReduction (onePhase K w n k) (Context K w n k)
      (error (K := K) (w := w) (n := n) (k := k)) :=
  rbr (K := K) (w := w) (n := n) (k := k) all_counts

end GordieHowe.BatchedZerocheck.Quartic
