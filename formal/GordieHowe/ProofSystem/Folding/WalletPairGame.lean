-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.ProjectedRootClaims
public import GordieHowe.ProofSystem.Folding.SwitchHistory
public import GordieHowe.ProofSystem.Folding.WalletBitClaims
public import GordieHowe.Model.IOP.MsgMap

@[expose] public section

/-!
# Two-field interactive aggregation on a common wallet tape

Both root oracles precede all three public challenges. Each field checks
its own local equations and projected repeated maps. The two fields open
the same count response. The binary prover sees the entire odd transcript.
Acceptance extracts both decoded messages, every original lane equation
and exact equality of their binary tapes, up to the stated error.
-/

namespace GordieHowe.Folding.WalletPairGame

open GKRClaims ProjectedQuadratics SwitchChain SwitchLink WalletBitEquality IOP
open scoped Classical ENNReal NNReal

variable {b m : ℕ}

abbrev Coins (b : ℕ) := GF2_256 × ((Fin b → GoldilocksExt4) × (Fin b → GF2_256))

structure Pair (A : Oracle GoldilocksExt4) (H : Oracle GF2_256) (b m : ℕ) where
  odd : Batch GoldilocksExt4 (Coordinate A.code.k) b
  bin : Batch GF2_256 (Coordinate H.code.k) b
  aLoc : Cell m → Coordinate A.code.k
  hLoc : Cell m → Coordinate H.code.k

variable {K : Type} [Field K] {k : ℕ}

noncomputable def tagged (C : Batch K (Coordinate k) b) (loc : Cell m → Coordinate k) :
    Batch K (Coordinate k) b :=
  { C with localEquations := C.localEquations.and (WalletBitClaims.boolean K loc) }

private theorem tagged_boolean (C : Batch K (Coordinate k) b) (loc : Cell m → Coordinate k)
    (a : Coordinate k → K) (h : (tagged C loc).Literal a) :
    (WalletBitClaims.boolean K loc).Holds a :=
  (QuadraticSystem.holds_and _ _ a).mp h.1 |>.2

def branchGood {K : Type} [Field K] [DecidableEq K] (O : Oracle K) (S : QuadraticSystem K (Coordinate O.code.k))
    {n : ℕ} (extra : Fin n → Claim K O.code.k 16) : Prop :=
  ∃ M, O.decodeMessage = some M ∧ S.Holds (assignment M) ∧ ∀ j, (extra j).Holds M

variable {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} (P : Pair A H b m)

namespace Pair

abbrev AExec (c : Coins b) (s : Counts m) :=
  Execution A (tagged P.odd P.aLoc).localEquations (fun i => AffineForm.var i)
    (ProjectedRootClaims.combined (tagged P.odd P.aLoc) c.2.1 (WalletBitClaims.odd c.1 s P.aLoc))

abbrev HExec (c : Coins b) (s : Counts m) :=
  Execution H (tagged P.bin P.hLoc).localEquations (fun i => AffineForm.var i)
    (ProjectedRootClaims.combined (tagged P.bin P.hLoc) c.2.2 (WalletBitClaims.binary c.1 s P.hLoc))

/-- This relation names the actual fixed decodes. There is a single
bit tape shared by both of them. -/
def Literal : Prop :=
  ∃ MA MH, A.decodeMessage = some MA ∧ H.decodeMessage = some MH ∧
    (tagged P.odd P.aLoc).Literal (assignment MA) ∧
    (tagged P.bin P.hLoc).Literal (assignment MH) ∧
    WalletBitClaims.bits P.aLoc MA = WalletBitClaims.bits P.hLoc MH

def Good (c : Coins b) (s : Counts m) : Prop :=
  branchGood A ((tagged P.odd P.aLoc).system c.2.1) (WalletBitClaims.odd c.1 s P.aLoc) ∧
  branchGood H ((tagged P.bin P.hLoc).system c.2.2) (WalletBitClaims.binary c.1 s P.hLoc)

/-- Honest counts and both projected systems satisfy all first-switch
claims at every choice of the three outer challenges. -/
theorem complete (hlit : P.Literal) (c : Coins b) : ∃ s, P.Good c s := by
  obtain ⟨MA,MH,ha,hh,hla,hlh,he⟩ := hlit
  let s := honest c.1 (WalletBitClaims.bits P.aLoc MA)
  have hc : Checks c.1 (WalletBitClaims.bits P.aLoc MA) (WalletBitClaims.bits P.hLoc MH) s := by
    rw [← he]
    exact WalletBitEquality.complete _ _
  have hopen := (WalletBitClaims.opened_iff P.aLoc P.hLoc MA MH
    (tagged_boolean _ _ _ hla) (tagged_boolean _ _ _ hlh) c.1 s).mpr hc
  refine ⟨s, ⟨MA,ha,Batch.complete _ _ hla _,hopen.1⟩,
    MH,hh,Batch.complete _ _ hlh _,fun j => ?_⟩
  simpa only [Subsingleton.elim j (0 : Fin 1)] using hopen.2

noncomputable def projectionError (K : Type) [Fintype K] (b : ℕ) : ℝ≥0 :=
  (b : ℝ≥0) / Fintype.card K

private theorem projected_probability {K Var : Type} [Field K] [Fintype K] (C : Batch K Var b)
    (a : Var → K) (hn : ¬C.Literal a) :
    Pr[r ← Fin b → K : (C.system r).Holds a] ≤ (projectionError K b : ℝ≥0∞) := by
  apply (card_le_iff_probUniform_le _ _ _).mp
  rw [projectionError, div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := K))]
  simpa [Fintype.card_fun] using (show
    ((Finset.univ.filter fun r => (C.system r).Holds a).card : ℝ≥0) * Fintype.card K ≤
      b * Fintype.card K ^ b by exact_mod_cast C.invalid_count a hn)

noncomputable def tapeError (m : ℕ) : ℝ≥0∞ := (m - 1 : ℕ) / (Fintype.card GF2_256 : ℝ≥0∞)

noncomputable def challengeError (b m : ℕ) : ℝ≥0∞ :=
  max (max (projectionError GoldilocksExt4 b : ℝ≥0∞) (projectionError GF2_256 b : ℝ≥0∞))
    (tapeError m)

theorem good_probability (size : m * 256 < pGold) (s : Coins b → Counts m)
    (hn : ¬P.Literal) :
    Pr[c ← Coins b : P.Good c (s c)] ≤ challengeError b m := by
  cases ha : A.decodeMessage with
  | none =>
    exact (QROM.probUniform_eq_zero fun c ⟨⟨_,h,_,_⟩,_⟩ => by simp [ha] at h).le.trans bot_le
  | some MA =>
    cases hh : H.decodeMessage with
    | none =>
      exact (QROM.probUniform_eq_zero fun c ⟨_,⟨_,h,_,_⟩⟩ => by simp [hh] at h).le.trans bot_le
    | some MH =>
      have resolved {c : Coins b} (h : P.Good c (s c)) :
          ((tagged P.odd P.aLoc).system c.2.1).Holds (assignment MA) ∧
          ((tagged P.bin P.hLoc).system c.2.2).Holds (assignment MH) ∧
          WalletBitClaims.Opened P.aLoc P.hLoc MA MH c.1 (s c) := by
        obtain ⟨⟨a,hao,hap,hea⟩,⟨v,hho,hhp,heh⟩⟩ := h
        have ea : a = MA := Option.some.inj (hao.symm.trans ha)
        have eh : v = MH := Option.some.inj (hho.symm.trans hh)
        subst a
        subst v
        exact ⟨hap,hhp,hea,heh 0⟩
      by_cases hla : (tagged P.odd P.aLoc).Literal (assignment MA)
      · by_cases hlh : (tagged P.bin P.hLoc).Literal (assignment MH)
        · have ne : WalletBitClaims.bits P.aLoc MA ≠ WalletBitClaims.bits P.hLoc MH :=
            fun he => hn ⟨MA,MH,ha,hh,hla,hlh,he⟩
          let points := Finset.univ.filter fun r =>
            ∃ t, WalletBitClaims.Opened P.aLoc P.hLoc MA MH r t
          have hc : points.card ≤ m - 1 :=
            WalletBitClaims.mismatch_count P.aLoc P.hLoc MA MH size
              (tagged_boolean _ _ _ hla) (tagged_boolean _ _ _ hlh) ne
          have he := IOP.probUniform_mono (fun c (h : P.Good c (s c)) =>
            (show c.1 ∈ points from Finset.mem_filter.mpr ⟨Finset.mem_univ _,s c,(resolved h).2.2⟩))
          rw [QROM.probUniform_prod_fst] at he
          refine (he.trans ((QROM.probUniform_le_card_div points fun _ h => h).trans ?_)).trans
            (le_max_right _ _)
          unfold tapeError
          gcongr
        · have he := IOP.probUniform_mono (fun c (h : P.Good c (s c)) => (resolved h).2.1)
          let test := fun r => ((tagged P.bin P.hLoc).system r).Holds (assignment MH)
          rw [IOP.probUniform_prod_snd (A := GF2_256) (fun z : (Fin b → GoldilocksExt4) × (Fin b → GF2_256) => test z.2),
            IOP.probUniform_prod_snd (A := Fin b → GoldilocksExt4) test] at he
          exact (he.trans (projected_probability _ _ hlh)).trans
            ((le_max_right _ _).trans (le_max_left _ _))
      · have he := IOP.probUniform_mono (fun c (h : P.Good c (s c)) => (resolved h).1)
        let test := fun r => ((tagged P.odd P.aLoc).system r).Holds (assignment MA)
        rw [IOP.probUniform_prod_snd (A := GF2_256) (fun z : (Fin b → GoldilocksExt4) × (Fin b → GF2_256) => test z.1),
          QROM.probUniform_prod_fst (C := Fin b → GF2_256) test] at he
        exact (he.trans (projected_probability _ _ hla)).trans
          ((le_max_left _ _).trans (le_max_left _ _))

variable (s : Coins b → Counts m) (L : (c : Coins b) → P.AExec c (s c))
  (R : (c : Coins b) → SwitchHistory.Full (L c) → P.HExec c (s c))

noncomputable def verdict : PMF Bool :=
  (PMF.uniformOfFintype (Coins b)).bind fun c =>
    SwitchHistory.both (L c) fun h => (R c h).verdict

theorem extraction_probability (size : m * 256 < pGold) (δ : ℝ≥0)
    (ba : ∀ c, (L c).error ≤ δ) (bh : ∀ c h, (R c h).error ≤ δ)
    (hn : ¬P.Literal) :
    P.verdict s L R true ≤ (δ : ℝ≥0∞) + challengeError b m := by
  refine (SwitchGame.bind_accept_le (fun c => P.Good c (s c)) _ δ ?_).trans
    (add_le_add_right (P.good_probability size s hn) _)
  intro c hg
  by_cases ha : branchGood A ((tagged P.odd P.aLoc).system c.2.1) (WalletBitClaims.odd c.1 (s c) P.aLoc)
  · apply SwitchHistory.both_le_right
    intro h
    apply ((R c h).extraction_with_claims ?_).trans (by exact_mod_cast bh c h)
    rintro ⟨M,hm,hlocal,hextra⟩
    exact hg ⟨ha,M,hm,(ProjectedRootClaims.checked_iff _ _ _ M).mp
      ⟨by simpa only [AffineForm.eval_var] using hlocal,hextra⟩⟩
  · apply (SwitchHistory.both_le_left _ _).trans
    apply ((L c).extraction_with_claims ?_).trans (by exact_mod_cast ba c)
    rintro ⟨M,hm,hlocal,hextra⟩
    exact ha ⟨M,hm,(ProjectedRootClaims.checked_iff _ _ _ M).mp
      ⟨by simpa only [AffineForm.eval_var] using hlocal,hextra⟩⟩

end Pair

end GordieHowe.Folding.WalletPairGame
