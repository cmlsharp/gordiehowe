-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationProtocol

@[expose] public section

/-!
# A knowledge-sound first phase for the joint root commitment

Before the sole challenge the extractor reads both original oracles.
The error budget allows the prover to select all count responses after
the draw. Any deterministic function of the recovered roots, including
the packet reader, can serve as the phase's extractor.
-/

namespace GordieHowe.Folding.AggregationHeaderPhase

open IOP WalletPairGame WalletBitEquality AggregationProtocol SwitchChain
open scoped Classical ENNReal NNReal

variable {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} {b m : ℕ} (P : Pair A H b m)

noncomputable def budget (b m : ℕ) : ℝ≥0 :=
  max (max (Pair.projectionError GoldilocksExt4 b) (Pair.projectionError GF2_256 b))
    (((m - 1 : ℕ) : ℝ≥0) / Fintype.card GF2_256)

theorem budget_eq (b m : ℕ) : (budget b m : ℝ≥0∞) = Pair.challengeError b m := by
  unfold budget Pair.challengeError Pair.tapeError
  push_cast
  rfl

local notation "Q" => header A H b m

def index (A : Oracle GoldilocksExt4) (H : Oracle GF2_256) (b m : ℕ) :
    (header A H b m).ChallengeIdx := ⟨1,rfl⟩

theorem uniqueIndex (i : (Q).ChallengeIdx) : i = index A H b m := by
  apply Subtype.ext
  obtain ⟨j,hj⟩ := i
  fin_cases j <;> first | rfl | contradiction

noncomputable instance headerFintype (i : (Q).ChallengeIdx) : Fintype ((Q).Challenge i) :=
  (uniqueIndex i).symm ▸ (inferInstanceAs (Fintype (Coins b)) : Fintype ((Q).Challenge (index A H b m)))

def rootAt {k : Fin 4} (t : (Q).Transcript k) (h : 0 < k.val) : Roots A H := t ⟨0,h⟩
def drawAt {k : Fin 4} (t : (Q).Transcript k) (h : 1 < k.val) : Coins b := t ⟨1,h⟩
def countsAt (t : (Q).Transcript (Fin.last 3)) : Counts m := oneValue t.right.right

def claim (t : (Q).Transcript (Fin.last 3)) : Prop :=
  (rebase P (rootAt t (by decide))).Good (drawAt t (by decide)) (countsAt t)

def state (k : Fin 4) (t : (Q).Transcript k) : Prop :=
  ∃ h : 1 < k.val, ∃ s, (rebase P (rootAt t (by omega))).Good (drawAt t h) s

variable {W : Type} [Inhabited W] (decode : Roots A H → W)

def extractor : Extractor (Q) Unit W where
  extract k _ t := if h : 0 < k.val then decode (rootAt t h) else default

variable (rel : Set (Unit × W))
  (literal : ∀ rs, (rebase P rs).Literal → ((),decode rs) ∈ rel)
  (size : m * 256 < pGold)

private theorem count_mono {T : Type} [Fintype T] (p q : T → Prop) [DecidablePred p] [DecidablePred q]
    (h : ∀ c, p c → q c) :
    ((Finset.univ.filter p).card : ℝ≥0) ≤ (Finset.univ.filter q).card := by
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro c hc
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h _ (Finset.mem_filter.mp hc).2⟩

set_option maxRecDepth 4096 in
noncomputable def phase : ClaimPhase (Q) Unit W rel (fun _ => budget b m) where
  E := extractor (b := b) (m := m) decode
  claim _ := claim P
  S k _ := state P k
  empty _ _ h := by obtain ⟨h,_⟩ := h; contradiction
  next j hj _ t msg before after := by
    fin_cases j
    · obtain ⟨h,_⟩ := after
      contradiction
    · contradiction
    · obtain ⟨_,s,hs⟩ := after
      exact before ⟨by decide,s,hs⟩
  full _ t h := ⟨by decide,countsAt t,h⟩
  rbr x i t := by
    cases x
    obtain rfl := uniqueIndex i
    let rs := rootAt t (by exact Nat.zero_lt_one)
    let problem := fun c : Coins b => ((),decode rs) ∉ rel ∧ ∃ s, (rebase P rs).Good c s
    have bound : ((Finset.univ.filter problem).card : ℝ≥0) ≤ budget b m * Fintype.card (Coins b) := by
      apply (card_le_iff_probUniform_le _ problem _).mpr
      by_cases good : (rebase P rs).Literal
      · exact (QROM.probUniform_eq_zero fun _ h => h.1 (literal rs good)).le.trans bot_le
      · rw [budget_eq]
        exact (IOP.probUniform_mono fun _ (h : problem _) => h.2).trans
          (AggregationDraws.prefix_probability _ size good)
    let flip := fun c : Coins b =>
      ((),decode rs) ∉ rel ∧ ¬state P _ t ∧ state P _ ((Q).concat t c)
    have entail (c : Coins b) (h : flip c) : problem c := by
      obtain ⟨hm,_,_,s,hs⟩ := h
      exact ⟨hm,s,hs⟩
    have same : headerFintype (index A H b m) = inferInstanceAs (Fintype (Coins b)) :=
      Subsingleton.elim _ _
    rw [same]
    have ext : (extractor (b := b) (m := m) decode) (index A H b m).1.castSucc () t = decode rs := rfl
    rw [ext]
    exact (count_mono (T := Coins b) flip problem entail).trans bound

end GordieHowe.Folding.AggregationHeaderPhase
