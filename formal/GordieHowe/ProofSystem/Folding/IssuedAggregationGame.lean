-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.PacketReplayCircuit

@[expose] public section

/-!
# Extracting an ordered tuple of issued proof bytes

The extractor decodes the first odd codeword and runs the canonical packet
reader. A single accepting relation covers both deterministic field verifiers
on exactly those bytes and a block predicate such as the wallet's joint seal.
Each branch carries its local arithmetic realization and projected call sites.
-/

namespace GordieHowe.Folding.IssuedAggregationGame

open VerifierReplay IssuedWalletProof ProjectedQuadratics SwitchChain GKRClaims WalletBitEquality
open PacketReplayCircuit WalletPairGame
open scoped Classical ENNReal NNReal

variable {W Statement SA SH : Type} {B b m a h : ℕ}

structure Part {K S : Type} [Field K] [DecidableEq K] {n : ℕ} (P : Program K W Statement S n)
    (lanes : VerifierReplay.Layout B b) (w : Fin B → W) (x : Fin B → Statement)
    (allow : ProofBytes B → Prop) (k m : ℕ) where
  loc : Observed P b m → Coordinate k
  checks : QuadraticSystem K (Coordinate k)
  local_correct : ∀ v, checks.Holds v → Local P lanes w x allow (v ∘ loc)

variable {OA : Oracle GoldilocksExt4} {OH : Oracle GF2_256}
  (A : Program GoldilocksExt4 W Statement SA a) (H : Program GF2_256 W Statement SH h)
  (lanes : VerifierReplay.Layout B b) (wallet : Fin B → W) (statement : Fin B → Statement)
  (allow : ProofBytes B → Prop)
  (left : Part A lanes wallet statement allow OA.code.k m)
  (right : Part H lanes wallet statement (fun _ => True) OH.code.k m)

def circuit : Pair OA OH b m where
  odd := batch A left.loc left.checks
  bin := batch H right.loc right.checks
  aLoc := fun z => left.loc (.inl z)
  hLoc := fun z => right.loc (.inl z)

noncomputable def decoded : Option (ProofBytes B) :=
  OA.decodeMessage.bind fun M => packets B (WalletBitClaims.bits (fun z => left.loc (.inl z)) M)

def Accepted (ps : ProofBytes B) : Prop :=
  allow ps ∧ ∀ j, A.finish (A.run (wallet j,statement j,ps j) (Fin.last a)) = true ∧
    H.finish (H.run (wallet j,statement j,ps j) (Fin.last h)) = true

theorem decode_literal (hl : (circuit A H lanes wallet statement allow left right).Literal) :
    ∃ ps, decoded A lanes wallet statement allow left = some ps ∧
      Accepted A H wallet statement allow ps := by
  obtain ⟨MA,MH,hma,_,ha,hh,he⟩ := hl
  obtain ⟨ps,hps,hok,va⟩ := literal_extract A lanes wallet statement allow left.loc left.checks
    (assignment MA) (left.local_correct _) ⟨(QuadraticSystem.holds_and _ _ _).mp ha.1 |>.1,ha.2⟩
  obtain ⟨qs,hqs,_,vh⟩ := literal_extract H lanes wallet statement (fun _ => True) right.loc
    right.checks (assignment MH) (right.local_correct _)
    ⟨(QuadraticSystem.holds_and _ _ _).mp hh.1 |>.1,hh.2⟩
  change valueBits A (assignment MA ∘ left.loc) = valueBits H (assignment MH ∘ right.loc) at he
  rw [← he, hps] at hqs
  cases Option.some.inj hqs
  refine ⟨ps, ?_,hok,fun j => ⟨va j,vh j⟩⟩
  rw [decoded,hma]
  exact hps

local notation "P" => circuit A H lanes wallet statement allow left right

/-- With the two roots fixed before the challenge, failure of the specified
decoder to return valid issued bytes bounds the complete interactive
verifier's acceptance probability. The binary prover sees the odd history. -/
theorem extraction_probability (s : WalletPairGame.Coins b → Counts m)
    (L : (c : WalletPairGame.Coins b) → (P).AExec c (s c))
    (R : (c : WalletPairGame.Coins b) → SwitchHistory.Full (L c) → (P).HExec c (s c))
    (size : m * 256 < pGold) (δ : ℝ≥0) (ba : ∀ c, (L c).error ≤ δ)
    (bh : ∀ c hist, (R c hist).error ≤ δ)
    (failure : ¬∃ ps, decoded A lanes wallet statement allow left = some ps ∧
      Accepted A H wallet statement allow ps) :
    (P).verdict s L R true ≤ (δ : ℝ≥0∞) + Pair.challengeError b m :=
  (P).extraction_probability s L R size δ ba bh (fun ok => failure
    (decode_literal A H lanes wallet statement allow left right ok))

end GordieHowe.Folding.IssuedAggregationGame
