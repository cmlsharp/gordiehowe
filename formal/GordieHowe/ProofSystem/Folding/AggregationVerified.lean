-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0
module

public import GordieHowe.ProofSystem.Folding.AggregationCompleteness
public import GordieHowe.ProofSystem.Folding.AggregationSecurity
public import GordieHowe.ProofSystem.Folding.SwitchFlatHonestFamily

@[expose] public section

/-!
# Security and completeness for the two-field aggregate

The witness extracted from the classical random-oracle log consists of the
actual two decoded assignments. They obey every local equation and every
lane's public linear operation, and agree on all bits of the packet tape.
The honest prover uses the online switch at every positive recursion depth.
-/
namespace GordieHowe.Folding.AggregationVerified

open IOP SPBCS QROM SwitchChain SwitchLink GKRClaims WalletPairGame
  AggregationProtocol AggregationFieldProtocol AggregationFormat AggregationROM AggregationHonest
open scoped Classical ENNReal NNReal

variable {b m : ℕ} {A : Oracle GoldilocksExt4} {H : Oracle GF2_256}
  (P : Pair A H b m) (L : FieldSchedule A (Odd P)) (R : FieldSchedule H (Binary P))

abbrev Assignments (A : Oracle GoldilocksExt4) (H : Oracle GF2_256) :=
  Message GoldilocksExt4 A.code.k 16 × Message GF2_256 H.code.k 16

instance assignmentInhabited (A : Oracle GoldilocksExt4) (H : Oracle GF2_256) : Inhabited (Assignments A H) :=
  ⟨0,0⟩

def relation : Set (Unit × Assignments A H) := fun ⟨_,a,h⟩ =>
  (Odd P).Literal (assignment a) ∧ (Binary P).Literal (assignment h) ∧
    WalletBitClaims.bits P.aLoc a = WalletBitClaims.bits P.hLoc h

noncomputable def decode (A : Oracle GoldilocksExt4) (H : Oracle GF2_256) (s : Roots A H) : Assignments A H :=
  ⟨(withColumns A s.1).decodeMessage.getD 0,(withColumns H s.2).decodeMessage.getD 0⟩

theorem recover (s : Roots A H) (hs : (rebase P s).Literal) :
    ((),decode A H s) ∈ relation P := by
  obtain ⟨a,h,ha,hh,al,hl,eq⟩ := hs
  change (withColumns A s.1).decodeMessage = some a at ha
  change (withColumns H s.2).decodeMessage = some h at hh
  change (Odd P).Literal (assignment (decode A H s).1) ∧
    (Binary P).Literal (assignment (decode A H s).2) ∧
    WalletBitClaims.bits P.aLoc (decode A H s).1 = WalletBitClaims.bits P.hLoc (decode A H s).2
  simp only [decode,ha,hh,Option.getD_some]
  exact ⟨al,hl,eq⟩

variable (fits : m * 256 < 2^32) {B : ℕ} (x : AggregationContext.Block B)
  (lengths : Option (Fin B → Fin (2^64))) (grant : ℕ)

theorem knowledge {q : ℕ}
    (adv : ROM.Alg (Query 32 0 0 (maxInput P L R fits x lengths)) (Out 32 grant)
      (Claim Unit (config P L R fits x lengths grant).model.NIProof) q) :
    let F := config P L R fits x lengths grant
    let v := verifierBudget P L R
    Pr[h ← (Query 32 0 0 F.L → Out 32 grant) :
      F.model.Accepts h (adv.output h).stmt (adv.output h).proof (F.queries (adv.output h).stmt) ∧
      (adv.append (F.model.expansion F.queries) v).log h (q+v) ∉
        F.model.extracts (relation P) (AggregationCompiled.extractor P L R (decode A H)) (adv.output h).stmt] ≤
      knowledgeErrorROM 32 (q+v) F.model.senc.digestsPerInput (Merges.none AggregationModel.T).nJ
        (AggregationSecurity.error P L R) :=
  AggregationSecurity.knowledge P L R fits x lengths grant (decode A H) (relation P) (recover P) adv

noncomputable def honest := AggregationCompleteness.honest P L R
  (SwitchFlatHonestFamily.flatFamily GoldilocksExt4) (SwitchFlatHonestFamily.flatFamily GF2_256)

theorem ideal_complete : CausalCompletenessError (AggregationCompleteness.relation P L R)
    (AggregationModel.model P L R).V (honest P L R) 0 :=
  AggregationCompleteness.ideal P L R _ _

theorem compiled_complete :
    let F := config P L R fits x lengths grant
    F.model.CompletenessGuarantees F.encoder F.queries (honest P L R)
      (AggregationCompleteness.relation P L R) 0 :=
  AggregationCompleteness.compiled P L R _ _ fits x lengths grant

end GordieHowe.Folding.AggregationVerified
