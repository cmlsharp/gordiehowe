-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationSecurity
public import GordieHowe.ProofSystem.Folding.V2IssuedPublic

@[expose] public section

/-!
# Classical ROM knowledge of an ordered list of issued V2 payment proofs

The extractor returns the original packet bytes. The relation checks both
wallet field verifiers and the final joint seal on those bytes. Local
quadratic realizations and the pre-gamma reductions are supplied by the
wallet circuit. The verifier, encoding, query budget and extractor of the
outer argument are fixed by the construction.
-/

namespace GordieHowe.Folding.V2IssuedROM

open IOP SPBCS QROM SwitchChain VerifierReplay IssuedWalletProof IssuedAggregationGame
  V2SignedOpeningPair V2WalletWireNativeTranscript V2IssuedAggregation
  AggregationProtocol AggregationKnowledge AggregationFormat AggregationROM
open scoped Classical ENNReal NNReal

variable {B b m : ℕ} (cap : ℕ) (sys : SystemMeta) (D : Reductions) (p : V2IssuedPublic.Public B)
  {OA : Oracle GoldilocksExt4} {OH : Oracle GF2_256} (lanes : VerifierReplay.Layout B b)
  (left : Part (outerA cap sys D) lanes (fun _ => ()) (V2IssuedPublic.statements p)
    (V2IssuedPublic.allow p cap sys D) OA.code.k m)
  (right : Part (outerH cap sys D) lanes (fun _ => ()) (V2IssuedPublic.statements p)
    (fun _ => True) OH.code.k m)

noncomputable abbrev pair := circuit (OA := OA) (OH := OH) (outerA cap sys D) (outerH cap sys D)
  lanes (fun _ => ()) (V2IssuedPublic.statements p) (V2IssuedPublic.allow p cap sys D) left right

noncomputable abbrev decoder := IssuedAggregationKnowledge.extract (OA := OA) (OH := OH)
  (outerA cap sys D) lanes (fun _ => ()) (V2IssuedPublic.statements p) (V2IssuedPublic.allow p cap sys D) left

theorem recover (rs : Roots OA OH)
    (hl : (rebase (pair (OA := OA) (OH := OH) cap sys D p lanes left right) rs).Literal) :
    ((),decoder (OA := OA) (OH := OH) cap sys D p lanes left rs) ∈ V2IssuedPublic.payment p cap sys D := by
  obtain ⟨ps,hp,ha⟩ := IssuedAggregationKnowledge.retrieve (OA := OA) (OH := OH)
    (outerA cap sys D) (outerH cap sys D) lanes (fun _ => ()) (V2IssuedPublic.statements p)
    (V2IssuedPublic.allow p cap sys D) left right rs hl
  exact ⟨ps,hp,(V2IssuedPublic.accepted p cap sys D ps).mp ha⟩

local notation "𝒫" => pair (OA := OA) (OH := OH) cap sys D p lanes left right

variable (L : FieldSchedule OA (Odd (pair (OA := OA) (OH := OH) cap sys D p lanes left right)))
  (R : FieldSchedule OH (Binary (pair (OA := OA) (OH := OH) cap sys D p lanes left right)))
  (fits : m*256 < 2^32) (grant : ℕ)

theorem knowledge {q : ℕ}
    (adv : ROM.Alg (Query 32 0 0 (maxInput 𝒫 L R fits (V2IssuedPublic.header p sys fits) p.lengths))
      (Out 32 grant) (Claim Unit (config 𝒫 L R fits (V2IssuedPublic.header p sys fits) p.lengths grant).model.NIProof) q) :
    let F := config 𝒫 L R fits (V2IssuedPublic.header p sys fits) p.lengths grant
    let v := verifierBudget 𝒫 L R
    Pr[h ← (Query 32 0 0 F.L → Out 32 grant) :
      F.model.Accepts h (adv.output h).stmt (adv.output h).proof (F.queries (adv.output h).stmt) ∧
      (adv.append (F.model.expansion F.queries) v).log h (q+v) ∉
        F.model.extracts (V2IssuedPublic.payment p cap sys D) (AggregationCompiled.extractor 𝒫 L R
          (decoder (OA := OA) (OH := OH) cap sys D p lanes left)) (adv.output h).stmt] ≤
      knowledgeErrorROM 32 (q+v) F.model.senc.digestsPerInput (Merges.none AggregationModel.T).nJ
        (AggregationSecurity.error 𝒫 L R) :=
  AggregationSecurity.knowledge 𝒫 L R fits (V2IssuedPublic.header p sys fits) p.lengths grant
    (decoder (OA := OA) (OH := OH) cap sys D p lanes left) (V2IssuedPublic.payment p cap sys D)
    (recover cap sys D p lanes left right) adv

end GordieHowe.Folding.V2IssuedROM
