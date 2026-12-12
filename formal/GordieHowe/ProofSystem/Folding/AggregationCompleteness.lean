-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.AggregationHonest
public import GordieHowe.ProofSystem.Folding.AggregationROM
public import GordieHowe.SPBCS.Theorems

@[expose] public section

/-!
# Completeness of the encoded two-field aggregate

A valid pair of field assignments, including its common packet bits and GKR
pads, yields a causal response to every ideal challenge. For a fixed valid
witness the compiled ROM proof incurs the compiler's sampler-overrun and
transcript-key collision terms.
-/

namespace GordieHowe.Folding.AggregationCompleteness

open IOP SPBCS QROM SwitchChain WalletPairGame AggregationProtocol AggregationHonest
  AggregationModel AggregationROM
open scoped Classical ENNReal NNReal

variable {b m : ℕ} {A : Oracle GoldilocksExt4} {H : Oracle GF2_256} (P : Pair A H b m)
  (L : FieldSchedule A (Odd P)) (R : FieldSchedule H (Binary P))
  (af : AggregationHonestField.FlatFamily GoldilocksExt4) (hf : AggregationHonestField.FlatFamily GF2_256)

def relation : Set (Unit × Witness P) := {v | Valid P L R v.2}

noncomputable def honest (w : Witness P) (_ : Unit) : CausalProver (Stream P L R) T Unit :=
  CausalProver.ofLeaf (CausalTranscript.proverFor (fun _ : Unit => family P L R w af hf)
    (fun i => Classical.choice (AggregationKnowledge.specNonempty P L R i)))

theorem accepts (w : Witness P) (hv : Valid P L R w) (c : Chs (Stream P L R) T) :
    (model P L R).V () ((honest P L R af hf w ()).run () c) = true := by
  change AggregationProtocol.check P L R (((honest P L R af hf w ()).run () c) (.here ())) = true
  unfold honest
  rw [CausalProver.run_ofLeaf,CausalTranscript.run_proverFor]
  exact AggregationHonest.accepts P L R w af hf hv _

theorem ideal : CausalCompletenessError (relation P L R) (model P L R).V (honest P L R af hf) 0 := by
  intro x w hv
  cases x
  exact (QROM.probUniform_eq_zero (fun u h => h (accepts P L R af hf w hv u.2))).le

variable (fits : m*256 < 2^32) {B : ℕ} (x : AggregationContext.Block B)
  (lengths : Option (Fin B → Fin (2^64))) (grant : ℕ)

theorem compiled :
    let F := config P L R fits x lengths grant
    F.model.CompletenessGuarantees F.encoder F.queries (honest P L R af hf) (relation P L R) 0 :=
  (config P L R fits x lengths grant).model.completenessGuarantees (ideal P L R af hf)

end GordieHowe.Folding.AggregationCompleteness
