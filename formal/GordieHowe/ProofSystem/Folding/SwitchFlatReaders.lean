-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchFlatSchedule
public import GordieHowe.ProofSystem.Folding.SwitchQuerySampler
public import GordieHowe.ProofSystem.Program.Transcript.FieldReaders

@[expose] public section

/-!
# Byte challenge readers for the physical multi-stage switch

All six challenge moves in a stage have a source-derived reader. The first
draws the vector of claim-batching coefficients, the next four draw one
field element each, and the last uses the unordered Fisher--Yates draw on
the parent domain. The concrete narrow and wide inner codecs are separate
from the 32-byte outer field readers here.
-/

namespace GordieHowe.Folding.SwitchFlatReaders

open IOP SPBCS SwitchChain SwitchFlatSchedule
open scoped Classical

variable {K : Type} [Field K] [Fintype K] (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d)

/-- All message and challenge types of the physical schedule are finite. -/
@[instance_reducible] noncomputable def typeFinite (i : Fin (11*d+1)) :
    Fintype ((spec state d sh).Type i) := by
  dsimp only [spec]
  split
  · exact inferInstanceAs (Fintype (Fin state.O.n → Fin 16 → K))
  · split
    · split <;> first | infer_instance | split <;> infer_instance
    · infer_instance

noncomputable instance challengeFintype (i : (spec state d sh).ChallengeIdx) :
    Fintype ((spec state d sh).Challenge i) := typeFinite state d sh i.1

noncomputable instance challengeDecEq (i : (spec state d sh).ChallengeIdx) :
    DecidableEq ((spec state d sh).Challenge i) := Classical.decEq _

/-- The public stage and role fix the byte reader before the draw. -/
noncomputable def readers (field : CReader K) : SpecReaders (spec state d sh) := by
  rintro ⟨i, hi⟩
  have hz : i.val ≠ 0 := by
    intro h
    simp [spec, show i = 0 from Fin.ext h] at hi
  have hs := stageOf_lt d i hz
  have hslot : slotOf d i = 0 ∨ slotOf d i = 2 ∨ slotOf d i = 4 ∨
      slotOf d i = 6 ∨ slotOf d i = 8 ∨ slotOf d i = 10 := by
    by_contra h
    simp [spec, h] at hi
  change CReader ((spec state d sh).Type i)
  simp only [spec, hz, hs, ↓reduceDIte]
  by_cases h0 : slotOf d i = 0
  · simpa only [h0] using CReader.pi _ field
  by_cases h2 : slotOf d i = 2
  · simpa only [h2] using field
  by_cases h4 : slotOf d i = 4
  · simpa only [h4] using field
  by_cases h6 : slotOf d i = 6
  · simpa only [h6] using field
  by_cases h8 : slotOf d i = 8
  · simpa only [h8] using field
  have h10 : slotOf d i = 10 := by omega
  simpa only [h10] using SwitchQuerySampler.reader _

noncomputable def sampler (field : CReader K) (k e : ℕ) (i : (spec state d sh).ChallengeIdx) :
    Sampler k e ((spec state d sh).Challenge i) :=
  (readers state d sh field).sampler k e (fun _ => k+e) i

/-- A stream consistent with an observed challenge is sampled using
the bounded native reader's path counts. The subset case samples its
discarded ordering with mixed-radix Fisher--Yates indices. -/
noncomputable def preimage (field : CReader K) (k e : ℕ) (i : (spec state d sh).ChallengeIdx) :
    (sampler state d sh field k e i).Preimage :=
  (readers state d sh field).preimage k e (fun _ => k+e) i

noncomputable abbrev binary (s : State GF2_256) {n : ℕ} (shape : ShapeChain GF2_256 s.O.code.k n) :=
  readers s n shape CReader.gf2_256

noncomputable abbrev odd (s : State GoldilocksExt4) {n : ℕ}
    (shape : ShapeChain GoldilocksExt4 s.O.code.k n) := readers s n shape CReader.goldilocksExt4

end GordieHowe.Folding.SwitchFlatReaders
