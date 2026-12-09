-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchVariableFlatSchedule
public import GordieHowe.ProofSystem.Folding.SwitchFlatReaders

@[expose] public section

/-!
# Finite-byte readers for every variable-query flat round

The six verifier draws at each stage have the same byte readers as the
physical fixed profile, except the final subset has the public stage count
`q s`. Its preimage includes the discarded Fisher--Yates ordering.
-/

namespace GordieHowe.Folding.SwitchVariableFlatReaders

open GordieHowe.IOP GordieHowe.SPBCS GordieHowe.Folding.SwitchChain
open GordieHowe.Folding.SwitchFlatSchedule (ShapeChain stageOf slotOf stageOf_lt)
open GordieHowe.Folding.SwitchVariableFlatSchedule
open scoped Classical

variable {K : Type} [Field K] [Fintype K] (state : State K) (d : ℕ)
  (sh : ShapeChain K state.O.code.k d) (q : Fin d → ℕ)

@[instance_reducible] noncomputable def typeFinite (i : Fin (11*d+1)) :
    Fintype ((spec state d sh q).Type i) := by
  dsimp only [spec]
  split
  · exact inferInstanceAs (Fintype (Fin state.O.n → Fin 16 → K))
  · split
    · split <;> first | infer_instance | split <;> infer_instance
    · infer_instance

noncomputable instance challengeFintype (i : (spec state d sh q).ChallengeIdx) :
    Fintype ((spec state d sh q).Challenge i) := typeFinite state d sh q i.1

noncomputable instance challengeDecEq (i : (spec state d sh q).ChallengeIdx) :
    DecidableEq ((spec state d sh q).Challenge i) := Classical.decEq _

/-- A public `q` makes every query reader well formed before its stage
starts. All field challenges retain the existing canonical readers. -/
noncomputable def readers (field : CReader K)
    (hq : ∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩) :
    SpecReaders (spec state d sh q) := by
  rintro ⟨i, hi⟩
  have hz : i.val ≠ 0 := by
    intro h
    simp [spec, show i = 0 from Fin.ext h] at hi
  have hs := stageOf_lt d i hz
  have hslot : slotOf d i = 0 ∨ slotOf d i = 2 ∨ slotOf d i = 4 ∨
      slotOf d i = 6 ∨ slotOf d i = 8 ∨ slotOf d i = 10 := by
    by_contra h
    simp [spec, h] at hi
  change CReader ((spec state d sh q).Type i)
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
  simpa only [h10] using SwitchVariableQuery.reader
    (sh.nodeN state.O.n ⟨stageOf d i, by omega⟩)
    (q ⟨stageOf d i, hs⟩) (hq ⟨stageOf d i, hs⟩)

noncomputable def sampler (field : CReader K)
    (hq : ∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (k e : ℕ) (i : (spec state d sh q).ChallengeIdx) :
    Sampler k e ((spec state d sh q).Challenge i) :=
  (readers state d sh q field hq).sampler k e (fun _ => k+e) i

noncomputable def preimage (field : CReader K)
    (hq : ∀ s, q s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩)
    (k e : ℕ) (i : (spec state d sh q).ChallengeIdx) :
    (sampler state d sh q field hq k e i).Preimage :=
  (readers state d sh q field hq).preimage k e (fun _ => k+e) i

omit [Fintype K] in
theorem fixed_le (s : Fin d) :
    (fixedQueries state d sh) s ≤ sh.nodeN state.O.n ⟨s.val, by omega⟩ :=
  min_le_right _ _

/-- The legacy 178-query byte-reader family is definitionally the fixed
specialization of this public-q schedule. -/
theorem readers_fixed (field : CReader K) :
    readers state d sh (fixedQueries state d sh) field
        (fixed_le state d sh) = SwitchFlatReaders.readers state d sh field := by
  funext i
  rfl

/-- The two actual 32-byte outer-field challenge families. -/
noncomputable abbrev binary (s : State GF2_256) {depth : ℕ}
    (shape : ShapeChain GF2_256 s.O.code.k depth) (q : Fin depth → ℕ)
    (hq : ∀ j, q j ≤ shape.nodeN s.O.n ⟨j.val, by omega⟩) :=
  readers s depth shape q CReader.gf2_256 hq

noncomputable abbrev odd (s : State GoldilocksExt4) {depth : ℕ}
    (shape : ShapeChain GoldilocksExt4 s.O.code.k depth) (q : Fin depth → ℕ)
    (hq : ∀ j, q j ≤ shape.nodeN s.O.n ⟨j.val, by omega⟩) :=
  readers s depth shape q CReader.goldilocksExt4 hq

end GordieHowe.Folding.SwitchVariableFlatReaders
