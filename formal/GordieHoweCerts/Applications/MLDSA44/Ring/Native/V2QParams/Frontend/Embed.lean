-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.MLDSA44.Ring.Native.Frontend.Embed
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.Program
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.ShapeFacts
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Program
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.Certified
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Certified
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Names
public import GordieHoweCerts.Generated.MLDSA44.Ring.Native.V2QParams.Names
public import GordieHowe.Language.Realizations.CircuitInput

@[expose] public section

/-!
# GordieHowe frontend: `MLDSA44.Ring.Native.V2QParams` holds its native source program's core

The native ML-DSA-44 ring program at the V2Q parameters
(`GordieHowe.Generated.MLDSA44.Ring.Native.V2QParams.Program.program`) holds the native ML-DSA-44
program's domain `H` core and domain `A` gadgets at the same parameters under the renaming of
its checked embedding data (`Ring.Native.MldsaRingEmbed`).
-/

namespace GordieHowe.MLDSA44.Ring.Native.V2QParams

open Generated.MLDSA44.Ring.Native.V2QParams.Program (program)
open Generated.MLDSA44.Ring.Native.V2QParams.Names (names)

/-- The native ML-DSA program at the V2Q parameters, whose parts the ring program holds. -/
abbrev nat : RealizedProgram := Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Program.program

/-- **The checked embedding data** of the native program's parts. -/
abbrev embedData : RealizedProgram.EmbedData := Generated.MLDSA44.Ring.Native.V2QParams.Shapes.embedding_native_2eparts_data

/-- **The renaming**, the embedData's (`EmbedData.renamingAfter`). -/
abbrev σ : RealizedProgram.Renaming := embedData.renamingAfter

/-- **The ring predicate of each held native predicate**, from the embedData's pairs. -/
def heldPred (k : ℕ) : ℕ := ((embedData.equals ++ embedData.bodies).lookup k).getD k

/-- The checked embedding at the renaming. -/
theorem holds : embedData.Holds program σ :=
  Generated.MLDSA44.Ring.Native.V2QParams.ShapeFacts.embedding_native_2eparts_holds σ
    embedData.agrees_renamingAfter

/-- **The ring program holds the native program's parts** (`RealizedProgram.Embedding`). -/
theorem embedding : nat.Embedding program σ embedData.V embedData.R :=
  holds.embedding_at rfl rfl rfl

/-- **Native predicate `k` of domain `H`'s core is ring predicate `heldPred k`**, renamed, a source
predicate. -/
theorem hPredCorr : ∀ k, (Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Names.names.corePreds.lo : ℕ) ≤ k → k
    ≤ Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Names.names.corePreds.hi →
    nat.equalCorrB program σ embedData.V embedData.R (nat.predicate k).body
      (program.predicate (heldPred k)).body = true ∧
      heldPred k < program.predicates.length ∧
      program.inSource (program.predicate (heldPred k)) = true := by
  have hl : ∀ k ∈ Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Names.names.corePreds.toList, (k, heldPred k)
      ∈ embedData.equals := by
    decide +kernel
  intro k hlo hhi
  exact holds.equals_at rfl rfl rfl (hl k (RealizedProgram.IdRange.mem_toList.2 ⟨hlo, hhi⟩))

/-- **Native predicate `k` of SampleInBall's second draw is ring predicate `heldPred k`**,
renamed, a source predicate (the native source program draws once: none). -/
theorem copyCorr : ∀ k ∈ Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Names.names.secondDrawPreds.map RealizedProgram.Id.val,
    nat.equalCorrB program σ embedData.V embedData.R (nat.predicate k).body
      (program.predicate (heldPred k)).body = true ∧
      heldPred k < program.predicates.length ∧
      program.inSource (program.predicate (heldPred k)) = true := by
  have hl : ∀ k ∈ Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Names.names.secondDrawPreds.map RealizedProgram.Id.val,
      (k, heldPred k) ∈ embedData.equals := by
    decide +kernel
  exact fun k hk => holds.equals_at rfl rfl rfl (hl k hk)

/-- **Native predicate `k` of domain `A`'s gadget source predicates is ring predicate
`heldPred k`**, renamed. -/
theorem aPredCorr : ∀ k ∈ Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Names.names.aGadgetSourcePreds,
    nat.bodyCorrB program σ embedData.V embedData.R (nat.predicate k).body
      (program.predicate (heldPred k)).body = true ∧ heldPred k < program.predicates.length := by
  have hl : ∀ k ∈ Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Names.names.aGadgetSourcePreds,
      ((k : ℕ), heldPred k) ∈ embedData.bodies := by decide +kernel
  exact fun k hk => holds.bodies_at rfl rfl rfl (hl k hk)

/-- **The ring predicates of domain `A`'s gadget source predicates are source predicates.** -/
theorem aSourceCorr : ∀ k ∈ Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Names.names.aGadgetSourcePreds,
    program.inSource (program.predicate (heldPred k)) = true := by
  have hl : ∀ k ∈ Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Names.names.aGadgetSourcePreds, heldPred k ∈
      embedData.sources := by decide +kernel
  exact fun k hk => holds.sources _ (hl k hk)

/-- The embedData's challenge images are the ring's native challenges, in order. -/
theorem chals_eq : embedData.chals =
    List.range' (names.nativeChallenges.base : ℕ) names.nativeChallenges.count := by
  decide +kernel

/-- **The native challenge `j` is the ring program's `j + base`**, `base` the first native
challenge's image (the ring draws the member table's `γ` and the relation's `r` first). -/
theorem chal2 : ∀ j, σ.chal j = j + names.nativeChallenges.base :=
  MLDSA44.renamingAfter_chal_of_range chals_eq

/-- **The ring program's renamed challenge has the native challenge `j`'s phase.** -/
theorem chalPhase : ∀ j, (program.challenge (σ.chal j)).phase = (nat.challenge j).phase := by
  intro j
  have hb := Generated.MLDSA44.Ring.Native.V2QParams.Names.nativeChallenges_val
  have hc := Generated.MLDSA44.Ring.Native.V2QParams.Names.nativeChallenges_count
  rcases lt_or_ge j names.nativeChallenges.count with hj | hj
  · exact holds.chalPhase j (by rw [chals_eq, List.length_range']; exact hj)
  · rw [chal2]
    have h2 : nat.challenges.length = names.nativeChallenges.count :=
      holds.chalCount.trans (by rw [chals_eq, List.length_range'])
    have h1 : program.challenges.length = 6 :=
      Generated.MLDSA44.Ring.Native.V2QParams.ShapeFacts.challenges_length
    simp only [RealizedProgram.challenge, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by rw [h1]; omega), List.getElem?_eq_none (by rw [h2]; exact hj)]

/-- **The ring program at the V2Q parameters holds the native program's parts.** -/
instance : MldsaRingEmbed program where
  nat := nat
  natNames := Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Names.names
  natFacts := Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Names.facts
  natRoleSlots := Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Names.roleSlots
  natRoleSlotsFacts := Generated.MLDSA44.Ring.Native.V2QParams.NativeSource.Names.roleSlotsFacts
  σ := σ
  V := embedData.V
  R := embedData.R
  pred := heldPred
  embedding := embedding
  hPredCorr := hPredCorr
  copyCorr := copyCorr
  aPredCorr := aPredCorr
  aSourceCorr := aSourceCorr
  chalPhase := chalPhase
  chalMono := (embedData.renamingAfter_chal_strictMono (by rw [chals_eq]; decide)).monotone
  readV := by decide +kernel
  readR := by decide +kernel
  held := embedData.equals ++ embedData.bodies
  pred_held := by decide +kernel

end GordieHowe.MLDSA44.Ring.Native.V2QParams
