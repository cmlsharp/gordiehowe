-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.Applications.MLDSA44.Honest.SourceRoles
public import GordieHoweCerts.Applications.MLDSA44.Honest.HashVal
public import GordieHowe.Applications.MLDSA44.Names.NativeRoles

public section

namespace GordieHowe.MLDSA44

open RealizedProgram GordieHowe.Keccak GordieHowe.KeccakTrace

variable {program : RealizedProgram} [N : MldsaNNames program] [MldsaHHonest program]
  [R : MldsaNRoleSlots program] [MldsaNRoleSlotsFacts program]
  {F0 FH : FieldInterp} [HField FH] [MldsaHConstsSelect program FH]
  {L : Nat} (y : MLDSA44.PoP.HonestInput 0 L)

/-- **The honest values of the hash's source roles** on an honest input: the message buffer, the
prefix flags, the packed `w1` and `μ` words, the permutations' round words, and the rounds'
word slots (`MldsaNRoleSlots.hashRoundSlots`). -/
noncomputable def honestHashInputs (program : RealizedProgram) [R : MldsaNRoleSlots program]
    (FH : FieldInterp) [HField FH] {L : Nat} (y : MLDSA44.PoP.HonestInput 0 L) :
    HashSourceValues FH.K := ⟨(honestData (K := FH.K) y).buf,
  (fun j => ((flagNat L j : Nat) : FH.K)),
  packWord (honestData (K := FH.K) y).w1,
  packWord (honestData (K := FH.K) y).mu,
  (fun p t j => if hp : p < 10 then if ht : t < 24 then
    stateWords HField.packing
      (iterRounds ((honestData (K := FH.K) y).states ⟨p, hp⟩) (t + 1)) j
    else 0 else 0),
  R.hashRoundSlots⟩

/-- **A checked buffer role reads exactly the existing honest hash buffer.** -/
theorem hash_role_buffer {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.msg = some (.hashBit, HashSlot.buffer)) (j : Nat) :
    (honestHashInputs program FH y).valuation (program := program) (I := mldsaInterpOf F0 FH)
        classifier N.msg j =
      hashVal (program := program) (F0 := F0) y N.msg j := by
  rw [HashSourceValues.valuation_of_lookup _ h]
  exact (hashVal_buffer y j).symm

/-- **A checked flag role reads exactly the existing honest prefix flags.** -/
theorem hash_role_flags {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.msgInMessage = some (.hashBit, HashSlot.flags)) (j : Nat) :
    (honestHashInputs program FH y).valuation (program := program) (I := mldsaInterpOf F0 FH)
        classifier N.msgInMessage j =
      hashVal (program := program) (F0 := F0) y N.msgInMessage j := by
  rw [HashSourceValues.valuation_of_lookup _ h]
  exact (hashVal_flags y j).symm

/-- **A checked `w1` role reads exactly the existing honest packed words.** -/
theorem hash_role_w1 {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.w1Words = some (.hashWord, HashSlot.w1)) (j : Nat) :
    (honestHashInputs program FH y).valuation (program := program) (I := mldsaInterpOf F0 FH)
        classifier N.w1Words j =
      hashVal (program := program) (F0 := F0) y N.w1Words j := by
  rw [HashSourceValues.valuation_of_lookup _ h]
  exact (hashVal_w1 y j).symm

/-- **A checked digest role reads exactly the existing honest packed digest.** -/
theorem hash_role_mu {classifier : SourceRoleClassifier}
    (h : classifier.lookup N.muOutWords = some (.hashWord, HashSlot.mu)) (j : Nat) :
    (honestHashInputs program FH y).valuation (program := program) (I := mldsaInterpOf F0 FH)
        classifier N.muOutWords j =
      hashVal (program := program) (F0 := F0) y N.muOutWords j := by
  rw [HashSourceValues.valuation_of_lookup _ h]
  exact (hashVal_mu y j).symm

/-- **A checked round-word role reads exactly the existing honest permutation trace.** -/
theorem hash_role_words {classifier : SourceRoleClassifier} (p : Fin 10) (t : Fin 24)
    (h : classifier.lookup (N.wordsVal p t) = some (.hashWord, (R.hashRoundSlots.get p t : Nat))) (j
        : Nat) :
    (honestHashInputs program FH y).valuation (program := program) (I := mldsaInterpOf F0 FH)
      classifier (N.wordsVal p t) j =
      hashVal (program := program) (F0 := F0) y (N.wordsVal p t) j := by
  rw [HashSourceValues.valuation_of_lookup _ h, HashSourceValues.meaning_round _ j
    (MldsaNRoleSlotsFacts.get_ne_w1 (program := program) p t)
    (MldsaNRoleSlotsFacts.get_ne_mu (program := program) p t) (MldsaNRoleSlotsFacts.owner?_get p t)]
  simp only [honestHashInputs, dite_eq_left p.isLt, dite_eq_left t.isLt]
  exact (hashVal_words y p t j).symm

end GordieHowe.MLDSA44
