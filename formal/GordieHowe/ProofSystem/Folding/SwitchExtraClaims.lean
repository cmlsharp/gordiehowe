-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.Folding.SwitchCircuitGame

@[expose] public section

/-!
# Additional public linear openings on the initial table

The two fields' packet comparison supplies linear openings after its own
challenge and response. Append those openings directly to the first
switch's batching vector. The GKR circuit never expands the counts into
gates. Extraction supplies a single decoded source satisfying the circuit
and every appended claim, at the ordinary GKR and switch error.
-/

namespace GordieHowe.Folding.SwitchExtraClaims

open GKR GKRClaims SwitchChain SwitchGame SwitchLink UnmaskedGKR IOP
open scoped Classical NNReal ENNReal

variable {K Pub : Type} [Field K] {a : ℕ}

def append (s : State K) (extra : Fin a → Claim K s.O.code.k 16) : State K where
  O := s.O
  num := s.num + a
  claim := Fin.addCases s.claim extra

theorem appended (s : State K) (extra : Fin a → Claim K s.O.code.k 16)
    (hv : (append s extra).Valid) :
    ∃ fs, RSCode.Nearby s.O.code s.O.table fs ∧
      (∀ j, (s.claim j).Holds (s.O.message fs)) ∧ (∀ j, (extra j).Holds (s.O.message fs)) := by
  obtain ⟨fs, hn, h⟩ := hv
  exact ⟨fs,hn,fun j => by simpa only [append, Fin.addCases_left] using h (Fin.castAdd a j),
    fun j => by simpa only [append, Fin.addCases_right] using h (Fin.natAdd s.num j)⟩

theorem base_accepts (s : State K) (M : Message K s.O.code.k 16)
    (extra : Fin a → Claim K s.O.code.k 16) (h : baseAccepts s M) (he : ∀ j, (extra j).Holds M) :
    baseAccepts (append s extra) M := by
  refine ⟨h.1, ?_⟩
  intro j
  induction j using Fin.addCases with
  | left i => simpa only [append, Fin.addCases_left] using h.2 i
  | right i => simpa only [append, Fin.addCases_right] using he i

variable [Fintype K] [DecidableEq K] {d : ℕ}
  (O : Oracle K) (S : LayeredCircuit K d) (nodes : Sumcheck.Nodes K)
  (I : SourceInput.InputForms K (Coordinate O.code.k) Pub d)
  (pad : S.PadIdx → Coordinate O.code.k) (p : Pub)
  (extra : Fin a → Claim K O.code.k 16)

theorem initial_probability (prv : Prover (S.interaction nodes).spec Unit)
    (ab : SwitchCircuitGame.Transcript S nodes → Factors S)
    (reject : ¬∃ M, O.decodeMessage = some M ∧ S.Satisfied (I.input p (assignment M)) ∧
      ∀ j, (extra j).Holds M) :
    Pr[ch ← SwitchCircuitGame.Challenges S nodes :
      (append (initial O S nodes I pad p (prv.run () ch) (ab (prv.run () ch))) extra).Valid] ≤
        (∑ i, S.error nodes i : ℝ≥0) := by
  by_cases he : ∃ M, O.decodeMessage = some M ∧ ∀ j, (extra j).Holds M
  · obtain ⟨M,hm,he⟩ := he
    refine (QROM.probUniform_mono (E' := fun ch =>
      (initial O S nodes I pad p (prv.run () ch) (ab (prv.run () ch))).Valid) ?_).trans
      (SwitchCircuitGame.initial_probability O S nodes I pad p prv ab ?_)
    · intro ch h
      obtain ⟨fs,hn,hq,_⟩ := appended _ _ h
      exact ⟨fs,hn,hq⟩
    · rintro ⟨M',hm',hq⟩
      obtain rfl : M = M' := Option.some.inj (hm.symm.trans hm')
      exact reject ⟨M,hm,hq,he⟩
  · refine (QROM.probUniform_eq_zero ?_).le.trans bot_le
    intro ch hv
    obtain ⟨fs,hn,_,hq⟩ := appended _ _ hv
    exact he ⟨_,O.decodeMessage_of_nearby hn,hq⟩

theorem extraction_probability (prv : Prover (S.interaction nodes).spec Unit)
    (ab : SwitchCircuitGame.Transcript S nodes → Factors S) (bs : List ℝ≥0)
    (G : (tr : SwitchCircuitGame.Transcript S nodes) →
      Game (append (initial O S nodes I pad p tr (ab tr)) extra) bs)
    (reject : ¬∃ M, O.decodeMessage = some M ∧ S.Satisfied (I.input p (assignment M)) ∧
      ∀ j, (extra j).Holds M) :
    ((PMF.uniformOfFintype (SwitchCircuitGame.Challenges S nodes)).bind
      (fun ch => verdict (G (prv.run () ch)))) true ≤
      ((bs.sum + ∑ i, S.error nodes i : ℝ≥0) : ℝ≥0∞) := by
  refine (bind_accept_le (fun ch =>
    (append (initial O S nodes I pad p (prv.run () ch) (ab (prv.run () ch))) extra).Valid) _ bs.sum
      (fun ch h => invalid_probability (G (prv.run () ch)) h)).trans ?_
  simpa only [ENNReal.coe_add] using add_le_add_right
    (initial_probability O S nodes I pad p extra prv ab reject) (bs.sum : ℝ≥0∞)

end GordieHowe.Folding.SwitchExtraClaims
