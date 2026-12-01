-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHoweNative.Language.ProofForms
public import GordieHowe.ProofSystem.GKR.MaskedReduction
public import GordieHowe.ProofSystem.GKR.SingleHand.Honest
public import GordieHowe.ProofSystem.GKR.SingleHand.Charges
public import GordieHowe.ProofSystem.FieldProof.Part
public import GordieHowe.ProofSystem.FieldProof.NonzeroChallenge
public import GordieHowe.ProofSystem.Ligero.RelativeLayout

@[expose] public section

/-!
# GKR on a layered circuit at a hand form

The GKR of a layered circuit runs at one of two forms (`GkrForm`): the two-hand masked GKR
(`maskedReduction`) or the single-hand GKR with nonzero terminal challenges and every output
weighted (`reductionSH`). The honest single-hand prover proves the grouped relation on
circuits with one assertion term per gate; a circuit has what the honest GKR at a form needs
(`HandOk`) when it has that at the single-hand form.

At each form the circuit's GKR is a part of a domain's proof (`FieldProof.Part`): `part` at the
two-hand form (the circuit satisfied on its input, its errors charged their sum), `partSH` at the
single-hand form (the circuit satisfied per assertion term, its errors charged
`SingleHand.charges`). The pads at a form are `PadsAt g`. The choice of the form is made here
once, generic over the circuit: the masked reduction (`maskedReductionAt`), the part (`partAt`),
the simulator (`simAt`), the honest prover (`honestAt`), its commitment by the cells
(`commitsAt`) and the sizes (`sizeAt`), each by the form.
-/

namespace GordieHowe.GKR.LayeredCircuit

open IOP IOP.PartCharges FieldProof
open GordieHowe.RealizedProgram (GkrForm)
open scoped NNReal

variable {F ι V Pub : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] {d : ℕ}
  (S : LayeredCircuit F d)

/-- **The pads of a circuit's GKR at the form `g`**: the two-hand masked GKR's (`PadIdx`), the
single-hand GKR's (`shPads` of them). -/
def PadsAt : GkrForm → Type
  | .twoHand => S.PadIdx
  | .singleHand => Fin S.shPads

instance (g : GkrForm) : Fintype (S.PadsAt g) := by
  cases g
  · exact (inferInstance : Fintype S.PadIdx)
  · exact (inferInstance : Fintype (Fin S.shPads))

instance (g : GkrForm) : Encodable (S.PadsAt g) := by
  cases g
  · exact (inferInstance : Encodable S.PadIdx)
  · exact (inferInstance : Encodable (Fin S.shPads))

instance (g : GkrForm) : DecidableEq (S.PadsAt g) := by
  cases g
  · exact (inferInstance : DecidableEq S.PadIdx)
  · exact (inferInstance : DecidableEq (Fin S.shPads))

/-- **A circuit has what the honest GKR at a form needs**: nothing at the two-hand form; one
assertion term per gate at the single-hand form. -/
inductive HandOk : GkrForm → Prop
  /-- The two-hand form needs nothing. -/
  | twoHand : HandOk .twoHand
  /-- The single-hand form needs one assertion term per gate. -/
  | singleHand (unique : SingleHand.AllUniqueAssertions S.circuit) : HandOk .singleHand

omit [Fintype F] [DecidableEq F] in
variable {S} in
/-- A circuit that has what the single-hand GKR needs has one assertion term per gate. -/
theorem HandOk.unique (h : S.HandOk .singleHand) : SingleHand.AllUniqueAssertions S.circuit := by
  cases h with
  | singleHand h => exact h

omit [Fintype F] [DecidableEq F] in
/-- A circuit has what the single-hand GKR needs exactly when it has one assertion term per
gate. -/
theorem handOk_singleHand_iff : S.HandOk .singleHand ↔ SingleHand.AllUniqueAssertions S.circuit :=
  ⟨HandOk.unique, .singleHand⟩

/-- **The product triples of a circuit's GKR at the form `g`**: `depth + 1` of the tail at the
two-hand form, none at the single-hand form. -/
def quadsAt : GkrForm → ℕ
  | .twoHand => S.tail.depth + 1
  | .singleHand => 0

/-- **The linear rows of a circuit's GKR at the form `g`**: `depth + 1` of the tail at the
two-hand form, the circuit's depth at the single-hand form. -/
def linAt : GkrForm → ℕ
  | .twoHand => S.tail.depth + 1
  | .singleHand => S.circuit.depth

/-- **A circuit's GKR has `depth + 1` linear rows at every form**: the single-hand form's circuit
depth is the tail's plus the first layer. -/
theorem linAt_eq (g : GkrForm) : S.linAt g = S.tail.depth + 1 := by
  cases g <;> rfl

/-- **A circuit's GKR has at most `depth + 1` product triples at every form.** -/
theorem quadsAt_le (g : GkrForm) : S.quadsAt g ≤ S.tail.depth + 1 := by
  cases g
  · exact le_rfl
  · exact Nat.zero_le _

/-- **The moves of a circuit's GKR at the form `g`**: `1 + circuitLength` at the two-hand form,
the single-hand protocol's `length` at the single-hand form. -/
def movesAt : GkrForm → ℕ
  | .twoHand => 1 + Schedule.circuitLength F S.circuit
  | .singleHand => SingleHand.length F S

omit [Fintype F] [DecidableEq F] in
variable {S} in
/-- **The moves of a circuit's GKR at every form are within `GkrForm.movesWithin`** at its shape
bound (`ShapeAtMost.circuitLength_le`; the single-hand protocol's `2 · dims + 4 · depth + 1`). -/
theorem ShapeAtMost.movesAt_le {W L : ℕ} (h : S.ShapeAtMost W L) :
    ∀ g, S.movesAt g ≤ g.movesWithin W L
  | .twoHand => Nat.add_le_add_left h.circuitLength_le 1
  | .singleHand => by
    obtain ⟨hi, hw⟩ : S.inDim ≤ W ∧ CircuitBudget.WidthsAtMost S.tail W := h.widths
    have hd := CircuitBudget.dimensions_le S.tail W hw
    have hl : S.tail.depth + 1 ≤ L := h.depth_le
    show SingleHand.length F S ≤ (2 * W + 4) * L + 1
    rw [SingleHand.length, SingleHand.layerLength_eq, SingleHand.tailLength_eq]
    nlinarith

/-- **The outputs the first layer's terms write**: one more than the largest gate of a term of
the first layer (`0` without a term). The single-hand GKR weights these outputs (`reductionSH`); an
output past them is written by no term. The implementation weights its `nout ≥ outCount` circuit
outputs. -/
def outCount : ℕ := Finset.univ.sup fun i => ((S.layer i).gate : ℕ) + 1

omit [Fintype F] [DecidableEq F] [Fintype ι] in
/-- Every term of the first layer writes an output below `outCount`. -/
theorem gate_lt_outCount (i : Fin S.terms) : ((S.layer i).gate : ℕ) < S.outCount :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
    (Finset.le_sup (f := fun i => ((S.layer i).gate : ℕ) + 1) (Finset.mem_univ i))

omit [Fintype F] [DecidableEq F] [Fintype ι] in
/-- The written outputs are outputs of the circuit. -/
theorem outCount_le : S.outCount ≤ 2 ^ S.outDim :=
  Finset.sup_le fun i _ => (S.layer i).gate.isLt

/-- **The written outputs among the circuit's outputs.** -/
def outEmb : Fin S.outCount ↪ Fin (2 ^ S.outDim) := Fin.castLEEmb S.outCount_le

omit [Fintype F] [DecidableEq F] [Fintype ι] in
/-- **Every term of the first layer writes a weighted output**: the hypothesis of the single-hand
GKR's soundness (`maskedSoundSH`). -/
theorem gate_mem_range_outEmb (i : Fin S.terms) : (S.layer i).gate ∈ Set.range S.outEmb :=
  ⟨⟨_, S.gate_lt_outCount i⟩, Fin.ext rfl⟩

variable (nodes : Sumcheck.Nodes F) (I : SourceInput.InputForms F V Pub d)

/-- **The single-hand GKR at nonzero terminal challenges with the written outputs weighted**: the
single-hand GKR (`maskedReductionSH`) at the embedding `nonzeroEmb` of the terminal challenges and
the embedding `outEmb` of the outputs the first layer's terms write. -/
def reductionSH (pad : Fin S.shPads → ι) (L : Level F ι V) :
    MaskedReduction F ι Pub (ι → F) id V 1 :=
  maskedReductionSH S (nonzeroEmb F) S.outEmb I pad L

/-! ### The part at each form -/

/-- **The two-hand masked GKR as a part**: the circuit satisfied on its input, the errors `error`,
charged their sum for the largest error and for the sum. -/
noncomputable def part (pad : S.PadIdx → ι) (L : Level F ι V) :
    Part (maskedReduction S nodes I pad L) L.view where
  sat p x := S.Satisfied (I.input p (L.view x))
  error := S.error nodes
  sound := maskedSound S nodes I pad L
  charges := pair (∑ i, S.error nodes i) (∑ i, S.error nodes i)
  bounds := bounds_pair_sum (S.error nodes)

/-- **The single-hand GKR as a part**, with nonzero terminal challenges and the written outputs
weighted:
the circuit satisfied per assertion term on its input, the errors `SingleHand.error`, the charges
`SingleHand.charges`. -/
noncomputable def partSH (pad : Fin S.shPads → ι) (L : Level F ι V) :
    Part (S.reductionSH I pad L) L.view where
  sat p x := S.SatisfiedPerTerm (I.input p (L.view x))
  error := SingleHand.error (Ch := NonzeroCh F) (Out := Fin S.outCount) S
  sound := maskedSoundSH S (nonzeroEmb F) S.outEmb I pad L S.gate_mem_range_outEmb
  charges := SingleHand.charges F (NonzeroCh F) S
  bounds := SingleHand.bounds_error F (NonzeroCh F) S

/-! ### The dispatchers on the form -/

/-- **The circuit's masked reduction at the form `g`** with the pad cells `pad`: the two-hand
masked GKR (`maskedReduction`), or the single-hand GKR with nonzero terminal challenges and every
output weighted (`maskedReductionSH`). -/
def maskedReductionAt : (g : GkrForm) → (S.PadsAt g → ι) → Level F ι V →
    MaskedReduction F ι Pub (ι → F) id V 1
  | .twoHand, pad, L => maskedReduction S nodes I pad L
  | .singleHand, pad, L => S.reductionSH I pad L

/-- **The circuit's GKR at the form `g` as a part** (`part`, `partSH`). -/
noncomputable def partAt : (g : GkrForm) → (pad : S.PadsAt g → ι) → (L : Level F ι V) →
    Part (S.maskedReductionAt nodes I g pad L) L.view
  | .twoHand, pad, L => S.part nodes I pad L
  | .singleHand, pad, L => S.partSH I pad L

/-- **The circuit's relation at any GKR form gives the circuit satisfied** on its input
(`SingleHand.satisfied_of_satisfiedPerTerm` at the single-hand form). -/
theorem partAt_satisfied : ∀ (g : GkrForm) (pad : S.PadsAt g → ι) (L : Level F ι V) {p : Pub}
    {x : ι → F}, (S.partAt nodes I g pad L).sat p x → S.Satisfied (I.input p (L.view x))
  | .twoHand, _, _, _, _, h => h
  | .singleHand, _, _, _, _, h => SingleHand.satisfied_of_satisfiedPerTerm _ _ h

/-- **The circuit's claims at any GKR form read only what its input forms and the level's cells
read** (`readsOnly_maskedReduction`, `readsOnly_maskedReductionSH`). -/
theorem readsOnly_maskedReductionAt [DecidableEq ι] [DecidableEq V] :
    ∀ (g : GkrForm) (pad : S.PadsAt g → ι) (L : Level F ι V) {T : V → Prop},
    (∀ p x, (I.form p x).ReadsOnly T) → (∀ i, T (L.cell i)) →
      (S.maskedReductionAt nodes I g pad L).ReadsOnly fun _ => T
  | .twoHand, _, _, _, hI, hT => readsOnly_maskedReduction _ _ _ _ _ hI hT
  | .singleHand, _, _, _, hI, hT => readsOnly_maskedReductionSH _ _ _ _ _ _ hI hT

/-- **The circuit's simulator at the form `g`** (`maskedSim`, `maskedSimSH`).

Running time: that of `maskedSim` or `maskedSimSH`, linear in the GKR transcript. This running
time is argued here, not proved in Lean. -/
def simAt : (g : GkrForm) → (pad : S.PadsAt g → ι) → (L : Level F ι V) →
    (S.maskedReductionAt nodes I g pad L).Sim
  | .twoHand, pad, L => maskedSim S nodes I pad L
  | .singleHand, pad, L => maskedSimSH S (nonzeroEmb F) S.outEmb I pad L

/-- **The honest circuit's GKR at the form `g`**, on logical assignments whose circuit input
satisfies the circuit, for a circuit that has what the form needs (`HandOk`): the two-hand
prover (`maskedHonest`), or the single-hand prover (`maskedHonestSH`, nonzero terminal
challenges), whose per-term relation is the grouped one under one assertion term per gate
(`SingleHand.satisfiedPerTerm_iff`), simulated by `simAt`. -/
def honestAt : (g : GkrForm) → S.HandOk g → (pad : S.PadsAt g → ι) → (L : Level F ι V) →
    (S.maskedReductionAt nodes I g pad L).Honest L.view (V → F)
      (fun p z => S.Satisfied (I.input p z)) (S.simAt nodes I g pad L)
  | .twoHand, _, pad, L => maskedHonest S nodes I pad L
  | .singleHand, hg, pad, L =>
      (maskedHonestSH S (nonzeroEmb F) S.outEmb I pad L
        (nonzeroEmb_ne_zero F)).comap (fun _ z => z)
        fun _ _ h => (SingleHand.satisfiedPerTerm_iff S.circuit hg.unique _).mpr h

/-- **How the cells commit the honest circuit's GKR at the form `g`**: the pad cells hold the
honest pad values (`padValues`, `shPadValues`), and the logical assignment of the cells gives the
honest circuit input (`ClaimCommits`, `ClaimCommitsSH`). -/
def commitsAt (g : GkrForm) (hg : S.HandOk g) (pad : S.PadsAt g → ι) (L : Level F ι V) :
    Part.Commits (S.honestAt nodes I g hg pad L) pad where
  padValue := match g, hg, pad with
    | .twoHand, _, _ => padValues S
    | .singleHand, _, _ => S.shPadValues
  reads p z x := I.input p (L.view x) = I.input p z
  commits p z π x hz hp := by
    cases g with
    | twoHand => exact ⟨hp, hz⟩
    | singleHand => exact ⟨hp, hz⟩

/-- **The sizes of the circuit's GKR at the form `g`**: `movesAt g` moves, `linAt g` linear rows
and `quadsAt g` product triples. -/
def sizeAt (g : GkrForm) (pad : S.PadsAt g → ι) (L : Level F ι V) :
    Part.Size (S.maskedReductionAt nodes I g pad L) where
  moves := S.movesAt g
  n_eq := by
    cases g
    · exact interaction_n _ _
    · rfl
  lin := S.linAt g
  card_lin := by
    cases g
    · exact Fintype.card_fin _
    · exact Fintype.card_fin _
  quads := S.quadsAt g
  card_quads := by
    cases g
    · exact Fintype.card_fin _
    · exact Fintype.card_empty

end GordieHowe.GKR.LayeredCircuit
