-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.GKR.HandAt
public import GordieHowe.ProofSystem.GKR.SingleHand.Codecs
public import GordieHowe.ProofSystem.Program.Transcript.Readers
public import GordieHowe.SPBCS.Format.SpecWrites

public section

/-!
# The codec of a circuit's GKR at its form

The codec (`FieldProof.Part.Codec`) of a circuit's GKR at each form: at the two-hand form the GKR
protocol's codecs (`SPBCS.SpecWrites.sourceInteraction`) and readers
(`SPBCS.SpecReaders.sourceInteraction`), at the single-hand form the single-hand protocol's
(`GKR.SingleHand.writes`, `GKR.SingleHand.readers`). The dispatcher on the form is
`LayeredCircuit.codecAt`. Its bytes (an array of two field elements, `9 + 2 fb`, which holds the
two-hand form's two single-element writes too) and its load bound (`LayeredCircuit.loadBound`) are
stated outside the dispatch; its grant is the form's (`LayeredCircuit.grantAt`: none at the
two-hand form, the weights points' at the single-hand form).
-/

namespace GordieHowe.GKR.LayeredCircuit

open GordieHowe.RealizedProgram (GkrForm)
open GordieHowe.SPBCS FieldProof

variable {F ι V Pub : Type} [Field F] [Fintype F] [DecidableEq F] [Fintype ι] {d : ℕ}
  (S : LayeredCircuit F d) (nodes : Sumcheck.Nodes F) (I : SourceInput.InputForms F V Pub d)

/-- **The bytes of a GKR message at field width `fb`**, at every form: an array of two field
elements. -/
@[expose] def writeBytes (fb : ℕ) : ℕ := 9 + 2 * fb

/-- **The bound on the loads of a circuit's GKR readers**, at every form: `max outDim 2` field
elements at the two-hand form (`SpecReaders.gkrLoad`), the weights points' at the single-hand form
(`SingleHand.maxWeights`), and the nonzero reader's. -/
@[expose] def loadBound (r : FieldReaders F) : Load :=
  (r.elem.load.nsmul (max (max S.outDim 2) (SingleHand.maxWeights S))).max r.nonzero.load

/-- **The largest grant of a circuit's GKR at the form `g`**: none at the two-hand form; the
weights points' at the single-hand form (`SingleHand.grant`). -/
@[expose] def grantAt : GkrForm → ℕ → ℕ
  | .twoHand, _ => 0
  | .singleHand, fb => SingleHand.grant fb S

/-- **The codec of the circuit's GKR at the form `g`**: the two-hand form's codecs and readers, or
the single-hand form's, at the bytes `writeBytes`, the load bound `loadBound` and the grant
`grantAt g`. -/
@[expose] def codecAt (g : GkrForm) (pad : S.PadsAt g → ι) (L : Level F ι V) :
    Part.Codec (S.maskedReductionAt nodes I g pad L) where
  writeBytes := writeBytes
  writes {fb B} FB h := match g, pad with
    | .twoHand, _ => SpecWrites.sourceInteraction FB (by unfold writeBytes at h; omega) S nodes
    | .singleHand, _ => SingleHand.writes _ FB h _ S
  readers fb r := match g, pad with
    | .twoHand, _ => SpecReaders.sourceInteraction r.elem S nodes
    | .singleHand, _ => SingleHand.readers r fb S
  loadBound := S.loadBound
  grant := S.grantAt g
  readers_allLoads fb r := by
    cases g with
    | twoHand =>
      exact (SpecReaders.sourceInteraction_allLoads r.elem S nodes).mono fun _ h =>
        h.trans ((Load.nsmul_le_nsmul _ (le_max_left _ _)).trans (Load.le_max_left _ _))
    | singleHand =>
      exact (SingleHand.readers_allLoads r fb S).mono fun _ h => h.trans
        ⟨max_le_max (Nat.mul_le_mul_right _ (le_max_right _ _)) le_rfl, le_rfl⟩
  maxGrant_readers fb r hr := by
    cases g with
    | twoHand => exact (SpecReaders.sourceInteraction_ungranted hr.elem S nodes).maxGrant_eq
    | singleHand => exact SingleHand.maxGrant_readers hr fb S

/-- **The circuit's codec has the GKR bytes at every form.** -/
theorem writeBytes_codecAt (g : GkrForm) (pad : S.PadsAt g → ι) (L : Level F ι V) :
    (S.codecAt nodes I g pad L).writeBytes = writeBytes := rfl

/-- **The circuit's codec has the circuit's load bound at every form.** -/
theorem loadBound_codecAt (g : GkrForm) (pad : S.PadsAt g → ι) (L : Level F ι V) :
    (S.codecAt nodes I g pad L).loadBound = S.loadBound := rfl

/-- **The circuit's codec grants nothing at the two-hand form.** -/
theorem grant_codecAt_twoHand (pad : S.PadsAt .twoHand → ι) (L : Level F ι V) (fb : ℕ) :
    (S.codecAt nodes I .twoHand pad L).grant fb = 0 := rfl

/-- **The field elements a circuit's GKR weights point draws at the form `g`**: none at the
two-hand form, `SingleHand.maxWeights` at the single-hand form. -/
@[expose] def weightsAt : GkrForm → ℕ
  | .twoHand => 0
  | .singleHand => SingleHand.maxWeights S

variable {S} in
/-- **The weights points at a form are within `GkrForm.weightsWithin`** at a shape bound, when the
circuit has what the form needs (`HandOk`; `SingleHand.maxWeights_le`). -/
theorem ShapeAtMost.weightsAt_le {W L : ℕ} (h : S.ShapeAtMost W L) :
    ∀ {g : GkrForm}, S.HandOk g → S.weightsAt g ≤ g.weightsWithin W
  | .twoHand, _ => Nat.zero_le _
  | .singleHand, hu => SingleHand.maxWeights_le hu.unique h

/-- **`GkrForm.grantWithin` grows with the width bound.** -/
theorem _root_.GordieHowe.RealizedProgram.GkrForm.grantWithin_mono {W W' : ℕ} (h : W ≤ W')
    (fb : ℕ) : ∀ g : GkrForm, g.grantWithin W fb ≤ g.grantWithin W' fb
  | .twoHand => le_rfl
  | .singleHand => Nat.mul_le_mul_right fb (Nat.mul_le_mul_left 4 (Nat.add_le_add_right
      (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) h)) 1))

/-- **`GkrForm.weightsWithin` grows with the width bound.** -/
theorem _root_.GordieHowe.RealizedProgram.GkrForm.weightsWithin_mono {W W' : ℕ} (h : W ≤ W') :
    ∀ g : GkrForm, g.weightsWithin W ≤ g.weightsWithin W'
  | .twoHand => le_rfl
  | .singleHand => Nat.mul_le_mul_left 2 (Nat.pow_le_pow_right (by norm_num) h)

variable {S} in
/-- **The grant at a form is within `GkrForm.grantWithin`** at a shape bound, when the circuit has
what the form needs (`HandOk`; `SingleHand.grant_le`). -/
theorem ShapeAtMost.grantAt_le {W L : ℕ} (h : S.ShapeAtMost W L) (fb : ℕ) :
    ∀ {g : GkrForm}, S.HandOk g → S.grantAt g fb ≤ g.grantWithin W fb
  | .twoHand, _ => le_rfl
  | .singleHand, hu => SingleHand.grant_le hu.unique h fb

/-- **The loads of the circuit's GKR readers at the form `g`** are at most
`max (max outDim 2) (weightsAt g)` field elements and the nonzero reader's: the two-hand form's
`max outDim 2` (`SpecReaders.sourceInteraction_allLoads`), the single-hand form's `maxWeights`
(`SingleHand.readers_allLoads`). -/
theorem readers_codecAt_allLoads (fb : ℕ) (r : FieldReaders F) :
    ∀ (g : GkrForm) (pad : S.PadsAt g → ι) (L : Level F ι V),
      ((S.codecAt nodes I g pad L).readers fb r).AllLoads
        (· ≤ (r.elem.load.nsmul (max (max S.outDim 2) (S.weightsAt g))).max r.nonzero.load)
  | .twoHand, _, _ => (SpecReaders.sourceInteraction_allLoads r.elem S nodes).mono fun _ h =>
      h.trans ((Load.nsmul_le_nsmul _ (le_max_left _ _)).trans (Load.le_max_left _ _))
  | .singleHand, _, _ => (SingleHand.readers_allLoads r fb S).mono fun _ h => h.trans
      ⟨max_le_max (Nat.mul_le_mul_right _ (le_max_right _ _)) le_rfl, le_rfl⟩

/-- **A property of the two-hand form's readers holds of the codec's readers at the two-hand
form.** -/
theorem readers_codecAt_of (fb : ℕ) (r : FieldReaders F)
    {Q : ∀ {n : ℕ} {P : IOP.ProtocolSpec n}, SpecReaders P → Prop}
    (hQ : Q (SpecReaders.sourceInteraction r.elem S nodes)) :
    ∀ (g : GkrForm) (pad : S.PadsAt g → ι) (L : Level F ι V), g = .twoHand →
      Q ((S.codecAt nodes I g pad L).readers fb r)
  | .twoHand, _, _, _ => hQ
  | .singleHand, _, _, h => absurd h (by simp)

/-- **The loads of the circuit's GKR readers at the form `g` at their grants satisfy `good`**, a
predicate larger grants keep, when every load within `max outDim 2` field elements' and the
nonzero reader's passes at grant `0`, and every weights point of `m` elements, at most
`weightsAt g`, passes at every grant from `elemsGrant m` and every load within `m` field
elements' (`SingleHand.readers_allGranted`; the two-hand form draws no weights point). -/
theorem readers_codecAt_allGranted (fb : ℕ) {r : FieldReaders F} (hr : r.Ungranted)
    {good : ℕ → Load → Prop} (hg : ∀ g L, good 0 L → good g L)
    (hrest : ∀ L, L ≤ (r.elem.load.nsmul (max S.outDim 2)).max r.nonzero.load → good 0 L) :
    ∀ (g : GkrForm), (∀ m ≤ S.weightsAt g, ∀ g' L, OpeningTest.elemsGrant m fb ≤ g' →
        L ≤ r.elem.load.nsmul m → good g' L) →
      ∀ (pad : S.PadsAt g → ι) (L : Level F ι V),
        ((S.codecAt nodes I g pad L).readers fb r).AllGranted good
  | .twoHand, _, _, _ => SpecReaders.AllGranted.of_allLoads hg
      ((SpecReaders.sourceInteraction_allLoads r.elem S nodes).mono fun _ h =>
        hrest _ (h.trans (Load.le_max_left _ _)))
  | .singleHand, hw, _, _ => by
    have hx : r.elem.load ≤ r.elem.load.nsmul (max S.outDim 2) :=
      CReader.load_le_nsmul _ (le_trans (by norm_num) (le_max_right _ _))
    exact SingleHand.readers_allGranted r hr fb S hg (fun L h => hrest L
      (h.trans ⟨max_le_max hx.draws le_rfl, max_le_max hx.bytes le_rfl⟩)) hw

end GordieHowe.GKR.LayeredCircuit
