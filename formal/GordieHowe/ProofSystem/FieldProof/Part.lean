-- Copyright 2026 Chad Sharp and Paul Grubbs
-- SPDX-License-Identifier: Apache-2.0

module

public import GordieHowe.ProofSystem.FieldProof.MaskedReduction
public import GordieHowe.ProofSystem.FieldProof.MaskedReductionList
public import GordieHowe.Model.IOP.PartCharges

@[expose] public section

/-!
# A part of a domain's proof

A part of a domain's proof is a protocol over the domain's committed cells, a masked reduction
`M` (`FieldProof.MaskedReduction`). Three records over `M` hold what the soundness theorem, the
honest prover and the size bounds read of it; `M` is a parameter of each, never a field.

* `Part M view`: the relation the part proves at the logical assignment `view` (`sat`), its round
  errors (`error`), its soundness (`sound`), its round charges (`charges`) and the errors within
  them (`bounds`).
* `Part.Commits H pad`: for an honest prover `H` of `M` (`MaskedReduction.Honest`) and pad cells
  `pad`, the honest values of the pad cells (`padValue`), what the cells must read of the honest
  input (`reads`), and the commitment of `H` from the two (`commits`).
* `Part.Size M`: the moves, linear rows and product triples of `M` as numbers.

Two parts in sequence (`Part.append`) prove both relations, with the errors and the charges of
the first followed by the second's; a list of parts in sequence (`Part.ofList`) proves every
entry's relation; fixed claims with product triples (`Part.staticProducts`) are a part with no
round; a part proves any equivalent relation (`Part.congr`).

Two facts about `Part.Commits` shape how a domain composes its honest provers:

* A list of honest provers in sequence (`MaskedReduction.Honest.ofList`) has one honest input and
  one honest domain for every entry. An entry proved on its own domain is mapped to the list's
  common one first (`MaskedReduction.Honest.comap`): each circuit's GKR at its form holds on its
  own circuit satisfied, and the domain's circuits share the domain where every circuit is
  satisfied.
* A part followed by the coordinate sumcheck (`Commits.coordSumcheck`) commits the honest
  coordinates through the cells' reads, which take no pads. Its honest coordinates are therefore
  required not to read the part's pads, as a named hypothesis of `Commits.coordSumcheck`.

What must be read at a variable form lives outside the dispatch on the form. A function that
matches on a form reduces only once the form is a constructor, so a field that a caller reads
while the form is still a variable is stated once, before the match, and every arm uses it. The
example is `reads`: a domain's honest commitment reads the cells' `reads` at a form it has not
fixed, so the library's `commitsAt` (batch and GKR) state `reads` outside their dispatch, and the
arms supply only `padValue` and `commits`.
-/

namespace GordieHowe.FieldProof

open IOP IOP.ProtocolSpec IOP.PartCharges
open scoped NNReal

variable {K ι : Type} [Field K] [Fintype ι] {Pub Wit Z : Type} {cells : Wit → ι → K} {nc : ℕ}

/-- **A part of a domain's proof** on the masked reduction `M` at the logical assignment `view`:
the relation it proves (`sat`), its round errors (`error`), its soundness (`sound`), its round
charges (`charges`) and the errors within them (`bounds`). -/
structure Part (M : MaskedReduction K ι Pub Wit cells Z nc) (view : (ι → K) → Z → K) where
  /-- The relation the part proves. -/
  sat : Pub → Wit → Prop
  /-- The round errors. -/
  error : M.spec.ChallengeIdx → ℝ≥0
  /-- Soundness for `sat` with the errors `error`. -/
  sound : M.Sound view sat error
  /-- The round charges. -/
  charges : PartCharges ℝ≥0
  /-- The errors are within the charges. -/
  bounds : charges.Bounds error

/-- **How committed cells commit the honest prover `H` of a part with pad cells `pad`**: the
honest values of the pad cells (`padValue`), what the cells must read of the honest input
(`reads`), and the commitment from the two (`commits`). -/
structure Part.Commits {M : MaskedReduction K ι Pub Wit cells Z nc}
    {view : (ι → K) → Z → K} {In : Type} {dom : Pub → In → Prop} {S : M.Sim}
    (H : M.Honest view In dom S) {Pd : Type} (pad : Pd → ι) where
  /-- The honest values of the pad cells. -/
  padValue : H.Pads → Pd → K
  /-- The cells read the honest input where the part reads it. -/
  reads : Pub → In → Wit → Prop
  /-- Cells reading the honest input and holding the pad values commit the honest prover. -/
  commits : ∀ p z π w, reads p z w → cells w ∘ pad = padValue π → H.Commits p z π w

/-- **The sizes of a part**: its moves, linear rows and product triples as numbers, each the
reduction's own count. -/
structure Part.Size (M : MaskedReduction K ι Pub Wit cells Z nc) where
  /-- The moves. -/
  moves : ℕ
  /-- The reduction has `moves` moves. -/
  n_eq : M.n = moves
  /-- The linear rows. -/
  lin : ℕ
  /-- The reduction has `lin` linear rows. -/
  card_lin : Fintype.card M.Lin = lin
  /-- The product triples. -/
  quads : ℕ
  /-- The reduction has `quads` product triples. -/
  card_quads : Fintype.card M.Q = quads

namespace Part

variable {view : (ι → K) → Z → K}

/-- **Each error of a part is at most the part's summed errors.** -/
theorem error_le_sum {M : MaskedReduction K ι Pub Wit cells Z nc} (P : Part M view)
    (k : M.spec.ChallengeIdx) : P.error k ≤ ∑ j, P.error j :=
  Finset.single_le_sum (f := P.error) (fun _ _ => zero_le) (Finset.mem_univ k)

/-- **Two parts in sequence** (`MaskedReduction.append`): both relations, the first's errors and
charges followed by the second's (`Sound.append`, `PartCharges.Bounds.append`). -/
noncomputable def append {n₁ n₂ : ℕ} {M₁ : MaskedReduction K ι Pub Wit cells Z n₁}
    {M₂ : MaskedReduction K ι Pub Wit cells Z n₂} (A : Part M₁ view) (B : Part M₂ view) :
    Part (M₁.append M₂) view where
  sat p w := A.sat p w ∧ B.sat p w
  error := appendError A.error B.error
  sound := A.sound.append B.sound
  charges := A.charges.append B.charges
  bounds := A.bounds.append B.bounds

/-- **A list of parts in sequence** (`MaskedReduction.ofList`): every entry's relation
(`MaskedReduction.ListSat`), the errors in order (`MaskedReduction.ofListError`), the charges in
order (`IOP.PartCharges.join`). -/
noncomputable def ofList {β : Type} {ncOf : β → ℕ}
    {M : (b : β) → MaskedReduction K ι Pub Wit cells Z (ncOf b)} (P : ∀ b, Part (M b) view)
    (l : List β) : Part (MaskedReduction.ofList M l) view where
  sat := MaskedReduction.ListSat (fun b => (P b).sat) l
  error := MaskedReduction.ofListError M (fun b => (P b).error) l
  sound := MaskedReduction.Sound.ofList (fun b => (P b).sound) l
  charges := .join (l.map fun b => (P b).charges)
  bounds := MaskedReduction.bounds_ofListError (fun b => (P b).bounds) l

/-- **Fixed claims with product triples as a part** (`MaskedReduction.staticProducts`): every
claim vanishes on the logical assignment and every product triple holds, with no round and no
charge. -/
noncomputable def staticProducts {Q : Type} [Fintype Q] [Encodable Q]
    (claims : Pub → Fin nc → AffineForm K Z) (products : Ligero.Routing.ProductLayout ι Q) :
    Part (MaskedReduction.staticProducts (cells := cells) claims products) view where
  sat p w := (∀ c, (claims p c).eval (view (cells w)) = 0) ∧
    Ligero.Routing.SourceProducts products (cells w)
  error := fun i => i.1.elim0
  sound := MaskedReduction.Sound.staticProducts fun _ _ => Iff.rfl
  charges := .diag []
  bounds := ⟨fun i => i.1.elim0, (Finset.sum_eq_zero fun i _ => i.1.elim0).trans_le zero_le⟩

/-- **A part for an equivalent relation**: the same errors, soundness and charges
(`Sound.congr`). -/
noncomputable def congr {M : MaskedReduction K ι Pub Wit cells Z nc} (P : Part M view)
    {s : Pub → Wit → Prop} (h : ∀ p w, P.sat p w ↔ s p w) : Part M view where
  sat := s
  error := P.error
  sound := P.sound.congr h
  charges := P.charges
  bounds := P.bounds

end Part

end GordieHowe.FieldProof
